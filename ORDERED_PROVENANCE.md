# Ordered Provenance Type Systems

This note records the minimal abstraction extracted from the existing Copland
development. The refactoring is adapter-based: no Copland term, typing, or
executable-checker definition was changed.

## Core definition

`OrderedProvenance.v` separates two records.

`ProvenanceStructure` contains only:

- a provenance type and a context type;
- a hole, plugging, and context composition;
- the equations saying that plugging the hole is identity and that plugging a
  composite context is nested plugging.

For a structure `S`, preservation has a constructive and a propositional view:

```coq
preservation_witness S P Q :=
  { C : context_type S | context_plug S C P = Q }

preserves S P Q :=
  exists C : context_type S, context_plug S C P = Q
```

The witness form is primary because Copland's existing theorem computes an
evidence context. The `Prop` form is its proof-erased relational view.

`OPTS S` then adds only a program type, a typing relation, and the law that each
typing derivation produces a `preservation_witness`. The core deliberately has
no Copland terms, ASP identifiers, places, appraisal predicates, stack sizes,
or cryptographic operations. It also does not require associativity or unit
equalities for contexts: the two plug equations already prove exactly the
relational facts needed here.

## What is generic

For every `ProvenanceStructure`:

- preservation witnesses are reflexive and compose;
- `preserves` is reflexive and transitive;
- every derivation in an `OPTS` satisfies `preserves`.

These facts use only the hole and plug/composition equations.

The following are optional capabilities rather than OPTS axioms:

- `context_faithful S` says plugging every context is injective in its input.
  It captures a useful semantic form of relevance and yields preservation of
  distinctions between inputs.
- `RankedProvenance S` supplies a natural-number rank for which each context is
  either the identity on its input or strictly rank-increasing. It yields rank
  monotonicity, preservation of positive rank, and antisymmetry of
  `preserves`.
- `ContextUseAlgebra S` assigns every context a positive use count. The hole
  has count one and composition multiplies counts. Consequently a composite is
  linear exactly when both components are linear, and it contracts exactly
  when either component contracts. An instance still proves which concrete
  constructors make the count greater than one.
- `contexts_noncommute S C1 C2` gives a semantic witness that two concrete
  context orders differ. Exchange is intentionally a property of selected
  instance operations, not an OPTS field.
- `FiniteAncestry S` computes a complete finite list of possible sources of an
  output. Together with `DecidableTyping T`, the generic
  `opts_reverse_typecheck` returns an input typing derivation for a fixed
  program/output pair or proves that no input can typecheck.

Antisymmetry is therefore not a property of a bare OPTS. Nor are absence of
exchange, absence of weakening, or controlled contraction: the base interface
intentionally leaves the context grammar opaque. Order sensitivity needs
distinguishable constructors/actions. Syntactic relevance and contraction need
an instance-specific notion such as occurrence count. Those properties are
proved for the two instances below.

## Map of the existing Copland development

| Concern | Existing definition/result | Classification and use |
| --- | --- | --- |
| Evidence/provenance values | `EvidenceT` and `EvidenceT_depth` in `Term_Defs_Core.v` | Copland instance data and its rank |
| Typing | `typeof` in `TypeSys.v` | Copland-specific typing relation; unchanged |
| Structural provenance | `str_provenance`, `str_provenance_trans`, `str_provenance_antisym`, `str_provenance_monotonic` | Evidence-specific presentation of the structural relation |
| Ordered contexts | `EvContext` in `TypeSys.v` | Copland context grammar; fixed-sibling split contexts and ASP wrappers remain instance-specific |
| Plugging/composition | `plug`, `compose`, `plug_compose` | Direct implementation of the generic context algebra |
| Typing preserves provenance | `typeof_ordered_provenance` | Exact theorem needed by `OPTS`; no strengthening was required |
| Structural/ordered agreement | `str_provenance_impl_ordered_provenance`, `ordered_provenance_impl_str_provenance` | Used by the adapter to relate the generic relation to `str_provenance` |
| Broader provenance relation | `provenance`, `provenance_trans`, `provenance_antisym`, `typecheck_preserves_provenance` | Copland-specific homeomorphic/rewrite-aware relation; not the OPTS relation |
| Weakening and `NULL` | `NULL` has deliberately no `typeof` constructor | Instance policy; the adapter proves `copland_null_untypeable` and that every typing witness has at least one hole |
| Branching/contraction | `tc_bseq`, `tc_bpar`, `Ctx_Split_Branch` | Instance policy; the adapter proves multiplicity greater than one iff the context contains the explicit branch constructor |
| Order sensitivity | `evidence_non_commutative`, `evidence_non_commutative_bseq`, `evidence_non_commutative_bpar` | Copland action/constructor facts, not consequences of bare OPTS |
| Finite ancestry | `all_prov_sources`, `in_all_prov_sources` | Complete candidate enumeration used to instantiate `FiniteAncestry` |
| Forward/backward checking | `typeof_fix`, `typeof_deterministic`, `typeof_invertible` | The forward checker supplies exact-typing decision; generic and Copland-specific backward checkers have the same specification |
| Normalization/equivalence | `Evidence_Reduce` in `TypeSys.v`; `normalize_ev` in `Normalize.v`; `Evidence_Equiv`, `Evidence_Equivalence`, `normalize_ev_idempotent`, `canon_ev_rep` and related results in `TypeSys.v` | Global-context- and evidence-rewrite-specific; intentionally not generalized |
| Verification support | `ContextSupportsAppr`, `CSA_appraisal_sound`, `CSA_appraisal_complete` | Copland instance of the optional PDV layer |
| Executable agreement | `typeof_appr_sound` and `CSA_appraisal_runs` in `TypeSys_Eval.v` | Copland executable PDV result |

The main dependency flow is:

```text
EvidenceT -> EvContext / plug / compose -> CoplandProvenanceStructure
     typeof + context algebra -> typeof_ordered_provenance -> CoplandOPTS
                                                        -> generic corollaries
     all_prov_sources + exact typing decision -> generic backward typechecker

normalize_ev -> Evidence_Equiv / canonicalization       (Copland-specific)
normalize_ev + GlobalContext -> ContextSupportsAppr -> CoplandPDV
appr_procedure + typeof_appr_sound -> CoplandExecutablePDV
```

The theorem requested in the form

```text
typed G p P t Q -> exists C, Q = plug C P
```

already existed as `typeof_ordered_provenance`, modulo equality orientation:

```coq
typeof G p P t Q -> { C : EvContext | plug C P = Q }
```

This is definitionally the generic `preservation_witness` after selecting
`CoplandProvenanceStructure`. `CoplandOPTS.v` provides conversions in both
directions and an equivalence between the propositional view and inhabited
Copland `ordered_provenance`. The use of `inhabited` is necessary because the
existing Copland relations are `Type`-valued while `preserves` is `Prop`-valued.

## Copland instance

`CoplandOPTS.v` installs:

- `EvidenceT`, `EvContext`, `Hole`, `plug`, and `compose` as the provenance
  structure;
- `Term` and `typeof G p` as the OPTS typing layer;
- `EvidenceT_depth` as an optional rank;
- injectivity, a multiplicative context-use algebra, an explicit contraction
  test, and noncommuting ASP contexts for the concrete grammar;
- `all_prov_sources` as finite ancestry and `typeof_fix` plus determinism as
  exact-typing decision, yielding `copland_reverse_typecheck`;
- `ContextSupportsAppr`/`asp APPR` as PDV and `appr_procedure` as its executable
  implementation.

The existing `typeof_ordered_provenance`, CSA soundness/completeness, and
`typeof_appr_sound` proofs are reused. Existing structural-provenance,
normalization, and non-commutativity theorems remain available unchanged.
Small regression definitions exercise a successful backward APPR search from
empty evidence, rejection of every `NULL` source, and successful static APPR
synthesis for empty evidence.

## Provenance-directed verification

`ProvenanceDirectedVerification.v` is an optional layer over an OPTS. A PDV
chooses a support predicate and verifier program, then requires:

```text
verifier typing derivation -> input supports verification
input supports verification -> some verifier typing derivation
```

The support family is `Type`-valued to preserve Copland's constructive
`ContextSupportsAppr` evidence. `ExecutablePDV` separately adds an outcome type,
a success injection, an executable verifier, and agreement with verifier
typing. Thus neither `APPR` nor `CSA` appears in the OPTS core.

`DecidableVerificationSupport` is a further optional capability. The generic
`synthesize_verifier_typing` function uses support decidability and the PDV
characterization to return a typed verifier output or refute every verifier
typing. Copland instantiates it with `CSA_dec`. This is distinct from backward
typechecking: PDV synthesizes the behavior of a distinguished provenance
consumer, whereas `opts_reverse_typecheck` recovers an input for an arbitrary
fixed program and output.

The Copland checker and PDV proofs have the same existing
`functional_extensionality_dep` assumption reported for
`typeof_fix`, `typeof_invertible`, `CSA_appraisal_sound`,
`CSA_appraisal_complete`, `typeof_appr_sound`, and `CSA_appraisal_runs`; the
adapter declares no new axiom. The generic OPTS/PDV theorems, finite-source
completeness, structural Copland instances, and build-instance theorems are
closed under the global context.

## Independent build-pipeline instance

`BuildPipeline.v` uses provenance constructors `Source`, `Compiled`, `Tested`,
`Packaged`, `Signed`, and `Forked`. It defines its own programs, contexts,
typing relation, rank, relevance proof, and occurrence count. In particular it
checks the pipeline

```text
Source -> Compile -> Test -> Sign
```

and proves:

- the resulting signed artifact preserves `Source` through a context witness;
- `Tested (Compiled P)` and `Compiled (Tested P)` are structurally distinct;
- a signing action produces exactly `Signed key P`, retaining the precise
  input history;
- the number of source occurrences after plugging `Source` equals the number
  of holes, and more than one hole occurs exactly when an explicit fork context
  is present.
- build context uses multiply under composition, and compile/test contexts are
  a concrete noncommuting pair.

The example did not require changing the generic theory. It did expose why
fixed alternate branches, ASP wrappers, normalization, and stack-size facts
must stay out of the core: the build instance has no counterparts for them.
