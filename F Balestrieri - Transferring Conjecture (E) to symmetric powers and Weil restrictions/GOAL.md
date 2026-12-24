# Transfer of Conjecture (E)

This project formalises Francesca Balestrieri’s
*Transferring Conjecture (E) to symmetric powers and Weil restrictions*,
24 December 2026.

## Result

All **15 numbered results** have proofs. Multipart results count once.
Conjecture 1.1 is the conjecture being transferred. The two main theorems
assume it for the source over all finite extensions and assume Brauer
finiteness modulo constants over those extensions. They conclude it for
the target over all finite extensions.

`ExactAfter`, `SymmetricPowers` and `WeilRestrictions` in
[Targets.lean](Formalisations/Transfer/Targets.lean) state these assertions.
The declarations below use the namespace `ConjectureE.Transfer`.
Run `python3 scripts/verify.py --statements` to print the statements and
axioms in paper order.

## Correspondence with the paper

| Result | Lean declaration | Scope |
|---|---|---|
| 1.2 | [`theorem_1_2`](Formalisations/Transfer/ReconstructionConclusion.lean) | All positive symmetric powers in every dimension, including curves and points. [`theorem_1_2_of_quotient`](Formalisations/Transfer/ReconstructionQuotient.lean) takes the full quotient by permutations and a smooth projective integral birational model. |
| 1.3 | [`theorem_1_3`](Formalisations/Transfer/WeilRestrictions.lean) | Every finite extension of the smaller number field, including split tensor products. [`theorem_1_3_representing`](Formalisations/Transfer/ReconstructionWeil.lean) works with any representing scheme. |
| 2.1 | [`lemma_2_1`](Formalisations/Transfer/PicardFiniteness.lean) | Torsion-free geometric Picard group and bijectivity of degree modulo n outside the exceptional places, from finiteness of the algebraic quotient over the base field. |
| 2.2 | [`lemma_2_2`](Formalisations/Transfer/Representatives.lean) | Orthogonality to constants is equivalent to a common completed degree, with parity at the real places. |
| 2.3 | [`lemma_2_3`](Formalisations/Transfer/ExtensionsEvaluation.lean) | Local points and vanishing of the specified evaluations over every finite extension of each omitted completion. |
| 2.4 | [`lemma_2_4`](Formalisations/Transfer/BrauerComparison.lean) | A finite Galois extension controlling bijectivity on primary parts for every linearly disjoint extension, with finiteness over the base field. |
| 3.1 | [`proposition_3_1`](Formalisations/Transfer/Representatives.lean) | Orthogonal representatives of one integer degree at every place, matching the required level in the modified local Chow groups. |
| 3.2 | [`proposition_3_2`](Formalisations/Transfer/PushdownTheorems.lean) | [`PrescribedAdelicPoints`](Formalisations/Transfer/PushdownRealisation.lean) records the degree formula, effective cycles, congruences, field and orthogonal tuple. |
| 3.3 | [`Symmetric.lemma_3_3_i` and `lemma_3_3_ii_restrict`](Formalisations/Transfer/SymmetricIsomorphism.lean), [`lemma_3_3_ii_evaluate`](Formalisations/Transfer/SymmetricTraceEvaluation.lean) | For dim X ≥ 1 the unramified trace restricts to the finite étale trace on the given open, induces the isomorphism modulo constants, commutes with finite restriction and evaluates by the sum of corestrictions over every extension. |
| 3.4 | [`Symmetric.proposition_3_4`](Formalisations/Transfer/SymmetricOnOpen.lean) | Any prescribed nonempty common open. [`localRealisation_iff`](Formalisations/Transfer/SymmetricLocalMatch.lean) identifies the residue fields, points and pushforward equality using the support of Λ. |
| 3.5 | [`lemma_3_5`](Formalisations/Transfer/DegreeOne.lean) | Degree one and ordinary local congruences at all places. [`uniform_primary`](Formalisations/Transfer/Targets.lean) keeps the prime set fixed over extensions. |
| 4.1 | [`Weil.lemma_4_1_i` through `lemma_4_1_iv`](Formalisations/Transfer/WeilNorm.lean) | Weil transfer on all signed Chow classes, degree, congruence and scalar extension as an exterior product. The transfer is a map of sets. |
| 4.2 | [`proposition_4_2`](Formalisations/Transfer/ReconstructionModels.lean) | Degree-one approximation uniformly over finite extensions for every smooth projective model, including m = 1 and dim X = 0. |
| 4.3 | [`proposition_4_3`](Formalisations/Transfer/PushdownTheorems.lean) | Approximation of fixed-degree cycles in the ordinary Chow groups at any prescribed finite set of places. |
| 4.4 | [`proposition_4_4`](Formalisations/Transfer/PicardFiniteness.lean) | The completed lift from cycle approximation, with finiteness only over the base field. |

## Conventions

- The [geometric Picard group](Formalisations/ConjectureE/SheafLift/PicardRestrictions.lean)
  is expressed as étale H¹ with coefficients in the multiplicative group.
  [PicardQuotient.lean](Formalisations/Transfer/PicardQuotient.lean)
  compares the algebraic quotient with the usual formulation.
- [ConjectureEExact](Formalisations/Transfer/Representatives.lean) asks for
  exactness at the middle term of the completed complex. The modified
  local Chow group at a real place is the quotient by the norm. The
  approximation statements that require ordinary local Chow groups
  include the archimedean places.
- [Lemma 4.1](Formalisations/Transfer/WeilNorm.lean) uses k, K and L
  for the fields denoted L, K and K′ in the paper. It treats the
  tensor factors with their structure maps. Transfer is defined on
  signed Chow classes and need not be additive.

## How the proofs fit together

- The [primary decomposition](Formalisations/Transfer/PrimaryDecomposition.lean)
  identifies the finite direct sum in §1.2 with annihilation by a power
  of the product of the selected primes.
- [The configuration bijection](Formalisations/Transfer/SymmetricBijection.lean)
  identifies field-valued configurations and reduced effective cycles.
  The [marked product isomorphism](Formalisations/Transfer/SymmetricMarkedProduct.lean)
  identifies the stabilizer quotient with the product of X and the
  remaining symmetric power. The [zeroth symmetric power](Formalisations/Transfer/SymmetricMarkedZero.lean)
  is the base field spectrum.
- [The symmetric quotient](Formalisations/Transfer/SymmetricModels.lean)
  of a zero-dimensional smooth projective geometrically integral X is a
  point. This gives Theorem 1.2 in dimension zero even when m > 1 and
  the open of distinct points is empty.
- In Lemma 3.3(i), [the marked comparison](Formalisations/Transfer/SymmetricTrace.lean)
  uses the [Kummer calculation](Formalisations/Transfer/SymmetricKummerBoundary.lean)
  when dim X ≥ 2. For [curves](Formalisations/Transfer/SymmetricPositive.lean)
  we apply the comparison to X × X, whose [first Kummer groups](Formalisations/Transfer/SymmetricSquareKummer.lean)
  still vanish. Pulling back along the diagonal section of the first projection
  [proves surjectivity](Formalisations/Transfer/SymmetricRetract.lean)
  of the trace for X modulo constants after every finite extension.
  [The unramified trace](Formalisations/Transfer/SymmetricUnramified.lean)
  is independent of the chosen marked resolution by injectivity on the
  common open. The restriction and evaluation formulas in part (ii)
  hold on the given common open without a dimension assumption.
  No result from LLZ is assumed as an axiom.
- For §4, [the relative construction](Formalisations/Transfer/RelativeEquality.lean)
  retains the multiplicities of finite flat fibres in passing from
  zero cycles to Chow groups. [Reconstruction](Formalisations/Transfer/Reconstruction.lean)
  combines the norm with a graph correspondence on the marked model.
  [Birational transfer](Formalisations/Transfer/BirationalTransfer.lean)
  gives the approximation on the chosen smooth projective model.
- In §6, [equation (6.1)](Formalisations/Transfer/WeilBrauerIsomorphism.lean)
  is an additive isomorphism, including injectivity. Both main proofs use
  [the primary approximation criterion](Formalisations/Transfer/PushdownExact.lean)
  for exactness of the completed complex.

## Verification

The strict build passed with Lean 4.30.0. The axiom audit checked 801 named
theorems in the transfer modules and all 72,206 local declarations, including
the two external libraries. The proofs use only `propext`, `Classical.choice`
and `Quot.sound`.

The 15 numbered results use all 1,969 shared proof modules and 194 of the
204 modules in `Transfer`. The remaining ten prove the primary decomposition,
the description of the marked quotient and formulas for base change to
completions. All eight modules added for the dimension argument occur in
the proof of `theorem_1_2_of_quotient`.

Run `python3 scripts/verify.py --verbose` to repeat the Lean build and audit.
[README.md](README.md) describes the source layout and individual checks.
