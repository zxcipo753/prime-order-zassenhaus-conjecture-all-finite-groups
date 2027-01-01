# Rational Conjugacy of Prime-Order Torsion Units in Integral Group Rings

Standalone Lean 4 formalization prepared for Palomar submission.

- **Preprint (Zenodo Concept DOI)**: https://doi.org/10.5281/zenodo.25746348
- **Latest Manuscript Deposit**: https://doi.org/10.5281/zenodo.25778898 (v1.1.0, 29 December 2026)
- **Authors**: Qian Peng ([ORCID: 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu
- **Correspondence**: `qianpeng@student.unimelb.edu.au`
- **Repository**: https://github.com/zxcipo753/prime-order-zassenhaus-conjecture-all-finite-groups

## Mathematical Scope Summary

Establishes rational conjugacy in `QG` to a group element for every normalized prime-order torsion unit in `ZG` across all finite groups (`theorem1`), together with all nine numbered supporting/companion statements (`theorem2`, `lemma3`-`lemma8`, `intersection_factor`, `proposition3`). Simultaneous splitting, Sylow applications, and `M_m(ZG)` matrix results remain paper-only results.

## Structure

- `PrimeOrder/` and `PrimeOrder.lean`: Lean 4 proof development in this repository (`Lean 4.35.0`, pinned `mathlib4`).
- `PrimeOrderChallenge.lean`: standalone theorem/definition interface importing Mathlib only and declaring `PrimeOrderChallenge` targets (`sorry`-stubbed for `lake comparator`).
- `PrimeOrderSolution.lean`: solution module re-exporting `PrimeOrder`.
- `comparator.json`: machine comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml`: structured metadata, scope boundaries, and known gaps (Palomar schema v0.4 profile preserving author ORCID fields and `background` source relations).

## Exported Challenge Targets (10)

- `PrimeOrder.theorem1`: Theorem 1: rational conjugacy `u * X = X * a` in `QG` and uniform class-indicator match for normalized order-p units.
- `PrimeOrder.theorem2`: Theorem 2: classwise stable retraction, kernel complement, trace sums, and trivial-line p-group dichotomy.
- `PrimeOrder.lemma3`: Lemma 3: freeness and zero trace for nontrivial elements and prime-to-p automorphisms under p-power projectivity.
- `PrimeOrder.corollary4`: Corollary 4: order divisibility of torsion support and vanishing of identity coefficient for normalized nontrivial units.
- `PrimeOrder.lemma5`: Lemma 5: periodic comparison over PIDs and finite cyclic groups (existence, stable uniqueness, restriction, section, splicing).
- `PrimeOrder.lemma6`: Lemma 6: indecomposable projective-on-kernel / nonprojective-on-Q comparison unit/nilpotence criteria.
- `PrimeOrder.lemma7`: Lemma 7: exact equivariant sequence and J-section splitting avoiding central order-p subgroup W.
- `PrimeOrder.lemma8`: Lemma 8: projective restriction and conditional inequality for compatible injective embeddings.
- `PrimeOrder.intersection_factor`: Specialization of Lemma 8 to literal subgroup intersections with unequal images in an ambient group.
- `PrimeOrder.proposition3`: Proposition 3: partial augmentation power congruence at exponent `d / r` for every prime `r` dividing torsion order `d`.

## Alignment & Exclusions

`PrimeOrderChallenge.lean` exports all 9 numbered manuscript results (10 targets including `intersection_factor`); simultaneous centralizer splitting, Sylow/projective-group applications, order sums, and matrix `M_m(ZG)` analogues stay outside the Lean development per manuscript §8.

## License

This Lean 4 repository branch is licensed under the [MIT License](LICENSE). The companion manuscript remains under CC BY 4.0 at Zenodo.
