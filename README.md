# Rational Conjugacy of Prime-Order Torsion Units in Integral Group Rings

Qian Peng and Peiwei Wu

December 29, 2026

Correspondence to Qian Peng (qianpeng@student.unimelb.edu.au).

[Read the paper](main.pdf) · [Manuscript source](main.tex) · [Prior v1.0.3 deposit](https://zenodo.org/records/25758669) · [All versions](https://doi.org/10.5281/zenodo.25746348) · [Repository](https://github.com/zxcipo753/prime-order-zassenhaus-conjecture-all-finite-groups)

## Results

For every finite group $G$ and every prime $p$, a unit of order $p$ and augmentation one in $\mathbb ZG$ is conjugate in $\mathbb QG$ to an element of $G$. Theorem 1 identifies the unique class for every integer power using the same group element. Theorem 2 gives a classwise centralizer trace retraction. Section 6 shows that the transfers split simultaneously for arbitrary cyclic $T$.

Proposition 3 proves the [partial augmentation power property of Margolis and del Río](https://doi.org/10.1016/j.jpaa.2018.12.018) at exponent $n/p$ for every normalized torsion unit of order $n$ and every prime $p\mid n$. Each power uses its own order. Section 8 recovers the existence of elements of order $p^a$ ([Cohn and Livingstone](https://doi.org/10.4153/CJM-1965-058-2)) and $p^a q$ ([Li](https://doi.org/10.5281/zenodo.25159607)) whenever such a unit exists, for distinct primes $p,q$ and $a\ge1$. It also proves that every finite abelian $p$-subgroup of the normalized units embeds abstractly in a Sylow $p$-subgroup of $G$ if the latter is abelian.

Section 9 classifies matrices $U$ over $\mathbb ZG$ with $U^p=I$ up to conjugacy over $\mathbb QG$. It determines the possible partial augmentations of the matrix trace, also for a prescribed integral augmentation matrix. For augmentation $I$, representatives are diagonal matrices of group elements.

Li's periodic comparisons and invariant traces are antecedents. The paper proves the arguments it needs. Separate preprints by the authors report [higher prime-power counterexamples](https://doi.org/10.5281/zenodo.25755610) ([all prime powers](https://doi.org/10.5281/zenodo.25762053)) and [counterexamples to equality of the full spectra](https://doi.org/10.5281/zenodo.25753974). None of these preprints supplies a premise of the proofs.

## Lean 4 companion

[PrimeOrder-lean4-e2e-v103.tar.gz](PrimeOrder-lean4-e2e-v103.tar.gz) is the unmodified companion to the archived v1.0.3 paper. It proves all nine numbered statements (9/9) under their stated hypotheses. These are Theorems 1 and 2, Lemma 3, Corollary 4, Lemmas 5–8 and Proposition 3. It constructs the class summands and proves the stable retraction and the tensor induction identities needed for detection. In (7) the formal proof obtains a commuting factor by a lift after the first coset. It uses the rotation congruence for compatibility of the powers in Theorem 1. The simultaneous splitting in Section 6, the matrix classification (including prescribed augmentation), the matrix power property, the subgroup and order consequences and the examples are additional arguments on paper. The finite checks are independent of the formal proofs.

This `v1.1.0` manuscript source preserves the exact nine numbered statement texts and line ranges from v1.0.3, while adding the paper-only results above. The companion's two recorded runs use [v1.0.2](https://github.com/zxcipo753/prime-order-zassenhaus-conjecture-all-finite-groups/blob/4cfa5e78fa7be98831f2a9dbde176b5804e2a322/main.tex). Its source checker accepts only the exact v1.0.1, v1.0.2 and v1.0.3 files. The archive's comparison with an exterior complex in the paper concerns those versions. Here Lemma 7 uses the shorter cyclic complex also used in Lean.

For a standalone check of the archived bundle, extract it into a fresh directory. The checker requires Python 3.8 or later, Perl's `shasum` and XZ Utils.

```sh
mkdir PrimeOrder-e2e &&
tar -xzf PrimeOrder-lean4-e2e-v103.tar.gz -C PrimeOrder-e2e &&
(
  cd PrimeOrder-e2e &&
  shasum -a 256 -c SHA256SUMS &&
  python3 -B check_scope.py
)
```

To check the historical source binding, save the [archived TeX](https://zenodo.org/records/25758669/files/main.tex?download=1) as `archived-v103.tex` beside the archive. From inside `PrimeOrder-e2e` run `python3 -B check_scope.py ../archived-v103.tex`. See `SCOPE.md` in the companion for the comparison and its README for replay instructions.

## Independent finite verification

Run the script with Python 3.8 or later. It uses only the standard library.

```sh
python3 -B -W error verify.py
```

The script checks selected tensor differentials, signs, splices, periodic comparisons and coset actions. It checks rational conjugators, inverse maps and powers for 95 prime-order samples across 11 groups, including 48 nonbasis units. It compares 2,162 class values with direct traces and tests 320 centralizer fixed lattices. On powers of 11 composite-order units it checks 358 class projections and 1,316 cyclic trace sums. Further tests cover cyclic lifting, projected traces, the order-four examples and the formal order-30 rows in $S_8$.

The 23 samples with a norm-rank obstruction to integral conjugacy come from the family $a+(a-1)h\widehat a$ in [V. Bovdi, Oberwolfach Report 55/2007, Problem 4, p. 3231](https://publications.mfo.de/bitstream/handle/mfo/3040/OWR_2007_55.pdf#page=23).

These are finite checks on explicit examples. The universal statements are proved in the paper. Use `python3 verify.py --show` to print the nonbasis samples, conjugators and fixed-lattice data.

## Source distribution

The manifest covers the `v1.1.0` PDF, sources, metadata and companion. To rebuild the PDF with Tectonic, run the following commands in this directory.

```sh
shasum -a 256 -c SHA256SUMS.txt &&
SOURCE_DATE_EPOCH=1798502400 TZ=UTC tectonic -Z deterministic-mode main.tex
```
