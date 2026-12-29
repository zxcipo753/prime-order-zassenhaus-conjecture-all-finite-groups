# Rational Conjugacy of Prime-Order Torsion Units in Integral Group Rings

Qian Peng and Peiwei Wu · v1.0.3 · December 29, 2026

[Paper](main.pdf) · [Zenodo archive (all versions)](https://doi.org/10.5281/zenodo.25746348) · [LaTeX source](main.tex) · [Repository](https://github.com/zxcipo753/prime-order-zassenhaus-conjecture-all-finite-groups)

For every finite group $G$, Theorem 1 proves that each normalized unit of prime order in $\mathbb{Z}G$ is conjugate in $\mathbb{Q}G$ to a group element. Theorem 2 gives a classwise centralizer trace retraction.

Proposition 3 establishes the [partial augmentation power property of Margolis and del Río](https://doi.org/10.1016/j.jpaa.2018.12.018) at exponent $n/p$ for every normalized torsion unit $u$ of order $n$ and every prime $p$ dividing $n$. Theorem 1 applied to $u^{n/p}$ singles out the unique class whose fibre sum is one. All other fibre sums vanish.

Section 8 recovers the existence of elements of $G$ of the same order as $u$ when $n=p^a$ ([Cohn and Livingstone, 1965](https://doi.org/10.4153/CJM-1965-058-2)) or $n=p^a q$ ([Li, 2026](https://doi.org/10.5281/zenodo.25159607)), for distinct primes $p,q$ and $a\ge1$. The arguments here concern conjugacy at prime order and fibre sums for general orders. Separate preprints by the authors report [counterexamples at higher prime powers](https://doi.org/10.5281/zenodo.25755610) and [counterexamples to equality of the full spectra](https://doi.org/10.5281/zenodo.25753974). Neither preprint is used in the proofs here.

## Lean 4 companion

`PrimeOrder-lean4-e2e-v103.tar.gz` contains Lean 4 proofs of all nine numbered results (9/9). The proofs construct the classwise splittings, establish the stable retraction and prove the tensor induction identities. Theorem 1 gives a conjugating unit in $\mathbb{Q}G$ and identifies the class for each integer power. Proposition 3 uses the order of each power separately.

Place the archive beside `main.tex`. Extract it into a new directory and check the files with Python 3 and Perl's `shasum`.

```sh
mkdir PrimeOrder-e2e &&
tar -xzf PrimeOrder-lean4-e2e-v103.tar.gz -C PrimeOrder-e2e &&
(
  cd PrimeOrder-e2e &&
  shasum -a 256 -c SHA256SUMS &&
  python3 -B check_scope.py ../main.tex
)
```

The checker accepts the exact sources of v1.0.1, v1.0.2 and v1.0.3. It checks the whole file and the line ranges and hashes of all nine statements. The recorded proof runs refer to [v1.0.2](https://github.com/zxcipo753/prime-order-zassenhaus-conjecture-all-finite-groups/blob/4cfa5e78fa7be98831f2a9dbde176b5804e2a322/main.tex). The statements agree across the three sources. Omitting the source argument checks the bundle alone. See `SCOPE.md` for the mathematical comparison and the archive's README for instructions to replay the proofs.

## Independent finite verification

Run the script with Python 3.8 or later. It uses only the standard library.

```sh
python3 verify.py
```

The script checks selected tensor differentials, signs, splices, periodic comparisons and coset actions. It checks rational conjugators, inverse maps and powers for 95 prime-order samples across 11 groups, including 48 nonbasis units. It compares 2,162 class values with direct traces and tests 320 centralizer fixed lattices. On powers of 11 composite-order units it checks 358 class projections and 1,316 cyclic trace sums. Further tests cover cyclic lifting, projected traces, the order-four examples and the formal order-30 rows in $S_8$.

The 23 samples with a norm-rank obstruction to integral conjugacy come from the family $a+(a-1)h\widehat a$ in [V. Bovdi, Oberwolfach Report 55/2007, Problem 4, p. 3231](https://publications.mfo.de/bitstream/handle/mfo/3040/OWR_2007_55.pdf#page=23).

These are finite checks on explicit examples. The universal statements are proved in the paper. Use `python3 verify.py --show` to print the nonbasis samples, conjugators and fixed-lattice data.

## Reproduction

Check the distributed files before rebuilding. To reproduce the PDF, run

```sh
shasum -a 256 -c SHA256SUMS.txt &&
SOURCE_DATE_EPOCH=1798502400 TZ=UTC tectonic -Z deterministic-mode main.tex
```
