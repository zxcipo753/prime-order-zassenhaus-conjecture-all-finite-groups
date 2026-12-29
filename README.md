# Rational Conjugacy of Prime-Order Torsion Units in Integral Group Rings

Qian Peng and Peiwei Wu · v1.0.2 · December 29, 2026

[Paper](main.pdf) · [LaTeX source](main.tex) · [Repository](https://github.com/zxcipo753/prime-order-zassenhaus-conjecture-all-finite-groups)

For every finite group $G$, Theorem 1 proves that each normalized unit of prime order in $\mathbb{Z}G$ is conjugate in $\mathbb{Q}G$ to a group element. Theorem 2 gives a classwise centralizer trace retraction.

Proposition 3 establishes the [partial augmentation power property of Margolis and del Río](https://doi.org/10.1016/j.jpaa.2018.12.018) at exponent $n/p$ for every normalized torsion unit $u$ of order $n$ and every prime $p$ dividing $n$. Theorem 1 applied to $u^{n/p}$ singles out the unique class whose fibre sum is one. All other fibre sums vanish.

Section 8 recovers the existence of elements of $G$ of the same order as $u$ when $n=p^a$ ([Cohn and Livingstone, 1965](https://doi.org/10.4153/CJM-1965-058-2)) or $n=p^a q$ ([Li, 2026](https://doi.org/10.5281/zenodo.25159607)), for distinct primes $p,q$ and $a\ge1$. The argument leaves rational conjugacy for higher prime powers unresolved. A [separate preprint by the authors](https://doi.org/10.5281/zenodo.25750530) reports a counterexample of order 231 to equality of the full spectra. No result from that preprint is used here.

## Stage-1 Lean 4 companion

`PrimeOrder-lean4-stage1-v102.tar.gz` contains proofs of **3 of 9** numbered results, namely Lemma 3 (`PrimeOrder.lemma3`), Corollary 4 (`PrimeOrder.corollary4`) and Lemma 7 (`PrimeOrder.lemma7`). Theorems 1–2, Lemmas 5–6 and 8, and Proposition 3 remain partial in Lean. The general deductions of Theorem 1 and Proposition 3 require the existence of the data in `PrimeOrder.ClassSummand`, including the equivariant splitting, the restrictions on projectivity and the stable retraction.

Place the archive beside `main.tex`. From that directory, extract into a fresh subdirectory and check the inventory and scope with Python 3 and Perl's `shasum`.

```sh
mkdir PrimeOrder-stage1
tar -xzf PrimeOrder-lean4-stage1-v102.tar.gz -C PrimeOrder-stage1
(
  cd PrimeOrder-stage1 &&
  shasum -a 256 -c SHA256SUMS &&
  python3 -B check_scope.py ../main.tex
)
```

The checker accepts the original [v1.0.1 source](https://github.com/zxcipo753/prime-order-zassenhaus-conjecture-all-finite-groups/blob/976febccb6f27212f1b20153e56950e605c10b0f/main.tex) and this revision. The nine statements and their line ranges are identical. The original source and replay hashes remain in `verification.json`. The check compares the statements, signatures, manifests, recorded runs and export hashes. For the remaining hypotheses see `SCOPE.md` in the extracted directory. The archive's own README describes how to replay the proofs.

## Independent finite verification

Run the script with Python 3.8 or later. It uses only the standard library.

```sh
python3 verify.py
```

The script checks selected tensor differentials, signs, splices, periodic comparisons and coset actions. It checks rational conjugators, inverse maps and powers for 95 prime-order samples across 11 groups, including 48 nonbasis units. It compares 2,162 class values with direct traces and tests 320 centralizer fixed lattices. On powers of 11 composite-order units it checks 358 class projections and 1,316 cyclic trace sums. Further tests cover cyclic lifting, projected traces, the order-four examples and the formal order-30 rows in $S_8$.

The 23 samples with a norm-rank obstruction to integral conjugacy come from the family $a+(a-1)h\widehat a$ in [V. Bovdi, Oberwolfach Report 55/2007, Problem 4, p. 3231](https://publications.mfo.de/bitstream/handle/mfo/3040/OWR_2007_55.pdf#page=23).

These are finite checks on explicit examples. The universal statements are proved in the paper. Use `python3 verify.py --show` to print the nonbasis samples, conjugators and fixed-lattice data.

## Reproduction

Run `tectonic main.tex` to compile the paper. To check the distributed files before rebuilding, run `shasum -a 256 -c SHA256SUMS.txt`.
