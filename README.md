# Rational Conjugacy of Prime-Order Torsion Units in Integral Group Rings

Qian Peng and Peiwei Wu · December 29, 2026  
[Paper](main.pdf) · [LaTeX source](main.tex) · [Repository](https://github.com/zxcipo753/prime-order-zassenhaus-conjecture-all-finite-groups)

For every finite group $G$, Theorem 1 proves that each normalized unit of prime order in $\mathbb{Z}G$ is conjugate in $\mathbb{Q}G$ to a group element. Theorem 2 gives a classwise centralizer trace retraction.

Proposition 3 establishes the [partial augmentation power property of Margolis and del Río](https://doi.org/10.1016/j.jpaa.2018.12.018) at exponent $n/p$ for every normalized torsion unit $u$ of order $n$ and every prime $p$ dividing $n$. Theorem 1 applied to $u^{n/p}$ singles out the unique class whose fibre sum is one. All other fibre sums vanish.

Section 8 recovers the existence of elements of $G$ of the same order as $u$ when $n=p^a$ ([Cohn and Livingstone, 1965](https://doi.org/10.4153/CJM-1965-058-2)) or $n=p^a q$ ([Li, 2026](https://doi.org/10.5281/zenodo.25159607)), for distinct primes $p,q$ and $a\ge1$. General prime-power rational conjugacy and equality of the full order spectra remain open.

## Companion verification

Run the script with Python 3.8 or later. It uses only the standard library.

```sh
python3 verify.py
```

The script checks selected tensor differentials, signs, splices, periodic comparisons and coset actions. It checks rational conjugators, inverse maps and powers for 95 prime-order samples across 11 groups, including 48 nonbasis units. It compares 2,162 class values with direct traces and tests 320 centralizer fixed lattices. On powers of 11 composite-order units it checks 358 class projections and 1,316 cyclic trace sums. Further tests cover cyclic lifting, projected traces, the order-four examples and the formal order-30 rows in $S_8$.

The 23 samples with a norm-rank obstruction to integral conjugacy come from the family $a+(a-1)h\widehat a$ in [V. Bovdi, Oberwolfach Report 55/2007, Problem 4, p. 3231](https://publications.mfo.de/bitstream/handle/mfo/3040/OWR_2007_55.pdf#page=23).

These are finite checks on explicit examples. The universal statements are proved in the paper. Use `python3 verify.py --show` to print the nonbasis samples, conjugators and fixed-lattice data.

## Reproduction

Run `tectonic main.tex` to compile the paper. To check the distributed files before rebuilding, run `shasum -a 256 -c SHA256SUMS.txt`.
