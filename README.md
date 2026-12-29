# Rational Conjugacy of Prime-Order Torsion Units in Integral Group Rings

Qian Peng and Peiwei Wu · December 29, 2026  
[Paper](main.pdf) · [LaTeX source](main.tex) · [Repository](https://github.com/zxcipo753/prime-order-zassenhaus-conjecture-all-finite-groups)

For every finite group $G$, Theorem 1 proves that each normalized unit of prime order in $\mathbb{Z}G$ is conjugate in $\mathbb{Q}G$ to a group element. Theorem 2 gives a classwise centralizer trace retraction. Proposition 3 applies it to the fibres of the power map with exponent $n/p$ for each prime divisor $p$ of the unit order $n$.

Section 8 recovers the occurrence in $G$ of unit orders $p^a$ and $p^a q$ for distinct primes $p,q$. It explains why the same argument leaves general prime-power rational conjugacy and equality of the full order spectra open.

## Companion verification

Run the script with Python 3.8 or later. It uses only the standard library.

```sh
python3 verify.py
```

The script checks selected tensor differentials, signs, splices, periodic comparisons and coset actions. It checks rational conjugators, inverse maps and powers for 95 prime-order samples across 11 groups, including 48 nonbasis units. It compares 2,162 class values with direct traces and tests 320 centralizer fixed lattices. On powers of 11 composite-order units it checks 358 class projections and 1,316 cyclic trace sums. Further tests cover cyclic lifting, projected traces, the order-four examples and the formal order-30 rows in $S_8$.

These are finite checks on explicit examples. The universal statements are proved in the paper. Use `python3 verify.py --show` to print the nonbasis samples, conjugators and fixed-lattice data.

## Reproduction

Run `tectonic main.tex` to compile the paper. To check the distributed files before rebuilding, run `shasum -a 256 -c SHA256SUMS.txt`.
