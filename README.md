# Distinct products of polynomial values in short intervals

**[Erdős and Turk, Problem 1 (1984)](https://users.renyi.hu/~p_erdos/1984-17.pdf#page=24)**

Erdős and Turk asked whether their interval for distinct products of polynomial values could be made longer in degree greater than one. [Theorem 1](paper/products.pdf) shows that the width can grow like the square of their bound.

For $F(n)=n^2+n+1$, two disjoint pairs give the same product.

$$
F(2)F(16)=7\cdot273=1911=21\cdot91=F(4)F(9).
$$

How wide must an interval of large integers be to contain two different subsets with equal products? The subsets may have different sizes, and both sizes may grow.

## The result

Fix a nonconstant irreducible polynomial $F$ with integer coefficients. There is a constant $c_F>0$ such that for all sufficiently large integers $x$ and all integers $D$ with

$$
0\le D\le c_F\left(\frac{\log x}{\log\log x}\right)^2,
$$

the $2^{D+1}$ subsets of $\lbrace x,x+1,\ldots,x+D\rbrace$ give **$2^{D+1}$ distinct products** of values of $F$.

Erdős and Turk obtained a constant times $\log x/\log\log x$ for polynomials. They reached the squared scale for $F(n)=n$. The theorem gives that scale in every positive degree.

## Why distances matter

Suppose two products agree. Cancel the inputs they share. A single remaining factor on one side divides the product on the other, forcing the other side to contain many factors.

To bound the common product from above, mark the inputs whose values are divisible by a given prime power. The distances from the first mark to the others are all distinct.

![Inputs 2, 4, 9 and 16 give values 7, 21, 91 and 273. For 3 the gap is 12, for 7 the gaps are 2, 7 and 14, and for 13 the gap is 7.](paper/distances.svg)

In the example, two pairs are seven apart. Measuring from 2 counts the gap of seven only once in the middle row.

For each distance $h$, the absolute resultant of $F(X)$ and $F(X+h)$ is divisible by every $\gcd(F(i),F(i+h))$. Counting the marks over all prime powers shows that the common product divides the product of these $D$ resultants. [Section 2](paper/products.pdf#page=2) combines the two bounds.

## Lean proof

The [formal proof of Theorem 1](proofs/EtProof.lean#L102) uses Lean 4 and Mathlib. Lean, con-ron and NanoDa checked the [solution](Solution.lean#L14) against the [independent statement](Challenge.lean#L18). The [verification guide](verification/README.md) explains how to repeat the comparison.

```bash
lake exe cache get
lake build Solution
```

[Theorem 2](paper/products.pdf#page=4), proved on paper, gives distinct absolute products for **every nonconstant real polynomial** with $c=4/(\pi\log 2)^2$. Only the threshold for $x$ depends on the polynomial.

Rahil Banthia · [Paper](paper/products.pdf) · [LaTeX](paper/products.tex) · [Apache 2.0](LICENSE)
