# The Katowice problem for reduced products of Banach algebras and Banach spaces

**Tomasz Kania** · Jagiellonian University

[Read the paper (PDF)](paper/katowice-reduced-products.pdf) · [LaTeX source](paper/katowice-reduced-products.tex) · [Lean proofs](#lean-proofs)

This repository contains the paper and Lean 4 proofs of two special cases of the Boolean algebra theorem.

Can we recover the size of an infinite set $I$ from the quotient $Q_I = \ell_\infty(I)/c_0(I)$?

As a ring, $Q_I$ remembers $|I|$ through its idempotents. They form the Boolean algebra $\mathcal P(I)/\mathrm{fin}$. The paper asks what happens when the scalars are replaced by a family of algebras, and how much can be recovered from the Banach space structure alone.

## Results in the paper

- **Boolean algebras, §3.** A self-contained adaptation of [V. de Oliveira Rodrigues’s separation argument](https://topologybyexample.com/lean/Theorems/Katowice.html) proves the classical Katowice theorem and extends it to reduced products with $\sigma$-linked factors on the smaller side. A separate argument treats power set factors of arbitrary size.
- **Banach algebras, §§4–5.** Lifting central idempotents recovers the index cardinal for separable unital Banach algebras and other classes in Theorem 1.1. For ultraprime normed algebras the proof uses direct summands of the ring.
- **Banach spaces, §§6–7.** For uncountable $\lambda$, a complemented isomorphic embedding of $Q_\lambda$ into $Q_\omega$ forces $\mathfrak b=\aleph_1$ and $\lambda\leqslant\mathfrak d$. Every bounded linear isomorphism from $Q_\lambda$ onto $Q_\omega$ has distortion at least $3$. For positive isomorphisms the lower bound is $2+\sqrt{5}$.

**Question 8.2 remains open in the paper.** Does ZFC rule out a bounded linear isomorphism between $Q_\omega$ and $Q_{\omega_1}$?

## Lean proofs

The two files use an earlier separation argument. Each rules out an order isomorphism expressed on representatives modulo small supports.

| File and declaration | Statement verified |
| --- | --- |
| [KatBA.lean](KatBA.lean) · `KatowiceBA.not_iso` | Index sets of sizes $\aleph_1$ and $\aleph_0$, modulo finite supports. The larger side has arbitrary non-trivial Boolean factors. Each factor on the countable side has a countable order-dense set. |
| [KatGen.lean](KatGen.lean) · `KatowiceGen.not_quotIso` | For an infinite regular cardinal $\theta$, power set factors over $\theta^+$ and $\theta$, modulo supports of size less than $\theta$. Fibres on the larger side are non-empty and of arbitrary size. The smaller side has at most $\theta$ points in total. |

The extension to linked families, the unrestricted power set case, the reduction to successive cardinals and the analytic results are outside these formalisations.

### Check the proofs

With [elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The toolchain and Lake manifest pin Lean and Mathlib to version 4.30.0.

```sh
lake exe cache get
lake build
```

To inspect the axiom reports directly, run

```sh
lake env lean KatBA.lean
lake env lean KatGen.lean
```

Both files end with `#print axioms`. The two main declarations use only `propext`, `Classical.choice` and `Quot.sound`.

### Build the paper

The bibliography is included in the source. With TeX Live and `latexmk` installed, run

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error katowice-reduced-products.tex
```
