# Undecidability of Strict Stability for Finite Families of Rational Matrices

Standalone Lean 4 (`v4.35.0`) formalization over Mathlib proving that strict stability—equivalently, the strict Rota–Strang joint spectral radius inequality $\widehat{\rho}(\mathcal{A}) < 1$—is undecidable for nonempty finite families of rational square matrices of positive dimension, even under the uniform product-boundedness promise, and that the critical boundary $\widehat{\rho}(\mathcal{A}) = 1$ is not recursively enumerable.

This settles negatively the uniform all-dimensions formulation (Jungers 2009, §2.2.3, Open Question 1) of the decidability problem posed as Open Problem 2 by Blondel and Tsitsiklis (1999).

## Audited Problem Statement (`Challenge.lean`)

`Challenge.lean` imports only Mathlib and defines nine audited concepts in namespace `StrictStability`:

- `wordProd`: ordered matrix product `A (w₀) * ... * A (w_{m-1})` (with `wordProd m [] = 1`).
- `StrictlyStable`: existence of `C > 0` and `0 < ρ < 1` with `|(wordProd A w i j : ℝ)| ≤ C * ρ ^ w.length` for all words `w` and indices `i, j`.
- `ProductBounded`: existence of `C > 0` with `|(wordProd A w i j : ℝ)| ≤ C` for all words `w` and indices `i, j`.
- `largestRow`: maximum induced $\ell_\infty$ row-sum norm over all length-`n` products from `A`.
- `jointSpectralRadius`: the Rota–Strang joint spectral radius $\limsup_{n \to \infty} (\mathrm{largestRow}(A, n))^{1/n}$.
- `Table`, `fraction`, `table`: canonical reduced-fraction serialization `List (List (List (ℤ × ℕ)))` of a finite rational matrix family.
- `halts`: standard halting predicate on input `0` for Mathlib's `Nat.Partrec.Code` enumeration.

It states five audited theorems (all listed in `comparator.json`):

1. `StrictStability.radius_iff`: `jointSpectralRadius A < 1 ↔ StrictlyStable A`.
2. `StrictStability.halting_reduction`: there exist a fixed `k > 0` and a primitive recursive map `f : ℕ → Table` such that for every `n`, `f n = table A` for a product-bounded family `A` of `k` rational `d × d` matrices (`d > 0`) satisfying `StrictlyStable A ↔ halts n`.
3. `StrictStability.boundary_not_re`: no recursively enumerable predicate on `Table` recognizes `jointSpectralRadius A = 1` across product-bounded rational matrix families.
4. `StrictStability.joint_spectral_radius_undecidable`: no computable Boolean function on `Table` decides `jointSpectralRadius A < 1` across product-bounded rational matrix families.
5. `StrictStability.strict_stability_undecidable`: no computable Boolean function on `Table` decides `StrictlyStable A` across nonempty finite families of rational square matrices of positive dimension.

## Proof Overview

The proof combines three modular ingredients formalized across 91 internal modules under `StrictStabilityImpl/`:

1. **Rational paperfolding matrix clock (`StrictStabilityImpl/StrictStability/`)**: Adapting a complex $2 \times 2$ folding identity and odd-order root-of-unity filter from Du (`hexagon:2612.02259v1`), we build a Galois-invariant rational trace series of finite Hankel rank. A coefficientwise scalar-descent argument over $\mathbb{Q}$—adapting the linear-functional argument in module `P.Elimination.W.WittEliminationScalarDescent` of the Alpöge–Anonymous–Claude Lean proof suite (community reading edition commit `42c14b6b850563f3ebbe22978c8aaa9965999cd9`; verification archive `AndrewVSutherland/alpoge-anon-claude@91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14`) from Witt-polynomial substitution to word-indexed interpolation—together with a generalized Hankel inverse yields a single pair of rational matrices whose product norms stay uniformly bounded while enforcing arbitrarily long $2$-adic paperfolding words.
2. **Bounded-speed multi-wire controller and counter-machine compilation (`StrictStabilityImpl/Core/NumberTheory/SingleFold/` and `StrictStabilityImpl/StrictStability/`)**: Using Mathlib's `Nat.Partrec.Code` halting predicate and counter-machine compilation (adapted from `openai/math` commit `0a7d702b` under Apache-2.0), we build a fixed bounded-speed controller whose synchronized $2$-adic clocks implement a binary-tree register layout simulating a universal counter machine, encoding the input `n` via a single periodic counter of length $2^{2^n}$.
3. **Tensor payload routing, compactness, and primitive recursive tabulation**: Tensoring wire payloads over the controller's phase graph gives a product-bounded rational family of fixed cardinality `k` and dimension $2^{2^n} \cdot q$. Simultaneous multi-wire extraction and Tychonoff compactness show non-decay is equivalent to an infinite non-halting run, while finite-address lookup makes the table encoding primitive recursive in `n`.

## Scope and Limitations

- **Variable dimension**: The reduction keeps the number of matrices `k` fixed while the dimension $d_n$ grows with the input `n`. The fixed-dimension decidability problem (Blondel–Tsitsiklis 1999, Open Problem 2 for fixed $(n, m)$) remains open and is out of scope.
- **Background prose not formalized**: Norm independence of $\widehat{\rho}$, the Berger–Wang formula, semidecidability of $\widehat{\rho}(\mathcal{A}) < 1$, and the non-constructive deduction of rational counterexamples to the Lagarias–Wang finiteness conjecture are external literature context and are not proved in Lean here.

## Verification and Trust Boundary

- Lean toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.
- Zero `sorry` outside `Challenge.lean`, zero `axiom`, zero `implemented_by`, zero `native_decide`, zero `_private` constants in `Challenge.lean`.
- All five headline theorems depend strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Finite combinatorial checks (such as the $2^9 = 512$ length-9 window inequalities in `Windows.lean`) are verified inside the Lean kernel via `decide +kernel`.
- Build and verify: `lake build Challenge Solution`.

## Provenance and Licensing

- Licensed under the **Apache License, Version 2.0** (see `LICENSE` and `NOTICE`).
- Adapted from `tomato414941/truth-mines` (`TruthMines/StrictStability/` at commit `c3d9c5342b8005abd34445013114083a27ce1202`; companion manuscript `papers/strict-stability-undecidable` at commit `8d61d7d50086dc0961f79da4481923595c40e082`).
- The 26 supporting modules under `StrictStabilityImpl/Core/NumberTheory/SingleFold/` are adapted from `openai/math` (commit `0a7d702b`, Apache-2.0) and retain their per-file `SPDX-License-Identifier: Apache-2.0` headers.
- Human sponsor, responsible maintainer, and submitter: **Toru Tanaka** (ORCID `0009-0000-1892-9641`). AI systems (OpenAI Codex, Google Gemini, Anthropic Claude) were used across proof discovery, Lean 4 formalization, manuscript drafting, and standalone packaging/auditing; no human claims independent authorship or line-by-line human verification of the mathematical proof beyond machine-checked kernel verification.
