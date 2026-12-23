module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Trace
import StrictStabilityImpl.StrictStability.Undecidable

/-!
# Solution bridge for `StrictStability`

Connects the standalone implementation in `StrictStabilityImpl.StrictStability.Undecidable`
to the audited problem statement in `Challenge.lean`.
-/

@[expose] public noncomputable section

namespace StrictStability

open Filter Topology

/-- Ordered product of elements selected by a finite word `w`, with `wordProd m [] = 1`. -/
def wordProd {A R : Type} [Monoid R] (m : A → R) (w : List A) : R :=
  (w.map m).prod

/-- A family `A` of rational square matrices is *strictly stable* if all finite products decay
uniformly exponentially in the word length. -/
def StrictlyStable {S U : Type} [Fintype U] [DecidableEq U] (A : S → Matrix U U ℚ) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (w : List S) (i j : U),
    |(wordProd A w i j : ℝ)| ≤ C * ρ ^ w.length

/-- A family `A` of rational square matrices is *product-bounded* if all entries of all finite
products are uniformly bounded. -/
def ProductBounded {S U : Type} [Fintype U] [DecidableEq U] (A : S → Matrix U U ℚ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (w : List S) (i j : U), |(wordProd A w i j : ℝ)| ≤ C

/-- Maximum induced `ℓ_∞` (row-sum) norm among all length-`n` products from `A`. -/
def largestRow {S U : Type} [Fintype U] [DecidableEq U] (A : S → Matrix U U ℚ) (n : ℕ) : ℝ :=
  sSup (Set.range fun x : (Fin n → S) × U =>
    ∑ j : U, |(wordProd A (List.ofFn x.1) x.2 j : ℝ)|)

/-- The Rota–Strang joint spectral radius `limsup_{n → ∞} (largestRow A n) ^ (1 / n)`. -/
def jointSpectralRadius {S U : Type} [Fintype U] [DecidableEq U]
    (A : S → Matrix U U ℚ) : ℝ :=
  limsup (fun n : ℕ => largestRow A n ^ ((n : ℝ)⁻¹)) atTop

/-- Canonical nested-list representation of a finite family of rational matrices by reduced
numerator-denominator pairs. -/
abbrev Table := List (List (List (ℤ × ℕ)))

/-- Reduced numerator-denominator encoding of a rational number. -/
def fraction (q : ℚ) : ℤ × ℕ := (q.num, q.den)

/-- Canonical reduced-fraction table encoding a finite family `A` of `d × d` rational matrices. -/
def table {k d : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) : Table :=
  List.ofFn fun e => List.ofFn fun i => List.ofFn fun j => fraction (A e i j)

/-- Standard halting predicate: the `n`-th unary partial recursive code halts on input `0`. -/
def halts (n : ℕ) : Prop :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom

/-- The strict joint spectral radius threshold `< 1` is equivalent to strict stability. -/
theorem radius_iff {S U : Type} [Fintype U] [DecidableEq U] (A : S → Matrix U U ℚ)
    [Fintype S] [Nonempty S] [Nonempty U] :
    jointSpectralRadius A < 1 ↔ StrictlyStable A :=
  StrictStabilityImpl.StrictStability.radius_iff A

/-- A primitive recursive reduction from the halting set to strict stability of product-bounded
rational matrix families of fixed cardinality `k > 0`. -/
theorem halting_reduction :
    ∃ (k : ℕ) (f : ℕ → Table), 0 < k ∧ Primrec f ∧
      ∀ n : ℕ, ∃ (d : ℕ) (A : Fin k → Matrix (Fin d) (Fin d) ℚ),
        0 < d ∧ f n = table A ∧ ProductBounded A ∧ (StrictlyStable A ↔ halts n) :=
  StrictStabilityImpl.StrictStability.halting_reduction

/-- Even on product-bounded rational matrix families, there is no semidecision procedure for the
critical equality `jointSpectralRadius A = 1`. -/
theorem boundary_not_re :
    ¬ ∃ p : Table → Prop, REPred p ∧ ∀ (k d : ℕ), 0 < k → 0 < d →
      ∀ A : Fin k → Matrix (Fin d) (Fin d) ℚ, ProductBounded A →
        (p (table A) ↔ jointSpectralRadius A = 1) :=
  StrictStabilityImpl.StrictStability.boundary_not_re

/-- The strict joint spectral radius threshold `jointSpectralRadius A < 1` is undecidable, even
under the promise that all matrix products are uniformly bounded. -/
theorem joint_spectral_radius_undecidable :
    ¬ ∃ test : Table → Bool, Computable test ∧ ∀ (k d : ℕ), 0 < k → 0 < d →
      ∀ A : Fin k → Matrix (Fin d) (Fin d) ℚ, ProductBounded A →
        (test (table A) = true ↔ jointSpectralRadius A < 1) :=
  StrictStabilityImpl.StrictStability.joint_spectral_radius_undecidable

/-- No algorithm decides uniform exponential stability under arbitrary switching for nonempty
finite families of rational square matrices of positive dimension. -/
theorem strict_stability_undecidable :
    ¬ ∃ test : Table → Bool, Computable test ∧ ∀ (k d : ℕ), 0 < k → 0 < d →
      ∀ A : Fin k → Matrix (Fin d) (Fin d) ℚ, test (table A) = true ↔ StrictlyStable A :=
  StrictStabilityImpl.StrictStability.strict_stability_undecidable

end StrictStability
