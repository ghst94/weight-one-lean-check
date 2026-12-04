/-
  PATCHED COPY: identical to the original except the binder `λ` in
  paired_mode_norm_sq is renamed to `l` (and `hλ` to `hl`), since `λ` is a Lean 4 keyword.
  WeightOneCoreSupersymmetry.lean — UNTESTED starter, not a verification certificate.
  Target: lsernau/grh-lean, grh-compact, commit 72fead10.
  Build original project first, then: lake env lean WeightOneCoreSupersymmetry.lean
  Revised companion: scalar pairing, finite Ward identity and tensor scaling.
  This imports the published arithmetic theorem. It does NOT formalize the
  explicit formula, Hilbert completion, physical branes, or full manuscript.
  No new axioms or admitted lemmas are declared in this file.
  These are finite algebraic checks, not a formalization of the full brane theory.
-/
import Main
import Mathlib

namespace TateWeightOne
open scoped BigOperators

/-- Scalar form of the two-sided weight criterion. -/
theorem realPart_of_two_sided_weight (b : ℝ)
    (h : ∀ t : ℝ, Real.exp (b * t) ≤ Real.exp (t / 2)) :
    b = 1 / 2 := by
  have hpos : b * (1 : ℝ) ≤ (1 : ℝ) / 2 :=
    Real.exp_le_exp.mp (h 1)
  have hneg : b * (-1 : ℝ) ≤ (-1 : ℝ) / 2 :=
    Real.exp_le_exp.mp (h (-1))
  linarith

/-- Imported primitive Dirichlet theorem implies the scalar weight law. -/
theorem primitive_zero_weight (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) (hp : χ.IsPrimitive)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) (t : ℝ) :
    Real.exp (s.re * t) = Real.exp (t / 2) := by
  have hr : s.re = 1 / 2 :=
    LFunction_eq_zero_re_of_isPrimitive N χ hp s h0 h1 hz
  rw [hr]
  congr 1
  ring

/-- Finite positive Weil sample sum in real squared coordinates. -/
theorem finite_sample_nonnegative {ι : Type*} (S : Finset ι)
    (m x y : ι → ℝ) (hm : ∀ i ∈ S, 0 ≤ m i) :
    0 ≤ ∑ i ∈ S, m i * (x i ^ 2 + y i ^ 2) := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (hm i hi) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Finite relative error comparison, in the original source norm squared. -/
theorem relative_error_lower_bound (c g e δ r : ℝ)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (he : -δ * r ≤ e) :
    -δ * r ≤ c + g + e := by
  linarith


/-- Eleven-dimensional massless polarization count, and its IIA branching. -/
theorem multiplet_count : (44 : ℕ) + 84 = 128 := by decide

theorem iia_multiplet_count : (35 : ℕ) + 8 + 1 + 56 + 28 =
    56 + 56 + 8 + 8 := by decide

/-- Scalar norm form of the positive-energy supersymmetric pairing.
    The Hilbert adjoint/eigenvector argument supplies hpair in the paper. -/
theorem paired_mode_norm_sq (l b f : ℝ) (hl : 0 < l)
    (hpair : f ^ 2 = l * b ^ 2) : f ^ 2 / l = b ^ 2 := by
  apply (div_eq_iff (ne_of_gt hl)).2
  rw [hpair]
  ring

/-- Compression of a Q-exact metric variation in a finite coordinate model.
    The two annihilation assumptions express Qy = 0 and Q* x = 0
    after taking the corresponding matrix elements. -/
theorem harmonic_ward_compression {ι : Type*} (S : Finset ι)
    (x qby bqy : ι → ℝ)
    (hleft : ∑ i ∈ S, x i * qby i = 0)
    (hright : ∀ i ∈ S, bqy i = 0) :
    ∑ i ∈ S, x i * (qby i + bqy i) = 0 := by
  calc
    (∑ i ∈ S, x i * (qby i + bqy i)) = ∑ i ∈ S, x i * qby i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hright i hi, add_zero]
    _ = 0 := hleft

/-- The squared half-weight scalar is exactly the weight-one metric factor. -/
theorem squared_half_weight (t : ℝ) : Real.exp (t / 2) ^ 2 = Real.exp t := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Finite replica scaling: multiply two scalar half-weight factors. -/
theorem tensor_weight_add (r s t : ℝ) :
    Real.exp (r * t / 2) * Real.exp (s * t / 2) =
    Real.exp ((r + s) * t / 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- A projected norm remains nonnegative after compression to coefficients.
    Here the relative Gram is represented by the real and imaginary parts
    of the projected vector. No equality with the Weil form is asserted. -/
theorem relative_gram_nonnegative {ι : Type*} (S : Finset ι)
    (x y : ι → ℝ) : 0 ≤ ∑ i ∈ S, (x i ^ 2 + y i ^ 2) := by
  exact Finset.sum_nonneg (fun i _ => add_nonneg (sq_nonneg (x i)) (sq_nonneg (y i)))

end TateWeightOne

#print axioms TateWeightOne.realPart_of_two_sided_weight
#print axioms TateWeightOne.primitive_zero_weight
#print axioms TateWeightOne.finite_sample_nonnegative
#print axioms TateWeightOne.relative_error_lower_bound

#print axioms TateWeightOne.multiplet_count
#print axioms TateWeightOne.iia_multiplet_count
#print axioms TateWeightOne.paired_mode_norm_sq
#print axioms TateWeightOne.harmonic_ward_compression
#print axioms TateWeightOne.squared_half_weight
#print axioms TateWeightOne.tensor_weight_add
#print axioms TateWeightOne.relative_gram_nonnegative
