import Main
import Mathlib

/-!
# WeightOneDeligneHoltz.lean
Companion to M. Rios, *Weight-One Purity and Arithmetic String Scattering*,
27-page Holtz-refined revision, 4 December 2026.
Includes Olga Holtz, arXiv:2612.03144v1, alongside the Adriazola route.
Dyonica Institute for Condensed Matter and Quantum Gravity.

## Build and audit
Target: https://github.com/lsernau/grh-lean
Commit: 72fead102f663d5c7a407964a13dc0cf9d977207
Project: grh-compact; use its pinned Lean and Mathlib versions.
After building that project, copy this file into its root and run:
    lake env lean WeightOneDeligneHoltz.lean
The imported declarations were checked against src/Statements.lean and
src/Main.lean at that commit. The scripts in THIS file have NOT been run
through Lean here. No new axioms, admitted proofs, or fabricated audit logs.

## Logical scope
Sections 1–2: scalar amplification/reflection and the final arithmetic
inequalities of Adriazola's Theorem 12.1 and Proposition 2.1. The deep
construction hypotheses A–C, two-cutoff identity, zero-free twist selection
and Landau argument are not formalized here.
Section 4: actual complex exponentials on the subtype of primitive Dirichlet
zeros, finite Weil sample sums, and the scaling of convergent infinite
weighted sample sums. AC is an imported theorem, not a new axiom.
Additional Holtz module: finite log-exterior and signed volume inequalities,
cutoff normalization, fourth-power Jacobian/error/exponent algebra, and
finite sampled sums; the analytic quadrature, large sieve, Landau theorem,
actual automorphic product formula and estimate (A) remain unformalized.
The separate RH criterion is not used to assume Dirichlet GRH.
Sections 7–11: additive winding grading, elementary real polarization,
relative norm inequalities and finite supersymmetric identities. They are
not assertions about an interacting M-theory solution.
The explicit formula, zero counting, density of Mellin samples, strong
continuity of the completed Hilbert group, Hilbert tensor products and the
microscopic theta/BRST comparison are outside this companion's scope.
In particular this is not a new independent proof of GRH or a verification
certificate for the entire manuscript. The #print axioms commands are audit
hooks for the eventual kernel run.
-/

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
theorem paired_mode_norm_sq (lam b f : ℝ) (hlam : 0 < lam)
    (hpair : f ^ 2 = lam * b ^ 2) : f ^ 2 / lam = b ^ 2 := by
  apply (div_eq_iff (ne_of_gt hlam)).2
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

/-- Deligne-style fundamental estimate: a fixed error is removed by
    arbitrary positive integer amplification. No hypothesis about L-functions. -/
theorem amplification_upper (b c : ℝ) (hc : 0 ≤ c)
    (h : ∀ r : ℕ, 0 < r → (r : ℝ) * b ≤ (r : ℝ) / 2 + c) :
    b ≤ 1 / 2 := by
  by_contra! hb
  have hgap : 0 < b - 1 / 2 := by linarith
  obtain ⟨r, hr⟩ := exists_nat_gt (c / (b - 1 / 2))
  have hq : 0 ≤ c / (b - 1 / 2) := div_nonneg hc (le_of_lt hgap)
  have hrpos : 0 < r := by
    by_contra! hn
    have hz : r = 0 := Nat.eq_zero_of_le_zero hn
    subst r
    norm_num at hr
    linarith
  have hstrict : c < (r : ℝ) * (b - 1 / 2) :=
    (div_lt_iff₀ hgap).mp hr
  have hbound := h r hrpos
  linarith [show (r : ℝ) * (b - 1 / 2) = (r : ℝ) * b - (r : ℝ) / 2 by ring]

/-- Apply the same estimate to the reflected resonance. Lemma 1.1. -/
theorem amplification_weight (b c : ℝ) (hc : 0 ≤ c)
    (h : ∀ r : ℕ, 0 < r → (r : ℝ) * b ≤ (r : ℝ) / 2 + c)
    (href : ∀ r : ℕ, 0 < r → (r : ℝ) * (1 - b) ≤ (r : ℝ) / 2 + c) :
    b = 1 / 2 := by
  have h₁ := amplification_upper b c hc h
  have h₂ := amplification_upper (1 - b) c hc href
  linarith

/-- A--C imply the scalar determinant estimate (Lemma 2.1).
    R is the product m*rem; coverage has already given d/2 ≤ n.
    A--C themselves are quoted arithmetic inputs, not proved by this lemma. -/
theorem determinant_estimate (n d h E δ c R : ℝ)
    (hd : 0 < d) (hcov : d / 2 ≤ n) (hnd : n ≤ d)
    (hh : 0 ≤ h) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hA : c ≤ n * (h - R + E))
    (hC : d * (h - 3 * E) ≤ c + 2 * δ) :
    R ≤ 7 * E + 4 * δ / d := by
  have hn : 0 < n := by linarith
  have hd₂ : d ≤ 2 * n := by linarith
  have hmain := mul_le_mul_of_nonneg_right hnd hh
  have herr := mul_le_mul_of_nonneg_right hd₂ hE
  have hbound : n * R ≤ 7 * n * E + 2 * δ := by
    nlinarith only [hA, hC, hmain, herr]
  have hq : 0 ≤ δ / d := div_nonneg hδ (le_of_lt hd)
  have hqeq : d * (δ / d) = δ := by
    field_simp [ne_of_gt hd] <;> ring
  have hden := mul_le_mul_of_nonneg_right hd₂ hq
  have htarget : n * R ≤ n * (7 * E + 4 * (δ / d)) := by
    nlinarith only [hbound, hqeq, hden]
  by_contra! hbad
  have hstrict := mul_lt_mul_of_pos_left hbad hn
  have heq : 4 * δ / d = 4 * (δ / d) := by ring
  rw [heq] at hstrict
  exact (not_lt_of_ge htarget) hstrict

/-- In the two-coordinate block of a hypothetical off-line pair, the
    antisymmetric direction has negative sign. Coordinates alone do not
    isolate a pair in the full Weil form. -/
theorem reflected_pair_identity (m ar ai br bi : ℝ) :
    2 * m * (ar * br + ai * bi) =
      m / 2 * ((ar + br)^2 + (ai + bi)^2 - (ar - br)^2 - (ai - bi)^2) := by
  ring

theorem reflected_pair_negative (m : ℝ) (hm : 0 < m) :
    2 * m * ((1 : ℝ) * (-1) + 0 * 0) < 0 := by nlinarith

/-- A right-half zero would give an amplified centered scalar mode. -/
theorem off_line_amplification (b t : ℝ) (hb : 1 / 2 < b) (ht : 0 < t) :
    1 < Real.exp ((b - 1 / 2) * t) := by
  have hpos : 0 < (b - 1 / 2) * t := mul_pos (sub_pos.mpr hb) ht
  have he := Real.exp_lt_exp.mpr hpos
  simpa only [Real.exp_zero] using he

/-- The imported primitive zero theorem gives marginal centered amplitude. -/
theorem primitive_zero_marginal (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) (hp : χ.IsPrimitive)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) (t : ℝ) :
    Real.exp ((s.re - 1 / 2) * t) = 1 := by
  have hr : s.re = 1 / 2 :=
    LFunction_eq_zero_re_of_isPrimitive N χ hp s h0 h1 hz
  rw [hr, sub_self, zero_mul, Real.exp_zero]

/-- A finite Weil sample sum has the weight-one norm scaling when every
    centered sample is rotated isometrically. Hypothesis hrot encodes that
    coordinate identity, not the full analytic Hilbert-space theorem. -/
theorem finite_weil_weight {ι : Type*} (S : Finset ι)
    (m x y x' y' : ι → ℝ) (t : ℝ)
    (hrot : ∀ i ∈ S, x' i ^ 2 + y' i ^ 2 = x i ^ 2 + y i ^ 2) :
    (∑ i ∈ S, m i * ((Real.exp (t / 2) * x' i)^2 +
      (Real.exp (t / 2) * y' i)^2)) =
      Real.exp t * (∑ i ∈ S, m i * (x i ^ 2 + y i ^ 2)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = Real.exp (t / 2)^2 * (m i * (x' i ^ 2 + y' i ^ 2)) := by ring
    _ = Real.exp t * (m i * (x i ^ 2 + y i ^ 2)) := by
      rw [squared_half_weight, hrot i hi]


/-- Adriazola, Theorem 12.1: the final scalar comparison on a common datum.
    R = m*T_D, V = f*a*(log b)^4, J is the normalized index allowance.
    A, B, C and J <= 30*V are explicit inputs, not new axioms. -/
theorem adriazola_determinant (n d H V J c R : ℝ)
    (hd : 0 < d) (hcov : d / 2 ≤ n) (hnd : n ≤ d)
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hJ : J ≤ 30 * V)
    (hA : c ≤ n * (H - R + V))
    (hC : d * (H - 3 * V) ≤ c + 2 * d * J) :
    R ≤ 128 * V := by
  have hn : 0 < n := by linarith
  have hd₂ : d ≤ 2 * n := by linarith
  have hmain := mul_le_mul_of_nonneg_right hnd hH
  have hvol := mul_le_mul_of_nonneg_right hnd hV
  have hcost := mul_le_mul_of_nonneg_left hJ (le_of_lt hd)
  have hdV := mul_le_mul_of_nonneg_right hd₂ hV
  have hbound : n * R ≤ n * (128 * V) := by
    nlinarith only [hA, hC, hmain, hvol, hcost, hdV]
  by_contra! hbad
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left hbad hn)

/-- Normalized form of Proposition 2.1 and Corollary 2.2.
    t = T_D/(a*B), k = A/B, C = phi(Q)*(log b)^6/m.
    The actual number-theoretic two-cutoff identity and determinant
    estimate supply hidentity and hdet. -/
theorem two_cutoff_bound (R RQ Rone t k L C : ℝ)
    (hk : 0 ≤ k) (hkL : k ≤ L)
    (hidentity : t = R - RQ + k * Rone)
    (hdet : t ≤ C) :
    R ≤ C + |RQ| + L * |Rone| := by
  have hq : RQ ≤ |RQ| := le_abs_self RQ
  have hone : -Rone ≤ |Rone| := neg_le_abs Rone
  have hkone := mul_le_mul_of_nonneg_left hone hk
  have hLone := mul_le_mul_of_nonneg_right hkL (abs_nonneg Rone)
  nlinarith only [hidentity, hdet, hq, hkone, hLone]


/-! ## Complex resonance evolution and the actual Dirichlet zero subtype
The positive spectral model is defined after AC. It is distinct from the
zero-independent relative adelic complex and from the physical plumbing.
-/

noncomputable def resonance (rho : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * rho)

noncomputable def centeredResonance (rho : ℂ) (t : ℝ) : ℂ :=
  resonance (rho - (1 / 2 : ℂ)) t

/-- The envelope of a complex resonance, not a real-only ansatz. -/
theorem resonance_norm (rho : ℂ) (t : ℝ) :
    ‖resonance rho t‖ = Real.exp (t * rho.re) := by
  simp [resonance, Complex.norm_exp, Complex.mul_re]

theorem centered_resonance_norm (rho : ℂ) (t : ℝ) :
    ‖centeredResonance rho t‖ = Real.exp (t * (rho.re - 1 / 2)) := by
  rw [centeredResonance, resonance_norm]
  congr 1
  norm_num [Complex.sub_re, Complex.div_re, Complex.normSq_apply] <;> ring

/-- Right of the line: amplification at every positive logarithmic time. -/
theorem right_resonance_grows (rho : ℂ) (t : ℝ)
    (hr : 1 / 2 < rho.re) (ht : 0 < t) :
    1 < ‖centeredResonance rho t‖ := by
  rw [centered_resonance_norm]
  have h : Real.exp 0 < Real.exp (t * (rho.re - 1 / 2)) :=
    Real.exp_lt_exp.mpr (mul_pos ht (sub_pos.mpr hr))
  simpa only [Real.exp_zero] using h

/-- Left of the line: decay at every positive logarithmic time. -/
theorem left_resonance_decays (rho : ℂ) (t : ℝ)
    (hr : rho.re < 1 / 2) (ht : 0 < t) :
    ‖centeredResonance rho t‖ < 1 := by
  rw [centered_resonance_norm]
  have h : Real.exp (t * (rho.re - 1 / 2)) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (mul_neg_of_pos_of_neg ht (sub_neg.mpr hr))
  simpa only [Real.exp_zero] using h

/-- Reflection is used only at the level of real parts here. The analytic
    functional equation giving the reflected zero belongs to the paper. -/
theorem reflected_envelope (b t : ℝ) :
    Real.exp ((b - 1 / 2) * t) *
      Real.exp (((1 - b) - 1 / 2) * t) = 1 := by
  rw [← Real.exp_add]
  rw [show (b - 1 / 2) * t + ((1 - b) - 1 / 2) * t = 0 by ring]
  exact Real.exp_zero

/-- All distinct nontrivial zeros of a given character; multiplicities
    belong to the positive weight function, not to independent copies. -/
abbrev ZeroIndex {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N) :=
  {rho : ℂ // 0 < rho.re ∧ rho.re < 1 ∧
    DirichletCharacter.LFunction chi rho = 0}

/-- The only external deep arithmetic input used here. -/
theorem zero_index_pure {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hp : chi.IsPrimitive)
    (rho : ZeroIndex chi) : (rho : ℂ).re = 1 / 2 := by
  exact LFunction_eq_zero_re_of_isPrimitive N chi hp rho.val
    rho.property.1 rho.property.2.1 rho.property.2.2

/-- Centered evolution of every actual zero is marginal. -/
theorem ac_complex_marginal {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hp : chi.IsPrimitive)
    (rho : ZeroIndex chi) (t : ℝ) :
    ‖centeredResonance rho.val t‖ = 1 := by
  rw [centered_resonance_norm, zero_index_pure chi hp rho]
  simp

/-- The degree-one action on the spectral coordinate functions. -/
noncomputable def scaleSamples {ι : Type*} (rho : ι → ℂ)
    (t : ℝ) (x : ι → ℂ) : ι → ℂ :=
  fun i => resonance (rho i) t * x i

theorem scaleSamples_zero {ι : Type*} (rho : ι → ℂ) (x : ι → ℂ) :
    scaleSamples rho 0 x = x := by
  funext i
  simp [scaleSamples, resonance]

theorem scaleSamples_add {ι : Type*} (rho : ι → ℂ)
    (t u : ℝ) (x : ι → ℂ) :
    scaleSamples rho (t + u) x = scaleSamples rho t (scaleSamples rho u x) := by
  funext i
  simp only [scaleSamples, resonance, Complex.ofReal_add, add_mul,
    Complex.exp_add, mul_assoc]

/-- One weighted squared sample scales exactly by e^t, for pure exponents. -/
theorem sample_weight {ι : Type*} (rho : ι → ℂ) (m : ι → ℝ)
    (hpure : ∀ i, (rho i).re = 1 / 2) (t : ℝ) (x : ι → ℂ) (i : ι) :
    m i * ‖scaleSamples rho t x i‖ ^ 2 =
      Real.exp t * (m i * ‖x i‖ ^ 2) := by
  simp only [scaleSamples, norm_mul, resonance_norm, hpure]
  rw [show t * (1 / 2 : ℝ) = t / 2 by ring]
  rw [mul_pow, squared_half_weight]
  ring

/-- Finite positive weighted samples, without assuming any rotation identity. -/
theorem complex_finite_weight {ι : Type*} (S : Finset ι)
    (rho : ι → ℂ) (m : ι → ℝ) (hpure : ∀ i, (rho i).re = 1 / 2)
    (t : ℝ) (x : ι → ℂ) :
    (∑ i ∈ S, m i * ‖scaleSamples rho t x i‖ ^ 2) =
      Real.exp t * (∑ i ∈ S, m i * ‖x i‖ ^ 2) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => sample_weight rho m hpure t x i)

/-- Nonnegativity of the finite spectral norm for nonnegative weights. -/
theorem complex_finite_positive {ι : Type*} (S : Finset ι)
    (m : ι → ℝ) (x : ι → ℂ) (hm : ∀ i ∈ S, 0 ≤ m i) :
    0 ≤ ∑ i ∈ S, m i * ‖x i‖ ^ 2 := by
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (hm i hi) (sq_nonneg _))

/-- Every retained coordinate has its weighted square bounded by the
    entire finite norm. This is the finite continuity estimate. -/
theorem finite_evaluation_bound {ι : Type*} (S : Finset ι)
    (m : ι → ℝ) (x : ι → ℂ) (hm : ∀ i ∈ S, 0 ≤ m i)
    (i : ι) (hi : i ∈ S) :
    m i * ‖x i‖ ^ 2 ≤ ∑ j ∈ S, m j * ‖x j‖ ^ 2 := by
  classical
  exact Finset.single_le_sum (f := fun j => m j * ‖x j‖ ^ 2)
    (fun j hj => mul_nonneg (hm j hj) (sq_nonneg ‖x j‖)) hi

/-- Infinite weighted sample norm: explicitly require summation to converge.
    The proof preserves HasSum, not just a potentially divergent tsum. -/
theorem complex_infinite_weight {ι : Type*} (rho : ι → ℂ) (m : ι → ℝ)
    (hpure : ∀ i, (rho i).re = 1 / 2) (t : ℝ) (x : ι → ℂ) (S : ℝ)
    (hS : HasSum (fun i => m i * ‖x i‖ ^ 2) S) :
    HasSum (fun i => m i * ‖scaleSamples rho t x i‖ ^ 2) (Real.exp t * S) := by
  simp_rw [sample_weight rho m hpure t x]
  exact HasSum.mul_left (Real.exp t) hS

/-- Principal executable target: AC supplies the purity hypothesis for
    every coordinate of the actual Dirichlet zero set. Positive weights
    may be chosen to be analytic zero multiplicities. This theorem does
    not assert that the weights have already been identified with the
    explicit formula or that Mellin samples are dense. -/
theorem ac_weight_one_samples {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hp : chi.IsPrimitive)
    (m : ZeroIndex chi → ℝ) (t : ℝ) (x : ZeroIndex chi → ℂ) (S : ℝ)
    (hS : HasSum (fun i => m i * ‖x i‖ ^ 2) S) :
    HasSum (fun i => m i * ‖scaleSamples (fun j : ZeroIndex chi => j.val) t x i‖ ^ 2)
      (Real.exp t * S) := by
  exact complex_infinite_weight (fun j : ZeroIndex chi => j.val) m
    (zero_index_pure chi hp) t x S hS

/-- Faithful coordinate probes: delta samples are not killed by a positive
    finite norm. This is independent of completeness of the Mellin image. -/
noncomputable def deltaSample {ι : Type*} (i : ι) : ι → ℂ := by
  classical
  exact fun j => if j = i then 1 else 0

theorem deltaSample_self {ι : Type*} (i : ι) : deltaSample i i = 1 := by
  classical
  simp [deltaSample]

theorem evaluation_on_delta {ι : Type*} (rho : ι → ℂ) (i : ι) (t : ℝ) :
    scaleSamples rho t (deltaSample i) i = resonance (rho i) t := by
  simp [scaleSamples, deltaSample_self]

/-! ## Finite relative polarization and additive winding plumbing -/

/-- In a single realified complex coordinate, J(a,b)=(-b,a).
    This is the local Hodge polarization, not a global geometric cup product. -/
def hodgeJ (x : ℝ × ℝ) : ℝ × ℝ := (-x.2, x.1)

theorem hodge_J_square (x : ℝ × ℝ) :
    hodgeJ (hodgeJ x) = (-x.1, -x.2) := by rfl

theorem hodge_metric_identity (a b : ℝ) :
    a * a - b * (-b) = a ^ 2 + b ^ 2 := by ring

theorem hodge_metric_positive (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 2 + b ^ 2 := by
  rcases h with ha | hb
  · have hpos : 0 < a ^ 2 := by positivity
    exact add_pos_of_pos_of_nonneg hpos (sq_nonneg b)
  · have hpos : 0 < b ^ 2 := by positivity
    exact add_pos_of_nonneg_of_pos (sq_nonneg a) hpos

/-- The two-cutoff determinant bound with its final logarithmic absorption. -/
theorem adriazola_log_absorb (R fa ell : ℝ) (hf : 0 ≤ fa)
    (hell : 128 ≤ ell) (h : R ≤ 128 * (fa * ell ^ 4)) :
    R ≤ fa * ell ^ 5 := by
  have hmul := mul_le_mul_of_nonneg_right hell
    (mul_nonneg hf (pow_nonneg (by linarith : 0 ≤ ell) 4))
  calc
    R ≤ 128 * (fa * ell ^ 4) := h
    _ ≤ ell * (fa * ell ^ 4) := hmul
    _ = fa * ell ^ 5 := by ring

/-- Positive integral windings add in the calibrated logarithmic grading.
    P and Q are prime norms in the model; positivity suffices for this law.
    This is not a derivation of the interacting physical energy. -/
theorem winding_log_join (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) :
    Real.log (P * Q) = Real.log P + Real.log Q := by
  exact Real.log_mul (ne_of_gt hP) (ne_of_gt hQ)

/-- Analytic r-fold scalar factor. No claim about interacting replicas. -/
theorem replica_scalar (t : ℝ) (r : ℕ) :
    Real.exp (t / 2) ^ r = Real.exp ((r : ℝ) * t / 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, ← Real.exp_add]
    congr 1 <;> push_cast <;> ring

/-! ## Holtz refinement (arXiv:2612.03144v1)

The following are the algebraic parts of Sections 2.4–2.5 of the revised
manuscript: local determinant-log comparison, finite-place summation,
product-formula cancellation, signed exterior-volume comparison, and
fourth-power sampling. They work with explicit real-valued data. In
particular they do not assert the product formula for the actual automorphic
columns, the existence of the required selected subspaces, the signed
estimate (A), or the analytic quadrature / Landau / twist-selection results.
The RH criterion in Holtz is not a substitute for the imported Dirichlet GRH
statement. The endpoint of the signed budget may depend on the cutoff;
the fixed sequences in the summation lemmas make this dependence explicit.
-/

/-- At a finite embedding, the log determinant ratio and the exterior
pairing estimate give the corrected local signed budget. `t0`, `tj0` are
untwisted log wedge norms and `t1`, `tj1` their twisted counterparts. -/
theorem holtz_local_exterior_budget
    (n beta det0 det1 L t0 tj0 t1 tj1 : ℝ)
    (hratio : det1 = det0 + n * beta)
    (hpair : det1 ≤ L + t1 + tj1) :
    n * beta - (L + (t1 - t0) + (tj1 - tj0)) ≤
      t0 + tj0 - det0 := by
  linarith

/-- The finite-place summation and product-formula cancellation in the
height comparison. Local terms can include embedding weights; we do not
replace signed terms by absolute values. `archDet + sum det = 0` is the
supplied product formula and `archW` is the archimedean wedge contribution.
The conclusion is the undivided version of G(W) ≤ H(W)/n + K∞. -/
theorem holtz_exterior_height_undivided {ι : Type*} (S : Finset ι)
    (g w det : ι → ℝ) (n archDet archW K : ℝ)
    (hloc : ∀ i ∈ S, n * g i ≤ w i - det i)
    (hproduct : archDet + (∑ i ∈ S, det i) = 0)
    (harch : archDet ≤ archW + n * K) :
    n * (∑ i ∈ S, g i) ≤ archW + (∑ i ∈ S, w i) + n * K := by
  have hs := Finset.sum_le_sum hloc
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  linarith

/-- A common basis change alters the real logarithmic height by the sum
of local determinant-log changes; a supplied product formula cancels it.
This is the scalar bookkeeping, not a theorem on number-field norms. -/
theorem holtz_height_basis_change {ι : Type*} (S : Finset ι)
    (arch shift : ℝ) (localLog change : ι → ℝ)
    (hprod : shift + (∑ i ∈ S, change i) = 0) :
    arch + shift + (∑ i ∈ S, (localLog i + change i)) =
      arch + (∑ i ∈ S, localLog i) := by
  rw [Finset.sum_add_distrib]
  linarith

/-- Holtz Proposition 5.1, final scalar comparison. The two bounds share
one height h, and no near-full rank or sign assumption on h is needed. -/
theorem holtz_height_cancellation (G H n K h m r EU EL : ℝ)
    (hn : 0 < n)
    (hcomparison : G ≤ H / n + K)
    (hupper : H / n ≤ h - m * r + EU)
    (hlower : h - EL ≤ G) :
    m * r ≤ EU + EL + K := by
  linarith

/-- The selected-family signed exterior-volume comparison. R is the
signed finite-place budget; EU and EL are the two undivided error terms.
No positivity hypothesis on R is needed. -/
theorem holtz_signed_volume (n h m r R EU EL c : ℝ)
    (hlo : n * h - R - EL ≤ c)
    (hhi : c ≤ n * (h - m * r) + EU) :
    n * m * r ≤ R + EL + EU := by
  nlinarith only [hlo, hhi]

/-- Normalize the signed bound by the actual positive denominator n*m*a*B.
The outgoing remainder is r/(a*B), not r and not a determinant norm. -/
theorem holtz_normalized_volume (n m a B r R E : ℝ)
    (hn : 0 < n) (hm : 0 < m) (ha : 0 < a) (hB : 0 < B)
    (hvol : n * m * r ≤ R + E) :
    r / (a * B) ≤ (R + E) / (n * m * a * B) := by
  have hnm : 0 < n * m := mul_pos hn hm
  have hab : 0 < a * B := mul_pos ha hB
  calc
    r / (a * B) = (n * m * r) / (n * m * (a * B)) := by
      field_simp [ne_of_gt hn, ne_of_gt hm, ne_of_gt ha, ne_of_gt hB] <;> ring
    _ ≤ (R + E) / (n * m * (a * B)) :=
      div_le_div_of_nonneg_right hvol (le_of_lt (mul_pos hnm hab))
    _ = (R + E) / (n * m * a * B) := by
      rw [← mul_assoc (n * m) a B]

/-- Fourth-power sampling: the leading Jacobian is 4j^3, not a fourth
moment. This exact identity describes the remaining interval-width terms. -/
theorem fourth_power_cell_width (j : ℝ) :
    (j + 1)^4 - j^4 = 4 * j^3 + (6 * j^2 + 4 * j + 1) := by
  ring

/-- Exact fourth-power sampling exponent conversion (x=j^4).
This is exponent arithmetic; it does not assert a bound on R_d. -/
theorem fourth_power_exponent (alpha : ℝ) :
    3 + 4 * (-1 / 2 + 5 * alpha) = 1 + 20 * alpha := by
  ring

/-- Conversion of a two-cutoff x^-2 error to a summable j^-5 envelope
at x=j^4, including the Jacobian 4j^3. -/
theorem fourth_power_error_weight (j : ℝ) (hj : 0 < j) :
    (4 * j^3) / (j^4)^2 = 4 / j^5 := by
  field_simp [ne_of_gt hj] <;> ring

/-- Fixed finite cutoff sum of the signed sampled remainders. This is
valid for negative remainders and negative budgets as well. -/
noncomputable def fourthPowerSum (S : Finset ℕ) (R : ℕ → ℝ) : ℝ :=
  ∑ j ∈ S, (4 * (j : ℝ)^3) * R (j^4)

/-- Sum the normalized signed bound, including the two-cutoff and volume
errors. All sequences are fixed functions; there is no absolute-value
replacement of the signed budget. S can be the interval [j0,T]. -/
theorem holtz_sampled_budget (S : Finset ℕ)
    (R budget error : ℕ → ℝ)
    (hpoint : ∀ j ∈ S, R (j^4) ≤ budget j + error j) :
    fourthPowerSum S R ≤
      (∑ j ∈ S, (4 * (j : ℝ)^3) * budget j) +
      (∑ j ∈ S, (4 * (j : ℝ)^3) * error j) := by
  unfold fourthPowerSum
  have hs : (∑ j ∈ S, (4 * (j : ℝ)^3) * R (j^4)) ≤
      ∑ j ∈ S, (4 * (j : ℝ)^3) * (budget j + error j) := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hpoint j hj) (by positivity)
  simp only [mul_add, Finset.sum_add_distrib] at hs
  exact hs

/-- The sampled criterion follows algebraically from the signed budget
estimate and the error estimate. The actual analytic growth estimates
for these sums (including estimate (A)) remain explicit hypotheses. -/
theorem holtz_sampled_criterion (S : Finset ℕ)
    (R budget error : ℕ → ℝ) (M Cbudget Cerror : ℝ)
    (hpoint : ∀ j ∈ S, R (j^4) ≤ budget j + error j)
    (hbudget : (∑ j ∈ S, (4 * (j : ℝ)^3) * budget j) ≤ Cbudget * M)
    (herror : (∑ j ∈ S, (4 * (j : ℝ)^3) * error j) ≤ Cerror * M) :
    fourthPowerSum S R ≤ (Cbudget + Cerror) * M := by
  have hs := holtz_sampled_budget S R budget error hpoint
  rw [add_mul]
  linarith

/-- Choosing a growth exponent below a hypothetical right-half zero.
The condition ε < 4β-2 guarantees the required θ=(2+ε)/4 < β. -/
theorem holtz_exponent_below_zero (beta eps : ℝ)
    (heps : 0 < eps) (hgap : eps < 4 * beta - 2) :
    1 / 2 < (2 + eps) / 4 ∧ (2 + eps) / 4 < beta := by
  constructor <;> linarith

/-- Sign of the real residue in the positive-measure Landau argument
once the chosen twist removes the twisted zero contribution. The
analytic identification of that residue is an input, not proved here. -/
theorem holtz_landau_residue_negative (N Q v : ℝ)
    (hN : 0 < N) (hQ : 0 < Q) (hv : 0 < v) (hv1 : v < 1) :
    -N / (Q * v^2 * (1 - v)) < 0 := by
  exact div_neg_of_neg_of_pos (by linarith : -N < 0)
    (mul_pos (mul_pos hQ (by positivity)) (sub_pos.mpr hv1))

/-! ## Weight one as an exact resonance criterion
These new lemmas connect the complex resonance representation directly
with the weight-one criterion, independently of the Holtz arithmetic
hypotheses. AC supplies the critical-line condition in the last theorem.
-/

/-- Marginality at one positive scale already determines the real part. -/
theorem marginal_at_one_iff (rho : ℂ) :
    ‖centeredResonance rho 1‖ = 1 ↔ rho.re = 1 / 2 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hr
    · have hh := left_resonance_decays rho 1 hl (by norm_num)
      rw [h] at hh
      exact (lt_irrefl (1 : ℝ)) hh
    · have hh := right_resonance_grows rho 1 hr (by norm_num)
      rw [h] at hh
      exact (lt_irrefl (1 : ℝ)) hh
  · intro h
    rw [centered_resonance_norm, h]
    simp

/-- An exact weight-one metric law on all actual zero coordinates implies
purity. A single coordinate is enough; this does not assume GRH. -/
theorem coordinate_weight_implies_purity (rho : ℂ)
    (h : ∀ t : ℝ, ‖resonance rho t‖ ≤ Real.exp (t / 2)) :
    rho.re = 1 / 2 := by
  apply realPart_of_two_sided_weight
  intro t
  rw [mul_comm rho.re t, ← resonance_norm]
  exact h t

/-- The imported primitive Dirichlet theorem gives exact marginality and
uncentered half-weight amplitude on the same actual zero. -/
theorem ac_exact_weight_one {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hp : chi.IsPrimitive)
    (rho : ZeroIndex chi) (t : ℝ) :
    ‖centeredResonance rho.val t‖ = 1 ∧
      ‖resonance rho.val t‖ = Real.exp (t / 2) := by
  refine ⟨ac_complex_marginal chi hp rho t, ?_⟩
  rw [resonance_norm, zero_index_pure chi hp rho]
  congr 1
  ring

/-- The metric scales on differences, not only on the norm of a vector.
This uses actual complex exponential evolution on convergent weighted
samples. With positive weights it gives a metric after square rooting;
completion and strong continuity are separate analytic tasks. -/
theorem ac_weight_one_distance_sq {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hp : chi.IsPrimitive)
    (m : ZeroIndex chi → ℝ) (t : ℝ) (x y : ZeroIndex chi → ℂ) (S : ℝ)
    (hS : HasSum (fun i => m i * ‖x i - y i‖ ^ 2) S) :
    HasSum (fun i => m i * ‖scaleSamples (fun j : ZeroIndex chi => j.val) t x i -
        scaleSamples (fun j : ZeroIndex chi => j.val) t y i‖ ^ 2)
      (Real.exp t * S) := by
  have h := ac_weight_one_samples chi hp m t (fun i => x i - y i) S hS
  simpa only [scaleSamples, mul_sub] using h

end TateWeightOne

/- Audit the imports and the new consequences in the actual kernel run. -/
#print axioms LFunction_eq_zero_re_of_isPrimitive
#print axioms TateWeightOne.amplification_weight
#print axioms TateWeightOne.adriazola_determinant
#print axioms TateWeightOne.adriazola_log_absorb
#print axioms TateWeightOne.two_cutoff_bound
#print axioms TateWeightOne.reflected_pair_negative
#print axioms TateWeightOne.right_resonance_grows
#print axioms TateWeightOne.left_resonance_decays
#print axioms TateWeightOne.ac_complex_marginal
#print axioms TateWeightOne.scaleSamples_add
#print axioms TateWeightOne.complex_finite_weight
#print axioms TateWeightOne.complex_finite_positive
#print axioms TateWeightOne.finite_evaluation_bound
#print axioms TateWeightOne.ac_weight_one_samples
#print axioms TateWeightOne.replica_scalar
#print axioms TateWeightOne.hodge_metric_positive
#print axioms TateWeightOne.winding_log_join
#print axioms TateWeightOne.paired_mode_norm_sq
#print axioms TateWeightOne.harmonic_ward_compression
#print axioms TateWeightOne.relative_gram_nonnegative

#print axioms TateWeightOne.holtz_local_exterior_budget
#print axioms TateWeightOne.holtz_exterior_height_undivided
#print axioms TateWeightOne.holtz_height_basis_change
#print axioms TateWeightOne.holtz_height_cancellation
#print axioms TateWeightOne.holtz_signed_volume
#print axioms TateWeightOne.holtz_normalized_volume
#print axioms TateWeightOne.fourth_power_cell_width
#print axioms TateWeightOne.fourth_power_exponent
#print axioms TateWeightOne.fourth_power_error_weight
#print axioms TateWeightOne.holtz_sampled_budget
#print axioms TateWeightOne.holtz_sampled_criterion
#print axioms TateWeightOne.holtz_exponent_below_zero
#print axioms TateWeightOne.holtz_landau_residue_negative
#print axioms TateWeightOne.marginal_at_one_iff
#print axioms TateWeightOne.coordinate_weight_implies_purity
#print axioms TateWeightOne.ac_exact_weight_one
#print axioms TateWeightOne.ac_weight_one_distance_sq
