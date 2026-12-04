import OMAStatements.S_mo_314293
import Mathlib

/-!
# Nonnegative three by three matrices of prescribed squared operator norm

Problem posed by Sébastien Palcoux. Solution submitted by Ho2ru.
For every target 7 modulo 8 the large-case proof chooses an even coordinate
near its square root, applies the three-square theorem to the remainder, and
uses an integral denominator-three orthogonal transformation. The resulting
four-square representation lies in the cone for a nonnegative matrix.
The finitely many smaller targets are covered by kernel-checked witnesses.
For other targets a single column and square scaling suffice. The proof below
includes the original Gauss–Legendre formalization and rank-one/cyclic helpers
with their respective source attributions.
-/


/-!
# Gauss–Legendre three-square theorem

Original implementation by Juan Pablo Traverso Gianini, released under the Apache
License, Version 2.0. Source at https://github.com/jtraverso/three-squares-gauss-legendre
commit 783ec66b0db2ff2acf75cc2cd22a9e69737411b5.
This derived file combines the upstream modules, replaces their import headers by
one Mathlib import, and ports the proof to the official Lean 4.33.1 checker.
The accompanying LICENSE is reproduced from the source project.
-/


/-! ## Upstream module ThreeSquaresLib.Minkowski -/

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A small value of a positive definite ternary form

`exists_qf_lt_two`: a positive definite integral ternary quadratic form of determinant at most `2`
takes a value smaller than `2` at a nonzero integer vector. The ellipsoid `{q < 2}` is the preimage
of a Euclidean ball under the linear map of the `LDLᵀ` decomposition of the form, so its volume is
`(4/3) π 2^{3/2} / √det ≥ 8π/3 > 8`, and Minkowski's convex body theorem applies to `ℤ³`.
-/


namespace ThreeSquares

open MeasureTheory Matrix Real

/-- The quadratic form `xᵀ A x` of an integer matrix. -/
def qf (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ x)

theorem symm_entries {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A 1 0 = A 0 1 ∧ A 2 0 = A 0 2 ∧ A 2 1 = A 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun hA 0) 1; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 0) 2; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 1) 2; simpa [transpose_apply] using this

theorem qf_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qf A x = A 0 0 * x 0 ^ 2 + A 1 1 * x 1 ^ 2 + A 2 2 * x 2 ^ 2 + 2 * A 0 1 * x 0 * x 1 +
      2 * A 0 2 * x 0 * x 2 + 2 * A 1 2 * x 1 * x 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [qf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem det_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A.det = A 0 0 * A 1 1 * A 2 2 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 0 * A 1 2 ^ 2 -
      A 0 1 ^ 2 * A 2 2 - A 0 2 ^ 2 * A 1 1 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  rw [det_fin_three, h10, h20, h21]
  ring

/-- The real quadratic form with the coefficients of `A`. -/
def qr (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : ℝ :=
  (A 0 0 : ℝ) * y 0 ^ 2 + (A 1 1 : ℝ) * y 1 ^ 2 + (A 2 2 : ℝ) * y 2 ^ 2 +
    2 * (A 0 1 : ℝ) * y 0 * y 1 + 2 * (A 0 2 : ℝ) * y 0 * y 2 + 2 * (A 1 2 : ℝ) * y 1 * y 2

theorem qr_intCast {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qr A (fun i => (x i : ℝ)) = (qf A x : ℝ) := by
  rw [qf_expand hA]
  simp only [qr]
  push_cast
  ring

theorem qr_neg (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : qr A (-y) = qr A y := by
  simp only [qr, Pi.neg_apply]
  ring

/-- The leading minors of a positive definite integral form are positive. -/
theorem minors_pos {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) :
    0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
  have h1 := hpos ![1, 0, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [qf_expand hA] at h1
  simp at h1
  refine ⟨h1, ?_⟩
  have h2 := hpos ![-A 0 1, A 0 0, 0] (by
    intro h; have := congrFun h 1; simp at this; omega)
  rw [qf_expand hA] at h2
  simp at h2
  have key : 0 < A 0 0 * (A 0 0 * A 1 1 - A 0 1 ^ 2) := by nlinarith
  exact pos_of_mul_pos_right key h1.le

set_option maxHeartbeats 4000000 in
-- the `LDLᵀ` identity and the volume computation exceed the default heartbeat budget
/-- **A small value.** A positive definite integral ternary form of determinant at most `2` takes a
value smaller than `2` at a nonzero integer vector. -/
theorem exists_qf_lt_two {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : 0 < A.det) (hdet2 : A.det ≤ 2) :
    ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ qf A x < 2 := by
  obtain ⟨ha0, hM0⟩ := minors_pos hA hpos
  rw [det_expand hA] at hdet hdet2
  have ha : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast ha0
  have hM : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2 := by exact_mod_cast hM0
  have hD : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) := by exact_mod_cast hdet
  have hD2 : (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) ≤ 2 := by exact_mod_cast hdet2
  set a : ℝ := (A 0 0 : ℝ) with ha_def
  set b : ℝ := (A 0 1 : ℝ) with hb_def
  set c : ℝ := (A 0 2 : ℝ) with hc_def
  set d : ℝ := (A 1 1 : ℝ) with hd_def
  set e : ℝ := (A 1 2 : ℝ) with he_def
  set f : ℝ := (A 2 2 : ℝ) with hf_def
  set M : ℝ := a * d - b ^ 2 with hM_def
  set D : ℝ := a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d with hD_def
  -- the `LDLᵀ` decomposition
  have hldl : ∀ y : Fin 3 → ℝ, qr A y = a * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
      M / a * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + D / M * y 2 ^ 2 := by
    intro y
    simp only [qr]
    rw [← ha_def, ← hb_def, ← hc_def, ← hd_def, ← he_def, ← hf_def]
    field_simp
    rw [hM_def, hD_def]
    ring
  have hqr_nonneg : ∀ y, 0 ≤ qr A y := by
    intro y
    rw [hldl]
    have h1 : 0 ≤ M / a := div_nonneg hM.le ha.le
    have h2 : 0 ≤ D / M := div_nonneg hD.le hM.le
    positivity
  -- the linear map
  set s₁ := Real.sqrt a
  set s₂ := Real.sqrt (M / a)
  set s₃ := Real.sqrt (D / M)
  have hs₁ : s₁ ^ 2 = a := Real.sq_sqrt ha.le
  have hs₂ : s₂ ^ 2 = M / a := Real.sq_sqrt (div_nonneg hM.le ha.le)
  have hs₃ : s₃ ^ 2 = D / M := Real.sq_sqrt (div_nonneg hD.le hM.le)
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    !![s₁, s₁ * (b / a), s₁ * (c / a); 0, s₂, s₂ * ((a * e - b * c) / M); 0, 0, s₃]
  have hT : ∀ y : Fin 3 → ℝ, ∑ i, (T *ᵥ y) i ^ 2 = qr A y := by
    intro y
    rw [hldl]
    have hsum : ∑ i, (T *ᵥ y) i ^ 2 = s₁ ^ 2 * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
        s₂ ^ 2 * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + s₃ ^ 2 * y 2 ^ 2 := by
      simp [T, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsum, hs₁, hs₂, hs₃]
  have hdetT : T.det = s₁ * s₂ * s₃ := by
    simp [T, det_fin_three]
  have hs_pos : 0 < s₁ * s₂ * s₃ := by
    have := Real.sqrt_pos.mpr ha
    have := Real.sqrt_pos.mpr (div_pos hM ha)
    have := Real.sqrt_pos.mpr (div_pos hD hM)
    positivity
  have hdetT_sq : (s₁ * s₂ * s₃) ^ 2 = D := by
    rw [mul_pow, mul_pow, hs₁, hs₂, hs₃]
    field_simp
  -- the convex body
  set S : Set (Fin 3 → ℝ) := {y | qr A y < 2} with hS
  set B : Set (Fin 3 → ℝ) := {z | (∑ i, |z i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) < Real.sqrt 2} with hB
  have hSB : S = (Matrix.toLin' T) ⁻¹' B := by
    ext y
    simp only [hS, hB, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply]
    have hsum : ∑ i, |(T *ᵥ y) i| ^ (2 : ℝ) = qr A y := by
      rw [← hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_two, sq_abs]
    rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_lt_sqrt_iff (hqr_nonneg y)]
  have hvolB : volume B = ENNReal.ofReal (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    rw [hB, MeasureTheory.volume_sum_rpow_lt (Fin 3) (by norm_num : (1 : ℝ) ≤ 2) (Real.sqrt 2)]
    simp only [Fintype.card_fin]
    have g1 : Real.Gamma (1 / 2 + 1) = Real.sqrt π / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    have g2 : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 * Real.sqrt π / 4 := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), g1]
      ring
    rw [g1, g2, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have hpi0 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    exact hpi
  have hdet0 : LinearMap.det (Matrix.toLin' T) ≠ 0 := by
    rw [LinearMap.det_toLin', hdetT]; exact hs_pos.ne'
  have hvolS : volume S = ENNReal.ofReal ((s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3))) := by
    rw [hSB, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet0, hvolB,
      LinearMap.det_toLin', hdetT, abs_of_pos (inv_pos.mpr hs_pos),
      ← ENNReal.ofReal_mul (inv_pos.mpr hs_pos).le]
  -- the volume exceeds `8`
  have hbig : (8 : ℝ) < (s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hle : s₁ * s₂ * s₃ ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq hs_pos.le, hdetT_sq]
      exact Real.sqrt_le_sqrt hD2
    rw [inv_mul_eq_div, lt_div_iff₀ hs_pos]
    have hpi := Real.pi_gt_three
    calc 8 * (s₁ * s₂ * s₃) ≤ 8 * Real.sqrt 2 := by linarith
      _ < Real.sqrt 2 ^ 3 * (4 * π / 3) := by
        rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, h2]
        nlinarith
  -- Minkowski
  have hconv : Convex ℝ S := by
    have hcvx : ConvexOn ℝ Set.univ (qr A) := by
      refine ⟨convex_univ, fun y _ z _ s t hs ht hst => ?_⟩
      have key : s * qr A y + t * qr A z - qr A (s • y + t • z) = s * t * qr A (y - z) := by
        have ht' : t = 1 - s := by linarith
        subst ht'
        simp only [qr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have := hqr_nonneg (y - z)
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg hs ht) this]
    have := hcvx.convex_lt 2
    simpa [hS] using this
  have hsymm : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    simp only [hS, Set.mem_ofPred_eq] at hy ⊢
    rwa [qr_neg]
  let L := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hmemL : ∀ m : Fin 3 → ℤ, (fun i => (m i : ℝ)) ∈ L := fun m =>
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨m i, by simp⟩)
  have hcoordL : ∀ x : L, ∀ i, ∃ m : ℤ, (m : ℝ) = (x : Fin 3 → ℝ) i := by
    intro x i
    obtain ⟨m, hm⟩ := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mp x.2 i
    exact ⟨m, by simpa [Pi.basisFun_repr] using hm⟩
  have : Countable L := by
    refine Function.Surjective.countable (f := fun m : Fin 3 → ℤ => (⟨_, hmemL m⟩ : L)) ?_
    intro x
    choose m hm using hcoordL x
    exact ⟨m, Subtype.ext (funext fun i => hm i)⟩
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have : Matrix.of (Pi.basisFun ℝ (Fin 3)) = 1 := by
      ext i j
      simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, det_one, abs_one, ENNReal.ofReal_one]
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hF, Module.finrank_fin_fun, one_mul, hvolS]
    rw [show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hbig
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hvol
  -- an integer vector
  choose m hm using hcoordL x
  refine ⟨m, ?_, ?_⟩
  · intro h0
    apply hx0
    ext i
    have := hm i
    rw [h0] at this
    simp only [Pi.zero_apply, Int.cast_zero] at this
    rw [← this]
    rfl
  · have hx : (x : Fin 3 → ℝ) = fun i => (m i : ℝ) := funext fun i => (hm i).symm
    have h := hxS
    simp only [hS, Set.mem_ofPred_eq] at h
    rw [hx, qr_intCast hA] at h
    exact_mod_cast h

end ThreeSquares

/-! ## Upstream module ThreeSquaresLib.Unimodular -/

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Positive definite unimodular ternary forms

`exists_eq_transpose_mul`: a positive definite integral ternary quadratic form of determinant `1` is
equivalent to `x² + y² + z²`, i.e. its matrix is `Pᵀ P` for an integer matrix `P`. A vector `v₁`
with `q(v₁) = 1` exists by `exists_qf_lt_two`; applied to the form `q(x) + B(v₁, x)²` (determinant
`2`) it gives `v₂` with `q(v₂) = 1` and `B(v₁, v₂) = 0`; the vector `w = adj(A) (v₁ × v₂)` completes
an orthonormal basis.
-/


namespace ThreeSquares

open Matrix

/-- The bilinear form `xᵀ A y`. -/
def bf (A : Matrix (Fin 3) (Fin 3) ℤ) (x y : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ y)

/-- The cross product. -/
def cr (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem bf_symm {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x y : Fin 3 → ℤ) :
    bf A x y = bf A y x := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [bf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem bf_self (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : bf A x x = qf A x := rfl

theorem det_add_vecMulVec (A : Matrix (Fin 3) (Fin 3) ℤ) (c : Fin 3 → ℤ) :
    (A + vecMulVec c c).det = A.det + c ⬝ᵥ (adjugate A *ᵥ c) := by
  simp [det_fin_three, adjugate_fin_three, vecMulVec_apply, dotProduct, mulVec,
    Fin.sum_univ_three]
  ring

theorem cr_dot_left (u v : Fin 3 → ℤ) : u ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

theorem cr_dot_right (u v : Fin 3 → ℤ) : v ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

/-- `(v₁ × v₂)ᵀ adj(A) (v₁ × v₂)` is the Gram determinant of `v₁, v₂`. -/
theorem cr_adj_cr {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (v₁ v₂ : Fin 3 → ℤ) :
    cr v₁ v₂ ⬝ᵥ (adjugate A *ᵥ cr v₁ v₂) = qf A v₁ * qf A v₂ - bf A v₁ v₂ ^ 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp [cr, qf, bf, adjugate_fin_three, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

/-- `A (adj(A) u) = u` for `det A = 1`. -/
theorem mulVec_adjugate_mulVec {A : Matrix (Fin 3) (Fin 3) ℤ} (hdet : A.det = 1)
    (u : Fin 3 → ℤ) : A *ᵥ (adjugate A *ᵥ u) = u := by
  rw [mulVec_mulVec, mul_adjugate, hdet, one_smul, one_mulVec]

set_option maxHeartbeats 4000000 in
-- the construction of the orthonormal basis exceeds the default heartbeat budget
/-- **Unimodular ternary forms.** A positive definite integral ternary form of determinant `1` has
matrix `Pᵀ P` for an integer matrix `P`. -/
theorem exists_eq_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, A = Pᵀ * P := by
  -- a vector of norm one
  obtain ⟨v₁, hv₁0, hv₁⟩ := exists_qf_lt_two hA hpos (by rw [hdet]; norm_num)
    (by rw [hdet]; norm_num)
  have hq₁ : qf A v₁ = 1 := by have := hpos v₁ hv₁0; omega
  -- a second one, orthogonal to the first
  set c := A *ᵥ v₁ with hc
  set A' := A + vecMulVec c c with hA'def
  have hA' : A'ᵀ = A' := by
    rw [hA'def, transpose_add, hA, transpose_vecMulVec]
  have hcx : ∀ x, c ⬝ᵥ x = bf A v₁ x := by
    intro x
    rw [hc, bf_symm hA, bf, dotProduct_comm]
  have hqA' : ∀ x, qf A' x = qf A x + (c ⬝ᵥ x) ^ 2 := by
    intro x
    simp [qf, hA'def, dotProduct, mulVec, vecMulVec_apply,
      Fin.sum_univ_three]
    ring
  have hposA' : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A' x := by
    intro x hx
    rw [hqA']
    have := hpos x hx
    positivity
  have hdetA' : A'.det = 2 := by
    rw [hA'def, det_add_vecMulVec, hdet, hc, mulVec_mulVec, adjugate_mul, hdet, one_smul,
      one_mulVec, dotProduct_comm, ← qf, hq₁]
    norm_num
  obtain ⟨v₂, hv₂0, hv₂⟩ := exists_qf_lt_two hA' hposA' (by rw [hdetA']; norm_num)
    (by rw [hdetA'])
  rw [hqA'] at hv₂
  have hq₂pos := hpos v₂ hv₂0
  set t := (c ⬝ᵥ v₂) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hq₂ : qf A v₂ = 1 := by omega
  have hb₁₂ : bf A v₁ v₂ = 0 := by
    have : t = 0 := by omega
    rw [ht] at this
    rw [← hcx]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- the third vector
  set u := cr v₁ v₂ with hu
  set w := adjugate A *ᵥ u with hw
  have hAw : A *ᵥ w = u := mulVec_adjugate_mulVec hdet u
  have hbw : ∀ v, bf A v w = v ⬝ᵥ u := by
    intro v; rw [bf, hAw]
  have hw₁ : bf A v₁ w = 0 := by rw [hbw, hu, cr_dot_left]
  have hw₂ : bf A v₂ w = 0 := by rw [hbw, hu, cr_dot_right]
  have hqw : qf A w = 1 := by
    rw [← bf_self, hbw, hw, dotProduct_comm, hu, cr_adj_cr hA, hq₁, hq₂, hb₁₂]
    norm_num
  -- the basis matrix
  let cols : Fin 3 → Fin 3 → ℤ := ![v₁, v₂, w]
  let V : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => cols j i
  have hentry : ∀ j k, (Vᵀ * A * V) j k = bf A (cols j) (cols k) := by
    intro j k
    simp only [V, bf, Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec,
      Fin.sum_univ_three]
    ring
  have hgram : Vᵀ * A * V = 1 := by
    ext j k
    rw [hentry]
    fin_cases j <;> fin_cases k <;>
      simp [cols, bf_self, hq₁, hq₂, hqw, hb₁₂, hw₁, hw₂, bf_symm hA v₂ v₁,
        bf_symm hA w v₁, bf_symm hA w v₂]
  have hdetV : V.det * V.det = 1 := by
    have := congrArg Matrix.det hgram
    rw [det_mul, det_mul, det_transpose, hdet, det_one, mul_one] at this
    exact this
  have hunit : IsUnit V.det := isUnit_iff_exists_inv.mpr ⟨V.det, hdetV⟩
  refine ⟨V⁻¹, ?_⟩
  have hVP : V * V⁻¹ = 1 := mul_nonsing_inv V hunit
  calc A = (V * V⁻¹)ᵀ * A * (V * V⁻¹) := by rw [hVP, transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = (V⁻¹)ᵀ * (Vᵀ * A * V) * V⁻¹ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (V⁻¹)ᵀ * V⁻¹ := by rw [hgram, Matrix.mul_one]

/-- The diagonal entries of a positive definite integral ternary form of determinant `1` are sums
of three squares. -/
theorem sum_three_sq_of_unimodular {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) (k : Fin 3) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = A k k := by
  obtain ⟨P, hP⟩ := exists_eq_transpose_mul hA hpos hdet
  refine ⟨P 0 k, P 1 k, P 2 k, ?_⟩
  rw [hP, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [transpose_apply]
  ring

end ThreeSquares

/-! ## Upstream module ThreeSquaresLib.Construct -/

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A unimodular form representing `n`

`sum_three_sq_of_dvd`: if `a ≥ 1`, `d = a n − 1 > 0` and `d ∣ 1 + n b²`, then with
`c = (1 + n b²) / d` the matrix `[[a, b, 1], [b, c, 0], [1, 0, n]]` is positive definite of
determinant `1` (`a d q(x, y, z) = d (a x + b y + z)² + a y² + (b y − d z)²`), so its diagonal entry
`n` is a sum of three squares (`sum_three_sq_of_unimodular`).
-/


namespace ThreeSquares

open Matrix

set_option maxHeartbeats 4000000 in
-- the positivity argument for the explicit matrix exceeds the default heartbeat budget
theorem sum_three_sq_of_dvd (n : ℕ) {a b : ℤ} (ha : 0 < a) (hd : 0 < a * n - 1)
    (hdvd : a * n - 1 ∣ 1 + n * b ^ 2) : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨c, hc⟩ := hdvd
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![a, b, 1; b, c, 0; 1, 0, (n : ℤ)]
  have hA : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : A.det = 1 := by
    simp [A, det_fin_three]
    linear_combination -hc
  have hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x := by
    intro x hx
    rw [qf_expand hA]
    simp only [A, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one]
    set d := a * n - 1 with hd_def
    have key : a * d * (a * x 0 ^ 2 + c * x 1 ^ 2 + (n : ℤ) * x 2 ^ 2 + 2 * b * x 0 * x 1 +
        2 * 1 * x 0 * x 2 + 2 * 0 * x 1 * x 2) =
        d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 := by
      rw [hd_def] at hc ⊢
      linear_combination (-(a * x 1 ^ 2)) * hc
    by_contra hQ
    push Not at hQ
    have had : 0 < a * d := mul_pos ha hd
    have hS : d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 ≤ 0 := by
      rw [← key]
      exact mul_nonpos_of_nonneg_of_nonpos had.le hQ
    have t1 : 0 ≤ d * (a * x 0 + b * x 1 + x 2) ^ 2 := by positivity
    have t2 : 0 ≤ a * x 1 ^ 2 := by positivity
    have t3 : 0 ≤ (b * x 1 - d * x 2) ^ 2 := by positivity
    have e2 : a * x 1 ^ 2 = 0 := by linarith
    have e3 : (b * x 1 - d * x 2) ^ 2 = 0 := by linarith
    have e1 : d * (a * x 0 + b * x 1 + x 2) ^ 2 = 0 := by linarith
    have hx1 : x 1 = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h ha.ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have hx2 : x 2 = 0 := by
      have h := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e3
      rw [hx1, mul_zero, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hd.ne'
      · exact h
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact absurd h hd.ne'
      · have h' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        rw [hx1, hx2, mul_zero, add_zero, add_zero] at h'
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' ha.ne'
        · exact h''
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_unimodular hA hpos hdet 2
  exact ⟨x, y, z, by rw [hxyz]; rfl⟩

end ThreeSquares

/-! ## Upstream module ThreeSquaresLib.Arith -/

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The parameters of the unimodular form

`exists_param`: for `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)` there are `a ≥ 1` and `b` with
`a n − 1 > 0` and `a n − 1 ∣ 1 + n b²`. Take a prime `p` in a suitable residue class modulo `4n`
(Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_zmodEq`) so that `n ∣ p + 1` (respectively
`n ∣ 2p + 1`) and `−n` is a square modulo `p` (quadratic reciprocity for the Jacobi symbol); then
`a n − 1 = p` (respectively `2p`).
-/


namespace ThreeSquares

/-- `n` is a unit modulo a prime `p` when `n ∣ s p + 1`. -/
theorem natCast_ne_zero_of_dvd {n p : ℕ} (hp : p.Prime) {s : ℤ} (hs : (n : ℤ) ∣ s * p + 1) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have h1 : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mp (by exact_mod_cast h)
  have h2 : (p : ℤ) ∣ 1 := by
    have := dvd_trans h1 hs
    have h3 : (p : ℤ) ∣ s * p + 1 - s * p := dvd_sub this (dvd_mul_left _ _)
    simpa using h3
  have := Int.eq_one_of_dvd_one (by positivity) h2
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-- A square root of `−n⁻¹` modulo a prime `p` with `p ∤ n` and `J(−n | p) = 1`. -/
theorem exists_b_of_prime {n p : ℕ} (hp : p.Prime) (hn0 : (n : ZMod p) ≠ 0)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) : ∃ b : ℤ, (p : ℤ) ∣ 1 + n * b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hr' : r * r = -(n : ZMod p) := by rw [← hr]; push_cast; ring
  set t : ZMod p := r * (n : ZMod p)⁻¹
  have ht : 1 + (n : ZMod p) * t ^ 2 = 0 := by
    calc 1 + (n : ZMod p) * t ^ 2 = 1 + (r * r) * ((n : ZMod p) * (n : ZMod p)⁻¹) *
          (n : ZMod p)⁻¹ := by simp only [t]; ring
      _ = 0 := by rw [hr', mul_inv_cancel₀ hn0, mul_one, neg_mul, mul_inv_cancel₀ hn0]; ring
  refine ⟨(t.val : ℤ), ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id]
  exact ht

/-- The parameters from a prime `p` with `n ∣ p + 1` and `J(−n | p) = 1`. -/
theorem param_of_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : (n : ℤ) ∣ p + 1)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨a, ha⟩ := hnp
  obtain ⟨b, hb⟩ := exists_b_of_prime hp
    (natCast_ne_zero_of_dvd hp (s := 1) ⟨a, by rw [one_mul]; exact ha⟩) hJ
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : (n : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * n - 1 = p := by linarith
  exact ⟨a, b, hapos, by rw [hd]; exact hp0, by rw [hd]; exact hb⟩

theorem prime_odd_of_mod_four {p : ℕ} (hp4 : p % 4 = 1) : Odd p :=
  Nat.odd_iff.mpr (by omega)

/-- **Case `n ≡ 1 (mod 4)`.** -/
theorem param_one_mod_four {n : ℕ} (hn : n % 4 = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) ((4 * (4 * k + 1) : ℕ) : ℤ) :=
    ⟨2 * ((4 * k + 1 : ℕ) : ℤ) - 1, -(4 * (k : ℤ)), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 1) : ℕ) : ℤ) ∣ p - (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  have hnp : ((4 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨4 * m + 2, by push_cast; linarith⟩
  have hp4 : p % 4 = 1 := by
    obtain ⟨m, hm⟩ := hdvd
    have h' : (p : ℤ) = 8 * k + 1 + 4 * ((4 * k + 1) * m) := by linarith
    have : (p : ℤ) % 4 = 1 := by omega
    omega
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 1 : ℕ) : ℤ)) = -1 * ((4 * k + 1 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one (prime_odd_of_mod_four hp4), ZMod.χ₄_nat_one_mod_four hp4, one_mul,
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((4 * k + 1 : ℕ) : ℤ) = (-1) % ((4 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hnp
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four (by omega)]

/-- **Case `n ≡ 2 (mod 4)`.** -/
theorem param_two_mod_four {n : ℕ} (hn : n % 4 = 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (((4 * k + 2 : ℕ) : ℤ) - 1) ((4 * (4 * k + 2) : ℕ) : ℤ) :=
    ⟨((4 * k + 2 : ℕ) : ℤ) - 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 2) : ℕ) : ℤ) ∣ p - (((4 * k + 2 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hnp : ((4 * k + 2 : ℕ) : ℤ) ∣ p + 1 := ⟨4 * m + 1, by push_cast; linarith⟩
  have hp8 : (p : ℤ) % 8 = (4 * k + 1) % 8 := by
    have h' : (p : ℤ) = 4 * k + 1 + 8 * ((2 * k + 1) * m) := by linarith
    omega
  have hp4 : p % 4 = 1 := by omega
  -- `n = 2 (2k + 1)`
  have hm' : ((2 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hnp
    exact ⟨2 * t, by push_cast at ht ⊢; linarith⟩
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 2 : ℕ) : ℤ)) = -1 * (2 * ((2 * k + 1 : ℕ) : ℤ)) by push_cast; ring,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one (prime_odd_of_mod_four hp4),
    ZMod.χ₄_nat_one_mod_four hp4, one_mul, jacobiSym.at_two (prime_odd_of_mod_four hp4),
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((2 * k + 1 : ℕ) : ℤ) = (-1) % ((2 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hm'
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : p % 8 = 1 := by omega
    simp [h1, show p % 2 = 1 by omega, show (2 * (j + j) + 1) % 4 = 1 by omega]
  · have h5 : p % 8 = 5 := by omega
    simp [h5, show p % 2 = 1 by omega, show (2 * (2 * j + 1) + 1) % 4 = 3 by omega]

/-- **Case `n ≡ 3 (mod 8)`.** -/
theorem param_three_mod_eight {n : ℕ} (hn : n % 8 = 3) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 3 := ⟨n / 8, by omega⟩
  have hcop : IsCoprime ((4 * k + 1 : ℕ) : ℤ) ((4 * (8 * k + 3) : ℕ) : ℤ) :=
    ⟨8 * (k : ℤ) + 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨q, hq2, hq, hqmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (by omega) hcop
  have hdvd : ((4 * (8 * k + 3) : ℕ) : ℤ) ∣ q - ((4 * k + 1 : ℕ) : ℤ) :=
    (Int.ModEq.dvd hqmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hq4 : q % 4 = 1 := by
    have h' : (q : ℤ) = 4 * k + 1 + 4 * ((8 * k + 3) * m) := by linarith
    have : (q : ℤ) % 4 = 1 := by omega
    omega
  have hnq : ((8 * k + 3 : ℕ) : ℤ) ∣ 2 * q + 1 := ⟨8 * m + 1, by push_cast; linarith⟩
  -- `J(−n | q) = 1`
  have hJ : jacobiSym (-(((8 * k + 3 : ℕ) : ℤ))) q = 1 := by
    have hn_odd : Odd (8 * k + 3) := Nat.odd_iff.mpr (by omega)
    rw [show -(((8 * k + 3 : ℕ) : ℤ)) = -1 * ((8 * k + 3 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (prime_odd_of_mod_four hq4), ZMod.χ₄_nat_one_mod_four hq4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hn_odd]
    have hmod : (q : ℤ) % ((8 * k + 3 : ℕ) : ℤ) =
        ((4 * k + 1 : ℕ) : ℤ) % ((8 * k + 3 : ℕ) : ℤ) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨4 * m, by push_cast; linarith⟩
    rw [jacobiSym.mod_left' hmod]
    -- `J(2 | n) J((n − 1)/2 | n) = J(−1 | n)`
    have h2 : jacobiSym 2 (8 * k + 3) = -1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show (8 * k + 3) % 2 = 1 by omega, show (8 * k + 3) % 8 = 3 by omega]
    have hm1 : jacobiSym (-1) (8 * k + 3) = -1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_three_mod_four (by omega)]
    have hprod : jacobiSym 2 (8 * k + 3) * jacobiSym ((4 * k + 1 : ℕ) : ℤ) (8 * k + 3) =
        jacobiSym (-1) (8 * k + 3) := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨1, by push_cast; ring⟩
    rw [h2, hm1] at hprod
    linarith
  -- a root modulo `q`, made odd
  obtain ⟨b₀, hb₀⟩ := exists_b_of_prime hq
    (natCast_ne_zero_of_dvd hq (s := 2) (by simpa [mul_comm] using hnq)) hJ
  have hq_odd : Odd (q : ℤ) := by
    have : Odd q := prime_odd_of_mod_four hq4
    exact_mod_cast this
  obtain ⟨b, hb_odd, hqb⟩ : ∃ b : ℤ, Odd b ∧ (q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := by
    rcases Int.even_or_odd b₀ with hb | hb
    · refine ⟨b₀ + q, hb.add_odd hq_odd, ?_⟩
      have : 1 + ((8 * k + 3 : ℕ) : ℤ) * (b₀ + q) ^ 2 =
          (1 + ((8 * k + 3 : ℕ) : ℤ) * b₀ ^ 2) + q * (((8 * k + 3 : ℕ) : ℤ) * (2 * b₀ + q)) := by
        ring
      rw [this]
      exact dvd_add hb₀ (dvd_mul_right _ _)
    · exact ⟨b₀, hb, hb₀⟩
  have hn_odd : Odd (((8 * k + 3 : ℕ) : ℤ)) := ⟨4 * k + 1, by push_cast; ring⟩
  have h2b : (2 : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 :=
    even_iff_two_dvd.mp (odd_one.add_odd (hn_odd.mul (hb_odd.pow)))
  have hcop2 : IsCoprime (2 : ℤ) q := by
    obtain ⟨j, hj⟩ := hq_odd
    exact ⟨-j, 1, by rw [hj]; ring⟩
  have h2q : (2 * q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := IsCoprime.mul_dvd hcop2 h2b hqb
  obtain ⟨a, ha⟩ := hnq
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hn0 : (0 : ℤ) < ((8 * k + 3 : ℕ) : ℤ) := by positivity
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : ((8 * k + 3 : ℕ) : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * ((8 * k + 3 : ℕ) : ℤ) - 1 = 2 * q := by linarith
  exact ⟨a, b, hapos, by rw [hd]; positivity, by rw [hd]; exact h2q⟩

/-- **The parameters.** For `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)`. -/
theorem exists_param {n : ℕ} (hn4 : n % 4 ≠ 0) (hn8 : n % 8 ≠ 7) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3) with h | h | h
  · exact param_one_mod_four h
  · exact param_two_mod_four h
  · exact param_three_mod_eight h

end ThreeSquares

/-! ## Upstream module ThreeSquaresLib.Main -/

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The three squares theorem

**Gauss–Legendre.** A natural number is a sum of three squares if and only if it is not of the form
`4^a (8 b + 7)` (`sum_three_sq_iff`). Necessity: squares are `0, 1, 4 (mod 8)`, and a sum of three
squares divisible by `4` has all three terms even. Sufficiency: remove factors `4`, then use the
unimodular form of `ThreeSquaresLib.Construct` with the parameters of `ThreeSquaresLib.Arith`.
-/


namespace ThreeSquares

theorem sum_three_sq_emod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  intro h
  apply key x y z
  have h' : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 8) = ((7 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simpa using h
  push_cast at h'
  exact h'

theorem even_of_sum_three_sq_four_dvd {x y z : ℤ} (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
      (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by decide
  have h0 : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by exact_mod_cast h)
  push_cast at h0
  have even_of : ∀ w : ℤ, ((w : ZMod 4) = 0 ∨ (w : ZMod 4) = 2) → 2 ∣ w := by
    intro w hw
    rcases hw with hw | hw
    · have : (4 : ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd w 4).mp hw
      exact dvd_trans (by norm_num) this
    · have hw' : ((w - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hw]; ring
      have : (4 : ℤ) ∣ w - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hw'
      have : (2 : ℤ) ∣ w - 2 := dvd_trans (by norm_num) this
      have := dvd_add this (dvd_refl (2 : ℤ))
      simpa using this
  obtain ⟨hx, hy, hz⟩ := key _ _ _ h0
  exact ⟨even_of x hx, even_of y hy, even_of z hz⟩

/-- **Necessity.** No number of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem not_sum_three_sq (a b : ℕ) :
    ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 ≠ 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    intro x y z h
    apply sum_three_sq_emod_eight_ne_seven x y z
    rw [h]
    omega
  | succ a ih =>
    intro x y z h
    have h4 : (4 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2 := by
      rw [h]; exact ⟨4 ^ a * (8 * b + 7), by ring⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := even_of_sum_three_sq_four_dvd h4
    apply ih x' y' z'
    have : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = 4 * (4 ^ a * (8 * b + 7)) := by
      rw [← mul_assoc, ← pow_succ']
      linarith [h]
    linarith

/-- **Sufficiency.** A natural number not of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem sum_three_sq_of_not (n : ℕ) (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : n % 4 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      have hm : ¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7) := by
        rintro ⟨a, b, rfl⟩
        exact h ⟨a + 1, b, by ring⟩
      obtain ⟨x, y, z, hxyz⟩ := ih m (by omega) hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; rw [← hxyz]; ring⟩
    · have h8 : n % 8 ≠ 7 := by
        intro h8
        exact h ⟨0, n / 8, by omega⟩
      obtain ⟨a, b, ha, hd, hdvd⟩ := exists_param h4 h8
      exact sum_three_sq_of_dvd n ha hd hdvd

/-- **The three squares theorem (Gauss–Legendre).** -/
theorem sum_three_sq_iff (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩ ⟨a, b, rfl⟩
    exact not_sum_three_sq a b x y z (by exact_mod_cast hxyz)
  · intro h
    obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n h
    refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = n := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs]
      exact hxyz
    exact_mod_cast this

/-- Every `n ≡ 3 (mod 8)` is a sum of three integer squares. -/
theorem exists_sum_sq_of_mod_eight_eq_three (n : ℕ) (hn : n % 8 = 3) :
    ∃ x : Fin 3 → ℤ, ∑ i, x i ^ 2 = n := by
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n (by
    rintro ⟨a, b, rfl⟩
    rcases a with _ | a
    · simp at hn
    · have h4 : 4 ∣ 4 ^ (a + 1) * (8 * b + 7) := ⟨4 ^ a * (8 * b + 7), by ring⟩
      omega)
  exact ⟨![x, y, z], by simp [Fin.sum_univ_three, hxyz]⟩

end ThreeSquares

namespace NonnegativeMatrixNorm

open OMA.S_mo_314293

/-- The three integral gaps parametrize the nonnegative quaternion cone. -/
private theorem gap_certificate (u v w d : ℕ) (hd : 0 < d) :
    let a := 2*(u+w)
    let c := d+a+2*v
    let b := c+2*u
    ∃ A : Matrix (Fin 3) (Fin 3) ℕ,
      IsGreatest (sqNormValues A) ((a^2+b^2+c^2+d^2 : ℕ) : ℝ) := by
  let a := 2*(u+w)
  let c := d+a+2*v
  let b := c+2*u
  let m : ℝ := (a:ℝ)^2 + (b:ℝ)^2 + (c:ℝ)^2 + (d:ℝ)^2
  let A : Matrix (Fin 3) (Fin 3) ℕ :=
    !![d+4*u+3*w+2*v, 2*u+w, w;
       u+v, d+u+v, 3*u+2*w+v;
       d+v, 2*u+2*w+d+v, v]
  have defect (x : Fin 3 → ℝ) :
      4 * (m * (∑ j, x j^2) - ∑ i, (∑ j, (A i j : ℝ)*x j)^2) =
      m*(x 0-x 1-x 2)^2 +
        (((c:ℝ)-b-d)*x 0 + ((b:ℝ)+c-d)*x 1 - ((b:ℝ)+c+d)*x 2)^2 := by
    simp [A, m, a, b, c, Fin.sum_univ_three]
    ring
  let U : ℝ := (b:ℝ)+c
  let V : ℝ := (b:ℝ)+d
  let W : ℝ := (c:ℝ)-d
  have hU : 0 < U := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    dsimp [U,b,c,a]
    push_cast
    positivity
  let t := Real.sqrt (U^2+V^2+W^2)
  have ht2 : t^2=U^2+V^2+W^2 := Real.sq_sqrt (by positivity)
  have ht : t ≠ 0 := (Real.sqrt_pos.2 (by positivity : 0 < U^2+V^2+W^2)).ne'
  let x : Fin 3 → ℝ := ![U/t,V/t,W/t]
  have hx : ∑ j, x j^2 = 1 := by
    simp [x, Fin.sum_univ_three, div_pow]
    rw [← add_div, ← add_div, ← ht2, div_self (pow_ne_zero _ ht)]
  have h1 : x 0-x 1-x 2=0 := by simp [x,U,V,W]; ring
  have h2 : (((c:ℝ)-b-d)*x 0 + ((b:ℝ)+c-d)*x 1 - ((b:ℝ)+c+d)*x 2)=0 := by
    simp [x,U,V,W]
    ring
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hmain : IsGreatest (sqNormValues A) m := by
    refine ⟨⟨x,hx,?_⟩,?_⟩
    · have h := defect x
      rw [hx,h1,h2] at h
      linarith
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := hz
      have h := defect y
      rw [hy] at h
      have hpos : 0 ≤ m*(y 0-y 1-y 2)^2 +
          (((c:ℝ)-b-d)*y 0 + ((b:ℝ)+c-d)*y 1 - ((b:ℝ)+c+d)*y 2)^2 := by positivity
      linarith
  exact ⟨A, by simpa [m,a,b,c] using hmain⟩

/-- A four-square representation in the closed cone gives the exact squared norm
of a nonnegative integer matrix. The scalar coordinate is even. -/
theorem quaternion_cone (a b c d : ℕ) (ha : a % 2 = 0)
    (hb : b % 2 = 1) (hc : c % 2 = 1) (hd : d % 2 = 1)
    (hbc : c ≤ b) (hcd : d ≤ c) (hlo : b-c ≤ a) (hhi : a ≤ c-d) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℕ,
      IsGreatest (sqNormValues A) ((a^2+b^2+c^2+d^2 : ℕ) : ℝ) := by
  let u := (b-c)/2
  let v := (c-d-a)/2
  let w := (a-(b-c))/2
  have ea : 2*(u+w) = a := by dsimp [u,w]; omega
  have ec : d+a+2*v = c := by dsimp [v]; omega
  have eb : c+2*u = b := by dsimp [u]; omega
  have h := gap_certificate u v w d (by omega)
  dsimp only at h
  rw [ea, ec, eb] at h
  exact h


end NonnegativeMatrixNorm

namespace NonnegativeMatrixNorm.Packed

def limb : ℕ := 65536
def codeBase : ℕ := 16 * limb ^ 3
def keyBase : ℕ := 4294967296

def four (g h e t : ℕ) : ℕ :=
  let a := 2 * (g+h)
  let d := 2*t+1
  let c := a+d+2*e
  let b := c+2*g
  a*a+b*b+c*c+d*d

def cyclic (a b c : ℕ) : ℕ := a*a+b*b+c*c+a*b+b*c+c*a

def output (w : ℕ) : ℕ :=
  let x := w/16
  let i := x % limb
  let j := x / limb % limb
  let k := x / limb / limb
  if w % 16 < 8 then four i j k (w%16) else cyclic i j k

def Accepts (n : ℕ) : Prop :=
  (∃ g h e t, n=four g h e t) ∨ (∃ a b c, n=cyclic a b c)

theorem output_accepts (w : ℕ) : Accepts (output w) := by
  unfold output
  dsimp only
  split
  · exact Or.inl ⟨_, _, _, _, rfl⟩
  · exact Or.inr ⟨_, _, _, rfl⟩

def keys : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, ms => ms%keyBase :: keys n (ms/keyBase)

def check : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, ms, ws =>
    (ms%keyBase == output (ws%codeBase)) && check n (ms/keyBase) (ws/codeBase)

theorem check_sound (n ms ws : ℕ) (h : check n ms ws = true) :
    ∀ m ∈ keys n ms, Accepts m := by
  induction n generalizing ms ws with
  | zero => simp [keys]
  | succ n ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    intro m hm
    simp only [keys, List.mem_cons] at hm
    rcases hm with rfl | hm
    · simpa only [h.1] using output_accepts (ws%codeBase)
    · exact ih (ms/keyBase) (ws/codeBase) h.2 m hm

end NonnegativeMatrixNorm.Packed

namespace NonnegativeMatrixNorm.Packed

/-- Local ranges compress the two nearby coordinates on each consecutive interval. -/
structure WireBox where
  minA : ℕ
  minS : ℕ
  countG : ℕ
  countA : ℕ
  countS : ℕ

def wireTag (w : ℕ) : ℕ := if w%2=0 then 0 else w/2%8
def wireNext (v : WireBox) (w : ℕ) : ℕ :=
  let radix := v.countG*v.countA*v.countS
  if w%2=0 then w/(2*radix) else if wireTag w=0 then w/524288 else w/(16*radix)

def wireOutput (v : WireBox) (w : ℕ) : ℕ :=
  let tag := wireTag w
  if w%2=1 ∧ tag=0 then
    let x := w/16
    cyclic (x%32) (x/32%32) (x/1024%32)
  else
    let x := if w%2=0 then w/2 else w/16
    let g := x%v.countG
    let a := 4*(v.minA + x/v.countG%v.countA)+2
    let c := (v.minS+x/(v.countG*v.countA)%v.countS)-g
    let d := 2*tag+1
    four g (a/2-g) ((c-a-d)/2) tag

theorem wireOutput_accepts (v : WireBox) (w : ℕ) : Accepts (wireOutput v w) := by
  unfold wireOutput
  dsimp only
  split
  · exact Or.inr ⟨_, _, _, rfl⟩
  · exact Or.inl ⟨_, _, _, _, rfl⟩

def smallGood (m : ℕ) : Prop := m=15 ∨ Accepts m

def band (start count : ℕ) : Prop :=
  ∀ i < count, smallGood (8*(start+i)+7)

def checkBand (v : WireBox) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, lo, w =>
    let m := 8*lo+7
    ((m==15) || (m==wireOutput v w)) && checkBand v n (lo+1) (wireNext v w)

theorem band_certified (v : WireBox) (lo n w : ℕ) (h : checkBand v n lo w = true) : band lo n := by
  induction n generalizing lo w with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [checkBand, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      rcases h.1 with e | e
      · exact Or.inl e
      · exact Or.inr (e ▸ wireOutput_accepts _ _)
    | succ i =>
      have hx := ih (lo+1) (wireNext v w) h.2 i (by omega)
      convert hx using 1 <;> omega

theorem band_append (lo n k : ℕ) (h : band lo n) (g : band (lo+n) k) :
    band lo (n+k) := by
  intro i hi
  by_cases e : i<n
  · exact h i e
  · have x := g (i-n) (by omega)
    convert x using 1 <;> omega

end NonnegativeMatrixNorm.Packed

namespace NonnegativeMatrixNorm.Packed

set_option maxRecDepth 4096 in
theorem part_0_128 : band 0 128 :=
  band_certified ⟨0,3,6,4,20⟩ _ _ 0x159eac3c2456b80ebbae290ceff25104fa8e3d7d56db320531a89c02a5c5f671461ad1d1d4a223f80e1cfae51ac4c00e45e8513636a90630497b6653b90622cc44ae28f5993af2771c7d41fc10380019f3b3511898aff249f34e63732a33f6b4763b58b4196086e7a9157ebf415ae4244aec998e6fdfe7f7545ca155cda6bf65aa6215684bc764cf8db64589cd17bbf88a343787ab7c11bc3416bb63a58b5f29dab6ac190ea1991b3853c19f53ac490993676f5f7a78167973c4bf00000080221 (by decide)
set_option maxRecDepth 4096 in
theorem part_128_128 : band 128 128 :=
  band_certified ⟨0,20,8,6,12⟩ _ _ 0x5f3795a8f799f40b95f6027181505f027afdcdc1d89bcbecd92d8f1f8f25f8b4b2258b91812e69db9dafe82641071fabadd79445df99be562598c643471dac0a04a8bb95cbf3b34ba267b3a463373719c89396f32b6e2fdbb47eeb4f515e913ac2007927a9d86b8d21a7e6723b907f82d263400a1f5c9a1bcd3e1e23cf52fa83d6fbb8b4d3e746c63dd39b06915d4f15a2079b1cd3648ed6e8380899b8aed703fe375fa8995d7aa5522e5a211e39bab3 (by decide)
set_option maxRecDepth 4096 in
theorem part_256_128 : band 256 128 :=
  band_certified ⟨0,28,12,8,12⟩ _ _ 0x55755a26587a50a7b4e73d03c1f47791c730814892802f52deea84a8475ac1537baf26aeac8e05463d45fed3e32e455260e8a8d64e5b93edde3760ef7437242da77c9793db937b33766dc9def0455be2888b74e347bfb947011045da620a606367285d3ed06785e5c73649a2844422f53b5616ff1b67ac288d3ae4ece74f36ecee40822bfc12a9ed3477d0fbf5618eb8e480290d34847d2dbb82cc4aa97b94b20a1d8c293fcc67028510f98be676c451adee99bca4e03e35839fa1dd78 (by decide)
set_option maxRecDepth 4096 in
theorem part_384_128 : band 384 128 :=
  band_certified ⟨0,35,13,9,10⟩ _ _ 0x299cf98137237eddfb3985331458abeac5115d4ee5d77c59c7991726298e4727e07c24e73344854f9c5c02510fa4e13f5f0336622eff6538a4a094a909fd22964fafd9141c8bb717c03af475999a220863f332ce0cd84048af19a4367cb3c736309c2f837ad81a09d60382c8a923f57b213a800af2cf5bd7040ad5b249efd99bf50189c9f09e7b58532f35f84d096bf207b2e4aaccf7eacca6127655d115acb841c4fb4dd6455672d83e19d01ae3411440a195df99c6010ab891c (by decide)
set_option maxRecDepth 4096 in
theorem part_512_128 : band 512 128 :=
  band_certified ⟨0,39,14,10,12⟩ _ _ 0x50484e153c0b6af319e107e32f459ed7c68fc278711b8737add61474d2a94bb76578891ec83ebcc81d7c4b6ff70dcc428903d3730595aa2e152ae40c66e7f18f61b5cfd00fdad224e401a6f9359ba8ea8115d74b41b860dba17326f234e844762f73a3a87bfd53cf56a80a3e27621653a16441ff35c00d4fa1d4ddfb0abd6af5289e1165ed562276cb64b2c0f3e4691e157725aa45b666105bf58ce7ff9f8aa5946f30ce6a656cc6a61e6eb481b0ba6a3421c6399eb5a21d3f69a5d7ebfc044d285501e (by decide)
set_option maxRecDepth 4096 in
theorem part_640_128 : band 640 128 :=
  band_certified ⟨1,43,16,10,12⟩ _ _ 0x2b4e507515c1450e47040e0e5fc193ff6e21105e3becea2ea0907dd2b3f3efdee4e42e63873418da401cb59228315b2563c813d70c46d21c0fc5bb4f03fb1206d6e2ad0bff4849f8a2316da60c1b1d8b144f7db632f74c742a8fa4a7869203d8728bf8a6d15dbe0068370cf65e45a80606451e2022d9d74157ada388d241036a1acc4f7f9581c0ecfcdb3aaf0a5a5ffdb5a736f017606a989ff79c2f2d192ee57a7b7dedd921c23be559e55b4a4dfd24481c1e157eadfb0fa41581d2aaabccbda20063e0 (by decide)
set_option maxRecDepth 4096 in
theorem part_768_128 : band 768 128 :=
  band_certified ⟨2,47,18,10,13⟩ _ _ 0xc9445d2d6510b6743587d24d35a4ae59a29c1277d106067d1a17e63b20d2b1b377c85f3000a9d0a100cdde17a92fa870484ad3b534e4216a5c7315e7f3815034398ecd3ac564d60ea856947d308af27854a5897059450c868e8079a24eeee297df4713cb17c246d2aca91bfef7db83f25f2cc61d76fe40063cd99179f7c3f1d20be838446b26f9207bd9c85551f02928a1717ea269914da2580d7d2261cc5a97fa005e43e488195a98bdfc5744858b8834add6b9822484d350ca1a16247f3757511cf7ab809a0b2202 (by decide)
set_option maxRecDepth 4096 in
theorem part_896_128 : band 896 128 :=
  band_certified ⟨1,52,18,12,11⟩ _ _ 0x9462e49cd76141971de287caf6e98878ef90bbc0383395f863538a070e7b34fec3e4b5d2a64b6de3819c50b7c5b3df3582311d068e76ab4d7c7bb222ed8c21a7a63b59f7fe2789b36481e8d8b94cd1dd5e1c55a33cf263973c23daf512e2f6590792af4d69727c6bf00e9228b62b88101d343bd7f6ce4b8a85edf86cd284d601f042828438143699d0914ea9555957a60cef7626070e2dca06a1009b2902ed94ff8349954ef396ed4990f9372000a9a963a425c1e0117e1e1b376552ec74be5d01976e14db72b1fa (by decide)
set_option maxRecDepth 4096 in
theorem part_1024_128 : band 1024 128 :=
  band_certified ⟨1,55,19,12,13⟩ _ _ 0x10cc11428c60956587c3b10fd8d2f043702c1d4fba16747501869012b46069ee2ea9826dc7e46d74802e5fd0990acffa00eefecfad618e31aa7ea083d4862c2eeb376ce9591f1117803d58d2fa0cfc316792ac01ba31dad809eb5f0a56ecd8438fccc6838fd0bb69f2bf5124b21b04ed2b5e5204e0f8cfb15bd8f00ae98d646d78ab9e3808c167ca5354c211657a04186b2dcaf3855ce6ad796237d55c9d53f395e0d21c03ee9ec92cefd88b082866df216b6f840b0797e923276d706cd7df7f54ed1ef07160ae16952677c819a (by decide)
set_option maxRecDepth 4096 in
theorem part_1152_128 : band 1152 128 :=
  band_certified ⟨0,58,19,14,13⟩ _ _ 0x4fcaa9623fcc3f1ffcbe594c62121ed436dbd63da6f3893a11888f0cf62a281ed9860869c6254d764fd79df268ba294468d300cc9bc969283eeaa8a570c9f4e1ea2a37275f013d361622d8541ad3ed1996afac77577109c1d24c25acdb65fcbfbffcb497e94fd24170f76c0c7be29323ab9c04b3497bdcd428c92b3d3a9af0329888fa447427f034bcf46f3f924cc30ce5ae5acd32abaf1de419233d0f5f8b4736470ec4b982c82f20d12b9d350bc4e7014e42dc5355efa010283e8ac823fe7f07ce5b88688161fc5df6b542a98bdcc (by decide)
set_option maxRecDepth 4096 in
theorem part_1280_128 : band 1280 128 :=
  band_certified ⟨0,61,22,14,13⟩ _ _ 0x14c21120082674bd3021b1f430e4bb3767e07c6edc8e0cd05919bf7cbf087374183616ec1b3d2b45f8c9369383025177547741521f503fc0e6f7fbc7667e9b61a38ebed0995093597def246d25293afd861523682cd5ae2151d42eaf764b9f82f464ebeb895af39aa81491d8b0af275d77f16f72ea81dc8d975b8433e5298968f9f18f4f58df0e00fe09bea10d23deb3b19aab5838662f8031662e755298dfa35eb4331cacd9e497616d2855439d06f14097dae79d70b32701ab7e453beaa5169ee22440e363b415f239eb8b597d76fe711ebdaa (by decide)
set_option maxRecDepth 4096 in
theorem part_1408_128 : band 1408 128 :=
  band_certified ⟨3,63,22,13,15⟩ _ _ 0xbd78bb1d7726a85db0b72e062cb8477b33eb07df3cd6703aff2a4b1a00fed478beef7065cd53b5db7140c52e45433004eee838a7cf934dc6f0f2c2fe0d471f44ee06d6ad2e4f8641f8cd1aad3cd4c0016c0d64aee01f1880619b5d77eb6ff85c627cca5e8108e0453427f8f5c7c3500ba3ae573a3826aaa78a6de0ba7d95d9001e907621117d3cba332e5d7c4b45e0684d74c2df61b05a6bafb826d9807ca35cf47201974ff714c5a31a7a4c6e16a8105d926e92f8c09f5b8f4ba7d6b87d2b0cc391582aba4768e6a0c01d6572d5073bbcacbe2c (by decide)
set_option maxRecDepth 4096 in
theorem part_1536_128 : band 1536 128 :=
  band_certified ⟨1,66,21,15,16⟩ _ _ 0x38c7948483b76e1bd1ca5782e12ae2b34857f8eff03726461a37158abc06f3b22265283c3244c5f62adfc1dfcf1ea88177132144b885b08949ea291e57539f5285101b18b66a409ab6b2285f619ac12edf1ac71c2a66125dda72f407fa0763ce3114960d5743ad1228b068086b1fe1b852ad8914bfa6aaec7e105e9b8e56838b17bcc0c7bbadea4959a199eede0023d33df5850c0a1e8df9dbd620d6c749d7d1158f1ef1833aa996930c96c57d64e59545931e43074944dbaf30e4fce9726c8d5e110b56866843dc51e179cefb706f88a4ecc6a2a03c76f3d90 (by decide)
set_option maxRecDepth 4096 in
theorem part_1664_128 : band 1664 128 :=
  band_certified ⟨3,70,24,14,15⟩ _ _ 0x59128a64a6ac0408b1af80c9a5e9ccf32ac27a47453c516006905bac37c2a8cc6fa4f128c323cfabcd24418c435a69fb3e99d2f5571f95d4a1c8687cd9af1396a49c2eb754b386bba3ad4f040c5d8ffabcd11ca6eb5bb480fba465cb98a63b84c66ed44930ba73b84406642cf91b87dd19d60fd8f27dae4a9e4280da71960aa9a753727234e775ff30d1128ee186333fdd8f541ffed554eefc53e1b16513dd49c2861b06e2130709fc4a3eac66eabc25aa6c1c88c9f7c545c826a9ced7a729288562b69db20e61988769e685ad72e08f96d45ec770749d2 (by decide)
set_option maxRecDepth 4096 in
theorem part_1792_128 : band 1792 128 :=
  band_certified ⟨1,73,22,16,15⟩ _ _ 0x30ecb1d5728b6fea00a4bfa53439a52edf6055d1b4b5c8c381a90d499e885a9de9192bde97503db9720ddb4a8543a8f30abe41ce1fca32aba4f16320f68ce7449320308d2cf47aea963e892881f60f1304cab5f971c417b1f3520f6f2fd9897d3a5f32350207e024fccb46268b97f1f2dc59f89864eda3b214f161eddd05d22ac784f094f38db1c4298922c2146547c3ad4ad9b388ec233ed581c05cbc32f1cf512f6c608dc42a1c93a5838dcfcb7d3fd8d310789f655daee51c7d8f0220617006b9fc945589c2d7cca5766b56b204ab86fcc057754b64ae (by decide)
set_option maxRecDepth 4096 in
theorem part_1920_128 : band 1920 128 :=
  band_certified ⟨2,75,26,16,16⟩ _ _ 0x1841c6d19f179482930d148ef8e005dbb5269954d12b251ff7227a71b96148965c1e8187bac263ffec1921458ba457bd9f28d1d52c0314b1e966f3eaba766d4645129a680623d0c998c922c9dd7fec8bb2a38eea6fdcf5aeb83a153b91db80d0dac99295d13582038232e96e152b0a9890c1c5a06874000ed54ab0088aa6fec3cf0ae031a29fe1b5a5e11b6cffed839cbe19b756e470e4e78b5ba06d45d383f83a177cbefdc79b51251dd99fe52779292e3f9c490b6f14988c487b75d0888c2a2f039ed24b3ffd7fcc81cb42776423d933276de6852e3ebe2d9c3dbb73d64 (by decide)
set_option maxRecDepth 4096 in
theorem part_2048_128 : band 2048 128 :=
  band_certified ⟨4,80,26,13,12⟩ _ _ 0x3eb5be75d54cdf69428df316748df0e064d67f191ee1b791348624d3d3a03351f7b760d9f8b62cea81c9cb1f1a682f58892fbf5b7aac8e247ed128506d7ec6c4c7b1aa9a70994168e000fdbb9225481805efd768766aeff9ea299574906cbb3da0384c4f5e323ae2a700a7a57e7cba96c9814648e1cc63d8ab94f364a19c1011335d401b788de823a292643075497f463aa861080e6853a9f2cf79082e8a760ce789848055ca81731e7a8ccdca534cd7c8aee671b5ff43283561de953289a80a95d1a0ee76dd0da3659eb2970c520b319ae (by decide)
set_option maxRecDepth 4096 in
theorem part_2176_128 : band 2176 128 :=
  band_certified ⟨2,81,28,16,15⟩ _ _ 0x419565a4945089bc7881a0247a5542b40e02a4a78105209562be9baff121b00119c424a9b426daf51c9c1a6d7b1a7bbefca923b2fba01a0acb27d58a3c6df77da1655f3e9941f78ad704a04ea794ce2bcdaca3abfd6e68464413eaeb78b0bdd43ce0234453729bb888757c0e9b100c8e0f9c24c7d490332eabd0e0bd80efb87883ae9c8910f754414c2627981b8e7b0ddf27cd9a46d8c86ca3498b655f19e12224f8c9f402a6863e8cbaf9b6e2756f72f43a4fc7fcb038d0cc5c800f92936a56ec958e6084847857f676798fae7bb8c0f7c9e21dcd30aec619ecba4579d52 (by decide)
set_option maxRecDepth 4096 in
theorem part_2304_128 : band 2304 128 :=
  band_certified ⟨2,81,26,17,16⟩ _ _ 0x30a400b70cb8e8f9f39225145e20bf300d9651c8216af5ca40134a05de5080f12e36a66d22a786d64149a3de362475db7fc04803eb8cd263e06e54b94c4ef6bb7dafa9d78cf045fd09116e1e4bde3bcd82855a97f66005bbb711ebc5047d3a786db1505429e360c5470e29dc8b37291cfbbe0c6ad1a3f4fac8dc024d3773a6beae8a52ef6854099561725f65df00e21aedd1013eaaaca7284fbfdc2accca592de610610043c00cf2825a32c1c2029a7110ecb82cc579d1ea09f07f0565952bce33b9c1610cc107b29bad41a01f8badff99824feb6ee7d4a145ee5f7f669ce52 (by decide)
set_option maxRecDepth 4096 in
theorem part_2432_128 : band 2432 128 :=
  band_certified ⟨4,86,29,14,15⟩ _ _ 0x7555643398f039cb979fd71583ef0e47d7d23f85be5446c0c6c23233908f136d103287975d132f610fde5fc56cb2c604d0e3c522d09ce84a3e4ce3cf65c7f7389625714830a5337e768ce9608101a5409150f31174ba2cf7bc6a5bf58f03f63295a9a4cb97ac20da55b094bfc82e64ccf3d6cf2418877c4f9fdf2bd0ac030483ecee6b31083019ccf8fc19430b60c4369bee5328a0266068f69152b4aeffdd0867a2018b1732a2c65aa4bdb015885a87d7509ae97aa4f9e23c1d03cdb3f57682c08e397f0050b2d172184602bdde49a628ebf6118aead8ae5c76e0 (by decide)
set_option maxRecDepth 4096 in
theorem part_2560_128 : band 2560 128 :=
  band_certified ⟨4,85,30,16,18⟩ _ _ 0x122f594e6f0bc8dc96ccfccc0de8ceed655403277e068a6f06dbd82dce47ac402a8727658372375cedfc5d37fa67c9d088c8ab30ada95a2530f5b03caf13263bca38830106bd0f087590db8dd301e97d4a0cbe646ae54a56dd83f28dfae46d461b6d2e68f6c28410091d55462afaed86f977f4de871ed1ddf9f45e59b0c5911bd9dc93a63812503253828fa11ddf1c10998d561ec3e57278dff447c627912e1cf613f18bb478fba4edf90449d4f0e8819ef81462f1577ca2ee66d574a43e47c351069f189fbaf39560dd097e2b7abf91ba11998fe74b2eb0efb42b3bec85cbf7e4ab4e (by decide)
set_option maxRecDepth 4096 in
theorem part_2688_128 : band 2688 128 :=
  band_certified ⟨0,88,30,20,18⟩ _ _ 0x18c269376c7ee32d436e117ab8cb0870a94a7cf0170c61f8552cf6611e88a18371582d85f16607bde2898555359171bf26f70578113a434a4f310bab41ace817c8319532a006f92e4fb4e768f0a218d9342c85c42ad9adbe38fa3a19c67bc31b0bee40635ad9731cb4594f54cf495df211cd307d3757f0ed369955276376fdc54e0a286d8b0f1ffa97a668cf7a1e0ff1d6042b77224650c1402a944d4cdc2b2bd8d368d2237f264b40305fe54a15f1967a83985ac63ad07364a4c2529e6d0b49d3d95560129c332165532752d617f278672b71036c6ee5e706cd6406c00350d03dae4fbe5a9b7f2 (by decide)
set_option maxRecDepth 4096 in
theorem part_2816_128 : band 2816 128 :=
  band_certified ⟨3,89,32,18,20⟩ _ _ 0x53ff7d4f03255053999e6bab00d4c0cf003a27102a0c6ac948c1afb85f6b5b848b9ba569d5ee08ee67ba2613ae72b7861ef698e9b7e805143a35fa0c9e550d0b2ba8ce2f5bd230b7ecff9894f322bc7b1c5743e48c66f4f8f504abb60e14770f86f6d96cd79827df76614b00cbc5d3e49d962a7ac720f0e93f2de2ed5794565e561fbb5b372a377920c8f2bc236c905895996d202b5afe3bc8af3328eca4686cad9973cd728a0be74720db349710466bf16a3c1185b06a56212e979440515b5138588ce0a2eade9a4df7b58ac3b59956da8c5e67929c70b0e1449d2749f39fe9870c4faba930e00cea8 (by decide)
set_option maxRecDepth 4096 in
theorem part_2944_128 : band 2944 128 :=
  band_certified ⟨6,94,31,14,16⟩ _ _ 0x44a4f5143af5248044c6bab02ccde1594475bb47a20ba728efdc9673c556575275f81e757d4752871d0f26fef77bc77b8f3926aadd679b8820607eca6c15988ed47e173c570a43788941d45d854100d399170ff41faadfef7100de8fa742492685a0b63ac2c1c706992f7dbfcf0ae74ec5e059743207b07b58da903a2d5c299fac4d4cfc21e0704c35309480bd2e8062f35e28ddf05b16358ad081d4eec5dd1bf221ad5afc2144f493dd13cdc71d08549cdf718be37dd300f8f3fadb340688bf80c468efd961196eef2e2433c2ee6beea8adf9573846f582c926f95cf2867a (by decide)
set_option maxRecDepth 4096 in
theorem part_3072_128 : band 3072 128 :=
  band_certified ⟨4,97,31,16,16⟩ _ _ 0x5c8e554c234f0f16a94f4320d4e0860c87b3dfe22df4230fa6d7421c8f6f82661bc4535689742ea70c962a151244e2520d9386479c23ee4e7c89a2f52890a730dd40f5a032eeef6a4a37f9cd9a9bd1d3972de4c5f35cfd7b171117dbcc6be83a90dd721ca00377482db178b665d2e7febec5a71c4a1b80a8d64cbae8bd6fc21bcb927d8f3fc3b56d51cd574edffbb341ff5f7c7bd22388f597b63e411843d442c042962f8c39215327d08cb15500350d2db4c7535a876097443f7909d60be33c37df9c156705c1d1bf76de22eee79b117caa010c3a0ac0687c6217872e398c0f8 (by decide)
set_option maxRecDepth 4096 in
theorem part_3200_128 : band 3200 128 :=
  band_certified ⟨2,99,32,19,16⟩ _ _ 0x32581ddffb447be1b51a6824482557731495be4f35bc1bcc4bac7abe9ae00b4f596da9dd72d8ce30b7321b330f708aa8914e6c009229f9e941905c288ca07faf520a53e5f1ee8099974ba3edf30322914e022109f331431bcb804af1e60272e38e1f39b7c5bce2a53f6fd77996701d72baea88c0519e0c27d83a8517bbd681cb8c8286a9edfa991d0af12b573f6e3beb66e6bfc7184225d750a8f2707e754007cd447f846b0e652c4471cf378a7fd2e3cc5d04592f4037ed1e58c75f429438940baf31e0f2b4d64e8f85177e647cc4c9450b90e6473bf6f106b6cb892c3efafe91faab1caae (by decide)
set_option maxRecDepth 4096 in
theorem part_3328_128 : band 3328 128 :=
  band_certified ⟨3,99,32,18,17⟩ _ _ 0x4cd201bc47af6e55f22aded81ba07cc2da297269ce9ad987a8d71b0c5989bf0511e5793fa607330007d0519c6f75d982bdd3db34fb30ddd4764275b7f2485e0bd8cc266d608960dadbef435b80606063c0ef99b5ebf887ae38ea421ab9efac235279b2b02dd588010f9458a901f126dc1a04a2c6784c2a2e2ca6911fcc3afd7471d02624fd8e566ee96df76e3c5c3a337fc1218b450b883f1f2a4db997428a33d9fce0f5753a036c49ded38e21b09e27cc4e119e7e244788a58cd10f6852f9e0379121d5868aa2df98ce1af1169f778859f6edfe9678ab1f6e99c2a392de51672423b80638 (by decide)
set_option maxRecDepth 4096 in
theorem part_3456_128 : band 3456 128 :=
  band_certified ⟨5,100,32,18,18⟩ _ _ 0x614ec30fc7e2789d78142ae86f2cb1c562ab2df73a5a2124c45dda311ce5ccac9e9d04712e5501d66a17caf0e3c08690134ec596556a0841bb8e1c56badb45065d1284cbc03b0718a7893fc5aa0bb4b7631969674f7b837125b1f8a56c24240f317d450a415931b44c8c719fbe26de11ba235b18304243f0e2c54623287e9ed33e87629aa0a60f2b84e61c4e4756235fec7c810ccbeb67affe01a9e40a372ef91351ff5462c4a18f8c7e01f48a84d658fac19abf3debad19eb18f1e423bff88e41107ed5ed5cae4500ea927298a86356b1656731fdae40352f727d480705a765e73f631e160 (by decide)
set_option maxRecDepth 4096 in
theorem part_3584_128 : band 3584 128 :=
  band_certified ⟨7,99,33,18,21⟩ _ _ 0x49ac796e315f9682fce4644e5156e1cb2e6db4942aa29ee36c70aa8921566abf798a5eb253ea0a1e6ad348954bf03f5fe55a9b37f76775314abf8c3fc2cb46abba8e50b893eedd31f0896ed0723da0b28a3ed7fb95cbd4cbea1f604d0f579bf2e5b26009636dbe8052051a946061aec5cad25da5777b72286048ff6d836d66118de5fefeb6689362538baf76ba6b686a94a51213ce5d32f1e20d7695a0228dce9934640d2163fc3344035d30532c27323534b2f7b850371c4dc926a2c7ceb3868d6abe009ff28743122aadc4fea125dfec5db4e733909ae8c7323f71e5c167ec8f8a4017cd8460ace0a886 (by decide)
set_option maxRecDepth 4096 in
theorem part_3712_128 : band 3712 128 :=
  band_certified ⟨3,102,35,22,22⟩ _ _ 0x15f668877b9dc5bf5e28b25d2e2de071a4aa23bfc30f75525ef8b81cce320f229cd08849bbd7b59c58410915e3cff90d139f21af04bb3d3899abc7c14d6032956846ba187df455e5743da975efcb1e776790b4254227d8aec5bce4a14b2f8b11c9936b662da70433771ed00f5d6e8dbca7a21fb8887d70599cb9cec1c8ee72e010a3fd882daa8aec09c001cd879898c54bc19b6fa9d9be035f464acfd5a608058e8fbad9ef1c5c991ba2838b29b2f4c9c76f561ba4877af8b1d57cd63dad90bf2718e9dfd9666fb458c4204f8e530e23fe552ca68ae1c0f2f77df73b7c68ee1d1a2e103e772cc30480f1a855f2c23fe4216 (by decide)
set_option maxRecDepth 4096 in
theorem part_3840_128 : band 3840 128 :=
  band_certified ⟨1,105,35,24,21⟩ _ _ 0x81159f11f7c42da0fda93d2a3a25750f878a850617e8341985455a3e1c267f1b929adf60799779e8538bf4a20d09bc649913333773560d3980cf01988e9d72608608cc33826cf5c85a7e1621d1761544319fde81f46352d1b081be4a0f65452b8d6da865158e6bfb9f05c5e1b6d21fed86412ca23de7b3fb79e0ef5d4a3762b355b1cd028821c7f428ae9e0d539187e934f3133b676440963c12062d3555b82ebe18dd4563e6661cf81338b4a1a7a3a1b02ba9b13074aec47bfc767f156ba166b2e0c0d44e07ed64919bf7e10e9660c0cdbb7c7d719a50d2da16293e351f95c2c14f664af6a25f9327de7b6f32c53569ee05c (by decide)
set_option maxRecDepth 4096 in
theorem part_3968_128 : band 3968 128 :=
  band_certified ⟨7,109,34,16,16⟩ _ _ 0x160dde468a1e7f13d700f6a6017d192219815dd3c72b57775fe47636cc40c54677f860bd7983532b2b97c401508c9f081be74a7c1e03a54f1bb949b22b9c2fb9dd7ce97251598bdb2561f394011fb37c090633198c2d8c95e082f7341bef95de19107bf800a0fdc4bb07524e9844060a741c005428fd4b962c4f15cfeff92d247964fb18fa80be1a508e3ea73ad0dbd758cd78b106f811eac08e87f17e526ab2b57f745739699d2bdae56dfd02201689d53e33722ef89ad53d56a320243cd40541a63f087ae088e882782814d01038dea2ada4aaa684cdb25f6f00edef3ffb2df5ebcc38 (by decide)
set_option maxRecDepth 4096 in
theorem part_4096_128 : band 4096 128 :=
  band_certified ⟨2,107,36,24,23⟩ _ _ 0xb868b11ee64aae2d6ac9cf64865024fc294da54d88cbb70076cb61775b1ec37a596f50319fe963591d8597023e0ab95d9b71efb8683d78ad3af12dda554c421f67fa05c48d36787e6257bebfc6d968b3fda661eb51696b028298a296fec248582024c1c3e85239375cb4153d0ed11fab5f1f0473f8ef71cbdbbfa40cacd5ef82b4bb9fcb3513ce0f2ec40366be0132955989f562e079b4bdf602d752ed25a0553f9a8adf829f09509f40e99fdefa53c005471e7a76f8ffde27a73408bb3d2c1d92fafe02c7768c3ef4652cf24ce31e674c139be04b5f6c993fb175887fccde1f5290aeae8fa059bed81e0c0955d90b12260118d9c70 (by decide)
set_option maxRecDepth 4096 in
theorem part_4224_128 : band 4224 128 :=
  band_certified ⟨6,112,36,19,18⟩ _ _ 0x1c1f30c90d1e89477356400fb5cd782dc71b8f20f4d1e09e18764bca098c5436f926cc476867c2adb2f19d13a56e2917f4d61e471a4e762f5c82b50a242d4a46e43237b012e45280c7b551115bf53b1723bad8346841a82a686be184832ad73430943fcb52d9ba67add10a23f95a25a58a4fc7e2e428d4c30d9929880f00ee0483229d3e4fca74494f8481526be0cb622f2b1abc6714240968c1db40036ed60d3a63223ee257859bb2f9aee8e85c02ba72cb926edc401fd770616a329d93ae574524edc6bf8a24fc5f60fffb55d5a1b9c9489bc3efc5ac06dbc0eab4505361d3ac0594e0eba9fcb8b12a8 (by decide)
set_option maxRecDepth 4096 in
theorem part_4352_128 : band 4352 128 :=
  band_certified ⟨4,113,36,21,21⟩ _ _ 0x5db99dab82dcf1677b1084e32675daec1e5f3c5c704b83cce68250c61defd5a16b7028f503c959b61175ad241a3a197a6d8f48a472eca49222f7fc40a54adfdeaa151d7f2f60a24e5d9a57ccd9a7291a91bffa7969e708badf3289df93f9ac5f7648533f3f1ca08076bb31d19b9cef23ad67b73f77e416f3869d4f375b21a416588a938ee94eb0a478927680db6b8f83e91dd4940360cbbadd17aa2c5bb0fee90681bc0570f4bdfb4f5e5aac8f39c4159d54388519f7dd97759d87eb1c1e8501765d01e393889240e469452443480aeed0c84566c14dbe478b0caecc0e86846a6e2144842718e5b5a32f2c26bfbcccd18 (by decide)
set_option maxRecDepth 4096 in
theorem part_4480_128 : band 4480 128 :=
  band_certified ⟨4,111,34,23,24⟩ _ _ 0x106065dbcb0ecb4e576be5e1394d8878cb3efdfb00e8acaa491ca64927a9d65943adcdfcb04f8abeebce82038cbead3dc5de91cfae4cda929ed4ebdd2204db2409ff7f5a96e04ac587c6f1782c2fdc5a49c23fa7b37adfea1882016c29595d0d17e7037d35d42e770a8395c7b38fddf795df1b967f4ed256cd0ae009d512750b724a1b9f9bf669250b0ba73b23e22effae4be1c1d31e13978b9c1b2ac8ae1196aa40da8b3ec90de477273ba9b9c14cf7312a06d653d6a924cb979621c039a514ce7aa69cb7027edf857415bd17a2ab3264edddebf5d3a26b095e5c484472e007b91d95b919faa8e9a628e737801c356b1633510a (by decide)
set_option maxRecDepth 4096 in
theorem part_4608_128 : band 4608 128 :=
  band_certified ⟨8,116,37,18,20⟩ _ _ 0x9ceb2fbbf8c226cace2b3dd15788fdb2dc0aae64ddb70794b4ef649e6431a57bf5eb569db2d37e2ee7638b1df77e9ca254c9d52a8266da28a3e2e9b41684a3577b778acf2c7fac3d4398922e266f551b3379b7c025b2f5edfa50d8a6fddd953e832384d743390de8ab914bb70aacc29ef880ca599d1f2c194bb3db651ac289b6092a90a29cf31dd06454b0ae1893d264643d7438fbe7a83e6ff5f5000a4613d9cf0d72a6aeea7ceb85f3d022f596941a4d28a1a2f4c37add901f721d7f672ee7749a021540049fd4455bdd6827fa13b0ccdf19f151e135909dfce04d2d2a37e9b31b16a3be02304242a6f94e (by decide)
set_option maxRecDepth 4096 in
theorem part_4736_128 : band 4736 128 :=
  band_certified ⟨10,117,37,17,19⟩ _ _ 0xd62b202a821673e9697d6ccdd3557485e547b5ab2bd1afaa8d2a4bce36265c3bffc8f40cc2afbe7e74511c0d55e4c4d3a44dbdc268406cd3c82031561d6460fd466a376b73fce77808f9886c3cd53f3d9220b54e7bd5782376ca3f4703ea7b8c173320cb2d3ce3202604f03d1c020fd62b673fc9d350e118238b2200a6106981d3732da9706f8a4e84fc3b57b0edf459ccae8b6fffbd3368b8e7ab72f37a80cbd67d5d2b12fb101e4701d2ffed668126f4e000a0e029a245b2bd0dec5100154923eb799232bc6d7267b1ae0d2597c90bf97f592fad242906aa625a24c92c8d9d21d929721e2218da32 (by decide)
set_option maxRecDepth 4096 in
theorem part_4864_128 : band 4864 128 :=
  band_certified ⟨4,116,36,24,25⟩ _ _ 0x5c215f4d587fb2c3a31cad2bc752c92fc8bf7b8dd5eeed3fb37b58c372410e7d781f0af16404ed45ddbcedf3d177363bccc981ea885a26bd9d0663024ebd06d4a63f21b60d62c7c53d131fbdaad614a2b588329fefbac809a039bf7ee6af825a0054c5c1747fc08675e1fb8726e448f2efaffdf2d8ac9b2f86210b614a4f2ac7d5af7307d02133828230a4c0ce7ec58062138890b13eefb6bd21d607b7aa051618eead62ed0b15d846f4061c4586b27861acbfb90c874ca624e9a035d4ca1d4aa02f916857fdc0eada7ef43e63a6246869d8748912a6ede335bfdfc684179605edc19c213c1eb5a58d35db1dc849b5c5aa07f9c83a3da (by decide)
set_option maxRecDepth 4096 in
theorem part_4992_128 : band 4992 128 :=
  band_certified ⟨11,120,41,16,20⟩ _ _ 0x2cb6656458cbf84f8194e3394fc678c266db08c0240c5e6375415ddbd9dd82563507bdec5aedc6b3bfd0d5db473429e8f0dfbf3dc413460dcc6196dfa7d9965f5de1631ac94435305b3c24e190f291d519291b39a1b370e1f3c4137c856be793f46749d5abb7b737fb235799b6520a5b22649c3242fa7d136d19a22413ec0ddffcbef3b865cdb0067ca80cde85964e356f8e833ff41fa5ee6c2e8c8ad084bd428d9753adb40c5de69dbb1fc28939a40c23564940d4870e985273f4125898b89f5a5b01a915a1bc658d778331efceeb8e278eac643882df7de39115fe1c1d95bc1cf1e278e98cedfd955e1fa (by decide)
set_option maxRecDepth 4096 in
theorem part_5120_128 : band 5120 128 :=
  band_certified ⟨9,127,39,14,15⟩ _ _ 0x5e9a2354fba0aa7740610cca5a6322b2cbe82650216575dd88953a3133ec23f435a304b5e875ad3b13ec77273932f29d92c28332e5d7b193bca856a38109ead607280e3908f1c372d77c251172262d6843a89ffdac11167ef6516c7c78d3c9198a323087572f383f0edad5695ca6c011ee12660682513e42406187092a578611abe5f132ee2254a0132ef3dde5c0da52f311af1fa7f279a871932803aab92f217e787806ff2c192584642ccd340e20ec0fd696ef0034f348d70c9b6039d4f2db7f97f491ce57a7f42a8579e78ca7efad3acd38a3c2b419e9cbd6ec45f7d8c91be (by decide)
set_option maxRecDepth 4096 in
theorem part_5248_128 : band 5248 128 :=
  band_certified ⟨6,126,39,19,20⟩ _ _ 0x6fc7e7f2a9b36c148c4200a56310ed5d972c7c826cbae4e86afd5ba7af1b4c1ed92c91806cba8d7eb0c0d530804e805ed1200f278be94090ea8d964e8581a3da1a380805c7eacb4b7bda9778d433fbca07cdba4a8462656f335076cf260b01d51d19d92c31da701d0bbbc6f0c6f3cbcea6cf47fe74e6b6762b799df260ef6055c62e2331dccbdad16270157586d55244249c72c75627952d615c8e430ce1490a9a608a691f693c43d2b1640f2bca289b6380f8f82119d66c850f91f012cd6a0ddc807292e98657ba0b57761f4b89837c3e051ea246fdb3fd5b25a6788a2a4ef398941e74e9720a328c1ae85dae78c (by decide)
set_option maxRecDepth 4096 in
theorem part_5376_128 : band 5376 128 :=
  band_certified ⟨1,129,39,24,20⟩ _ _ 0x84bbfae3e4a3671ef326d2feefa57e5a107e808b0c655dbf09d989136845994b234c71e3a5d4f2aab8e011f20c35c01f1f3b7ccd5c85fc8a447c98a41a3fb65a41213b5fcd236a4cc1bc249f8402bafaa5cc8a9702bf0fd6bd1176bec143a80cd6fdd5b1f8f9aa1250777110ad5e89d4b3e374fcc46e4a4efe415c7b1ff0ef6463f0857918c4cbe4d76d13e1e375567be12512bfff89b65102329120657be75f92101c73f208cd4793950338a97b9c284963354150547f58ec5edc869b81579a349fe055332506a8dae7403f38a83514489ea19ea4aaa324dde581f0b4354343d6bcea175e77f36b4d545c50f2a4e49693ec8ae (by decide)
set_option maxRecDepth 4096 in
theorem part_5504_128 : band 5504 128 :=
  band_certified ⟨6,128,40,21,21⟩ _ _ 0x404f76c99fbcec8e956db728059c0b47e02580170aa1c567d156fdb8278a63c7029641a77e60b90a0bc0edf8c9d416a1a9e2d1e68a70ee87342a7445150620963b04b209b8dcec4e9c3ce5a5ad662e36c9834ad32d9ca9738189329fc3ba27ec472f11ef23f7ffaa8df9e1dba9a8b08f87ad6fc9b5a3a5fad58db094ff18655df1b9d26fcfc204b1a3cbe306dd3a8cdb858a6825c5540abd0d85e7e79bddfa78b490b104b7f712b1315646a4fd433cc43804bec363f5c1bbf9b30158b66839aefa9904e6fd0135762958fcde22a3653ea7c950cc6371d6a5d74ec719e5737b4fd07f265f08039f9bb6ef49a5bc512bb4abbb0e (by decide)
set_option maxRecDepth 4096 in
theorem part_5632_128 : band 5632 128 :=
  band_certified ⟨2,129,39,26,23⟩ _ _ 0x111cb7fb8fb39691a7cc65931f74389cad24932abfd1090665997d6b25b25e6b2b7ad2b80bf6c5157e7ddb460f93cd5c034da70b4eae95684e1ccb11bc57be15a2fee3370d08ff811bea381f0aa1f2ac90f880b47298bea4fde67363ce83f4a92a6be6d16e87db384714a54cf8910d5bda64da9d353cb1f372284c1d81854691c7dbb8c04016281ef9b99c672e6aed4b9a55f0a4e43589af0ce4d692d58537d6974aa7ef360a511e506133417fef02e8378acd80d97f687ea8a26edb62d89191f94b3e14f38a507fa9897c8cbc712cec5f64ca1a7ee7f71caf7ee25d3742ac298fe6359bb350c92bd2dd7a2ab98d686a6ae060d4205282a88 (by decide)
set_option maxRecDepth 4096 in
theorem part_5760_128 : band 5760 128 :=
  band_certified ⟨8,130,42,21,22⟩ _ _ 0x5673fdb6a983ae3b07c5ccb38c95b975a50bc8196e83fae4b72f6a48743bdc11edd9db6d5af0bfc5a0d92aff71f4fb82f61221a315f65435dd25814cdc7905467ce1b0c04df17067f6d54feb0a5c3a3d7997998e5ab32c6a24b9f66d881f2df5e9644ebbab81ca73233539ed14223195240700e060466424e767a0f4f707683160e70f74d820fe2b6e0ff218834e5e6e05e9bc37a3f7184505333cd35fc51872cb74c36bd83599fc2081bbd8643a2e358d992d0881d3dbcf4924aa68b91d481495b02791e8be364a8b8afe9a00c57b110a66614163c87904a31a7dbcdba614952e2f5f80b59b810c7edcc7a3562926c0bef225c0 (by decide)
set_option maxRecDepth 4096 in
theorem part_5888_52 : band 5888 52 :=
  band_certified ⟨11,134,40,16,17⟩ _ _ 0x11672af40cbe816e159e88f1c12ac111bf388843432a579d866af7659db1784207efa81380d4c0fccee2d765f38d9bb5d9870fc28583252327331ca2d83e0f7ef47e6089d5a0429de01ed09c4d03a6af8e2f4278b6ef1aa80553bead6de42 (by decide)
theorem part_0_256 : band 0 256 := band_append 0 128 128 part_0_128 part_128_128
theorem part_256_256 : band 256 256 := band_append 256 128 128 part_256_128 part_384_128
theorem part_512_256 : band 512 256 := band_append 512 128 128 part_512_128 part_640_128
theorem part_768_256 : band 768 256 := band_append 768 128 128 part_768_128 part_896_128
theorem part_1024_256 : band 1024 256 := band_append 1024 128 128 part_1024_128 part_1152_128
theorem part_1280_256 : band 1280 256 := band_append 1280 128 128 part_1280_128 part_1408_128
theorem part_1536_256 : band 1536 256 := band_append 1536 128 128 part_1536_128 part_1664_128
theorem part_1792_256 : band 1792 256 := band_append 1792 128 128 part_1792_128 part_1920_128
theorem part_2048_256 : band 2048 256 := band_append 2048 128 128 part_2048_128 part_2176_128
theorem part_2304_256 : band 2304 256 := band_append 2304 128 128 part_2304_128 part_2432_128
theorem part_2560_256 : band 2560 256 := band_append 2560 128 128 part_2560_128 part_2688_128
theorem part_2816_256 : band 2816 256 := band_append 2816 128 128 part_2816_128 part_2944_128
theorem part_3072_256 : band 3072 256 := band_append 3072 128 128 part_3072_128 part_3200_128
theorem part_3328_256 : band 3328 256 := band_append 3328 128 128 part_3328_128 part_3456_128
theorem part_3584_256 : band 3584 256 := band_append 3584 128 128 part_3584_128 part_3712_128
theorem part_3840_256 : band 3840 256 := band_append 3840 128 128 part_3840_128 part_3968_128
theorem part_4096_256 : band 4096 256 := band_append 4096 128 128 part_4096_128 part_4224_128
theorem part_4352_256 : band 4352 256 := band_append 4352 128 128 part_4352_128 part_4480_128
theorem part_4608_256 : band 4608 256 := band_append 4608 128 128 part_4608_128 part_4736_128
theorem part_4864_256 : band 4864 256 := band_append 4864 128 128 part_4864_128 part_4992_128
theorem part_5120_256 : band 5120 256 := band_append 5120 128 128 part_5120_128 part_5248_128
theorem part_5376_256 : band 5376 256 := band_append 5376 128 128 part_5376_128 part_5504_128
theorem part_5632_256 : band 5632 256 := band_append 5632 128 128 part_5632_128 part_5760_128
theorem part_0_512 : band 0 512 := band_append 0 256 256 part_0_256 part_256_256
theorem part_512_512 : band 512 512 := band_append 512 256 256 part_512_256 part_768_256
theorem part_1024_512 : band 1024 512 := band_append 1024 256 256 part_1024_256 part_1280_256
theorem part_1536_512 : band 1536 512 := band_append 1536 256 256 part_1536_256 part_1792_256
theorem part_2048_512 : band 2048 512 := band_append 2048 256 256 part_2048_256 part_2304_256
theorem part_2560_512 : band 2560 512 := band_append 2560 256 256 part_2560_256 part_2816_256
theorem part_3072_512 : band 3072 512 := band_append 3072 256 256 part_3072_256 part_3328_256
theorem part_3584_512 : band 3584 512 := band_append 3584 256 256 part_3584_256 part_3840_256
theorem part_4096_512 : band 4096 512 := band_append 4096 256 256 part_4096_256 part_4352_256
theorem part_4608_512 : band 4608 512 := band_append 4608 256 256 part_4608_256 part_4864_256
theorem part_5120_512 : band 5120 512 := band_append 5120 256 256 part_5120_256 part_5376_256
theorem part_5632_308 : band 5632 308 := band_append 5632 256 52 part_5632_256 part_5888_52
theorem part_0_1024 : band 0 1024 := band_append 0 512 512 part_0_512 part_512_512
theorem part_1024_1024 : band 1024 1024 := band_append 1024 512 512 part_1024_512 part_1536_512
theorem part_2048_1024 : band 2048 1024 := band_append 2048 512 512 part_2048_512 part_2560_512
theorem part_3072_1024 : band 3072 1024 := band_append 3072 512 512 part_3072_512 part_3584_512
theorem part_4096_1024 : band 4096 1024 := band_append 4096 512 512 part_4096_512 part_4608_512
theorem part_5120_820 : band 5120 820 := band_append 5120 512 308 part_5120_512 part_5632_308
theorem part_0_2048 : band 0 2048 := band_append 0 1024 1024 part_0_1024 part_1024_1024
theorem part_2048_2048 : band 2048 2048 := band_append 2048 1024 1024 part_2048_1024 part_3072_1024
theorem part_4096_1844 : band 4096 1844 := band_append 4096 1024 820 part_4096_1024 part_5120_820
theorem part_0_4096 : band 0 4096 := band_append 0 2048 2048 part_0_2048 part_2048_2048
theorem part_0_5940 : band 0 5940 := band_append 0 4096 1844 part_0_4096 part_4096_1844

theorem finite_47524 (m : ℕ) (hm : m ≤ 47524) (h7 : m % 8 = 7) (h15 : m ≠ 15) : Accepts m := by
  have h := part_0_5940 (m/8) (by omega)
  have he : 8*(0+m/8)+7=m := by omega
  rw [he] at h
  exact h.resolve_left h15

end NonnegativeMatrixNorm.Packed

/-!
Integration of the quaternion-cone and cyclic certificates with the exact catalogue root.
The rank-one, scaling and cyclic lemmas below are copied from KoaOkano's R1 reduction
at commit 74646f8b41994ea1b73410ea2f3d27247b1d5b35, lines 20–175.
The constructions are credited there to Sébastien Palcoux.
https://github.com/KoaOkano/open-math-agents/blob/74646f8b41994ea1b73410ea2f3d27247b1d5b35/reductions/mo-314293.R1.lean
-/

namespace NonnegativeMatrixNorm.Integration

open OMA.S_mo_314293
open Finset

private abbrev Vec := Fin 3 → ℕ

private def Represents (m : ℕ) : Prop :=
  ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsGreatest (sqNormValues A) (m : ℝ)

private def energy (A : Matrix (Fin 3) (Fin 3) ℕ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2

private theorem attains {m : ℕ} {A : Matrix (Fin 3) (Fin 3) ℕ}
    (x : Fin 3 → ℝ) (hx : ∑ i, x i ^ 2 = 1) (he : energy A x = m)
    (hu : ∀ y : Fin 3 → ℝ, ∑ i, y i ^ 2 = 1 → energy A y ≤ m) : Represents m := by
  refine ⟨A, ⟨x, hx, he.symm⟩, ?_⟩
  rintro z ⟨y, hy, rfl⟩
  exact hu y hy

private def sizeSq (v : Vec) : ℕ := ∑ i, v i ^ 2

private def gram (u v : Vec) : ℕ := ∑ i, u i * v i

private def outer (u v : Vec) : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j => u i * v j

private theorem energy_outer (u v : Vec) (x : Fin 3 → ℝ) :
    energy (outer u v) x = (sizeSq u : ℝ) * (∑ j, (v j : ℝ) * x j) ^ 2 := by
  simp only [energy, outer, Matrix.of_apply, Nat.cast_mul, mul_assoc, ← mul_sum, mul_pow,
    ← sum_mul, sizeSq, Nat.cast_sum, Nat.cast_pow]

private theorem represents_outer (u v : Vec) : Represents (sizeSq u * sizeSq v) := by
  let Q : ℝ := sizeSq v
  have hQ : Q = ∑ j, (v j : ℝ) ^ 2 := by simp [Q, sizeSq]
  have hQnon : 0 ≤ Q := by dsimp [Q]; positivity
  have up : ∀ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 →
      energy (outer u v) x ≤ ((sizeSq u * sizeSq v : ℕ) : ℝ) := by
    intro x hx
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun j => (v j : ℝ)) x
    rw [hx, mul_one, ← hQ] at hc
    rw [energy_outer, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  by_cases zero : Q = 0
  · let x : Fin 3 → ℝ := ![1, 0, 0]
    have hx : ∑ i, x i ^ 2 = 1 := by simp [x, Fin.sum_univ_succ]
    have hC := up x hx
    have htarget : ((sizeSq u * sizeSq v : ℕ) : ℝ) = 0 := by
      rw [Nat.cast_mul, show (sizeSq v : ℝ) = 0 from zero, mul_zero]
    have hn : 0 ≤ energy (outer u v) x := sum_nonneg (fun _ _ => sq_nonneg _)
    exact attains x hx (le_antisymm hC (htarget ▸ hn)) up
  · have hQpos : 0 < Q := lt_of_le_of_ne hQnon (Ne.symm zero)
    let d := Real.sqrt Q
    have hd : 0 < d := Real.sqrt_pos.2 hQpos
    have hd2 : d ^ 2 = Q := Real.sq_sqrt hQnon
    let x : Fin 3 → ℝ := fun j => (v j : ℝ) / d
    have hx : ∑ i, x i ^ 2 = 1 := by
      simp only [x, div_pow, ← sum_div, ← hQ, hd2, div_self zero]
    have hdot : ∑ j, (v j : ℝ) * x j = Q / d := by
      simp only [x, ← mul_div_assoc, ← sum_div, ← pow_two, ← hQ]
    have hE : energy (outer u v) x = ((sizeSq u * sizeSq v : ℕ) : ℝ) := by
      rw [energy_outer, hdot, div_pow, hd2, Nat.cast_mul, ← show Q = (sizeSq v : ℝ) from rfl]
      congr 1
      rw [pow_two, mul_div_cancel_right₀ _ zero]
    exact attains x hx hE up

private theorem represents_square_sum (a b c : ℕ) : Represents (a ^ 2 + b ^ 2 + c ^ 2) := by
  simpa [sizeSq, Fin.sum_univ_succ, add_assoc] using represents_outer ![a, b, c] ![1, 0, 0]

private theorem represents_scale {m : ℕ} (h : Represents m) (d : ℕ) :
    Represents (d ^ 2 * m) := by
  obtain ⟨A, hA, hmax⟩ := h
  obtain ⟨x, hx, hE⟩ := hA
  let B : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j => d * A i j
  have he (y : Fin 3 → ℝ) : energy B y = (d : ℝ) ^ 2 * energy A y := by
    simp only [energy, B, Matrix.of_apply, Nat.cast_mul, mul_assoc, ← mul_sum, mul_pow, ← mul_sum]
  apply attains x hx
  · rw [he, ← show (m : ℝ) = energy A x from hE, Nat.cast_mul, Nat.cast_pow]
  · intro y hy
    have hmem : energy A y ∈ sqNormValues A := ⟨y, hy, rfl⟩
    rw [he, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (hmax hmem) (sq_nonneg _)

private def pairMatrix (u v : Vec) : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j => (![u i, v i, 0] : Vec) j

private theorem energy_pair (u v : Vec) (x : Fin 3 → ℝ) :
    energy (pairMatrix u v) x =
      (sizeSq u : ℝ) * x 0 ^ 2 + 2 * (gram u v : ℝ) * x 0 * x 1 +
        (sizeSq v : ℝ) * x 1 ^ 2 := by
  simp [energy, pairMatrix, sizeSq, gram, Fin.sum_univ_succ]
  ring

private def goodPair (m : ℕ) (u v : Vec) : Prop :=
  sizeSq u < m ∧ sizeSq v ≤ m ∧ (m - sizeSq u) * (m - sizeSq v) = gram u v ^ 2

private instance (m : ℕ) (u v : Vec) : Decidable (goodPair m u v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem represents_pair {m : ℕ} {u v : Vec} (h : goodPair m u v) : Represents m := by
  obtain ⟨ha, hb, hc⟩ := h
  let R : ℝ := (m : ℝ) - sizeSq u
  let D : ℝ := gram u v
  have hR : 0 < R := sub_pos.mpr (by exact_mod_cast ha)
  have hdet : R * ((m : ℝ) - sizeSq v) = D ^ 2 := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) hc
    simpa only [R, D, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ha.le, Nat.cast_sub hb] using hh
  have eqn (x : Fin 3 → ℝ) :
      R * ((m : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - energy (pairMatrix u v) x) =
        (R * x 0 - D * x 1) ^ 2 := by
    rw [energy_pair]
    dsimp [R, D] at hdet ⊢
    linear_combination x 1 ^ 2 * hdet
  let denom := Real.sqrt (D ^ 2 + R ^ 2)
  have hdenarg : 0 < D ^ 2 + R ^ 2 := by positivity
  have hden : denom ≠ 0 := (Real.sqrt_pos.2 hdenarg).ne'
  have hden2 : denom ^ 2 = D ^ 2 + R ^ 2 := Real.sq_sqrt hdenarg.le
  let x : Fin 3 → ℝ := ![D / denom, R / denom, 0]
  have hx01 : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
    rw [← add_div, hden2, div_self hdenarg.ne']
  have hx : ∑ i, x i ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ, x] using hx01
  have hz : R * x 0 - D * x 1 = 0 := by
    simp [x]
    ring
  have he := eqn x
  rw [hx01, mul_one, hz, zero_pow (by decide : 2 ≠ 0)] at he
  apply attains x hx (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hR.ne')).symm
  intro y hy
  have hxy : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
    have hh : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hy
    linarith [sq_nonneg (y 2)]
  have hopen : 0 ≤ R * ((m : ℝ) * (y 0 ^ 2 + y 1 ^ 2) - energy (pairMatrix u v) y) :=
    (eqn y).symm ▸ sq_nonneg (R * y 0 - D * y 1)
  have bound := sub_nonneg.mp (nonneg_of_mul_nonneg_right hopen hR)
  exact bound.trans (by simpa using mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg m))

private theorem represents_cyclic {m a b c : ℕ}
    (h : (a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2 = 2 * m) : Represents m := by
  let u : Vec := ![a, b, c]
  let v : Vec := ![b, c, a]
  have hsize : sizeSq u = sizeSq v := by
    simp [u, v, sizeSq, Fin.sum_univ_succ]
    ring
  have hm : m = sizeSq u + gram u v := by
    simp [u, v, sizeSq, gram, Fin.sum_univ_succ]
    nlinarith
  by_cases hd : gram u v = 0
  · have he : m = a ^ 2 + b ^ 2 + c ^ 2 := by
      simpa [u, sizeSq, Fin.sum_univ_succ, hd, add_assoc] using hm
    rw [he]
    exact represents_square_sum a b c
  · apply represents_pair (u := u) (v := v)
    constructor
    · omega
    constructor
    · omega
    · have hu : m - sizeSq u = gram u v := by omega
      rw [← hsize, hu, pow_two]


theorem packed_represents (m : ℕ) (h : Packed.Accepts m) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsGreatest (sqNormValues A) (m : ℝ) := by
  rcases h with ⟨g,h,e,t,rfl⟩ | ⟨a,b,c,rfl⟩
  · let a := 2*(g+h)
    let d := 2*t+1
    let c := a+d+2*e
    let b := c+2*g
    have qa : a%2=0 := by dsimp [a]; omega
    have qb : b%2=1 := by dsimp [b,c,d,a]; omega
    have qc : c%2=1 := by dsimp [c,d,a]; omega
    have qd : d%2=1 := by dsimp [d]; omega
    have h := quaternion_cone a b c d qa qb qc qd
      (by dsimp [b]; omega) (by dsimp [c]; omega)
      (by dsimp [b,a]; omega) (by dsimp [c]; omega)
    simpa only [Packed.four, a,b,c,d, pow_two] using h
  · apply represents_cyclic (a:=a) (b:=b) (c:=c)
    unfold Packed.cyclic
    ring


theorem from_seven (hleg : ∀ n : ℕ, (∃ a b c : ℕ, a^2+b^2+c^2=n) ↔
    ¬ ∃ k u : ℕ, n=4^k*(8*u+7))
    (hseven : ∀ n : ℕ, n%8=7 → n≠15 → Represents n) :
    ∀ n : ℕ, Represents n := by
  intro n
  by_cases hex : ∃ k u : ℕ, n=4^k*(8*u+7)
  · obtain ⟨k,b,rfl⟩ := hex
    have base : Represents (8*b+7) := by
      by_cases h15 : 8*b+7=15
      · rw [h15]
        have hn : sizeSq ![1,1,1] * sizeSq ![2,1,0] = 15 := by decide
        rw [← hn]
        exact represents_outer _ _
      · exact hseven _ (by omega) h15
    have he : 4^k=(2^k)^2 := by rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; norm_num
    rw [he]
    exact represents_scale base (2^k)
  · obtain ⟨x,y,z,rfl⟩ := (hleg n).mpr hex
    exact represents_square_sum x y z

end NonnegativeMatrixNorm.Integration

namespace MatrixNormShortTail

private theorem transform (m : ℕ) (a b c d : ℤ) (ha : 0 ≤ a)
    (hcd : (c-d) % 3 = a % 3) (ha2 : a % 2 = 0)
    (hb : b % 2 = 1) (hc : c % 2 = 1) (hd : d % 2 = 1)
    (hn : a^2+b^2+c^2+d^2=(m:ℤ)) (hbound : 27*(b^2+c^2+d^2) ≤ a^2) :
    ∃ a x y z t : ℤ, 0 ≤ a ∧
      3*((3*x-a)^2+(3*y-2*a)^2+(3*z-2*a)^2+(3*t)^2) ≤ a^2 ∧
      x^2+y^2+z^2+t^2=(m:ℤ) ∧ x%2=0 ∧ y%2=1 ∧ z%2=1 ∧ t%2=1 := by
  let x := (a+2*c-2*d)/3
  let y := (2*a+c+2*d)/3
  let z := (2*a-2*c-d)/3
  have hx : 3*x = a+2*c-2*d := by dsimp [x]; omega
  have hy : 3*y = 2*a+c+2*d := by dsimp [y]; omega
  have hz : 3*z = 2*a-2*c-d := by dsimp [z]; omega
  have hnorm : (3*x)^2+(3*y)^2+(3*z)^2+(3*b)^2 =
      9*(a^2+b^2+c^2+d^2) := by rw [hx,hy,hz]; ring
  have herr : (3*x-a)^2+(3*y-2*a)^2+(3*z-2*a)^2+(3*b)^2 =
      9*(b^2+c^2+d^2) := by rw [hx,hy,hz]; ring
  refine ⟨a,x,y,z,b,ha,?_,?_,?_,?_,?_,hb⟩
  · rw [herr]
    linarith
  · nlinarith only [hn,hnorm]
  · omega
  · omega
  · omega

private theorem choose_trace (u v w : ℤ) (hp : u%3≠0 ∨ v%3≠0 ∨ w%3≠0) :
    ∃ i j k : ℤ, i^2+j^2+k^2 = u^2+v^2+w^2 ∧ (i+j+k)%3 ≠ 0 := by
  by_cases hs : (u+v+w)%3=0
  · rcases hp with hu|hv|hw
    · exact ⟨-u,v,w,by ring,by omega⟩
    · exact ⟨u,-v,w,by ring,by omega⟩
    · exact ⟨u,v,-w,by ring,by omega⟩
  · exact ⟨u,v,w,rfl,hs⟩

private theorem primitive
    (three : ∀ n : ℕ, n%8=3 → ∃ u v w : ℕ, n=u^2+v^2+w^2)
    (n : ℕ) (hn : n%8=3) :
    ∃ u v w : ℤ, u^2+v^2+w^2=(n:ℤ) ∧ (u%3≠0 ∨ v%3≠0 ∨ w%3≠0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨u,v,w,hs⟩ := three n hn
    by_cases hp : u%3 ≠ 0 ∨ v%3 ≠ 0 ∨ w%3 ≠ 0
    · refine ⟨u,v,w,?_,?_⟩
      · exact_mod_cast hs.symm
      · exact_mod_cast hp
    · push Not at hp
      obtain ⟨u',hu⟩ := Nat.dvd_of_mod_eq_zero hp.1
      obtain ⟨v',hv⟩ := Nat.dvd_of_mod_eq_zero hp.2.1
      obtain ⟨w',hw⟩ := Nat.dvd_of_mod_eq_zero hp.2.2
      let smaller := u'^2+v'^2+w'^2
      have hnine : n=9*smaller := by rw [hs,hu,hv,hw]; dsimp [smaller]; ring
      obtain ⟨x,y,z,hxyz,hp'⟩ := ih smaller (by omega) (by omega)
      obtain ⟨i,j,k,hij,htr⟩ := choose_trace x y z hp'
      let s := i+j+k
      have hsize : (n:ℤ)=9*(smaller:ℤ) := by exact_mod_cast hnine
      refine ⟨3*i-2*s,3*j-2*s,3*k-2*s,?_,Or.inl ?_⟩
      · calc
          _ = 9*(i^2+j^2+k^2) := by dsimp [s]; ring
          _ = _ := by rw [hij,hxyz,hsize]
      · dsimp [s]; omega

private theorem residues (x : ℤ) : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega

private theorem sign_choice (x a : ℤ) (hx : x%3≠0) (ha : a%3≠0) :
    x%3=a%3 ∨ (-x)%3=a%3 := by
  rcases residues x with e|e|e <;> rcases residues a with f|f|f <;> omega

private theorem pair_nonzero (a u v : ℤ) (ha : a%3≠0) (hu : u%3≠0) :
    ∃ c d : ℤ, c^2+d^2=u^2+v^2 ∧ (c-d)%3=a%3 := by
  by_cases hd : (u-v)%3=0
  · have hh : (u+v)%3≠0 := by omega
    rcases sign_choice (u+v) a hh ha with e|e
    · exact ⟨u,-v,by ring,by omega⟩
    · exact ⟨-u,v,by ring,by omega⟩
  · rcases sign_choice (u-v) a hd ha with e|e
    · exact ⟨u,v,rfl,e⟩
    · exact ⟨-u,-v,by ring,by omega⟩

private theorem choose_pair (a u v w : ℤ) (hp : u%3≠0 ∨ v%3≠0 ∨ w%3≠0) :
    ∃ b c d : ℤ, b^2+c^2+d^2=u^2+v^2+w^2 ∧ (c-d)%3=a%3 := by
  by_cases ha : a%3=0
  · by_cases h₁ : u%3=v%3
    · exact ⟨w,u,v,by ring,by omega⟩
    by_cases h₂ : u%3=(-v)%3
    · exact ⟨w,u,-v,by ring,by omega⟩
    by_cases h₃ : u%3=w%3
    · exact ⟨v,u,w,by ring,by omega⟩
    by_cases h₄ : u%3=(-w)%3
    · exact ⟨v,u,-w,by ring,by omega⟩
    by_cases h₅ : v%3=w%3
    · exact ⟨u,v,w,rfl,by omega⟩
    refine ⟨u,v,-w,by ring,?_⟩
    rcases residues u with e|e|e <;> rcases residues v with f|f|f <;>
      rcases residues w with g|g|g <;> omega
  · rcases hp with hu|hv|hw
    · obtain ⟨c,d,hs,ht⟩ := pair_nonzero a u v ha hu
      exact ⟨w,c,d,by linarith,ht⟩
    · obtain ⟨c,d,hs,ht⟩ := pair_nonzero a v u ha hv
      exact ⟨w,c,d,by linarith,ht⟩
    · obtain ⟨c,d,hs,ht⟩ := pair_nonzero a w u ha hw
      exact ⟨v,c,d,by linarith,ht⟩

private theorem square_mod_four (x : ℤ) : x^2%4=x%2 := by
  have he : x=4*(x/4)+x%4 := by omega
  have hsq : x^2=4*(4*(x/4)^2+2*(x/4)*(x%4))+(x%4)^2 := by
    conv_lhs => rw [he]
    ring
  have h : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases h with h|h|h|h <;> rw [h] at hsq <;> norm_num at hsq <;> omega

theorem raw
    (three : ∀ n : ℕ, n%8=3 → ∃ u v w : ℕ, n=u^2+v^2+w^2)
    (m : ℕ) (large : 47524 ≤ m) (residue : m%8=7) :
    ∃ a x y z t : ℤ, 0 ≤ a ∧
      3*((3*x-a)^2+(3*y-2*a)^2+(3*z-2*a)^2+(3*t)^2) ≤ a^2 ∧
      x^2+y^2+z^2+t^2=(m:ℤ) ∧ x%2=0 ∧ y%2=1 ∧ z%2=1 ∧ t%2=1 := by
  let k := (m.sqrt-2)/4
  let a := 4*k+2
  have hroot : 218 ≤ m.sqrt := Nat.le_sqrt.mpr (by omega)
  have has : a ≤ m.sqrt := by dsimp [a,k]; omega
  have hgap : m.sqrt+1 ≤ a+4 := by dsimp [a,k]; omega
  have hab : 218 ≤ a := by dsimp [a,k]; omega
  have hlo : a^2 ≤ m := (Nat.pow_le_pow_left has 2).trans (Nat.sqrt_le' m)
  have hhi : m < (a+4)^2 := (Nat.lt_succ_sqrt' m).trans_le (Nat.pow_le_pow_left hgap 2)
  have hform : a^2=8*(2*k^2+2*k)+4 := by dsimp [a]; ring
  let remn := m-a^2
  have hsum : a^2+remn=m := by dsimp [remn]; omega
  have hrem : remn%8=3 := by omega
  obtain ⟨u,v,w,huvw,hp⟩ := primitive three remn hrem
  obtain ⟨b,c,d,hs,hcd⟩ := choose_pair a u v w hp
  have hn : (a:ℤ)^2+(remn:ℤ)=m := by exact_mod_cast hsum
  have hrem' : (remn:ℤ)%8=3 := by exact_mod_cast hrem
  have hnorm : b^2+c^2+d^2=remn := hs.trans huvw
  have hodd : b%2=1 ∧ c%2=1 ∧ d%2=1 := by
    have hb := square_mod_four b
    have hc := square_mod_four c
    have hd := square_mod_four d
    have hf : (b^2+c^2+d^2)%4=3 := by rw [hnorm]; omega
    rw [Int.add_emod, Int.add_emod (b^2) (c^2), hb,hc,hd] at hf
    clear * - hf
    omega
  have hib : (218:ℤ) ≤ a := by exact_mod_cast hab
  have hih : (m:ℤ) < ((a:ℤ)+4)^2 := by exact_mod_cast hhi
  have hquad : 0 ≤ ((a:ℤ)-218)*((a:ℤ)+2) :=
    mul_nonneg (by omega) (by omega)
  have hdiv : (a:ℤ)=4*(k:ℤ)+2 := by exact_mod_cast (rfl : a=4*k+2)
  apply transform m a b c d (by positivity) hcd (by omega) hodd.1 hodd.2.1 hodd.2.2
  · nlinarith only [hn,hnorm]
  · nlinarith only [hn,hnorm,hquad,hih]

end MatrixNormShortTail

namespace NonnegativeMatrixNorm

private theorem abs_sum_three (a u v w t : ℤ) (ha : 0 ≤ a)
    (h : 3 * (u^2+v^2+w^2+t^2) ≤ a^2) : |u|+|v|+|w| ≤ a := by
  apply (sq_le_sq₀ (by positivity) ha).mp
  have hu : |u|^2=u^2 := sq_abs _
  have hv : |v|^2=v^2 := sq_abs _
  have hw : |w|^2=w^2 := sq_abs _
  nlinarith only [h, hu, hv, hw, sq_nonneg t,
    sq_nonneg (|u|-|v|), sq_nonneg (|v|-|w|), sq_nonneg (|w|-|u|)]

theorem near_axis_cone (a x y z t : ℤ) (ha : 0 ≤ a)
    (h : 3*((3*x-a)^2+(3*y-2*a)^2+(3*z-2*a)^2+(3*t)^2) ≤ a^2) :
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ |y-z| ≤ x ∧ x+|t| ≤ y ∧ x+|t| ≤ z := by
  let u := 3*x-a
  let v := 3*y-2*a
  let w := 3*z-2*a
  let e := 3*t
  have h0 : 3*(u^2+v^2+w^2+e^2) ≤ a^2 := h
  have h1 := abs_sum_three a u v w e ha h0
  have h2 := abs_sum_three a u v e w ha (by linarith only [h0])
  have h3 := abs_sum_three a u w e v ha (by linarith only [h0])
  have hu := abs_le.mp (le_refl |u|)
  have hv := abs_le.mp (le_refl |v|)
  have hw := abs_le.mp (le_refl |w|)
  have hE : |e| = 3 * |t| := by simp [e, abs_mul]
  have hx := abs_nonneg u
  have hy := abs_nonneg v
  have hz := abs_nonneg w
  dsimp [u,v,w] at hu hv hw
  rw [hE] at h2 h3
  dsimp [u,v,w] at h1 h2 h3 hx hy hz
  exact ⟨by omega, by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩,
    by omega, by omega⟩

theorem near_axis_realizes (m : ℕ) (a x y z t : ℤ) (ha : 0 ≤ a)
    (h : 3*((3*x-a)^2+(3*y-2*a)^2+(3*z-2*a)^2+(3*t)^2) ≤ a^2)
    (hn : x^2+y^2+z^2+t^2 = (m : ℤ))
    (hx : x%2=0) (hy : y%2=1) (hz : z%2=1) (ht : t%2=1) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsGreatest (OMA.S_mo_314293.sqNormValues A) (m : ℝ) := by
  obtain ⟨hX,hY,hZ,hYZ,hT1,hT2⟩ := near_axis_cone a x y z t ha h
  have hTa : |t|%2=1 := by rcases le_total 0 t with h | h <;> simp [abs_of_nonneg,abs_of_nonpos,h] <;> omega
  have hTS : |t|^2=t^2 := sq_abs _
  have hT := abs_nonneg t
  have hU := abs_le.mp hYZ
  lift x to ℕ using hX
  lift y to ℕ using hY
  lift z to ℕ using hZ
  let d := t.natAbs
  have hd : (d : ℤ) = |t| := Int.natCast_natAbs _
  have hdn : d%2=1 := by omega
  have hn' : x^2+y^2+z^2+d^2=m := by
    exact_mod_cast (show (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2+(d:ℤ)^2=(m:ℤ) by rw [hd,hTS]; exact hn)
  rcases le_total z y with hzy | hyz
  · rw [← hn']
    exact quaternion_cone x y z d (by omega) (by omega) (by omega) hdn hzy
      (by omega) (by omega) (by omega)
  · have hn'' : x^2+z^2+y^2+d^2=m := by omega
    rw [← hn'']
    exact quaternion_cone x z y d (by omega) (by omega) (by omega) hdn hyz
      (by omega) (by omega) (by omega)

end NonnegativeMatrixNorm

namespace NonnegativeMatrixNorm

theorem three_mod_eight (n : ℕ) (hn : n%8=3) :
    ∃ u v w : ℕ, n=u^2+v^2+w^2 := by
  have h := (ThreeSquares.sum_three_sq_iff n).mpr (by
    rintro ⟨k,b,rfl⟩
    cases k with
    | zero => simp at hn
    | succ k =>
      have hd : 4 ∣ 4^(k+1)*(8*b+7) := ⟨4^k*(8*b+7), by ring⟩
      omega)
  obtain ⟨u,v,w,h⟩ := h
  exact ⟨u,v,w,h.symm⟩

theorem root_from_small (small : ∀ m : ℕ, m≤47524 → m%8=7 → m≠15 → Packed.Accepts m) :
    type_of% @OMA.S_mo_314293.main := by
  apply Integration.from_seven ThreeSquares.sum_three_sq_iff
  intro m h7 h15
  by_cases hm : m≤47524
  · exact Integration.packed_represents m (small m hm h7 h15)
  · obtain ⟨a,x,y,z,t,ha,h,hn,hx,hy,hz,ht⟩ :=
      MatrixNormShortTail.raw three_mod_eight m (by omega) h7
    exact near_axis_realizes m a x y z t ha h hn hx hy hz ht

end NonnegativeMatrixNorm

theorem OMA.solution : type_of% @OMA.S_mo_314293.main :=
  NonnegativeMatrixNorm.root_from_small NonnegativeMatrixNorm.Packed.finite_47524
