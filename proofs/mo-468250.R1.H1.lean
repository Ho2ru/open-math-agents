import OMAReductions.R_mo_468250_R1
import Mathlib

/-! Mahler separation from the resultant and a Vandermonde determinant estimate. -/


namespace MahlerSeparation

theorem norm_det_vandermonde_sq {d : ℕ} (v : Fin d → ℂ) :
    ‖(Matrix.vandermonde v).det‖ ^ 2 = ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖v i - v j‖ := by
  classical
  have hsplit (i : Fin d) : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => h.lt_or_gt.elim Or.inr Or.inl⟩
  have hlower :
      (∏ i : Fin d, ∏ j ∈ Finset.Iio i, ‖v i - v j‖) =
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖v j - v i‖ := by
    apply Finset.prod_comm'
    intro i j
    simp
  have hupper :
      (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖v j - v i‖) =
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖v i - v j‖ :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => norm_sub_rev _ _
  rw [Matrix.det_vandermonde]
  simp_rw [Complex.norm_prod, pow_two]
  calc
    _ = (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖v i - v j‖) *
        (∏ i : Fin d, ∏ j ∈ Finset.Iio i, ‖v i - v j‖) :=
      congrArg₂ (· * ·) hupper hlower.symm
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_union (Finset.disjoint_Ioi_Iio i), hsplit i]

end MahlerSeparation

namespace MahlerSeparation

open scoped BigOperators

private theorem norm_pow_sub_pow_bound (x y : ℂ) (B : ℝ)
    (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) {k D : ℕ} (hk : k ≤ D) :
    ‖x ^ k - y ^ k‖ ≤ (k : ℝ) * ‖x - y‖ * B ^ D := by
  have hB0 : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans hB
  have hsum : ‖∑ r ∈ Finset.range k, x ^ r * y ^ (k - 1 - r)‖ ≤ (k : ℝ) * B ^ D :=
    calc
      _ ≤ ∑ r ∈ Finset.range k, ‖x ^ r * y ^ (k - 1 - r)‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range k, B ^ D := by
        apply Finset.sum_le_sum
        intro r hr
        have hrk := Finset.mem_range.mp hr
        rw [norm_mul, norm_pow, norm_pow]
        calc
          _ ≤ B ^ r * B ^ (k - 1 - r) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
              (pow_le_pow_left₀ (norm_nonneg _) hy _)
              (pow_nonneg (norm_nonneg _) _) (pow_nonneg hB0 _)
          _ = B ^ (r + (k - 1 - r)) := (pow_add _ _ _).symm
          _ ≤ B ^ D := pow_le_pow_right₀ hB (by omega)
      _ = (k : ℝ) * B ^ D := by simp [nsmul_eq_mul]
  rw [← geom_sum₂_mul x y k, norm_mul]
  calc
    _ ≤ ((k : ℝ) * B ^ D) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    _ = _ := by ring

private theorem vandermonde_bound_ordered {d : ℕ} (v : Fin d → ℂ) {i j : Fin d}
    (hij : i ≠ j) (hijNorm : ‖v j‖ ≤ ‖v i‖) :
    ‖(Matrix.vandermonde v).det‖ ≤
      (d.factorial : ℝ) * d * ‖v i - v j‖ * (∏ t, max 1 ‖v t‖) ^ (d - 1) := by
  classical
  let A := Matrix.vandermonde v
  let B := A.updateRow i (A i + (-1 : ℂ) • A j)
  let H (t : Fin d) : ℝ := max 1 ‖v t‖
  let c : ℝ := (d : ℝ) * ‖v i - v j‖
  let C : ℝ := c * (∏ t, H t) ^ (d - 1)
  have hdet : B.det = A.det := Matrix.det_updateRow_add_smul_self A hij (-1 : ℂ)
  have hHi (t : Fin d) : 1 ≤ H t := le_max_left _ _
  have hHv (t : Fin d) : ‖v t‖ ≤ H t := le_max_right _ _
  have diag (t : Fin d) : B i t = v i ^ t.val - v j ^ t.val := by
    dsimp only [B]
    rw [Matrix.updateRow_self]
    simp [A, Matrix.vandermonde_apply, Pi.add_apply, sub_eq_add_neg]
  have off (r t : Fin d) (hr : r ≠ i) : B r t = v r ^ t.val := by
    dsimp only [B]
    rw [Matrix.updateRow_ne hr]
    rfl
  have entries (r t : Fin d) :
      ‖B r t‖ ≤ (if r = i then c else 1) * H r ^ (d - 1) := by
    have htd : t.val ≤ d - 1 := by have := t.isLt; omega
    by_cases hr : r = i
    · subst r
      rw [diag, if_pos rfl]
      have ht : (t.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast t.isLt.le
      have hbase := norm_pow_sub_pow_bound (v i) (v j) (H i) (hHi i) (hHv i)
        (hijNorm.trans (hHv i)) htd
      exact hbase.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
        (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (hHi i)) _))
    · rw [off r t hr, if_neg hr, one_mul, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hHv r) _).trans
        (pow_le_pow_right₀ (hHi r) htd)
  let term (σ : Equiv.Perm (Fin d)) : ℂ :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ t, B t (σ t)
  have expand : B.det = ∑ σ, term σ := by
    rw [← Matrix.det_transpose B, Matrix.det_apply']
    rfl
  have bound (σ : Equiv.Perm (Fin d)) : ‖term σ‖ ≤ C := by
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    dsimp only [term]
    rw [norm_mul, hsign, one_mul, norm_prod]
    calc
      _ ≤ ∏ r : Fin d, (if r = i then c else 1) * H r ^ (d - 1) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun r _ => entries r (σ r))
      _ = C := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, Fintype.prod_ite_eq']
  calc
    ‖(Matrix.vandermonde v).det‖ = ‖B.det‖ := congrArg norm hdet.symm
    _ = ‖∑ σ, term σ‖ := congrArg norm expand
    _ ≤ ∑ σ, ‖term σ‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), C := Finset.sum_le_sum fun σ _ => bound σ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      dsimp [C, c, H]
      ring

theorem vandermonde_bound {d : ℕ} (v : Fin d → ℂ) {i j : Fin d} (hij : i ≠ j) :
    ‖(Matrix.vandermonde v).det‖ ≤
      (d.factorial : ℝ) * d * ‖v i - v j‖ * (∏ t, max 1 ‖v t‖) ^ (d - 1) := by
  rcases le_total ‖v j‖ ‖v i‖ with h | h
  · exact vandermonde_bound_ordered v hij h
  · simpa only [norm_sub_rev (v j) (v i)] using vandermonde_bound_ordered v hij.symm h

end MahlerSeparation

open scoped BigOperators

namespace MahlerSeparation

open Polynomial

theorem enumerate_roots (P : Polynomial ℂ) (d : ℕ)
    (hdeg : P.natDegree = d) (hsep : P.Separable) :
    ∃ v : Fin d ↪ ℂ, P.roots = ((Finset.univ : Finset (Fin d)).map v).val := by
  classical
  let T := P.roots.toFinset
  have hnodup := Polynomial.nodup_roots hsep
  have hcard : Fintype.card ↥T = d := by
    rw [Fintype.card_coe]
    change P.roots.toFinset.card = d
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hdeg]
  let e : Fin d ≃ ↥T := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin d ↪ ℂ := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))
  have hv : ((Finset.univ : Finset (Fin d)).map v) = T := by
    ext r
    constructor
    · intro hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hr
      exact (e i).property
    · intro hr
      refine Finset.mem_map.mpr ⟨e.symm ⟨r, hr⟩, Finset.mem_univ _, ?_⟩
      change (e (e.symm ⟨r, hr⟩)).val = r
      rw [e.apply_symm_apply]
  refine ⟨v, ?_⟩
  rw [hv]
  exact hnodup.dedup.symm

private theorem eval_derivative_at_root (P : Polynomial ℂ) {r : ℂ}
    (hr : r ∈ P.roots) :
    P.derivative.eval r =
      P.leadingCoeff * ((P.roots.erase r).map (r - ·)).prod := by
  classical
  have hfactor : P = C P.leadingCoeff *
      ((X - C r) * ((P.roots.erase r).map (fun a => X - C a)).prod) := by
    calc
      P = C P.leadingCoeff * (P.roots.map (fun a => X - C a)).prod :=
        (IsAlgClosed.splits P).eq_prod_roots
      _ = _ := by
        have h := congrArg
          (fun t : Multiset ℂ => C P.leadingCoeff * (t.map (fun a => X - C a)).prod)
          (Multiset.cons_erase hr).symm
        simpa only [Multiset.map_cons, Multiset.prod_cons] using h
  conv_lhs => rw [hfactor]
  simp [derivative_mul, eval_multiset_prod]

private theorem norm_resultant_eq (P : Polynomial ℂ) (d : ℕ) (v : Fin d ↪ ℂ)
    (hdeg : P.natDegree = d)
    (hroots : P.roots = ((Finset.univ : Finset (Fin d)).map v).val) :
    ‖P.resultant P.derivative d (d - 1)‖ =
      ‖P.leadingCoeff‖ ^ (d - 1) *
        (‖P.leadingCoeff‖ ^ d * ‖(Matrix.vandermonde (v : Fin d → ℂ)).det‖ ^ 2) := by
  classical
  have hev (i : Fin d) :
      P.derivative.eval (v i) = P.leadingCoeff *
        ∏ j ∈ Finset.univ.erase i, (v i - v j) := by
    have hi : v i ∈ P.roots := by
      rw [hroots]
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have herase : P.roots.erase (v i) = ((Finset.univ.erase i).map v).val := by
      rw [hroots, Finset.map_erase, Finset.erase_val]
    rw [eval_derivative_at_root P hi, herase, Finset.prod_map_val, Finset.prod_map]
  have hderiv : P.derivative.natDegree ≤ d - 1 := by
    simpa only [hdeg] using Polynomial.natDegree_derivative_le P
  have hres := Polynomial.resultant_eq_prod_eval P P.derivative (d - 1) hderiv
    (IsAlgClosed.splits P)
  rw [hdeg] at hres
  rw [hres, hroots, Finset.prod_map_val, Finset.prod_map, norm_mul, norm_pow]
  simp_rw [hev, norm_prod, norm_mul, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_det_vandermonde_sq]
  simp only [norm_prod]

theorem integer_vandermonde_lower (p : Polynomial ℤ) (d : ℕ) (hd : 3 ≤ d)
    (hpdegree : p.natDegree = d)
    (hirr : Irreducible (p.map (Int.castRingHom ℚ))) :
    ∃ v : Fin d ↪ ℂ,
      (p.map (Int.castRingHom ℂ)).roots = ((Finset.univ : Finset (Fin d)).map v).val ∧
      1 ≤ ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ ^ d *
        ‖(Matrix.vandermonde (v : Fin d → ℂ)).det‖ := by
  classical
  let P := p.map (Int.castRingHom ℂ)
  have hcast : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  have hsep : P.Separable := by
    have hs := hirr.separable.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, hcast] at hs
  have hdegree : P.natDegree = d := by
    dsimp only [P]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hpdegree]
  obtain ⟨v, hroots⟩ := enumerate_roots P d hdegree hsep
  refine ⟨v, hroots, ?_⟩
  change 1 ≤ ‖P.leadingCoeff‖ ^ d * ‖(Matrix.vandermonde (v : Fin d → ℂ)).det‖
  have hp0 : p ≠ 0 := by
    intro hzero
    have hz : p.natDegree = 0 := by simp [hzero]
    omega
  have hnorm_int (t : ℤ) (ht : t ≠ 0) : 1 ≤ ‖(t : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    have hpos : (0 : ℤ) < |t| := abs_pos.mpr ht
    exact_mod_cast (show (1 : ℤ) ≤ |t| by omega)
  have hlc : 1 ≤ ‖P.leadingCoeff‖ := by
    dsimp only [P]
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    exact hnorm_int _ (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  let D : ℤ := p.resultant p.derivative d (d - 1)
  have hD : (D : ℂ) = P.resultant P.derivative d (d - 1) := by
    dsimp [D, P]
    rw [Polynomial.derivative_map, Polynomial.resultant_map_map]
    rfl
  have hformula := norm_resultant_eq P d v hdegree hroots
  have hdet : 0 < ‖(Matrix.vandermonde (v : Fin d → ℂ)).det‖ :=
    norm_pos_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr v.injective)
  have hDnonzero : D ≠ 0 := by
    intro hz
    have hpositive : 0 < ‖P.resultant P.derivative d (d - 1)‖ := by
      rw [hformula]
      exact mul_pos (pow_pos (zero_lt_one.trans_le hlc) _) <|
        mul_pos (pow_pos (zero_lt_one.trans_le hlc) _) (pow_pos hdet _)
    rw [← hD, hz, Int.cast_zero, norm_zero] at hpositive
    exact (lt_irrefl _ hpositive)
  have hbound : ‖(D : ℂ)‖ ≤
      (‖P.leadingCoeff‖ ^ d * ‖(Matrix.vandermonde (v : Fin d → ℂ)).det‖) ^ 2 := by
    rw [hD, hformula, ← mul_assoc, mul_pow, ← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← pow_add]
    exact pow_le_pow_right₀ hlc (by omega)
  apply (sq_le_sq₀ zero_le_one (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))).mp
  simpa only [one_pow] using (hnorm_int D hDnonzero).trans hbound

end MahlerSeparation

/-! Coefficient height and numerical estimates for root separation. -/

namespace MahlerSeparation

open scoped BigOperators
open Polynomial

theorem mahler_le_height (p : Polynomial ℤ) (d H : ℕ) (hp : p.natDegree = d)
    (hcoeff : ∀ i, (p.coeff i).natAbs ≤ H) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (d + 1 : ℝ) * (H : ℝ) := by
  let P := p.map (Int.castRingHom ℂ)
  have hP : P.natDegree = d := (Polynomial.natDegree_map_eq_of_injective Int.cast_injective p).trans hp
  calc
    P.mahlerMeasure ≤ P.sum (fun _ a ↦ ‖a‖) := P.mahlerMeasure_le_sum_norm_coeff
    _ = ∑ i ∈ Finset.range (d + 1), ‖P.coeff i‖ := by
      rw [P.sum_over_range (fun _ ↦ norm_zero), hP]
    _ ≤ ∑ _i ∈ Finset.range (d + 1), (H : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change ‖((p.map (Int.castRingHom ℂ)).coeff i)‖ ≤ (H : ℝ)
      rw [Polynomial.coeff_map]
      change ‖(p.coeff i : ℂ)‖ ≤ (H : ℝ)
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hcoeff i
    _ = _ := by simp [nsmul_eq_mul]

private theorem factorial_succ_le_power (n : ℕ) : n.succ.factorial ≤ n.succ ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))

theorem dist_of_det_bounds {d H : ℕ} (hd : 3 ≤ d) (hH : 0 < H)
    {A B D δ : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hδ : 0 < δ)
    (hheight : A * B ≤ (d + 1 : ℝ) * (H : ℝ))
    (hDlow : 1 ≤ A ^ d * D)
    (hDhigh : D ≤ (d.factorial : ℝ) * d * δ * B ^ (d - 1)) :
    Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ))) < δ := by
  let K : ℝ := (d + 1 : ℝ) * (H : ℝ)
  have hHone : 1 ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hdK : (d : ℝ) < K := by
    have h := le_mul_of_one_le_right (by positivity : 0 ≤ (d : ℝ) + 1) hHone
    linarith
  have hA_le : A ≤ K := (le_mul_of_one_le_right hA hB).trans hheight
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hsub : d - 1 + 1 = d := by omega
  have hfact : d.factorial * d ≤ d ^ d := by
    cases d with
    | zero => omega
    | succ n =>
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (factorial_succ_le_power n)
  have hfactR : (d.factorial : ℝ) * d ≤ (d : ℝ) ^ d := by exact_mod_cast hfact
  have hc : (d.factorial : ℝ) * d < K ^ d :=
    hfactR.trans_lt (pow_lt_pow_left₀ hdK (by positivity) (by omega))
  have hscale : A ^ d * B ^ (d - 1) ≤ K ^ d := by
    calc
      A ^ d * B ^ (d - 1) = A * (A * B) ^ (d - 1) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ', hsub]
      _ ≤ K * K ^ (d - 1) :=
        mul_le_mul hA_le (pow_le_pow_left₀ (mul_nonneg hA hB0) hheight _)
          (pow_nonneg (mul_nonneg hA hB0) _) hKpos.le
      _ = K ^ d := by rw [← pow_succ', hsub]
  have hrough : 1 ≤ ((d.factorial : ℝ) * d * K ^ d) * δ := by
    calc
      1 ≤ A ^ d * D := hDlow
      _ ≤ A ^ d * ((d.factorial : ℝ) * d * δ * B ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hDhigh (pow_nonneg hA _)
      _ = ((d.factorial : ℝ) * d * (A ^ d * B ^ (d - 1))) * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hscale (by positivity)) hδ.le
  have hstrict : ((d.factorial : ℝ) * d) * K ^ d < K ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact mul_lt_mul_of_pos_right hc (pow_pos hKpos _)
  have he : (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) := by push_cast; rfl
  change K ^ (-(2 * (d : ℝ))) < δ
  rw [Real.rpow_neg hKpos.le, he, Real.rpow_natCast]
  exact (inv_lt_iff_one_lt_mul₀' (pow_pos hKpos _)).2
    (hrough.trans_lt (mul_lt_mul_of_pos_right hstrict hδ))

end MahlerSeparation
open scoped BigOperators

theorem OMA.solution : OMA.R_mo_468250_R1.H1 := by
  classical
  intro d H p hd hH hpdeg hcoeff hirr z w hzw hz hw
  let P := p.map (Int.castRingHom ℂ)
  obtain ⟨v, hroots, hDlow⟩ := MahlerSeparation.integer_vandermonde_lower p d hd hpdeg hirr
  have hPdeg : P.natDegree = d :=
    (Polynomial.natDegree_map_eq_of_injective Int.cast_injective p).trans hpdeg
  have hPne : P ≠ 0 := by
    intro hzero
    rw [hzero, Polynomial.natDegree_zero] at hPdeg
    omega
  have hindex (u : ℂ) (hu : p.eval₂ (Int.castRingHom ℂ) u = 0) : ∃ i, v i = u := by
    have hmem : u ∈ P.roots := (Polynomial.mem_roots hPne).mpr (by
      change P.eval u = 0
      dsimp only [P]
      rw [← Polynomial.eval₂_eq_eval_map]
      exact hu)
    change P.roots = _ at hroots
    rw [hroots] at hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (Finset.mem_def.mpr hmem)
    exact ⟨i, hi⟩
  obtain ⟨i, rfl⟩ := hindex z hz
  obtain ⟨j, rfl⟩ := hindex w hw
  have hij : i ≠ j := fun h => hzw (congrArg (v : Fin d → ℂ) h)
  have hB : 1 ≤ ∏ t : Fin d, max 1 ‖v t‖ :=
    Finset.one_le_prod fun _ _ => le_max_left _ _
  have hheight : ‖P.leadingCoeff‖ * (∏ t : Fin d, max 1 ‖v t‖) ≤
      (d + 1 : ℝ) * (H : ℝ) := by
    have hM : P.mahlerMeasure = ‖P.leadingCoeff‖ * (∏ t : Fin d, max 1 ‖v t‖) := by
      rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hroots,
        Finset.prod_map_val, Finset.prod_map]
    rw [← hM]
    exact MahlerSeparation.mahler_le_height p d H hpdeg hcoeff
  exact MahlerSeparation.dist_of_det_bounds hd hH (norm_nonneg _) hB
    (norm_pos_iff.mpr (sub_ne_zero.mpr hzw)) hheight hDlow
    (MahlerSeparation.vandermonde_bound (v : Fin d → ℂ) hij)
