import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R2

import Mathlib

/-! Higher prime powers in a square-root interval. -/


namespace AndricaHigherPowers

theorem same_exponent_unique {p a b e : ℕ} (he : 2 ≤ e)
    (ha : p < a ^ e) (haUpper : a ^ e ≤ p + 2 * p.sqrt)
    (hb : p < b ^ e) (hbUpper : b ^ e ≤ p + 2 * p.sqrt) : a = b := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = k + 2 := Nat.exists_eq_add_of_le' he
  have incompatible (x y : ℕ) (hxy : x < y)
      (hx : p < x ^ (k + 2)) (hy : y ^ (k + 2) ≤ p + 2 * p.sqrt) : False := by
    have hxPos : 0 < x := by
      by_contra h
      have hxZero : x = 0 := by omega
      simp [hxZero] at hx
    have hxSqrt : p.sqrt < x ^ (k + 1) := by
      apply Nat.sqrt_lt.mpr
      calc
        p < x ^ (k + 2) := hx
        _ ≤ x ^ ((k + 1) + (k + 1)) := Nat.pow_le_pow_right hxPos (by omega)
        _ = x ^ (k + 1) * x ^ (k + 1) := pow_add _ _ _
    have hgap :
        (x + 1) ^ 2 * x ^ k = x ^ (k + 2) + 2 * x ^ (k + 1) + x ^ k := by
      rw [pow_add x k 2, pow_succ x k]
      ring
    have hle : (x + 1) ^ 2 * x ^ k ≤ y ^ (k + 2) := calc
      (x + 1) ^ 2 * x ^ k ≤ (x + 1) ^ 2 * (x + 1) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (x + 1) ^ (k + 2) := by rw [← pow_add, Nat.add_comm 2 k]
      _ ≤ y ^ (k + 2) := Nat.pow_le_pow_left (by omega) _
    rw [hgap] at hle
    omega
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (incompatible a b hab ha hbUpper).elim
  · exact hab
  · exact (incompatible b a hab hb haUpper).elim

end AndricaHigherPowers

open scoped BigOperators

namespace AndricaHigherPowers

/-- Bound the total mass of proper prime powers by the number of possible exponents. -/
theorem mass_le_log_count {p : ℕ} (hp : 1 ≤ p) :
    (∑ k ∈ Finset.Ioc p (p + 2 * p.sqrt) with ¬ k.Prime,
      ArithmeticFunction.vonMangoldt k) ≤
      ((Nat.log 2 (3 * p) : ℕ) : ℝ) * Real.log (3 * (p : ℝ)) := by
  classical
  let s : Finset ℕ := (Finset.Ioc p (p + 2 * p.sqrt)).filter fun k => ¬ k.Prime
  let t : Finset ℕ := s.filter IsPrimePow
  have hStop : p + 2 * p.sqrt ≤ 3 * p := by
    have := Nat.sqrt_le_self p
    omega
  have hBounds {k : ℕ} (hk : k ∈ t) : p < k ∧ k ≤ p + 2 * p.sqrt :=
    Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
  have hMass : (∑ k ∈ s, ArithmeticFunction.vonMangoldt k) =
      ∑ k ∈ t, ArithmeticFunction.vonMangoldt k := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hMissing
    apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    intro hPower
    exact hMissing (Finset.mem_filter.mpr ⟨hk, hPower⟩)
  have hData (k : t) : ∃ a e : ℕ, a.Prime ∧ 2 ≤ e ∧ a ^ e = k.val := by
    have hk := Finset.mem_filter.mp k.property
    obtain ⟨a, e, ha, he, hrepr⟩ := (isPrimePow_nat_iff k.val).mp hk.2
    refine ⟨a, e, ha, ?_, hrepr⟩
    by_contra! hSmall
    have hOne : e = 1 := by omega
    apply (Finset.mem_filter.mp hk.1).2
    rw [← hrepr, hOne, pow_one]
    exact ha
  choose a e ha he hrepr using hData
  have hExpBound (k : t) : e k ≤ Nat.log 2 (3 * p) := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    calc
      2 ^ e k ≤ a k ^ e k := Nat.pow_le_pow_left (ha k).two_le _
      _ = k.val := hrepr k
      _ ≤ 3 * p := (hBounds k.property).2.trans hStop
  let exps := Finset.Icc 1 (Nat.log 2 (3 * p))
  let exponentMap : t → exps := fun k =>
    ⟨e k, Finset.mem_Icc.mpr ⟨(by omega : 1 ≤ 2).trans (he k), hExpBound k⟩⟩
  have hInj : Function.Injective exponentMap := by
    intro k l hkl
    have hExpEq : e k = e l := congrArg Subtype.val hkl
    have hk := hBounds k.property
    have hl := hBounds l.property
    have hBase : a k = a l :=
      same_exponent_unique (p := p) (a := a k) (b := a l) (e := e k) (he k)
        (by rw [hrepr k]; exact hk.1) (by rw [hrepr k]; exact hk.2)
        (by rw [hExpEq, hrepr l]; exact hl.1) (by rw [hExpEq, hrepr l]; exact hl.2)
    apply Subtype.ext
    calc
      k.val = a k ^ e k := (hrepr k).symm
      _ = a l ^ e l := by rw [hBase, hExpEq]
      _ = l.val := hrepr l
  have hCard : t.card ≤ Nat.log 2 (3 * p) := by
    simpa [exps] using Finset.card_le_card_of_injective hInj
  have hTerm {k : ℕ} (hk : k ∈ t) :
      ArithmeticFunction.vonMangoldt k ≤ Real.log (3 * (p : ℝ)) := by
    obtain ⟨hkLower, hkUpper⟩ := hBounds hk
    have hkPos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkMax : (k : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast hkUpper.trans hStop
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hkPos hkMax)
  have hLog : 0 ≤ Real.log (3 * (p : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * p by omega))
  calc
    (∑ k ∈ s, ArithmeticFunction.vonMangoldt k) =
        (∑ k ∈ t, ArithmeticFunction.vonMangoldt k) := hMass
    _ ≤ ∑ _ ∈ t, Real.log (3 * (p : ℝ)) := Finset.sum_le_sum fun _ hk => hTerm hk
    _ = (t.card : ℝ) * Real.log (3 * (p : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ ((Nat.log 2 (3 * p) : ℕ) : ℝ) * Real.log (3 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hLog

end AndricaHigherPowers

namespace AndricaHigherPowers

open Filter Asymptotics

/-- A logarithmic bound on the number of higher powers, times a logarithmic
weight for each one, is eventually below half the square root. -/
theorem mass_bound_eventually : ∀ᶠ p : ℕ in Filter.atTop,
    ((Nat.log 2 (3 * p) : ℕ) : ℝ) * Real.log (3 * (p : ℝ)) ≤ Real.sqrt (p : ℝ) / 2 := by
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinput : Tendsto (fun p : ℕ => 3 * (p : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun p : ℕ => by linarith [Nat.cast_nonneg (α := ℝ) p])
      tendsto_natCast_atTop_atTop
  have hsmall := hinput.eventually
    ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))).bound
      (show 0 < Real.log 2 / 4 from div_pos hlogtwo (by norm_num)))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with p hp hpone
  have hpos : (3 * p : ℕ) ≠ 0 := by omega
  have hpone' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpone
  have hlog : 0 ≤ Real.log (3 * (p : ℝ)) := Real.log_nonneg (by linarith)
  have hpow : (2 : ℝ) ^ Nat.log 2 (3 * p) ≤ 3 * (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hpos
  have hlogCount := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlogCount
  have hsqrtThree : Real.sqrt 3 ≤ 2 := by
    calc
      Real.sqrt 3 ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hsqrt : Real.sqrt (3 * (p : ℝ)) ≤ 2 * Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact mul_le_mul_of_nonneg_right hsqrtThree (Real.sqrt_nonneg _)
  have hlogSq : Real.log (3 * (p : ℝ)) ^ 2 ≤ (Real.log 2 / 4) * Real.sqrt (3 * (p : ℝ)) := by
    change ‖Real.log (3 * (p : ℝ)) ^ (2 : ℝ)‖ ≤
      (Real.log 2 / 4) * ‖(3 * (p : ℝ)) ^ (1 / 2 : ℝ)‖ at hp
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hp
  apply (mul_le_mul_iff_of_pos_right hlogtwo).mp
  calc
    (((Nat.log 2 (3 * p) : ℕ) : ℝ) * Real.log (3 * (p : ℝ))) * Real.log 2 =
        (((Nat.log 2 (3 * p) : ℕ) : ℝ) * Real.log 2) * Real.log (3 * (p : ℝ)) := by ring
    _ ≤ Real.log (3 * (p : ℝ)) * Real.log (3 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hlogCount hlog
    _ = Real.log (3 * (p : ℝ)) ^ 2 := by ring
    _ ≤ (Real.log 2 / 4) * Real.sqrt (3 * (p : ℝ)) := hlogSq
    _ ≤ (Real.log 2 / 4) * (2 * Real.sqrt (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (Real.sqrt (p : ℝ) / 2) * Real.log 2 := by ring

end AndricaHigherPowers

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2.H2 := by
  unfold OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2.H2
  obtain ⟨threshold, hthreshold⟩ := Filter.eventually_atTop.mp
    AndricaHigherPowers.mass_bound_eventually
  refine Filter.eventually_atTop.mpr ⟨threshold, ?_⟩
  intro n hn
  have hprime := Nat.add_two_le_nth_prime n
  have hp : 1 ≤ n.nth Nat.Prime := by omega
  have hlarge : threshold ≤ n.nth Nat.Prime := by omega
  exact (AndricaHigherPowers.mass_le_log_count hp).trans (hthreshold _ hlarge)
