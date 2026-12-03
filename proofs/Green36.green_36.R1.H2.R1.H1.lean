import OMAReductions.R_Green36_green_36_R1_H2_R1

/-!
The integer inequalities imply the real-exponent inequalities on exactly
the same witnesses by taking the positive 1/d-th power.
-/

-- Credit: @Ho2ru

private theorem rpow_of_nat_pow_comparison {a b : ℝ} {m n d : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) (h : a ^ m ≤ b ^ n) :
    a ^ ((m : ℝ) / (d : ℝ)) ≤ b ^ ((n : ℝ) / (d : ℝ)) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  calc
    a ^ ((m : ℝ) / (d : ℝ)) = (a ^ m) ^ (1 / (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div]
    _ ≤ (b ^ n) ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg ha _) h (div_nonneg zero_le_one hdR.le)
    _ = b ^ ((n : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb, mul_one_div]

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  intro seed d N hd
  obtain ⟨n, hN, hn, H, g, fin, A, B, hupper, hlower, hproperty⟩ := seed d N hd
  have hdPos : 0 < d := by omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdPos.ne'
  have hOne : (d : ℝ) / (d : ℝ) = 1 := div_self hdR
  have hPlus : ((2 * d + 1 : ℕ) : ℝ) / (d : ℝ) = 2 + (1 : ℝ) / d := by
    push_cast
    field_simp
  have hMinus : ((2 * d - 1 : ℕ) : ℝ) / (d : ℝ) = 2 - (1 : ℝ) / d := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]
    push_cast
    field_simp
  refine ⟨n, hN, hn, H, g, fin, A, B, ?_, ?_, hproperty⟩
  · have hcast : (Nat.card H : ℝ) ^ d ≤ (n : ℝ) ^ (2 * d + 1 : ℕ) := by
      exact_mod_cast hupper
    have hr := rpow_of_nat_pow_comparison (a := (Nat.card H : ℝ)) (b := (n : ℝ))
      (by positivity) (by positivity) hdPos hcast
    simpa only [hOne, hPlus, Real.rpow_one] using hr
  · intro i
    have hcast : (n : ℝ) ^ (2 * d - 1 : ℕ) ≤
        (((A i).card : ℝ) * ((B i).card : ℝ)) ^ d := by
      exact_mod_cast hlower i
    have hr := rpow_of_nat_pow_comparison (a := (n : ℝ))
      (b := ((A i).card : ℝ) * ((B i).card : ℝ))
      (by positivity) (by positivity) hdPos hcast
    simpa only [hOne, hMinus, Real.rpow_one] using hr
