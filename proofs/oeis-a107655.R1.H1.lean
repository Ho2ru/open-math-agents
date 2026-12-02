import OMAReductions.R_oeis_a107655_R1

/-!
Every exponent from 1 through 16 has an explicit witness below 14^n.
The certificate checks the listed prime factors using Lucas's criterion or
a small prime fact. Multiplicativity then computes the totient and
divisor count from the factorization.

Credit: @Ho2ru.
-/

namespace A107655

-- Binary modular powering with a fixed upper bound on the number of steps.
private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, a, e =>
      if e = 0 then 1 % m
      else
        let r := powModAux m fuel (a * a % m) (e / 2)
        if e % 2 = 0 then r else a * r % m

private theorem powModAux_modEq (m fuel a e : ℕ) (h : e < 2 ^ fuel) :
    powModAux m fuel a e ≡ a ^ e [MOD m] := by
  induction fuel generalizing a e with
  | zero =>
    have h0 : e = 0 := by simp at h; omega
    simp only [h0, powModAux, pow_zero]
    exact Nat.mod_modEq _ _
  | succ fuel ih =>
    rw [powModAux]
    by_cases he : e = 0
    · simpa [he] using (Nat.mod_modEq 1 m)
    rw [if_neg he]
    have hd : e / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    have hpow : powModAux m fuel (a * a % m) (e / 2) ≡ a ^ (2 * (e / 2)) [MOD m] := by
      rw [pow_mul, pow_two]
      exact (ih _ _ hd).trans ((Nat.mod_modEq (a * a) m).pow _)
    have he' := Nat.mod_add_div e 2
    split
    · rename_i hzero
      have hexp : 2 * (e / 2) = e := by omega
      simpa only [hexp] using hpow
    · rename_i hnz
      have hexp : e = 1 + 2 * (e / 2) := by omega
      conv_rhs => rw [hexp, pow_add, pow_one]
      exact (Nat.mod_modEq _ _).trans ((Nat.ModEq.refl a).mul hpow)

private def powMod (a e m : ℕ) : ℕ := powModAux m 32 a e

/-- A Lucas certificate for a number with 2,3-smooth predecessor. -/
theorem prime_of_smooth_predecessor (p a e₂ e₃ : ℕ)
    (hp : 1 < p) (hsize : p < 2 ^ 32)
    (hfactor : p - 1 = 2 ^ e₂ * 3 ^ e₃)
    (hfermat : powMod a (p - 1) p = 1)
    (h₂ : e₂ ≠ 0 → powMod a ((p - 1) / 2) p % p ≠ 1)
    (h₃ : e₃ ≠ 0 → powMod a ((p - 1) / 3) p % p ≠ 1) :
    p.Prime := by
  have hsub : p - 1 < 2 ^ 32 := lt_of_le_of_lt (Nat.sub_le _ _) hsize
  have castPow (e : ℕ) (he : e < 2 ^ 32) :
      (powMod a e p : ZMod p) = (a : ZMod p) ^ e := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr (powModAux_modEq p 32 a e he)
  have nonone (e : ℕ) (he : e < 2 ^ 32) (hc : powMod a e p % p ≠ 1) :
      (a : ZMod p) ^ e ≠ 1 := by
    intro heq
    have hcast : (powMod a e p : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (castPow e he).trans (by simpa only [Nat.cast_one] using heq)
    have hmod := (ZMod.natCast_eq_natCast_iff' (powMod a e p) 1 p).mp hcast
    exact hc (hmod.trans (Nat.mod_eq_of_lt hp))
  apply lucas_primality p (a : ZMod p)
  · rw [← castPow _ hsub, hfermat, Nat.cast_one]
  · intro q hq hqdiv
    have sameBase {r e : ℕ} (hr : r.Prime) (hdiv : q ∣ r ^ e) : q = r ∧ e ≠ 0 := by
      refine ⟨(Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hdiv), ?_⟩
      rintro rfl
      exact hq.ne_one (Nat.dvd_one.mp (by simpa only [pow_zero] using hdiv))
    rw [hfactor] at hqdiv
    rcases hq.dvd_mul.mp hqdiv with h | h
    · obtain ⟨rfl, he₂⟩ := sameBase Nat.prime_two h
      exact nonone _ (lt_of_le_of_lt (Nat.div_le_self _ _) hsub) (h₂ he₂)
    · obtain ⟨rfl, he₃⟩ := sameBase Nat.prime_three h
      exact nonone _ (lt_of_le_of_lt (Nat.div_le_self _ _) hsub) (h₃ he₃)

theorem prime_2 : Nat.Prime 2 := Nat.prime_two
theorem prime_3 : Nat.Prime 3 := Nat.prime_three
theorem prime_5 : Nat.Prime 5 := Nat.prime_five
theorem prime_17 : Nat.Prime 17 := by norm_num1
theorem prime_257 : Nat.Prime 257 := by norm_num1
theorem prime_577 : Nat.Prime 577 := by
  apply prime_of_smooth_predecessor 577 5 6 2 <;> decide +kernel
theorem prime_10369 : Nat.Prime 10369 := by
  apply prime_of_smooth_predecessor 10369 13 7 4 <;> decide +kernel
theorem prime_65537 : Nat.Prime 65537 := by
  apply prime_of_smooth_predecessor 65537 3 16 0 <;> decide +kernel
theorem prime_472393 : Nat.Prime 472393 := by
  apply prime_of_smooth_predecessor 472393 5 3 10 <;> decide +kernel
theorem prime_629857 : Nat.Prime 629857 := by
  apply prime_of_smooth_predecessor 629857 5 5 9 <;> decide +kernel
theorem prime_786433 : Nat.Prime 786433 := by
  apply prime_of_smooth_predecessor 786433 10 18 1 <;> decide +kernel
theorem prime_1769473 : Nat.Prime 1769473 := by
  apply prime_of_smooth_predecessor 1769473 5 16 3 <;> decide +kernel
theorem prime_28311553 : Nat.Prime 28311553 := by
  apply prime_of_smooth_predecessor 28311553 5 20 3 <;> decide +kernel
theorem prime_63700993 : Nat.Prime 63700993 := by
  apply prime_of_smooth_predecessor 63700993 5 18 5 <;> decide +kernel
theorem prime_120932353 : Nat.Prime 120932353 := by
  apply prime_of_smooth_predecessor 120932353 5 11 10 <;> decide +kernel
end A107655

namespace A107655

/-- Each pair `(p, e)` contributes the prime power `p^(e+1)`. -/
def factoredNumber (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun q => q.1 ^ (q.2 + 1)).prod

/-- Evaluate the totient and divisor count from a list of distinct prime bases. -/
theorem factor_counts (factors : List (ℕ × ℕ))
    (hprime : ∀ q ∈ factors, q.1.Prime)
    (hdistinct : factors.Pairwise fun a b => a.1 ≠ b.1) :
    (factoredNumber factors).totient =
        (factors.map fun q => q.1 ^ q.2 * (q.1 - 1)).prod ∧
    (factoredNumber factors).divisors.card = (factors.map fun q => q.2 + 2).prod := by
  induction factors with
  | nil => simp [factoredNumber, Nat.divisors_one]
  | cons q factors ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdistinct
      have hq : q.1.Prime := hprime q List.mem_cons_self
      have hprimes : ∀ r ∈ factors, r.1.Prime :=
        fun r hr => hprime r (List.mem_cons_of_mem q hr)
      have hcop : Nat.Coprime (q.1 ^ (q.2 + 1)) (factoredNumber factors) := by
        unfold factoredNumber
        apply Nat.coprime_list_prod_right_iff.mpr
        intro n hn
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
        exact Nat.coprime_pow_primes (q.2 + 1) (r.2 + 1) hq (hprimes r hr) (hhead r hr)
      have hcard : (q.1 ^ (q.2 + 1)).divisors.card = q.2 + 2 := by
        rw [Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]
      obtain ⟨htotient, hdivisors⟩ := ih hprimes htail
      change ((q.1 ^ (q.2 + 1)) * factoredNumber factors).totient =
          q.1 ^ q.2 * (q.1 - 1) * (factors.map fun r => r.1 ^ r.2 * (r.1 - 1)).prod ∧
        ((q.1 ^ (q.2 + 1)) * factoredNumber factors).divisors.card =
          (q.2 + 2) * (factors.map fun r => r.2 + 2).prod
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hq, htotient,
        hcop.card_divisors_mul, hcard, hdivisors]
      exact ⟨rfl, rfl⟩

/-- Turn a checked factor list and the three arithmetic checks into a witness. -/
theorem witness_of_factors (n : ℕ) (factors : List (ℕ × ℕ))
    (hprime : ∀ q ∈ factors, q.1.Prime)
    (hdistinct : factors.Pairwise fun a b => a.1 ≠ b.1)
    (hlower : 1 < factoredNumber factors)
    (heq : (factors.map fun q => q.1 ^ q.2 * (q.1 - 1)).prod =
      (factors.map fun q => q.2 + 2).prod ^ n)
    (hupper : factoredNumber factors < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  obtain ⟨htotient, hdivisors⟩ := factor_counts factors hprime hdistinct
  exact ⟨factoredNumber factors, hlower, by rwa [htotient, hdivisors], hupper⟩

end A107655

open A107655

theorem OMA.solution : OMA.R_oeis_a107655_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · refine witness_of_factors 1 [(3, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl
    exact prime_3
  · refine witness_of_factors 2 [(5, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl
    exact prime_5
  · refine witness_of_factors 3 [(5, 0), (17, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl
    · exact prime_5
    · exact prime_17
  · refine witness_of_factors 4 [(17, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl
    exact prime_17
  · refine witness_of_factors 5 [(5, 0), (257, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl
    · exact prime_5
    · exact prime_257
  · refine witness_of_factors 6 [(17, 0), (257, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl
    · exact prime_17
    · exact prime_257
  · refine witness_of_factors 7 [(3, 1), (577, 0), (10369, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact prime_3
    · exact prime_577
    · exact prime_10369
  · refine witness_of_factors 8 [(257, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl
    exact prime_257
  · refine witness_of_factors 9 [(5, 0), (65537, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl
    · exact prime_5
    · exact prime_65537
  · refine witness_of_factors 10 [(17, 0), (65537, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl
    · exact prime_17
    · exact prime_65537
  · refine witness_of_factors 11 [(2, 1), (472393, 0), (786433, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact prime_2
    · exact prime_472393
    · exact prime_786433
  · refine witness_of_factors 12 [(257, 0), (65537, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl
    · exact prime_257
    · exact prime_65537
  · refine witness_of_factors 13 [(3, 1), (629857, 0), (28311553, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact prime_3
    · exact prime_629857
    · exact prime_28311553
  · refine witness_of_factors 14 [(3, 1), (1769473, 0), (120932353, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact prime_3
    · exact prime_1769473
    · exact prime_120932353
  · refine witness_of_factors 15 [(2, 1), (63700993, 0), (120932353, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact prime_2
    · exact prime_63700993
    · exact prime_120932353
  · refine witness_of_factors 16 [(65537, 0)] ?_
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl
    exact prime_65537
