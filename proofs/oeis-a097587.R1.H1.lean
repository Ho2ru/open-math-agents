import OMAReductions.R_oeis_a097587_R1
import Mathlib

/-! Fortunate offsets through the fiftieth prime.

The arithmetic certificate checker uses the same square and cubic criteria as the A380386 finite check. The modular and finite counting checks reduce in the Lean kernel. -/

namespace PandigitalPrime

private theorem residual_ge_two {n q r : ℕ} (hn : 2 ≤ n) (hncomp : ¬ n.Prime)
    (hq : q.Prime) (hprod : n = q * r) : 2 ≤ r := by
  by_contra! h
  rcases (show r = 0 ∨ r = 1 by omega) with hz | ho
  · simp [hz] at hprod
    omega
  · apply hncomp
    rw [hprod, ho, mul_one]
    exact hq

private theorem divisor_form {f q : ℕ} (hq : q.Prime) (hdiv : f ∣ q - 1) :
    ∃ a : ℕ, 1 ≤ a ∧ q = a * f + 1 := by
  obtain ⟨a, ha⟩ := hdiv
  have hq2 := hq.two_le
  refine ⟨a, Nat.pos_of_ne_zero ?_, ?_⟩
  · intro h
    simp [h] at ha
    omega
  · rw [mul_comm] at ha
    omega

private theorem two_prime_factors {n f : ℕ} (hn : 2 ≤ n) (hncomp : ¬ n.Prime)
    (hcube : n < f ^ 3)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ n → f ∣ q - 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n = q * r := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨r, hqr⟩ := hqd
  refine ⟨q, r, hq, ?_, hqr⟩
  by_contra hr
  have hr2 := residual_ge_two hn hncomp hq hqr
  obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
  obtain ⟨w, hsw⟩ := hsd
  have hw2 := residual_ge_two hr2 hr hs hsw
  obtain ⟨t, ht, htd⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by omega)
  have hrd : r ∣ n := hqr ▸ dvd_mul_left r q
  have hwd : w ∣ r := hsw ▸ dvd_mul_left w s
  have lower (p : ℕ) (hp : p.Prime) (hpd : p ∣ n) : f ≤ p := by
    obtain ⟨a, ha, hpform⟩ := divisor_form hp (hdiv p hp hpd)
    calc
      f = 1 * f := (one_mul f).symm
      _ ≤ a * f := Nat.mul_le_mul_right f ha
      _ ≤ p := by omega
  have htw : t ≤ w := Nat.le_of_dvd (by omega) htd
  have hqw := lower q hq (Dvd.intro r hqr.symm)
  have hss := lower s hs ((Dvd.intro w hsw.symm).trans hrd)
  have htt := (lower t ht (htd.trans (hwd.trans hrd))).trans htw
  have hge : f ^ 3 ≤ n := by
    rw [hqr, hsw]
    simpa [pow_succ, mul_assoc] using Nat.mul_le_mul hqw (Nat.mul_le_mul hss htt)
  omega

/-- The cubic Pocklington criterion once the prime-divisor congruences have been certified. -/
theorem cubic_prime {n f : ℕ} (hn : 2 ≤ n) (hf : 1 < f) (hcube : n < f ^ 3)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ n → f ∣ q - 1)
    (hdisc : ∀ z : ℤ, z ^ 2 ≠
      (((n - 1) / f % f : ℕ) : ℤ) ^ 2 - 4 * (((n - 1) / f / f : ℕ) : ℤ)) :
    n.Prime := by
  by_contra hncomp
  obtain ⟨q, r, hq, hr, hqr⟩ := two_prime_factors hn hncomp hcube hdiv
  have hqd : q ∣ n := Dvd.intro r hqr.symm
  have hrd : r ∣ n := hqr ▸ dvd_mul_left r q
  obtain ⟨a, ha, hqa⟩ := divisor_form hq (hdiv q hq hqd)
  obtain ⟨b, hb, hrb⟩ := divisor_form hr (hdiv r hr hrd)
  have hexpanded : n = (a * b) * (f * f) + (a + b) * f + 1 := by
    rw [hqr, hqa, hrb]
    ring
  have hablt : a * b < f := by
    by_contra! hab
    have hle := Nat.mul_le_mul_right (f * f) hab
    nlinarith only [hexpanded, hcube, hle, Nat.zero_le ((a + b) * f)]
  have hsumle : a + b ≤ a * b + 1 := by
    have h := Nat.mul_le_mul_left (a - 1) (show 1 ≤ b by omega)
    zify [show 1 ≤ a by omega] at h ⊢
    nlinarith only [h]
  have hsumlt : a + b < f := by
    by_contra! h
    have heq : a * b + 1 = f := by omega
    have hsum : a + b = f := by omega
    rw [hsum] at hexpanded
    have hm := congrArg (fun k : ℕ => k * (f * f)) heq
    nlinarith only [hexpanded, hcube, hm]
  have hquot : (n - 1) / f = a + b + a * b * f := by
    have hpred : n - 1 = (a + b + a * b * f) * f := by
      have hcalc : (a + b + a * b * f) * f = (a * b) * (f * f) + (a + b) * f := by
        ring
      omega
    rw [hpred, Nat.mul_div_cancel _ (show 0 < f by omega)]
  have hmod : (n - 1) / f % f = a + b := by
    rw [hquot, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hsumlt]
  have hdiv' : (n - 1) / f / f = a * b := by
    rw [hquot, Nat.add_mul_div_right _ _ (show 0 < f by omega), Nat.div_eq_of_lt hsumlt]
    simp
  apply hdisc ((a : ℤ) - b)
  rw [hmod, hdiv']
  push_cast
  ring


end PandigitalPrime

namespace PandigitalPrime

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, a, e =>
      if e = 0 then 1 % m
      else
        let r := powModAux m fuel (a * a % m) (e / 2)
        if e % 2 = 0 then r else a * r % m

private theorem powModAux_lt (m : ℕ) (hm : 0 < m) (fuel a e : ℕ) :
    powModAux m fuel a e < m := by
  induction fuel generalizing a e with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel ih =>
    rw [powModAux]
    split
    · exact Nat.mod_lt _ hm
    · split
      · exact ih _ _
      · exact Nat.mod_lt _ hm

private theorem powModAux_modEq (m fuel a e : ℕ) (h : e < 2 ^ fuel) :
    powModAux m fuel a e ≡ a ^ e [MOD m] := by
  induction fuel generalizing a e with
  | zero =>
    have h0 : e = 0 := by simp at h; omega
    simp only [h0, powModAux, pow_zero]
    exact (Nat.mod_modEq _ _)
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

private def powMod (a e m : ℕ) : ℕ := powModAux m 1024 a e

private theorem powMod_eq {a e m : ℕ} (hm : 0 < m) (he : e < 2 ^ 1024) :
    powMod a e m = a ^ e % m := by
  have hlt := powModAux_lt m hm 1024 a e
  have hmod := powModAux_modEq m 1024 a e he
  simpa only [powMod, Nat.ModEq, Nat.mod_eq_of_lt hlt] using hmod

private theorem not_square_of_bounds {d : ℤ} {r : ℕ}
    (hlo : (r : ℤ) ^ 2 < d) (hhi : d < ((r : ℤ) + 1) ^ 2) :
    ∀ z : ℤ, z ^ 2 ≠ d := by
  intro z hz
  rw [← sq_abs] at hz
  rcases le_or_gt |z| (r : ℤ) with h | h
  · have hm := mul_le_mul h h (abs_nonneg z) (show 0 ≤ (r : ℤ) by positivity)
    nlinarith only [hlo, hz, hm]
  · have h' : (r : ℤ) + 1 ≤ |z| := by omega
    have hm := mul_le_mul h' h' (by positivity : 0 ≤ (r : ℤ) + 1) (abs_nonneg z)
    nlinarith only [hhi, hz, hm]

private theorem not_square_of_negative {d : ℤ} (hd : d < 0) :
    ∀ z : ℤ, z ^ 2 ≠ d := fun z h => (not_lt_of_ge (sq_nonneg z)) (h ▸ hd)

end PandigitalPrime

namespace PandigitalPrime

/-- Pocklington's order argument for a known factor of `n - 1`. For each
prime dividing `f`, its witness forces the full corresponding prime power
in `n - 1` to divide an element order modulo any prime divisor of `n`.
The reduced residues suffice for the coprimality checks. -/
theorem orderFactor_dvd_sub_one {n f : ℕ} (hn : 2 ≤ n) (hf : f ∣ n - 1)
    (witness : ∀ q ∈ f.primeFactors, ∃ a : ℕ, a ^ (n - 1) % n = 1 ∧
      Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) : f ∣ p - 1 := by
  have hn' : n - 1 ≠ 0 := by omega
  have hf' : f ≠ 0 := by
    intro hz
    exact hn' (zero_dvd_iff.mp (hz ▸ hf))
  have hp' : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  have hfactors := (Nat.factorization_le_iff_dvd hf' hn').mpr hf
  apply (Nat.factorization_le_iff_dvd hf' hp').mp
  intro q
  by_cases hq : q ∈ f.primeFactors
  · have hqdiv : q ∣ n - 1 := (Nat.mem_primeFactors.mp hq).2.1.trans hf
    obtain ⟨a, hpower, hgcd⟩ := witness q hq
    have hpowerMod : a ^ (n - 1) ≡ 1 [MOD n] := by
      simpa only [Nat.ModEq, Nat.one_mod_eq_one.mpr (show n ≠ 1 by omega)] using hpower
    let _ : Fact p.Prime := ⟨hp⟩
    have ha : (a : ZMod p) ^ (n - 1) = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 p).mpr (hpowerMod.of_dvd hpn)
    have ha' : (a : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hn'] at ha
      exact zero_ne_one ha
    have hdivPower : (a : ZMod p) ^ ((n - 1) / q) ≠ 1 := by
      intro heq
      have heqMod : a ^ ((n - 1) / q) ≡ 1 [MOD p] :=
        (ZMod.natCast_eq_natCast_iff (a ^ ((n - 1) / q)) 1 p).mp
          (by simpa only [Nat.cast_pow, Nat.cast_one] using heq)
      have hrem := ((Nat.mod_modEq (a ^ ((n - 1) / q)) n).of_dvd hpn).trans heqMod
      have hcoprime : Nat.Coprime (a ^ ((n - 1) / q) % n - 1) n := hgcd
      exact (hp.coprime_iff_not_dvd.mp (hcoprime.symm.coprime_dvd_left hpn)) hrem.symm.dvd'
    obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one ha
    have horder' : orderOf (a : ZMod p) ≠ 0 := by
      intro hz
      exact hn' (by simpa [hz] using hc)
    have hc' : c ≠ 0 := by
      intro hz
      exact hn' (by simpa [hz] using hc)
    have hqc : ¬ q ∣ c := by
      intro hqc
      apply hdivPower
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [Nat.dvd_div_iff_mul_dvd hqdiv, hc]
      rw [mul_comm q]
      exact Nat.mul_dvd_mul_left _ hqc
    have hfactorEq : (n - 1).factorization q = (orderOf (a : ZMod p)).factorization q := by
      rw [hc, Nat.factorization_mul horder' hc', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hqc, add_zero]
    have horderDiv := ZMod.orderOf_dvd_card_sub_one ha'
    have horderFactors := (Nat.factorization_le_iff_dvd horder' hp').mpr horderDiv
    calc
      f.factorization q ≤ (n - 1).factorization q := hfactors q
      _ = (orderOf (a : ZMod p)).factorization q := hfactorEq
      _ ≤ (p - 1).factorization q := horderFactors q
  · have hzero : f.factorization q = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [hzero]
    exact Nat.zero_le _


end PandigitalPrime

namespace PandigitalPrime

private theorem square_prime {n f : ℕ} (hn : 2 ≤ n) (hbound : n < f ^ 2)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ n → f ∣ q - 1) : n.Prime := by
  by_contra hncomp
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨r, hqr⟩ := hqd
  have hr := residual_ge_two hn hncomp hq hqr
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
  have hrn : r ∣ n := hqr ▸ dvd_mul_left r q
  have lower (s : ℕ) (hs : s.Prime) (hsd : s ∣ n) : f ≤ s := by
    obtain ⟨a, ha, h⟩ := divisor_form hs (hdiv s hs hsd)
    rw [h]
    exact (by simpa using Nat.mul_le_mul_right f ha : f ≤ a * f).trans (Nat.le_succ _)
  have hqf := lower q hq (Dvd.intro r hqr.symm)
  have hrf := (lower p hp (hpd.trans hrn)).trans (Nat.le_of_dvd (by omega) hpd)
  exact (not_le_of_gt hbound) (by
    rw [hqr, pow_two]
    exact Nat.mul_le_mul hqf hrf)

private structure OrderFactor where
  prime : ℕ
  exponent : ℕ
  witness : ℕ
  proof : prime.Prime

private def knownFactor (rows : List OrderFactor) : ℕ :=
  (rows.map fun row => row.prime ^ row.exponent).prod

private theorem find_factor {q : ℕ} (hq : q.Prime) (rows : List OrderFactor)
    (hdiv : q ∣ knownFactor rows) : ∃ row ∈ rows, row.prime = q := by
  induction rows with
  | nil =>
    simp only [knownFactor, List.map_nil, List.prod_nil] at hdiv
    exact (hq.ne_one (Nat.dvd_one.mp hdiv)).elim
  | cons row rs ih =>
    change q ∣ row.prime ^ row.exponent * knownFactor rs at hdiv
    rcases hq.dvd_mul.mp hdiv with hfirst | hrest
    · have heq := (Nat.dvd_prime row.proof).mp (hq.dvd_of_dvd_pow hfirst)
      exact ⟨row, List.mem_cons_self, (heq.resolve_left hq.ne_one).symm⟩
    · obtain ⟨r, hr, heq⟩ := ih hrest
      exact ⟨r, List.mem_cons_of_mem _ hr, heq⟩

private def checkOrder (n : ℕ) (row : OrderFactor) : Bool :=
  let residue := powMod row.witness ((n - 1) / row.prime) n
  (powMod residue row.prime n == 1) && ((residue - 1).gcd n == 1)

private theorem checkOrder_sound {n f : ℕ} (rows : List OrderFactor)
    (hn : 2 ≤ n) (hsize : n < 2 ^ 1024) (hprod : knownFactor rows = f)
    (hf : (n - 1) % f = 0) (hchecks : rows.all (checkOrder n) = true) :
    ∀ q : ℕ, q.Prime → q ∣ n → f ∣ q - 1 := by
  intro q hq hqd
  refine orderFactor_dvd_sub_one hn (Nat.dvd_iff_mod_eq_zero.mpr hf) ?_ hq hqd
  intro p hp
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨r, hr, heq⟩ := find_factor hpp rows (hprod.symm ▸ hpd)
  subst p
  have hc := List.all_eq_true.mp hchecks _ hr
  change ((powMod (powMod r.witness ((n - 1) / r.prime) n) r.prime n == 1) &&
    ((powMod r.witness ((n - 1) / r.prime) n - 1).gcd n == 1)) = true at hc
  have hpn := hpd.trans (Nat.dvd_iff_mod_eq_zero.mpr hf)
  have hsmall : n - 1 < 2 ^ 1024 := by omega
  have hdivsmall : (n - 1) / r.prime < 2 ^ 1024 := lt_of_le_of_lt (Nat.div_le_self ..) hsmall
  have hpsmall : r.prime < 2 ^ 1024 :=
    (Nat.le_of_dvd (by omega) hpn).trans_lt hsmall
  simp only [Bool.and_eq_true, beq_iff_eq, powMod_eq (by omega : 0 < n) hpsmall,
    powMod_eq (by omega : 0 < n) hdivsmall] at hc
  refine ⟨r.witness, ?_, hc.2⟩
  simpa only [← Nat.pow_mod, ← pow_mul, Nat.div_mul_cancel hpn] using hc.1

private theorem replay_square {n f : ℕ} (rows : List OrderFactor)
    (hn : 2 ≤ n) (hsize : n < 2 ^ 1024) (hprod : knownFactor rows = f)
    (hf : (n - 1) % f = 0) (hchecks : rows.all (checkOrder n) = true)
    (hbound : n < f ^ 2) : n.Prime :=
  square_prime hn hbound (checkOrder_sound rows hn hsize hprod hf hchecks)

private def discriminant (n f : ℕ) : ℤ :=
  (((n - 1) / f % f : ℕ) : ℤ) ^ 2 - 4 * (((n - 1) / f / f : ℕ) : ℤ)

private theorem replay_cubic {n f r : ℕ} (rows : List OrderFactor)
    (hn : 2 ≤ n) (hsize : n < 2 ^ 1024) (hprod : knownFactor rows = f)
    (hf : (n - 1) % f = 0) (hchecks : rows.all (checkOrder n) = true)
    (hsmall : 1 < f) (hbound : n < f ^ 3)
    (hlo : (r : ℤ) ^ 2 < discriminant n f) (hhi : discriminant n f < ((r : ℤ) + 1) ^ 2) :
    n.Prime :=
  cubic_prime hn hsmall hbound (checkOrder_sound rows hn hsize hprod hf hchecks)
    (not_square_of_bounds hlo hhi)

private theorem replay_cubic_negative {n f : ℕ} (rows : List OrderFactor)
    (hn : 2 ≤ n) (hsize : n < 2 ^ 1024) (hprod : knownFactor rows = f)
    (hf : (n - 1) % f = 0) (hchecks : rows.all (checkOrder n) = true)
    (hsmall : 1 < f) (hbound : n < f ^ 3)
    (hneg : discriminant n f < 0) : n.Prime :=
  cubic_prime hn hsmall hbound (checkOrder_sound rows hn hsize hprod hf hchecks)
    (not_square_of_negative hneg)

end PandigitalPrime

namespace Fortunate50

/-- Turn a checked prime index, offset, and primality certificate into a witness. -/
theorem witness_of_row {n q offset candidate : ℕ}
    (hq : q.Prime) (hindex : Nat.count Nat.Prime q = n - 1)
    (hoffset : 1 < offset) (hbound : offset < 8 * q)
    (hcandidate : primorial q + offset = candidate) (hprime : candidate.Prime) :
    ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (n - 1) ∧
      (primorial (Nat.nth Nat.Prime (n - 1)) + m).Prime := by
  have hnth : Nat.nth Nat.Prime (n - 1) = q := by
    rw [← hindex]
    exact Nat.nth_count hq
  rw [hnth]
  refine ⟨offset, hoffset, hbound, ?_⟩
  rw [hcandidate]
  exact hprime

end Fortunate50

/-! Checked binary powering for pairs in a quadratic algebra modulo an integer. -/

namespace Fortunate50

def pairValue (n d : ℕ) (u : ℕ × ℕ) : QuadraticAlgebra (ZMod n) (d : ZMod n) 0 :=
  ⟨u.1, u.2⟩

def pairMul (n d : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  ((u.1 * v.1 + d * u.2 * v.2) % n, (u.1 * v.2 + u.2 * v.1) % n)

private theorem pairValue_one (n d : ℕ) :
    pairValue n d (1, 0) = 1 := by
  ext <;> simp [pairValue, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private theorem pairMul_sound (n d : ℕ) (u v : ℕ × ℕ) :
    pairValue n d (pairMul n d u v) = pairValue n d u * pairValue n d v := by
  ext <;> simp [pairValue, pairMul, ZMod.natCast_mod, mul_assoc]

def pairPowAux (n d : ℕ) : ℕ → (ℕ × ℕ) → ℕ → ℕ × ℕ
  | 0, _, _ => (1, 0)
  | fuel + 1, u, e =>
      if e = 0 then (1, 0)
      else
        let square := pairMul n d u u
        let residue := pairPowAux n d fuel square (e / 2)
        if e % 2 = 0 then residue else pairMul n d u residue

private theorem pairPowAux_sound (n d fuel : ℕ) (u : ℕ × ℕ) (e : ℕ)
    (he : e < 2 ^ fuel) : pairValue n d (pairPowAux n d fuel u e) = pairValue n d u ^ e := by
  induction fuel generalizing u e with
  | zero =>
    have he' : e = 0 := by simp at he; omega
    simp [he', pairPowAux, pairValue_one]
  | succ fuel ih =>
    rw [pairPowAux]
    by_cases he0 : e = 0
    · simp [he0, pairValue_one]
    rw [if_neg he0]
    have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    have hpow :
        pairValue n d (pairPowAux n d fuel (pairMul n d u u) (e / 2)) =
          pairValue n d u ^ (2 * (e / 2)) := by
      rw [ih _ _ hhalf, pairMul_sound, pow_mul, pow_two]
    by_cases hpar : e % 2 = 0
    · have hexp : 2 * (e / 2) = e := by omega
      rw [if_pos hpar, hpow, hexp]
    · have hexp : e = 1 + 2 * (e / 2) := by omega
      rw [if_neg hpar, pairMul_sound, hpow]
      conv_rhs => rw [hexp, pow_add, pow_one]

def pairPow (n d : ℕ) (u : ℕ × ℕ) (e : ℕ) : ℕ × ℕ := pairPowAux n d 1024 u e

theorem pairPow_value_eq {n d e : ℕ} {u v : ℕ × ℕ}
    (he : e < 2 ^ 1024) (hpow : pairPow n d u e = v) :
    pairValue n d u ^ e = pairValue n d v := by
  rw [← pairPowAux_sound n d 1024 u e he]
  change pairValue n d (pairPow n d u e) = pairValue n d v
  rw [hpow]

theorem pairPow_eq_one {n d e : ℕ} {u : ℕ × ℕ}
    (he : e < 2 ^ 1024) (hpow : pairPow n d u e = (1, 0)) :
    pairValue n d u ^ e = 1 := by
  rw [← pairPowAux_sound n d 1024 u e he]
  change pairValue n d (pairPow n d u e) = 1
  rw [hpow, pairValue_one]

theorem norm_pair_eq_one {n d a b : ℕ}
    (h : a * a % n = (1 + d * b * b) % n) :
    QuadraticAlgebra.norm (pairValue n d (a, b)) = 1 := by
  have hx := (ZMod.natCast_eq_natCast_iff' (a * a) (1 + d * b * b) n).2 h
  push_cast at hx
  simp only [QuadraticAlgebra.norm_def, pairValue, zero_mul]
  linear_combination hx

end Fortunate50

namespace Fortunate50

private theorem quadratic_pow_or_star {r : ℕ} [Fact r.Prime] (hodd : Odd r)
    {δ : ZMod r} (hδ : δ ≠ 0) (z : QuadraticAlgebra (ZMod r) δ 0) :
    z ^ r = z ∨ z ^ r = star z := by
  let S := QuadraticAlgebra (ZMod r) δ 0
  let A : ZMod r →+* S := algebraMap _ _
  let ω : S := QuadraticAlgebra.omega
  let : CharP S r :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective r
  obtain ⟨k, hk⟩ := hodd
  have hδsq : (δ ^ k) ^ 2 = (1 : ZMod r) ^ 2 := by
    rw [← pow_mul, one_pow]
    have he : k * 2 = r - 1 := by omega
    exact (congrArg (fun e : ℕ => δ ^ e) he).trans (ZMod.pow_card_sub_one_eq_one hδ)
  have hωsq : ω ^ 2 = A δ := by
    simp [S, pow_two, ω, A, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have hωpow : ω ^ r = A (δ ^ k) * ω := by
    calc
      ω ^ r = ω ^ (2 * k + 1) := congrArg (fun e : ℕ => ω ^ e) hk
      _ = (ω ^ 2) ^ k * ω := by rw [pow_succ, pow_mul]
      _ = A (δ ^ k) * ω := by rw [hωsq, map_pow]
  have hz : z = A z.re + A z.im * ω := by
    apply QuadraticAlgebra.ext <;> simp [S, A, ω]
  have hA (x : ZMod r) : (A x) ^ r = A x := by
    rw [← map_pow, ZMod.pow_card]
  have hzpow : z ^ r = A z.re + A z.im * (A (δ ^ k) * ω) := by
    calc
      z ^ r = (A z.re + A z.im * ω) ^ r := congrArg (fun x : S => x ^ r) hz
      _ = _ := by simp only [add_pow_expChar, mul_pow, hA, hωpow]
  rw [hzpow]
  rcases eq_or_eq_neg_of_sq_eq_sq (δ ^ k) (1 : ZMod r) hδsq with h | h
  · left
    rw [h, map_one, one_mul]
    exact hz.symm
  · right
    rw [h, map_neg, map_one, neg_one_mul]
    apply QuadraticAlgebra.ext <;> simp [S, A, ω]

/-- A certified order of a norm-one residue divides either `r - 1` or `r + 1`
for every prime divisor `r` of the modulus. -/
theorem quadratic_order_dvd_sub_or_add_one {n F d r : ℕ}
    (hnodd : Odd n) (hr : r.Prime) (hrn : r ∣ n) (hF : 0 < F) (hd : d.Coprime n)
    (β : QuadraticAlgebra (ZMod n) (d : ZMod n) 0) (hnorm : β.norm = 1)
    (hpow : β ^ F = 1)
    (hwitness : ∀ q : ℕ, q.Prime → q ∣ F → ∃ a b : ℕ, β ^ (F / q) = ⟨a, b⟩ ∧ b.Coprime n) :
    F ∣ r - 1 ∨ F ∣ r + 1 := by
  have hr2 : r ≠ 2 := by
    intro hr2
    exact (Nat.not_even_iff_odd.mpr hnodd) (even_iff_two_dvd.mpr (hr2 ▸ hrn))
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  have hrpos := hr.two_le
  let : Fact r.Prime := ⟨hr⟩
  have hnonzero {t : ℕ} (ht : t.Coprime n) : (t : ZMod r) ≠ 0 := by
    intro htzero
    exact (hr.coprime_iff_not_dvd.mp (ht.symm.coprime_dvd_left hrn))
      ((ZMod.natCast_eq_zero_iff t r).mp htzero)
  let ρ : ZMod n →+* ZMod r := ZMod.castHom hrn (ZMod r)
  have hρd : ρ (d : ZMod n) = (d : ZMod r) := map_natCast ρ d
  let S := QuadraticAlgebra (ZMod r) (d : ZMod r) 0
  let φ : QuadraticAlgebra (ZMod n) (d : ZMod n) 0 →+* S :=
    { toFun := fun z => ⟨ρ z.re, ρ z.im⟩
      map_one' := by
        apply QuadraticAlgebra.ext
        · change ρ 1 = 1
          exact map_one ρ
        · change ρ 0 = 0
          exact map_zero ρ
      map_mul' := by
        intro x y
        apply QuadraticAlgebra.ext <;> simp [S, hρd]
      map_zero' := by apply QuadraticAlgebra.ext <;> simp [S]
      map_add' := by
        intro x y
        apply QuadraticAlgebra.ext <;> simp [S] }
  let w : S := φ β
  have hwnorm : w.norm = 1 := by
    simpa [w, φ, QuadraticAlgebra.norm_def, hρd] using congrArg ρ hnorm
  have horder : orderOf w = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF
    · change (φ β) ^ F = 1
      rw [← map_pow, hpow, map_one]
    · intro q hq hqF hidentity
      obtain ⟨a, b, hβ, hb⟩ := hwitness q hq hqF
      have h : φ ⟨a, b⟩ = 1 := by
        rw [← hβ, map_pow]
        exact hidentity
      have hcoords := congrArg (fun z : S => z.im) h
      change ρ (b : ZMod n) = 0 at hcoords
      exact hnonzero hb (by simpa using hcoords)
  have hunit : w * star w = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hwnorm, map_one]
  rcases quadratic_pow_or_star hrodd (hnonzero hd) w with h | h
  · left
    rw [← horder]
    apply orderOf_dvd_of_pow_eq_one
    have he : r - 1 + 1 = r := by omega
    calc
      w ^ (r - 1) = (w ^ (r - 1) * w) * star w := by rw [mul_assoc, hunit, mul_one]
      _ = w ^ r * star w := by rw [← pow_succ, he]
      _ = 1 := by rw [h, hunit]
  · right
    rw [← horder]
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, h, mul_comm (star w) w, hunit]

/-- A norm-one residue of sufficiently large prime order in a quadratic algebra
certifies the primality of the modulus. -/
theorem prime_of_quadratic_certificate {n q d a b : ℕ}
    (hn : 2 ≤ n) (hnodd : Odd n) (hq : q.Prime) (hbound : n < (q - 1) ^ 2)
    (hd : d.Coprime n) (hb : b.Coprime n)
    (hnorm : (⟨a, b⟩ : QuadraticAlgebra (ZMod n) (d : ZMod n) 0).norm = 1)
    (hpow : (⟨a, b⟩ : QuadraticAlgebra (ZMod n) (d : ZMod n) 0) ^ q = 1) : n.Prime := by
  by_contra hcomposite
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrn : r ∣ n := Nat.minFac_dvd n
  have hrpos := hr.two_le
  have hdiv : q ∣ r - 1 ∨ q ∣ r + 1 := by
    refine quadratic_order_dvd_sub_or_add_one hnodd hr hrn hq.pos hd ⟨a, b⟩ hnorm hpow ?_
    intro t ht htq
    have ht_eq : t = q := ((Nat.dvd_prime hq).mp htq).resolve_left ht.ne_one
    subst t
    exact ⟨a, b, by rw [Nat.div_self hq.pos, pow_one], hb⟩
  have hle : q - 1 ≤ r := by
    rcases hdiv with h | h
    · have h' := Nat.le_of_dvd (by omega : 0 < r - 1) h
      omega
    · have h' := Nat.le_of_dvd (by omega : 0 < r + 1) h
      omega
  have hmin : r ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomposite
  exact (not_le_of_gt hbound) ((Nat.pow_le_pow_left hle 2).trans hmin)

end Fortunate50

namespace Fortunate50

/-- A cubic primality bound when a known divisor of every prime predecessor
also excludes the first few possible prime divisors. -/
theorem prime_of_extended_minus {n F L : ℕ} (hn : 2 ≤ n) (hF : 0 < F)
    (hbound : n < ((L + 1) * F + 1) ^ 3)
    (hsmall : ∀ a ≤ L, 1 ≤ a → ¬ (a * F + 1) ∣ n)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ n → F ∣ q - 1)
    (hdisc : let k := (n - 1) / F
      let T := k / F
      let r := k % F
      ∀ c ≤ (T + 1) / F, ∀ z : ℤ,
        z ^ 2 ≠ ((r : ℤ) + c * (F : ℤ)) ^ 2 - 4 * ((T : ℤ) - c)) :
    n.Prime := by
  by_contra hcomposite
  have factorForm (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) :
      ∃ a : ℕ, q = a * F + 1 ∧ L + 1 ≤ a := by
    obtain ⟨a, ha⟩ := hdiv q hq hqn
    have hqform : q = a * F + 1 := by
      rw [Nat.mul_comm a F, ← ha]
      have := hq.two_le
      omega
    have hapos : 1 ≤ a := by
      by_contra! hz
      have haz : a = 0 := by omega
      exact hq.ne_one (by simpa [haz] using hqform)
    refine ⟨a, hqform, ?_⟩
    by_contra! haSmall
    exact hsmall a (by omega) hapos (hqform ▸ hqn)
  have factorLower (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) :
      (L + 1) * F + 1 ≤ q := by
    obtain ⟨a, hform, ha⟩ := factorForm q hq hqn
    rw [hform]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right F ha) 1
  let u := n.minFac
  let v := n / u
  have hu : u.Prime := Nat.minFac_prime (by omega)
  have huDvd : u ∣ n := Nat.minFac_dvd n
  have hprod : u * v = n := Nat.mul_div_cancel' huDvd
  have hvDvd : v ∣ n := ⟨u, by rw [Nat.mul_comm v u, hprod]⟩
  have huv : u ≤ v := Nat.minFac_le_div (by omega) hcomposite
  have hvLarge : 2 ≤ v := hu.two_le.trans huv
  have hv : v.Prime := by
    by_contra hnot
    have hvMin : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hlarge := factorLower v.minFac hvMin ((Nat.minFac_dvd v).trans hvDvd)
    have hsquare : ((L + 1) * F + 1) ^ 2 ≤ v :=
      (Nat.pow_le_pow_left hlarge 2).trans (Nat.minFac_sq_le_self (by omega) hnot)
    have hcubic := Nat.mul_le_mul (factorLower u hu huDvd) hsquare
    rw [hprod, ← pow_succ'] at hcubic
    exact (not_le_of_gt hbound) hcubic
  obtain ⟨a, huForm, ha⟩ := factorForm u hu huDvd
  obtain ⟨b, hvForm, hb⟩ := factorForm v hv hvDvd
  have hnForm : n = F * (F * (a * b) + (a + b)) + 1 := calc
    n = u * v := hprod.symm
    _ = (a * F + 1) * (b * F + 1) := by rw [huForm, hvForm]
    _ = _ := by ring
  let k := (n - 1) / F
  let T := k / F
  let r := k % F
  let c := (a + b) / F
  have hk : k = F * (a * b) + (a + b) := by
    dsimp only [k]
    rw [hnForm, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hF]
  have hT : T = a * b + c := by
    change k / F = a * b + (a + b) / F
    rw [hk, Nat.mul_add_div hF]
  have hr : r = (a + b) % F := by
    change k % F = (a + b) % F
    rw [hk, Nat.mul_add_mod_self_left]
  have hsumBound : a + b ≤ a * b + 1 := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    change (a' + 1) + (b' + 1) ≤ (a' + 1) * (b' + 1) + 1
    nlinarith only [Nat.zero_le (a' * b')]
  have hcBound : c ≤ (T + 1) / F := by
    change (a + b) / F ≤ (T + 1) / F
    apply Nat.div_le_div_right
    rw [hT]
    exact hsumBound.trans (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
  have hsum : r + c * F = a + b := by
    rw [hr]
    dsimp only [c]
    rw [Nat.mul_comm ((a + b) / F) F]
    exact Nat.mod_add_div _ _
  have hsumInt : (r : ℤ) + c * (F : ℤ) = (a : ℤ) + b := by
    exact_mod_cast hsum
  have hproductInt : (T : ℤ) - c = (a : ℤ) * b := by
    simp [hT]
  apply hdisc c hcBound ((a : ℤ) - b)
  rw [hsumInt, hproductInt]
  ring

end Fortunate50

/-! Primality from two residue classes and a finite trial-division table. -/

namespace Fortunate50

def checkResidue (n period residue count : ℕ) : Bool :=
  (List.range count).all fun k =>
    let candidate := period * k + residue
    decide (candidate ≤ 1 ∨ n % candidate ≠ 0)

private theorem no_trial_divisor {n period residue count r : ℕ}
    (hr : 2 ≤ r) (hrdiv : r ∣ n) (hrmod : r % period = residue)
    (hindex : r / period < count) (hchecks : checkResidue n period residue count = true) :
    False := by
  have hcheck := List.all_eq_true.mp hchecks (r / period) (List.mem_range.mpr hindex)
  have hvalue : period * (r / period) + residue = r := by
    simpa only [hrmod, Nat.add_comm] using Nat.mod_add_div r period
  change decide (period * (r / period) + residue ≤ 1 ∨
    n % (period * (r / period) + residue) ≠ 0) = true at hcheck
  rw [hvalue] at hcheck
  rcases of_decide_eq_true hcheck with h | h
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hrdiv)

theorem prime_of_crt_trials {n f g residue root count : ℕ}
    (hn : 2 ≤ n) (hg : 0 < g) (hcop : f.Coprime g)
    (hperiod : 1 < f * g) (hresidue : residue < f * g)
    (hresf : residue ≡ 1 [MOD f]) (hresg : residue ≡ g - 1 [MOD g])
    (hroot : n < (root + 1) ^ 2) (hcount : root / (f * g) < count)
    (hcheck1 : checkResidue n (f * g) 1 count = true)
    (hcheck2 : checkResidue n (f * g) residue count = true)
    (hminus : ∀ r, r.Prime → r ∣ n → f ∣ r - 1)
    (hplus : ∀ r, r.Prime → r ∣ n → g ∣ r - 1 ∨ g ∣ r + 1) : n.Prime := by
  by_contra hcomp
  let r := n.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrdiv : r ∣ n := Nat.minFac_dvd n
  have hr2 : 2 ≤ r := hrp.two_le
  have hrsq : r ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hsmall : r ≤ root := by
    by_contra! hbig
    have hcontr := (Nat.pow_le_pow_left (show root + 1 ≤ r by omega) 2).trans hrsq
    exact (not_le_of_gt hroot) hcontr
  have hi : r / (f * g) < count := (Nat.div_le_div_right hsmall).trans_lt hcount
  have hf : r ≡ 1 [MOD f] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mpr (hminus r hrp hrdiv)).symm
  rcases hplus r hrp hrdiv with h | h
  · have hg1 : r ≡ 1 [MOD g] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mpr h).symm
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hf, hg1⟩
    change r % (f * g) = 1 % (f * g) at hm
    have hv : r % (f * g) = 1 := hm.trans (Nat.mod_eq_of_lt hperiod)
    exact no_trial_divisor hr2 hrdiv hv hi hcheck1
  · have hzero : r + 1 ≡ 0 [MOD g] := h.modEq_zero_nat
    have hzero' : g - 1 + 1 ≡ 0 [MOD g] := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]
      exact (dvd_refl g).modEq_zero_nat
    have hg' := Nat.ModEq.add_right_cancel' 1 (hzero.trans hzero'.symm)
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨hf.trans hresf.symm, hg'.trans hresg.symm⟩
    change r % (f * g) = residue % (f * g) at hm
    have hv : r % (f * g) = residue := hm.trans (Nat.mod_eq_of_lt hresidue)
    exact no_trial_divisor hr2 hrdiv hv hi hcheck2

end Fortunate50

namespace PandigitalPrime

private theorem prime_1 : Nat.Prime 2 := by norm_num
private theorem prime_2 : Nat.Prime 3 := by norm_num
private theorem prime_3 : Nat.Prime 5 := by norm_num
private theorem prime_4 : Nat.Prime 7 := by norm_num
private theorem prime_5 : Nat.Prime 11 := by norm_num
private theorem prime_6 : Nat.Prime 13 := by norm_num
private theorem prime_7 : Nat.Prime 17 := by norm_num
private theorem prime_8 : Nat.Prime 19 := by norm_num
private theorem prime_9 : Nat.Prime 23 := by norm_num
private theorem prime_10 : Nat.Prime 29 := by norm_num
private theorem prime_11 : Nat.Prime 31 := by norm_num
private theorem prime_12 : Nat.Prime 37 := by norm_num
private theorem prime_13 : Nat.Prime 41 := by norm_num
private theorem prime_14 : Nat.Prime 43 := by norm_num
private theorem prime_15 : Nat.Prime 47 := by norm_num
private theorem prime_16 : Nat.Prime 53 := by norm_num
private theorem prime_17 : Nat.Prime 59 := by norm_num
private theorem prime_18 : Nat.Prime 61 := by norm_num
private theorem prime_19 : Nat.Prime 67 := by norm_num
private theorem prime_20 : Nat.Prime 71 := by norm_num
private theorem prime_21 : Nat.Prime 73 := by norm_num
private theorem prime_22 : Nat.Prime 79 := by norm_num
private theorem prime_23 : Nat.Prime 83 := by norm_num
private theorem prime_24 : Nat.Prime 97 := by norm_num
private theorem prime_25 : Nat.Prime 101 := by norm_num
private theorem prime_26 : Nat.Prime 107 := by norm_num
private theorem prime_27 : Nat.Prime 109 := by norm_num
private theorem prime_28 : Nat.Prime 113 := by norm_num
private theorem prime_29 : Nat.Prime 131 := by norm_num
private theorem prime_30 : Nat.Prime 137 := by norm_num
private theorem prime_31 : Nat.Prime 139 := by norm_num
private theorem prime_32 : Nat.Prime 149 := by norm_num
private theorem prime_33 : Nat.Prime 151 := by norm_num
private theorem prime_34 : Nat.Prime 157 := by norm_num
private theorem prime_35 : Nat.Prime 163 := by norm_num
private theorem prime_36 : Nat.Prime 167 := by norm_num
private theorem prime_37 : Nat.Prime 173 := by norm_num
private theorem prime_38 : Nat.Prime 181 := by norm_num
private theorem prime_39 : Nat.Prime 191 := by norm_num
private theorem prime_40 : Nat.Prime 193 := by norm_num
private theorem prime_41 : Nat.Prime 197 := by norm_num
private theorem prime_42 : Nat.Prime 223 := by norm_num
private theorem prime_43 : Nat.Prime 227 := by norm_num
private theorem prime_44 : Nat.Prime 229 := by norm_num
private theorem prime_45 : Nat.Prime 233 := by norm_num
private theorem prime_46 : Nat.Prime 239 := by norm_num
private theorem prime_47 : Nat.Prime 241 := by norm_num
private theorem prime_48 : Nat.Prime 251 := by norm_num
private theorem prime_49 : Nat.Prime 257 := by norm_num
private theorem prime_50 : Nat.Prime 263 := by norm_num
private theorem prime_51 : Nat.Prime 271 := by norm_num
private theorem prime_52 : Nat.Prime 277 := by norm_num
private theorem prime_53 : Nat.Prime 281 := by norm_num
private theorem prime_54 : Nat.Prime 283 := by norm_num
private theorem prime_55 : Nat.Prime 293 := by norm_num
private theorem prime_56 : Nat.Prime 317 := by norm_num
private theorem prime_57 : Nat.Prime 337 := by norm_num
private theorem prime_58 : Nat.Prime 349 := by norm_num
private theorem prime_59 : Nat.Prime 373 := by norm_num
private theorem prime_60 : Nat.Prime 379 := by norm_num
private theorem prime_61 : Nat.Prime 389 := by norm_num
private theorem prime_62 : Nat.Prime 401 := by norm_num
private theorem prime_63 : Nat.Prime 409 := by norm_num
private theorem prime_64 : Nat.Prime 421 := by norm_num
private theorem prime_65 : Nat.Prime 431 := by norm_num
private theorem prime_66 : Nat.Prime 433 := by norm_num
private theorem prime_67 : Nat.Prime 439 := by norm_num
private theorem prime_68 : Nat.Prime 449 := by norm_num
private theorem prime_69 : Nat.Prime 457 := by norm_num
private theorem prime_70 : Nat.Prime 461 := by norm_num
private theorem prime_71 : Nat.Prime 491 := by norm_num
private theorem prime_72 : Nat.Prime 521 := by norm_num
private theorem prime_73 : Nat.Prime 557 := by norm_num
private theorem prime_74 : Nat.Prime 563 := by norm_num
private theorem prime_75 : Nat.Prime 587 := by norm_num
private theorem prime_76 : Nat.Prime 593 := by norm_num
private theorem prime_77 : Nat.Prime 613 := by norm_num
private theorem prime_78 : Nat.Prime 631 := by norm_num
private theorem prime_79 : Nat.Prime 659 := by norm_num
private theorem prime_80 : Nat.Prime 673 := by norm_num
private theorem prime_81 : Nat.Prime 719 := by norm_num
private theorem prime_82 : Nat.Prime 757 := by norm_num
private theorem prime_83 : Nat.Prime 769 := by norm_num
private theorem prime_84 : Nat.Prime 773 := by norm_num
private theorem prime_85 : Nat.Prime 809 := by norm_num
private theorem prime_86 : Nat.Prime 823 := by norm_num
private theorem prime_87 : Nat.Prime 839 := by norm_num
private theorem prime_88 : Nat.Prime 877 := by norm_num
private theorem prime_89 : Nat.Prime 883 := by norm_num
private theorem prime_90 : Nat.Prime 911 := by norm_num
private theorem prime_91 : Nat.Prime 919 := by norm_num
private theorem prime_92 : Nat.Prime 971 := by norm_num
private theorem prime_93 : Nat.Prime 977 := by norm_num
private theorem prime_94 : Nat.Prime 991 := by norm_num
private theorem prime_95 : Nat.Prime 1033 := by norm_num
private theorem prime_96 : Nat.Prime 1049 := by norm_num
private theorem prime_97 : Nat.Prime 1223 := by norm_num
private theorem prime_98 : Nat.Prime 1249 := by norm_num
private theorem prime_99 : Nat.Prime 1277 := by norm_num
private theorem prime_100 : Nat.Prime 1279 := by norm_num
private theorem prime_101 : Nat.Prime 1297 := by norm_num
private theorem prime_102 : Nat.Prime 1303 := by norm_num
private theorem prime_103 : Nat.Prime 1307 := by norm_num
private theorem prime_104 : Nat.Prime 1327 := by norm_num
private theorem prime_105 : Nat.Prime 1367 := by norm_num
private theorem prime_106 : Nat.Prime 1373 := by norm_num
private theorem prime_107 : Nat.Prime 1453 := by norm_num
private theorem prime_108 : Nat.Prime 1487 := by norm_num
private theorem prime_109 : Nat.Prime 1489 := by norm_num
private theorem prime_110 : Nat.Prime 1571 := by norm_num
private theorem prime_111 : Nat.Prime 1597 := by norm_num
private theorem prime_112 : Nat.Prime 1619 := by norm_num
private theorem prime_113 : Nat.Prime 1669 := by norm_num
private theorem prime_114 : Nat.Prime 1721 := by norm_num
private theorem prime_115 : Nat.Prime 1759 := by norm_num
private theorem prime_116 : Nat.Prime 1777 := by norm_num
private theorem prime_117 : Nat.Prime 1801 := by norm_num
private theorem prime_118 : Nat.Prime 1831 := by norm_num
private theorem prime_119 : Nat.Prime 1873 := by norm_num
private theorem prime_120 : Nat.Prime 1877 := by norm_num
private theorem prime_121 : Nat.Prime 1913 := by norm_num
private theorem prime_122 : Nat.Prime 1999 := by norm_num
private theorem prime_123 : Nat.Prime 2027 := by norm_num
private theorem prime_124 : Nat.Prime 2087 := by norm_num
private theorem prime_125 : Nat.Prime 2089 := by norm_num
private theorem prime_126 : Nat.Prime 2213 := by norm_num
private theorem prime_127 : Nat.Prime 2243 := by norm_num
private theorem prime_128 : Nat.Prime 2309 := by norm_num
private theorem prime_129 : Nat.Prime 2377 := by norm_num
private theorem prime_130 : Nat.Prime 2393 := by norm_num
private theorem prime_131 : Nat.Prime 2411 := by norm_num
private theorem prime_132 : Nat.Prime 2473 := by norm_num
private theorem prime_133 : Nat.Prime 2593 := by norm_num
private theorem prime_134 : Nat.Prime 2609 := by norm_num
private theorem prime_135 : Nat.Prime 2621 := by norm_num
private theorem prime_136 : Nat.Prime 2699 := by norm_num
private theorem prime_137 : Nat.Prime 2749 := by norm_num
private theorem prime_138 : Nat.Prime 2767 := by norm_num
private theorem prime_139 : Nat.Prime 2789 := by norm_num
private theorem prime_140 : Nat.Prime 2797 := by norm_num
private theorem prime_141 : Nat.Prime 3109 := by norm_num
private theorem prime_142 : Nat.Prime 3187 := by norm_num
private theorem prime_143 : Nat.Prime 3191 := by norm_num
private theorem prime_144 : Nat.Prime 3307 := by norm_num
private theorem prime_145 : Nat.Prime 3343 := by norm_num
private theorem prime_146 : Nat.Prime 3671 := by norm_num
private theorem prime_147 : Nat.Prime 3691 := by norm_num
private theorem prime_148 : Nat.Prime 3761 := by norm_num
private theorem prime_149 : Nat.Prime 3821 := by norm_num
private theorem prime_150 : Nat.Prime 3823 := by norm_num
private theorem prime_151 : Nat.Prime 3881 := by norm_num
private theorem prime_152 : Nat.Prime 3917 := by norm_num
private theorem prime_153 : Nat.Prime 4013 := by norm_num
private theorem prime_154 : Nat.Prime 4079 := by norm_num
private theorem prime_155 : Nat.Prime 4093 := by norm_num
private theorem prime_156 : Nat.Prime 4201 := by norm_num
private theorem prime_157 : Nat.Prime 4217 := by norm_num
private theorem prime_158 : Nat.Prime 4261 := by norm_num
private theorem prime_159 : Nat.Prime 4391 := by norm_num
private theorem prime_160 : Nat.Prime 4463 := by norm_num
private theorem prime_161 : Nat.Prime 4603 := by norm_num
private theorem prime_162 : Nat.Prime 4663 := by norm_num
private theorem prime_163 : Nat.Prime 4799 := by norm_num
private theorem prime_164 : Nat.Prime 4831 := by norm_num
private theorem prime_165 : Nat.Prime 4877 := by norm_num
private theorem prime_166 : Nat.Prime 4909 := by norm_num
private theorem prime_167 : Nat.Prime 5171 := by norm_num
private theorem prime_168 : Nat.Prime 5431 := by norm_num
private theorem prime_169 : Nat.Prime 5527 := by norm_num
private theorem prime_170 : Nat.Prime 5879 := by norm_num
private theorem prime_171 : Nat.Prime 6043 := by norm_num
private theorem prime_172 : Nat.Prime 6047 := by norm_num
private theorem prime_173 : Nat.Prime 6053 := by norm_num
private theorem prime_174 : Nat.Prime 6113 := by norm_num
private theorem prime_175 : Nat.Prime 6337 := by norm_num
private theorem prime_176 : Nat.Prime 6449 := by norm_num
private theorem prime_177 : Nat.Prime 6599 := by norm_num
private theorem prime_178 : Nat.Prime 6703 := by norm_num
private theorem prime_179 : Nat.Prime 6911 := by norm_num
private theorem prime_180 : Nat.Prime 6917 := by norm_num
private theorem prime_181 : Nat.Prime 6947 := by norm_num
private theorem prime_182 : Nat.Prime 6949 := by norm_num
private theorem prime_183 : Nat.Prime 7079 := by norm_num
private theorem prime_184 : Nat.Prime 7517 := by norm_num
private theorem prime_185 : Nat.Prime 8123 := by norm_num
private theorem prime_186 : Nat.Prime 8329 := by norm_num
private theorem prime_187 : Nat.Prime 8377 := by norm_num
private theorem prime_188 : Nat.Prime 8581 := by norm_num
private theorem prime_189 : Nat.Prime 8623 := by norm_num
private theorem prime_190 : Nat.Prime 8641 := by norm_num
private theorem prime_191 : Nat.Prime 8663 := by norm_num
private theorem prime_192 : Nat.Prime 9109 := by norm_num
private theorem prime_193 : Nat.Prime 9403 := by norm_num
private theorem prime_194 : Nat.Prime 9901 := by norm_num
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_195 : Nat.Prime 10427 := by
  exact replay_square (f := 10426)
    [⟨2, 1, 2, prime_1⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨401, 1, 2, prime_62⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_196 : Nat.Prime 10937 := by
  exact replay_square (f := 10936)
    [⟨2, 3, 3, prime_1⟩,
      ⟨1367, 1, 2, prime_105⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_197 : Nat.Prime 11069 := by
  exact replay_square (f := 11068)
    [⟨2, 2, 2, prime_1⟩,
      ⟨2767, 1, 2, prime_138⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_198 : Nat.Prime 11261 := by
  exact replay_square (f := 11260)
    [⟨2, 2, 2, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨563, 1, 2, prime_74⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_199 : Nat.Prime 11471 := by
  exact replay_square (f := 11470)
    [⟨2, 1, 11, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨31, 1, 2, prime_11⟩,
      ⟨37, 1, 3, prime_12⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_200 : Nat.Prime 11801 := by
  exact replay_square (f := 11800)
    [⟨2, 3, 3, prime_1⟩,
      ⟨5, 2, 2, prime_3⟩,
      ⟨59, 1, 2, prime_17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_201 : Nat.Prime 11821 := by
  exact replay_square (f := 11820)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨197, 1, 2, prime_41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_202 : Nat.Prime 12163 := by
  exact replay_square (f := 12162)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 5, prime_2⟩,
      ⟨2027, 1, 2, prime_123⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_203 : Nat.Prime 12227 := by
  exact replay_square (f := 12226)
    [⟨2, 1, 2, prime_1⟩,
      ⟨6113, 1, 2, prime_174⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_204 : Nat.Prime 12409 := by
  exact replay_square (f := 12408)
    [⟨2, 3, 7, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨47, 1, 2, prime_15⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_205 : Nat.Prime 12791 := by
  exact replay_square (f := 12790)
    [⟨2, 1, 7, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨1279, 1, 2, prime_100⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_206 : Nat.Prime 12959 := by
  exact replay_square (f := 12958)
    [⟨2, 1, 7, prime_1⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨31, 1, 2, prime_11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_207 : Nat.Prime 13441 := by
  exact replay_square (f := 13440)
    [⟨2, 7, 11, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨7, 1, 2, prime_4⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_208 : Nat.Prime 14159 := by
  exact replay_square (f := 14158)
    [⟨2, 1, 13, prime_1⟩,
      ⟨7079, 1, 2, prime_183⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_209 : Nat.Prime 14717 := by
  exact replay_square (f := 14716)
    [⟨2, 2, 2, prime_1⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨283, 1, 2, prime_54⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_210 : Nat.Prime 15439 := by
  exact replay_square (f := 15438)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨31, 1, 2, prime_11⟩,
      ⟨83, 1, 2, prime_23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_211 : Nat.Prime 17123 := by
  exact replay_square (f := 17122)
    [⟨2, 1, 2, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨1223, 1, 2, prime_97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_212 : Nat.Prime 19031 := by
  exact replay_square (f := 19030)
    [⟨2, 1, 11, prime_1⟩,
      ⟨5, 1, 5, prime_3⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨173, 1, 2, prime_37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_213 : Nat.Prime 19417 := by
  exact replay_square (f := 19416)
    [⟨2, 3, 5, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨809, 1, 2, prime_85⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_214 : Nat.Prime 19993 := by
  exact replay_square (f := 19992)
    [⟨2, 3, 5, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨7, 2, 2, prime_4⟩,
      ⟨17, 1, 2, prime_7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_215 : Nat.Prime 22943 := by
  exact replay_square (f := 22942)
    [⟨2, 1, 5, prime_1⟩,
      ⟨11471, 1, 2, prime_199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_216 : Nat.Prime 23603 := by
  exact replay_square (f := 23602)
    [⟨2, 1, 2, prime_1⟩,
      ⟨11801, 1, 2, prime_200⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_217 : Nat.Prime 25303 := by
  exact replay_square (f := 25302)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨4217, 1, 2, prime_157⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_218 : Nat.Prime 25349 := by
  exact replay_square (f := 25348)
    [⟨2, 2, 2, prime_1⟩,
      ⟨6337, 1, 2, prime_175⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_219 : Nat.Prime 25457 := by
  exact replay_square (f := 25456)
    [⟨2, 4, 3, prime_1⟩,
      ⟨37, 1, 2, prime_12⟩,
      ⟨43, 1, 2, prime_14⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_220 : Nat.Prime 25919 := by
  exact replay_square (f := 25918)
    [⟨2, 1, 11, prime_1⟩,
      ⟨12959, 1, 2, prime_206⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_221 : Nat.Prime 30133 := by
  exact replay_square (f := 30132)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 5, 3, prime_2⟩,
      ⟨31, 1, 2, prime_11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_222 : Nat.Prime 31337 := by
  exact replay_square (f := 31336)
    [⟨2, 3, 3, prime_1⟩,
      ⟨3917, 1, 2, prime_152⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_223 : Nat.Prime 31883 := by
  exact replay_square (f := 31882)
    [⟨2, 1, 2, prime_1⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨839, 1, 2, prime_87⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_224 : Nat.Prime 32327 := by
  exact replay_square (f := 32326)
    [⟨2, 1, 5, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨2309, 1, 2, prime_128⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_225 : Nat.Prime 32381 := by
  exact replay_square (f := 32380)
    [⟨2, 2, 2, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨1619, 1, 2, prime_112⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_226 : Nat.Prime 36433 := by
  exact replay_square (f := 36432)
    [⟨2, 4, 5, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨23, 1, 2, prime_9⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_227 : Nat.Prime 39569 := by
  exact replay_square (f := 39568)
    [⟨2, 4, 3, prime_1⟩,
      ⟨2473, 1, 2, prime_132⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_228 : Nat.Prime 40343 := by
  exact replay_square (f := 40342)
    [⟨2, 1, 5, prime_1⟩,
      ⟨23, 1, 2, prime_9⟩,
      ⟨877, 1, 2, prime_88⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_229 : Nat.Prime 45833 := by
  exact replay_square (f := 45832)
    [⟨2, 3, 3, prime_1⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨337, 1, 2, prime_57⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_230 : Nat.Prime 45887 := by
  exact replay_square (f := 45886)
    [⟨2, 1, 5, prime_1⟩,
      ⟨22943, 1, 2, prime_215⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_231 : Nat.Prime 48157 := by
  exact replay_square (f := 48156)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 5, prime_2⟩,
      ⟨4013, 1, 2, prime_153⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_232 : Nat.Prime 50047 := by
  exact replay_square (f := 50046)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨439, 1, 2, prime_67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_233 : Nat.Prime 50993 := by
  exact replay_square (f := 50992)
    [⟨2, 4, 3, prime_1⟩,
      ⟨3187, 1, 2, prime_142⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_234 : Nat.Prime 53503 := by
  exact replay_square (f := 53502)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨37, 1, 2, prime_12⟩,
      ⟨241, 1, 2, prime_47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_235 : Nat.Prime 59407 := by
  exact replay_square (f := 59406)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨9901, 1, 2, prime_194⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_236 : Nat.Prime 70841 := by
  exact replay_square (f := 70840)
    [⟨2, 3, 3, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨23, 1, 2, prime_9⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_237 : Nat.Prime 73363 := by
  exact replay_square (f := 73362)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 5, prime_2⟩,
      ⟨12227, 1, 2, prime_203⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_238 : Nat.Prime 74609 := by
  exact replay_square (f := 74608)
    [⟨2, 4, 3, prime_1⟩,
      ⟨4663, 1, 2, prime_162⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_239 : Nat.Prime 77573 := by
  exact replay_square (f := 77572)
    [⟨2, 2, 2, prime_1⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨41, 1, 2, prime_13⟩,
      ⟨43, 1, 2, prime_14⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_240 : Nat.Prime 78317 := by
  exact replay_square (f := 78316)
    [⟨2, 2, 2, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨2797, 1, 2, prime_140⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_241 : Nat.Prime 79139 := by
  exact replay_square (f := 79138)
    [⟨2, 1, 2, prime_1⟩,
      ⟨39569, 1, 2, prime_227⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_242 : Nat.Prime 79973 := by
  exact replay_square (f := 79972)
    [⟨2, 2, 2, prime_1⟩,
      ⟨19993, 1, 2, prime_214⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_243 : Nat.Prime 80687 := by
  exact replay_square (f := 80686)
    [⟨2, 1, 5, prime_1⟩,
      ⟨40343, 1, 2, prime_228⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_244 : Nat.Prime 88609 := by
  exact replay_square (f := 88608)
    [⟨2, 5, 7, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨71, 1, 2, prime_20⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_245 : Nat.Prime 92387 := by
  exact replay_square (f := 92386)
    [⟨2, 1, 2, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨6599, 1, 2, prime_177⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_246 : Nat.Prime 93097 := by
  exact replay_square (f := 93096)
    [⟨2, 3, 5, prime_1⟩,
      ⟨3, 3, 2, prime_2⟩,
      ⟨431, 1, 2, prime_65⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_247 : Nat.Prime 101987 := by
  exact replay_square (f := 101986)
    [⟨2, 1, 2, prime_1⟩,
      ⟨50993, 1, 2, prime_233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_248 : Nat.Prime 105541 := by
  exact replay_square (f := 105540)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨1759, 1, 2, prime_115⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_249 : Nat.Prime 111341 := by
  exact replay_square (f := 111340)
    [⟨2, 2, 2, prime_1⟩,
      ⟨5, 1, 3, prime_3⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨293, 1, 2, prime_55⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_250 : Nat.Prime 111913 := by
  exact replay_square (f := 111912)
    [⟨2, 3, 5, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨4663, 1, 2, prime_162⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_251 : Nat.Prime 121283 := by
  exact replay_square (f := 121282)
    [⟨2, 1, 2, prime_1⟩,
      ⟨7, 1, 3, prime_4⟩,
      ⟨8663, 1, 2, prime_191⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_252 : Nat.Prime 124193 := by
  exact replay_square (f := 124192)
    [⟨2, 5, 3, prime_1⟩,
      ⟨3881, 1, 2, prime_151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_253 : Nat.Prime 128981 := by
  exact replay_square (f := 128980)
    [⟨2, 2, 2, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨6449, 1, 2, prime_176⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_254 : Nat.Prime 141853 := by
  exact replay_square (f := 141852)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨11821, 1, 2, prime_201⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_255 : Nat.Prime 159491 := by
  exact replay_square (f := 159490)
    [⟨2, 1, 2, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨41, 1, 2, prime_13⟩,
      ⟨389, 1, 2, prime_61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_256 : Nat.Prime 191299 := by
  exact replay_square (f := 191298)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨31883, 1, 2, prime_223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_257 : Nat.Prime 210421 := by
  exact replay_square (f := 210420)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨5, 1, 3, prime_3⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨167, 1, 2, prime_36⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_258 : Nat.Prime 219871 := by
  exact replay_square (f := 219870)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨5, 1, 5, prime_3⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨349, 1, 2, prime_58⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_259 : Nat.Prime 237409 := by
  exact replay_square (f := 237408)
    [⟨2, 5, 11, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨2473, 1, 2, prime_132⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_260 : Nat.Prime 263849 := by
  exact replay_square (f := 263848)
    [⟨2, 3, 3, prime_1⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨43, 1, 2, prime_14⟩,
      ⟨59, 1, 2, prime_17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_261 : Nat.Prime 362137 := by
  exact replay_square (f := 362136)
    [⟨2, 3, 5, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨79, 1, 2, prime_22⟩,
      ⟨191, 1, 2, prime_39⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_262 : Nat.Prime 380621 := by
  exact replay_square (f := 380620)
    [⟨2, 2, 2, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨19031, 1, 2, prime_212⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_263 : Nat.Prime 390161 := by
  exact replay_square (f := 390160)
    [⟨2, 4, 3, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨4877, 1, 2, prime_165⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_264 : Nat.Prime 447883 := by
  exact replay_square (f := 447882)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨4391, 1, 2, prime_159⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_265 : Nat.Prime 460189 := by
  exact replay_square (f := 460188)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 3, 3, prime_2⟩,
      ⟨4261, 1, 2, prime_158⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_266 : Nat.Prime 475679 := by
  exact replay_square (f := 475678)
    [⟨2, 1, 7, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨61, 1, 2, prime_18⟩,
      ⟨557, 1, 2, prime_73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_267 : Nat.Prime 500471 := by
  exact replay_square (f := 500470)
    [⟨2, 1, 11, prime_1⟩,
      ⟨5, 1, 3, prime_3⟩,
      ⟨50047, 1, 2, prime_232⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_268 : Nat.Prime 510617 := by
  exact replay_square (f := 510616)
    [⟨2, 3, 3, prime_1⟩,
      ⟨83, 1, 2, prime_23⟩,
      ⟨769, 1, 2, prime_83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_269 : Nat.Prime 527699 := by
  exact replay_square (f := 527698)
    [⟨2, 1, 2, prime_1⟩,
      ⟨263849, 1, 2, prime_260⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_270 : Nat.Prime 582859 := by
  exact replay_square (f := 582858)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨32381, 1, 2, prime_225⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_271 : Nat.Prime 661883 := by
  exact replay_square (f := 661882)
    [⟨2, 1, 2, prime_1⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨25457, 1, 2, prime_219⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_272 : Nat.Prime 667921 := by
  exact replay_square (f := 667920)
    [⟨2, 4, 13, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨11, 2, 2, prime_5⟩,
      ⟨23, 1, 2, prime_9⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_273 : Nat.Prime 751661 := by
  exact replay_square (f := 751660)
    [⟨2, 2, 2, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨7, 2, 2, prime_4⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨59, 1, 2, prime_17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_274 : Nat.Prime 854089 := by
  exact replay_square (f := 854088)
    [⟨2, 3, 7, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨1873, 1, 2, prime_119⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_275 : Nat.Prime 910909 := by
  exact replay_square (f := 910908)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 2, 3, prime_2⟩,
      ⟨25303, 1, 2, prime_217⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_276 : Nat.Prime 959677 := by
  exact replay_square (f := 959676)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨79973, 1, 2, prime_242⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_277 : Nat.Prime 1055399 := by
  exact replay_square (f := 1055398)
    [⟨2, 1, 7, prime_1⟩,
      ⟨527699, 1, 2, prime_269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_278 : Nat.Prime 1084987 := by
  exact replay_square (f := 1084986)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨79, 1, 2, prime_22⟩,
      ⟨109, 1, 2, prime_27⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_279 : Nat.Prime 1138237 := by
  exact replay_square (f := 1138236)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨8623, 1, 2, prime_189⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_280 : Nat.Prime 1532143 := by
  exact replay_square (f := 1532142)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 3, 2, prime_2⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨1669, 1, 2, prime_113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_281 : Nat.Prime 1702237 := by
  exact replay_square (f := 1702236)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨141853, 1, 2, prime_254⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_282 : Nat.Prime 1738703 := by
  exact replay_square (f := 1738702)
    [⟨2, 1, 5, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨124193, 1, 2, prime_252⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_283 : Nat.Prime 1824451 := by
  exact replay_square (f := 1824450)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨5, 2, 2, prime_3⟩,
      ⟨12163, 1, 2, prime_202⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_284 : Nat.Prime 2311537 := by
  exact replay_square (f := 2311536)
    [⟨2, 4, 5, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨48157, 1, 2, prime_231⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_285 : Nat.Prime 2768677 := by
  exact replay_square (f := 2768676)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨47, 1, 2, prime_15⟩,
      ⟨4909, 1, 2, prime_166⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_286 : Nat.Prime 3062113 := by
  exact replay_square (f := 3062112)
    [⟨2, 5, 5, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨167, 1, 2, prime_36⟩,
      ⟨191, 1, 2, prime_39⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_287 : Nat.Prime 3564703 := by
  exact replay_square (f := 3564702)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 3, 2, prime_2⟩,
      ⟨251, 1, 2, prime_48⟩,
      ⟨263, 1, 2, prime_50⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_288 : Nat.Prime 3581497 := by
  exact replay_square (f := 3581496)
    [⟨2, 3, 5, prime_1⟩,
      ⟨3, 4, 3, prime_2⟩,
      ⟨5527, 1, 2, prime_169⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_289 : Nat.Prime 4097869 := by
  exact replay_square (f := 4097868)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 5, prime_2⟩,
      ⟨41, 1, 2, prime_13⟩,
      ⟨8329, 1, 2, prime_186⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_290 : Nat.Prime 4221641 := by
  exact replay_square (f := 4221640)
    [⟨2, 3, 3, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨105541, 1, 2, prime_248⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_291 : Nat.Prime 4286629 := by
  exact replay_square (f := 4286628)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 3, 2, prime_2⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨2089, 1, 2, prime_125⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_292 : Nat.Prime 4906619 := by
  exact replay_square (f := 4906618)
    [⟨2, 1, 2, prime_1⟩,
      ⟨31, 1, 2, prime_11⟩,
      ⟨79139, 1, 2, prime_241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_293 : Nat.Prime 6763213 := by
  exact replay_square (f := 6763212)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨43, 1, 2, prime_14⟩,
      ⟨257, 1, 2, prime_49⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_294 : Nat.Prime 7563901 := by
  exact replay_square (f := 7563900)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨5, 2, 2, prime_3⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨1327, 1, 2, prime_104⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_295 : Nat.Prime 8104141 := by
  exact replay_square (f := 8104140)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 2, 3, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨4093, 1, 2, prime_155⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_296 : Nat.Prime 9299201 := by
  exact replay_square (f := 9299200)
    [⟨2, 8, 3, prime_1⟩,
      ⟨5, 2, 2, prime_3⟩,
      ⟨1453, 1, 2, prime_107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_297 : Nat.Prime 9508883 := by
  exact replay_square (f := 9508882)
    [⟨2, 1, 2, prime_1⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨149, 1, 2, prime_32⟩,
      ⟨1877, 1, 2, prime_120⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_298 : Nat.Prime 9651797 := by
  exact replay_square (f := 9651796)
    [⟨2, 2, 2, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨31337, 1, 2, prime_222⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_299 : Nat.Prime 9699841 := by
  exact replay_square (f := 9699840)
    [⟨2, 9, 11, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨421, 1, 2, prime_64⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_300 : Nat.Prime 12460087 := by
  exact replay_square (f := 12460086)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 2, 3, prime_2⟩,
      ⟨19, 1, 3, prime_8⟩,
      ⟨36433, 1, 2, prime_226⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_301 : Nat.Prime 13337773 := by
  exact replay_square (f := 13337772)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨61, 1, 2, prime_18⟩,
      ⟨137, 1, 2, prime_30⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_302 : Nat.Prime 13389437 := by
  exact replay_square (f := 13389436)
    [⟨2, 2, 2, prime_1⟩,
      ⟨1049, 1, 2, prime_96⟩,
      ⟨3191, 1, 2, prime_143⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_303 : Nat.Prime 21388219 := by
  exact replay_square (f := 21388218)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨3564703, 1, 2, prime_287⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_304 : Nat.Prime 22830253 := by
  exact replay_square (f := 22830252)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨111913, 1, 2, prime_250⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_305 : Nat.Prime 29672347 := by
  exact replay_square (f := 29672346)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨11, 2, 2, prime_5⟩,
      ⟨23, 1, 2, prime_9⟩,
      ⟨1777, 1, 2, prime_116⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_306 : Nat.Prime 45341267 := by
  exact replay_square (f := 45341266)
    [⟨2, 1, 2, prime_1⟩,
      ⟨2411, 1, 2, prime_131⟩,
      ⟨9403, 1, 2, prime_193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_307 : Nat.Prime 45383407 := by
  exact replay_square (f := 45383406)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨7563901, 1, 2, prime_294⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_308 : Nat.Prime 52950641 := by
  exact replay_square (f := 52950640)
    [⟨2, 4, 3, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨661883, 1, 2, prime_271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_309 : Nat.Prime 59389819 := by
  exact replay_square (f := 59389818)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨23, 1, 2, prime_9⟩,
      ⟨101, 1, 2, prime_25⟩,
      ⟨4261, 1, 2, prime_158⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_310 : Nat.Prime 60366491 := by
  exact replay_square (f := 60366490)
    [⟨2, 1, 2, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨23, 1, 2, prime_9⟩,
      ⟨15439, 1, 2, prime_210⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_311 : Nat.Prime 75225461 := by
  exact replay_square (f := 75225460)
    [⟨2, 2, 2, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨449, 1, 2, prime_68⟩,
      ⟨8377, 1, 2, prime_187⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_312 : Nat.Prime 108672337 := by
  exact replay_square (f := 108672336)
    [⟨2, 4, 5, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨59, 1, 2, prime_17⟩,
      ⟨12791, 1, 2, prime_205⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_313 : Nat.Prime 121770899 := by
  exact replay_square (f := 121770898)
    [⟨2, 1, 2, prime_1⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨3581497, 1, 2, prime_288⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_314 : Nat.Prime 131393377 := by
  exact replay_square (f := 131393376)
    [⟨2, 5, 5, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨31, 1, 2, prime_11⟩,
      ⟨14717, 1, 2, prime_209⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_315 : Nat.Prime 142091207 := by
  exact replay_square (f := 142091206)
    [⟨2, 1, 5, prime_1⟩,
      ⟨769, 1, 2, prime_83⟩,
      ⟨92387, 1, 2, prime_245⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_316 : Nat.Prime 147583027 := by
  exact replay_square (f := 147583026)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 3, 2, prime_2⟩,
      ⟨41, 1, 2, prime_13⟩,
      ⟨191, 1, 2, prime_39⟩,
      ⟨349, 1, 2, prime_58⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_317 : Nat.Prime 154107001 := by
  exact replay_square (f := 154107000)
    [⟨2, 3, 7, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨5, 3, 2, prime_3⟩,
      ⟨17123, 1, 2, prime_211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_318 : Nat.Prime 166294489 := by
  exact replay_square (f := 166294488)
    [⟨2, 3, 19, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨151, 1, 2, prime_33⟩,
      ⟨45887, 1, 2, prime_230⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_319 : Nat.Prime 171996647 := by
  exact replay_square (f := 171996646)
    [⟨2, 1, 5, prime_1⟩,
      ⟨37, 1, 2, prime_12⟩,
      ⟨43, 1, 2, prime_14⟩,
      ⟨191, 1, 2, prime_39⟩,
      ⟨283, 1, 2, prime_54⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_320 : Nat.Prime 213882191 := by
  exact replay_square (f := 213882190)
    [⟨2, 1, 17, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨21388219, 1, 2, prime_303⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_321 : Nat.Prime 223093001 := by
  exact replay_square (f := 223093000)
    [⟨2, 3, 3, prime_1⟩,
      ⟨5, 3, 2, prime_3⟩,
      ⟨13, 1, 3, prime_6⟩,
      ⟨131, 2, 2, prime_29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_322 : Nat.Prime 307749257 := by
  exact replay_square (f := 307749256)
    [⟨2, 3, 3, prime_1⟩,
      ⟨719, 1, 2, prime_81⟩,
      ⟨53503, 1, 2, prime_234⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_323 : Nat.Prime 365438641 := by
  exact replay_square (f := 365438640)
    [⟨2, 4, 11, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨5, 1, 5, prime_3⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨37, 1, 2, prime_12⟩,
      ⟨5879, 1, 2, prime_170⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_324 : Nat.Prime 401538493 := by
  exact replay_square (f := 401538492)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 3, 5, prime_2⟩,
      ⟨719, 1, 2, prime_81⟩,
      ⟨5171, 1, 2, prime_167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_325 : Nat.Prime 583718887 := by
  exact replay_square (f := 583718886)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 4, 2, prime_2⟩,
      ⟨23, 1, 2, prime_9⟩,
      ⟨41, 1, 2, prime_13⟩,
      ⟨3821, 1, 2, prime_149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_326 : Nat.Prime 766786091 := by
  exact replay_square (f := 766786090)
    [⟨2, 1, 2, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨239, 1, 2, prime_46⟩,
      ⟨45833, 1, 2, prime_229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_327 : Nat.Prime 936889757 := by
  exact replay_square (f := 936889756)
    [⟨2, 2, 2, prime_1⟩,
      ⟨11, 1, 3, prime_5⟩,
      ⟨79, 1, 2, prime_22⟩,
      ⟨409, 1, 2, prime_63⟩,
      ⟨659, 1, 2, prime_79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_328 : Nat.Prime 973301669 := by
  exact replay_square (f := 973301668)
    [⟨2, 2, 2, prime_1⟩,
      ⟨31, 1, 2, prime_11⟩,
      ⟨2087, 1, 2, prime_124⟩,
      ⟨3761, 1, 2, prime_148⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_329 : Nat.Prime 988325257 := by
  exact replay_square (f := 988325256)
    [⟨2, 3, 5, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨4799, 1, 2, prime_163⟩,
      ⟨8581, 1, 2, prime_188⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_330 : Nat.Prime 1421337641 := by
  exact replay_square (f := 1421337640)
    [⟨2, 3, 3, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨71, 1, 2, prime_20⟩,
      ⟨500471, 1, 2, prime_267⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_331 : Nat.Prime 1647791111 := by
  exact replay_square (f := 1647791110)
    [⟨2, 1, 7, prime_1⟩,
      ⟨5, 1, 7, prime_3⟩,
      ⟨7, 2, 2, prime_4⟩,
      ⟨271, 1, 2, prime_51⟩,
      ⟨12409, 1, 2, prime_204⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_332 : Nat.Prime 2223926923 := by
  exact replay_square (f := 2223926922)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨7, 1, 3, prime_4⟩,
      ⟨52950641, 1, 2, prime_308⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_333 : Nat.Prime 2381263243 := by
  exact replay_square (f := 2381263242)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨37, 2, 2, prime_12⟩,
      ⟨131, 1, 2, prime_29⟩,
      ⟨2213, 1, 2, prime_126⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_334 : Nat.Prime 2671973371 := by
  exact replay_square (f := 2671973370)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨139, 1, 2, prime_31⟩,
      ⟨19417, 1, 2, prime_213⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_335 : Nat.Prime 3365015119 := by
  exact replay_square (f := 3365015118)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨7517, 1, 2, prime_184⟩,
      ⟨74609, 1, 2, prime_238⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_336 : Nat.Prime 3502313323 := by
  exact replay_square (f := 3502313322)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨583718887, 1, 2, prime_325⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_337 : Nat.Prime 3741057601 := by
  exact replay_square (f := 3741057600)
    [⟨2, 6, 11, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨5, 2, 3, prime_3⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨111341, 1, 2, prime_249⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_338 : Nat.Prime 6304266433 := by
  exact replay_square (f := 6304266432)
    [⟨2, 6, 5, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨773, 1, 2, prime_84⟩,
      ⟨14159, 1, 2, prime_208⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_339 : Nat.Prime 6469693319 := by
  exact replay_square (f := 6469693318)
    [⟨2, 1, 11, prime_1⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨41, 1, 2, prime_13⟩,
      ⟨883, 1, 2, prime_89⟩,
      ⟨8123, 1, 2, prime_185⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_340 : Nat.Prime 17422301581 := by
  exact replay_square (f := 17422301580)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨5, 1, 3, prime_3⟩,
      ⟨29, 1, 2, prime_10⟩,
      ⟨113, 1, 2, prime_28⟩,
      ⟨88609, 1, 2, prime_244⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_341 : Nat.Prime 22239269231 := by
  exact replay_square (f := 22239269230)
    [⟨2, 1, 7, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨2223926923, 1, 2, prime_332⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_342 : Nat.Prime 42027759877 := by
  exact replay_square (f := 42027759876)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨3502313323, 1, 2, prime_336⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_343 : Nat.Prime 44478538463 := by
  exact replay_square (f := 44478538462)
    [⟨2, 1, 5, prime_1⟩,
      ⟨22239269231, 1, 2, prime_341⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_344 : Nat.Prime 74888493887 := by
  exact replay_square (f := 74888493886)
    [⟨2, 1, 5, prime_1⟩,
      ⟨461, 1, 2, prime_70⟩,
      ⟨6043, 1, 2, prime_171⟩,
      ⟨13441, 1, 2, prime_207⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_345 : Nat.Prime 105351901561 := by
  exact replay_square (f := 105351901560)
    [⟨2, 3, 37, prime_1⟩,
      ⟨3, 7, 2, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨70841, 1, 2, prime_236⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_346 : Nat.Prime 135907537387 := by
  exact replay_square (f := 135907537386)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨23603, 1, 2, prime_216⟩,
      ⟨959677, 1, 2, prime_276⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_347 : Nat.Prime 140324735713 := by
  exact replay_square (f := 140324735712)
    [⟨2, 5, 5, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨2243, 1, 2, prime_127⟩,
      ⟨93097, 1, 2, prime_246⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_348 : Nat.Prime 148483042417 := by
  exact replay_square (f := 148483042416)
    [⟨2, 4, 5, prime_1⟩,
      ⟨3, 2, 5, prime_2⟩,
      ⟨673, 1, 2, prime_80⟩,
      ⟨1532143, 1, 2, prime_280⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_349 : Nat.Prime 189097316869 := by
  exact replay_square (f := 189097316868)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨373, 1, 2, prime_59⟩,
      ⟨6113, 1, 2, prime_174⟩,
      ⟨6911, 1, 2, prime_179⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_350 : Nat.Prime 200560490359 := by
  exact replay_square (f := 200560490358)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨3823, 1, 2, prime_150⟩,
      ⟨460189, 1, 2, prime_265⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_351 : Nat.Prime 235975448213 := by
  exact replay_square (f := 235975448212)
    [⟨2, 2, 2, prime_1⟩,
      ⟨7, 1, 3, prime_4⟩,
      ⟨59, 1, 2, prime_17⟩,
      ⟨167, 1, 2, prime_36⟩,
      ⟨233, 1, 2, prime_45⟩,
      ⟨3671, 1, 2, prime_146⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_352 : Nat.Prime 245583907087 := by
  exact replay_square (f := 245583907086)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨307749257, 1, 2, prime_322⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_353 : Nat.Prime 1334356153891 := by
  exact replay_square (f := 1334356153890)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨5, 1, 3, prime_3⟩,
      ⟨44478538463, 1, 2, prime_343⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_354 : Nat.Prime 1799772914209 := by
  exact replay_square (f := 1799772914208)
    [⟨2, 5, 11, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨109, 1, 2, prime_27⟩,
      ⟨171996647, 1, 2, prime_319⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_355 : Nat.Prime 3118323334411 := by
  exact replay_square (f := 3118323334410)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 3, 2, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨151, 1, 2, prime_33⟩,
      ⟨593, 1, 2, prime_76⟩,
      ⟨128981, 1, 2, prime_253⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_356 : Nat.Prime 7420738134967 := by
  exact replay_square (f := 7420738134966)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨13, 1, 3, prime_6⟩,
      ⟨113, 1, 2, prime_28⟩,
      ⟨271, 1, 2, prime_51⟩,
      ⟨1307, 1, 2, prime_103⟩,
      ⟨2377, 1, 2, prime_129⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_357 : Nat.Prime 11124468545851 := by
  exact replay_square (f := 11124468545850)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 5, 7, prime_2⟩,
      ⟨5, 2, 3, prime_3⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨29, 1, 2, prime_10⟩,
      ⟨37, 1, 2, prime_12⟩,
      ⟨77573, 1, 2, prime_239⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_358 : Nat.Prime 15404190087593 := by
  exact replay_square (f := 15404190087592)
    [⟨2, 3, 3, prime_1⟩,
      ⟨1055399, 1, 2, prime_277⟩,
      ⟨1824451, 1, 2, prime_283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_359 : Nat.Prime 33662036293799 := by
  exact replay_square (f := 33662036293798)
    [⟨2, 1, 7, prime_1⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨409, 1, 2, prime_63⟩,
      ⟨3741057601, 1, 2, prime_337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_360 : Nat.Prime 35152522537213 := by
  exact replay_square (f := 35152522537212)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 3, 2, prime_2⟩,
      ⟨229, 1, 2, prime_44⟩,
      ⟨1421337641, 1, 2, prime_330⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_361 : Nat.Prime 304250263527421 := by
  exact replay_square (f := 304250263527420)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 2, 3, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨7, 2, 3, prime_4⟩,
      ⟨457, 1, 2, prime_69⟩,
      ⟨6703, 1, 2, prime_178⟩,
      ⟨11261, 1, 2, prime_198⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_362 : Nat.Prime 522568025074063 := by
  exact replay_square (f := 522568025074062)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨137, 1, 2, prime_30⟩,
      ⟨193, 1, 2, prime_40⟩,
      ⟨823, 1, 2, prime_86⟩,
      ⟨121283, 1, 2, prime_251⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_363 : Nat.Prime 814874936784497 := by
  exact replay_square (f := 814874936784496)
    [⟨2, 4, 3, prime_1⟩,
      ⟨7, 3, 2, prime_4⟩,
      ⟨148483042417, 1, 2, prime_348⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_364 : Nat.Prime 1426050560024273 := by
  exact replay_square (f := 1426050560024272)
    [⟨2, 4, 3, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨991, 1, 2, prime_94⟩,
      ⟨988325257, 1, 2, prime_329⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_365 : Nat.Prime 2985231756674689 := by
  exact replay_square (f := 2985231756674688)
    [⟨2, 7, 13, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨582859, 1, 2, prime_270⟩,
      ⟨13337773, 1, 2, prime_301⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_366 : Nat.Prime 3033011334435743 := by
  exact replay_cubic (f := 2901338) (r := 901978)
    [⟨2, 1, 5, prime_1⟩,
      ⟨11, 2, 3, prime_5⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨631, 1, 2, prime_78⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_367 : Nat.Prime 11811247572503569 := by
  exact replay_square (f := 11811247572503568)
    [⟨2, 4, 13, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨35152522537213, 1, 2, prime_360⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_368 : Nat.Prime 13082761331670301 := by
  exact replay_square (f := 13082761331670300)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨5, 2, 2, prime_3⟩,
      ⟨163, 1, 2, prime_35⟩,
      ⟨1033, 1, 2, prime_95⟩,
      ⟨3307, 1, 2, prime_144⟩,
      ⟨78317, 1, 2, prime_240⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_369 : Nat.Prime 468821643300339697 := by
  exact replay_square (f := 468821643300339696)
    [⟨2, 4, 5, prime_1⟩,
      ⟨3, 5, 3, prime_2⟩,
      ⟨491, 1, 2, prime_71⟩,
      ⟨245583907087, 1, 2, prime_352⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_370 : Nat.Prime 614889782588491777 := by
  exact replay_square (f := 614889782588491776)
    [⟨2, 11, 5, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨131, 1, 2, prime_29⟩,
      ⟨59407, 1, 2, prime_235⟩,
      ⟨4286629, 1, 2, prime_291⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_371 : Nat.Prime 8236927188653151403 := by
  exact replay_square (f := 8236927188653151402)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 3, 2, prime_2⟩,
      ⟨19, 2, 2, prime_8⟩,
      ⟨3109, 1, 2, prime_141⟩,
      ⟨135907537387, 1, 2, prime_346⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_372 : Nat.Prime 32589158477190044887 := by
  exact replay_square (f := 32589158477190044886)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 4, 3, prime_2⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨113, 1, 2, prime_28⟩,
      ⟨613, 1, 2, prime_77⟩,
      ⟨80687, 1, 2, prime_243⟩,
      ⟨2768677, 1, 2, prime_285⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_373 : Nat.Prime 124902428164983425659 := by
  exact replay_square (f := 124902428164983425658)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 5, prime_2⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨971, 1, 2, prime_92⟩,
      ⟨1279, 1, 2, prime_100⟩,
      ⟨1373, 1, 2, prime_106⟩,
      ⟨4463, 1, 2, prime_160⟩,
      ⟨210421, 1, 2, prime_257⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_374 : Nat.Prime 165640622277396202357 := by
  exact replay_square (f := 165640622277396202356)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 5, prime_2⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨17, 1, 3, prime_7⟩,
      ⟨10427, 1, 2, prime_195⟩,
      ⟨11124468545851, 1, 2, prime_357⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_375 : Nat.Prime 580842513359707588109 := by
  exact replay_square (f := 580842513359707588108)
    [⟨2, 2, 2, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨6949, 1, 2, prime_182⟩,
      ⟨2985231756674689, 1, 2, prime_365⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_376 : Nat.Prime 865505509697626835519 := by
  exact replay_square (f := 865505509697626835518)
    [⟨2, 1, 11, prime_1⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨4603, 1, 2, prime_161⟩,
      ⟨59389819, 1, 2, prime_309⟩,
      ⟨121770899, 1, 2, prime_313⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_377 : Nat.Prime 1922760350154212639269 := by
  exact replay_cubic (f := 152783796) (r := 43455012)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨11, 2, 2, prime_5⟩,
      ⟨139, 1, 2, prime_31⟩,
      ⟨757, 1, 2, prime_82⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_378 : Nat.Prime 4217677296476726979353 := by
  exact replay_cubic (f := 76071064) (r := 48427240)
    [⟨2, 3, 3, prime_1⟩,
      ⟨9508883, 1, 2, prime_297⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_379 : Nat.Prime 10016988259719657586369 := by
  exact replay_square (f := 10016988259719657586368)
    [⟨2, 6, 7, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨59, 1, 2, prime_17⟩,
      ⟨109, 1, 2, prime_27⟩,
      ⟨241, 1, 2, prime_47⟩,
      ⟨33662036293799, 1, 2, prime_359⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_380 : Nat.Prime 58461960470200077691573 := by
  exact replay_square (f := 58461960470200077691572)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨854089, 1, 2, prime_274⟩,
      ⟨814874936784497, 1, 2, prime_363⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_381 : Nat.Prime 117288381359406970983733 := by
  exact replay_square (f := 117288381359406970983732)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨11, 2, 2, prime_5⟩,
      ⟨977, 1, 2, prime_93⟩,
      ⟨11811247572503569, 1, 2, prime_367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_382 : Nat.Prime 343372072055628231090287 := by
  exact replay_square (f := 343372072055628231090286)
    [⟨2, 1, 5, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨475679, 1, 2, prime_266⟩,
      ⟨3033011334435743, 1, 2, prime_366⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_383 : Nat.Prime 604122845768943531192263 := by
  exact replay_square (f := 604122845768943531192262)
    [⟨2, 1, 5, prime_1⟩,
      ⟨349, 1, 2, prime_58⟩,
      ⟨865505509697626835519, 1, 2, prime_376⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_384 : Nat.Prime 7858321551080267055879313 := by
  exact replay_square (f := 7858321551080267055879312)
    [⟨2, 4, 5, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨37, 1, 2, prime_12⟩,
      ⟨2621, 1, 2, prime_135⟩,
      ⟨13389437, 1, 2, prime_302⟩,
      ⟨42027759877, 1, 2, prime_342⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_385 : Nat.Prime 13058501385352945995866539 := by
  exact replay_square (f := 13058501385352945995866538)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨1249, 1, 2, prime_98⟩,
      ⟨580842513359707588109, 1, 2, prime_375⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_386 : Nat.Prime 21363487164280038800384717 := by
  exact replay_square (f := 49760330906404)
    [⟨2, 2, 2, prime_1⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨181, 1, 2, prime_38⟩,
      ⟨6053, 1, 2, prime_173⟩,
      ⟨667921, 1, 2, prime_272⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_387 : Nat.Prime 36737309696980703326769657 := by
  exact replay_square (f := 36737309696980703326769656)
    [⟨2, 3, 3, prime_1⟩,
      ⟨13, 2, 2, prime_6⟩,
      ⟨25919, 1, 2, prime_220⟩,
      ⟨166294489, 1, 2, prime_318⟩,
      ⟨6304266433, 1, 2, prime_338⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_388 : Nat.Prime 66361301178371865094945343 := by
  exact replay_square (f := 66361301178371865094945342)
    [⟨2, 1, 5, prime_1⟩,
      ⟨101, 1, 2, prime_25⟩,
      ⟨105351901561, 1, 2, prime_345⟩,
      ⟨3118323334411, 1, 2, prime_355⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_389 : Nat.Prime 76946718392702214768248683 := by
  exact replay_cubic (f := 1719492006) (r := 1066273794)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨23, 1, 2, prime_9⟩,
      ⟨12460087, 1, 2, prime_300⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_390 : Nat.Prime 557940830126698960967415787 := by
  exact replay_cubic (f := 1899701408418) (r := 1145207441904)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨149, 1, 2, prime_32⟩,
      ⟨257, 1, 2, prime_49⟩,
      ⟨751661, 1, 2, prime_273⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_391 : Nat.Prime 5902661823986569002984501649 := by
  exact replay_square (f := 5902661823986569002984501648)
    [⟨2, 4, 19, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨9109, 1, 2, prime_192⟩,
      ⟨131393377, 1, 2, prime_314⟩,
      ⟨1334356153891, 1, 2, prime_353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_392 : Nat.Prime 30377494147949496249838625849 := by
  exact replay_square (f := 185944620309202936)
    [⟨2, 3, 3, prime_1⟩,
      ⟨108672337, 1, 2, prime_312⟩,
      ⟨213882191, 1, 2, prime_320⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_393 : Nat.Prime 40729680599249024150621323633 := by
  exact replay_cubic (f := 13336199992272) (r := 79623557842)
    [⟨2, 4, 5, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨4201, 1, 2, prime_156⟩,
      ⟨6047, 1, 2, prime_172⟩,
      ⟨10937, 1, 2, prime_196⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_394 : Nat.Prime 73395599103279282795009549359 := by
  exact replay_square (f := 73395599103279282795009549358)
    [⟨2, 1, 7, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨79, 1, 2, prime_22⟩,
      ⟨66361301178371865094945343, 1, 2, prime_388⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_395 : Nat.Prime 207875940547104930814220075761 := by
  exact replay_square (f := 207875940547104930814220075760)
    [⟨2, 4, 7, prime_1⟩,
      ⟨3, 2, 3, prime_2⟩,
      ⟨5, 1, 5, prime_3⟩,
      ⟨2311537, 1, 2, prime_284⟩,
      ⟨124902428164983425659, 1, 2, prime_373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_396 : Nat.Prime 920775368398513210268610300841 := by
  exact replay_square (f := 920775368398513210268610300840)
    [⟨2, 3, 7, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨31, 1, 2, prime_11⟩,
      ⟨149, 1, 2, prime_32⟩,
      ⟨3343, 1, 2, prime_145⟩,
      ⟨165640622277396202357, 1, 2, prime_374⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_397 : Nat.Prime 1426869946643947607088537262861 := by
  exact replay_square (f := 1426869946643947607088537262860)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨151, 1, 2, prime_33⟩,
      ⟨239, 1, 2, prime_46⟩,
      ⟨257, 1, 2, prime_49⟩,
      ⟨4906619, 1, 2, prime_292⟩,
      ⟨522568025074063, 1, 2, prime_362⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_398 : Nat.Prime 3217644767340672907899084554737 := by
  exact replay_square (f := 3217644767340672907899084554736)
    [⟨2, 4, 5, prime_1⟩,
      ⟨3, 2, 3, prime_2⟩,
      ⟨97, 1, 2, prime_24⟩,
      ⟨113, 1, 2, prime_28⟩,
      ⟨1721, 1, 2, prime_114⟩,
      ⟨6947, 1, 2, prime_181⟩,
      ⟨11069, 1, 2, prime_197⟩,
      ⟨15404190087593, 1, 2, prime_358⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_399 : Nat.Prime 58358999098169017072732410822757 := by
  exact replay_square (f := 58358999098169017072732410822756)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨227, 1, 2, prime_43⟩,
      ⟨11821, 1, 2, prime_201⟩,
      ⟨604122845768943531192263, 1, 2, prime_383⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_400 : Nat.Prime 267064515689275851355624017993277 := by
  exact replay_square (f := 267064515689275851355624017993276)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨223, 1, 2, prime_42⟩,
      ⟨1297, 1, 2, prime_101⟩,
      ⟨76946718392702214768248683, 1, 2, prime_389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_401 : Nat.Prime 605257332106558275283726191533329 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 58461960470200077691573) (d := 117)
    (a := 59093998145465860091935876068853) (b := 243329432918918222280500678739797) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_380
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 605257332106558275283726191533329) (d := 117)
      (a := 59093998145465860091935876068853) (b := 243329432918918222280500678739797) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 605257332106558275283726191533329) (d := 117)
      (u := (59093998145465860091935876068853, 243329432918918222280500678739797)) (e := 58461960470200077691573) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_402 : Nat.Prime 1119752383818872231727161203494607 := by
  exact replay_square (f := 1119752383818872231727161203494606)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨107, 1, 2, prime_26⟩,
      ⟨239, 1, 2, prime_46⟩,
      ⟨60366491, 1, 2, prime_310⟩,
      ⟨2381263243, 1, 2, prime_333⟩,
      ⟨2671973371, 1, 2, prime_334⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_403 : Nat.Prime 4459100832407994357449142525522901 := by
  exact replay_square (f := 4459100832407994357449142525522900)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨5, 2, 5, prime_3⟩,
      ⟨1138237, 1, 2, prime_279⟩,
      ⟨13058501385352945995866539, 1, 2, prime_385⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_404 : Nat.Prime 12644620226693809604644790724320521 := by
  exact replay_square (f := 12644620226693809604644790724320520)
    [⟨2, 3, 29, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨5, 1, 3, prime_3⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨9299201, 1, 2, prime_296⟩,
      ⟨343372072055628231090287, 1, 2, prime_382⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_405 : Nat.Prime 16349452437198254233502603985472757 := by
  exact replay_square (f := 16349452437198254233502603985472756)
    [⟨2, 2, 2, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨11, 1, 3, prime_5⟩,
      ⟨17, 1, 2, prime_7⟩,
      ⟨23, 2, 2, prime_9⟩,
      ⟨5902661823986569002984501649, 1, 2, prime_391⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_406 : Nat.Prime 19856076994752212338473914257548959 := by
  exact replay_square (f := 700134431215136678572598)
    [⟨2, 1, 11, prime_1⟩,
      ⟨83, 1, 2, prime_23⟩,
      ⟨4217677296476726979353, 1, 2, prime_378⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_407 : Nat.Prime 23768741896345550770650537601358627 := by
  exact replay_square (f := 23768741896345550770650537601358626)
    [⟨2, 1, 2, prime_1⟩,
      ⟨79, 1, 2, prime_22⟩,
      ⟨2609, 1, 2, prime_134⟩,
      ⟨2699, 1, 2, prime_136⟩,
      ⟨21363487164280038800384717, 1, 2, prime_386⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_408 : Nat.Prime 476092714642862841279351007492051607 := by
  exact replay_square (f := 476092714642862841279351007492051606)
    [⟨2, 1, 5, prime_1⟩,
      ⟨4079, 1, 2, prime_154⟩,
      ⟨58358999098169017072732410822757, 1, 2, prime_399⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_409 : Nat.Prime 954489311600185127532769550065195451 := by
  exact replay_square (f := 177084786381829005650)
    [⟨2, 1, 2, prime_1⟩,
      ⟨5, 2, 2, prime_3⟩,
      ⟨23, 1, 2, prime_9⟩,
      ⟨67, 1, 2, prime_19⟩,
      ⟨1277, 1, 2, prime_99⟩,
      ⟨1799772914209, 1, 2, prime_354⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_410 : Nat.Prime 2305567963945518424753102147331756761 := by
  exact replay_square (f := 2305567963945518424753102147331756760)
    [⟨2, 3, 7, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨23, 1, 2, prime_9⟩,
      ⟨107, 1, 2, prime_26⟩,
      ⟨257, 1, 2, prime_49⟩,
      ⟨30377494147949496249838625849, 1, 2, prime_392⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_411 : Nat.Prime 9939846905427995909438566113567680807 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 8236927188653151403) (d := 5)
    (a := 439447701299343067130325703328814813) (b := 3775183381284614926985099473431389133) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_371
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 9939846905427995909438566113567680807) (d := 5)
      (a := 439447701299343067130325703328814813) (b := 3775183381284614926985099473431389133) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 9939846905427995909438566113567680807) (d := 5)
      (u := (439447701299343067130325703328814813, 3775183381284614926985099473431389133)) (e := 8236927188653151403) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_412 : Nat.Prime 12617194345093313806564556188703776333 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 605257332106558275283726191533329) (d := 5)
    (a := 117967116931407292065281108426943877) (b := 622756347721012101305610435251582975) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_401
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 12617194345093313806564556188703776333) (d := 5)
      (a := 117967116931407292065281108426943877) (b := 622756347721012101305610435251582975) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 12617194345093313806564556188703776333) (d := 5)
      (u := (117967116931407292065281108426943877, 622756347721012101305610435251582975)) (e := 605257332106558275283726191533329) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_413 : Nat.Prime 232862364358497360900063316880507363831 := by
  exact replay_square (f := 232862364358497360900063316880507363830)
    [⟨2, 1, 13, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨449, 1, 2, prime_68⟩,
      ⟨1913, 1, 2, prime_121⟩,
      ⟨1426869946643947607088537262861, 1, 2, prime_397⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_414 : Nat.Prime 4292400546174040787913908469789750171907 := by
  exact replay_square (f := 4292400546174040787913908469789750171906)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨31, 1, 2, prime_11⟩,
      ⟨293, 1, 2, prime_55⟩,
      ⟨317, 1, 2, prime_56⟩,
      ⟨6763213, 1, 2, prime_293⟩,
      ⟨36737309696980703326769657, 1, 2, prime_387⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_415 : Nat.Prime 23984823528925228172706521638692258396961 := by
  exact replay_square (f := 244260891518143440964078560)
    [⟨2, 5, 17, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨137, 1, 2, prime_30⟩,
      ⟨1303, 1, 2, prime_102⟩,
      ⟨1999, 1, 2, prime_122⟩,
      ⟨1426050560024273, 1, 2, prime_364⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_416 : Nat.Prime 49094084998439401309885267804802320397309 := by
  exact replay_square (f := 49094084998439401309885267804802320397308)
    [⟨2, 2, 2, prime_1⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨766786091, 1, 2, prime_326⟩,
      ⟨207875940547104930814220075761, 1, 2, prime_395⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_417 : Nat.Prime 1127228410609438932182287595269738743635501 := by
  exact replay_square (f := 1127228410609438932182287595269738743635500)
    [⟨2, 2, 2, prime_1⟩,
      ⟨5, 3, 2, prime_3⟩,
      ⟨233, 1, 2, prime_45⟩,
      ⟨8641, 1, 2, prime_190⟩,
      ⟨1119752383818872231727161203494607, 1, 2, prime_402⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_418 : Nat.Prime 2341502982655697765031570004204469010352459 := by
  exact replay_square (f := 2341502982655697765031570004204469010352458)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨71, 1, 2, prime_20⟩,
      ⟨74888493887, 1, 2, prime_344⟩,
      ⟨73395599103279282795009549359, 1, 2, prime_394⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_419 : Nat.Prime 2566376117594999414479597815340071648394961 := by
  exact replay_square (f := 2566376117594999414479597815340071648394960)
    [⟨2, 4, 3, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨151, 1, 2, prime_33⟩,
      ⟨461, 1, 2, prime_70⟩,
      ⟨1489, 1, 2, prime_109⟩,
      ⟨2593, 1, 2, prime_133⟩,
      ⟨1702237, 1, 2, prime_281⟩,
      ⟨10016988259719657586369, 1, 2, prime_379⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_420 : Nat.Prime 30835792119690804277553447097382594169035351 := by
  exact replay_square (f := 30835792119690804277553447097382594169035350)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨5, 2, 2, prime_3⟩,
      ⟨5431, 1, 2, prime_168⟩,
      ⟨12617194345093313806564556188703776333, 1, 2, prime_412⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_421 : Nat.Prime 279734996817854936178276161872067809674997523 := by
  exact replay_cubic (f := 42217012481230942606) (r := 33383949771891212368)
    [⟨2, 1, 2, prime_1⟩,
      ⟨73, 1, 2, prime_21⟩,
      ⟨919, 1, 2, prime_91⟩,
      ⟨1571, 1, 2, prime_110⟩,
      ⟨219871, 1, 2, prime_258⟩,
      ⟨910909, 1, 2, prime_275⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_422 : Nat.Prime 1233431684787632171102137883895303766761414041 := by
  exact replay_square (f := 1233431684787632171102137883895303766761414040)
    [⟨2, 3, 3, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨30835792119690804277553447097382594169035351, 1, 2, prime_420⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_423 : Nat.Prime 2619920452638059486136183388917452955784648939 := by
  exact replay_square (f := 2619920452638059486136183388917452955784648938)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨53, 2, 2, prime_16⟩,
      ⟨4097869, 1, 2, prime_289⟩,
      ⟨12644620226693809604644790724320521, 1, 2, prime_404⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_424 : Nat.Prime 4910814987296197742536931001193331934585363701 := by
  exact replay_square (f := 4910814987296197742536931001193331934585363700)
    [⟨2, 2, 2, prime_1⟩,
      ⟨5, 2, 2, prime_3⟩,
      ⟨271, 1, 2, prime_51⟩,
      ⟨380621, 1, 2, prime_262⟩,
      ⟨476092714642862841279351007492051607, 1, 2, prime_408⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_425 : Nat.Prime 31610054640417607788145206291543662493274687843 := by
  exact replay_cubic (f := 339017948345731216806) (r := 295031155247307664332)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 3, 3, prime_2⟩,
      ⟨71, 1, 3, prime_20⟩,
      ⟨157, 1, 2, prime_34⟩,
      ⟨32327, 1, 2, prime_224⟩,
      ⟨17422301581, 1, 2, prime_340⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_426 : Nat.Prime 134155148129237426347112745838623004934510231551 := by
  exact replay_square (f := 134155148129237426347112745838623004934510231550)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 5, prime_2⟩,
      ⟨5, 2, 2, prime_3⟩,
      ⟨379, 1, 2, prime_60⟩,
      ⟨237409, 1, 2, prime_259⟩,
      ⟨9939846905427995909438566113567680807, 1, 2, prime_411⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_427 : Nat.Prime 2343614523072054362628095935689512047950107634751 := by
  exact replay_square (f := 2343614523072054362628095935689512047950107634750)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 4, 3, prime_2⟩,
      ⟨5, 3, 2, prime_3⟩,
      ⟨7, 1, 5, prime_4⟩,
      ⟨433, 1, 2, prime_66⟩,
      ⟨521, 1, 2, prime_72⟩,
      ⟨3691, 1, 2, prime_147⟩,
      ⟨19856076994752212338473914257548959, 1, 2, prime_406⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_428 : Nat.Prime 4014476939333036189094441199026045136645885248557 := by
  exact replay_square (f := 39775625135334223831368814856708)
    [⟨2, 2, 2, prime_1⟩,
      ⟨7, 1, 3, prime_4⟩,
      ⟨59, 1, 2, prime_17⟩,
      ⟨251, 1, 2, prime_48⟩,
      ⟨2789, 1, 2, prime_139⟩,
      ⟨73363, 1, 2, prime_237⟩,
      ⟨468821643300339697, 1, 2, prime_369⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_429 : Nat.Prime 525896479052627740771371797072411912900610967453363 := by
  exact replay_square (f := 525896479052627740771371797072411912900610967453362)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 2, 7, prime_2⟩,
      ⟨61, 1, 2, prime_18⟩,
      ⟨1801, 1, 2, prime_117⟩,
      ⟨101987, 1, 2, prime_247⟩,
      ⟨159491, 1, 2, prime_255⟩,
      ⟨16349452437198254233502603985472757, 1, 2, prime_405⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_430 : Nat.Prime 976871326317364719675873454618063655430223312310873 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 4459100832407994357449142525522901) (d := 5)
    (a := 666003060929365405000589937985044750115400766540760) (b := 465424214165784842992499495274731614775032001591560) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_403
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 976871326317364719675873454618063655430223312310873) (d := 5)
      (a := 666003060929365405000589937985044750115400766540760) (b := 465424214165784842992499495274731614775032001591560) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 976871326317364719675873454618063655430223312310873) (d := 5)
      (u := (666003060929365405000589937985044750115400766540760, 465424214165784842992499495274731614775032001591560)) (e := 4459100832407994357449142525522901) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_431 : Nat.Prime 9527508510218527432369930422059103869406566886705389 := by
  exact replay_square (f := 9527508510218527432369930422059103869406566886705388)
    [⟨2, 2, 2, prime_1⟩,
      ⟨53, 2, 2, prime_16⟩,
      ⟨362137, 1, 2, prime_261⟩,
      ⟨2341502982655697765031570004204469010352459, 1, 2, prime_418⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_432 : Nat.Prime 42733780885087289788609294059434971991838889158255539 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 134155148129237426347112745838623004934510231551) (d := 32)
    (a := 26244139902293880941478162233777572400889052129593349) (b := 12922533999809895522136281235460199530829159185179402) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_426
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 42733780885087289788609294059434971991838889158255539) (d := 32)
      (a := 26244139902293880941478162233777572400889052129593349) (b := 12922533999809895522136281235460199530829159185179402) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 42733780885087289788609294059434971991838889158255539) (d := 32)
      (u := (26244139902293880941478162233777572400889052129593349, 12922533999809895522136281235460199530829159185179402)) (e := 134155148129237426347112745838623004934510231551) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_433 : Nat.Prime 72047817630210000485677936198920432067383702541011343 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 1127228410609438932182287595269738743635501) (d := 5)
    (a := 44371789866293929999499219365213807433804290760808679) (b := 35463689775595583034734734962240257261025829700542701) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_417
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 72047817630210000485677936198920432067383702541011343) (d := 5)
      (a := 44371789866293929999499219365213807433804290760808679) (b := 35463689775595583034734734962240257261025829700542701) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 72047817630210000485677936198920432067383702541011343) (d := 5)
      (u := (44371789866293929999499219365213807433804290760808679, 35463689775595583034734734962240257261025829700542701)) (e := 1127228410609438932182287595269738743635501) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_434 : Nat.Prime 83177189714967854528208096069116094369321182649238153 := by
  exact replay_square (f := 83177189714967854528208096069116094369321182649238152)
    [⟨2, 3, 5, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨67, 1, 2, prime_19⟩,
      ⟨1487, 1, 2, prime_108⟩,
      ⟨8104141, 1, 2, prime_295⟩,
      ⟨4292400546174040787913908469789750171907, 1, 2, prime_414⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_435 : Nat.Prime 1110410715800432548842923738168080289125833586998618103 := by
  exact replay_square (f := 1110410715800432548842923738168080289125833586998618102)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 3, prime_2⟩,
      ⟨7, 2, 2, prime_4⟩,
      ⟨3062113, 1, 2, prime_286⟩,
      ⟨1233431684787632171102137883895303766761414041, 1, 2, prime_422⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_436 : Nat.Prime 4324148293633460184519769066466752017094529064288395801 := by
  exact replay_cubic (f := 1688749277100878200) (r := 1381553455835474666)
    [⟨2, 3, 3, prime_1⟩,
      ⟨5, 2, 2, prime_3⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨911, 1, 2, prime_90⟩,
      ⟨4831, 1, 2, prime_164⟩,
      ⟨147583027, 1, 2, prime_316⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_437 : Nat.Prime 10014646650599190067509233131649940057366334653200433401 := by
  exact replay_square (f := 10014646650599190067509233131649940057366334653200433400)
    [⟨2, 3, 3, prime_1⟩,
      ⟨5, 2, 5, prime_3⟩,
      ⟨31, 1, 2, prime_11⟩,
      ⟨1738703, 1, 2, prime_282⟩,
      ⟨973301669, 1, 2, prime_328⟩,
      ⟨954489311600185127532769550065195451, 1, 2, prime_409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_438 : Nat.Prime 1492182350939279320058875736615841068547583863326864530831 := by
  exact replay_square (f := 1492182350939279320058875736615841068547583863326864530830)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨5, 1, 3, prime_3⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨281, 1, 2, prime_53⟩,
      ⟨9651797, 1, 2, prime_298⟩,
      ⟨2619920452638059486136183388917452955784648939, 1, 2, prime_423⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_439 : Nat.Prime 5364750833138837555449767529261714317873456270532298668879 := by
  exact replay_square (f := 5364750833138837555449767529261714317873456270532298668878)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨23, 1, 2, prime_9⟩,
      ⟨167, 1, 2, prime_36⟩,
      ⟨241, 1, 2, prime_47⟩,
      ⟨936889757, 1, 2, prime_327⟩,
      ⟨49094084998439401309885267804802320397309, 1, 2, prime_416⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_440 : Nat.Prime 11837000345350040581550594957103810164064606241700955809993 := by
  exact replay_square (f := 4633522192049351107353810820790818496552)
    [⟨2, 3, 3, prime_1⟩,
      ⟨149, 1, 2, prime_32⟩,
      ⟨4221641, 1, 2, prime_290⟩,
      ⟨920775368398513210268610300841, 1, 2, prime_396⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_441 : Nat.Prime 225319534991831177328890236228992001350685163362356544092919 := by
  exact replay_square (f := 225319534991831177328890236228992001350685163362356544092918)
    [⟨2, 1, 3, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨7, 1, 2, prime_4⟩,
      ⟨5364750833138837555449767529261714317873456270532298668879, 1, 2, prime_439⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_442 : Nat.Prime 35375166993717494840635767087951744212057570647889977422431087 := by
  exact replay_cubic (f := 1258301311399345838973022) (r := 1124360150545030134220158)
    [⟨2, 1, 5, prime_1⟩,
      ⟨19, 1, 2, prime_8⟩,
      ⟨140324735713, 1, 2, prime_347⟩,
      ⟨235975448213, 1, 2, prime_351⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_443 : Nat.Prime 58759289162036738119327193126470901387348055153853029612467501 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 83177189714967854528208096069116094369321182649238153) (d := 12)
    (a := 36532179394557611148618821440056353804687790846596047407748767) (b := 49796046114640125276425810525287837424225289853586244087994339) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_434
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 58759289162036738119327193126470901387348055153853029612467501) (d := 12)
      (a := 36532179394557611148618821440056353804687790846596047407748767) (b := 49796046114640125276425810525287837424225289853586244087994339) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 58759289162036738119327193126470901387348055153853029612467501) (d := 12)
      (u := (36532179394557611148618821440056353804687790846596047407748767, 49796046114640125276425810525287837424225289853586244087994339)) (e := 83177189714967854528208096069116094369321182649238153) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_444 : Nat.Prime 2973011701775458008494879158465724542310014900902503855038490303 := by
  exact replay_cubic (f := 1118363812022010406079902) (r := 1101269745693768217814698)
    [⟨2, 1, 5, prime_1⟩,
      ⟨101, 1, 2, prime_25⟩,
      ⟨131, 1, 2, prime_29⟩,
      ⟨277, 1, 2, prime_52⟩,
      ⟨45341267, 1, 2, prime_306⟩,
      ⟨3365015119, 1, 2, prime_335⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_445 : Nat.Prime 5766152219975951659023630035336134306565384015606066319856069757 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 42733780885087289788609294059434971991838889158255539) (d := 5)
    (a := 3410659363236268641530140174686632710700186700996773907636948115) (b := 4422333584580044647628535085612992969903788346812783040446265126) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_432
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 5766152219975951659023630035336134306565384015606066319856069757) (d := 5)
      (a := 3410659363236268641530140174686632710700186700996773907636948115) (b := 4422333584580044647628535085612992969903788346812783040446265126) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 5766152219975951659023630035336134306565384015606066319856069757) (d := 5)
      (u := (3410659363236268641530140174686632710700186700996773907636948115, 4422333584580044647628535085612992969903788346812783040446265126)) (e := 42733780885087289788609294059434971991838889158255539) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_446 : Nat.Prime 14680806473937502162517850451473884477397775000305565283128323193 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 1110410715800432548842923738168080289125833586998618103) (d := 5)
    (a := 9282185252145388766024266159948816666069930806515238957050534855) (b := 12477642196350013464994341422006604160224786805996256129937581320) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_435
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 14680806473937502162517850451473884477397775000305565283128323193) (d := 5)
      (a := 9282185252145388766024266159948816666069930806515238957050534855) (b := 12477642196350013464994341422006604160224786805996256129937581320) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 14680806473937502162517850451473884477397775000305565283128323193) (d := 5)
      (u := (9282185252145388766024266159948816666069930806515238957050534855, 12477642196350013464994341422006604160224786805996256129937581320)) (e := 1110410715800432548842923738168080289125833586998618103) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_447 : Nat.Prime 962947420735983927056946215901134429196419130606213075415963492097 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 976871326317364719675873454618063655430223312310873) (d := 5)
    (a := 96712129665076528329074137823379815293582653190616585434325323467) (b := 28062739672015641725268737560206025253967321804448080014257473352) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_430
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 962947420735983927056946215901134429196419130606213075415963492097) (d := 5)
      (a := 96712129665076528329074137823379815293582653190616585434325323467) (b := 28062739672015641725268737560206025253967321804448080014257473352) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 962947420735983927056946215901134429196419130606213075415963492097) (d := 5)
      (u := (96712129665076528329074137823379815293582653190616585434325323467, 28062739672015641725268737560206025253967321804448080014257473352)) (e := 976871326317364719675873454618063655430223312310873) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_448 : Nat.Prime 14894892209684692745868250185629108792678858500950204476464386828491 := by
  exact replay_square (f := 14894892209684692745868250185629108792678858500950204476464386828490)
    [⟨2, 1, 2, prime_1⟩,
      ⟨5, 1, 3, prime_3⟩,
      ⟨25349, 1, 2, prime_218⟩,
      ⟨58759289162036738119327193126470901387348055153853029612467501, 1, 2, prime_443⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_449 : Nat.Prime 25346159839747946261454342212385265478420399668380803509630200472741 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 4324148293633460184519769066466752017094529064288395801) (d := 21)
    (a := 1190017355733376764558330010147281455819685189578066675407991876608) (b := 24687017407171464086843720683948713970253538069749333495047281755322) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_436
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 25346159839747946261454342212385265478420399668380803509630200472741) (d := 21)
      (a := 1190017355733376764558330010147281455819685189578066675407991876608) (b := 24687017407171464086843720683948713970253538069749333495047281755322) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 25346159839747946261454342212385265478420399668380803509630200472741) (d := 21)
      (u := (1190017355733376764558330010147281455819685189578066675407991876608, 24687017407171464086843720683948713970253538069749333495047281755322)) (e := 4324148293633460184519769066466752017094529064288395801) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem prime_450 : Nat.Prime 166589903787325219380851695350896256250980509594874862046961683990749 := by
  have hminus := checkOrder_sound (n := 166589903787325219380851695350896256250980509594874862046961683990749) (f := 6116297982043644)
    [⟨2, 2, 2, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨173, 1, 2, prime_37⟩,
      ⟨1373, 1, 2, prime_106⟩,
      ⟨1597, 1, 2, prime_111⟩,
      ⟨447883, 1, 2, prime_264⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Fortunate50.prime_of_crt_trials (f := 6116297982043644) (g := 3191246159495875)
    (residue := 2169678557245452101109054179749) (root := 12906971131420617668912130773072819) (count := 662)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hminus ?_
  intro r hr hrd
  refine Fortunate50.quadratic_order_dvd_sub_or_add_one (F := 3191246159495875) (d := 21)
    (by norm_num [Nat.odd_iff]) hr hrd (by decide +kernel) (by decide +kernel)
    (Fortunate50.pairValue 166589903787325219380851695350896256250980509594874862046961683990749 21 (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820))
    (Fortunate50.norm_pair_eq_one (n := 166589903787325219380851695350896256250980509594874862046961683990749) (d := 21)
      (a := 157299363613032837009689144801764513793903157024737256207659320954579) (b := 135457210479764594438015105592507235735475862430390360111544882354820) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 166589903787325219380851695350896256250980509594874862046961683990749) (d := 21)
      (u := (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820)) (e := 3191246159495875) (by decide +kernel) (by decide +kernel)) ?_
  intro q hq hqd
  let primeFactors : List OrderFactor := [⟨5, 3, 0, prime_3⟩,
      ⟨13, 1, 0, prime_6⟩,
      ⟨1831, 1, 0, prime_118⟩,
      ⟨2749, 1, 0, prime_137⟩,
      ⟨390161, 1, 0, prime_263⟩]
  have hprod : knownFactor primeFactors = 3191246159495875 := (by decide +kernel)
  obtain ⟨row, hrow, hname⟩ := find_factor hq primeFactors (hprod.symm ▸ hqd)
  simp only [primeFactors, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with hrow | hrow | hrow | hrow | hrow
  · have heq : q = 5 := by simpa [hrow] using hname.symm
    rw [heq]
    refine ⟨51493201796627439638840111058681864151120854502523292423052371984603, 11255053145789321919105549942104757755671365158127349113737830154315, ?_, (by decide +kernel)⟩
    change Fortunate50.pairValue 166589903787325219380851695350896256250980509594874862046961683990749 21 (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820) ^ (3191246159495875 / 5) =
      Fortunate50.pairValue 166589903787325219380851695350896256250980509594874862046961683990749 21 (51493201796627439638840111058681864151120854502523292423052371984603, 11255053145789321919105549942104757755671365158127349113737830154315)
    exact Fortunate50.pairPow_value_eq (n := 166589903787325219380851695350896256250980509594874862046961683990749) (d := 21)
      (u := (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820)) (v := (51493201796627439638840111058681864151120854502523292423052371984603, 11255053145789321919105549942104757755671365158127349113737830154315))
      (e := 3191246159495875 / 5) (by decide +kernel) (by decide +kernel)
  · have heq : q = 13 := by simpa [hrow] using hname.symm
    rw [heq]
    refine ⟨68974231068162552648042422336438250196167200545901815102839495933096, 99172647511806866545960643320383397528384314750340997212775641509445, ?_, (by decide +kernel)⟩
    change Fortunate50.pairValue 166589903787325219380851695350896256250980509594874862046961683990749 21 (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820) ^ (3191246159495875 / 13) =
      Fortunate50.pairValue 166589903787325219380851695350896256250980509594874862046961683990749 21 (68974231068162552648042422336438250196167200545901815102839495933096, 99172647511806866545960643320383397528384314750340997212775641509445)
    exact Fortunate50.pairPow_value_eq (n := 166589903787325219380851695350896256250980509594874862046961683990749) (d := 21)
      (u := (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820)) (v := (68974231068162552648042422336438250196167200545901815102839495933096, 99172647511806866545960643320383397528384314750340997212775641509445))
      (e := 3191246159495875 / 13) (by decide +kernel) (by decide +kernel)
  · have heq : q = 1831 := by simpa [hrow] using hname.symm
    rw [heq]
    refine ⟨64651456437576443209573580883215742092852634689256596312934858176449, 110570610710725392070330687421666995483175169909153212715072605713391, ?_, (by decide +kernel)⟩
    change Fortunate50.pairValue 166589903787325219380851695350896256250980509594874862046961683990749 21 (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820) ^ (3191246159495875 / 1831) =
      Fortunate50.pairValue 166589903787325219380851695350896256250980509594874862046961683990749 21 (64651456437576443209573580883215742092852634689256596312934858176449, 110570610710725392070330687421666995483175169909153212715072605713391)
    exact Fortunate50.pairPow_value_eq (n := 166589903787325219380851695350896256250980509594874862046961683990749) (d := 21)
      (u := (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820)) (v := (64651456437576443209573580883215742092852634689256596312934858176449, 110570610710725392070330687421666995483175169909153212715072605713391))
      (e := 3191246159495875 / 1831) (by decide +kernel) (by decide +kernel)
  · have heq : q = 2749 := by simpa [hrow] using hname.symm
    rw [heq]
    refine ⟨132744123555338848634512297749788224426393581829714313316493540721031, 2885702410818009154283603050057098733076539659450468983654354476867, ?_, (by decide +kernel)⟩
    change Fortunate50.pairValue 166589903787325219380851695350896256250980509594874862046961683990749 21 (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820) ^ (3191246159495875 / 2749) =
      Fortunate50.pairValue 166589903787325219380851695350896256250980509594874862046961683990749 21 (132744123555338848634512297749788224426393581829714313316493540721031, 2885702410818009154283603050057098733076539659450468983654354476867)
    exact Fortunate50.pairPow_value_eq (n := 166589903787325219380851695350896256250980509594874862046961683990749) (d := 21)
      (u := (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820)) (v := (132744123555338848634512297749788224426393581829714313316493540721031, 2885702410818009154283603050057098733076539659450468983654354476867))
      (e := 3191246159495875 / 2749) (by decide +kernel) (by decide +kernel)
  · have heq : q = 390161 := by simpa [hrow] using hname.symm
    rw [heq]
    refine ⟨18256805077814564935961612066171636158305892485269926200964142063863, 137473545820579252094955743431611096839998897420425747710720089819006, ?_, (by decide +kernel)⟩
    change Fortunate50.pairValue 166589903787325219380851695350896256250980509594874862046961683990749 21 (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820) ^ (3191246159495875 / 390161) =
      Fortunate50.pairValue 166589903787325219380851695350896256250980509594874862046961683990749 21 (18256805077814564935961612066171636158305892485269926200964142063863, 137473545820579252094955743431611096839998897420425747710720089819006)
    exact Fortunate50.pairPow_value_eq (n := 166589903787325219380851695350896256250980509594874862046961683990749) (d := 21)
      (u := (157299363613032837009689144801764513793903157024737256207659320954579, 135457210479764594438015105592507235735475862430390360111544882354820)) (v := (18256805077814564935961612066171636158305892485269926200964142063863, 137473545820579252094955743431611096839998897420425747710720089819006))
      (e := 3191246159495875 / 390161) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_451 : Nat.Prime 7692802145437728759376959113947582319641410045022958460455074453438513 := by
  exact replay_cubic (f := 1316442863089111651527038064) (r := 81115216601926197470178052)
    [⟨2, 4, 5, prime_1⟩,
      ⟨3, 1, 2, prime_2⟩,
      ⟨11, 1, 2, prime_5⟩,
      ⟨251, 1, 2, prime_48⟩,
      ⟨191299, 1, 2, prime_256⟩,
      ⟨142091207, 1, 2, prime_315⟩,
      ⟨365438641, 1, 2, prime_323⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_452 : Nat.Prime 29819592777931214269172453467810429868925511217482600306406141434159087 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 2973011701775458008494879158465724542310014900902503855038490303) (d := 5)
    (a := 20003078970306883352550521176117066382260536061887051219422535545783140) (b := 17011252790643523958638767075904815393229121588716308367252874143235167) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_444
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 29819592777931214269172453467810429868925511217482600306406141434159087) (d := 5)
      (a := 20003078970306883352550521176117066382260536061887051219422535545783140) (b := 17011252790643523958638767075904815393229121588716308367252874143235167) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 29819592777931214269172453467810429868925511217482600306406141434159087) (d := 5)
      (u := (20003078970306883352550521176117066382260536061887051219422535545783140, 17011252790643523958638767075904815393229121588716308367252874143235167)) (e := 2973011701775458008494879158465724542310014900902503855038490303) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_453 : Nat.Prime 5397346292805549782720214077673687806275517530364350655459511599582614769 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 4910814987296197742536931001193331934585363701) (d := 12)
    (a := 655782941019730241483218134064305016871018931964696074613622176873184529) (b := 4606832433442813242103884999260437405617030136103262639596035121639038220) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_424
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 5397346292805549782720214077673687806275517530364350655459511599582614769) (d := 12)
      (a := 655782941019730241483218134064305016871018931964696074613622176873184529) (b := 4606832433442813242103884999260437405617030136103262639596035121639038220) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 5397346292805549782720214077673687806275517530364350655459511599582614769) (d := 12)
      (u := (655782941019730241483218134064305016871018931964696074613622176873184529, 4606832433442813242103884999260437405617030136103262639596035121639038220)) (e := 4910814987296197742536931001193331934585363701) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_454 : Nat.Prime 1030893141925860008499560888835674370998623848299590975192766715520279330583 := by
  exact replay_square (f := 7960170610749259770628054129675288011091972976899178437166585026)
    [⟨2, 1, 5, prime_1⟩,
      ⟨149, 1, 2, prime_32⟩,
      ⟨6917, 1, 2, prime_180⟩,
      ⟨1647791111, 1, 2, prime_331⟩,
      ⟨2343614523072054362628095935689512047950107634751, 1, 2, prime_427⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_455 : Nat.Prime 198962376391690981640415251545285153602734402721821058212203976095413910573717 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 9527508510218527432369930422059103869406566886705389) (d := 5)
    (a := 34519818408980279500712374534133501867282293426497857772542838762488436887372) (b := 33865608469488597967543441370490757000666610239406979880626800118738371851577) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_431
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 198962376391690981640415251545285153602734402721821058212203976095413910573717) (d := 5)
      (a := 34519818408980279500712374534133501867282293426497857772542838762488436887372) (b := 33865608469488597967543441370490757000666610239406979880626800118738371851577) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 198962376391690981640415251545285153602734402721821058212203976095413910573717) (d := 5)
      (u := (34519818408980279500712374534133501867282293426497857772542838762488436887372, 33865608469488597967543441370490757000666610239406979880626800118738371851577)) (e := 9527508510218527432369930422059103869406566886705389) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_456 : Nat.Prime 39195588149163123383161804554421175259738677336198748467804183290796540382738377 := by
  exact replay_square (f := 39195588149163123383161804554421175259738677336198748467804183290796540382738376)
    [⟨2, 3, 3, prime_1⟩,
      ⟨587, 1, 2, prime_75⟩,
      ⟨1084987, 1, 2, prime_278⟩,
      ⟨7692802145437728759376959113947582319641410045022958460455074453438513, 1, 2, prime_451⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_457 : Nat.Prime 7799922041683461553249199106329813876687996789903550945093032474868511536164702171 := by
  exact Fortunate50.prime_of_quadratic_certificate (q := 11837000345350040581550594957103810164064606241700955809993) (d := 32)
    (a := 3685986245744606295315379648479606424575870721782081471552103030507006478908535658) (b := 4273156419125964013475802205331635972188220314136024868666384226058267257050093912) (by decide +kernel) (by norm_num [Nat.odd_iff]) prime_440
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Fortunate50.norm_pair_eq_one (n := 7799922041683461553249199106329813876687996789903550945093032474868511536164702171) (d := 32)
      (a := 3685986245744606295315379648479606424575870721782081471552103030507006478908535658) (b := 4273156419125964013475802205331635972188220314136024868666384226058267257050093912) (by decide +kernel))
    (Fortunate50.pairPow_eq_one (n := 7799922041683461553249199106329813876687996789903550945093032474868511536164702171) (d := 32)
      (u := (3685986245744606295315379648479606424575870721782081471552103030507006478908535658, 4273156419125964013475802205331635972188220314136024868666384226058267257050093912)) (e := 11837000345350040581550594957103810164064606241700955809993) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_458 : Nat.Prime 1645783550795210387735581011435590727981167322669649249414629852197255934130751871857 := by
  exact replay_square (f := 1645783550795210387735581011435590727981167322669649249414629852197255934130751871856)
    [⟨2, 4, 3, prime_1⟩,
      ⟨11, 2, 2, prime_5⟩,
      ⟨43, 1, 2, prime_14⟩,
      ⟨29672347, 1, 2, prime_305⟩,
      ⟨45383407, 1, 2, prime_307⟩,
      ⟨14680806473937502162517850451473884477397775000305565283128323193, 1, 2, prime_446⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_459 : Nat.Prime 367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 := by
  exact replay_square (f := 367009731827331916465034565550136732339800312955331782619462457039988073311157667213242)
    [⟨2, 1, 2, prime_1⟩,
      ⟨3, 2, 2, prime_2⟩,
      ⟨13, 1, 2, prime_6⟩,
      ⟨154107001, 1, 2, prime_317⟩,
      ⟨401538493, 1, 2, prime_324⟩,
      ⟨25346159839747946261454342212385265478420399668380803509630200472741, 1, 2, prime_449⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
private theorem prime_460 : Nat.Prime 83311209124804345037562846379881038241134671040860314654617977748077292641632790457336087 := by
  exact replay_square (f := 1817176849581532514995926522646751272706820737115924946128655193075902)
    [⟨2, 1, 5, prime_1⟩,
      ⟨61, 1, 2, prime_18⟩,
      ⟨14894892209684692745868250185629108792678858500950204476464386828491, 1, 2, prime_448⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem prime_461 : Nat.Prime 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729741161 := by
  have hminus := checkOrder_sound (n := 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729741161) (f := 1260064204290053040842547058760)
    [⟨2, 3, 3, prime_1⟩,
      ⟨5, 1, 2, prime_3⟩,
      ⟨97, 1, 2, prime_24⟩,
      ⟨22830253, 1, 2, prime_304⟩,
      ⟨75225461, 1, 2, prime_311⟩,
      ⟨189097316869, 1, 2, prime_349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Fortunate50.prime_of_extended_minus (F := 1260064204290053040842547058760) (L := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ hminus ?_
  · intro a ha ha'
    interval_cases a <;> decide +kernel
  · change ∀ (c : ℕ), c ≤ 9 → ∀ z : ℤ, z ^ 2 ≠
      ((136217909385944245265701161021 : ℤ) + (c : ℤ) * 1260064204290053040842547058760) ^ 2 - 4 * ((12015824352493921530005593131097 : ℤ) - c)
    intro c hc
    interval_cases c
    · exact not_square_of_bounds (r := 136217909385944245265701160844) (by decide +kernel) (by decide +kernel)
    · exact not_square_of_bounds (r := 1396282113675997286108248219763) (by decide +kernel) (by decide +kernel)
    · exact not_square_of_bounds (r := 2656346317966050326950795278531) (by decide +kernel) (by decide +kernel)
    · exact not_square_of_bounds (r := 3916410522256103367793342337294) (by decide +kernel) (by decide +kernel)
    · exact not_square_of_bounds (r := 5176474726546156408635889396056) (by decide +kernel) (by decide +kernel)
    · exact not_square_of_bounds (r := 6436538930836209449478436454817) (by decide +kernel) (by decide +kernel)
    · exact not_square_of_bounds (r := 7696603135126262490320983513577) (by decide +kernel) (by decide +kernel)
    · exact not_square_of_bounds (r := 8956667339416315531163530572338) (by decide +kernel) (by decide +kernel)
    · exact not_square_of_bounds (r := 10216731543706368572006077631098) (by decide +kernel) (by decide +kernel)
    · exact not_square_of_bounds (r := 11476795747996421612848624689858) (by decide +kernel) (by decide +kernel)

end PandigitalPrime

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_oeis_a097587_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact Fortunate50.witness_of_row (q := 2) (offset := 15)
      (candidate := 17) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_7
  · exact Fortunate50.witness_of_row (q := 3) (offset := 23)
      (candidate := 29) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_10
  · exact Fortunate50.witness_of_row (q := 5) (offset := 37)
      (candidate := 67) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_19
  · exact Fortunate50.witness_of_row (q := 7) (offset := 53)
      (candidate := 263) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_50
  · exact Fortunate50.witness_of_row (q := 11) (offset := 83)
      (candidate := 2393) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_130
  · exact Fortunate50.witness_of_row (q := 13) (offset := 103)
      (candidate := 30133) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_221
  · exact Fortunate50.witness_of_row (q := 17) (offset := 107)
      (candidate := 510617) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_268
  · exact Fortunate50.witness_of_row (q := 19) (offset := 151)
      (candidate := 9699841) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_299
  · exact Fortunate50.witness_of_row (q := 23) (offset := 131)
      (candidate := 223093001) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_321
  · exact Fortunate50.witness_of_row (q := 29) (offset := 89)
      (candidate := 6469693319) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_339
  · exact Fortunate50.witness_of_row (q := 31) (offset := 229)
      (candidate := 200560490359) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_350
  · exact Fortunate50.witness_of_row (q := 37) (offset := 157)
      (candidate := 7420738134967) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_356
  · exact Fortunate50.witness_of_row (q := 41) (offset := 211)
      (candidate := 304250263527421) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_361
  · exact Fortunate50.witness_of_row (q := 43) (offset := 271)
      (candidate := 13082761331670301) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_368
  · exact Fortunate50.witness_of_row (q := 47) (offset := 367)
      (candidate := 614889782588491777) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_370
  · exact Fortunate50.witness_of_row (q := 53) (offset := 157)
      (candidate := 32589158477190044887) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_372
  · exact Fortunate50.witness_of_row (q := 59) (offset := 199)
      (candidate := 1922760350154212639269) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_377
  · exact Fortunate50.witness_of_row (q := 61) (offset := 463)
      (candidate := 117288381359406970983733) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_381
  · exact Fortunate50.witness_of_row (q := 67) (offset := 223)
      (candidate := 7858321551080267055879313) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_384
  · exact Fortunate50.witness_of_row (q := 71) (offset := 397)
      (candidate := 557940830126698960967415787) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_390
  · exact Fortunate50.witness_of_row (q := 73) (offset := 163)
      (candidate := 40729680599249024150621323633) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_393
  · exact Fortunate50.witness_of_row (q := 79) (offset := 607)
      (candidate := 3217644767340672907899084554737) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_398
  · exact Fortunate50.witness_of_row (q := 83) (offset := 487)
      (candidate := 267064515689275851355624017993277) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_400
  · exact Fortunate50.witness_of_row (q := 89) (offset := 317)
      (candidate := 23768741896345550770650537601358627) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_407
  · exact Fortunate50.witness_of_row (q := 97) (offset := 691)
      (candidate := 2305567963945518424753102147331756761) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_410
  · exact Fortunate50.witness_of_row (q := 101) (offset := 761)
      (candidate := 232862364358497360900063316880507363831) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_413
  · exact Fortunate50.witness_of_row (q := 103) (offset := 751)
      (candidate := 23984823528925228172706521638692258396961) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_415
  · exact Fortunate50.witness_of_row (q := 107) (offset := 491)
      (candidate := 2566376117594999414479597815340071648394961) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_419
  · exact Fortunate50.witness_of_row (q := 109) (offset := 293)
      (candidate := 279734996817854936178276161872067809674997523) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_421
  · exact Fortunate50.witness_of_row (q := 113) (offset := 853)
      (candidate := 31610054640417607788145206291543662493274687843) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_425
  · exact Fortunate50.witness_of_row (q := 127) (offset := 827)
      (candidate := 4014476939333036189094441199026045136645885248557) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_428
  · exact Fortunate50.witness_of_row (q := 131) (offset := 733)
      (candidate := 525896479052627740771371797072411912900610967453363) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_429
  · exact Fortunate50.witness_of_row (q := 137) (offset := 1033)
      (candidate := 72047817630210000485677936198920432067383702541011343) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_433
  · exact Fortunate50.witness_of_row (q := 139) (offset := 311)
      (candidate := 10014646650599190067509233131649940057366334653200433401) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_437
  · exact Fortunate50.witness_of_row (q := 149) (offset := 421)
      (candidate := 1492182350939279320058875736615841068547583863326864530831) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_438
  · exact Fortunate50.witness_of_row (q := 151) (offset := 1009)
      (candidate := 225319534991831177328890236228992001350685163362356544092919) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_441
  · exact Fortunate50.witness_of_row (q := 157) (offset := 1217)
      (candidate := 35375166993717494840635767087951744212057570647889977422431087) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_442
  · exact Fortunate50.witness_of_row (q := 163) (offset := 947)
      (candidate := 5766152219975951659023630035336134306565384015606066319856069757) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_445
  · exact Fortunate50.witness_of_row (q := 167) (offset := 827)
      (candidate := 962947420735983927056946215901134429196419130606213075415963492097) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_447
  · exact Fortunate50.witness_of_row (q := 173) (offset := 1039)
      (candidate := 166589903787325219380851695350896256250980509594874862046961683990749) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_450
  · exact Fortunate50.witness_of_row (q := 179) (offset := 997)
      (candidate := 29819592777931214269172453467810429868925511217482600306406141434159087) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_452
  · exact Fortunate50.witness_of_row (q := 181) (offset := 479)
      (candidate := 5397346292805549782720214077673687806275517530364350655459511599582614769) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_453
  · exact Fortunate50.witness_of_row (q := 191) (offset := 1193)
      (candidate := 1030893141925860008499560888835674370998623848299590975192766715520279330583) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_454
  · exact Fortunate50.witness_of_row (q := 193) (offset := 1447)
      (candidate := 198962376391690981640415251545285153602734402721821058212203976095413910573717) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_455
  · exact Fortunate50.witness_of_row (q := 197) (offset := 1187)
      (candidate := 39195588149163123383161804554421175259738677336198748467804183290796540382738377) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_456
  · exact Fortunate50.witness_of_row (q := 199) (offset := 1361)
      (candidate := 7799922041683461553249199106329813876687996789903550945093032474868511536164702171) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_457
  · exact Fortunate50.witness_of_row (q := 211) (offset := 947)
      (candidate := 1645783550795210387735581011435590727981167322669649249414629852197255934130751871857) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_458
  · exact Fortunate50.witness_of_row (q := 223) (offset := 313)
      (candidate := 367009731827331916465034565550136732339800312955331782619462457039988073311157667213243) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_459
  · exact Fortunate50.witness_of_row (q := 227) (offset := 977)
      (candidate := 83311209124804345037562846379881038241134671040860314654617977748077292641632790457336087) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_460
  · exact Fortunate50.witness_of_row (q := 229) (offset := 971)
      (candidate := 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729741161) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      PandigitalPrime.prime_461
