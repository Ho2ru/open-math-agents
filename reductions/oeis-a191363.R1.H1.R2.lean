import OMAReductions.R_oeis_a191363_R1
import Mathlib

/-!
# Small prime supports for A191363

An odd integer of deficiency two that is neither 1 nor a prime power
must have at least four distinct prime divisors. The limiting
abundancy products exclude every two-prime support and reduce
three-prime support to three fixed triples and a direct check at 255.
For each remaining triple, exact bounds on the prime-power abundancies
and coprimality with the divisor sum exclude all exponents.

The two hypotheses retain the four-or-more-prime cases, divided by
whether 3 belongs to the prime support.
-/

-- Credit: @Ho2ru

open ArithmeticFunction
open scoped BigOperators

namespace OMA.R_oeis_a191363_R1_H1_R2

private theorem geom_formula (p e : ℕ) (hp : 2 ≤ p) :
    ((∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) = (p : ℚ) / ((p : ℚ) - 1) - 1 / (((p : ℚ) - 1) * (p : ℚ) ^ e) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := by linarith
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  change (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e = _
  have h := geom_sum_mul (p : ℚ) (e + 1)
  rw [pow_succ] at h
  field_simp [hp1.ne', hp0.ne']
  linear_combination h

private theorem geom_nonneg (p e : ℕ) : 0 ≤ ((∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) := by positivity

private theorem geom_mono {p a b : ℕ} (hp : 2 ≤ p) (hab : a ≤ b) :
    ((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i) / (p : ℚ) ^ a) ≤ ((∑ i ∈ Finset.range (b + 1), (p : ℚ) ^ i) / (p : ℚ) ^ b) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (1 : ℚ) ≤ p := by linarith
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  rw [geom_formula p a hp, geom_formula p b hp]
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le (by positivity) <|
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp0 hab) hp1.le

private theorem geom_cap {p q e : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    ((∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
  have hp := hq.trans hqp
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hqp' : (q : ℚ) ≤ p := by exact_mod_cast hqp
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  rw [geom_formula p e hp]
  calc
    _ ≤ (p : ℚ) / ((p : ℚ) - 1) := sub_le_self _ (by positivity)
    _ ≤ (q : ℚ) / ((q : ℚ) - 1) := (div_le_div_iff₀ hp1 hq1).2 (by linarith)

private theorem quotient_product_three {A B C X Y Z : ℚ} :
    (A * B * C) / (X * Y * Z) = A / X * (B / Y) * (C / Z) := by
  simp only [div_mul_div_comm]

private theorem quotient_product_two {A B X Y : ℚ} :
    (A * B) / (X * Y) = A / X * (B / Y) := by
  simp only [div_mul_div_comm]

private theorem sigma_product_two {n p q : ℕ} (hn : n ≠ 0) (hpq : p ≠ q)
    (hset : n.primeFactors = {p, q}) :
    (sigma 1 n : ℚ) / n = ((∑ i ∈ Finset.range ((n.factorization p) + 1), (p : ℚ) ^ i) / (p : ℚ) ^ (n.factorization p)) * ((∑ i ∈ Finset.range ((n.factorization q) + 1), (q : ℚ) ^ i) / (q : ℚ) ^ (n.factorization q)) := by
  have hDen := Nat.prod_primeFactors_pow_factorization hn
  have hNum := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn
  simp [hset, hpq] at hDen hNum
  conv_lhs =>
    rhs
    rw [hDen]
  rw [hNum]
  push_cast
  exact quotient_product_two

private theorem sigma_product_three {n p q r : ℕ} (hn : n ≠ 0)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hset : n.primeFactors = {p, q, r}) :
    (sigma 1 n : ℚ) / n =
      ((∑ i ∈ Finset.range ((n.factorization p) + 1), (p : ℚ) ^ i) / (p : ℚ) ^ (n.factorization p)) * ((∑ i ∈ Finset.range ((n.factorization q) + 1), (q : ℚ) ^ i) / (q : ℚ) ^ (n.factorization q)) * ((∑ i ∈ Finset.range ((n.factorization r) + 1), (r : ℚ) ^ i) / (r : ℚ) ^ (n.factorization r)) := by
  have hDen := Nat.prod_primeFactors_pow_factorization hn
  have hNum := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn
  simp [hset, hpq, hpr, hqr] at hDen hNum
  conv_lhs =>
    rhs
    rw [hDen]
  rw [hNum]
  push_cast
  simpa only [mul_assoc] using (quotient_product_three (A := (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i))
    (B := (∑ i ∈ Finset.range (n.factorization q + 1), (q : ℚ) ^ i))
    (C := (∑ i ∈ Finset.range (n.factorization r + 1), (r : ℚ) ^ i))
    (X := (p : ℚ) ^ n.factorization p) (Y := (q : ℚ) ^ n.factorization q)
    (Z := (r : ℚ) ^ n.factorization r))

private theorem sigma_plus_two_ratio {n : ℕ} (hn : 0 < n) (heq : sigma 1 n + 2 = 2 * n) :
    (sigma 1 n : ℚ) / n + 2 / n = 2 := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have h : (sigma 1 n : ℚ) + 2 = 2 * n := by exact_mod_cast heq
  rw [← add_div, h]
  exact mul_div_cancel_right₀ 2 hn'.ne'

private theorem two_div_le_of_le {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    (2 : ℚ) / n ≤ 2 / d := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hn' : (d : ℚ) ≤ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left (by norm_num) hd' hn'

/-- A prime divisor of an odd number of deficiency two divides no factor
of its divisor sum. -/
private theorem prime_not_dvd_sigma_factor {n p m : ℕ} (hn : Odd n)
    (hdef : sigma 1 n + 2 = 2 * n) (hp : p.Prime) (hpn : p ∣ n)
    (hfactor : sigma 1 m ∣ sigma 1 n) : ¬ p ∣ sigma 1 m := by
  intro h
  have hSigma : p ∣ sigma 1 n := h.trans hfactor
  have hTotal : p ∣ sigma 1 n + 2 := by
    rw [hdef]
    exact dvd_mul_of_dvd_right hpn 2
  have hTwo : p ∣ 2 := (Nat.dvd_add_iff_right hSigma).mpr hTotal
  have hpEq : p = 2 := (Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hTwo
  subst p
  exact hn.not_two_dvd_nat hpn

/-- The terms in the divisor sum pair off modulo three for an odd exponent. -/
private theorem three_dvd_sigma_of_odd_exponent {q e : ℕ} (hq : q.Prime)
    (hmod : q % 3 = 2) (he : Odd e) : 3 ∣ sigma 1 (q ^ e) := by
  have hqCast : (q : ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod q 3, hmod]
    decide
  have sumEven (j : ℕ) :
      (∑ i ∈ Finset.range (2 * j), (q : ZMod 3) ^ i) = 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]
        simp [hqCast]
  obtain ⟨j, hj⟩ := he
  have hLen : e + 1 = 2 * (j + 1) := by omega
  apply (ZMod.natCast_eq_zero_iff _ 3).mp
  rw [sigma_one_apply_prime_pow hq, Nat.cast_sum, hLen]
  simpa only [Nat.cast_pow] using sumEven (j + 1)

private theorem five_dvd_sigma_three_cube : 5 ∣ sigma 1 ((3 : ℕ) ^ 3) := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

private theorem prime_factor_odd {n p : ℕ} (hn : Odd n) (hp : p.Prime) (hpn : p ∣ n) :
    p % 2 = 1 := hp.eq_two_or_odd.resolve_left fun h =>
  hn.not_two_dvd_nat (by simpa [h] using hpn)

private theorem base_le_pow {p e : ℕ} (hp : 0 < p) (he : 0 < e) : p ≤ p ^ e := by
  simpa only [pow_one] using Nat.pow_le_pow_right hp he

private theorem mul_three_mono {a b c x y z : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : a ≤ x) (hy : b ≤ y) (hz : c ≤ z) : a * b * c ≤ x * y * z :=
  mul_le_mul (mul_le_mul hx hy hb (ha.trans hx)) hz hc
    (mul_nonneg (ha.trans hx) (hb.trans hy))

private theorem bound_three_primes {n p q r a b c x y z : ℕ}
    (he : n = p ^ a * q ^ b * r ^ c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hp : x ≤ p) (hq : y ≤ q) (hr : z ≤ r)
    (hs : ((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i) / (p : ℚ) ^ a) * ((∑ i ∈ Finset.range (b + 1), (q : ℚ) ^ i) / (q : ℚ) ^ b) * ((∑ i ∈ Finset.range (c + 1), (r : ℚ) ^ i) / (r : ℚ) ^ c) + 2 / (n : ℚ) = 2) :
    2 ≤ (x : ℚ) / ((x : ℚ) - 1) * ((y : ℚ) / ((y : ℚ) - 1)) *
      ((z : ℚ) / ((z : ℚ) - 1)) + 2 / ((x * y * z : ℕ) : ℚ) := by
  have hcap := mul_three_mono (geom_nonneg p a) (geom_nonneg q b) (geom_nonneg r c)
    (geom_cap hx hp) (geom_cap hy hq) (geom_cap hz hr)
  have hsize : x * y * z ≤ n := calc
    _ ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (base_le_pow (by omega) ha)
      (base_le_pow (by omega) hb)) (base_le_pow (by omega) hc)
    _ = _ := he.symm
  have hpos : 0 < x * y * z := by positivity
  have hdiv := two_div_le_of_le hpos hsize
  linarith only [hs, hcap, hdiv]

private theorem no_two_prime_factors {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hcount : n.primeFactors.card = 2) : sigma 1 n + 2 ≠ 2 * n := by
  intro he
  obtain ⟨p, q, hlist⟩ := List.length_eq_two.mp
    (by simpa only [Finset.length_sort] using hcount : n.primeFactors.sort.length = 2)
  have hsorted : List.Pairwise (· < ·) [p, q] := by
    rw [← hlist]
    exact n.primeFactors.sortedLT_sort.pairwise
  have hpq : p < q := (List.pairwise_cons.mp hsorted).1 q (by simp)
  have hset : n.primeFactors = {p, q} := by
    have hs := n.primeFactors.sort_toFinset (· ≤ ·)
    rw [hlist] at hs
    simpa using hs.symm
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp (show p ∈ n.primeFactors by simp [hset])
  obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp (show q ∈ n.primeFactors by simp [hset])
  have hp3 : 3 ≤ p := by have := hp.two_le; have := prime_factor_odd hodd hp hpd; omega
  have hq5 : 5 ≤ q := by have := prime_factor_odd hodd hq hqd; omega
  have hn0 := hn.ne'
  have hpa := hp.factorization_pos_of_dvd hn0 hpd
  have hqb := hq.factorization_pos_of_dvd hn0 hqd
  have hnp := Nat.prod_primeFactors_pow_factorization hn0
  simp [hset, hpq.ne] at hnp
  have bound := mul_le_mul (geom_cap (e := n.factorization p) (q := 3) (by decide) hp3)
    (geom_cap (e := n.factorization q) (q := 5) (by decide) hq5)
    (geom_nonneg q _) (by norm_num)
  norm_num at bound
  have ratio := sigma_plus_two_ratio hn he
  rw [sigma_product_two hn0 hpq.ne hset] at ratio
  have hn16 : n ≤ 16 := by
    by_contra! hf
    have hd := two_div_le_of_le (d := 17) (by decide) hf
    norm_num at hd
    linarith only [hd, ratio, bound]
  have hn15 : 15 ≤ n := calc
    15 = 3 * 5 := rfl
    _ ≤ p * q := Nat.mul_le_mul hp3 hq5
    _ ≤ _ := Nat.mul_le_mul (base_le_pow hp.pos hpa) (base_le_pow hq.pos hqb)
    _ = _ := hnp.symm
  have hnOdd := Nat.odd_iff.mp hodd
  have hnEq : n = 15 := by omega
  subst n
  exact (by decide +kernel : sigma 1 15 + 2 ≠ 2 * 15) he

private theorem exact_prime_power_sigma_dvd {n p : ℕ} (hn : n ≠ 0)
    (hp : p ∈ n.primeFactors) : sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
    sigma_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact Finset.dvd_prod_of_mem _ hp

private theorem three_exponents_min {n p q r a b c : ℕ} (hn : n = p ^ a * q ^ b * r ^ c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    p * q * r ≤ n := by
  rw [hn]
  exact Nat.mul_le_mul (Nat.mul_le_mul (base_le_pow hp ha) (base_le_pow hq hb))
    (base_le_pow hr hc)

private theorem upper_box {n d p q r a b c : ℕ} {x y z : ℚ}
    (he : ((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i) / (p : ℚ) ^ a) * ((∑ i ∈ Finset.range (b + 1), (q : ℚ) ^ i) / (q : ℚ) ^ b) * ((∑ i ∈ Finset.range (c + 1), (r : ℚ) ^ i) / (r : ℚ) ^ c) + 2 / (n : ℚ) = 2)
    (hd : 0 < d) (hn : d ≤ n)
    (hx : ((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i) / (p : ℚ) ^ a) ≤ x) (hy : ((∑ i ∈ Finset.range (b + 1), (q : ℚ) ^ i) / (q : ℚ) ^ b) ≤ y) (hz : ((∑ i ∈ Finset.range (c + 1), (r : ℚ) ^ i) / (r : ℚ) ^ c) ≤ z)
    (hc : x * y * z + 2 / (d : ℚ) < 2) : False := by
  have hcap := mul_three_mono (geom_nonneg p a) (geom_nonneg q b) (geom_nonneg r c) hx hy hz
  have hdiv := two_div_le_of_le hd hn
  linarith only [hc, he, hcap, hdiv]

private theorem lower_box {n p q r a b c : ℕ} {x y z : ℚ}
    (he : ((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i) / (p : ℚ) ^ a) * ((∑ i ∈ Finset.range (b + 1), (q : ℚ) ^ i) / (q : ℚ) ^ b) * ((∑ i ∈ Finset.range (c + 1), (r : ℚ) ^ i) / (r : ℚ) ^ c) + 2 / (n : ℚ) = 2)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hx : x ≤ ((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i) / (p : ℚ) ^ a)) (hy : y ≤ ((∑ i ∈ Finset.range (b + 1), (q : ℚ) ^ i) / (q : ℚ) ^ b)) (hz : z ≤ ((∑ i ∈ Finset.range (c + 1), (r : ℚ) ^ i) / (r : ℚ) ^ c))
    (hc : 2 < x * y * z) : False := by
  have hfloor := mul_three_mono hx0 hy0 hz0 hx hy hz
  have hdiv : (0 : ℚ) ≤ 2 / n := by positivity
  linarith only [hc, he, hfloor, hdiv]

private theorem no_three_prime_factors {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hcount : n.primeFactors.card = 3) : sigma 1 n + 2 ≠ 2 * n := by
  intro he
  obtain ⟨p, q, r, hlist⟩ := List.length_eq_three.mp
    (by simpa only [Finset.length_sort] using hcount : n.primeFactors.sort.length = 3)
  have hsorted : List.Pairwise (· < ·) [p, q, r] := by
    rw [← hlist]
    exact n.primeFactors.sortedLT_sort.pairwise
  have hpq : p < q := (List.pairwise_cons.mp hsorted).1 q (by simp)
  have hqr : q < r := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 r (by simp)
  have hpr := hpq.trans hqr
  have hset : n.primeFactors = {p, q, r} := by
    have hs := n.primeFactors.sort_toFinset (· ≤ ·)
    rw [hlist] at hs
    simpa using hs.symm
  have hpm : p ∈ n.primeFactors := by simp [hset]
  have hqm : q ∈ n.primeFactors := by simp [hset]
  have hrm : r ∈ n.primeFactors := by simp [hset]
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hpm
  obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hqm
  obtain ⟨hr, hrd, _⟩ := Nat.mem_primeFactors.mp hrm
  let a := n.factorization p
  let b := n.factorization q
  let c := n.factorization r
  have ha : 0 < a := hp.factorization_pos_of_dvd hn.ne' hpd
  have hb : 0 < b := hq.factorization_pos_of_dvd hn.ne' hqd
  have hc : 0 < c := hr.factorization_pos_of_dvd hn.ne' hrd
  have hnp : n = p ^ a * q ^ b * r ^ c := by
    simpa [hset, hpq.ne, hpr.ne, hqr.ne, mul_assoc, a, b, c] using
      Nat.prod_primeFactors_pow_factorization hn.ne'
  have ratio : ((∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i) / (p : ℚ) ^ a) * ((∑ i ∈ Finset.range (b + 1), (q : ℚ) ^ i) / (q : ℚ) ^ b) * ((∑ i ∈ Finset.range (c + 1), (r : ℚ) ^ i) / (r : ℚ) ^ c) + 2 / (n : ℚ) = 2 := by
    rw [← sigma_product_three hn.ne' hpq.ne hpr.ne hqr.ne hset]
    exact sigma_plus_two_ratio hn he
  have hpo := prime_factor_odd hodd hp hpd
  have hqo := prime_factor_odd hodd hq hqd
  have hro := prime_factor_odd hodd hr hrd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq5 : 5 ≤ q := by omega
  have hr7 : 7 ≤ r := by omega
  have hrNot9 : r ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hr)
  have hr11 (hq7 : 7 ≤ q) : 11 ≤ r := by omega
  have hpEq : p = 3 := by
    by_contra hpNe
    have hp5 : 5 ≤ p := by omega
    have hq7 : 7 ≤ q := by omega
    have escape := bound_three_primes hnp ha hb hc (x := 5) (y := 7) (z := 11)
      (by decide) (by decide) (by decide) hp5 hq7 (hr11 hq7) ratio
    norm_num at escape
  have hqEq : q = 5 := by
    by_contra hqNe
    have hq7 : 7 ≤ q := by omega
    have escape := bound_three_primes hnp ha hb hc (x := 3) (y := 7) (z := 11)
      (by decide) (by decide) (by decide) hp3 hq7 (hr11 hq7) ratio
    norm_num at escape
  subst p
  subst q
  have hr17 : r < 17 := by
    by_contra! hlarge
    have hcap := mul_three_mono (geom_nonneg 3 a) (geom_nonneg 5 b) (geom_nonneg r c)
      (geom_cap (q := 3) (by decide) (by decide))
      (geom_cap (q := 5) (by decide) (by decide))
      (geom_cap (q := 17) (by decide) hlarge)
    norm_num at hcap
    have hn256 : n ≤ 256 := by
      by_contra! hbig
      have hd := two_div_le_of_le (d := 257) (by decide) hbig
      norm_num at hd
      linarith only [ratio, hcap, hd]
    have hsize := three_exponents_min hnp (by decide) (by decide) hr.pos ha hb hc
    have hmin : 255 ≤ n := by omega
    have hnOdd := Nat.odd_iff.mp hodd
    have hnEq : n = 255 := by omega
    exact (by decide +kernel : sigma 1 255 + 2 ≠ 2 * 255) (hnEq ▸ he)
  have hrc : r = 7 ∨ r = 11 ∨ r = 13 := by
    interval_cases r <;> (try norm_num at hr) <;> norm_num
  have hbEven : ¬ Odd b := fun hbo =>
    prime_not_dvd_sigma_factor hodd he (by decide : (3 : ℕ).Prime) hpd
      (exact_prime_power_sigma_dvd hn.ne' hqm)
      (three_dvd_sigma_of_odd_exponent hq (by decide) hbo)
  have hb2 : 2 ≤ b := by
    by_contra! hf
    have hbOne : b = 1 := by omega
    exact hbEven (by simp [hbOne])
  have hsize := three_exponents_min hnp (by decide) (by decide) hr.pos ha hb hc
  rcases hrc with rfl | rfl | rfl
  · by_cases ha1 : a ≤ 1
    · exact upper_box ratio (d := 105) (by decide) hsize
        (geom_mono (by decide) ha1) (geom_cap (q := 5) (by decide) (by decide))
        (geom_cap (q := 7) (by decide) (by decide)) (by norm_num [Finset.sum_range_succ])
    · exact lower_box ratio (geom_nonneg 3 2) (geom_nonneg 5 2) (geom_nonneg 7 1)
        (geom_mono (by decide) (show 2 ≤ a by omega)) (geom_mono (by decide) hb2)
        (geom_mono (by decide) hc) (by norm_num [Finset.sum_range_succ])
  · have hcEven : ¬ Odd c := fun hco =>
      prime_not_dvd_sigma_factor hodd he (by decide : (3 : ℕ).Prime) hpd
        (exact_prime_power_sigma_dvd hn.ne' hrm)
        (three_dvd_sigma_of_odd_exponent hr (by decide) hco)
    have hc2 : 2 ≤ c := by
      by_contra! hf
      have hcOne : c = 1 := by omega
      exact hcEven (by simp [hcOne])
    by_cases ha2 : a ≤ 2
    · exact upper_box ratio (d := 165) (by decide) hsize
        (geom_mono (by decide) ha2) (geom_cap (q := 5) (by decide) (by decide))
        (geom_cap (q := 11) (by decide) (by decide)) (by norm_num [Finset.sum_range_succ])
    · exact lower_box ratio (geom_nonneg 3 3) (geom_nonneg 5 2) (geom_nonneg 11 2)
        (geom_mono (by decide) (show 3 ≤ a by omega)) (geom_mono (by decide) hb2)
        (geom_mono (by decide) hc2) (by norm_num [Finset.sum_range_succ])
  · by_cases ha2 : a ≤ 2
    · exact upper_box ratio (d := 195) (by decide) hsize
        (geom_mono (by decide) ha2) (geom_cap (q := 5) (by decide) (by decide))
        (geom_cap (q := 13) (by decide) (by decide)) (by norm_num [Finset.sum_range_succ])
    by_cases ha3 : a = 3
    · have hbad : 5 ∣ sigma 1 (3 ^ a) := ha3.symm ▸ five_dvd_sigma_three_cube
      exact prime_not_dvd_sigma_factor hodd he (by decide : (5 : ℕ).Prime) hqd
        (exact_prime_power_sigma_dvd hn.ne' hpm) hbad
    by_cases ha5 : 5 ≤ a
    · exact lower_box ratio (geom_nonneg 3 5) (geom_nonneg 5 2) (geom_nonneg 13 1)
        (geom_mono (by decide) ha5) (geom_mono (by decide) hb2)
        (geom_mono (by decide) hc) (by norm_num [Finset.sum_range_succ])
    have ha4 : a = 4 := by omega
    by_cases hb3 : 3 ≤ b
    · exact lower_box ratio (geom_nonneg 3 4) (geom_nonneg 5 3) (geom_nonneg 13 1)
        (geom_mono (by decide) ha4.ge) (geom_mono (by decide) hb3)
        (geom_mono (by decide) hc) (by norm_num [Finset.sum_range_succ])
    by_cases hc2 : 2 ≤ c
    · exact lower_box ratio (geom_nonneg 3 4) (geom_nonneg 5 2) (geom_nonneg 13 2)
        (geom_mono (by decide) ha4.ge) (geom_mono (by decide) hb2)
        (geom_mono (by decide) hc2) (by norm_num [Finset.sum_range_succ])
    have hb' : b = 2 := by omega
    have hc' : c = 1 := by omega
    have hn' : n = 26325 := by simpa [ha4, hb', hc'] using hnp
    simp only [ha4, hb', hc', hn'] at ratio
    norm_num [Finset.sum_range_succ] at ratio

/-- The remaining supports that contain the prime 3. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 4 ≤ n.primeFactors.card → 3 ∣ n → sigma 1 n + 2 ≠ 2 * n

/-- The remaining supports that omit the prime 3. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 4 ≤ n.primeFactors.card → ¬ 3 ∣ n → sigma 1 n + 2 ≠ 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1.H1 := by
  intro h1 h2 n hn ho hnonpower
  have hn0 : 0 < n := by omega
  have hnp : ¬ IsPrimePow n := by
    intro h
    obtain ⟨p, e, hp, he, hpe⟩ := (isPrimePow_nat_iff n).mp h
    exact hnonpower ⟨p, e, hp, he, hpe.symm⟩
  have hcard : 1 < n.primeFactors.card := Finset.one_lt_card_iff_nontrivial.mpr
    ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp hnp)
  by_cases htwo : n.primeFactors.card = 2
  · exact no_two_prime_factors hn0 ho htwo
  by_cases hthree : n.primeFactors.card = 3
  · exact no_three_prime_factors hn0 ho hthree
  have hfour : 4 ≤ n.primeFactors.card := by omega
  by_cases h3 : 3 ∣ n
  · exact h1 n ho hfour h3
  · exact h2 n ho hfour h3

end OMA.R_oeis_a191363_R1_H1_R2
