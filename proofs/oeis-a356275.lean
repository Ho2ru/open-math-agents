import OMAStatements.S_oeis_a356275

-- OEIS A356275, Markus Sigg (2022). Statement by Sudharsan Rajendiran.
-- Credit: @Ho2ru
-- Source: https://oeis.org/A356275
--
-- Earlier work used here:
-- Credit: @Mapika, PR 70314. The cross-divisibilities and the necessary
-- valuation inequalities are included below from that reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/70314
-- Credit: @YizhiJiao, PR 171080, for the least-exponent argument and
-- complementary factor congruences, adapted below at a lower threshold.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/171080
-- Related notes on this problem include @sarrazola 470386 and
-- @perturbedmuffin 529165 on valuation conditions, @i-kacba 667465
-- on bounded searches and @vavo 1944279 on prime-power obstructions.
--
-- Sort the denominators as a < b. For the least d with b dividing
-- (3a+1)^d, we have a^(d-1) dividing 3b+1.
--
-- For a >= 256 and d >= 11 take adjacent Pade approximants P/Q
-- to (1+X)^d. On substituting X=3a, both linear forms
-- 3P + ((3a+1)^d/b)Q are multiples of a^(d-1) smaller than this
-- modulus in absolute value. Their determinant is a nonzero monomial.
-- Lower powers are treated by congruences and one positive form.
--
-- For a <= 256 the first main step is a uniform d < 2^600 bound.
-- A pigeonhole argument supplies a small nonzero auxiliary polynomial
-- with many vanishing moments. A finite interpolation argument at
-- clusters of integer nodes doubles the interval of exact vanishing,
-- eventually contradicting Vandermonde invertibility.
--
-- The second step uses explicit modular certificates, exploiting that
-- 3a+1 has at most three prime factors. The kernel checks the validity
-- and complete coverage of the rows as well as the short final searches.
-- The first two arguments are described in notes 2770249 and 2770631.

section

/- The following results up to 'end Sigg' are taken from @Mapika's proof of
the first reduction for this problem (PR #70314). Only lemmas used below
and their dependencies are included. -/
namespace Sigg

/-- Integrality at fixed exponents is exactly the two cross-divisibilities. -/
theorem cross (a b m k : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∃ z : ℤ, ((3 : ℚ) + 1 / a)^m * (3 + 1 / b)^k = z) ↔ a^m ∣ (3*b+1)^k ∧ b^k ∣ (3*a+1)^m := by
  have ea : (3:ℚ)+1/a = ((3*a+1:ℕ):ℚ)/a := by
    push_cast
    field_simp
  have eb : (3:ℚ)+1/b = ((3*b+1:ℕ):ℚ)/b := by
    push_cast
    field_simp
  have da : (a:ℚ)^m ≠ 0 := by positivity
  have db : (b:ℚ)^k ≠ 0 := by positivity
  rw [ea,eb,div_pow,div_pow,div_mul_div_comm]
  constructor
  · rintro ⟨z,h⟩
    have e := (div_eq_iff (mul_ne_zero da db)).mp h
    have hdiv : (a^m*b^k:ℕ) ∣ (3*a+1)^m*(3*b+1)^k := by
      apply Int.natCast_dvd_natCast.mp
      refine ⟨z, ?_⟩
      exact_mod_cast (by simpa only [mul_comm] using e :
        (((3*a+1:ℕ):ℚ)^m * ((3*b+1:ℕ):ℚ)^k) = ((a:ℚ)^m*(b:ℚ)^k)*z)
    have ca := Nat.Coprime.pow m m ((Nat.coprime_mul_right_add_right a 1 3).mpr (by simp))
    have cb := Nat.Coprime.pow k k ((Nat.coprime_mul_right_add_right b 1 3).mpr (by simp))
    exact ⟨ca.dvd_of_dvd_mul_left ((dvd_mul_right (a^m) (b^k)).trans hdiv),
      cb.dvd_of_dvd_mul_right ((dvd_mul_left (b^k) (a^m)).trans hdiv)⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨(x*y:ℕ), (div_eq_iff (mul_ne_zero da db)).mpr ?_⟩
    exact_mod_cast (show (3*a+1)^m*(3*b+1)^k = x*y*(a^m*b^k) by rw [hx,hy]; ring)

theorem valDvd (a u b v : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a^u ∣ b^v ↔ ∀ p, u*a.factorization p ≤ v*b.factorization p := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.factorization_pow,Nat.factorization_pow]
  rfl

theorem necessary {a b m k : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (h : (∃ z : ℤ, ((3 : ℚ) + 1 / a)^m * (3 + 1 / b)^k = z)) : (∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q) := by
  obtain ⟨h₁,h₂⟩ := (cross a b m k ha hb).mp h
  intro p q
  have h₃ := (valDvd a m (3*b+1) k ha (by omega)).mp h₁ p
  have h₄ := (valDvd b k (3*a+1) m hb (by omega)).mp h₂ q
  apply Nat.le_of_mul_le_mul_right (c:=m*k) _ (Nat.mul_pos hm hk)
  convert Nat.mul_le_mul h₃ h₄ using 1 <;> ring


end Sigg

end

section

/-! Padé polynomials for the power (1 + X)^D. -/
namespace SiggPade
open Polynomial Finset
noncomputable section

def cp (D r t j : ℕ) : ℤ :=
  ((r+t-j).choose t : ℤ) * ((D+t).choose j : ℤ)

def cq (D r t j : ℕ) : ℤ :=
  (-1 : ℤ)^j * ((r+t-j).choose r : ℤ) * ((D-r+j-1).choose j : ℤ)

def P (D r t : ℕ) : ℤ[X] :=
  ∑ j ∈ range (r+1), C (cp D r t j) * X^j

def Q (D r t : ℕ) : ℤ[X] :=
  ∑ j ∈ range (t+1), C (cq D r t j) * X^j

theorem coeffSum (f : ℕ → ℤ) (n i : ℕ) :
    (∑ j ∈ range (n+1), C (f j) * X^j).coeff i = if i ≤ n then f i else 0 := by
  rw [finsetSum_coeff]
  simp

theorem coeffP (D r t i : ℕ) :
    (P D r t).coeff i = if i ≤ r then cp D r t i else 0 :=
  coeffSum _ _ _

theorem coeffQ (D r t i : ℕ) :
    (Q D r t).coeff i = if i ≤ t then cq D r t i else 0 :=
  coeffSum _ _ _

end
end SiggPade

end

section

/-! The determinant of adjacent Padé approximants is a nonzero monomial.
At each nonzero x at least one linear form is nonzero. -/
namespace SiggPade
open Polynomial Finset
noncomputable section
variable {D r t a s : ℕ}

lemma cP (hr : r < D) : (P D r t).coeff r ≠ 0 := by
  rw [coeffP,if_pos le_rfl]
  have h : 0 < (D+t).choose r := Nat.choose_pos (by omega)
  simp [cp,h.ne']

lemma cQ (hr : r < D) : (Q D r t).coeff t ≠ 0 := by
  rw [coeffQ,if_pos le_rfl]
  have h : 0 < (D-r+t-1).choose t := Nat.choose_pos (by omega)
  simp [cq,h.ne']

lemma dp (hr : r < D) : (P D r t).natDegree = r := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (cP hr)
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [coeffP,if_neg hi.not_ge]

lemma dq (hr : r < D) : (Q D r t).natDegree = t := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (cQ hr)
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [coeffQ,if_neg hi.not_ge]

def cross (D r t : ℕ) : ℤ[X] :=
  P D (r+1) t * Q D r (t+1) - P D r (t+1) * Q D (r+1) t

lemma cross_deg (hr : r+1 < D) : (cross D r t).natDegree = r+t+2 := by
  have h : r < D := by omega
  have hp : P D (r+1) t ≠ 0 := fun hz => cP hr (t := t) (by simp [hz])
  have hq : Q D r (t+1) ≠ 0 := fun hz => cQ h (t := t+1) (by simp [hz])
  have hi : (P D (r+1) t * Q D r (t+1)).natDegree = r+t+2 := by
    rw [natDegree_mul hp hq, dp hr, dq h]
    omega
  have hlo := natDegree_mul_le (p := P D r (t+1)) (q := Q D (r+1) t)
  rw [dp h,dq hr] at hlo
  unfold cross
  exact (natDegree_sub_eq_left_of_natDegree_lt (by omega :
    (P D r (t+1) * Q D (r+1) t).natDegree <
      (P D (r+1) t * Q D r (t+1)).natDegree)).trans hi

lemma monom_eval_ne {g : ℤ[X]} {x : ℤ} (hx : x ≠ 0) (hs : 0 < s)
    (hg : g.natDegree = s) (hd : (X : ℤ[X])^s ∣ g) : g.eval x ≠ 0 := by
  obtain ⟨h,rfl⟩ := hd
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hg
    omega
  rw [natDegree_mul (pow_ne_zero s X_ne_zero) hh,natDegree_X_pow] at hg
  have he := eq_C_of_natDegree_eq_zero (show h.natDegree = 0 by omega)
  have h₀ : h.coeff 0 ≠ 0 := fun hz => hh (by rw [he,hz,map_zero])
  rw [eval_mul,eval_pow,eval_X,he,eval_C]
  exact mul_ne_zero (pow_ne_zero _ hx) h₀

def approx (D r t : ℕ) : Prop :=
    (X : ℤ[X])^(r+t+1) ∣ (1+X)^D * Q D r t - P D r t

lemma cross_dvd (h₁ : approx D r (t+1)) (h₂ : approx D (r+1) t) :
    (X : ℤ[X])^(r+t+2) ∣ cross D r t := by
  unfold approx at h₁ h₂
  rw [show r+(t+1)+1 = r+t+2 by omega] at h₁
  rw [show r+1+t+1 = r+t+2 by omega] at h₂
  have e : cross D r t =
      ((1+X)^D * Q D r (t+1) - P D r (t+1)) * Q D (r+1) t -
      ((1+X)^D * Q D (r+1) t - P D (r+1) t) * Q D r (t+1) := by
    unfold cross
    ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)

def form (D r t a u : ℕ) : ℤ :=
  3 * (P D r t).eval (3*(a:ℤ)) + (u : ℤ) * (Q D r t).eval (3*(a:ℤ))

lemma one_ne (ha : 1 ≤ a) (hr : r+1 < D) (h₁ : approx D r (t+1)) (h₂ : approx D (r+1) t)
    (u : ℕ) : form D r (t+1) a u ≠ 0 ∨ form D (r+1) t a u ≠ 0 := by
  have h := monom_eval_ne (x := 3*(a:ℤ)) (by positivity) (by omega : 0 < r+t+2)
    (cross_deg hr) (cross_dvd h₁ h₂)
  rw [cross,eval_sub,eval_mul,eval_mul] at h
  by_contra! he
  obtain ⟨h₃,h₄⟩ := he
  unfold form at h₃ h₄
  apply h
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  linear_combination (Q D r (t+1)).eval (3*(a:ℤ)) * h₄ -
    (Q D (r+1) t).eval (3*(a:ℤ)) * h₃

lemma form_dvd {u : ℕ} (h : approx D r t) (hs : s = r+t+1)
    (hc : a^s ∣ 3*(3*a+1)^D+u) : (a:ℤ)^s ∣ form D r t a u := by
  subst s
  unfold approx at h
  have h₁ : (a:ℤ)^(r+t+1) ∣ 3*(3*(a:ℤ)+1)^D+(u:ℤ) := by exact_mod_cast hc
  have h₂ := eval_dvd (x := 3*(a:ℤ)) h
  rw [eval_sub,eval_mul,eval_pow,eval_pow,eval_add,eval_one,eval_X,add_comm (1 : ℤ)] at h₂
  have h₃ := (pow_dvd_pow_of_dvd (dvd_mul_left (a:ℤ) 3) (r+t+1)).trans h₂
  have he : form D r t a u =
      (3*(3*(a:ℤ)+1)^D+(u:ℤ)) * (Q D r t).eval (3*(a:ℤ)) -
      3 * ((3*(a:ℤ)+1)^D * (Q D r t).eval (3*(a:ℤ)) - (P D r t).eval (3*(a:ℤ))) := by
    unfold form
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₃ _)

end
end SiggPade

end

section

namespace SiggPade
open Polynomial Finset

private lemma chooseShort (N m : ℕ) :
    (∑ j ∈ range (m+1), (N.choose j : ℤ)) ≤ 2 ^ N := by
  have hs : (∑ j ∈ range (N+1), (N.choose j : ℤ)) = 2 ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  rw [← hs]
  rcases le_total m N with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
      (fun _ _ _ => by positivity)
  · refine le_of_eq (sum_subset (range_mono (Nat.succ_le_succ h)) ?_).symm
    intro j _ hj
    simp only [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (show N < j by omega),Nat.cast_zero]

private lemma chooseWeight {m l j : ℕ} (hj : j ≤ m) {A x : ℤ} (hA : 1 ≤ A)
    (h : A+1 ≤ x) :
    A^l * ((m+l-j).choose l : ℤ) * x^j ≤ (A+1)^l * x^m := by
  have ha : 0 ≤ A := by omega
  have hx : 0 ≤ x := by omega
  have hb : A^l * ((m+l-j).choose l : ℤ) ≤ (A+1)^(m+l-j) := by
    rw [add_pow]
    have hmem : l ∈ range (m+l-j+1) := mem_range.mpr (by omega)
    simpa only [one_pow,mul_one] using
      single_le_sum (f := fun i => A^i * (1 : ℤ)^(m+l-j-i) * ((m+l-j).choose i : ℤ))
        (fun i _ => by positivity) hmem
  calc
    _ ≤ (A+1)^(m+l-j) * x^j := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (A+1)^l * ((A+1)^(m-j) * x^j) := by
      rw [show m+l-j = l+(m-j) by omega,pow_add,mul_assoc]
    _ ≤ (A+1)^l * (x^(m-j) * x^j) := by
      gcongr
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hj]

private lemma scaleAux (m l N : ℕ) (c : ℕ → ℤ) {A x : ℤ}
    (hA : 1 ≤ A) (h : A+1 ≤ x)
    (hc : ∀ j ≤ m, |c j| ≤ ((m+l-j).choose l : ℤ) * N.choose j) :
    A^l * |(∑ j ∈ range (m+1), C (c j) * X^j).eval x| ≤
      (A+1)^l * 2^N * x^m := by
  have ha : 0 ≤ A := by omega
  have hx : 0 ≤ x := by omega
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  calc
    _ ≤ A^l * ∑ j ∈ range (m+1), |c j * x^j| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ j ∈ range (m+1), A^l * |c j * x^j| := by rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ range (m+1), (A+1)^l * x^m * (N.choose j : ℤ) := by
      refine sum_le_sum ?_
      intro j hj
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [abs_mul,abs_of_nonneg (pow_nonneg hx j)]
      calc
        _ ≤ A^l * ((((m+l-j).choose l : ℤ) * N.choose j) * x^j) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hc _ hj') (by positivity)) (by positivity)
        _ = A^l * ((m+l-j).choose l : ℤ) * x^j * N.choose j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (chooseWeight hj' hA h) (by positivity)
    _ ≤ (A+1)^l * x^m * 2^N := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (chooseShort N m) (by positivity)
    _ = _ := by ring

theorem scaleP {D r t a : ℕ} {A : ℤ} (hA : 1 ≤ A) (h : A+1 ≤ 3*(a : ℤ)) :
    A^t * |(P D r t).eval (3*(a:ℤ))| ≤ (A+1)^t * 2^(D+t) * (3*(a:ℤ))^r := by
  apply scaleAux _ _ _ _ hA h
  intro j _
  unfold cp
  rw [abs_of_nonneg (by positivity)]

theorem scaleQ {D r t a : ℕ} {A : ℤ} (hA : 1 ≤ A) (h : A+1 ≤ 3*(a : ℤ))
    (hr : r < D) :
    A^r * |(Q D r t).eval (3*(a:ℤ))| ≤ (A+1)^r * 2^(D-r+t-1) * (3*(a:ℤ))^t := by
  apply scaleAux _ _ _ _ hA h
  intro j hj
  have hc := Nat.choose_le_choose j (show D-r+j-1 ≤ D-r+t-1 by omega)
  simp only [cq,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast,show t+r = r+t by omega]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)

end SiggPade

end

section

/-! Integer upper bounds at x = 3a. -/
namespace SiggPade
open Polynomial Finset
noncomputable section
variable {D r t a s : ℕ}


theorem complement {u : ℕ} (ha : 4 ≤ a) (hs : 1 ≤ s) (hd : D = s+1)
    (hu : (u:ℤ) * (a:ℤ)^s ≤ (3:ℤ)*(3*a+1)^D + u) :
    (2:ℤ)^D * u ≤ 4 * (a:ℤ) * 7^D := by
  have ha' : (4:ℤ) ≤ a := by omega
  have hp : 4 ≤ (a:ℤ)^s := ha'.trans (le_self_pow₀ (by omega) (by omega))
  have hh : (u:ℤ) * (a:ℤ)^s ≤ (4:ℤ)*(3*a+1)^D := by
    linarith only [hu,mul_le_mul_of_nonneg_left hp (show 0 ≤ (u:ℤ) by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℤ) < (a:ℤ)^s by positivity)
  calc
    _ = 2^D * ((u:ℤ) * (a:ℤ)^s) := by ring
    _ ≤ 2^D * (4 * (3 * (a:ℤ)+1)^D) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 4 * (2 * (3 * (a:ℤ) + 1))^D := by rw [mul_pow]; ring
    _ ≤ 4 * (7 * (a:ℤ))^D := by
      have : 2 * (3*(a:ℤ)+1) ≤ 7*(a:ℤ) := by omega
      gcongr
    _ = 4 * (a:ℤ) * 7^D * (a:ℤ)^s := by rw [mul_pow,hd,pow_succ (a:ℤ)]; ring

lemma scaledP (ha : 4 ≤ a) (hd : D = r+t+2) :
    (3:ℤ) * |(P D r t).eval (3*(a:ℤ))| ≤ 12 * 6^r * 5^t * (a:ℤ)^r := by
  have h := scaleP (D := D) (r := r) (t := t) (a := a) (A := 7) (by decide) (by omega)
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < 7^t by positivity)
  calc
    _ = 3 * (7^t * |(P D r t).eval (3*(a:ℤ))|) := by ring
    _ ≤ 3 * ((7+1)^t * 2^(D+t) * (3*(a:ℤ))^r) := by gcongr
    _ = 12 * 6^r * 32^t * (a:ℤ)^r := by
      rw [show D+t = r+2*t+2 by omega,pow_add,pow_add,pow_mul,mul_pow,
        show (6:ℤ) = 2*3 by decide,show (32:ℤ) = (7+1)*2^2 by decide,
        mul_pow,mul_pow]
      ring
    _ ≤ 12 * 6^r * ((7:ℤ)*5)^t * (a:ℤ)^r := by gcongr; norm_num
    _ = 7^t * (12 * 6^r * 5^t * (a:ℤ)^r) := by rw [mul_pow]; ring

lemma scaledQ {u : ℕ} (ha : 4 ≤ a) (hd : D = r+t+2)
    (hu : (2:ℤ)^D * u ≤ 4 * (a:ℤ) * 7^D) :
    (u:ℤ) * |(Q D r t).eval (3*(a:ℤ))| ≤ 98 * 4^r * 42^t * (a:ℤ)^(t+1) := by
  have h := scaleQ (D := D) (r := r) (t := t) (a := a) (A := 7)
    (by decide) (by omega) (by omega)
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2^D * 7^r by positivity)
  calc
    _ = (2^D * (u:ℤ)) * (7^r * |(Q D r t).eval (3*(a:ℤ))|) := by ring
    _ ≤ (4*(a:ℤ)*7^D) * ((7+1)^r * 2^(D-r+t-1) * (3*(a:ℤ))^t) :=
      mul_le_mul hu h (by positivity) (by positivity)
    _ = 2^D * 7^r * (98 * 4^r * 42^t * (a:ℤ)^(t+1)) := by
      rw [show D-r+t-1 = t+t+1 by omega,hd,pow_succ (a:ℤ),mul_pow,
        show (7+1:ℤ) = 2*4 by decide,show (42:ℤ) = 7*2*3 by decide,
        mul_pow,mul_pow,mul_pow]
      simp only [pow_add]
      ring

lemma smallForm {u : ℕ} (ha : 256 ≤ a) (hd : D = r+t+2)
    (hu : (2:ℤ)^D * u ≤ 4 * (a:ℤ) * 7^D)
    (hp : (24:ℤ) * 6^r * 5^t < (256:ℤ)^(t+1))
    (hq : (196:ℤ) * 4^r * 42^t < (256:ℤ)^r) :
    |form D r t a u| < (a:ℤ)^(r+t+1) := by
  have ha' : (256:ℤ) ≤ a := by omega
  have h₁ := scaledP (a:=a) (by omega) hd
  have h₂ := scaledQ (a:=a) (by omega) hd hu
  have hp' : (24:ℤ) * 6^r * 5^t * (a:ℤ)^r < (a:ℤ)^(r+t+1) := by
    rw [show r+t+1 = t+1+r by omega,pow_add (a:ℤ)]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hp (by gcongr)) (by positivity)
  have hq' : (196:ℤ) * 4^r * 42^t * (a:ℤ)^(t+1) < (a:ℤ)^(r+t+1) := by
    rw [show r+t+1 = r+(t+1) by omega,pow_add (a:ℤ) r (t+1)]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hq (by gcongr)) (by positivity)
  unfold form
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℤ) < 3),Nat.abs_cast]
  linarith only [h₁,h₂,hp',hq']

end
end SiggPade

end

section

/-! The Padé contact order by the hypergeometric differential equation. -/
namespace SiggPade
open Polynomial
noncomputable section

private def eu (f : ℤ[X]) := X * derivative f

private def ode (n r w : ℤ) (f : ℤ[X]) :=
  eu (derivative f) - C n * derivative f + eu (eu f) - C (r+w) * eu f + C (r*w) * f

private theorem eu_coeff (f : ℤ[X]) (j : ℕ) : (eu f).coeff j = j * f.coeff j := by
  cases j with
  | zero => simp [eu]
  | succ j => simp [eu, coeff_X_mul, coeff_derivative, mul_comm]

private theorem ode_coeff (n r w : ℤ) (f : ℤ[X]) (j : ℕ) :
    (ode n r w f).coeff j = (r-j)*(w-j)*f.coeff j - (n-j)*(j+1)*f.coeff (j+1) := by
  simp only [ode, coeff_sub, coeff_add, coeff_C_mul, eu_coeff, coeff_derivative]
  ring

private theorem pow_dt (D : ℕ) :
    (1+X) * derivative ((1+X : ℤ[X])^D) = C (D : ℤ) * (1+X)^D := by
  cases D with
  | zero => simp
  | succ d =>
    rw [derivative_pow_succ, pow_succ]
    simp only [map_add, derivative_X, derivative_one, zero_add, Nat.cast_succ]
    ring

private theorem ode_flip (D : ℕ) (r t : ℤ) (Q : ℤ[X]) :
    ode (r+t) r (D+t) ((1+X)^D * Q) = (1+X)^D * ode (r+t) t (r-D) Q := by
  let W := (1+X : ℤ[X])^D
  have h : (1+X) * derivative W = C (D : ℤ) * W := pow_dt D
  have h' := congrArg (fun f : ℤ[X] => derivative f) h
  change ode (r+t) r (D+t) (W * Q) = W * ode (r+t) t (r-D) Q
  simp only [ode, eu, derivative_mul, map_add, map_sub, map_mul, derivative_X,
    derivative_one, derivative_C, zero_add, zero_mul, one_mul] at h' ⊢
  linear_combination X * Q * h' + (2*X * derivative Q - (C r + C t)*Q) * h

private theorem choose_step {r t j : ℕ} (hj : j < r) :
    ((r : ℤ)+t-j) * ((r+t-(j+1)).choose t : ℤ) =
      ((r : ℤ)-j) * ((r+t-j).choose t : ℤ) := by
  have hx := Nat.choose_mul_succ_eq (r+t-(j+1)) t
  rw [show r+t-(j+1)+1 = r+t-j by omega, show r+t-j-t = r-j by omega,
    mul_comm, mul_comm _ (r-j)] at hx
  rw [← Nat.cast_add, ← Nat.cast_sub (show j ≤ r+t by omega), ← Nat.cast_sub hj.le]
  exact_mod_cast hx

private theorem ode_of_coeff (f : ℤ[X]) (r t : ℕ) (w : ℤ) (z : ℕ → ℤ)
    (cf : ∀ j, f.coeff j = if j ≤ r then ((r+t-j).choose t : ℤ) * z j else 0)
    (step : ∀ j < r, ((j : ℤ)+1)*z (j+1) = (w-j)*z j) :
    ode (r+t) r w f = 0 := by
  ext j
  rw [ode_coeff, coeff_zero, cf, cf]
  rcases lt_trichotomy j r with hj | hj | hj
  · rw [if_pos hj.le, if_pos (Nat.succ_le_of_lt hj)]
    have hx := choose_step (t := t) hj
    have hy := step j hj
    linear_combination -(w-j)*z j * hx - ((r : ℤ)+t-j) * ((r+t-(j+1)).choose t : ℤ) * hy
  · subst j
    simp
  · rw [if_neg hj.not_ge, if_neg (by omega)]
    ring

private theorem odeP {D r t : ℕ} (hr : r < D) :
    ode (r+t) r (D+t) (P D r t) = 0 := by
  apply ode_of_coeff _ r t _ (fun j => ((D+t).choose j : ℤ))
  · exact coeffP D r t
  intro j hj
  have h := Nat.choose_succ_right_eq (D+t) j
  rw [mul_comm, mul_comm _ (D+t-j)] at h
  rw [← Nat.cast_add, ← Nat.cast_sub (show j ≤ D+t by omega)]
  exact_mod_cast h

private theorem odeQ {D r t : ℕ} (hr : r < D) :
    ode (r+t) t (r-D) (Q D r t) = 0 := by
  rw [add_comm (r : ℤ)]
  apply ode_of_coeff _ t r _ (fun j => (-1:ℤ)^j * ((D-r+j-1).choose j : ℤ))
  · intro j
    rw [coeffQ, add_comm t r, cq]
    congr 1
    ring
  intro j _
  have h := Nat.add_one_mul_choose_eq (D-r+j-1) j
  rw [show D-r+j-1+1 = D-r+j by omega, mul_comm _ (j+1)] at h
  have hz : ((D:ℤ)-r+j) * ((D-r+j-1).choose j : ℤ) =
      ((j:ℤ)+1) * ((D-r+j).choose (j+1) : ℤ) := by
    rw [← Nat.cast_sub hr.le]
    exact_mod_cast h
  rw [pow_succ, show D-r+(j+1)-1 = D-r+j by omega]
  linear_combination (-1:ℤ)^j * hz

private theorem ode_contact (n : ℕ) (r w : ℤ) (f g : ℤ[X])
    (hf : ode n r w f = 0) (hg : ode n r w g = 0) (h0 : f.coeff 0 = g.coeff 0) :
    X^(n+1) ∣ f - g := by
  rw [X_pow_dvd_iff]
  intro j
  rw [coeff_sub, sub_eq_zero]
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    have hh := congrArg (fun p : ℤ[X] => p.coeff j) (hf.trans hg.symm)
    simp only [ode_coeff, ih (by omega)] at hh
    have hn : ((n : ℤ)-j)*(j+1) ≠ 0 := by
      have : (0:ℤ) < n - j := by omega
      positivity
    exact mul_left_cancel₀ hn (sub_right_inj.mp hh)

theorem pade {D r t : ℕ} (hr : r < D) :
    (X : ℤ[X])^(r+t+1) ∣ (1+X)^D * Q D r t - P D r t := by
  apply ode_contact (r+t) r (D+t)
  · rw [Nat.cast_add, ode_flip, odeQ hr, mul_zero]
  · rw [Nat.cast_add, odeP hr]
  · simp [coeff_mul, coeff_one_add_X_pow, coeffP, coeffQ, cp, cq,
      Nat.choose_symm_add (a := r) (b := t)]

end
end SiggPade

end

section

/-! Select the adjacent approximants simultaneously for every large exponent. -/
namespace SiggPade
open Polynomial Finset
noncomputable section
variable {D r t a s : ℕ}


def good (r t : ℕ) : Prop :=
  (24:ℤ) * 6^r * 5^t < (256:ℤ)^(t+1) ∧
  (196:ℤ) * 4^r * 42^t < (256:ℤ)^r

lemma goodStep (h : good r t) : good (r+1) (t+1) := by
  obtain ⟨h,h'⟩ := h
  unfold good
  simp only [pow_succ] at h h' ⊢
  constructor
  · linarith only [h,show (0:ℤ) < 256^t by positivity]
  · linarith only [h',show (0:ℤ) < 256^r by positivity]

lemma findGood (hs : 10 ≤ s) :
    ∃ r t, s = r+t+2 ∧ good r (t+1) ∧ good (r+1) t := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s = 10
    · subst s
      refine ⟨5,3,rfl,?_⟩
      unfold good
      decide
    by_cases h : s = 11
    · subst s
      refine ⟨6,3,rfl,?_⟩
      unfold good
      decide
    obtain ⟨r,t,he,h₁,h₂⟩ := ih (s-2) (by omega) (by omega)
    exact ⟨r+1,t+1,by omega,goodStep h₁,goodStep h₂⟩

lemma formZero {u : ℕ} (ha : 256 ≤ a) (hd : D = s+1)
    (hu : (2:ℤ)^D * u ≤ 4 * (a:ℤ) * 7^D) (hc : a^s ∣ 3*(3*a+1)^D+u)
    (hs : s = r+t+1) (hg : good r t) : form D r t a u = 0 := by
  by_contra h
  have hdiv := form_dvd (pade (D:=D) (r:=r) (t:=t) (by omega)) hs hc
  have hdv : (a:ℤ)^s ∣ |form D r t a u| := by
    rcases le_total 0 (form D r t a u) with h' | h'
    · rwa [abs_of_nonneg h']
    · rwa [abs_of_nonpos h',dvd_neg]
  have h₁ := Int.le_of_dvd (abs_pos.mpr h) hdv
  rw [hs] at h₁
  exact h₁.not_gt (smallForm ha (by omega) hu hg.1 hg.2)

theorem high {b d : ℕ} (ha : 256 ≤ a) (hd : 11 ≤ d)
    (h₁ : b ∣ (3*a+1)^d) (h₂ : a^(d-1) ∣ 3*b+1) : False := by
  obtain ⟨u,hu⟩ := h₁
  have he : 3*(3*a+1)^d+u = (3*b+1)*u := by rw [hu]; ring
  have hc : a^(d-1) ∣ 3*(3*a+1)^d+u := he.symm ▸ dvd_mul_of_dvd_left h₂ u
  have hn : u*a^(d-1) ≤ 3*(3*a+1)^d+u := by
    rw [he,mul_comm u]
    exact Nat.mul_le_mul_right u (Nat.le_of_dvd (by omega) h₂)
  have hu' := complement (a:=a) (s:=d-1) (D:=d) (u:=u) (by omega) (by omega)
    (by omega) (by exact_mod_cast hn)
  obtain ⟨r,t,hs,h₁,h₂⟩ := findGood (s:=d-1) (by omega)
  rcases one_ne (a:=a) (r:=r) (t:=t) (D:=d) (by omega) (by omega)
    (pade (by omega)) (pade (by omega)) u with h | h
  · exact h (formZero ha (by omega) hu' hc (by omega) h₁)
  · exact h (formZero ha (by omega) hu' hc (by omega) h₂)

end
end SiggPade

end

section

/-! Low powers. The complementary factor trick for d=2 and the starting
linear congruence are adapted from @YizhiJiao's seventh-power reduction. -/
namespace SiggPade
open Polynomial Finset

private lemma sq {a b : ℕ} (ha : 256 ≤ a) (hab : a < b)
    (h₁ : b ∣ (3*a+1)^2) (h₂ : a ∣ 3*b+1) : False := by
  obtain ⟨u,hu⟩ := h₁
  have hd : a ∣ u+3+a*(27*a+18) := by
    rw [show u+3+a*(27*a+18) = (3*b+1)*u by nlinarith only [hu]]
    exact dvd_mul_of_dvd_left h₂ _
  obtain ⟨s,hs⟩ := (Nat.dvd_add_iff_left (dvd_mul_right a _)).mpr hd
  have hsize : a*u ≤ (3*a+1)^2 := hu ▸ Nat.mul_le_mul_right u hab.le
  have hsmall : u+3 < 10*a := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul_left a hn]
  have hs' : s ≤ 9 := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    omega
  have hpos : 1 ≤ s := by
    by_contra! h
    simp [show s = 0 by omega] at hs
  have hx : s*(3*a+1) = s+9+3*u := by nlinarith only [hs]
  have hm : u ∣ (s*(3*a+1))^2 := by
    rw [mul_pow,hu]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rw [hx,show (s+9+3*u)^2 = (s+9)^2+u*(9*u+6*(s+9)) by ring] at hm
  have hb := Nat.le_of_dvd (show 0 < (s+9)^2 by positivity)
    ((Nat.dvd_add_iff_left (dvd_mul_right u _)).mpr hm)
  nlinarith [Nat.mul_le_mul_right s ha]

private lemma cofactor {a b d u : ℕ} (ha : 256 ≤ a) (hd : 2 ≤ d)
    (hu : (3*a+1)^d = b*u) (h₂ : a^(d-1) ∣ 3*b+1) :
    255*100^d*u ≤ 768*301^d*a := by
  have hp : 256 ≤ a^(d-1) := ha.trans (le_self_pow₀ (by omega) (by omega))
  have hl := Nat.le_of_dvd (by positivity) h₂
  have hv : 255*a^(d-1) ≤ 768*b := by omega
  have hx := Nat.pow_le_pow_left (show 100*(3*a+1) ≤ 301*a by omega) d
  rw [mul_pow,mul_pow,hu] at hx
  apply le_of_mul_le_mul_left _ (show 0 < a^(d-1) by positivity)
  calc
    _ = 255*a^(d-1)*(100^d*u) := by ring
    _ ≤ 768*b*(100^d*u) := Nat.mul_le_mul_right _ hv
    _ = 768*(100^d*(b*u)) := by ring
    _ ≤ 768*(301^d*a^d) := Nat.mul_le_mul_left _ hx
    _ = _ := by
      rw [show a^d = a^(d-1)*a by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring

private lemma small {a d u : ℕ} (ha : 256 ≤ a) (hd : 3 ≤ d) (hd' : d ≤ 6)
    (hc : 255*100^d*u ≤ 768*301^d*a) (he : a^(d-1) ∣ 3*(3*a+1)^d+u) : False := by
  have h₂ : a^2 ∣ u+3+9*d*a := by
    have hm := (pow_dvd_pow a (show 2 ≤ d-1 by omega)).trans he
    have heq : ∃ z, 3*(3*a+1)^d+u = u+3+9*d*a+a^2*z := by
      interval_cases d
      · exact ⟨81*a+81,by ring⟩
      · exact ⟨243*a^2+324*a+162,by ring⟩
      · exact ⟨729*a^3+1215*a^2+810*a+270,by ring⟩
      · exact ⟨2187*a^4+4374*a^3+3645*a^2+1620*a+405,by ring⟩
    obtain ⟨z,hz⟩ := heq
    rw [hz] at hm
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr hm
  obtain ⟨s,hs⟩ := h₂
  have hs₀ : 1 ≤ s := by
    by_contra! h
    simp [show s = 0 by omega] at hs
  have hbound (v : ℕ) (hv : u+3+9*d*a < a^2*v) : s < v := by
    rw [hs] at hv
    exact lt_of_mul_lt_mul_left' hv
  have hd₄ : 4 ≤ d := by
    by_contra! hh
    have hd3 : d = 3 := by omega
    subst d
    have : u ≤ 100*a := by norm_num at hc; omega
    have := hbound 1 (by nlinarith)
    omega
  have hu : u ≤ 3000*a := by
    interval_cases d <;> norm_num at hc <;> omega
  have hs' : s < 13 := hbound 13 (by nlinarith [Nat.mul_le_mul_right a hd'])
  let g := if d = 4 then 162 else if d = 5 then 270 else 405
  have hg : g ≤ 405 := by unfold g; split_ifs <;> omega
  obtain ⟨w,hw⟩ : ∃ w, 3*(3*a+1)^d+u = a^2*((s+g)+a*(g*(d-2)+a*w)) := by
    dsimp only [g]
    interval_cases d
    · refine ⟨243, ?_⟩
      norm_num at hs ⊢
      nlinarith only [hs]
    · refine ⟨729*a+1215, ?_⟩
      norm_num at hs ⊢
      nlinarith only [hs]
    · refine ⟨2187*a^2+4374*a+3645, ?_⟩
      norm_num at hs ⊢
      nlinarith only [hs]
  rw [hw] at he
  have hx : a ∣ s+g := by
    have h := (pow_dvd_pow a (show 3 ≤ d-1 by omega)).trans he
    rw [pow_succ] at h
    have := (Nat.mul_dvd_mul_iff_left (show 0 < a^2 by positivity)).mp h
    exact (Nat.dvd_add_iff_left (dvd_mul_right a _)).mpr this
  have hx' : s+g = a := by
    obtain ⟨t,ht⟩ := hx
    have : t < 2 := by
      by_contra! hh
      have := Nat.mul_le_mul_left a hh
      omega
    interval_cases t <;> simp at ht <;> omega
  have hd₅ : 5 ≤ d := by
    by_contra! hh
    have : g = 162 := by simp [g,show d = 4 by omega]
    omega
  have hy : a ∣ 1+g*(d-2) := by
    have h := (pow_dvd_pow a (show 4 ≤ d-1 by omega)).trans he
    rw [hx', show a^2*(a+a*(g*(d-2)+a*w)) = a^3*((1+g*(d-2))+a*w) by ring,
      show a^4=a^3*a by ring] at h
    have := (Nat.mul_dvd_mul_iff_left (show 0 < a^3 by positivity)).mp h
    exact (Nat.dvd_add_iff_left (dvd_mul_right a _)).mpr this
  obtain ⟨t,ht⟩ := hy
  have htz : t < d-2 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left a h
    rw [← ht,← hx',add_mul] at hm
    have := Nat.mul_le_mul hs₀ (show 3 ≤ d-2 by omega)
    omega
  have hm := Nat.mul_le_mul_left a (show t+1 ≤ d-2 by omega)
  rw [mul_add,← ht,mul_one,← hx',add_mul s g (d-2)] at hm
  have := Nat.mul_le_mul_left s (show d-2 ≤ 4 by omega)
  omega

private lemma mid_size {a r u : ℕ} (ha : 256 ≤ a) (hr : 3 ≤ r) (hr' : r ≤ 6)
    (hu : u ≤ 10000*a^(r-2)) :
    form (r+4) r 2 a u < (a:ℤ)^(r+3) := by
  have ha' : (256:ℤ) ≤ a := by omega
  have h : (20:ℤ)+1 ≤ 3*a := by omega
  have hp : (P (r+4) r 2).eval (3*(a:ℤ)) ≤ 3300000*a^r := by
    have hp := scaleP (D := r+4) (r := r) (t := 2) (by norm_num) h
    have ho : (20+1:ℤ)^2 * 2^(r+4+2) * 3^r ≤ 20^2*3300000 := by
      interval_cases r <;> norm_num
    rw [mul_pow] at hp
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < 20^2 by norm_num)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ _ := hp
      _ = (20+1:ℤ)^2 * 2^(r+4+2) * 3^r * a^r := by ring
      _ ≤ 20^2*3300000*(a:ℤ)^r := mul_le_mul_of_nonneg_right ho (by positivity)
      _ = _ := by ring
  have hq : (Q (r+4) r 2).eval (3*(a:ℤ)) ≤ 400*a^2 := by
    have hq := scaleQ (D := r+4) (r := r) (t := 2) (by norm_num) h (by omega)
    have ho : (20+1:ℤ)^r * 2^(r+4-r+2-1) * 3^2 ≤ 20^r*400 := by
      interval_cases r <;> norm_num
    rw [mul_pow] at hq
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < 20^r by positivity)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ _ := hq
      _ = (20+1:ℤ)^r * 2^(r+4-r+2-1) * 3^2 * a^2 := by ring
      _ ≤ 20^r*400*(a:ℤ)^2 := mul_le_mul_of_nonneg_right ho (by positivity)
      _ = _ := by ring
  have hu' : (u:ℤ) ≤ 10000*(a:ℤ)^(r-2) := by exact_mod_cast hu
  unfold form
  calc
    _ ≤ 3*(3300000*(a:ℤ)^r)+u*(400*(a:ℤ)^2) := by gcongr
    _ ≤ 3*(3300000*(a:ℤ)^r)+10000*(a:ℤ)^(r-2)*(400*(a:ℤ)^2) := by gcongr
    _ = (a:ℤ)^r * 13900000 := by
      rw [show 10000*(a:ℤ)^(r-2)*(400*(a:ℤ)^2) =
        4000000*((a:ℤ)^(r-2)*a^2) by ring, ← pow_add, Nat.sub_add_cancel (by omega)]
      ring
    _ < (a:ℤ)^r * a^3 := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      exact lt_of_lt_of_le (show (13900000:ℤ) < 256^3 by norm_num)
        (pow_le_pow_left₀ (by norm_num) ha' 3)
    _ = _ := by rw [pow_add]

private lemma mid_pos {a r u : ℕ} (ha : 256 ≤ a) (hr : r ≤ 6) :
    0 < form (r+4) r 2 a u := by
  have hp : 0 < (P (r+4) r 2).eval (3*(a:ℤ)) := by
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,cp]
    apply Finset.sum_pos
    · intro j hj
      have hi : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
      have h1 : 0 < (r+2-j).choose 2 := Nat.choose_pos (by omega)
      have h2 : 0 < (r+4+2).choose j := Nat.choose_pos (by omega)
      positivity
    · exact ⟨0,by simp⟩
  have hq : 0 ≤ (Q (r+4) r 2).eval (3*(a:ℤ)) := by
    norm_num [Q,Finset.sum_range_succ,cq,Nat.choose_succ_self_right, show Nat.choose 5 2 = 10 by decide,
      show r+4-r=4 by omega,show r+2-1=r+1 by omega]
    have hr' : (r:ℤ) ≤ 6 := by omega
    have ha' : (256:ℤ) ≤ a := by omega
    nlinarith [show 0 ≤ ((r+2).choose r : ℤ) by positivity]
  unfold form
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hp)
    (mul_nonneg (by positivity) hq)

theorem low {a b d : ℕ} (ha : 256 ≤ a) (hab : a < b) (hd : 2 ≤ d) (hd' : d ≤ 10)
    (h₁ : b ∣ (3*a+1)^d) (h₂ : a^(d-1) ∣ 3*b+1) : False := by
  by_cases he : d = 2
  · subst d
    exact sq ha hab h₁ (by simpa using h₂)
  obtain ⟨u,hu⟩ := h₁
  have hc := cofactor ha hd hu h₂
  have hx : a^(d-1) ∣ 3*(3*a+1)^d+u := by
    rw [hu,show 3*(b*u)+u=(3*b+1)*u by ring]
    exact dvd_mul_of_dvd_left h₂ _
  by_cases hh : d ≤ 6
  · exact small ha (by omega) hh hc hx
  have hu' : u ≤ 10000*a^(d-6) := by
    by_cases h : d = 7
    · subst d
      norm_num at hc ⊢
      omega
    have hu'' : u ≤ 200000*a := by
      interval_cases d <;> norm_num at hc <;> omega
    have hb : 200000*a ≤ 10000*a^2 := by nlinarith
    exact (hu''.trans hb).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by omega)))
  let r := d-4
  have hde : d = r+4 := by dsimp [r]; omega
  rw [hde] at hx
  have hpos := mid_pos (u:=u) (r:=r) ha (by omega)
  have hbound := mid_size (u:=u) (r:=r) ha (by omega) (by omega)
    (by rw [show r-2=d-6 by omega]; exact hu')
  have hdiv := form_dvd (pade (D:=r+4) (r:=r) (t:=2) (by omega)) (by omega) hx
  rw [show r+4-1 = r+3 by omega] at hdiv
  exact (not_lt_of_ge (Int.le_of_dvd hpos hdiv)) hbound

end SiggPade

end

section

/-! Integer interpolation of exponential sums. Clear all node denominators by
their product. A factorial clears each binomial polynomial, losing at most
half the valuation supplied by its accompanying power of the base minus one. -/
namespace SiggPade
open Polynomial Finset
noncomputable section

namespace Interp
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℕ)

private def den (i : ι) : ℤ := ∏ j ∈ univ.erase i, ((x i : ℤ) - x j)
private def base (i : ι) : ℤ := ∏ j ∈ univ.erase i, den x j
private def top : ℤ := ∏ i, den x i
private def wt (y : ℕ) (i : ι) : ℤ := base x i * ∏ j ∈ univ.erase i, ((y : ℤ) - x j)
private def gap (y : ℕ) (f : ℕ → ℤ) : ℤ := top x * f y - ∑ i, wt x y i * f (x i)

private theorem den_mul_base (i : ι) : den x i * base x i = top x :=
  Finset.mul_prod_erase _ (den x) (mem_univ _)

private theorem top_ne (hx : Function.Injective x) : top x ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (by exact_mod_cast (hx.ne (mem_erase.mp hj).1).symm)

private theorem gap_zero (hx : Function.Injective x) (y : ℕ) (f : ℤ[X])
    (hf : f.natDegree < Fintype.card ι) :
    gap x y (fun n => f.eval (n:ℤ)) = 0 := by
  have hx' : Function.Injective (fun i => (x i : ℤ)) := by
    intro a b h
    apply hx
    exact Int.ofNat_injective h
  have e : C (top x) * f = ∑ i, C (base x i * f.eval (x i : ℤ)) *
      ∏ j ∈ univ.erase i, (X - C (x j : ℤ)) := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hx'
    · intro i
      rw [eval_finsetSum, sum_eq_single i]
      · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
        change top x * _ = _ * den x i
        rw [← den_mul_base x i]
        ring
      · intro j _ hj
        simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, mem_univ i⟩)
          (by simp), mul_zero]
      · simp
    · refine max_lt ((natDegree_C_mul_le ..).trans_lt hf) ?_
      have hs : Fintype.card ι - 1 < Fintype.card ι := by omega
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) hs
      intro i _
      refine (natDegree_C_mul_le ..).trans ?_
      rw [natDegree_finsetProd_X_sub_C_eq_card _ (fun j => (x j:ℤ)),
          Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]
  have e' := congrArg (Polynomial.eval (y:ℤ)) e
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X] at e'
  unfold gap wt
  rw [e', sub_eq_zero]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem gap_dvd (hx : Function.Injective x) (hn : 0 < Fintype.card ι)
    (y : ℕ) (f : ℤ[X]) : top x ∣ gap x y (fun n => f.eval (n:ℤ)) := by
  let W : ℤ[X] := ∏ i, (X - C (x i : ℤ))
  have hw : W.Monic := monic_prod_X_sub_C _ _
  have hd : W.natDegree = Fintype.card ι := by
    unfold W
    rw [natDegree_finsetProd_X_sub_C_eq_card _ (fun j => (x j:ℤ)), Finset.card_univ]
  have hw1 : W ≠ 1 := by intro e; simp [e] at hd; omega
  have hh := gap_zero x hx y (f %ₘ W) ((natDegree_modByMonic_lt f hw hw1).trans_eq hd)
  have hr (n : ℕ) : f.eval (n:ℤ) = (f %ₘ W).eval (n:ℤ) +
      W.eval (n:ℤ) * (f /ₘ W).eval (n:ℤ) := by
    rw [← eval_mul, ← eval_add, modByMonic_add_div]
  have he (i : ι) : f.eval (x i : ℤ) = (f %ₘ W).eval (x i : ℤ) := by
    have he' : W.eval (x i : ℤ) = 0 := by
      simp only [W, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (mem_univ i) (by simp)
    rw [hr, he', zero_mul, add_zero]
  unfold gap at hh ⊢
  simp_rw [he]
  rw [hr y, mul_add, sub_eq_zero.mp hh]
  simp

private theorem gap_fac (m y : ℕ) : gap x y (fun n => (descPochhammer ℤ m).eval (n:ℤ))
    = (m.factorial : ℤ) * gap x y (fun n => (n.choose m : ℤ)) := by
  simp only [gap, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    ring


variable {p E : ℕ} [Fact p.Prime]

private theorem gap_one (hx : Function.Injective x) (hn : 2*E ≤ Fintype.card ι)
    (he : 0 < E) (z : ℤ) (hz : (p : ℤ) ∣ z) (hz' : p = 2 → (4:ℤ) ∣ z) (m y : ℕ) :
    (p:ℤ)^(padicValInt p (top x) + E) ∣ z^m * gap x y (fun n => (n.choose m : ℤ)) := by
  by_cases h : m < Fintype.card ι
  · have hx0 := gap_zero x hx y (descPochhammer ℤ m) (by rwa [descPochhammer_natDegree])
    rw [gap_fac] at hx0
    have h0 : (m.factorial:ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    rw [(mul_eq_zero.mp hx0).resolve_left h0, mul_zero]
    exact dvd_zero _
  let d := gap x y (fun n => (n.choose m : ℤ))
  have hd := gap_dvd x hx (by omega) y (descPochhammer ℤ m)
  rw [gap_fac] at hd
  change (p:ℤ)^_ ∣ z^m * d
  by_cases hd0 : d = 0
  · rw [hd0, mul_zero]; exact dvd_zero _
  have h0 : (m.factorial:ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h1 : padicValInt p (top x) ≤ padicValInt p ((m.factorial:ℤ) * d) :=
    ((padicValInt_dvd_iff _ _).mp ((padicValInt_dvd _).trans hd)).resolve_left
      (mul_ne_zero h0 hd0)
  rw [padicValInt.mul h0 hd0, padicValInt.of_nat] at h1
  by_cases hp : p = 2
  · have h2 : (p:ℤ)^2 ∣ z := by simpa [hp] using hz' hp
    have h3 := padicValNat_factorial_le p m
    apply dvd_trans _ (mul_dvd_mul (pow_dvd_pow_of_dvd h2 m) (padicValInt_dvd (p:=p) d))
    rw [← pow_mul, ← pow_add]
    exact pow_dvd_pow _ (by omega)
  · have hpr : p.Prime := Fact.out
    have h4 := hpr.two_le
    have h3 : 2 * padicValNat p m.factorial ≤ m := by
      refine (Nat.mul_le_mul_right _ (show 2 ≤ p-1 by omega)).trans ?_
      rw [sub_one_mul_padicValNat_factorial]
      omega
    apply dvd_trans _ (mul_dvd_mul (pow_dvd_pow_of_dvd hz m) (padicValInt_dvd (p:=p) d))
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)

private theorem gap_sum {τ : Type*} (s : Finset τ) (f : τ → ℕ → ℤ) (b : τ → ℤ)
    (y : ℕ) : gap x y (fun n => ∑ t ∈ s, b t * f t n) =
      ∑ t ∈ s, b t * gap x y (f t) := by
  unfold gap
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem pow_eq_extend {n N : ℕ} (hn : n ≤ N) (z : ℤ) :
    (z + 1)^n = ∑ m ∈ range (N+1), z^m * (n.choose m : ℤ) := by
  rw [add_pow]
  simp only [one_pow, mul_one]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro m _ hm
  simp only [mem_range] at hm
  rw [Nat.choose_eq_zero_of_lt (show n < m by omega), Nat.cast_zero, mul_zero]

private theorem gap_pow (hx : Function.Injective x) (hn : 2*E ≤ Fintype.card ι)
    (he : 0 < E) (z : ℤ) (hz : (p : ℤ) ∣ z) (hz' : p = 2 → (4:ℤ) ∣ z) (y : ℕ) :
    (p:ℤ)^(padicValInt p (top x) + E) ∣ gap x y (fun n => (z+1)^n) := by
  let N := max y (univ.sup x)
  have hy : y ≤ N := le_max_left _ _
  have hi (i : ι) : x i ≤ N := (Finset.le_sup (mem_univ i)).trans (le_max_right _ _)
  have hw : gap x y (fun n => (z+1)^n) =
      gap x y (fun n => ∑ m ∈ range (N+1), z^m * (n.choose m : ℤ)) := by
    unfold gap
    simp_rw [pow_eq_extend hy, pow_eq_extend (hi _) z]
  rw [hw, gap_sum x _ (fun m n => (n.choose m : ℤ)) (fun m => z^m) y]
  exact Finset.dvd_sum fun m _ => gap_one x hx hn he z hz hz' m y

private theorem gap_val {L : ℕ} (hx : Function.Injective x)
    (hden : ∀ i, padicValInt p (den x i) ≤ L) (y : ℕ) (f : ℕ → ℤ)
    (hvan : ∀ i, (p:ℤ)^(L+E) ∣ f (x i))
    (hs : (p:ℤ)^(padicValInt p (top x) + E) ∣ gap x y f) : (p:ℤ)^E ∣ f y := by
  have ht := top_ne x hx
  have hh : (p:ℤ)^(padicValInt p (top x) + E) ∣ top x * f y := by
    unfold gap at hs
    apply (dvd_sub_left _).mp hs
    apply Finset.dvd_sum
    intro i _
    have hi := hden i
    have hi' := (mul_ne_zero_iff.mp (show den x i * base x i ≠ 0 by rwa [den_mul_base]))
    rw [← den_mul_base x i, padicValInt.mul hi'.1 hi'.2, wt, mul_right_comm]
    apply dvd_mul_of_dvd_left
    refine dvd_trans ?_ (mul_dvd_mul (padicValInt_dvd (p:=p) (base x i)) (hvan i))
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  by_cases hf : f y = 0
  · rw [hf]; exact dvd_zero _
  rw [padicValInt_dvd_iff, or_iff_right (mul_ne_zero ht hf), padicValInt.mul ht hf] at hh
  exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))

end Interp

open Interp in
theorem extrapolate {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    {p E L : ℕ} (hp : p.Prime) (x : ι → ℕ) (hx : Function.Injective x)
    (hn : 2*E ≤ Fintype.card ι)
    (hden : ∀ i, padicValInt p (∏ j ∈ Finset.univ.erase i, ((x i:ℤ)-x j)) ≤ L)
    (B : τ → ℕ) (hB : ∀ t, p ∣ B t-1) (hB2 : p=2 → ∀ t, 4 ∣ B t-1)
    (hpos : ∀ t, 1 ≤ B t) (c : τ → ℤ)
    (hvan : ∀ i, (p:ℤ)^(L+E) ∣ ∑ t, c t * (B t : ℤ)^(x i)) (y : ℕ) :
    (p:ℤ)^E ∣ ∑ t, c t * (B t:ℤ)^y := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases he : E = 0
  · simp [he]
  apply gap_val x hx hden y (fun n => ∑ t, c t * (B t : ℤ)^n) hvan
  rw [gap_sum x _ (fun t n => (B t:ℤ)^n) c]
  refine Finset.dvd_sum fun t _ => dvd_mul_of_dvd_right ?_ _
  have hz : (p:ℤ) ∣ ((B t - 1:ℕ):ℤ) := by exact_mod_cast hB t
  have hz' : p = 2 → (4:ℤ) ∣ ((B t - 1:ℕ):ℤ) := by
    intro hp2
    exact_mod_cast hB2 hp2 t
  have hg := gap_pow x hx hn (Nat.pos_of_ne_zero he) _ hz hz' y
  simpa only [Nat.cast_sub (hpos t), Nat.cast_one, sub_add_cancel] using hg

def node (K p : ℕ) {S J : ℕ} (i : Fin S × Fin J) := (i.1:ℕ) + (i.2:ℕ) * p^K
theorem cluster_inj {K J S p : ℕ} (hS : S < p^K) :
    Function.Injective (node K p (S:=S) (J:=J)) := by
  intro i j h
  have he (u : Fin S × Fin J) : node K p u % p^K = u.1 := by
    rw [node, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (u.1.isLt.trans hS)]
  have hf : (i.1:ℕ) = j.1 := by rw [← he, ← he j, h]
  have hg : (i.2:ℕ) = j.2 := by
    rw [node, node, hf, add_right_inj] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p^K) h
  exact Prod.ext (Fin.ext hf) (Fin.ext hg)

namespace Interp
variable {p : ℕ} [Fact p.Prime]

private theorem prod_ord {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (h : ∀ i ∈ s, f i ≠ 0) :
    padicValInt p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValInt p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have ht : ∀ j ∈ t, f j ≠ 0 := fun j hj => h _ (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, padicValInt.mul (h _ (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr ht), ih ht]

private theorem fac_ord (m : ℕ) :
    ∑ j ∈ range m, padicValNat p (j+1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero m), add_comm]

private theorem dist_ord (p : ℕ) [Fact p.Prime] {S : ℕ} (a : Fin S) :
    (∑ b : Fin S, padicValInt p ((a:ℤ) - b)) ≤ S := by
  let n := (a:ℕ)
  have hn : n < S := a.isLt
  let f := fun b : ℕ => padicValInt p ((n:ℤ) - b)
  have hlo : (∑ b ∈ range n, f b) = padicValNat p n.factorial := by
    rw [← fac_ord, ← sum_range_reflect (fun b => padicValNat p (b+1))]
    apply sum_congr rfl
    intro b hb
    simp only [mem_range] at hb
    unfold f padicValInt
    rw [show ((n:ℤ)-b).natAbs = n-1-b+1 by omega]
  have hhi : (∑ b ∈ range (S-n), f (n+b)) = padicValNat p (S-n-1).factorial := by
    rw [← fac_ord, show S-n = S-n-1+1 by omega, sum_range_succ']
    have hh (j : ℕ) : f (n+j) = padicValNat p j := by
      unfold f padicValInt
      rw [show ((n:ℤ)-↑(n+j)).natAbs = j by omega]
    rw [show S-n-1+1-1 = S-n-1 by omega, hh 0, padicValNat_zero_right, add_zero]
    simp_rw [hh]
  change (∑ b : Fin S, f b) ≤ S
  rw [Fin.sum_univ_eq_sum_range]
  have he := sum_range_add f n (S-n)
  rw [Nat.add_sub_of_le hn.le] at he
  rw [he, hlo, hhi]
  have h1 := padicValNat_factorial_le p n
  have h2 := padicValNat_factorial_le p (S-n-1)
  omega

private theorem close_ord {K : ℕ} {z a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p^K)
    (hz : (p:ℤ)^K ∣ z-a) : padicValInt p z ≤ padicValInt p a := by
  have hw : padicValInt p z < K := by
    by_contra! hg
    have h1 := (pow_dvd_pow (p:ℤ) hg).trans (padicValInt_dvd z)
    have h2 : (p:ℤ)^K ∣ a := (dvd_sub_right h1).mp hz
    exact ha (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h2 (by simpa using hlt))
  have h3 := (pow_dvd_pow (p:ℤ) hw.le).trans hz
  have h4 := (dvd_sub_right (padicValInt_dvd (p:=p) z)).mp h3
  exact ((padicValInt_dvd_iff _ _).mp h4).resolve_left ha

private theorem one_ord {K J S : ℕ} (hS : S < p^K) (i j : Fin S × Fin J) :
    padicValInt p ((node K p i:ℤ)-node K p j) ≤
      padicValInt p ((i.1:ℤ)-j.1) +
      (if i.1 = j.1 then
        padicValInt p ((i.2:ℤ)-j.2) + (if i.2 = j.2 then 0 else K)
       else 0) := by
  have he : (node K p i:ℤ)-node K p j =
      ((i.1:ℤ)-j.1) + ((i.2:ℤ)-j.2)*(p^K : ℕ) := by
    simp only [node, Nat.cast_add, Nat.cast_mul]
    ring
  rw [he]
  by_cases h : i.1 = j.1
  · rw [if_pos h, h, sub_self, padicValInt.zero, zero_add, zero_add]
    by_cases h2 : i.2 = j.2
    · simp [h2]
    have ht : (i.2:ℤ)-j.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne h2)
    have hp : 0 < p^K := by omega
    rw [if_neg h2, padicValInt.mul ht (by positivity), padicValInt.of_nat,
      padicValNat.prime_pow]
  · rw [if_neg h, add_zero]
    apply close_ord (K:=K)
    · exact sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne h)
    · omega
    · rw [add_sub_cancel_left, Nat.cast_pow]
      exact dvd_mul_left _ _

end Interp

open Interp in
theorem cluster_den {K J S p : ℕ} (hp : p.Prime) (hS : S < p^K) (i : Fin S × Fin J) :
    padicValInt p (∏ j ∈ Finset.univ.erase i, ((node K p i:ℤ)-node K p j)) ≤
      K*(J-1)+2*S*J := by
  have : Fact p.Prime := ⟨hp⟩
  have hne (j : Fin S × Fin J) (hj : j ∈ univ.erase i) :
      (node K p i:ℤ) - node K p j ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (cluster_inj hS).ne (mem_erase.mp hj).1.symm)
  rw [prod_ord _ _ hne]
  refine (sum_le_sum_of_subset (erase_subset i univ)).trans ?_
  refine (sum_le_sum (fun j _ => one_ord hS i j)).trans ?_
  rw [Finset.sum_add_distrib]
  have h1 : (∑ j : Fin S × Fin J, padicValInt p ((i.1:ℤ)-j.1)) ≤ S*J := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa [mul_comm] using Finset.sum_le_sum
      (s := (univ : Finset (Fin J))) (fun _ _ => dist_ord p i.1)
  have h2 : (∑ j : Fin J, if i.2 = j then 0 else K) = K*(J-1) := by
    rw [← add_sum_erase _ _ (mem_univ i.2)]
    rw [if_pos rfl, zero_add]
    trans ∑ _j ∈ univ.erase i.2, K
    · exact sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1.symm
    · simp [Finset.card_erase_of_mem, mul_comm]
  refine (Nat.add_le_add h1 le_rfl).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true, Finset.sum_add_distrib, h2]
  have h3 := dist_ord p i.2
  have h4 : J ≤ S*J := Nat.le_mul_of_pos_left J (Nat.pos_of_ne_zero fun h => by
    have := i.1.isLt; omega)
  nlinarith

end
end SiggPade

end

section

namespace SiggPade
open Finset

/-- Exponent vectors for the auxiliary polynomial. -/
abbrev Box (D : ℕ) := Fin D × (Fin 3 → Fin D)

def wt (p : ℕ) := if p = 2 then 2 else p-1

def base {D : ℕ} (p : ℕ) (q : Fin 3 → ℕ) (t : Box D) : ℕ :=
  (3^t.1.val * ∏ i, q i ^ (t.2 i).val) ^ wt p

def ell {D : ℕ} (u : Fin 3 → ℕ) (t : Box D) (i : Fin 3) : ℤ :=
  ((t.2 i).val : ℤ) - (u i : ℤ) * t.1.val

def moment {D : ℕ} (u : Fin 3 → ℕ) (I : Fin 3 → ℕ) (t : Box D) : ℤ :=
  ∏ i, ell u t i ^ I i

def valF {D : ℕ} (p : ℕ) (q u : Fin 3 → ℕ) (c : Box D → ℤ) (I : Fin 3 → ℕ) (x : ℕ) : ℤ :=
  ∑ t, c t * moment u I t * (base p q t : ℤ)^x

end SiggPade

end

section

/-! Congruences for the auxiliary bases, and a shift to nonnegative coordinates. -/
namespace SiggPade
open Finset

lemma wt_even {p : ℕ} (hp : p.Prime) : Even (wt p) := by
  unfold wt
  split
  · exact even_two
  · exact hp.even_sub_one (by assumption)

theorem base_mod {D p : ℕ} {q : Fin 3 → ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hq : ∀ i, (q i).Prime ∧ q i ≠ p ∧ q i ≠ 3) (t : Box D) :
    p ∣ base p q t-1 ∧ (p=2 → 4 ∣ base p q t-1) := by
  let n := 3^t.1.val * ∏ i, q i ^ (t.2 i).val
  have hc : n.Coprime p := by
    have hq' (i : Fin 3) : (q i ^ (t.2 i).val).Coprime p :=
      ((Nat.coprime_primes (hq i).1 hp).mpr (hq i).2.1).pow_left _
    have h3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3)
    unfold n
    rw [Fin.prod_univ_three]
    exact (h3.pow_left _).mul_left (((hq' 0).mul_left (hq' 1)).mul_left (hq' 2))
  change p ∣ n^wt p-1 ∧ (p=2 → 4 ∣ n^wt p-1)
  by_cases he : p = 2
  · subst p
    have h8 : 8 ∣ n^2-1 := Nat.eight_dvd_sq_sub_one_of_odd hc.odd_of_right
    exact ⟨(by decide : 2 ∣ 8).trans h8, fun _ => (by decide : 4 ∣ 8).trans h8⟩
  · rw [wt,if_neg he]
    exact ⟨(Nat.ModEq.pow_card_sub_one_eq_one hp hc).symm.dvd',fun h => (he h).elim⟩

def raised {D : ℕ} (u : Fin 3 → ℕ) (t : Box D) (i : Fin 3) : ℕ :=
  (t.2 i).val + u i * (D-t.1.val)

lemma raised_eq {D : ℕ} (u : Fin 3 → ℕ) (t : Box D) (i : Fin 3) :
    (raised u t i : ℤ) = ell u t i + (u i : ℤ)*D := by
  unfold raised ell
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub t.1.isLt.le]
  ring

lemma raise_step {p q : ℕ} (hp : p.Prime) (hc : q.Coprime p) (j K : ℕ) :
    (p:ℤ)^K ∣ (q:ℤ)^(wt p * (j*p^K))-1 := by
  have h := Nat.ModEq.pow_totient (hc.pow_right (K+1))
  rw [Nat.totient_prime_pow_succ hp] at h
  obtain ⟨t,ht⟩ : p-1 ∣ wt p := by
    by_cases he : p = 2
    · simp [wt,he]
    · simp [wt,he]
  have hj := ((h.pow (t*j)).of_dvd (pow_dvd_pow p (Nat.le_succ K))).symm
  rw [one_pow,←pow_mul,show p^K*(p-1)*(t*j)=wt p*(j*p^K) by rw [ht]; ring] at hj
  simpa using hj.dvd

lemma raise_base {D p R : ℕ} {q u : Fin 3 → ℕ} (hp : p.Prime)
    (hd : p^R ∣ 3*(q 0 ^ u 0 * q 1 ^ u 1 * q 2 ^ u 2)+1) (t : Box D) :
    (base p q t : ZMod (p^R)) =
      ((3:ZMod (p^R))^D * ∏ i, (q i : ZMod (p^R))^raised u t i) ^ wt p := by
  let b := ∏ i, q i ^ u i
  have h0 : p^R ∣ 3*b+1 := by simpa only [b,Fin.prod_univ_three] using hd
  have h3 : ((3*b : ℕ) : ZMod (p^R)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    exact h0
  have he : (3^D*∏ i, q i ^ raised u t i)^wt p =
      base p q t * ((3*b) ^ wt p)^(D-t.1.val) := by
    rw [base, pow_right_comm (3*b), ← mul_pow]
    congr 1
    simp only [raised, pow_add, pow_mul,prod_mul_distrib,b]
    rw [Finset.prod_pow,mul_pow]
    rw [show 3^D = 3^t.1.val * 3^(D-t.1.val) by
      rw [← pow_add,Nat.add_sub_of_le t.1.isLt.le]]
    ring
  have hm : (((3*b)^wt p : ℕ) : ZMod (p^R)) = 1 := by
    rw [Nat.cast_pow,h3,(wt_even hp).neg_one_pow]
  have hcast := congrArg (Nat.cast : ℕ → ZMod (p^R)) he
  rw [Nat.cast_mul, Nat.cast_pow (n:=D-t.1.val),hm, one_pow,mul_one] at hcast
  simpa using hcast.symm

end SiggPade

end

section

/-! Integer binomial moments and truncation in a prime-power quotient. -/
namespace SiggPade
open Finset

def truncBin (L : ℕ) (b : ℤ) (n : ℕ) : ℤ :=
  ∑ r ∈ range L, (n.choose r : ℤ) * b^r

private lemma shiftChoose (n r : ℕ) :
    (n.choose (r+1) : ℤ) * ((r:ℤ)+1) = (n.choose r : ℤ) * (n-r : ℤ) := by
  rcases le_or_gt r n with h|h
  · rw [← Nat.cast_sub h,← Nat.cast_add_one, ← Nat.cast_mul, ← Nat.cast_mul,
      Nat.choose_succ_right_eq]
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < r+1 by omega)]
    simp

private lemma singleChoose {α : Type} [Fintype α] (W f : α → ℤ) (n : α → ℕ)
    (C : ℤ) (hn : ∀ t, (n t:ℤ) = f t + C) (m : ℕ)
    (hv : ∀ r ≤ m, ∑ t, W t * f t ^ r = 0) :
    ∑ t, W t * ((n t).choose m : ℤ) = 0 := by
  induction m generalizing W with
  | zero => simpa using hv 0 le_rfl
  | succ m ih =>
    have hs : ∀ r ≤ m, ∑ t, W t * (f t+C-m) * f t ^ r = 0 := by
      intro r hr
      calc
        _ = ∑ t, (W t * f t ^ (r+1) + (C-m) * (W t * f t ^ r)) := by
          refine sum_congr rfl ?_
          intro t _
          ring
        _ = 0 := by rw [sum_add_distrib,← mul_sum,hv _ (by omega),hv _ (by omega)]; ring
    apply mul_right_cancel₀ (show (m:ℤ)+1 ≠ 0 by omega)
    rw [zero_mul,sum_mul,← ih _ hs]
    refine sum_congr rfl ?_
    intro t _
    rw [mul_assoc,shiftChoose,hn]
    ring

private lemma singleTrunc {α : Type} [Fintype α] (W f : α → ℤ) (n : α → ℕ)
    (C : ℤ) (hn : ∀ t, (n t:ℤ) = f t + C) (L : ℕ) (b : ℤ)
    (hv : ∀ r ≤ L, ∑ t, W t * f t ^ r = 0) :
    ∑ t, W t * truncBin L b (n t) = 0 := by
  simp only [truncBin,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro m hm
  rw [← sum_mul,singleChoose W f n C hn m (fun r hr => hv r (hr.trans (mem_range.mp hm).le)),
    zero_mul]

lemma multiTrunc {D T L : ℕ} (W : Box D → ℤ) (u : Fin 3 → ℕ) (b : Fin 3 → ℤ)
    (hv : ∀ I, (∀ i, I i ≤ T) → ∑ t, W t * moment u I t = 0)
    (S : Finset (Fin 3)) (I : Fin 3 → ℕ) (hI : ∀ i, I i + (if i ∈ S then L else 0) ≤ T) :
    ∑ t, W t * moment u I t * ∏ i ∈ S, truncBin L (b i) (raised u t i) = 0 := by
  induction S using Finset.induction_on generalizing I with
  | empty => simpa using hv I (by simpa using hI)
  | @insert i S hi ih =>
    let V (t : Box D) := W t * moment u I t * ∏ k ∈ S, truncBin L (b k) (raised u t k)
    calc
      _ = ∑ t, V t * truncBin L (b i) (raised u t i) := by
        refine sum_congr rfl ?_
        intro t _
        rw [prod_insert hi]
        unfold V
        ring
      _ = 0 := by
        apply singleTrunc V (fun t => ell u t i) (fun t => raised u t i) ((u i:ℤ)*D)
          (fun t => raised_eq u t i)
        intro r hr
        let I' := fun k => I k + if k = i then r else 0
        have hI' : ∀ k, I' k + (if k ∈ S then L else 0) ≤ T := by
          intro k
          by_cases hk : k = i
          · subst k
            simpa [I',hi] using (Nat.add_le_add_left hr (I i)).trans (by simpa using hI i)
          · simpa [I',hk] using hI k
        have hM (t : Box D) : moment u I' t = moment u I t * ell u t i ^ r := by
          simp only [moment,I',pow_add,prod_mul_distrib]
          congr 1
          rw [prod_eq_single i]
          · simp
          · intro k _ hk
            simp [hk]
          · simp
        rw [← ih I' hI']
        refine sum_congr rfl ?_
        intro t _
        rw [hM]
        unfold V
        ring

lemma truncBin_mod {p K L : ℕ} {b : ℤ} (hb : (p:ℤ)^K ∣ b) (n : ℕ) :
    (truncBin L b n : ZMod (p^(K*L))) = ((b:ZMod (p^(K*L)))+1)^n := by
  have hm : (b:ZMod (p^(K*L)))^L = 0 := by
    rw [← Int.cast_pow,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,pow_mul]
    exact pow_dvd_pow_of_dvd hb L
  simp only [truncBin,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    add_pow,one_pow,mul_one]
  let f (i : ℕ) := (n.choose i:ZMod (p^(K*L))) * (b:ZMod (p^(K*L)))^i
  have hcomm : ∀ i, (b:ZMod (p^(K*L)))^i * n.choose i = f i := fun _ => mul_comm _ _
  simp only [hcomm]
  rcases le_total L (n+1) with h|h
  · apply sum_subset (range_mono h)
    intro i _ hi
    have hle : L ≤ i := le_of_not_gt (mt mem_range.mpr hi)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    simp [hd,pow_add,hm]
  · symm
    apply sum_subset (range_mono h)
    intro i _ hi
    have hle : n+1 ≤ i := le_of_not_gt (mt mem_range.mpr hi)
    simp [f,Nat.choose_eq_zero_of_lt hle]

end SiggPade

end

section

/-! Exact vanishing of the binomial moments yields vanishing modulo p^(K L)
throughout each cluster of nodes x+j p^K. -/
namespace SiggPade
open Finset

theorem nearZero {D p K L : ℕ} {q u : Fin 3 → ℕ} {c : Box D → ℤ} {x T : ℕ}
    (hp : p.Prime) (_hp3 : p ≠ 3)
    (hq : ∀ i, (q i).Prime ∧ q i ≠ p ∧ q i ≠ 3)
    (hd : p^(K*L) ∣ 3*(q 0 ^ u 0 * q 1 ^ u 1 * q 2 ^ u 2)+1)
    (hv : ∀ I, (∀ i, I i ≤ T) → valF p q u c I x = 0)
    (I : Fin 3 → ℕ) (hI : ∀ i, I i+L ≤ T) (j : ℕ) :
    (p:ℤ)^(K*L) ∣ valF p q u c I (x+j*p^K) := by
  let W (t : Box D) := c t * (base p q t : ℤ)^x
  let b (i : Fin 3) := (q i : ℤ)^(wt p * (j*p^K))-1
  have hb (i : Fin 3) : (p : ℤ)^K ∣ b i :=
    raise_step hp ((Nat.coprime_primes (hq i).1 hp).mpr (hq i).2.1) j K
  have hv' : ∀ J, (∀ i, J i ≤ T) → ∑ t, W t * moment u J t = 0 := by
    intro J hJ
    rw [← hv J hJ]
    refine sum_congr rfl ?_
    intro t _
    unfold W
    ring
  have hz := multiTrunc (L := L) W u b hv' univ I (by simpa using hI)
  let A := ((3 : ZMod (p^(K*L)))^D)^(wt p * (j*p^K))
  have hpow (t : Box D) : (base p q t : ZMod (p^(K*L)))^(j*p^K) =
      A * ∏ i, (truncBin L (b i) (raised u t i) : ZMod (p^(K*L))) := by
    rw [raise_base hp hd,← pow_mul,mul_pow,← Finset.prod_pow]
    congr 1
    refine prod_congr rfl ?_
    intro i _
    rw [pow_right_comm,truncBin_mod (hb i)]
    simp [b]
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast := congrArg (Int.cast : ℤ → ZMod (p^(K*L))) hz
  have hh := congrArg (fun z => A*z) hcast
  rw [Int.cast_zero,mul_zero] at hh
  rw [← hh]
  unfold valF
  rw [Int.cast_sum,Int.cast_sum,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro t _
  unfold W
  simp only [Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_natCast,pow_add,hpow]
  ring

end SiggPade

end

section

namespace SiggPade
open Finset

variable {p d h D S T : ℕ} {q u : Fin 3 → ℕ}

theorem grow {c : Box D → ℤ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hq : ∀ i, (q i).Prime ∧ q i ≠ p ∧ q i ≠ 3)
    (hpos : ∀ t : Box D, 1 ≤ base p q t)
    (hdiv : p^(d-1) ∣ 3*(q 0 ^ u 0 * q 1 ^ u 1 * q 2 ^ u 2)+1)
    (hlift : 16*S*(40960*D) ≤ d-1)
    (hv : ∀ x < S, ∀ I : Fin 3 → ℕ, (∀ i, I i ≤ T) → valF p q u c I x = 0)
    (I : Fin 3 → ℕ) (hI : ∀ i, I i+40960*D ≤ T) (y : ℕ) :
    (p:ℤ)^(16384*D*S) ∣ valF p q u c I y := by
  let J := 32768*D
  have hs : S < p^(16*S) := calc
    _ < 2^S := Nat.lt_two_pow_self
    _ ≤ p^(16*S) := (Nat.pow_le_pow_left hp.two_le _).trans
      (Nat.pow_le_pow_right hp.pos (by omega))
  have hn : 2*(16384*D*S) ≤ Fintype.card (Fin S × Fin J) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    unfold J
    exact le_of_eq (by ring)
  have hbd : 16*S*(J-1)+2*S*J+16384*D*S ≤ 16*S*(40960*D) := by
    apply le_trans (b:=16*S*J+2*S*J+16384*D*S)
    · gcongr; omega
    · unfold J
      nlinarith
  have hmod := (pow_dvd_pow p hlift).trans hdiv
  refine extrapolate hp (node (16*S) p (S:=S) (J:=J)) (cluster_inj hs) hn
    (cluster_den hp hs) (base p q) (fun t => (base_mod hp hp3 hq t).1)
    (fun h t => (base_mod hp hp3 hq t).2 h) hpos (fun t => c t * moment u I t) ?_ y
  intro i
  exact (pow_dvd_pow (p:ℤ) hbd).trans
    (nearZero hp hp3 hq hmod (hv i.1.val i.1.isLt) I hI i.2.val)

end SiggPade

end

section

namespace SiggPade
open Finset
variable {p d h D S T J L : ℕ} {q u : Fin 3 → ℕ}

theorem box_card (D : ℕ) : Fintype.card (Box D) = D^4 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  ring

lemma baseBounds (hp : p ≤ 256) (hq : ∀ i, (q i).Prime ∧ q i ≠ p ∧ q i ≠ 3)
    (hq' : 3*(q 0*q 1*q 2) ≤ 2^19) (t : Box D) :
    1 ≤ base p q t ∧ base p q t ≤ 2^(5000*D) := by
  have hq₁ (i : Fin 3) := (hq i).1.one_lt.le
  have hw : wt p ≤ 256 := by unfold wt; split <;> omega
  unfold base
  rw [Fin.prod_univ_three]
  have h₀ := hq₁ 0
  have h₁ := hq₁ 1
  have h₂ := hq₁ 2
  constructor
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ (3^D*(q 0^D*q 1^D*q 2^D)) ^ wt p := by
      have ht := t.1.isLt.le
      have ht' (i : Fin 3) := (t.2 i).isLt.le
      gcongr <;> first | apply ht' | omega
    _ = (3*(q 0*q 1*q 2)) ^ (D*wt p) := by rw [pow_mul]; simp only [mul_pow]
    _ ≤ (2^19)^(D*wt p) := Nat.pow_le_pow_left hq' _
    _ ≤ 2^(5000*D) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma momentBound (hl : ∀ (t : Box D) i, |ell u t i| ≤ (2:ℤ)^(8*h))
    (hT : T = 4*h*(40960*D)) (hS : 1024*h^2 ≤ S)
    {I : Fin 3 → ℕ} (hI : ∀ i, I i ≤ T) (t : Box D) :
    |moment u I t| ≤ (2:ℤ)^(4096*D*S) := by
  unfold moment
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i : Fin 3, ((2:ℤ)^(8*h))^T := by
      apply prod_le_prod (by intros; positivity)
      intro i _
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hl t i) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (hI i))
    _ = (2:ℤ)^(8*h*T*3) := by
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_mul,← mul_assoc]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      rw [hT]
      nlinarith [Nat.mul_le_mul_left D hS]

lemma height (hD : D = 2^h) (hh : 100 ≤ h) (hl : ∀ (t : Box D) i, |ell u t i| ≤ (2:ℤ)^(8*h))
    (hT : T = 4*h*(40960*D)) (hS : 1024*h^2 ≤ S)
    (hB : ∀ t : Box D, base p q t ≤ 2^(5000*D))
    {c : Box D → ℤ} (hc : ∀ t, |c t| ≤ (2:ℤ)^(2048*D*S))
    {I : Fin 3 → ℕ} (hI : ∀ i, I i ≤ T) {x : ℕ} (hx : x ≤ 2*S) :
    |valF p q u c I x| ≤ (2:ℤ)^(16145*D*S) := by
  have hd : 4*h ≤ D*S := by
    have hpos : 1 ≤ D := hD.symm ▸ Nat.one_le_pow _ _ (by decide)
    exact le_trans (by nlinarith : 4*h ≤ S) (Nat.le_mul_of_pos_left S hpos)
  have hcount : (↑(Fintype.card (Box D)) : ℤ) ≤ (2:ℤ)^(D*S) := by
    rw [box_card]
    have hg : D^4 ≤ 2^(D*S) := by
      calc
        _ = 2^(h*4) := by rw [hD,pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hg
  have hterm (t : Box D) : |c t * moment u I t * (base p q t:ℤ)^x| ≤
      (2:ℤ)^(16144*D*S) := by
    have hv : (base p q t:ℤ)^x ≤ ((2:ℤ)^(5000*D))^(2*S) := by
      have hb : (base p q t:ℤ) ≤ (2:ℤ)^(5000*D) := by exact_mod_cast (hB t)
      exact (pow_le_pow_left₀ (by positivity) hb _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hx)
    rw [abs_mul,abs_mul,abs_pow,Nat.abs_cast]
    calc
      _ ≤ (2:ℤ)^(2048*D*S)*2^(4096*D*S)*((2:ℤ)^(5000*D))^(2*S) :=
        mul_le_mul (mul_le_mul (hc t) (momentBound hl hT hS hI t) (abs_nonneg _)
          (by positivity)) hv (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; ring
  unfold valF
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_card_nsmul _ _ _ (fun i _ => hterm i))
  rw [nsmul_eq_mul,card_univ]
  calc
    _ ≤ (2:ℤ)^(D*S)*2^(16144*D*S) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; ring

end SiggPade

end

section

namespace SiggPade
open Finset

variable {p d h D S T J L : ℕ} {q u : Fin 3 → ℕ}

private def pack (Y : ℕ) (hy : 0 < Y) (z : ℤ) (hz : |z| ≤ Y) : Fin (4*Y) :=
  ⟨(z+Y).toNat, by rw [abs_le] at hz; omega⟩

private lemma pack_inj {Y : ℕ} {hy : 0 < Y} {x y : ℤ} {hx : |x| ≤ Y} {hy' : |y| ≤ Y}
    (he : pack Y hy x hx = pack Y hy y hy') : x = y := by
  have ht := congrArg Fin.val he
  change (x+Y).toNat = (y+Y).toNat at ht
  rw [abs_le] at hx hy'
  omega

private lemma sizes (hD : 0 < D) (hS : 0 < S)
    (hrow : 8*(S*(T+1)^3) ≤ D^4) :
    Fintype.card (Fin S × (Fin 3 → Fin (T+1)) → Fin (4*2^(16145*D*S))) <
      Fintype.card (Box D → Fin (2^(2048*D*S))) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    box_card,show 4 = 2^2 by rfl,← pow_add,← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    _ < (2048*D*S*8)*(S*(T+1)^3) := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      have : 0 < D*S := by positivity
      nlinarith
    _ = (2048*D*S)*(8*(S*(T+1)^3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hrow

lemma outputSub (p : ℕ) (q u : Fin 3 → ℕ) (c c' : Box D → ℤ) (I : Fin 3 → ℕ) (x : ℕ) :
    valF p q u (c-c') I x = valF p q u c I x - valF p q u c' I x := by
  simp only [valF,Pi.sub_apply,sub_mul,sum_sub_distrib]

lemma pickCoeff (hD : 0 < D) (hS : 0 < S)
    (hrow : 8*(S*(T+1)^3) ≤ D^4)
    (hbnd : ∀ c : Box D → ℤ, (∀ t, |c t| ≤ (2:ℤ)^(2048*D*S)) →
      ∀ I : Fin 3 → ℕ, (∀ i, I i ≤ T) → ∀ x < S,
        |valF p q u c I x| ≤ (2:ℤ)^(16145*D*S)) :
    ∃ c : Box D → ℤ, c ≠ 0 ∧ (∀ t, |c t| ≤ (2:ℤ)^(2048*D*S)) ∧
      ∀ x < S, ∀ I : Fin 3 → ℕ, (∀ i, I i ≤ T) → valF p q u c I x = 0 := by
  let X : ℕ := 2^(2048*D*S)
  let Y : ℕ := 2^(16145*D*S)
  let v (r : Box D → Fin X) (t : Box D) : ℤ := (r t).val
  have hv (r : Box D → Fin X) (t : Box D) : |v r t| ≤ (2:ℤ)^(2048*D*S) := by
    dsimp [v]
    rw [Nat.abs_cast]
    exact_mod_cast (r t).isLt.le
  let g (r : Box D → Fin X) (j : Fin S × (Fin 3 → Fin (T+1))) : Fin (4*Y) :=
    pack Y (by unfold Y; positivity) (valF p q u (v r) (fun i => (j.2 i).val) j.1.val)
      (by rw [show (Y:ℤ) = 2^(16145*D*S) by simp [Y]]
          exact hbnd _ (hv r) _ (fun i => Nat.le_of_lt_succ (j.2 i).isLt) _ j.1.isLt)
  obtain ⟨r,r',hr,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (sizes hD hS hrow)
  refine ⟨v r-v r',?_,?_,?_⟩
  · intro h
    apply hr
    funext t
    apply Fin.ext
    exact Int.ofNat_injective (congrFun (sub_eq_zero.mp h) t)
  · intro t
    have hr₁ := (abs_le.mp (hv r t)).2
    have hr₂ := (abs_le.mp (hv r' t)).2
    have h₀ : 0 ≤ v r t := Int.natCast_nonneg _
    have h₁ : 0 ≤ v r' t := Int.natCast_nonneg _
    rw [Pi.sub_apply,abs_le]
    constructor <;> omega
  · intro x hx I hI
    rw [outputSub,sub_eq_zero]
    exact pack_inj (congrFun he (⟨x,hx⟩,fun i => ⟨I i,Nat.lt_succ_of_le (hI i)⟩))

end SiggPade

end

section

namespace SiggPade
open Finset
variable {p d h D S T J L : ℕ} {q u : Fin 3 → ℕ}

lemma rowAux (hh : 100 ≤ h) : 8*1024*196608^3*h^5 ≤ 2^h := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h₁ := Nat.pow_le_pow_left (show 100*(n+1) ≤ 101*n by omega) 5
    rw [mul_pow,mul_pow] at h₁
    have h₂ : (n+1)^5 ≤ 2*n^5 := by norm_num at h₁; omega
    rw [pow_succ 2 n]
    norm_num at ih ⊢
    omega

lemma rows (hh : 100 ≤ h) (hD : D = 2^h) (hS : S = 1024*h^2)
    (hT : T = 4*h*(40960*D)) : 8*(S*(T+1)^3) ≤ D^4 := by
  have hp : 1 ≤ h*D := by rw [hD]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ht : T+1 ≤ 196608*h*D := by rw [hT]; nlinarith
  calc
    _ ≤ 8*(S*(196608*h*D)^3) := by gcongr
    _ = (8*1024*196608^3*h^5) * D^3 := by rw [hS]; ring
    _ ≤ D*D^3 := Nat.mul_le_mul_right _ ((rowAux hh).trans_eq hD.symm)
    _ = _ := by ring

lemma chooseH (hd : 2^600 ≤ d) : ∃ h, 100 ≤ h ∧ 2^(6*h) ≤ d ∧ d < 2^(6*h+6) := by
  let h := Nat.log 2 d / 6
  have hn := Nat.le_log_of_pow_le (by decide) hd
  refine ⟨h,by dsimp [h]; omega,?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide) (show 6*h ≤ Nat.log 2 d from
      Nat.mul_div_le _ _)).trans (Nat.pow_log_le_self 2 (by omega))
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega))

lemma canLift (hh : 100 ≤ h) (hD : D = 2^h) (hd : 2^(6*h) ≤ d) (hs : S < D^4) :
    16*S*(40960*D) ≤ d-1 := by
  have hl : 16*S*(40960*D) < d := by
    calc
      _ ≤ 2^20*D^4*D := by
        have : 16*40960 ≤ 2^20 := by decide
        rw [show 16*S*(40960*D) = 16*40960*S*D by ring]
        gcongr
      _ = 2^(20+h*4+h) := by rw [hD,← pow_mul,← pow_add,← pow_add]
      _ < 2^(6*h) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ d := hd
  omega

lemma ellBound (hh : 100 ≤ h) (hD : D = 2^h) (hd : d < 2^(6*h+6))
    (hu : ∀ i, u i ≤ 9*d) (t : Box D) (i : Fin 3) :
    |ell u t i| ≤ (2:ℤ)^(8*h) := by
  have hx : 9*d*D ≤ 2^(8*h) := by
    calc
      _ ≤ 2^4 * 2^(6*h+6) * D := by gcongr; decide
      _ = 2^(4+(6*h+6)+h) := by rw [hD,← pow_add,← pow_add]
      _ ≤ 2^(8*h) := Nat.pow_le_pow_right (by decide) (by omega)
  have ha : (t.2 i).val ≤ 2^(8*h) :=
    (t.2 i).isLt.le.trans (hD.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hb := (Nat.mul_le_mul (hu i) t.1.isLt.le).trans hx
  have hb' : (u i:ℤ) * t.1.val ≤ (2:ℤ)^(8*h) := by exact_mod_cast hb
  have ha' : ((t.2 i).val:ℤ) ≤ (2:ℤ)^(8*h) := by exact_mod_cast ha
  have hz : 0 ≤ (u i:ℤ) * t.1.val := by positivity
  unfold ell
  exact abs_le.mpr ⟨by linarith only [hb', Int.natCast_nonneg ((t.2 i).val)],
    by linarith only [ha',hz]⟩

end SiggPade

end

section

/-! Unique factorization separates the bases and Vandermonde separates the coefficients. -/
namespace SiggPade
open Finset

private theorem ord_base {D p : ℕ} {q : Fin 3 → ℕ} (hq : ∀ i, (q i).Prime)
    (t : Box D) (r : ℕ) :
    (base p q t).factorization r =
      wt p * ((if 3 = r then t.1.val else 0) +
        ∑ i, if q i = r then (t.2 i).val else 0) := by
  have ht : ∀ i ∈ (univ : Finset (Fin 3)), (q i)^(t.2 i).val ≠ 0 :=
    fun i _ => pow_ne_zero _ (hq i).ne_zero
  have h3 : Nat.Prime 3 := by decide
  rw [base, Nat.factorization_pow, Nat.factorization_mul (by positivity)
    (prod_ne_zero_iff.mpr ht), Nat.factorization_prod ht, h3.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.finsetSum_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [(hq i).factorization_pow, Finsupp.single_apply]

theorem base_inj {D p : ℕ} {q : Fin 3 → ℕ} (hp : p.Prime)
    (hq : ∀ i, (q i).Prime ∧ q i ≠ p ∧ q i ≠ 3) (hin : Function.Injective q) :
    Function.Injective (base (D := D) p q) := by
  intro a b h
  have hw : 0 < wt p := by
    have := hp.two_le
    unfold wt
    split <;> omega
  have he (r : ℕ) := congrArg (fun n : ℕ => n.factorization r) h
  have he' (r : ℕ) : ((if 3 = r then a.1.val else 0) +
        ∑ i, if q i = r then (a.2 i).val else 0) =
      ((if 3 = r then b.1.val else 0) + ∑ i, if q i = r then (b.2 i).val else 0) := by
    have h1 := he r
    change (base p q a).factorization r = (base p q b).factorization r at h1
    rw [ord_base (fun i => (hq i).1), ord_base (fun i => (hq i).1)] at h1
    exact Nat.eq_of_mul_eq_mul_left hw h1
  apply Prod.ext
  · apply Fin.ext
    simpa only [(fun i => (hq i).2.2), ↓reduceIte, sum_const_zero, add_zero] using he' 3
  · funext j
    apply Fin.ext
    simpa only [(hq j).2.2.symm, hin.eq_iff, ↓reduceIte, zero_add, sum_ite_eq',
      mem_univ] using he' (q j)

theorem all_zero {D p : ℕ} {q u : Fin 3 → ℕ} {c : Box D → ℤ}
    (hp : p.Prime) (hq : ∀ i, (q i).Prime ∧ q i ≠ p ∧ q i ≠ 3)
    (hin : Function.Injective q)
    (hv : ∀ x : ℕ, x < D^4 → valF p q u c (fun _ => 0) x = 0) :
    c = 0 := by
  have hc : Fintype.card (Box D) = D^4 := by
    simp [Box]
    ring
  let e : Fin (D^4) ≃ Box D := (Fintype.equivFinOfCardEq hc).symm
  have hi : Function.Injective (fun j => (base p q (e j) : ℤ)) :=
    Int.ofNat_injective.comp ((base_inj hp hq hin).comp e.injective)
  have hh : (fun j => c (e j)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro i
    rw [e.sum_comp (fun t => c t * (base p q t : ℤ)^i.val)]
    simpa [valF, moment] using hv i i.isLt
  funext t
  obtain ⟨j,rfl⟩ := e.surjective t
  exact congrFun hh j

end SiggPade

end

section

namespace SiggPade

def SmallBound : Prop :=
  ∀ (p d : ℕ) (q u : Fin 3 → ℕ), p.Prime → p ≠ 3 → p ≤ 256 →
    (∀ i, (q i).Prime ∧ q i ≠ p ∧ q i ≠ 3) → Function.Injective q →
    3*(q 0*q 1*q 2) ≤ 2^19 → (∀ i, u i ≤ 9*d) →
    p^(d-1) ∣ 3*((q 0)^(u 0)*(q 1)^(u 1)*(q 2)^(u 2))+1 → d < 2^600

end SiggPade

end

section

/-! Doubling the interval of exact vanishing. -/
namespace SiggPade
open Finset

variable {p d h D S T : ℕ} {q u : Fin 3 → ℕ}

lemma vanishInt {v : ℤ} (hp : p.Prime) (hD : 0 < D) (hS : 0 < S)
    (hdv : (p:ℤ)^(16384*D*S) ∣ v) (hv : |v| ≤ (2:ℤ)^(16145*D*S)) : v = 0 := by
  by_contra h
  have hd : (p:ℤ)^(16384*D*S) ∣ |v| := by
    rcases le_total 0 v with h'|h'
    · rwa [abs_of_nonneg h']
    · rwa [abs_of_nonpos h',dvd_neg]
  have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hs : 16145*D*S < 16384*D*S :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide) hD) hS
  exact (Int.le_of_dvd (abs_pos.mpr h) hd).not_gt
    (hv.trans_lt ((pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2) hs).trans_le
      (pow_le_pow_left₀ (by norm_num) hp' _)))

lemma propagate {c : Box D → ℤ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hq : ∀ i, (q i).Prime ∧ q i ≠ p ∧ q i ≠ 3) (hin : Function.Injective q)
    (hpos : ∀ t : Box D, 1 ≤ base p q t)
    (hdiv : p^(d-1) ∣ 3*(q 0 ^ u 0 * q 1 ^ u 1 * q 2 ^ u 2)+1)
    (hh : 100 ≤ h) (hD : D = 2^h) (hd : 2^(6*h) ≤ d)
    (hb : ∀ S, 1024*h^2 ≤ S → ∀ I : Fin 3 → ℕ, (∀ i, I i ≤ 4*h*(40960*D)) →
      ∀ x ≤ 2*S, |valF p q u c I x| ≤ (2:ℤ)^(16145*D*S))
    (n : ℕ) (hn : n ≤ 4*h) (hS : 1024*h^2 ≤ S) (hmax : D^4 ≤ 2^n*S)
    (hv : ∀ x < S, ∀ I : Fin 3 → ℕ, (∀ i, I i ≤ n*(40960*D)) → valF p q u c I x = 0) :
    c = 0 := by
  induction n generalizing S with
  | zero =>
    rw [pow_zero,one_mul] at hmax
    exact all_zero (u:=u) hp hq hin (fun x hx => hv x (hx.trans_le hmax) _ (fun _ => Nat.zero_le _))
  | succ n ih =>
    by_cases hs : D^4 ≤ S
    · exact all_zero (u:=u) hp hq hin (fun x hx => hv x (hx.trans_le hs) _ (fun _ => Nat.zero_le _))
    rw [pow_succ 2 n,mul_assoc] at hmax
    apply ih (by omega) (S:=2*S) (by omega) hmax
    intro y hy I hI
    have hI' (i : Fin 3) : I i+40960*D ≤ (n+1)*(40960*D) := by
      rw [Nat.succ_mul n (40960*D)]
      exact Nat.add_le_add_right (hI i) _
    have hI'' (i : Fin 3) : I i ≤ 4*h*(40960*D) :=
      (hI i).trans (Nat.mul_le_mul_right _ (by omega))
    exact vanishInt (D:=D) (S:=S) hp (by rw [hD]; positivity)
      (lt_of_lt_of_le (by positivity) hS)
      (grow hp hp3 hq hpos hdiv (canLift hh hD hd (lt_of_not_ge hs)) hv I hI' y)
      (hb S hS I hI'' y hy.le)

theorem exponentBound : SmallBound := by
  intro p d q u hp hp3 hp' hq hin hq' hu hdiv
  by_contra! hd
  obtain ⟨h,hh,hlo,hhi⟩ := chooseH hd
  let D := 2^h
  let S := 1024*h^2
  let T := 4*h*(40960*D)
  have hD : 0 < D := by dsimp [D]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hB (t : Box D) := baseBounds hp' hq hq' t
  have hv {s : ℕ} (hs : S ≤ s) (c : Box D → ℤ) (hc : ∀ t, |c t| ≤ (2:ℤ)^(2048*D*s))
      (I : Fin 3 → ℕ) (hI : ∀ i, I i ≤ T) (x : ℕ) (hx : x ≤ 2*s) :
      |valF p q u c I x| ≤ (2:ℤ)^(16145*D*s) :=
    height rfl hh (ellBound hh rfl hhi hu) rfl hs (fun t => (hB t).2) hc hI hx
  obtain ⟨c,hc,hc',hv'⟩ := pickCoeff (T:=T) (p:=p) (q:=q) (u:=u) hD hS (rows hh rfl rfl rfl)
    (fun c h I hi x hx => hv le_rfl c h I hi x (by omega))
  apply hc
  have hmax : D^4 ≤ 2^(4*h)*S := by
    rw [show D^4 = 2^(4*h) by unfold D; rw [mul_comm, pow_mul]]
    exact Nat.le_mul_of_pos_right _ hS
  apply propagate hp hp3 hq hin (fun t => (hB t).1) hdiv hh rfl hlo _ (4*h) le_rfl le_rfl hmax hv'
  intro s hs
  exact hv hs c fun t => (hc' t).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hs))

end SiggPade

end

section

/-! Return to the two denominators. We use the minimal exponent argument
from @YizhiJiao (PR #171080) starting with the R1 criterion. -/
namespace SiggPade
open OMA.S_oeis_a356275

private theorem firstPower {a b m k : ℕ} (ha : 256 ≤ a) (hab : a < b)
    (hm : 0 < m) (h₁ : a^m ∣ (3*b+1)^k) (h₂ : b^k ∣ (3*a+1)^m)
    (hd : b ∣ 3*a+1) : False := by
  have hk' : k < 2*m := by
    by_contra! h
    have hl := Nat.le_of_dvd (show 0 < (3*a+1)^m by positivity) h₂
    have hu := Nat.pow_le_pow_right (by omega : 0 < b) h
    rw [pow_mul] at hu
    exact (Nat.pow_lt_pow_left (by nlinarith : 3*a+1 < b^2) hm.ne').not_ge (hu.trans hl)
  have ha' : a ∣ (3*b+1)^2 := by
    apply (Nat.pow_dvd_pow_iff hm.ne').mp
    rw [← pow_mul]
    exact h₁.trans (pow_dvd_pow _ hk'.le)
  obtain ⟨v,hv⟩ := hd
  have hv' : v ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left b h
    omega
  have he : (3*b+1)^2*v^2 = (3+v)^2 + a*(81*a+18*(3+v)) := by
    rw [← mul_pow,show (3*b+1)*v = 9*a+(3+v) by nlinarith]
    ring
  have hdv := dvd_mul_of_dvd_left ha' (v^2)
  rw [he] at hdv
  have := Nat.le_of_dvd (by positivity : 0 < (3+v)^2)
    ((Nat.dvd_add_iff_left (dvd_mul_right a _)).mpr hdv)
  nlinarith

theorem sorted {a b m k : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hm : 0 < m) (hk : 0 < k)
    (hi : ∃ z : ℤ, ((3:ℚ)+1/a)^m * (3+1/b)^k = z)
    (hsmall : ∀ d : ℕ, 2 ≤ a → a ≤ 256 → a < b → 1 ≤ d →
      b ∣ (3*a+1)^d → a^(d-1) ∣ 3*b+1 → ¬b ∣ (3*a+1)^(d-1) →
      (∀ p q : ℕ, a.factorization p * b.factorization q ≤
        (3*b+1).factorization p * (3*a+1).factorization q) →
      a.Coprime 3 → SmallBound → (a,b) ∈ pairs) : (a,b) ∈ pairs := by
  have hb := ha.trans hab
  have h := Sigg.necessary (by omega) (by omega) hm hk hi
  obtain ⟨h₁,h₂⟩ := (Sigg.cross a b m k (by omega) (by omega)).mp hi
  have hc := Nat.Coprime.of_dvd_right ((dvd_pow_self b hk.ne').trans h₂)
    (Nat.Coprime.pow_right m ((Nat.coprime_mul_right_add_right a 1 3).mpr (by simp)))
  have hc₁ : a.Coprime 3 := by
    apply Nat.Coprime.of_dvd_left ((dvd_pow_self a hm.ne').trans h₁)
    apply Nat.Coprime.pow_left
    simpa only [mul_comm 3 b] using
      ((Nat.coprime_mul_right_add_right 3 1 b).mpr (by simp)).symm
  have hlt : a < b := by
    refine lt_of_le_of_ne hab ?_
    rintro rfl
    simp at hc
    omega
  have hex : ∃ n : ℕ, b ∣ (3*a+1)^n :=
    ⟨m,(dvd_pow_self b hk.ne').trans h₂⟩
  let d := Nat.find hex
  have hdb : b ∣ (3*a+1)^d := Nat.find_spec hex
  have hd : 1 ≤ d := by
    by_contra! h'
    rw [show d = 0 by omega,pow_zero] at hdb
    simp at hdb
    omega
  have hprev : ¬ b ∣ (3*a+1)^(d-1) := Nat.find_min hex (show d-1 < d by omega)
  have he : (d-1)*k ≤ m := by
    by_contra! h'
    apply hprev
    apply (Nat.pow_dvd_pow_iff hk.ne').mp
    rw [← pow_mul]
    exact h₂.trans (pow_dvd_pow _ h'.le)
  have hda : a^(d-1) ∣ 3*b+1 := by
    apply (Nat.pow_dvd_pow_iff hk.ne').mp
    rw [← pow_mul]
    exact (pow_dvd_pow a he).trans h₁
  rcases le_total a 256 with hlow|hhigh
  · exact hsmall d ha hlow hlt (by omega) hdb hda hprev h hc₁ exponentBound
  exfalso
  by_cases hfirst : d = 1
  · exact firstPower hhigh hlt hm h₁ h₂ (by simpa [hfirst] using hdb)
  rcases le_or_gt d 10 with hsmall'|hbig
  · exact low hhigh hlt (by omega) hsmall' hdb hda
  · exact high hhigh hbig hdb hda

end SiggPade

end

section

/-! Modular powers and short integer relations. We check each supplied
multiplier independently of the search that found it. -/
namespace SiggPade.Fixed

variable {a p M x y z r R n : ℕ}


def advance (p m x : ℕ) : ℕ :=
  if Nat.ble p 16 then Nat.mod (Nat.pow x p) m
  else Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow x (Nat.div p 16)) m) 16)
      (Nat.pow x (Nat.mod p 16))) m

private theorem advance_spec (p m x : ℕ) :
    advance p m x ≡ x^p [MOD m] := by
  unfold advance
  split
  · exact Nat.mod_modEq _ _
  change (((x^(p/16))%m)^16 * x^(p%16))%m ≡ x^p [MOD m]
  have hh : (x^(p/16))^16 * x^(p%16) = x^p := by
    rw [← pow_mul,← pow_add,show p/16*16 + p%16 = p by omega]
  apply (Nat.mod_modEq _ _).trans
  exact (((Nat.mod_modEq (x^(p/16)) m).pow 16).mul_right (x^(p%16))).trans
    (by rw [hh])

def iter (p m x r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (Nat.mod (Nat.pow x (if p=2 then 2 else p-1)) m)
    (fun _ y => advance p m y) r

def exponent (p r : ℕ) := (if p=2 then 2 else p-1)*p^r

private theorem iter_spec (p : ℕ) (m x r : ℕ) :
    iter p m x r ≡ x^(exponent p r) [MOD m] := by
  induction r with
  | zero =>
    rw [exponent,pow_zero,mul_one]
    exact Nat.mod_modEq _ _
  | succ r ih =>
    have he : exponent p (r+1) = exponent p r * p := by
      rw [exponent,exponent,pow_succ,Nat.mul_assoc]
    rw [he,pow_mul]
    exact (advance_spec p m (iter p m x r)).trans (ih.pow _)

private theorem linear (M a n : ℕ) : ∃ v, (1+M*a)^n = 1+M*(a*n)+M*M*v := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨a*a*n+v*(1+M*a),by rw [pow_succ,hv]; ring⟩

private theorem lift (h : ∃ y, x = 1+p^(n+1)*y) :
    ∃ z, x^p = 1+p^(n+1+1)*z := by
  obtain ⟨y,rfl⟩ := h
  obtain ⟨v,hv⟩ := linear (p^(n+1)) y p
  exact ⟨y+p^n*v,by rw [hv,pow_succ,pow_succ]; ring⟩

private theorem high (he : Even (if p=2 then 2 else p-1))
    (hx : 1 ≤ x) (hd : p^(r+2) ∣ x+1) :
    x^(exponent p r) ≡ 1 [MOD p^(r+1)*p^(r+1)] := by
  have hsq : x^2 = 1+(x+1)*(x-1) := by
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [Nat.add_sub_cancel_left]; ring
  have hi (j : ℕ) : ∃ y, x^(exponent p j) = 1+p^(r+1+j+1)*y := by
    induction j with
    | zero =>
      obtain ⟨u,hu⟩ := he
      obtain ⟨v,hv⟩ := hd
      rw [exponent,pow_zero,mul_one,hu,← two_mul,pow_mul,hsq,hv,mul_assoc]
      obtain ⟨z,hz⟩ := linear (p^(r+2)) (v*(x-1)) u
      exact ⟨v*(x-1)*u+p^(r+2)*z,by rw [hz]; ring⟩
    | succ j ih =>
      rw [show exponent p (j+1) = exponent p j * p by
        rw [exponent,exponent,pow_succ,Nat.mul_assoc],pow_mul,
        ← Nat.add_assoc (r+1) j 1]
      exact lift ih
  obtain ⟨v,hv⟩ := hi r
  rw [hv, ← pow_add, Nat.add_assoc (r+1) r 1]
  rw [Nat.add_comm 1]
  exact Nat.ModEq.modulus_mul_add

def dist (M x : ℕ) : ℕ := min (x%M) (M-x%M)

private theorem dist_add (h : 0 < M) (x y : ℕ) :
    dist M (x+y) ≤ dist M x + dist M y := by
  have hx := Nat.mod_lt x h
  have hy := Nat.mod_lt y h
  unfold dist
  rw [Nat.add_mod]
  by_cases hs : x%M + y%M < M
  · rw [Nat.mod_eq_of_lt hs]
    omega
  · have he : (x%M+y%M)%M = x%M+y%M-M := by
      rw [Nat.mod_eq_sub_mod (by omega : M ≤ x%M+y%M), Nat.mod_eq_of_lt (by omega)]
    rw [he]
    omega

private theorem dist_mul (h : 0 < M) (x n : ℕ) : dist M (x*n) ≤ dist M x * n := by
  induction n with
  | zero => simp [dist]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact (dist_add h _ _).trans (Nat.add_le_add_right ih _)

private theorem dist_neg (h : 0 < M) (hz : x+y ≡ 0 [MOD M]) :
    dist M x = dist M y := by
  have hx := Nat.mod_lt x h
  have hy := Nat.mod_lt y h
  unfold Nat.ModEq at hz
  rw [Nat.zero_mod,Nat.add_mod] at hz
  unfold dist
  by_cases hs : x%M + y%M < M
  · rw [Nat.mod_eq_of_lt hs] at hz
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ x%M+y%M), Nat.mod_eq_of_lt (by omega)] at hz
    omega

private theorem reduce_pow {B x a : ℕ} (h : x ≡ 1+M*a [MOD M*M]) :
    x^B ≡ 1+M*(a*B) [MOD M*M] := by
  apply (h.pow B).trans
  obtain ⟨v,hv⟩ := linear M a B
  rw [hv,add_comm]
  exact Nat.ModEq.modulus_mul_add

private theorem reduce_mul {x y a b : ℕ} (h : x ≡ 1+M*a [MOD M*M])
    (h' : y ≡ 1+M*b [MOD M*M]) :
    x*y ≡ 1+M*(a+b) [MOD M*M] := by
  apply (h.mul h').trans
  rw [show (1+M*a)*(1+M*b) = M*M*(a*b) + (1+M*(a+b)) by ring]
  exact Nat.ModEq.modulus_mul_add

def residue (p r M x : ℕ) := iter p (M*M) x r

def delta (p r M x : ℕ) := residue p r M x / M

def measured (p r M x : ℕ) : Bool :=
  Nat.beq (residue p r M x) (1+M*delta p r M x)

private theorem delta_ok (hx : measured p r M x) :
    x^(exponent p r) ≡ 1+M*(delta p r M x) [MOD M*M] := by
  have hh : residue p r M x = 1+M*delta p r M x := Nat.eq_of_beq_eq_true hx
  rw [← hh]
  exact (iter_spec p _ _ _).symm

structure Data where
  a : ℕ
  p : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  l : ℕ
  m : ℕ
  n : ℕ

def verify (w : Data) (D r t : ℕ) : Bool :=
  let M := w.p^(r+1)
  let ok := measured w.p r M
  let g := fun x => dist M (t * delta w.p r M x)
  ok 3 && ok w.x && ok w.y && ok w.z &&
    decide (D * (g w.x*w.l + g w.y*w.m + g w.z*w.n) < g 3)

def value (w : Data) (i j k : ℕ) := w.x^i*w.y^j*w.z^k

structure Inputs (w : Data) (d i j k : ℕ) : Prop where
  hp : 1 < w.p
  hu : w.p < 256
  he : Even (if w.p=2 then 2 else w.p-1)
  hd : w.p^(d-1) ∣ 3*value w i j k + 1
  h₁ : i ≤ w.l*d
  h₂ : j ≤ w.m*d
  h₃ : k ≤ w.n*d
  hb : 1 ≤ 3*value w i j k

theorem descend {w : Data} {d i j k D r t : ℕ}
    (h : Inputs w d i j k) (hD : d ≤ D) (hc : verify w D r t) : d ≤ r+2 := by
  by_contra! hbad
  let M := w.p^(r+1)
  have hm : 0 < M := pow_pos (by have := h.hp; omega) _
  let a := delta w.p r M
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h₀,hx⟩,hy⟩,hz⟩,hbound⟩ := hc
  have hx' := reduce_pow (B := i) (delta_ok hx)
  have hy' := reduce_pow (B := j) (delta_ok hy)
  have hz' := reduce_pow (B := k) (delta_ok hz)
  have hh := reduce_mul (delta_ok h₀) (reduce_mul (reduce_mul hx' hy') hz')
  have hh' := high (r := r) h.he h.hb ((pow_dvd_pow w.p (by omega : r+2 ≤ d-1)).trans h.hd)
  rw [value,mul_pow,mul_pow,mul_pow,pow_right_comm w.x i,pow_right_comm w.y j,
      pow_right_comm w.z k] at hh'
  have hsum : a 3+(a w.x*i+a w.y*j+a w.z*k) ≡ 0 [MOD M] := by
    apply Nat.ModEq.mul_left_cancel' hm.ne'
    apply Nat.ModEq.add_left_cancel' 1
    rw [mul_zero,add_zero]
    exact hh.symm.trans hh'
  have hl := hsum.mul_left t
  rw [mul_zero, mul_add, mul_add, mul_add, ← mul_assoc t _ i,
      ← mul_assoc t _ j,← mul_assoc t _ k] at hl
  have hdist := dist_neg hm hl
  have hle : dist M (t*a 3) ≤ D *
      (dist M (t*a w.x)*w.l + dist M (t*a w.y)*w.m + dist M (t*a w.z)*w.n) := by
    rw [hdist]
    have hterm (x u v : ℕ) (hu : u ≤ v*d) :
        dist M (t*a x*u) ≤ D*(dist M (t*a x)*v) := by
      apply (dist_mul hm _ _).trans
      have h' := Nat.mul_le_mul_left (dist M (t*a x)) (hu.trans (Nat.mul_le_mul_left v hD))
      exact h'.trans (by rw [← Nat.mul_assoc, Nat.mul_comm _ D])
    rw [mul_add D, mul_add D]
    exact (dist_add hm _ _).trans (Nat.add_le_add
      ((dist_add hm _ _).trans (Nat.add_le_add (hterm _ _ _ h.h₁) (hterm _ _ _ h.h₂)))
      (hterm _ _ _ h.h₃))
  exact (not_lt_of_ge hle) hbound

end SiggPade.Fixed

end

section

/-! Verification rules for finite exclusion certificates. A row contains
a factorization with three distinct primes, possibly with zero exponents.
Each successful reduction shortens the box of possible exponents. -/

namespace SiggPade.Fixed
open OMA.S_oeis_a356275

variable {w : Data} {d i j k N : ℕ}

def Valid (w : Data) : Prop :=
  w.p.Prime ∧ w.p ∣ w.a ∧ w.p ≠ 3 ∧ w.p < 256 ∧
  (if w.p=2 then 2 else w.p-1)%2 = 0 ∧
  (w.x.Prime ∧ w.x ≠ w.p ∧ w.x ≠ 3) ∧
  (w.y.Prime ∧ w.y ≠ w.p ∧ w.y ≠ 3) ∧
  (w.z.Prime ∧ w.z ≠ w.p ∧ w.z ≠ 3) ∧
  w.x ≠ w.y ∧ w.x ≠ w.z ∧ w.y ≠ w.z ∧
  3*(w.x*w.y*w.z) ≤ 2^19 ∧
  w.l ≤ 9 ∧ w.m ≤ 9 ∧ w.n ≤ 9 ∧
  w.x^w.l*w.y^w.m*w.z^w.n = 3*w.a+1 ∧
  ¬ w.x^(w.l+1) ∣ 3*w.a+1 ∧ ¬ w.y^(w.m+1) ∣ 3*w.a+1 ∧ ¬ w.z^(w.n+1) ∣ 3*w.a+1

instance (w : Data) : Decidable (Valid w) := by unfold Valid; infer_instance

def box (g : ℕ → Bool) : ℕ → Bool
  | 0 => g 0
  | n+1 => g (n+1) && box g n

private lemma box_ok {g : ℕ → Bool} (h : box g N) (hi : i ≤ N) : g i := by
  induction N with
  | zero => exact (Nat.eq_zero_of_le_zero hi).symm ▸ (show g 0 from h)
  | succ n ih =>
    rw [box,Bool.and_eq_true] at h
    rcases hi.eq_or_lt with e|e
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

def entry (w : Data) (i j k : ℕ) : Bool :=
  let b := value w i j k
  let t := 3*b+1
  decide (w.a < b ∧ w.a^i ∣ t^w.l ∧ w.a^j ∣ t^w.m ∧ w.a^k ∣ t^w.n →
    (w.a,b) ∈ pairs)

def chain (w : Data) : List (ℕ × ℕ) → ℕ → Bool
  | [],D =>
    box (fun i => box (fun j => box (fun k =>
      entry w i j k) (w.n*D)) (w.m*D)) (w.l*D)
  | (r,t)::xs,D => verify w D r t && chain w xs (r+2)

theorem chain_ok {xs : List (ℕ × ℕ)} (h : Inputs w d i j k)
    (hc : chain w xs N) (hn : d ≤ N) : entry w i j k := by
  induction xs generalizing N with
  | nil =>
    have h₁ := h.h₁.trans (Nat.mul_le_mul_left w.l hn)
    have h₂ := h.h₂.trans (Nat.mul_le_mul_left w.m hn)
    have h₃ := h.h₃.trans (Nat.mul_le_mul_left w.n hn)
    rw [chain] at hc
    have ht := box_ok hc h₁
    have hu := box_ok ht h₂
    exact box_ok hu h₃
  | cons x xs ih =>
    obtain ⟨r,t⟩ := x
    rw [chain,Bool.and_eq_true] at hc
    exact ih hc.2 (descend h hn hc.1)

def Cond (a b : ℕ) : Prop := ∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q

def Correct (a : ℕ) : Prop :=
  ∀ b d : ℕ, 2 ≤ a → a < b → b ∣ (3*a+1)^d → a^(d-1) ∣ 3*b+1 →
    Cond a b → SmallBound → (a,b) ∈ pairs

private lemma force {a b q i l : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : Cond a b)
    (hq : q.Prime) (hb : q^i ∣ b) (hl : ¬ q^(l+1) ∣ 3*a+1) :
    a^i ∣ (3*b+1)^l := by
  have hui := (hq.pow_dvd_iff_le_factorization (by omega : b ≠ 0)).mp hb
  have hul : (3*a+1).factorization q ≤ l := by
    by_contra! h
    exact hl ((hq.pow_dvd_iff_le_factorization (by omega)).mpr h)
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero i (by omega : a ≠ 0))
    (by positivity)).mp
  intro p
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,Nat.mul_comm i,Nat.mul_comm l]
  exact (Nat.mul_le_mul_left _ hui).trans ((hc p q).trans (Nat.mul_le_mul_left _ hul))

private lemma split_b {b : ℕ} (hx : w.x.Prime) (hy : w.y.Prime) (hz : w.z.Prime)
    (he : w.x^w.l*w.y^w.m*w.z^w.n = 3*w.a+1) (hb : b ∣ (3*w.a+1)^d) :
    ∃ i j k, i ≤ w.l*d ∧ j ≤ w.m*d ∧ k ≤ w.n*d ∧ b = value w i j k := by
  rw [← he,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at hb
  obtain ⟨X,Y,hX,hY,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hX
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hx).mp hu
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hy).mp hv
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hz).mp hY
  exact ⟨i,j,k,hi,hj,hk,rfl⟩

theorem row_ok {xs : List (ℕ × ℕ)} (hw : Valid w) (hc : chain w xs (2^600)) :
    Correct w.a := by
  rintro b d ha hab hb hd hv hu
  obtain ⟨hp,hp',hp₃,hp₂,he,hx,hy,hz,hxy,hxz,hyz,hsize,hl,hm,hn,heq,h₁,h₂,h₃⟩ := hw
  obtain ⟨i,j,k,hi,hj,hk,rfl⟩ := split_b hx.1 hy.1 hz.1 heq hb
  have hdp : w.p^(d-1) ∣ 3*value w i j k+1 := (pow_dvd_pow_of_dvd hp' _).trans hd
  have h : Inputs w d i j k := ⟨hp.one_lt,hp₂,⟨_,show
    (if w.p=2 then 2 else w.p-1) = (if w.p=2 then 2 else w.p-1)/2 +
      (if w.p=2 then 2 else w.p-1)/2 by omega⟩,hdp,hi,hj,hk,by omega⟩
  let q : Fin 3 → ℕ := ![w.x,w.y,w.z]
  let u : Fin 3 → ℕ := ![i,j,k]
  have hq : ∀ t, (q t).Prime ∧ q t ≠ w.p ∧ q t ≠ 3 := by
    intro t
    fin_cases t
    · exact hx
    · exact hy
    · exact hz
  have hiq : Function.Injective q := by
    intro t s he'
    fin_cases t <;> fin_cases s <;> simp [q,hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm] at he' ⊢
  have hbu : ∀ t, u t ≤ 9*d := by
    intro t
    fin_cases t
    · exact hi.trans (Nat.mul_le_mul_right d hl)
    · exact hj.trans (Nat.mul_le_mul_right d hm)
    · exact hk.trans (Nat.mul_le_mul_right d hn)
  have hh := hu w.p d q u hp hp₃ hp₂.le hq hiq hsize hbu hdp
  have hentry := chain_ok h hc hh.le
  unfold entry at hentry
  apply of_decide_eq_true hentry
  refine ⟨hab,force ha hab hv hx.1 ?_ h₁, force ha hab hv hy.1 ?_ h₂,
    force ha hab hv hz.1 ?_ h₃⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _


def nextA (a : ℕ) := if Nat.beq (a % 3) 2 then a+2 else a+1

def sweep (hi : ℕ) : List (Data × List (ℕ × ℕ)) → ℕ → Bool
  | [],a => Nat.ble hi a
  | (w,xs)::rows,a =>
    Nat.beq w.a a && decide (Valid w) && chain w xs (2^600) && sweep hi rows (nextA a)

def Segment (lo hi : ℕ) := ∀ a : ℕ, lo ≤ a → a < hi → a%3 ≠ 0 → Correct a

theorem sweep_ok {lo hi : ℕ} (rows : List (Data × List (ℕ × ℕ)))
    (h : sweep hi rows lo) : Segment lo hi := by
  induction rows generalizing lo with
  | nil =>
    have h₀ : hi ≤ lo := Nat.le_of_ble_eq_true h
    intro a h₁ h₂
    omega
  | cons x rows ih =>
    obtain ⟨w,xs⟩ := x
    simp only [sweep,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hh,hw⟩,hx⟩,hs⟩ := h
    have he : w.a = lo := Nat.eq_of_beq_eq_true hh
    intro a h₁ h₂ h₃
    rcases h₁.eq_or_lt with rfl|h'
    · rw [← he]
      exact row_ok hw hx
    apply ih hs _ _ h₂ h₃
    unfold nextA
    split
    next hmod =>
      have : lo%3 = 2 := Nat.eq_of_beq_eq_true hmod
      omega
    omega

theorem Segment.join {a b c : ℕ} (h : Segment a b) (h' : Segment b c) :
    Segment a c := by
  intro x hx hy hz
  rcases lt_or_ge x b with hl|hl
  · exact h x hx hl hz
  exact h' x hl hy hz

end SiggPade.Fixed

end

section

namespace SiggPade.Fixed

set_option maxHeartbeats 2000000 in
theorem block0 : Segment 2 32 := by
  have seg0 : Segment 2 4 :=
    sweep_ok [
      (⟨2,2,7,5,11,1,0,0⟩,[(619,543885304644369509058138323509727874385503352552480689356230797517213245297512696564902402319594788524942673393916417039714897241756372213155348458256985448390483221335442656288489603072),(2,1)])] (by decide +kernel)
  have seg1 : Segment 4 5 :=
    sweep_ok [
      (⟨4,2,13,5,7,1,0,0⟩,[(619,1005183353848071989601702998042003345509065126549129574929936552034473613400370092867607084350403791160073050906189101212950556144384183644044174902889675114901449739912535172800056839313),(13,3217),(9,145),(6,17)])] (by decide +kernel)
  have seg2 : Segment 5 7 :=
    sweep_ok [
      (⟨5,5,2,7,11,4,0,0⟩,[(267,3228510298258268951443568503626881527330480590327147249129480699463436862292332985377735298564962008982471801815421525962892292224067782132336615098157952145182673670940389227037613757632),(4,1382)])] (by decide +kernel)
  have seg3 : Segment 7 8 :=
    sweep_ok [
      (⟨7,7,2,11,5,1,1,0⟩,[(441,4772276841491296927711602227654191160056714082711059845946420093375021566939774535768125431805483274560422401897913369308021079126612043430324776611164691570080744822684062744858637332294227403800211019743961083564410659240079017967393304742700807388415277514146299364867673598741512331002789052059590332612661435158747625485344651707359173868831977163769615321197784244939),(7,4911231),(2,227)])] (by decide +kernel)
  have seg4 : Segment 8 10 :=
    sweep_ok [
      (⟨8,2,5,7,11,2,0,0⟩,[(619,181558747744721332122582434334601257189068127118229866988140303547148569508507718229377671462223339039175735104987052671296137494199999648349025149489261398171820550515650441689609032287),(13,607),(8,95),(7,31)])] (by decide +kernel)
  have seg5 : Segment 10 11 :=
    sweep_ok [
      (⟨10,5,31,2,7,1,0,0⟩,[(267,12818369064046822684671120741212558905622033629244979915915014887839679419095502608282495837970531184051254292704548019642930666444002772722782054347893803810538836090094466684038182806159),(5,9284),(1,9)])] (by decide +kernel)
  have seg6 : Segment 11 13 :=
    sweep_ok [
      (⟨11,11,2,17,5,1,1,0⟩,[(358,70362911384215560140212543397124519353691724428813270062964818754384937777612999265147889930279039763064744160723896448885535488369748815851087581092393400864543096755408488915316273380372182816235065700723567749869951404128853610767761910491401604590540725350110057807308451219410944570860115623454310952850016563252917439061411638037014537691322226175214439624167952875117),(6,18973069),(2,734)])] (by decide +kernel)
  have seg7 : Segment 13 14 :=
    sweep_ok [
      (⟨13,13,2,5,7,3,1,0⟩,[(335,15764554313222627520237563943241497243269810925888205908902114447287906925978272770028465161264855067689847858664665377716162865583267339014707316096256228024135994699791223277509822230886517068067399775954015009072555101429946172509661060000880413820668796330572878188684054688454961887576000307625791891175724125800958383055692935252935324769252808133425847444402180814862),(6,46088452),(3,22162),(1,1)])] (by decide +kernel)
  have seg8 : Segment 14 16 :=
    sweep_ok [
      (⟨14,7,43,2,5,1,0,0⟩,[(220,4222332096303749307612169881614137491731411036768928513566106974553852194060858506740166675373892431897710927277932247549393664681200795121303483173039336118741237393381778262955536868043),(3,1016),(1,36)])] (by decide +kernel)
  have seg9 : Segment 16 17 :=
    sweep_ok [
      (⟨16,2,7,5,11,2,0,0⟩,[(619,543885304644369509058138323509727874385503352552480689356230797517213245297512696564902402319594788524942673393916417039714897241756372213155348458256985448390483221335442656288489603072),(2,1)])] (by decide +kernel)
  have seg10 : Segment 17 19 :=
    sweep_ok [
      (⟨17,17,2,13,5,2,1,0⟩,[(303,11424070790462568675122236338983726004471963153894432021921958786720592242990151409050265696946408277804912576706878393808240934132103219834136156239808272263905664323262696339823411991817348290866655674068135370513078490492797017165562038895957016397225145565831276426237912781569102092108529242424237764771588825780337611908119555720335924786096166736868490163632637523873),(5,12789502),(2,584)])] (by decide +kernel)
  have seg11 : Segment 19 20 :=
    sweep_ok [
      (⟨19,19,2,29,5,1,1,0⟩,[(291,22130137358336226202637942092856934248359929136825832584752283835981126918188577055442693155136872555879982086478672703758229812817920968625999271677353116761614981598436866317625963808392632070574239188953874499664249864069214204079451960809069977645033407982019161401587633966009023672371292881957677378007429432402426023389217691663003695530246756189330285647718776957868),(4,811628),(1,141)])] (by decide +kernel)
  have seg12 : Segment 20 22 :=
    sweep_ok [
      (⟨20,5,61,2,7,1,0,0⟩,[(267,18714514808526118348842222228456457114623666207736779603946511112438647876240219550668606856440878790900275313106500017800917358052734999415584521237224626549364319255883711609989844199997),(4,3122),(2,122)])] (by decide +kernel)
  have seg13 : Segment 22 23 :=
    sweep_ok [
      (⟨22,11,67,2,5,1,0,0⟩,[(179,16797967883812494044359072990108566783512033185294320902753963470114001255586887328831749513479879642661699105173861440990008451968132247545229168385718629945052898351042830181848741784196),(2,416),(1,53)])] (by decide +kernel)
  have seg14 : Segment 23 25 :=
    sweep_ok [
      (⟨23,23,2,5,7,1,1,1⟩,[(411,519221146560467192964289105905825914504416745410277147386973006110912468974474710071194917106864496008381643344585483158480366837656212584115828803714410994425962055514690838289749046042885303055993587249312156164426060493255677505622513293839938207208836431151997706978782540765752417543698570462878324324278375042584545332965390753999356237519915213067152531551421021502000706975975695482249042791831265230965914397318366000888265288377888921328388564841893337646583622830256636876406011678289404509193937580791105331684353285766749223438810329357082364786506),(7,18594805924),(3,247878),(2,356)])] (by decide +kernel)
  have seg15 : Segment 25 26 :=
    sweep_ok [
      (⟨25,5,2,19,7,2,1,0⟩,[(534,22191965959929780352960688068901641139590759840328266346024585018469463789282589375265006653639995001005598731557671648773576226431285146520496141767109651145782992041323035097547263767436124391369896508528060920135228507184180891522203983812654212416161614877230179619000915232722281491661777715010937434665401142195140866485454417437817118891028952138092937767121057867311),(9,1477979),(4,361)])] (by decide +kernel)
  have seg16 : Segment 26 28 :=
    sweep_ok [
      (⟨26,13,79,2,5,1,0,0⟩,[(167,12968536109369067790110430252394152794831487791471792202164832698272116490772734887443017550511945097503823457305192385346715201563129410207255147240872374449016514974177913327998954991929),(3,15342),(2,2160)])] (by decide +kernel)
  have seg17 : Segment 28 29 :=
    sweep_ok [
      (⟨28,7,5,17,2,1,1,0⟩,[(441,31385854048769256809194194498676516552736279412663553055105236663972752842597377547827528304392982860919262186539429430976318164885341916564334938853097053207055154984310383390923392242583373218337480596415850982599636017258605895295170396724136366473514558722435658104527701897250005118837247898602100060500487176526667615682397823849161764897305813004749371878908158829314),(8,27946285),(3,1420)])] (by decide +kernel)
  have seg18 : Segment 29 31 :=
    sweep_ok [
      (⟨29,29,2,11,5,3,1,0⟩,[(255,8585435116125346592552222588187748723533465999464252461606584347367277074876150922207774461464500163110692746097678968863326693357790515952044986879662563007684630526875908570191912939074880725578645460384542175032288463455188154051800227438842504103116645026118569874690440744220999003932009473360024402938915920314540342934925259683921949442935019725575801809327651352108),(4,14474728),(2,3315),(1,792)])] (by decide +kernel)
  have seg19 : Segment 31 32 :=
    sweep_ok [
      (⟨31,31,2,47,5,1,1,0⟩,[(250,35250885577976873682976921548118781948010848051170044331340350570646829791626382158305503765194483524503048521810521233377717177362871658732819815768281079927250155389442419399476878685336609350755621176848590204330172363822065533621150131908761768746684888553957694740174569559933885982447495003528149172805146227700093052997318325304863152616508607180694191676801690572732),(3,833629),(1,486)])] (by decide +kernel)
  exact seg0 |>.join seg1 |>.join seg2 |>.join seg3 |>.join seg4
    |>.join seg5 |>.join seg6 |>.join seg7 |>.join seg8 |>.join seg9
    |>.join seg10 |>.join seg11 |>.join seg12 |>.join seg13 |>.join seg14
    |>.join seg15 |>.join seg16 |>.join seg17 |>.join seg18 |>.join seg19

set_option maxHeartbeats 2000000 in
theorem block20 : Segment 32 62 := by
  have seg20 : Segment 32 34 :=
    sweep_ok [
      (⟨32,2,97,5,7,1,0,0⟩,[(619,135971326161092377264534580877431968596375838138120172339057699379303311324378174141225600579898697131235668348479104259928724310439093053288837114564246362097620805333860664072122400768),(2,1)])] (by decide +kernel)
  have seg21 : Segment 34 35 :=
    sweep_ok [
      (⟨34,17,103,2,5,1,0,0⟩,[(151,6101025124048360980144246130725197666426574930676066419990175961075279846605852411856567915416087892919400280660338935909094853841889320885389980189496981915979989722394430683326159110105),(2,1578),(1,133),(0,14)])] (by decide +kernel)
  have seg22 : Segment 35 37 :=
    sweep_ok [
      (⟨35,7,2,53,5,1,1,0⟩,[(441,27780650405624804858637031108213337977841102039893153859779444281229907822069243890656039954451951691426138273452573463977176067826754839379413852582753726490682668553842635843057942430771291430472985128603741833183360600593917095771142372626111110900585565923107861154179646129578739143699680320100269093390763213627171940304166730003644335494472664163890225806168937251563),(8,9907997),(3,2220)])] (by decide +kernel)
  have seg23 : Segment 37 38 :=
    sweep_ok [
      (⟨37,37,2,7,5,4,1,0⟩,[(238,486941231566704922959863957357601500540993234526674586782036094139798097474924434957756266951464578802932556727666656822052450244018798350226127178999307042277567795610523648318354486442236648627340434991407159417093123869828311279483230991903567914656184065587864299212736307212909037826587068236760021206103587036495847631853141707082241715169624278876507460260430436638028),(4,18490100),(1,177)])] (by decide +kernel)
  have seg24 : Segment 38 40 :=
    sweep_ok [
      (⟨38,19,5,23,2,1,1,0⟩,[(291,2516998012384335041952081767521972307006366843774060764706847453745593669981636600710846487522667032534537193965087954931026339006479589355023692570894711636541361739854157257346154892567807478896514924510652608926266210818390457577725992896490569334466273134847373305830908252007067004363922998492959979717642115418029018098111886211332702372860715574004095846594714536774),(4,758778),(1,134)])] (by decide +kernel)
  have seg25 : Segment 40 41 :=
    sweep_ok [
      (⟨40,5,11,2,7,2,0,0⟩,[(267,4871097592586650867256776103500537708657560845017029422534876410461362648502519704366584345993300589991651026272233571172132110929953605377848579677636551435550437956981713009288284889182),(4,1682),(2,57)])] (by decide +kernel)
  have seg26 : Segment 41 43 :=
    sweep_ok [
      (⟨41,41,2,31,5,2,1,0⟩,[(231,132338716193513800144771844163165885125857027601592068026272034778603296662250823889126724598017857268767564477345542188915289666132818192762800282243189011966148535772318779144683201172747126341875014393731032384164249484307736666190587867232738646005263898797317628001023602462672118564741575659624781814397231445057256693855895296656960189508213003323621831460174815901089),(4,103777105),(2,30057),(1,740)])] (by decide +kernel)
  have seg27 : Segment 43 44 :=
    sweep_ok [
      (⟨43,43,2,5,13,1,1,1⟩,[(342,95773853093127322903735760266736932960750996327170315267051986932043115250976885202351129305354075305373023811193712224837585830422475551026984749849813495914530360857059951617577855238537691413478846371959976060417609137266878277139797026670032150948608724869204823784759357961874896832811406296277355002826147228965538601512158865828494593396613807814733830866686748327120835223178266214732925469992252479863036874041598216139665928947951942828279688368937176426802037514371912957223942017442049200860636623220300136681323580995459873795254258122562580363712),(5,2736137437),(2,29090)])] (by decide +kernel)
  have seg28 : Segment 44 46 :=
    sweep_ok [
      (⟨44,11,7,19,2,1,1,0⟩,[(358,71762371913037529007471977388294475280421328066030764621239736410276948049969233198573063930911681197512206241530593069990322141266914480053338325610758370459713611141334297701043093334070865896724725311322026782725318012370430253497042086691658806664139962837238985408347215969418921079707191596997801573892682298201457021601241193598388545128521315845896506078071464404265),(5,1551005),(1,95)])] (by decide +kernel)
  have seg29 : Segment 46 47 :=
    sweep_ok [
      (⟨46,23,139,2,5,1,0,0⟩,[(137,25752631684576171798747196461108737987876823576503568752757679061107176759466264166097146329852517137256369613578824851633487944105322443065153903893021030434197209539941188703901420154607),(2,3952),(1,249)])] (by decide +kernel)
  have seg30 : Segment 47 49 :=
    sweep_ok [
      (⟨47,47,2,71,5,1,1,0⟩,[(223,313627242169378768963419503431401693777400007064003881932256895371632795128151072914415509997256404574265297153446760707667709297832442200362259452147816697792057953708379141169061926074098610441165871499262668752852006206709136563872057459200405390172677136629575026954048187058173998972852567085180685081816152904661636699901323420931392696331623016586385894471737307208495),(3,2623641),(0,31)])] (by decide +kernel)
  have seg31 : Segment 49 50 :=
    sweep_ok [
      (⟨49,7,2,37,5,2,1,0⟩,[(441,3233870910604607427398558305046637259859938022259526194187126020917697400935975635618699366067897999818086239455409605616731278992108089370894428218105280660980138021672153756811270435690546973745598423659610660007067951395209293006839400205311583780350417431553831197537028016732698875482929673986180174938020290348066325090378767355775583445504636357809601576054511916173),(7,2447660),(3,128),(2,128)])] (by decide +kernel)
  have seg32 : Segment 50 52 :=
    sweep_ok [
      (⟨50,5,151,2,7,1,0,0⟩,[(267,4216879177292209289739429620508007603083984552947403020031105210043257716387903836900150148179828235625267233372143390428220263157632786471510255750516638073577269096858799457550048828125),(0,1)])] (by decide +kernel)
  have seg33 : Segment 52 53 :=
    sweep_ok [
      (⟨52,13,157,2,5,1,0,0⟩,[(167,10333843583602446317679719500050925585836444783214193899397205571200081061355864692496617914969709506895585637202294372931733173000157107585405833501080305249406871105678101543772787528304),(2,612),(0,1)])] (by decide +kernel)
  have seg34 : Segment 53 55 :=
    sweep_ok [
      (⟨53,53,2,5,7,5,1,0⟩,[(216,10859604145355265885730264217855150201685003304342382008057939819752370630022230631373237575039830608463873465653610495792186077814596282647061392127977157333769524982637028766348388036302781706328278901855275608289039310824864346250099152351953225384088452980378949991158663876331389739298232922386296161807881660248905214945686239996154068118162648507204969701760049966085),(2,145370),(1,698)])] (by decide +kernel)
  have seg35 : Segment 55 56 :=
    sweep_ok [
      (⟨55,11,2,83,5,1,1,0⟩,[(358,33547219892751718236770324621678547178932922285579801776548600459126826354197864542005688385952966218233602239082454222386679107357686699601922352743518579362492680123266427240660535517554294744279085513033719520866826048746145173880618822544702874297903006861866414438106329901387546433242242139315395271519980047358384070846230801291587683204082304760687024923381771564595),(6,12091130),(2,295)])] (by decide +kernel)
  have seg36 : Segment 56 58 :=
    sweep_ok [
      (⟨56,7,13,2,5,2,0,0⟩,[(220,1383782952327353271200982673471921976002541993182289805619696849318583684018249204891915634484250776222653989269422993136491867907400682949024451651216356271160557092207413446204471478263),(4,16685),(3,2279),(1,25)])] (by decide +kernel)
  have seg37 : Segment 58 59 :=
    sweep_ok [
      (⟨58,29,5,7,2,2,1,0⟩,[(255,163291682244959426693783620177350066652430772967567207283601565515272128331267051890007417960280613038564478141315801867635871523205686557307146815326371706264457107522758008723465520348408662238479674561613767548839008974299014287760522418810420749258248290181558596820660518671308377754051519176838448163050012205008444629225911117188695348629533469084815834722252866304722),(4,6971126),(1,106)])] (by decide +kernel)
  have seg38 : Segment 59 61 :=
    sweep_ok [
      (⟨59,59,2,89,5,1,1,0⟩,[(210,39132689628457124008866515507480088000500385138589954126515148161808819865318503448542165523018295620758101678608719821986997329433126863703332545827914910861251628892538478661596349783290900592267224102593660721021071183026186570552894074570840883700752691902935889429546186933325528952593627472096085772731536756546378676075997268186277926870536031023540758789988708937599),(3,939417),(1,3141)])] (by decide +kernel)
  have seg39 : Segment 61 62 :=
    sweep_ok [
      (⟨61,61,2,23,5,3,1,0⟩,[(209,484262140026891481322252214636510913042436917093450468944538046953348443628931268326872043182751299224716506080464848476322895668771126365696850801663439791662330671565430386561335031729910606780381690353446065596457502894337331806240753684485674365647704536808924612764392597536383346050586854179835739655702699181026543799578043607861863957231831506434452845490670951492332),(3,751369),(2,205468),(1,2723),(0,39)])] (by decide +kernel)
  exact seg20 |>.join seg21 |>.join seg22 |>.join seg23 |>.join seg24
    |>.join seg25 |>.join seg26 |>.join seg27 |>.join seg28 |>.join seg29
    |>.join seg30 |>.join seg31 |>.join seg32 |>.join seg33 |>.join seg34
    |>.join seg35 |>.join seg36 |>.join seg37 |>.join seg38 |>.join seg39

set_option maxHeartbeats 2000000 in
theorem block40 : Segment 62 92 := by
  have seg40 : Segment 62 64 :=
    sweep_ok [
      (⟨62,31,11,17,2,1,1,0⟩,[(250,205102031828171513058603024189523139201670940374964921310807183456104220705219295653392545128033248419183953980037022083388429786701811039740759774440301725324459499991806292599025717642281694186595634233298398024360140133684906993680775205624359447984744594208954861895016982210438874448106425894721327933621094687796026092505818197457792930499270674464265531105010763440316),(3,398949),(1,530)])] (by decide +kernel)
  have seg41 : Segment 64 65 :=
    sweep_ok [
      (⟨64,2,193,5,7,1,0,0⟩,[(619,67985663080546188632267290438715984298187919069060086169528849689651655662189087070612800289949348565617834174239552129964362155219546526644418557282123181048810402666930332036061200384),(2,1)])] (by decide +kernel)
  have seg42 : Segment 65 67 :=
    sweep_ok [
      (⟨65,13,2,7,5,2,2,0⟩,[(335,102181189312967716615893080541302282579287589950408991773192419606770427547982601288603424204912558392799201233167590447140883076768281762037599959776989315502724245164399955277605489911792567914740073573013910349519940012471149330082474000296658268467218683362891043861195715058708310847463075767730074624580598270255445271625879422596386169301341334796770761452857421057908),(6,8071851),(2,1347)])] (by decide +kernel)
  have seg43 : Segment 67 68 :=
    sweep_ok [
      (⟨67,67,2,101,5,1,1,0⟩,[(204,95418662237943300793149100062540323125151247473611052266964522855157614423846193221950324990645868713991957545653501458369688547651760844471923126414374171675506055500123190260982482700632590340216942813103877763385823807333053500737868927953692284161198651933925848041315732833467692125714949440766634052275521456865474025915356305639082486359526935490307747301572621237640),(3,18793134),(1,1294),(0,47)])] (by decide +kernel)
  have seg44 : Segment 68 70 :=
    sweep_ok [
      (⟨68,17,5,41,2,1,1,0⟩,[(303,90568883898245830566425489622295833962620528458671823386173835568933263596823861055537143506046767123286934375340616734697765736790143788920389294761277108246102634447884512644164515661691887239403616715284603507354065797474317448462084684363755580142829055850531889021232999500990213899195016433433142544271231244433956614647462816030428119755608278022317599633020210808693),(4,379826),(2,3342),(1,200)])] (by decide +kernel)
  have seg45 : Segment 70 71 :=
    sweep_ok [
      (⟨70,7,211,2,5,1,0,0⟩,[(220,1515982376396151803946861639504849265192202594322264996363780928688003955593861778647682600956075927658727431652109277006467111591691067119929543161334061122984813412398053170691278644704),(3,710),(1,24)])] (by decide +kernel)
  have seg46 : Segment 71 73 :=
    sweep_ok [
      (⟨71,71,2,107,5,1,1,0⟩,[(201,42152281675298748706881940784039516568112026894097669808546150371272242022038025578181492205071528444634544059234417922335466917466582244422691013842442063541037166624728237887758109450386928319554113282771392599802353892646087067712413766352769156224787186683419619607537387457286420211452727045064840904216738301713292543535676316784410078632509375410390738939863595517844),(2,132327),(0,70)])] (by decide +kernel)
  have seg47 : Segment 73 74 :=
    sweep_ok [
      (⟨73,73,2,5,11,2,1,1⟩,[(300,200323459785188309524661136964162025358635840043615849310834787379885053694627655394875423398667885155430050573223024239313976757778410941762868808417258195359480554128645907715764062108198714880777285348673161416016139169906840111348109229744566514500813275696050199859460738321303301913477108173880106788013500555183916017352968455689532178057847474726647071897072328111169970411090529893855278236868859996297427517693406494299212883875670335388635724589199826510422642345576108854352660702443745256718449074715549511132422013646829772251702842289700890373732),(5,51906460334),(2,141278)])] (by decide +kernel)
  have seg48 : Segment 74 76 :=
    sweep_ok [
      (⟨74,37,223,2,5,1,0,0⟩,[(119,53025058174249375876728797532974965232979524853690597118530807182530233424381112103450108323239755715044095012651040983007812423326982189833620882819609290131180617279657141007187970774356),(1,1116)])] (by decide +kernel)
  have seg49 : Segment 76 77 :=
    sweep_ok [
      (⟨76,19,229,2,5,1,0,0⟩,[(145,1083332181169625624521436291781005716903383861841919692925849804071733821607967922684336984341603939744806351278468794354595616629545191702893378243719524046896057250099083051845713029554),(2,1854),(0,11)])] (by decide +kernel)
  have seg50 : Segment 77 79 :=
    sweep_ok [
      (⟨77,11,2,29,5,3,1,0⟩,[(358,44202926208629502616141683538096910562426825277709233138373434621576932647762505170856507868764025744401947171589850878538369435067195951925957327279046129632294211300292086595349547961145481921593047065000704046723618681550794454123380035669957119518059912251181306463264325189855753349102016902496785494911870628510570187240949015249793774013986025490302809326198050733346),(5,48373),(2,295)])] (by decide +kernel)
  have seg51 : Segment 79 80 :=
    sweep_ok [
      (⟨79,79,2,7,17,1,1,1⟩,[(295,1402109402079339693412556966398172591929616087847333297846065154166747883525131593666345213836393038287224225443929912059720437076622779678100448474190254270439749620137271317786988669645394604074888743477199842664667139875888367868993521043446401137399522250247986461497021663518034734402340663989192780354671731338985526015142552596865521784936183866187503989783732651329023780087218058273528590437837000676803310302330154377413239628033979887311794333663064944180794306023981175198922477383680569074079421934246914770513826441983601095730209859354151538694785),(4,113666264),(1,3869)])] (by decide +kernel)
  have seg52 : Segment 80 82 :=
    sweep_ok [
      (⟨80,5,241,2,7,1,0,0⟩,[(267,12266766700456779379085335247536271848980554219534566114253990517349736704428573858832558233753830569039355621300242764804560028342490327118287678593441991619535363078377598443084187846738),(4,2988),(1,13)])] (by decide +kernel)
  have seg53 : Segment 82 83 :=
    sweep_ok [
      (⟨82,41,13,19,2,1,1,0⟩,[(231,45080753420774106745887184937215297666724230213262352477353911943226028094370159796357648539630523962339113437423395973257439298405136701393663251040265429610359427672022468280910860533458629691346676092855621202513613064468141569272938696781803884612763021325605188659945130130608459495056692399124094863304237544425404652634284700735629103452548762392542175335289138494879),(3,2735290),(1,1626),(0,7)])] (by decide +kernel)
  have seg54 : Segment 83 85 :=
    sweep_ok [
      (⟨83,83,2,5,7,1,3,0⟩,[(194,63671357093170059094600472066894740096381058207547407997383772573538946908448743722015853340326212945626842248823956506745897135209262105449613554349591071315784928583312039905047728036225428261600056815306527520099662058576313969647424312544997209520761864171965164256307184079422473841752025906519575921334271345976379621503827877006424108183468707240862486530832407261785),(2,477399),(1,990)])] (by decide +kernel)
  have seg55 : Segment 85 86 :=
    sweep_ok [
      (⟨85,17,2,5,7,8,0,0⟩,[(151,596158769406909871510610801555592269435404376706962405725414105189172685339097771957214528407550716494378935871164471894393050518551340357592118640846059129150144075420052323466559622734),(2,3795),(1,38)])] (by decide +kernel)
  have seg56 : Segment 86 88 :=
    sweep_ok [
      (⟨86,43,7,37,2,1,1,0⟩,[(228,92821909101247004197737330153415455554231421466510010458541021346388002793754963968857784817593455398741253603298024410405595278940659328307949702784618565990331516348291127946933763618204595310612642649161049601957422742773301318811286267650719267291120498425594228771915363769128843994439914381837629449089029355567898150270763276543413387804972261676225683405046742968934),(3,1140520),(1,528),(0,28)])] (by decide +kernel)
  have seg57 : Segment 88 89 :=
    sweep_ok [
      (⟨88,11,5,53,2,1,1,0⟩,[(358,57929330122765841726677674068626613277090693694373356838676590752635017347052536889114107561383988281313472241762472879523012947312001584065437477669434583794835902084667106960954411652899811835218778624826827539249184115999540394549705370958179148230552560416815477716595010515860558656402142976917940555634108177194240365302103195344558794332632670503402715323967873718019),(6,12439630),(2,1165),(1,6)])] (by decide +kernel)
  have seg58 : Segment 89 91 :=
    sweep_ok [
      (⟨89,89,2,67,5,2,1,0⟩,[(191,98832175210764936185504998897620559008043412138198010073038067827327185136079636721306132046536924474179999724209394651192009396593581417630418584679828890435226002328367194550499392673310256198057459795686616177223185267397236310032135000726130564309847773206732955830009665472475349877675140393070462634593902409546043841273820263888951892918114755306402952225309297901494),(3,14233423),(1,2194)])] (by decide +kernel)
  have seg59 : Segment 91 92 :=
    sweep_ok [
      (⟨91,13,2,137,5,1,1,0⟩,[(335,179547276909345374276836734465625403426066047576473493483522413150928479773660608970966099427629408198972557976608590711509498902734904456538453574912452494148324058839112919172770533892592190000342444641958787179845147238312997425309259266322046956213055272289903128185830448607462102403947149577627993080296791544093047197119995129641775079622619698467739582873229447999101),(5,794064),(2,279),(1,1)])] (by decide +kernel)
  exact seg40 |>.join seg41 |>.join seg42 |>.join seg43 |>.join seg44
    |>.join seg45 |>.join seg46 |>.join seg47 |>.join seg48 |>.join seg49
    |>.join seg50 |>.join seg51 |>.join seg52 |>.join seg53 |>.join seg54
    |>.join seg55 |>.join seg56 |>.join seg57 |>.join seg58 |>.join seg59

set_option maxHeartbeats 2000000 in
theorem block60 : Segment 92 122 := by
  have seg60 : Segment 92 94 :=
    sweep_ok [
      (⟨92,23,277,2,5,1,0,0⟩,[(137,17396114574959077210106172980986939650030157508143399485954394958947721314919172126359091582756680886487859805560646908391211407001735369777531737423333091791737614942533926384483486670584),(1,251),(0,21)])] (by decide +kernel)
  have seg61 : Segment 94 95 :=
    sweep_ok [
      (⟨94,47,283,2,5,1,0,0⟩,[(111,4796610561721526751574813210570957623218653325252081870593367136622082296804883560830031026470820144460343618727568190987340211043764762674800328487740345256379370107351199171492785761326),(1,1073),(0,39)])] (by decide +kernel)
  have seg62 : Segment 95 97 :=
    sweep_ok [
      (⟨95,19,2,11,13,1,1,1⟩,[(437,66319965701637955597574169324734784365466665049713711319231718249760974960011616112507010733136676870018741020368203776057923606525624829765590919496231212277035009028603815943242970190101599305143542034595500386988489040397939805428557118184900617830418837694544696193578194751459173782989216347398980188585859878744814166815947468676582487409472800180093580946866044217570215729126720784318611951059189987744707465063867095368192506099396265149801721990181511690173464807522590723170095485370446414010713804041770434859243440835016598358264285807653265360409),(7,546478918),(2,1536)])] (by decide +kernel)
  have seg63 : Segment 97 98 :=
    sweep_ok [
      (⟨97,97,2,73,5,2,1,0⟩,[(187,29538396783629402236167177085460022609741836223989420152966542188004166767511683863592736571658829460399181264908581334273707936654620797654135717147477150044122610020974010656391210711198687444988100628435722391862608290676361931135745802266023736064967935909113190271162779541864975178933653578040657159575102574277781757256728047645480014237412494242374917050793515728915),(2,32461),(0,63)])] (by decide +kernel)
  have seg64 : Segment 98 100 :=
    sweep_ok [
      (⟨98,7,5,59,2,1,1,0⟩,[(441,15765079512196355757572108265911028704971485699814831228504895695458668876454787231486562519120177148575184073176734788298338938698288137527586318431595029548035887231212590058319512559708582969578507869273126034667805143295630983871320721869362290037788641104139869083437843565626772606734982995785275555582966560263811723920527214190505811345350555256706318746786225501250),(8,35716892),(3,2092),(2,151)])] (by decide +kernel)
  have seg65 : Segment 100 101 :=
    sweep_ok [
      (⟨100,5,7,43,2,1,1,0⟩,[(534,17782069995880619867541707314164480775300196491719262347868724663749404871630950701084553934098310001758364685191717389710933513868392235423293506692867480972960617047116235202539453683534706265786758790886554514802489798690291660118178574616916710716003331421054244554846778055039683887114533455198844794862195628467795868285464982484767038073414369137026369571685791015625),(0,1)])] (by decide +kernel)
  have seg66 : Segment 101 103 :=
    sweep_ok [
      (⟨101,101,2,19,5,4,1,0⟩,[(186,115699140368229610637094957133070275857228689917051695814465451956538200138213279094220311755137210452243443879864128988709006776021778680880823064435675046537655044409104288657800544260029417832601162843012643175746309466252049594078580488918183007145865353410790290284700895179862880349918356295991037266809667541083123652418124102225537403891403634049334135212364902759922),(2,595444),(1,8180)])] (by decide +kernel)
  have seg67 : Segment 103 104 :=
    sweep_ok [
      (⟨103,103,2,5,31,1,1,1⟩,[(278,2820178953149106151184221460676504694234177970246732323345856556172187278485577501473402173538259146406893589973428020659947802562074889361661691691721012939956817709543879564354705868947723268716780465928901178059111582294446268997641992567638666293162878859190759734604682936198011475487148501016117410077057257999852625033080135410727536718085944718552660541121044494604913828406463249548079827483195160389753159425819579941572881650732377048136404727596579579456208547057917349507789353488824888950280886330588725029077453458862080129781155256272376206023092),(4,9766983694),(2,85852)])] (by decide +kernel)
  have seg68 : Segment 104 106 :=
    sweep_ok [
      (⟨104,13,313,2,5,1,0,0⟩,[(167,5826807864490504115465315556187667380859767482860103230420110333200030869942183910876168187693742124333904195453346898890345121972739907243665668358066264240550716271846835153608762969216),(2,514)])] (by decide +kernel)
  have seg69 : Segment 106 107 :=
    sweep_ok [
      (⟨106,53,11,29,2,1,1,0⟩,[(216,82875421394516690653348352225964050604716244273875511827855507675501454449831439998000337691291233174057699823220411456203906133888737225884246348168123712639404713687312449375727945365322328383638812281804241438914479466351856400599064822759793211611310806898214357772900362824215138034686350524085619252029676209027932166328655109126732290793736518054480700593110322375017),(3,5805681),(1,1602),(0,45)])] (by decide +kernel)
  have seg70 : Segment 107 109 :=
    sweep_ok [
      (⟨107,107,2,7,23,1,1,1⟩,[(275,21362525495934252868853712978975716071391694491286404125986506276804668460498680277418205318539764148573472946836732209731801962686311899812249236693133419475183674354721179124009427443820289732590314522378991901186075695068837316382631640791389247747439994363692366285568551569156611119572425263797871022765213984716587826349484109258493959340315064244618842746661191632759005423495149788861430553773739219520919957287418666936030202695427429908923461058735399053505649334988265410657625217927517951842361598222200937712657504058674273069381760533778051887931),(4,4577723465),(2,721010)])] (by decide +kernel)
  have seg71 : Segment 109 110 :=
    sweep_ok [
      (⟨109,109,2,41,5,3,1,0⟩,[(183,233125096140106889095101611573061458031603930689577915268334884411183439073529850198061590853407166067009404821802808114996392986844470107085783359638924526172113576498430944811211885175201583849032808714978172211369245463606661245909527004027075065575881864549850940667753454412779595046696235312309726072382232170437860000784968941525409643972260813829547581477753371879209),(2,373368),(1,2058)])] (by decide +kernel)
  have seg72 : Segment 110 112 :=
    sweep_ok [
      (⟨110,11,331,2,5,1,0,0⟩,[(179,42135985315831359361397883727613863787466618719178368007091951092496842634607500277542009016835824947500858058894798173076372317088372665196423349674312971261967482653185781600438171506),(2,587),(1,103)])] (by decide +kernel)
  have seg73 : Segment 112 113 :=
    sweep_ok [
      (⟨112,7,337,2,5,1,0,0⟩,[(220,1494639570069725579707015129187562555972989604813019221667087556690949438581065605941176127526527470932238767830229911230637101230374691634585993087942531008061423368772395351669019857893),(3,1646),(2,274)])] (by decide +kernel)
  have seg74 : Segment 113 115 :=
    sweep_ok [
      (⟨113,113,2,5,17,2,1,1⟩,[(272,132655964390510066654090899201933516367447508887044968399543513829145683597965561222961486724100870636231300749441452122608058996759599075293542252939230463972608214514206707387542336688871122575902255973709029805911152720758351720564530206014875935667662968643539372366410132734731026834048932892792919571290495074349139523456630711030221727733682403966128751690537996587830175082158113579551548768254015494788338492956750374236722291780014335712201069455820843042896305744307421887032494269634686217839713205194130693276140468285762416785292608401402731754961),(4,14013726637),(1,6479)])] (by decide +kernel)
  have seg75 : Segment 115 116 :=
    sweep_ok [
      (⟨115,23,2,173,5,1,1,0⟩,[(274,74254662555591509715770565561420963598956968040234543426677096557067908590570539780754517630393352542732820086783583364067100467061458595833096291578798576950298834455293172545185446206124078096978541773868192711221141603951521976042863865781488326538714935314326839061068653943395437189929337070547702035545217250725612670858963949968242642586719504033262988628256213412235),(4,4562111),(1,200)])] (by decide +kernel)
  have seg76 : Segment 116 118 :=
    sweep_ok [
      (⟨116,29,349,2,5,1,0,0⟩,[(127,14152164110612951042984271838850152858308538204735114387018378164243725700127155840041289391046424015676231485215602394608616857532864733970865094584094028627074784376738938070142929398218),(1,824),(0,12)])] (by decide +kernel)
  have seg77 : Segment 118 119 :=
    sweep_ok [
      (⟨118,59,5,71,2,1,1,0⟩,[(210,38968897851797684991916832427263913514181710980612625162297195586679758555540517058216735130497128751875757658431207422841064874905383967879430422890992987440375676684597738145797558722818631789565108748171105868867962260459628159271227989480245704629961180150243533015917348914724601070115766302346400226174861031260786294995589596637715244299392677917941794324853009643363),(2,17647),(1,1590)])] (by decide +kernel)
  have seg78 : Segment 119 121 :=
    sweep_ok [
      (⟨119,17,2,179,5,1,1,0⟩,[(303,5662861684500674124504001604736049547625903239754631328841815482907205544097928424030922096247932567404113008019295731720952326158346801859219792072712071206770937211049300666769465418209919269669400489415258998986663226090958145383109658909725504366423372133956859282974594748557765467240616927600650988623850637344239851720580330622000328824065653907746155024380327847578),(4,455977),(1,38),(0,4)])] (by decide +kernel)
  have seg79 : Segment 121 122 :=
    sweep_ok [
      (⟨121,11,2,7,13,2,1,1⟩,[(537,164092372658738459889380492660062713699924026725069597797258149635395006943597772986545518991935757239106324693792351367099074165529426315275580189807646223252326882295588463054469942399308343016855002626568301961821133451902508794544484996349792756841267144667000477412947082281122683339365991858476757624130450408226287469650302772151203584992030835341945984761273717047572096932231709350275304649701932989634591646528956525938389761593843749953175883316207309936925405001551726867005644954978548584137213138655564569806620486312751620386760857447441209707592),(9,5102901423),(5,678780),(4,50339)])] (by decide +kernel)
  exact seg60 |>.join seg61 |>.join seg62 |>.join seg63 |>.join seg64
    |>.join seg65 |>.join seg66 |>.join seg67 |>.join seg68 |>.join seg69
    |>.join seg70 |>.join seg71 |>.join seg72 |>.join seg73 |>.join seg74
    |>.join seg75 |>.join seg76 |>.join seg77 |>.join seg78 |>.join seg79

set_option maxHeartbeats 2000000 in
theorem block80 : Segment 122 152 := by
  have seg80 : Segment 122 124 :=
    sweep_ok [
      (⟨122,61,367,2,5,1,0,0⟩,[(104,18904756871613057875401876644755942983496456749404376408774509185050644808202910570472383268091871443619786033705376577054716738908474849367666537841052980235317872114593942312971467301627),(1,3060),(0,10)])] (by decide +kernel)
  have seg81 : Segment 124 125 :=
    sweep_ok [
      (⟨124,31,373,2,5,1,0,0⟩,[(125,46566580899379017438510639922784589560338768488063022914702715300821687949637231170060189007409748331745885459491393292429983366619167625642707329601689997086864460551832271108874036346158),(1,142),(0,18)])] (by decide +kernel)
  have seg82 : Segment 125 127 :=
    sweep_ok [
      (⟨125,5,2,47,7,3,1,0⟩,[(534,72068364433190140769407103469470587369967565093015579077863805637555189836430015761871953075264789585910840306461401848098264463900878429303709370133694032599139343987999923433480028917051577876109027995192228880114054451160104587732690754165978039599276096808531767737050343140832376780709444314523290423188692039882927852931842879161558804015207042325561814812336066075812),(10,19431112),(4,1021)])] (by decide +kernel)
  have seg83 : Segment 127 128 :=
    sweep_ok [
      (⟨127,127,2,191,5,1,1,0⟩,[(177,23940493062800907637822346716332167790967658907684531947459710383644964470528686735306180565523949477951508234655226866875493350293478969193622445286796933825357572939553114284798345797162136539046139827590839452489933614071824171628553259975657996691116032719349843339672782984134887528736092629449082681399838552395175378148920491061779619943626238315925705371276041684964),(2,1772871),(1,8086)])] (by decide +kernel)
  have seg84 : Segment 128 130 :=
    sweep_ok [
      (⟨128,2,5,7,11,1,1,1⟩,[(1859,20320281907957930425720494216672304465915435224643134636074671083983572005239227346316856314688934776548384270177677901228082472502375231372162675420781135921000629054657969117950790461517581378659263688777051051610511477497225760825239195118002148703310274822893232211702697302469170626811019884070853531506508408397304906652002541789443489814351316413007296964958200702668384331508685700297171538097435222685328927181508719841555497166384360971774956766445850082961060740408355723371410122809287089873862317797920545700973117496377414891798806485488864050126),(38,135037297947),(24,5369409),(19,190289),(16,18373)])] (by decide +kernel)
  have seg85 : Segment 130 131 :=
    sweep_ok [
      (⟨130,13,17,23,2,1,1,0⟩,[(335,144412258693510218921425496914561386115114982445601967998316388244564168121657064780543075321497759690120929002967110635159201994684204060670341384714493141944741132502593600803068825819471140014363231164002268662418789079135582462750897976411796141738866558659880013019654343723474122070606355681438814931397889045244977025391107358036616793925891051549850124536999511581336),(5,2764888),(2,1254),(1,149)])] (by decide +kernel)
  have seg86 : Segment 131 133 :=
    sweep_ok [
      (⟨131,131,2,197,5,1,1,0⟩,[(176,515003447266119339331847571345165069923662253327555678968494321537871167377725795757585888946979488806200084232398425769082007824758214483380363029074940060117733233391287117388132420802895795454829926005509534707703269315398426789251654218382232792008011490836121638323993150234411908559433060508547970983527931123005004370920163386477659223222823246408802618004763814090102),(2,826670),(0,85)])] (by decide +kernel)
  have seg87 : Segment 133 134 :=
    sweep_ok [
      (⟨133,19,2,5,7,4,2,0⟩,[(291,24448864966616074920654772137006813914029399678484899897036246901747219927310964035976441452209341753506037733289886471926829609084917939947135909936478746985556989712382772848388820631756769566824881384347177194790104390484532413448970137583748154662647455964683925299780175996859570393883371014847713639242792357367596242317935041918880251419455428894579023437309419753576),(4,1921883),(2,2811)])] (by decide +kernel)
  have seg88 : Segment 134 136 :=
    sweep_ok [
      (⟨134,67,13,31,2,1,1,0⟩,[(204,187831191598882106896216945790052325386407473501796924114367898112360530402922901552531700320893798511698166756024412563459180850612613388090177789468608955679684512329947406222992222191789214113570599354270575139451311920635452385892501721797959260876703701489928559490522579004081460581001014459814221964164602053486251811782745008186157643807639699363520965261370733732565),(3,10600543),(1,2180),(0,56)])] (by decide +kernel)
  have seg89 : Segment 136 137 :=
    sweep_ok [
      (⟨136,17,409,2,5,1,0,0⟩,[(151,3596677324653526817640486406158247594196574558124589585468948275878623393783987389449722886518974480249107992310932235755211117225001344503543325373028328428323744798157779463199300368560),(2,2664),(1,63)])] (by decide +kernel)
  have seg90 : Segment 137 139 :=
    sweep_ok [
      (⟨137,137,2,103,5,2,1,0⟩,[(174,2044092157812253618160117308975233520302977246552050302948553669944142432871356527719479112503494280930360663635373951457377215416148248989595498058433515614087997651185646878523011002420438557314633521451425083725300706243829407560023243189033112949399062059688212939518319537637465702040863635989745185590694788354788813089103565799834321605539126152759008816271985057728),(3,212358662),(1,12265),(0,44)])] (by decide +kernel)
  have seg91 : Segment 139 140 :=
    sweep_ok [
      (⟨139,139,2,11,19,1,1,1⟩,[(261,2948549811543034137737759155567150889572386703451613898925997964516965177513186349902445108594561429056910781531226976124690104192019605994681263685900441266310299254086419518885671791159677274048782232157254231166956652857182616996845149639684569834155892207698613702444941196183017766407396794088781753722880688170662408211131811203784481756979824437127213785761333230955170105100291334062102503412544556239049042778443974125004390873614702487670109131272758830232843298777759471286200846238633316575740991041293547898075162347177974403661386438214070951756944),(4,33080966846),(1,17082)])] (by decide +kernel)
  have seg92 : Segment 140 142 :=
    sweep_ok [
      (⟨140,7,421,2,5,1,0,0⟩,[(220,4627014065605337548926770035619164225743565053271925057267939711845666741068117573012602871143170172351094802048704678826146440381401814738353455576625510382571618408434024414517588947889),(3,1125),(2,96),(1,47)])] (by decide +kernel)
  have seg93 : Segment 142 143 :=
    sweep_ok [
      (⟨142,71,7,61,2,1,1,0⟩,[(201,9653275066331829673156622075556313981951829084943358852438215055925733549329961909787571522380422511083092803561681106370302005853146441193723906978703203430279117403957651172662498272193875007787356628470404697118856484621344259230770097829787441663989986563364400419142894347218550080266888375627983049378129793140723636748554301511597449145415349346740738313239410562367),(3,9545451),(1,1333),(0,10)])] (by decide +kernel)
  have seg94 : Segment 143 145 :=
    sweep_ok [
      (⟨143,13,2,5,43,1,1,1⟩,[(502,185321843765342515373601804915015382972175090941562210838089951531761653270705929915810160091019906062731229378308969967605522912114900891631988573316153537555922529255409500087674724854534155391640268780667317925169055669505618283471086087150369858779011096322534947726838309728707573542328347765539225077275837893464942928487397585094433698860223173492790977868961251646980584687956784505392994410053403542981623729529430555408642149022627652056087316084632636044423133366183536151644699098986301695648772520135441087399185745141332491842832714890475396047580),(7,625611672),(3,21862)])] (by decide +kernel)
  have seg95 : Segment 145 146 :=
    sweep_ok [
      (⟨145,29,2,109,5,2,1,0⟩,[(255,61139324771174359934973495354576818897883700146203491152444644302786373667039547052335661954156541449399028946303788475933415178692268580053678597435892354668448740507062458110026936311083185579004483118003705885548713118015507656244299200697871856282660064654624534169771886412557159229746683342764019621595385240782808118617622453069834382868004290882545666485418368763359),(4,10644391),(2,22521)])] (by decide +kernel)
  have seg96 : Segment 146 148 :=
    sweep_ok [
      (⟨146,73,439,2,5,1,0,0⟩,[(100,54139912649909551805232595210815617953302018768537228448429181112767686262737116805410097682298684257747662435399774184761485746622328922671274071038078057720057498783309071489635097905903),(1,4392),(0,12)])] (by decide +kernel)
  have seg97 : Segment 148 149 :=
    sweep_ok [
      (⟨148,37,5,89,2,1,1,0⟩,[(238,455376417620197783617518250705968644514794930699203603662212495517268544414973259501184221431324020721414784266645956231933850524098375711362793709900301540536872740601774421310347506521460101864773401013846802015519030406971530164571667608850352150947400165986376339027665791197631062213348901586736469521820039927810536073362328101864375432932001494408992095061099965428747),(2,41915),(1,352)])] (by decide +kernel)
  have seg98 : Segment 149 151 :=
    sweep_ok [
      (⟨149,149,2,7,5,6,1,0⟩,[(171,39293979271130899833431954312657837936704729514917772434097504788992455681567652289316800000069084722447731282302082040484096306308726061066081543729978269598607920721487855209874654955937207076618436227478167899540562401498012657221145224995722159950735131621806661374976537506372397836128439882106056934289985898662198929385207743535479748225015416330238256338697512364638),(2,3305401),(1,7290)])] (by decide +kernel)
  have seg99 : Segment 151 152 :=
    sweep_ok [
      (⟨151,151,2,227,5,1,1,0⟩,[(171,145457000029277303138479139035494746279439874739780817535429698663717162629768522166870998697548383978023192478874508152308823587153065984213356641305014497290162569080974062849750351544918719920657591252779020783048366152359768651452208503890791831683426009877233071280098071772181238084838256808255801401592483567949916758619911314594193590133206557482955479281236013623818),(2,3368565),(0,46)])] (by decide +kernel)
  exact seg80 |>.join seg81 |>.join seg82 |>.join seg83 |>.join seg84
    |>.join seg85 |>.join seg86 |>.join seg87 |>.join seg88 |>.join seg89
    |>.join seg90 |>.join seg91 |>.join seg92 |>.join seg93 |>.join seg94
    |>.join seg95 |>.join seg96 |>.join seg97 |>.join seg98 |>.join seg99

set_option maxHeartbeats 2000000 in
theorem block100 : Segment 152 182 := by
  have seg100 : Segment 152 154 :=
    sweep_ok [
      (⟨152,19,457,2,5,1,0,0⟩,[(145,3987177827445237229398095154504927732489024343766200658194413342444685916058508290746250001514803860884284236158031761093566229153743738725475861600985393690518191139663689453139703833430),(2,4803),(1,110),(0,15)])] (by decide +kernel)
  have seg101 : Segment 154 155 :=
    sweep_ok [
      (⟨154,11,463,2,5,1,0,0⟩,[(179,1303504143223029164747079095483315825695852388911045182047652249127253830040036773493501691807957959642750374207981298387648760127988407012117382045498279320232937463079523421749150586273),(2,798),(1,72)])] (by decide +kernel)
  have seg102 : Segment 155 157 :=
    sweep_ok [
      (⟨155,31,2,233,5,1,1,0⟩,[(250,5976530079001734988819214781088655854983217875844920200508423098922731899579851038851156013183942571516631745693182393051683875299228395744389856288312689788127772708486275651936539377140554220839452555059207237681453613475464584519989418379712188668701685769051000422443118559477901836369181415501735023277163380169540413954706894293314380385577937996030380569969659664065),(3,740278),(1,221)])] (by decide +kernel)
  have seg103 : Segment 157 158 :=
    sweep_ok [
      (⟨157,157,2,59,5,3,1,0⟩,[(169,11873251237651951709929588986999421429965769582942363533986169647888048106859331584567092145973235296403353182188353329609727635964152076431684037630162951123518856409183768245787475711614963340783968570103220683681533091822002519425514397161089700024552936849604298501463436796456884574523371493731426006377287646043639275656703611982325527153364199197864749011986530128913),(2,1476289),(1,15782),(0,111)])] (by decide +kernel)
  have seg104 : Segment 158 160 :=
    sweep_ok [
      (⟨158,79,5,19,2,2,1,0⟩,[(196,39750103583847940935727954040877829136629599773497155323440505014813389823812569593500594847692949589857840959318683037835779640206742197913832110736860039473312764315634298330360526665122971585061217505400958925363264173866556911993929930291185981315119830109170564448082515225132881679118511165939234313990944548588401421083886550964852986450592755342614819540565667788697),(3,35663644),(1,3398),(0,40)])] (by decide +kernel)
  have seg105 : Segment 160 161 :=
    sweep_ok [
      (⟨160,5,13,37,2,1,1,0⟩,[(534,69858983419976433379812214988801355972045006269740376675964078897167662784482774475054145737911520771842635674486792966992749654028690726632584594343164149608893610553882367244773435014639245336467489378899372755219135231637440169866930838139180116677017036093532721698324666839752473081862093754053164554813933875163979622847706749040459527484098875477888758547102784358762),(10,12453344),(4,314)])] (by decide +kernel)
  have seg106 : Segment 161 163 :=
    sweep_ok [
      (⟨161,23,2,11,5,2,2,0⟩,[(274,156454873824137926092352173770443977470074949710483301240518808431855434501893599594013671586773498188230468101966570794365991971706481463383626697660220084167710028685791859166687889374729194536259070153351692048034619689936876858946607169488394204409590541107098261823880121466802215759561112741703112006167049163623742802045002660033880644893794869393096164273127105149720),(4,3276386),(2,4360),(1,200)])] (by decide +kernel)
  have seg107 : Segment 163 164 :=
    sweep_ok [
      (⟨163,163,2,5,7,1,1,2⟩,[(253,2737818084378400193424607786416322216656131700482018499998913989861397953398378582473837837269758638390534405778493266437818868489231588241958954943664186052273825841816057730394845481309308990436855166291526318645444674838399164502286361528150590518509538571930043195572893585598798912568923229532358415551987356555478695874688147827347276573465626226512655974308069809753122990723630907617217388289626371307082168956703359309171553509044299234321199760791501657237601630796864970426831912071823064905493837684158314428174289030639878196815283997034166508406125),(4,57235182909),(1,21863)])] (by decide +kernel)
  have seg108 : Segment 164 166 :=
    sweep_ok [
      (⟨164,41,17,29,2,1,1,0⟩,[(231,118505767513952723575624082798614788135016037585405186970944146903436471622625220830240456627654475864122619954754341077894015237175428357104716302769824918202686694500547622404864045399349288407247173720938563762893463436755703959128808604500252228184865925623214152650282146474286693745010505477272933129696532965274889105547014713918962024242448323324862782093733512318446),(3,2622003),(1,1656)])] (by decide +kernel)
  have seg109 : Segment 166 167 :=
    sweep_ok [
      (⟨166,83,499,2,5,1,0,0⟩,[(97,108111033848034683168001647648577041740184653600878394075353377183529544743563958890285707550219293752121605875505075607411355848146371744508832836436312196653416771145643919821743709146504),(1,3389),(0,69)])] (by decide +kernel)
  have seg110 : Segment 167 169 :=
    sweep_ok [
      (⟨167,167,2,251,5,1,1,0⟩,[(167,14632754386077167242522083683722146992655792389955461525168663521268629732828415757897087974826117089701301598535505084894476475046116465908784722604122393388542224310953319590441545486535159529666350019734762345371950076637344366315902452122431879270241511526537197732110981635423676302622937473554561355112755507369166354429924343530870764860373051274012589348268940984944),(2,2544010),(1,7142)])] (by decide +kernel)
  have seg111 : Segment 169 170 :=
    sweep_ok [
      (⟨169,13,2,127,5,2,1,0⟩,[(335,61436708266333488551724721492899391902033081059739345414502505678201896711400390037031256776482495240908628420919521022856161734666063119656064587988941760441486677515019051645600168718021044624337514955158979226904133943657170097607923886659475215117191692234109773733983826828999023853604799488904732214430822246189900109890327724880573390943696206931462131410446817538664),(5,148049),(2,2136)])] (by decide +kernel)
  have seg112 : Segment 170 172 :=
    sweep_ok [
      (⟨170,17,7,73,2,1,1,0⟩,[(303,55240127537006325618142984318174110325106112870606691775292639639863702272241866923257188113880493882362239934793216196269628155698079836640998085468947277386107992815066792289637712122294906396613771317548289261497518689898666450424013860733829053837500663407736305788531957161620134166067455547843140094186389093498933830044278349305659735664547967039568961214624614275327),(4,1393631),(2,4891)])] (by decide +kernel)
  have seg113 : Segment 172 173 :=
    sweep_ok [
      (⟨172,43,11,47,2,1,1,0⟩,[(228,9024362306409248629245206999478479005504041063420776629167209285825176457797388979922252194857446769466607228086058585726909096099489614951918953870498712247623063851486848836845045330442927430288870343261393768154176803491464245034225978649299423464021149840417449029720449104565979759182373038133661164047428848704150535463834351779005822700758747599790892242171991635560),(3,357844),(0,32)])] (by decide +kernel)
  have seg114 : Segment 173 175 :=
    sweep_ok [
      (⟨173,173,2,5,13,3,1,1⟩,[(250,3104928757236098748324846459861229514941169765256468277439794806379062283415917636844079063697255546637629145505985215839961809326057460089499317744851403226866727994212283298981160105365237484867444118117458217955928451723863593721209734630086574821502209916210202803962558392440397506938003136299726058404880313681321675326433755998770310857160039471048967074370684162226565992331375142575641275983910517048181883994855658901885762134485777638102158485605335164156427949283345576699726270707391523601011286749720801581232232177837915395761470748573265638839023),(4,128857819121),(2,1046710)])] (by decide +kernel)
  have seg115 : Segment 175 176 :=
    sweep_ok [
      (⟨175,7,2,263,5,1,1,0⟩,[(441,7823281554174960350914301458954168162922135308210469801220860710126478048961185476244266619066841347869479252867586726493248244286722132167561182373529090189411573249957792562632254446862937174023092565416647732753535423835912002118361919941659240516578422064985857019880280332615889446253749981461931190416203763736880385415621380759453652271467498296986840266526387579143),(7,1644813),(3,1046)])] (by decide +kernel)
  have seg116 : Segment 176 178 :=
    sweep_ok [
      (⟨176,11,23,2,5,2,0,0⟩,[(179,5313157868060346547905191216857120503960274634862605819287644349689938288527586187415532576494240942401203282126754296591627921911326109081109447225058717410722991195603028742103712814613),(2,775),(1,49)])] (by decide +kernel)
  have seg117 : Segment 178 179 :=
    sweep_ok [
      (⟨178,89,5,107,2,1,1,0⟩,[(191,170817934661881605611438079972228801459393877128457080730361103900546856800727982353185567772986464410347165309332079029591498530168630394714368776028396609403176289745965598415515739772761084634036284815623759376428790672540747306327152819776513338709579994688146623160933587815756394928107023121396438691002655921239869721388249624688101070231491452620521637676475788381122),(3,46267913),(1,7895)])] (by decide +kernel)
  have seg118 : Segment 179 181 :=
    sweep_ok [
      (⟨179,179,2,269,5,1,1,0⟩,[(165,55418382313014524521056118512926895130614176408986634287524267362590713770246309989983258455939917743929489267501183393178085866595046289948122021266482106112562998938257201010486183359301745541699261877658938621294302177291527307753787850916995733691298199994589183103258852836990944448761974798617880852645933009321909550640504886922100527623788186553265763159550128332291),(2,2992707),(1,7894),(0,118)])] (by decide +kernel)
  have seg119 : Segment 181 182 :=
    sweep_ok [
      (⟨181,181,2,17,5,5,1,0⟩,[(165,294866256233917070885435024856003988869527743045062567788059182353423724121583208733904540415025369697240168933042627071363849646990971385357429373736827786788763679367521137185159121458500223141997277547613042720394434120329275049261493253686809026914541558962754632724999642979811715442675291832429424108857763451099705599550024439768517850886727580861190162191865236307117),(2,1027123),(1,6615)])] (by decide +kernel)
  exact seg100 |>.join seg101 |>.join seg102 |>.join seg103 |>.join seg104
    |>.join seg105 |>.join seg106 |>.join seg107 |>.join seg108 |>.join seg109
    |>.join seg110 |>.join seg111 |>.join seg112 |>.join seg113 |>.join seg114
    |>.join seg115 |>.join seg116 |>.join seg117 |>.join seg118 |>.join seg119

set_option maxHeartbeats 2000000 in
theorem block120 : Segment 182 212 := by
  have seg120 : Segment 182 184 :=
    sweep_ok [
      (⟨182,13,547,2,5,1,0,0⟩,[(167,9580957545559637812447479224867773823011444651726158535156475033733968302974329059669361003291667227353449612316918743936798818562797580987786020678720127175747279370048522274027714476607),(2,810),(0,4)])] (by decide +kernel)
  have seg121 : Segment 184 185 :=
    sweep_ok [
      (⟨184,23,7,79,2,1,1,0⟩,[(274,279901286486149217245733094663793423734637962392305461319769091188141389130528196439170782064813396340323457310807424173670258944317971858236013686107168095996465331834856985479384848740344022510066284330035021006422003664246534818364978308439351887439930531336187174000069499608306965214055026592553009625937102470876667766835991463792526104932453014918238374223641787909703),(4,1091033),(2,9892),(1,477)])] (by decide +kernel)
  have seg122 : Segment 185 187 :=
    sweep_ok [
      (⟨185,37,2,139,5,2,1,0⟩,[(238,68520717271492086609986929161951642704195267117290412440723286050605702365351030780786585641645271202706189679826759088969976811114317302274984978278522745789414862883196811422010575531231975527344689844741281949879877497411482537902265262690435012049223632306514184085067739963165572021551657615771410366843665358044239976134290473834842106981030022028050761016815162956570),(4,53286894),(1,1015)])] (by decide +kernel)
  have seg123 : Segment 187 188 :=
    sweep_ok [
      (⟨187,17,2,281,5,1,1,0⟩,[(303,17776744338114401192482171059577616423394786088053870153532382943387318227655395733755218964029310987637455626121890124934046490982059824278072736958296604892939521450593212754763561239010121418682168100341078152458485796258239864592856254535231573497203507515104314132159354601568407039955505192712161745563029947232368708118005099496620958998361067458856801853488511428006),(5,3946564),(2,1590)])] (by decide +kernel)
  have seg124 : Segment 188 190 :=
    sweep_ok [
      (⟨188,47,5,113,2,1,1,0⟩,[(223,290920644756818843353944138947016625034967159635812395066130389227844216528201617950666796112072985672405484626910880366608231602046300274590024955637541451643120941112463276471254134135263176629099129213610804530737407660930802028253898128798772859807863307619199979416478155703740203754761715042901430833636327235140582417216254973826432535805210593808095067057574781493371),(3,736363),(2,59495)])] (by decide +kernel)
  have seg125 : Segment 190 191 :=
    sweep_ok [
      (⟨190,19,571,2,5,1,0,0⟩,[(145,353944392177396009852915501410884689791550814205250091758854046513787917870252023024584751772546923375879841560737936002324939939697360368843086962953912052122094357581649918205583716043),(3,61059),(0,12)])] (by decide +kernel)
  have seg126 : Segment 191 193 :=
    sweep_ok [
      (⟨191,191,2,7,41,1,1,1⟩,[(245,219087841588244443585080949506323997701996750067193644626852916857374581109181401499068659087429529668088894485881034075603211303454832250082691513355678149398786444039876114286536278838725204876066519829626493237913822327309963151061930494754115466812870826916241728747317386081567968580850896423189408743387170046569084412613758604617450962654434947957781193377922972235292869316798446354294910838270553274993047851875723789088280862578566195492739876256329163843386423242782540123159671833832212082637073838527744433905957402269853223811972841947203550687658),(3,987184827),(0,126)])] (by decide +kernel)
  have seg127 : Segment 193 194 :=
    sweep_ok [
      (⟨193,193,2,5,29,2,1,1⟩,[(244,84464563082052254983973237762061000188680860068638250596443293322219027210466687421360331108459936631792937081696043095591179136737037118457572616456589037638922187396297608655815044255767744164200547335431500869172946011837520970150836556183194403553784442366892197542201166166689273905403629437121144074817749079111932713615901486096178724359403821205522424940210534901530067137685317970381753736155730616637627902019013037155685543647619070572336001967062258453129986599863083476440572497483892926102083607443746766044884247578115985495510922201294194156956),(4,91349525347),(1,15808)])] (by decide +kernel)
  have seg128 : Segment 194 196 :=
    sweep_ok [
      (⟨194,97,11,53,2,1,1,0⟩,[(187,6918701346476161716707262239285352830110852901629660522626220747639922515771713136965807747323312126264094053653860249773783019080310748590197892039003490372550208562522518629870987463493035419238482332118509279576070858436160394458052296707460511089506533293035171471673539601341621746323391273716923452157489083144731516815750423462021921997566730813134151927247610533525),(2,486634),(0,16)])] (by decide +kernel)
  have seg129 : Segment 196 197 :=
    sweep_ok [
      (⟨196,7,19,31,2,1,1,0⟩,[(441,4877930927103904213630068966197894566364166076533443960682279283966414969351931476044568891925378855950899516452721091153309734037205802671471979302221212239647683520569765077834096842323286564942379053315179784851562868352685822900121252979910795918976615131557906356260283935375311210152838806170687144905580544299922890299322308310158264858659545865910593324263480248007),(0,1)])] (by decide +kernel)
  have seg130 : Segment 197 199 :=
    sweep_ok [
      (⟨197,197,2,37,5,4,1,0⟩,[(162,48588572796315148751251974529803267795363204881258182462545163614651519097534586314199288575374294237047621536544599006226407094080840235489018662267527689429271813015344564765875888973786073472647306783415337606683849873599315569427592938402695142091253296757570392263606403301967693786315959173205831164709093786232754448759406741491614839046514789899550743104732977752411),(2,3988714),(1,1567)])] (by decide +kernel)
  have seg131 : Segment 199 200 :=
    sweep_ok [
      (⟨199,199,2,13,23,1,1,1⟩,[(243,482672583283238224189774252025364365626452055756231994265152020714587840551772048451148464724728231866606720240607848134385800154519401099016872031125497451669615899793937306866425463612711886424934425665070512691209112377275542583567083753147171806805531998174887469511057530280660863687287100023714166888961595173293583803383472268237716660909786382333192158073475419762283850879733771245320909057305051602445146581709771870410733356747405183966669001142004296262727305015838044821851289211867347346250540101006599791602515407313069027506018714030625501065202),(3,1157790289),(1,3774)])] (by decide +kernel)
  have seg132 : Segment 200 202 :=
    sweep_ok [
      (⟨200,5,601,2,7,1,0,0⟩,[(267,4216879177292209289739429620508007603083984552947403020031105210043257716387903836900150148179828235625267233372143390428220263157632786471510255750516638073577269096858799457550048828125),(0,1)])] (by decide +kernel)
  have seg133 : Segment 202 203 :=
    sweep_ok [
      (⟨202,101,607,2,5,1,0,0⟩,[(93,98308732710220534365995786137226445981041023016117948981738542650471512736762716579951383471886663642635302768730922995952177036145256987727563412150117345303750188054497458268157293376520),(1,5033),(0,84)])] (by decide +kernel)
  have seg134 : Segment 203 205 :=
    sweep_ok [
      (⟨203,29,2,5,61,1,1,1⟩,[(382,11450353043583474421008844273507732617957720547226490878346001839740636338855070772002951343887271536241128543344142983924240988519184009592985574407586908746176295331288253552361196996165496724787171461462107418334753867801907816802378014307145929799009148719755110869931048334138978902015871837191738951158472487544441390307865701215095521768864010299415666477723706837494738870113765609888145655613322748248665377358237602176679756060398685527307466613555899689921694170563280577010937633876781033699981339663486950349263449942594668318549605571943137715393),(6,11490104560),(2,9498)])] (by decide +kernel)
  have seg135 : Segment 205 206 :=
    sweep_ok [
      (⟨205,41,2,7,11,3,1,1⟩,[(347,295020191528101755488120973720924008948804016480811417034674946004967059361112932233756534559014750213656035327767773911965127128967068829745230321049275651646278930024335233281637979147519819026630148273830745673919133598247800027697055183747191362641703169337364862900616412633182794711771313686184115298420965817778503866557243954056457826267629247097310248093150192901158329451603986246352394537475162875653813915323944669109083924402186931627745928816937368578867106725449818230507336722099800274628826953378053232631917084059808861676325278844365777829657),(6,151497152491),(2,23682)])] (by decide +kernel)
  have seg136 : Segment 206 208 :=
    sweep_ok [
      (⟨206,103,619,2,5,1,0,0⟩,[(92,7587031493192342602978466924013245490167065506690013144378907010709684201557930415594058040049738720421661331286381201265972958123456500821043997647503274531567290638068352625265524971859),(1,8772),(0,17)])] (by decide +kernel)
  have seg137 : Segment 208 209 :=
    sweep_ok [
      (⟨208,13,5,2,7,4,0,0⟩,[(167,12939116800972537507994570282309871397280098638946137375826525972686542924185863279675810559443813531023141389489504935716697605044919528418831405395658919356344642074500650776260305835841),(2,677),(1,1)])] (by decide +kernel)
  have seg138 : Segment 209 211 :=
    sweep_ok [
      (⟨209,19,2,157,5,2,1,0⟩,[(291,17446884936418481969109368607794615775411954788164069132739616154671709629755029898571550337171878841160863253327460434965145697429236533927440195893959606587927576265743054595956653957427091920433346350213647753031330923642160822958587332145846667027845763183204834472874462674657111969843533158641149273230325301232029655641923291764717881256397076379881656163689269233655),(5,26232351),(1,56)])] (by decide +kernel)
  have seg139 : Segment 211 212 :=
    sweep_ok [
      (⟨211,211,2,317,5,1,1,0⟩,[(160,5611471446518515315866909030567196376132237772156930722101480701827150454723731592688084198426875192528583822735478620845510230787067292307542206672317456976292028430609382383929384477411069066346846647103056819258339940597106033310881591389025345994944418783684635120738382200647823818700424754671579906791730100526768360534733854455018803544800430060617149459256105431492),(2,6570035),(0,147)])] (by decide +kernel)
  exact seg120 |>.join seg121 |>.join seg122 |>.join seg123 |>.join seg124
    |>.join seg125 |>.join seg126 |>.join seg127 |>.join seg128 |>.join seg129
    |>.join seg130 |>.join seg131 |>.join seg132 |>.join seg133 |>.join seg134
    |>.join seg135 |>.join seg136 |>.join seg137 |>.join seg138 |>.join seg139

set_option maxHeartbeats 2000000 in
theorem block140 : Segment 212 242 := by
  have seg140 : Segment 212 214 :=
    sweep_ok [
      (⟨212,53,7,13,2,2,1,0⟩,[(216,92550714947918028505067708032793928137302140219723173973070204471345175566161733780101345053317601565380397205010815398693534826230674646255891464091359773066906164301820807673620379964950660657873362593835599408975919265314707902574936347315343869033566047949480848827062669467298644582461518072461754183532225882522252718405488122658152765076024516041318451563329781075823),(3,311061),(1,813)])] (by decide +kernel)
  have seg141 : Segment 214 215 :=
    sweep_ok [
      (⟨214,107,643,2,5,1,0,0⟩,[(91,4875408498203152913986021430766234935910248635383895121897041934408404836295199172013775976382027889848288919341641489367236853394233127169377955845985024475536921321188372662377274277721),(1,5653),(0,89)])] (by decide +kernel)
  have seg142 : Segment 215 217 :=
    sweep_ok [
      (⟨215,43,2,17,19,1,1,1⟩,[(342,44334384761912397307221731630587934248402078142110348806074190002325827232332130149764297492804775824800682679805707130312093015844829202511820469804407468176227029323894799904802486781054689866091604170784547812911305393680292973177149951828651276004439484239259539598086430380954015702808949506738852331134237587655824934754038752795828453392461280823724754568036391156808656298046253389029271142587268067909613319230554670702464403617137405970294351841550754066639956876268396384597431413672240280118985193674640591898971445473249453321062591682081575699569),(5,3841184596),(2,78720)])] (by decide +kernel)
  have seg143 : Segment 217 218 :=
    sweep_ok [
      (⟨217,31,2,163,5,2,1,0⟩,[(250,186839987007145095379514236471974385586781067210902395558381300507018396083300306709098574872078068286157937171793079294459385686498856149620559951134529977202085813362481241081782525011270414612583031987011895775435735586948234361714430845751857788833102999137520228370366995204906047765548511138468937647175077320792378956410857213406508106892220140447669832796862133749235),(4,15648230),(2,11543),(1,950)])] (by decide +kernel)
  have seg144 : Segment 218 220 :=
    sweep_ok [
      (⟨218,109,5,131,2,1,1,0⟩,[(183,685925481801648764236165425013906533016158269605180271104035605381017468871022326475042623616285710709852179793340527189257457112399736309745722054425390846360477524422889548465748890785743789363503692948586497359932010782877849840408436169721697622726748151868874434359678480852379983029453664777085339027825238471214533871094236080594732236626421309507592999214080566104548),(1,8954),(0,74)])] (by decide +kernel)
  have seg145 : Segment 220 221 :=
    sweep_ok [
      (⟨220,11,661,2,5,1,0,0⟩,[(179,27167006588100465805030696100237202915923028517494504765756127695686762744643295091162200634779748326028158212414292902793128919598041804058044345606221539968780888335804232499743255512511),(2,1047),(1,79)])] (by decide +kernel)
  have seg146 : Segment 221 223 :=
    sweep_ok [
      (⟨221,17,2,83,5,3,1,0⟩,[(303,66353924589232746600738998323163281130998043520587589119469596898997301095793801776035030160092576504680558538306907485771141349758502813964035568056582602411119706656049794584032892731362559329645647061113608547538766302088320198799465148725775825310531768284400894094178222422213206655150272657954008240455965257254774341518645253600609561252424628496940746211450673286307),(5,6874672),(1,38)])] (by decide +kernel)
  have seg147 : Segment 223 224 :=
    sweep_ok [
      (⟨223,223,2,5,67,1,1,1⟩,[(238,1438158812371962002042622455271410250509898738252078659348715850021427907140972299838617859311167379017277461615026308034126343420178803418178641047284027503351663294199815568009142628728237251333599788906549449406950146727582523637716732141332211062214645463533869338157927399479016931234677861460001283375504528763613952620957412079950587559767568648367858758982810833891236231168757245557894480682512970391514638983779308016544886967373065859756195557084878598886956623515638547155219507522182266821895273468485356840216100909243250492357371343310841403641114),(3,823034862),(1,3173)])] (by decide +kernel)
  have seg148 : Segment 224 226 :=
    sweep_ok [
      (⟨224,7,673,2,5,1,0,0⟩,[(220,1890740167813500405271491965290012794656387459266027862531534940780386365943655356563315821141016801330955667701644148379282870579655807000395177593154578772597966772208997051294533050244),(4,74),(1,25)])] (by decide +kernel)
  have seg149 : Segment 226 227 :=
    sweep_ok [
      (⟨226,113,7,97,2,1,1,0⟩,[(181,8573981299430394989517081296772916258286343875365246271009668526606451006409627797917124387711434028357145392489389888912909629251210918447303082679038392717779902982527073135300566851593065724193944827451841886562831737191926956857744166641976491022721206082088465722432644980856517955770124773666002917835096337897908357661289203962992070992658686110896913815675771946818),(3,82818587),(1,6795)])] (by decide +kernel)
  have seg150 : Segment 227 229 :=
    sweep_ok [
      (⟨227,227,2,11,31,1,1,1⟩,[(237,485107315433277066301827330839080168919974270412590782068858453840203025333939799087086173500328972015938663625999751297440834605509746949094940878489322331200525292521646888413986694386657985998215471857721598384446907244226750867391216684703274176716031852760086018012617453737787136522998737835600589530286767494391063055259557014221599128910049235429703529246666137139203243594499893173003642780554345359132477117686602749393501108310213775778904616352335073788320699353553392733344187263405396141399322088923796539570762236405764612033232217152810925746027),(3,879258978),(1,14235)])] (by decide +kernel)
  have seg151 : Segment 229 230 :=
    sweep_ok [
      (⟨229,229,2,43,5,4,1,0⟩,[(158,905452258074583135871462760850989016797316190231799408401618422662536089465990455215354082851523371956828551501248142191784200999285968145584221406490727479882502006467120046951747191391824976938164791723818729444195760586403109942347300101406333467720046089386038205412719881279929841447235930203229633692004078263048869740163651750551793287375519736379576507994433127194671),(2,9230427),(1,43143)])] (by decide +kernel)
  have seg152 : Segment 230 232 :=
    sweep_ok [
      (⟨230,23,691,2,5,1,0,0⟩,[(137,41273150866896830843749418795399404782738096085413162722663384816470798460561244536438762557160708367377103748944917632041173864396414606175384008979674941163598229810133460231448564953449),(1,358),(0,13)])] (by decide +kernel)
  have seg153 : Segment 232 233 :=
    sweep_ok [
      (⟨232,29,17,41,2,1,1,0⟩,[(255,94578609871077261323982050229484616833269395022412814304315549529223359749846947174149501638682955348350692134324799905143025454770577926042524565395383690420700120195336935363874777358372730860089454340124026572303090831846532517025431758337196755413871907236686893334682809509832129250580170664849270765641892889996333212195453986839757156754240082965746822083885684272623),(3,487450),(2,19251)])] (by decide +kernel)
  have seg154 : Segment 233 235 :=
    sweep_ok [
      (⟨233,233,2,5,7,2,2,1⟩,[(236,531751446000987385043593620113172586267075251239611170758118081762663180069270701068100415072411671144755473158686926208226631718575690926380273247958264552953664864001933204355941785572937260364884623805915705144550905932574533021277200027688172828911955967662116518619579972818130551166551818273268269362008334859913098912556424206129245898031859330814627904411154928323351503771713795924709833127545949149087511241348192595686575946109036573013695351316896807324259939012141942761914073474743508679982939363674154491978292292206501812247316701785523070359223),(3,2511423449),(1,18702)])] (by decide +kernel)
  have seg155 : Segment 235 236 :=
    sweep_ok [
      (⟨235,47,2,353,5,1,1,0⟩,[(223,129184752246206080997625331799579068209696247124257366039873516176444492825585743841708479043263948015168430087048036487136724044638027023094453186132394623786844477850985815459246820764909619350005599704830796859227009434911774996580203512986135020576787086186256665640182214242520313574986449806459530526830469420673719831873329155310000616174897758343822216750657666936795),(3,2735039),(1,1204)])] (by decide +kernel)
  have seg156 : Segment 236 238 :=
    sweep_ok [
      (⟨236,59,709,2,5,1,0,0⟩,[(105,4678272417008304520076085161173548809164682072333660289464431829706087641344702607729976323313967499447539560102541263973624136994134581032435661938827881048575821480308527532567389413332),(1,1706),(0,54)])] (by decide +kernel)
  have seg157 : Segment 238 239 :=
    sweep_ok [
      (⟨238,17,5,11,13,1,1,1⟩,[(455,987468853064616476218023133244231450515942548534734915868965930202686318473277453256535528355522571343242836731974526265491513852880457539959903504957296699598801437342675199297012580072494876256297522760008003782402980886421017118650316166344849887727278955451889080181423030620137083951153138193848728818864251256058041518353216812728039704071293711515406773981301691400832147279489204309238883364718519040209663221042297750613289207493517088667723166676026224237288822806417442797735762305557102063761360750935360134315594615556079316460973000431727381311205),(7,3116099516),(2,4087),(1,222)])] (by decide +kernel)
  have seg158 : Segment 239 241 :=
    sweep_ok [
      (⟨239,239,2,359,5,1,1,0⟩,[(156,14843359066312307856902831601565658207115038209674763660910428779742406740912827986312102897541430368149671340875440067104294692434539325300411120636817891458575300238506475403465833943019940212573674541825622321438199080419573644188409785898444573575312642091937367601077658486878053655890029792760583893632523860945372115645540004062628731175898437285166969481109198375682),(1,22376),(0,83)])] (by decide +kernel)
  have seg159 : Segment 241 242 :=
    sweep_ok [
      (⟨241,241,2,181,5,2,1,0⟩,[(156,16644172067273532748285338922717795213593902797129660838415214192990027570158324111961733230427963963195745587343498016186463412433535922067198105059889915315691196560199130384845366093955859841250630665232594900540822574559066519909430680938944733461570346256463600544298386166287923292221179478014556777963580301417370948265546800507586861492731623821954338430967066546872),(2,11771628),(1,39266),(0,73)])] (by decide +kernel)
  exact seg140 |>.join seg141 |>.join seg142 |>.join seg143 |>.join seg144
    |>.join seg145 |>.join seg146 |>.join seg147 |>.join seg148 |>.join seg149
    |>.join seg150 |>.join seg151 |>.join seg152 |>.join seg153 |>.join seg154
    |>.join seg155 |>.join seg156 |>.join seg157 |>.join seg158 |>.join seg159

set_option maxHeartbeats 2000000 in
theorem block160 : Segment 242 257 := by
  have seg160 : Segment 242 244 :=
    sweep_ok [
      (⟨242,11,727,2,5,1,0,0⟩,[(179,1049997022432372865565604721057683108997797471050766565982964852590205844971568773741864953824195823585289444882177175294971823940088222817242926262881981789691125342367850380949651180377),(3,361),(2,119)])] (by decide +kernel)
  have seg161 : Segment 244 245 :=
    sweep_ok [
      (⟨244,61,733,2,5,1,0,0⟩,[(104,3359998978941189025544206921017296138063864403441923025148406904323655113305202836932152237487620652330824162573600415578618878792957148661682121660669283327814586742521087911576288966776),(1,2445),(0,5)])] (by decide +kernel)
  have seg162 : Segment 245 247 :=
    sweep_ok [
      (⟨245,7,2,23,5,5,1,0⟩,[(441,21998280144169766778490343910079146167810052169783461967758513032463988402477159493718292552650297049242166098949478687261249050303006778150976929158187297918456977700096373720884374355020596688047055059781782675956425009037279379642063591669243949957198435994276536433289039578414216065606839968192126062747363738982643140901308250278897409230734067666344757806498924654067),(7,937432),(4,15452),(3,2070)])] (by decide +kernel)
  have seg163 : Segment 247 248 :=
    sweep_ok [
      (⟨247,19,2,7,53,1,1,1⟩,[(437,78201337350691291775730905588561706215287405762597002924999539061016542170626381888373776443620829691567938378449087001160932616021160708047936903681844160443471984289122707621218415288091236894237546464532297369673358485238584950940916537081154825430305898514903820950502350909354557985428846426905507333868844140984693817015948999088072891433708704627121755753237089894165077791429227048321105395061984351421797609295851613538916818056765511975489114641867013830485049446974807153209840089891281439122212387805686209898612510559394139978073151078547288292156),(7,1440572673),(3,14278),(2,5836)])] (by decide +kernel)
  have seg164 : Segment 248 250 :=
    sweep_ok [
      (⟨248,31,5,149,2,1,1,0⟩,[(250,137661078637190295856856394864412304122272123520644738575995253479564346378544921161391309004995059129213209404839857807166066202182356481407901007477129073022618568704508294422961811259851488364436568717315028128732978560521814486117404473852874006755980929028480276987153202261036431097429321161814561944538849295825051212292274101880529855599109445265899649614870778132292),(3,459232),(1,833)])] (by decide +kernel)
  have seg165 : Segment 250 251 :=
    sweep_ok [
      (⟨250,5,751,2,7,1,0,0⟩,[(267,843375835458441857947885924101601520616796910589480604006221042008651543277580767380030029635965647125053446674428678085644052631526557294302051150103327614715453819371759891510009765625),(0,1)])] (by decide +kernel)
  have seg166 : Segment 251 253 :=
    sweep_ok [
      (⟨251,251,2,13,29,1,1,1⟩,[(233,902864487897338439911540481007176991561175680300851726849049394789577015324939556000116592051283476791700407666497840749936089660706319370969816526693880976946290803380219869687891545602841537911801967965771238590795546839639919180409848140361756476516113596647256577959059791609436467695747979814906525795736377054085710422758667466452976820498041865182412833087645816599495767758663373401423156871165274790726530499871605335673642041275314931223004954149371451193761688746954091564382650569793781865191548299501959091738411038153188403667600131228350685707780),(3,3672607636),(1,46911)])] (by decide +kernel)
  have seg167 : Segment 253 254 :=
    sweep_ok [
      (⟨253,23,2,5,19,3,1,1⟩,[(411,365749165799125954844515188138908854832588043179504738342264154969114970131511706698963657276597292772221685181708077258825500843533524753805513656453378244328810073677032119517132305248834469659145433465112893108378979370517830096053149649617087480529338180798827480638882088275326500534781005740402580948867132611764757507799730353532009421516788012237686990439897238127715128324761712040628287818546223114003215381527656153149032822252796187337922964702580981269814510636024610943250658476361546683509963741569700562656632566895386160183890082184283439455851),(8,1515414558166),(3,69543),(2,5598)])] (by decide +kernel)
  have seg168 : Segment 254 256 :=
    sweep_ok [
      (⟨254,127,7,109,2,1,1,0⟩,[(177,237338719624179849436078169922800986561530146157168741686222773103243342298508309513719033694039087341523123218368639618881765382620586547191837692634259169691505290024334019893212225580329845776579426211689751822390753008427705459740901900870073706739334490115639948864596376429946770716868187868400916835385401062585156097712260157435281146113018725108781993632735186084473),(2,149059),(0,64)])] (by decide +kernel)
  have seg169 : Segment 256 257 :=
    sweep_ok [
      (⟨256,2,769,5,7,1,0,0⟩,[(619,16996415770136547158066822609678996074546979767265021542382212422412913915547271767653200072487337141404458543559888032491090538804886631661104639320530795262202600666732583009015300096),(2,1)])] (by decide +kernel)
  exact seg160 |>.join seg161 |>.join seg162 |>.join seg163 |>.join seg164
    |>.join seg165 |>.join seg166 |>.join seg167 |>.join seg168 |>.join seg169

end SiggPade.Fixed

end

section

namespace SiggPade
open OMA.S_oeis_a356275 Fixed

private theorem fixedAll : Segment 2 257 :=
  block0 |>.join block20 |>.join block40 |>.join block60 |>.join block80
    |>.join block100 |>.join block120 |>.join block140 |>.join block160

theorem smallFixed {a b d : ℕ} (ha : 2 ≤ a) (ha' : a ≤ 256) (hab : a < b)
    (_hd : 1 ≤ d) (h1 : b ∣ (3*a+1)^d) (h2 : a^(d-1) ∣ 3*b+1)
    (_hmin : ¬ b ∣ (3*a+1)^(d-1))
    (hv : ∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (3*b+1).factorization p * (3*a+1).factorization q)
    (hc : a.Coprime 3) (hu : SmallBound) : (a,b) ∈ pairs := by
  have hn : a%3 ≠ 0 := by
    intro h
    exact (((by decide : Nat.Prime 3).coprime_iff_not_dvd).mp hc.symm)
      (Nat.dvd_of_mod_eq_zero h)
  exact fixedAll a ha (by omega) hn b d ha hab h1 h2 hv hu

end SiggPade

end

theorem OMA.solution : type_of% @OMA.S_oeis_a356275.main := by
  intro a b m k ha hb hm hk h
  rcases le_total a b with hab|hba
  · exact Or.inl (SiggPade.sorted ha hab hm hk h (fun _ => SiggPade.smallFixed))
  · obtain ⟨z,hz⟩ := h
    exact Or.inr (SiggPade.sorted hb hba hk hm ⟨z,by rw [mul_comm]; exact hz⟩
      (fun _ => SiggPade.smallFixed))
