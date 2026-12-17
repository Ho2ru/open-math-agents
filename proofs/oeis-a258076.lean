import OMAStatements.S_oeis_a258076

-- OEIS A258076, conjectures of Vladimir Shevelev. Statement by @mradon1337.
-- Credit: @Ho2ru
-- Source: https://oeis.org/A258076
--
-- This proof uses the following earlier work. We include the relevant
-- lemmas, with the references in the original contributions preserved.
-- Credit: @thehalvo (R1, PR 147950, including the proof of prime order)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab62562219cde69c0220f33b3c8cfa6435131ab1/reductions/oeis-a258076.R1.lean (via LTS Wiki)
-- Credit: @mariebks (notes 2497766 and 2497801 on the support of an omission)
-- Credit: @HoganV (R1.H1, PR 302331, and R1.H2.R1, PR 302410)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f8abd249a0a47871f61fd71c55a1bf2b8c913a3/proofs/oeis-a258076.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9020c864e66e1019106c767edb52145af0f18543/reductions/oeis-a258076.R1.H2.R1.lean
--
-- Suppose a positive value is missing. Outside a finite prefix the units
-- modulo six then occur precisely before the shared-factor steps.
-- A quantitative density bound and a sieve on the successive values
-- chosen by these steps yield an interval estimate for the even terms.
-- At a date of large negative discrepancy, look backwards to the last
-- scale where the number of odd holes meets a decreasing relative target.
-- The sieve and second moments confine nearly all relevant terms to a
-- short interval. A coupling of prime supports forces a strict rate of
-- consumption of odd holes there, contradicting a finite telescoping sum.
-- See also the proof outline in A258076 notes 2759810 through 2759972.

-- OMAReductions.R_oeis_a258076_R1
section

namespace OMA.R_oeis_a258076_R1

open OMA.S_oeis_a258076

variable {a : ℕ → ℕ}

theorem earlier_ne (h : IsA258076 a) {i j : ℕ} (hij : i < j) : a i ≠ a j := by
  by_cases hj : 2 ≤ j
  · exact (h.2.2 j hj).1.2.1 i hij
  · have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    rw [hi, hj', h.1, h.2.1]
    decide

theorem injective_terms (h : IsA258076 a) : Function.Injective a := by
  intro i j he
  rcases lt_trichotomy i j with hl | heq | hr
  · exact False.elim (earlier_ne h hl he)
  · exact heq
  · exact False.elim (earlier_ne h hr he.symm)

/-- A permanently available value eventually loses every comparison to the next term.
Its coprimality with the current term then determines the next transition. -/
theorem missing_switch (h : IsA258076 a) {m : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) :
    ∃ N, ∀ i ≥ N, Nat.Coprime m (a i) ↔ thueMorse i = thueMorse (i + 1) := by
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp (injective_terms h).nat_tendsto_atTop (m + 1)
  refine ⟨N + 1, ?_⟩
  intro i hi
  have step := h.2.2 (i + 1) (by omega)
  simp only [Nat.add_sub_cancel] at step
  have small := hN (i + 1) (by omega)
  have cannot (s : thueMorse i = thueMorse (i + 1) → ¬ Nat.Coprime m (a i))
      (c : thueMorse i ≠ thueMorse (i + 1) → Nat.Coprime m (a i)) : False := by
    have := step.2 (show m ∈ _ from ⟨hm, fun j _ => miss j, s, c⟩)
    omega
  constructor
  · intro hc
    by_contra ht
    exact cannot (fun e => (ht e).elim) (fun _ => hc)
  · intro ht
    by_contra hc
    exact cannot (fun _ => hc) (fun e => (e ht).elim)

theorem digit_sum_double (n : ℕ) : (Nat.digits 2 (2*n)).sum = (Nat.digits 2 n).sum := by
  cases n with
  | zero => simp
  | succ k =>
    rw [show 2 * (k + 1) = 0 + 2 * (k + 1) by omega,
      Nat.digits_add 2 (by decide) 0 (k + 1) (by decide) (Or.inr (Nat.succ_ne_zero k))]
    simp

theorem digit_sum_double_add_one (n : ℕ) :
    (Nat.digits 2 (2*n+1)).sum = (Nat.digits 2 n).sum + 1 := by
  have hd := Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
  simpa [Nat.add_comm] using congrArg List.sum hd

theorem switches (n : ℕ) :
    thueMorse (8*n+2) ≠ thueMorse (8*n+3) ∧ thueMorse (8*n+3) ≠ thueMorse (8*n+4) := by
  have h2 : 8*n+2 = 2*(2*(2*n)+1) := by omega
  have h3 : 8*n+3 = 2*(2*(2*n)+1)+1 := by omega
  have h4 : 8*n+4 = 2*(2*(2*n+1)) := by omega
  simp only [thueMorse, h2, h3, h4, digit_sum_double, digit_sum_double_add_one]
  omega

/-- Two adjacent coprime transitions force a contradiction if a prime power is missing. -/
theorem prime_power_occurs (h : IsA258076 a) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ i, a i = p ^ e := by
  by_contra! miss
  obtain ⟨N, hN⟩ := missing_switch h (pow_pos hp.pos e) miss
  have cs := switches N
  have first := mt (hN (8*N+2) (by omega)).mp cs.1
  have second := mt (hN (8*N+3) (by omega)).mp cs.2
  have dp {v : ℕ} (hv : ¬ Nat.Coprime (p^e) v) : p ∣ v := by
    by_contra hn
    exact hv ((hp.coprime_iff_not_dvd.mpr hn).pow_left e)
  have adj := (h.2.2 (8*N+3) (by omega)).1.2.2.2
  rw [show 8*N+3-1 = 8*N+2 by omega] at adj
  have co := adj cs.1
  exact hp.not_dvd_one (co ▸ Nat.dvd_gcd (dp second) (dp first))

theorem double_switch (n : ℕ) : thueMorse (2*n) ≠ thueMorse (2*n+1) := by
  simp only [thueMorse, digit_sum_double, digit_sum_double_add_one]
  omega

theorem isolated_repeat (i : ℕ) (hi : thueMorse i = thueMorse (i+1)) :
    thueMorse (i+1) ≠ thueMorse (i+2) := by
  by_cases he : i % 2 = 0
  · obtain ⟨n, rfl⟩ : ∃ n, i = 2*n := ⟨i/2, by omega⟩
    exact (double_switch n hi).elim
  · obtain ⟨n, hn⟩ : ∃ n, i+1 = 2*n := ⟨(i+1)/2, by omega⟩
    simpa only [show i+2 = 2*n+1 by omega, hn] using double_switch n

theorem prime_divisor_at_change (h : IsA258076 a) {j p : ℕ} (hj : 2 ≤ j)
    (hc : thueMorse (j-1) ≠ thueMorse j) (hp : p.Prime) (hd : p ∣ a j)
    (fresh : ∀ l < j, a l ≠ p) : a j = p := by
  have step := h.2.2 j hj
  have co := step.1.2.2.2 hc
  have sp := step.2 (show p ∈ _ from ⟨hp.pos, fresh, fun he => (hc he).elim,
    fun _ => co.coprime_dvd_left hd⟩)
  exact le_antisymm sp (Nat.le_of_dvd step.1.1 hd)

/-- If an odd value were missing, a sufficiently large prime and its double would
both have to precede sharing transitions. Greediness makes these two terms consecutive. -/
theorem odd_occurs (h : IsA258076 a) {m : ℕ} (hm : Odd m) : ∃ i, a i = m := by
  have hmpos : 0 < m := by obtain ⟨u, hu⟩ := hm; omega
  by_contra! miss
  obtain ⟨N, rule⟩ := missing_switch h hmpos miss
  let bound := (Finset.range (N+2)).sup a
  obtain ⟨q, hq, qp⟩ := Nat.exists_infinite_primes (bound + m + 2)
  have qpos := qp.pos
  have qm : Nat.Coprime m q := by
    apply Nat.Coprime.symm
    apply qp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd hmpos hd
    omega
  have qm2 : Nat.Coprime m (2*q) := hm.coprime_two_right.mul_right qm
  have late {j : ℕ} (hj : q ≤ a j) : N+2 ≤ j := by
    by_contra! hn
    have sub : a j ≤ bound := Finset.le_sup (f := a) (Finset.mem_range.mpr hn)
    omega
  obtain ⟨i, hi⟩ : ∃ i, a i = q := by simpa using prime_power_occurs h qp 1
  have il := late (j := i) hi.ge
  have rep : thueMorse i = thueMorse (i+1) := (rule i (by omega)).mp (hi ▸ qm)
  have fresh : ∀ j < i+1, a j ≠ 2*q := by
    intro j hj hjq
    have jl := late (j := j) (by omega)
    have repj := (rule j (by omega)).mp (hjq ▸ qm2)
    have change : thueMorse (j-1) ≠ thueMorse j := by
      intro eq
      have bad := isolated_repeat (j-1)
      rw [show j-1+1=j by omega, show j-1+2=j+1 by omega] at bad
      exact bad eq repj
    have first : ∀ l < j, a l ≠ q := by
      intro l hl
      exact hi ▸ earlier_ne h (by omega : l < i)
    have hd : q ∣ a j := by rw [hjq]; exact dvd_mul_left _ _
    have tmp := prime_divisor_at_change h (by omega) change qp hd first
    have := qp.pos
    omega
  have step := h.2.2 (i+1) (by omega)
  simp only [Nat.add_sub_cancel] at step
  have qnc : ¬ Nat.Coprime (2*q) (a i) := by
    rw [hi, Nat.coprime_comm, qp.coprime_iff_not_dvd]
    exact not_not.mpr (dvd_mul_left _ _)
  have hu := step.2 (show 2*q ∈ _ from ⟨by positivity, fresh, fun _ => qnc,
    fun e => (e rep).elim⟩)
  have hd := step.1.2.2.1 rep
  rw [hi, Nat.coprime_comm, qp.coprime_iff_not_dvd, not_not] at hd
  have hne : a (i+1) ≠ q := by rw [← hi]; exact (earlier_ne h (Nat.lt_succ_self i)).symm
  have hv := step.1.1
  obtain ⟨t, ht⟩ := hd
  have tq : t = 2 := by
    by_cases h0 : t = 0
    · simp [h0] at ht; omega
    by_cases h1 : t = 1
    · simp [h1] at ht; omega
    have prod : q*t ≤ q*2 := by omega
    have := Nat.le_of_mul_le_mul_left prod qp.pos
    omega
  have val : a (i+1) = 2*q := by rw [ht,tq,Nat.mul_comm]
  have rep' := (rule (i+1) (by omega)).mp (val ▸ qm2)
  exact isolated_repeat i rep rep'

/-- The indicator of a sharing transition has a recurrence in blocks of four. -/
theorem repeat_four (i : ℕ) :
    (thueMorse (4*i+3) = thueMorse (4*i+4)) ↔ (thueMorse i = thueMorse (i+1)) := by
  rw [show 4*i+3 = 2*(2*i+1)+1 by omega, show 4*i+4 = 2*(2*(i+1)) by omega]
  simp only [thueMorse, digit_sum_double, digit_sum_double_add_one]
  omega

theorem repeat_block (i : ℕ) :
    thueMorse (4*i) ≠ thueMorse (4*i+1) ∧ thueMorse (4*i+1) = thueMorse (4*i+2) ∧
      thueMorse (4*i+2) ≠ thueMorse (4*i+3) := by
  have h0 : thueMorse (4*i) = (Nat.digits 2 i).sum % 2 := by
    rw [show 4*i = 2*(2*i) by omega, thueMorse, digit_sum_double, digit_sum_double]
  have h1 : thueMorse (4*i+1) = ((Nat.digits 2 i).sum+1) % 2 := by
    rw [show 4*i+1 = 2*(2*i)+1 by omega, thueMorse, digit_sum_double_add_one, digit_sum_double]
  have h2 : thueMorse (4*i+2) = ((Nat.digits 2 i).sum+1) % 2 := by
    rw [show 4*i+2 = 2*(2*i+1) by omega, thueMorse, digit_sum_double, digit_sum_double_add_one]
  have h3 : thueMorse (4*i+3) = ((Nat.digits 2 i).sum+1+1) % 2 := by
    rw [show 4*i+3 = 2*(2*i+1)+1 by omega, thueMorse, digit_sum_double_add_one, digit_sum_double_add_one]
  rw [h0,h1,h2,h3]
  omega

/-- If n < 4^e, three times the number of sharing
transitions in the prefix of length n is at most n plus e. -/
theorem scheduled_count (n e : ℕ) (h : n < 4^e) :
    3 * ((Finset.range n).filter (fun i => thueMorse i = thueMorse (i+1))).card ≤ n+e := by
  let S := fun j : ℕ => ((Finset.range j).filter (fun i => thueMorse i = thueMorse (i+1))).card
  change 3*S n ≤ n+e
  have step (i : ℕ) : S (i+1) = S i + if thueMorse i = thueMorse (i+1) then 1 else 0 := by
    simp only [S, Finset.range_add_one, Finset.filter_insert]
    split <;> simp_all
  have blocks (i : ℕ) : S (4*i) = i + S i := by
    induction i with
    | zero => simp [S]
    | succ i ih =>
      have b := repeat_block i
      have b0 := step (4*i)
      have b1 := step (4*i+1)
      have b2 := step (4*i+2)
      have b3 := step (4*i+3)
      rw [if_neg b.1] at b0
      rw [if_pos b.2.1] at b1
      change S (4*i+2) = S (4*i+1) + 1 at b1
      rw [if_neg b.2.2] at b2
      change S (4*i+3) = S (4*i+2) + 0 at b2
      change S (4*i+4) = S (4*i+3) + if thueMorse (4*i+3) = thueMorse (4*i+4) then 1 else 0 at b3
      simp only [repeat_four i] at b3
      rw [show 4*(i+1)=4*i+4 by omega, step i]
      omega
  induction e generalizing n with
  | zero =>
    have : n=0 := by simpa using h
    simp [this,S]
  | succ e ih =>
    let i := n/4
    have h4 : n < 4^e * 4 := by simpa [pow_succ] using h
    have hi := ih i (by dsimp [i]; omega)
    have b := repeat_block i
    have hn : n = 4*i ∨ n = 4*i+1 ∨ n = 4*i+2 ∨ n = 4*i+3 := by dsimp [i]; omega
    rcases hn with hn | hn | hn | hn
    · calc
        3*S n = 3*(i+S i) := congrArg (3*·) ((congrArg S hn).trans (blocks i))
        _ ≤ n+(e+1) := by omega
    · have b0 := step (4*i); rw [if_neg b.1, blocks] at b0
      have := congrArg S hn; omega
    · have b0 := step (4*i); rw [if_neg b.1, blocks] at b0
      have b1 := step (4*i+1); rw [if_pos b.2.1] at b1
      change S (4*i+2) = S (4*i+1) + 1 at b1
      have := congrArg S hn; omega
    · have b0 := step (4*i); rw [if_neg b.1, blocks] at b0
      have b1 := step (4*i+1); rw [if_pos b.2.1] at b1
      change S (4*i+2) = S (4*i+1) + 1 at b1
      have b2 := step (4*i+2); rw [if_neg b.2.2] at b2
      change S (4*i+3) = S (4*i+2) + 0 at b2
      have := congrArg S hn; omega

/-- Certify the first eight greedy choices by checking their finite candidate sets. -/
theorem starting_values (h : IsA258076 a) (i : ℕ) (hi : i < 8) :
    a i = [1,2,4,3,5,6,8,7].getD i 0 := by
  let b : ℕ → ℕ := fun k => [1,2,4,3,5,6,8,7].getD k 0
  change a i = b i
  have cert : ∀ j : Fin 8, 2 ≤ j.val →
      let ok (v : ℕ) := 0 < v ∧ (∀ k : Fin j.val, b k.val ≠ v) ∧
        (thueMorse (j.val-1) = thueMorse j.val ↔ ¬ Nat.Coprime v (b (j.val-1)))
      ok (b j.val) ∧ ∀ v : Fin (b j.val), ¬ ok v.val := by decide +kernel
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _ | i
    · exact h.1
    rcases i with _ | i
    · exact h.2.1
    let j := i+2
    change a j = b j
    have hj : 2 ≤ j := by omega
    have old (k : ℕ) (hk : k < j) := ih k hk (by omega)
    have pred := old (j-1) (by omega)
    have good := (cert ⟨j,hi⟩ hj)
    have rule := h.2.2 j hj
    rw [pred] at rule
    apply le_antisymm
    · exact rule.2 ⟨good.1.1, fun k hk => old k hk ▸ good.1.2.1 ⟨k,hk⟩,
        good.1.2.2.mp, fun hn => by_contra fun hn' => hn (good.1.2.2.mpr hn')⟩
    · by_contra! hl
      apply good.2 ⟨a j,hl⟩
      exact ⟨rule.1.1, fun k => old k.val k.isLt ▸ rule.1.2.1 k.val k.isLt,
        ⟨rule.1.2.2.1, fun hn => by_contra fun he => hn (rule.1.2.2.2 he)⟩⟩

/-- A multiple of the preceding term above the prefix maximum and its successor
provide candidates for the two possible transitions. -/
theorem exponential_bound (h : IsA258076 a) (j : ℕ) : a j < 2^(j+1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | j
    · simp [h.1]
    rcases j with _ | j
    · simp [h.2.1]
    let n := j+1
    let M := 2^(n+1)-1
    let x := a n
    have npos : 0 < n := by omega
    have hx : 1 < x := by
      have ne := earlier_ne h npos
      rw [h.1] at ne
      have x0 : 0 < x := by
        by_cases hn : 2 ≤ n
        · exact (h.2.2 n hn).1.1
        · have : n=1 := by omega
          simp [x,this,h.2.1]
      change 1 ≠ x at ne
      omega
    have power : 0 < 2^(n+1) := by positivity
    have hm (k : ℕ) (hk : k ≤ n) : a k ≤ M := by
      have hk' := ih k (by omega)
      have inc : 2^(k+1) ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp [M]; omega
    have hxM : x ≤ M := hm n le_rfl
    let z := x * (M/x+1)
    have hz : M < z := by
      have := Nat.mod_add_div M x
      have := Nat.mod_lt M (by omega : 0<x)
      dsimp [z]; rw [Nat.mul_add_one]; omega
    have hzM : z ≤ M+x := by
      have := Nat.mod_add_div M x
      dsimp [z]; rw [Nat.mul_add_one]; omega
    have step := h.2.2 (n+1) (by omega)
    simp only [Nat.add_sub_cancel] at step
    change a (n+1) < 2^(n+1+1)
    rw [pow_succ]
    by_cases hs : thueMorse n = thueMorse (n+1)
    · have nc : ¬ Nat.Coprime z (a n) := by
        change ¬ Nat.Coprime (x*(M/x+1)) x
        simp [Nat.Coprime, show x ≠ 1 by omega]
      have small := step.2 (show z ∈ _ from ⟨by omega, fun k hk => by have := hm k (by omega); omega,
        fun _ => nc, fun hn => (hn hs).elim⟩)
      dsimp [M] at *; omega
    · have co : Nat.Coprime (z+1) (a n) := by
        change Nat.Coprime (x*(M/x+1)+1) x
        simp [Nat.coprime_comm]
      have small := step.2 (show z+1 ∈ _ from ⟨by omega, fun k hk => by have := hm k (by omega); omega,
        fun he => (hs he).elim, fun _ => co⟩)
      dsimp [M] at *; omega
theorem positive_terms (h : IsA258076 a) (i : ℕ) : 0 < a i := by
  rcases i with _ | _ | i
  · simp [h.1]
  · simp [h.2.1]
  · exact (h.2.2 (i+2) (by omega)).1.1

/-- While a prime is still absent as a divisor, a prefix cannot already contain
all multiples of r with multipliers from one through p minus one.
Write B for the indices of large terms, S for the sharing steps and V for the
small sharing steps. The interval available to small terms and the upper half
of the multiples together give 3 * B.card ≥ n + 1. The block count and the
early small sharing steps give 3 * B.card ≤ n. -/
theorem no_full_multiples (h : IsA258076 a) {p r n : ℕ} (hp : p.Prime) (hp7 : 8 < p)
    (hr : 2 ≤ r) (hn : 6 ≤ n) (absent : ∀ j ≤ n, ¬ p ∣ a j)
    (covered : ∀ t, 0 < t → t < p → ∃ j ≤ n, a j = r*t) : False := by
  classical
  let I := Finset.range n
  let S := I.filter (fun i => thueMorse i = thueMorse (i+1))
  let B := I.filter (fun i => p ≤ a (i+1))
  let V := S \ B
  have inj : Function.Injective (fun i => a (i+1)) :=
    (injective_terms h).comp (fun _ _ he => by omega)
  have small_change {i : ℕ} (hi : i < n) (ht : thueMorse i ≠ thueMorse (i+1)) : a (i+1) < p := by
    by_cases iz : i=0
    · simp [iz,h.2.1]; omega
    have step := h.2.2 (i+1) (by omega)
    simp only [Nat.add_sub_cancel] at step
    have le := step.2 (show p ∈ _ from ⟨hp.pos, fun j hj eq => absent j (by omega) (eq ▸ dvd_refl p),
      fun he => (ht he).elim, fun _ => hp.coprime_iff_not_dvd.mpr (absent i (by omega))⟩)
    have ne : a (i+1) ≠ p := fun eq => absent (i+1) (by omega) (eq ▸ dvd_refl p)
    omega
  -- Before p occurs as a divisor, every term at least p must enter at a sharing step.
  have bS : B ⊆ S := by
    intro i hi
    obtain ⟨hin, hbig⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hin, ?_⟩
    by_contra ht
    exact (small_change (Finset.mem_range.mp hin) ht).not_ge hbig
  have split : V.card + B.card = S.card := Finset.card_sdiff_add_card_eq_card bS
  -- Every term outside B fits in the interval from two up to p.
  have below : (I \ B).card ≤ p-2 := by
    have enc : (I \ B).card ≤ (Finset.Ico 2 p).card :=
      Finset.card_le_card_of_injOn (fun i => a (i+1)) (by
        intro i hi
        obtain ⟨hin, hnb⟩ := Finset.mem_sdiff.mp hi
        have hlt : a (i+1) < p := by
          by_contra! hb
          exact hnb (Finset.mem_filter.mpr ⟨hin,hb⟩)
        have hv := positive_terms h (i+1)
        have hne := earlier_ne h (Nat.zero_lt_succ i)
        rw [h.1] at hne
        change 1 ≠ a (i+1) at hne
        exact Finset.mem_Ico.mpr ⟨by change 2 ≤ a (i+1); omega,hlt⟩) inj.injOn
    simpa using enc
  have bI : B ⊆ I := Finset.filter_subset _ _
  have size := Finset.card_sdiff_add_card_eq_card bI
  have cI : I.card = n := Finset.card_range _
  have even_limit : B.card ≤ n/2 := by
    have par {i : ℕ} (hi : i ∈ B) : i%2=1 := by
      have rep := (Finset.mem_filter.mp (bS hi)).2
      by_contra hn'
      obtain ⟨k, rfl⟩ : ∃ k, i=2*k := ⟨i/2, by omega⟩
      exact double_switch k rep
    have enc : B.card ≤ (Finset.range (n/2)).card :=
      Finset.card_le_card_of_injOn (fun i => i/2) (by
        intro i hi
        have hm := par hi
        have il := Finset.mem_range.mp (bI hi)
        apply Finset.mem_range.mpr
        change i/2 < n/2
        omega) (by
          intro i hi j hj hij
          have := par hi
          have := par hj
          change i/2=j/2 at hij
          omega)
    simpa using enc
  let u := p/2
  have hpform : p=2*u+1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    dsimp [u]; omega
  -- The upper half of the multipliers gives distinct large terms.
  have cover : (Finset.range u).image (fun t => r*(u+1+t)) ⊆ B.image (fun i => a (i+1)) := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    have ht' := Finset.mem_range.mp ht
    obtain ⟨j,hjn,hj⟩ := covered (u+1+t) (by omega) (by omega)
    have mul := Nat.mul_le_mul_right (u+1+t) hr
    have jpos : 0 < j := by
      by_contra! hz
      have : j=0 := by omega
      rw [this,h.1] at hj
      omega
    have sub : j-1+1=j := by omega
    refine Finset.mem_image.mpr ⟨j-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · rw [sub,hj]; omega
    · rw [sub,hj]
  have cinj : Function.Injective (fun t : ℕ => r*(u+1+t)) := by
    intro t w he
    have he' := Nat.eq_of_mul_eq_mul_left (by omega : 0<r) he
    omega
  have many := (Finset.card_le_card cover).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ cinj, Finset.card_range] at many
  have v2 : 2 ≤ V.card := by
    have sub : ({1,5} : Finset ℕ) ⊆ V := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩,?_⟩
        intro hb
        have big := (Finset.mem_filter.mp hb).2
        have eq := starting_values h 2 (by decide)
        change a 2 = 4 at eq
        change p ≤ a 2 at big
        omega
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩,?_⟩
        intro hb
        have big := (Finset.mem_filter.mp hb).2
        have eq := starting_values h 6 (by decide)
        change a 6 = 8 at eq
        change p ≤ a 6 at big
        omega
    simpa using Finset.card_le_card sub
  -- Early forced sharing transitions use small terms. Their number absorbs
  -- the logarithmic error in the count of all sharing transitions.
  have nbound : n < 4^(3*V.card) := by
    by_contra! far
    have scale : (2:ℕ)^(4*V.card+4) ≤ 4^(3*V.card) := by
      rw [show (4:ℕ)=2^2 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have nsmall : n < 2*p := by omega
    have subset : (Finset.range (V.card+1)).image (fun t => 4*t+1) ⊆ V := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      have tv := Finset.mem_range.mp ht
      have idxbound : 4*t+1 < n := by
        have : 4*t+1 < 2^(4*t+1) := Nat.lt_two_pow_self
        have inc : 2^(4*t+1) ≤ 2^(4*V.card+4) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr idxbound, (repeat_block t).2.1⟩, ?_⟩
      intro hb
      have large := (Finset.mem_filter.mp hb).2
      have val := exponential_bound h (4*t+2)
      have inc : 2^(4*t+2+1) ≤ 2^(4*V.card+3) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show 4*V.card+4=4*V.card+3+1 by omega, pow_succ] at scale
      change p ≤ a (4*t+2) at large
      omega
    have enc := Finset.card_le_card subset
    have fi : Function.Injective (fun t : ℕ => 4*t+1) := by
      intro i j he
      change 4*i+1 = 4*j+1 at he
      omega
    rw [Finset.card_image_of_injective _ fi, Finset.card_range] at enc
    omega
  have count : 3*S.card ≤ n+3*V.card := scheduled_count n (3*V.card) nbound
  omega

/-- A prime is the first of its multiples to occur. -/
theorem first_multiple (h : IsA258076 a) {p : ℕ} (hp : p.Prime) (j : ℕ) (hd : p ∣ a j) :
    ∃ i ≤ j, a i = p := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let b := fun k => [1,2,4,3,5,6,8,7].getD k 0
    have start (i : Fin 8) : a i.val = b i.val := starting_values h _ i.isLt
    by_cases small : j < 8
    · let k : Fin 8 := ⟨j,small⟩
      have pre : a j = b k.val := start k
      have lim : ∀ t : Fin 8, b t.val ≤ 8 := by decide +kernel
      have pk : p < 9 := by
        have := Nat.le_of_dvd (positive_terms h j) hd
        have le := lim k
        omega
      have cert : ∀ t : Fin 8, ∀ q : Fin 9, q.val.Prime → q.val ∣ b t.val →
          ∃ i : Fin 8, i.val ≤ t.val ∧ b i.val = q.val := by decide +kernel
      obtain ⟨i,il,eq⟩ := cert k ⟨p,pk⟩ hp (pre ▸ hd)
      exact ⟨i.val,il,(start i).trans eq⟩
    by_cases low : p ≤ 8
    · have cert : ∀ q : Fin 9, q.val.Prime → ∃ i : Fin 8, b i.val = q.val := by decide +kernel
      obtain ⟨i,eq⟩ := cert ⟨p,by omega⟩ hp
      exact ⟨i.val, by have := i.isLt; omega,(start i).trans eq⟩
    by_cases prev : ∃ l < j, p ∣ a l
    · obtain ⟨l,lj,ld⟩ := prev
      obtain ⟨i,il,eq⟩ := ih l lj ld
      exact ⟨i, by omega, eq⟩
    push Not at prev
    have fresh : ∀ l < j, a l ≠ p := fun l hl eq => prev l hl (eq ▸ dvd_refl p)
    have j2 : 2 ≤ j := by omega
    by_cases change : thueMorse (j-1) ≠ thueMorse j
    · exact ⟨j,le_rfl,prime_divisor_at_change h j2 change hp hd fresh⟩
    have rep := not_not.mp change
    have step := h.2.2 j j2
    obtain ⟨r,hr,ry,rx⟩ := Nat.Prime.not_coprime_iff_dvd.mp (step.1.2.2.1 rep)
    have rp : r ≠ p := fun eq => prev (j-1) (by omega) (eq ▸ rx)
    have div := Nat.Prime.dvd_mul_of_dvd_ne rp hr hp ry hd
    have large := Nat.le_of_dvd (positive_terms h j) div
    exfalso
    apply no_full_multiples h hp (by omega) hr.two_le (show 6 ≤ j-1 by omega)
      (fun i hi => prev i (by omega))
    intro t ht tp
    by_contra! earlier
    have co : ¬ Nat.Coprime (r*t) (a (j-1)) :=
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,dvd_mul_right r t,rx⟩
    have bound := step.2 (show r*t ∈ _ from ⟨Nat.mul_pos hr.pos ht,
      fun i hi => earlier i (by omega), fun _ => co, fun e => (e rep).elim⟩)
    exact (Nat.mul_lt_mul_of_pos_left tp hr.pos).not_ge (large.trans bound)

/-- At the insertion of a prime, each smaller unused prime would be eligible. -/
theorem primes_in_order (h : IsA258076 a) {i j : ℕ} (ij : i < j) (qi : (a i).Prime)
    (pj : (a j).Prime) : a i < a j := by
  have diff := earlier_ne h ij
  by_cases base : i < 2
  · rcases i with _ | i
    · rw [h.1] at qi; exact (Nat.not_prime_one qi).elim
    · have iz : i=0 := by omega
      subst i
      rw [h.2.1] at diff ⊢
      have := pj.two_le
      omega
  have step := h.2.2 i (by omega)
  have nq : ¬ a i ∣ a (i-1) := by
    intro hd
    obtain ⟨k, ki, eq⟩ := first_multiple h qi (i-1) hd
    exact earlier_ne h (by omega : k < i) eq
  have np : ¬ a j ∣ a (i-1) := by
    intro hd
    obtain ⟨k, ki, eq⟩ := first_multiple h pj (i-1) hd
    exact earlier_ne h (by omega : k < j) eq
  have change : thueMorse (i-1) ≠ thueMorse i := by
    intro hr
    exact step.1.2.2.1 hr (qi.coprime_iff_not_dvd.mpr nq)
  have le := step.2 (show a j ∈ _ from ⟨pj.pos,fun k hk => earlier_ne h (by omega),
    fun e => (change e).elim,fun _ => pj.coprime_iff_not_dvd.mpr np⟩)
  exact lt_of_le_of_ne le diff

end OMA.R_oeis_a258076_R1

end

-- H1Prior258
section

-- Proof of step oeis-a258076.R1.H1
-- Credit: @HoganV

/-!
# Prime support of omissions in the Thue–Morse analogue of the EKG sequence

The support argument is based on notes 2497766 and 2497801 on A258076
and the merged R1. Here a deterministic injection and disjoint prime-shift
windows replace the randomly shifted grid. A weighted covering argument
gives the linear growth bound, and prime colorings control skew pairs.

First we derive the exact equation 3 φ(r) = r for an omitted r from
three estimates. We then establish those estimates and prove that the
prime factors of any omitted positive value are precisely 2 and 3.
This implies that all positive squarefree values occur, without needing
to assume the occurrence of any multiple.

Source: https://oeis.org/A258076, permutation conjecture.
-/

namespace OMA.ThueMorseSupport

open Finset Filter OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

/-- Tightness under an omission. The exceptional fraction can be made
arbitrarily small by taking the constant in the linear cutoff large. -/
def Tight : Prop := ∀ a : ℕ → ℕ, IsA258076 a → ∀ m : ℕ, 0 < m → (∀ i, a i ≠ m) →
  ∀ D : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
    ((range (D*n)).filter fun i => C*n < a i).card ≤ n

/-- Two positive-density sets of integers cannot be cross-coprime.
For each small prime at least one set must avoid it. -/
def CrossSparse : Prop := ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
  ∀ s t : Finset ℕ, s ⊆ Icc 1 (C*n) → t ⊆ Icc 1 (C*n) →
    (∀ x ∈ s, ∀ y ∈ t, x.Coprime y) → n ≤ t.card → s.card ≤ n

/-- Sparse skew pairs of prime supports. One possible certificate assigns
the prime factors of the first entry to one color and those of the second
to the other. Different pairs require disjoint sets of colorings. -/
def SkewSparse : Prop := ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
  ∀ (s : Finset ℕ) (f g : ℕ → ℕ),
    (∀ i ∈ s, 0 < f i ∧ f i ≤ C*n ∧ 0 < g i ∧ g i ≤ C*n ∧ (f i).Coprime (g i)) →
    (∀ i ∈ s, ∀ j ∈ s, i < j → ¬ (f i).Coprime (g j)) → s.card ≤ n

-- The recurrence of the schedule is from R1.scheduled_count.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f52208a60e09f969509110976a9b8b3a45bb9b18/reductions/oeis-a258076.R1.lean#L190-L214 (via LTS Wiki)
lemma schedule (b k : ℕ) :
    let S := fun j : ℕ => ((range j).filter (fun i => thueMorse i = thueMorse (i+1))).card
    3 * S (b * 4^k) + b = b * 4^k + 3 * S b := by
  intro S
  have step (i : ℕ) : S (i+1) = S i + if thueMorse i = thueMorse (i+1) then 1 else 0 := by
    simp only [S, range_add_one, filter_insert]
    split <;> simp_all
  have blocks (i : ℕ) : S (4*i) = i + S i := by
    induction i with
    | zero => simp [S]
    | succ i ih =>
      have b := repeat_block i
      have b0 := step (4*i)
      have b1 := step (4*i+1)
      have b2 := step (4*i+2)
      have b3 := step (4*i+3)
      rw [if_neg b.1] at b0
      rw [if_pos b.2.1] at b1
      change S (4*i+2) = S (4*i+1) + 1 at b1
      rw [if_neg b.2.2] at b2
      change S (4*i+3) = S (4*i+2) + 0 at b2
      change S (4*i+4) = S (4*i+3) + if thueMorse (4*i+3) = thueMorse (4*i+4) then 1 else 0 at b3
      simp only [repeat_four i] at b3
      rw [show 4*(i+1)=4*i+4 by omega, step i]
      omega
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    rw [show b * 4^(k+1) = 4*(b * 4^k) by ring, blocks]
    omega

lemma periodic (r b : ℕ) :
    ((Ico 1 (1 + r*b)).filter (Nat.Coprime r)).card = r.totient * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Ico_union_Ico_eq_Ico (by omega : 1 ≤ 1+r*b)
      (by omega : 1+r*b ≤ 1+r*b+r), filter_union, card_union_of_disjoint, ih,
      Nat.filter_coprime_Ico_eq_totient, Nat.mul_succ]
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_Ico.mp (mem_filter.mp hi).1).2.not_ge (mem_Ico.mp (mem_filter.mp hj).1).1

variable {a : ℕ → ℕ}

lemma deviation (h : IsA258076 a) (r n t : ℕ)
    (hr : ∀ i ≥ t, Nat.Coprime r (a i) ↔ thueMorse i = thueMorse (i+1)) :
    let k := ((range n).filter fun i => n < a i).card
    let u := ((range n).filter (fun i => thueMorse i = thueMorse (i+1))).card
    let v := ((Ico 1 (1+n)).filter (Nat.Coprime r)).card
    u ≤ v + k + t ∧ v ≤ u + k + t := by
  intro k u v
  have bound (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
      (imp : ∀ i ≥ t, P i → n ≥ a i → Q (a i)) :
      ((range n).filter P).card ≤ ((Ico 1 (1+n)).filter Q).card + k + t := by
    let S := (range n).filter (fun i => P i ∧ t ≤ i ∧ a i ≤ n)
    have hs : S.card ≤ ((Ico 1 (1+n)).filter Q).card := by
      apply card_le_card_of_injOn a _ (injective_terms h).injOn
      intro i hi
      obtain ⟨_, hp, hi, hn⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨positive_terms h i, by omega⟩, imp i hi hp hn⟩
    have inc : (range n).filter P ⊆ (S ∪ ((range n).filter fun i => n < a i)) ∪ range t := by
      intro i hi
      obtain ⟨hn,hp⟩ := mem_filter.mp hi
      by_cases hit : i < t
      · exact mem_union_right _ (mem_range.mpr hit)
      apply mem_union_left
      rcases lt_or_ge n (a i) with ha | ha
      · exact mem_union_right _ (mem_filter.mpr ⟨hn, ha⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hn, hp, by omega, ha⟩)
    refine (card_le_card inc).trans ((card_union_le _ _).trans ?_)
    rw [card_range]
    exact Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right hs _)) _
  refine ⟨bound _ _ (fun i hi hp _ => (hr i hi).mpr hp), ?_⟩
  have hb := bound (fun i => ¬ thueMorse i = thueMorse (i+1)) (fun x => ¬ r.Coprime x)
    (fun i hi hp _ => mt (hr i hi).mp hp)
  have hu := card_filter_add_card_filter_not (s := range n)
    (fun i => thueMorse i = thueMorse (i+1))
  have hv := card_filter_add_card_filter_not (s := Ico 1 (1+n)) (Nat.Coprime r)
  rw [card_range] at hu
  rw [Nat.card_Ico] at hv
  dsimp [u,v]
  omega

/-- Round the K-th positive hole up to a grid boundary of width V.
The left endpoint of its bin is nondecreasing. -/
lemma frontier (a : ℕ → ℕ) {K V : ℕ} (hk : 0 < K) (hv : K ≤ V) :
    ∃ F : ℕ → ℕ, Monotone F ∧ ∀ i, F i ≤ i+K ∧ V ∣ F i ∧
      (Icc 1 (F i) \ (range i).image a).card < K ∧
      K ≤ (Icc 1 (F i+V) \ (range i).image a).card := by
  let holes := fun i t => Icc 1 t \ (range i).image a
  have enough (i : ℕ) : K ≤ (holes i (i+K)).card := by
    have h := card_le_card_sdiff_add_card (s := Icc 1 (i+K)) (t := (range i).image a)
    rw [Nat.card_Icc] at h
    have h' := card_image_le (f := a) (s := range i)
    rw [card_range] at h'
    dsimp [holes]
    omega
  have ex (i : ℕ) : ∃ t, K ≤ (holes i t).card := ⟨_, enough i⟩
  let f := fun i => Nat.find (ex i)
  have mono : Monotone f := by
    intro i j hij
    apply Nat.find_min' (ex i)
    exact (Nat.find_spec (ex j)).trans (card_le_card
      (sdiff_subset_sdiff Subset.rfl (image_mono a (range_mono hij))))
  let F := fun i => (f i-1)/V * V
  refine ⟨F, fun i j hij => Nat.mul_le_mul_right _ (Nat.div_le_div_right
    (Nat.sub_le_sub_right (mono hij) 1)), ?_⟩
  intro i
  have small : f i ≤ i+K := Nat.find_min' (ex i) (enough i)
  have atf : K ≤ (holes i (f i)).card := Nat.find_spec (ex i)
  have fp : 0 < f i := by
    by_contra! h
    rw [show f i = 0 by omega] at atf
    simp [holes] at atf
    omega
  have lo : F i < f i := by
    have := Nat.div_mul_le_self (f i-1) V
    dsimp [F]; omega
  have hi : f i ≤ F i + V := by
    have h := Nat.lt_mul_div_succ (f i-1) (show 0 < V by omega)
    rw [Nat.mul_add, mul_one, Nat.mul_comm V] at h
    dsimp [F]; omega
  exact ⟨by omega, dvd_mul_left _ _, lt_of_not_ge (Nat.find_min (ex i) lo),
    atf.trans (card_le_card (sdiff_subset_sdiff (Icc_subset_Icc le_rfl hi) Subset.rfl))⟩

lemma blocked (h : IsA258076 a) {i v : ℕ} (hi : 2 ≤ i) (hv : 0 < v)
    (unused : ∀ j < i, a j ≠ v) (lt : v < a i) :
    v.Coprime (a (i-1)) ↔ thueMorse (i-1) = thueMorse i := by
  have st := h.2.2 i hi
  constructor
  · intro hc
    by_contra hn
    exact lt.not_ge (st.2 ⟨hv,unused,fun e => (hn e).elim,fun _ => hc⟩)
  · intro he
    by_contra hn
    exact lt.not_ge (st.2 ⟨hv,unused,fun _ => hn,fun e => (e he).elim⟩)

/-- Above a threshold T with K holes, sharing outputs have predecessors
coprime to a common set of K values. Only bounded predecessors count here. -/
lemma few_shares (h : IsA258076 a) {K B T m : ℕ}
    (cross : ∀ s t : Finset ℕ, s ⊆ Icc 1 B → t ⊆ Icc 1 B →
      (∀ x ∈ s, ∀ y ∈ t, x.Coprime y) → K ≤ t.card → s.card ≤ K)
    (ht : T ≤ B) (holes : K ≤ (Icc 1 T \ (range m).image a).card) :
    ((range (m+1)).filter fun i => 2 ≤ i ∧ T < a i ∧ a (i-1) ≤ B ∧
      thueMorse (i-1) = thueMorse i).card ≤ K := by
  let s := (range (m+1)).filter fun i => 2 ≤ i ∧ T < a i ∧ a (i-1) ≤ B ∧
    thueMorse (i-1) = thueMorse i
  have inj : Set.InjOn (fun i => a (i-1)) s := by
    intro i hi j hj e
    have := (mem_filter.mp hi).2.1
    have := (mem_filter.mp hj).2.1
    have eq : i-1 = j-1 := injective_terms h e
    omega
  change s.card ≤ K
  rw [← card_image_of_injOn inj]
  refine cross _ _ ?_ ((sdiff_subset).trans (Icc_subset_Icc le_rfl ht)) ?_ holes
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨positive_terms h _, (mem_filter.mp hi).2.2.2.1⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨im, hi, high, _, rep⟩ := mem_filter.mp hi
    obtain ⟨yl,yu⟩ := mem_sdiff.mp hy
    obtain ⟨yp,yt⟩ := mem_Icc.mp yl
    exact ((blocked h hi yp (fun j hj e =>
      yu (mem_image.mpr ⟨j, mem_range.mpr (hj.trans_le (Nat.le_of_lt_succ (mem_range.mp im))), e⟩))
      (yt.trans_lt high)).mpr rep).symm

/-- A pair of coprime steps across the same threshold gives a skew pair.
The earlier step rejects the later starting value, which was still unused. -/
lemma few_crossings (h : IsA258076 a) {K B T m : ℕ}
    (skew : ∀ (s : Finset ℕ) (f g : ℕ → ℕ),
      (∀ i ∈ s, 0 < f i ∧ f i ≤ B ∧ 0 < g i ∧ g i ≤ B ∧ (f i).Coprime (g i)) →
      (∀ i ∈ s, ∀ j ∈ s, i < j → ¬ (f i).Coprime (g j)) → s.card ≤ K)
    (ht : T ≤ B) :
    ((range m).filter fun i => 3 ≤ i ∧ T < a i ∧ a (i-1) ≤ B ∧ a (i-2) ≤ T ∧
      thueMorse (i-1) ≠ thueMorse i ∧ thueMorse (i-2) ≠ thueMorse (i-1)).card ≤ K+K := by
  let s := (range m).filter fun i => 3 ≤ i ∧ T < a i ∧ a (i-1) ≤ B ∧ a (i-2) ≤ T ∧
    thueMorse (i-1) ≠ thueMorse i ∧ thueMorse (i-2) ≠ thueMorse (i-1)
  -- Separate the two parities so the later starting index is at least i.
  have half (b : ℕ) : (s.filter fun i => i%2=b).card ≤ K := by
    refine skew _ (fun i => a (i-1)) (fun i => a (i-2)) ?_ ?_
    · intro i hi
      obtain ⟨_,hi,_,hb,hl,_,hc⟩ := mem_filter.mp (mem_filter.mp hi).1
      exact ⟨positive_terms h _, hb, positive_terms h _, hl.trans ht,
        (h.2.2 (i-1) (by omega)).1.2.2.2 hc⟩
    · intro i hi j hj hij co
      obtain ⟨hi,pi⟩ := mem_filter.mp hi
      obtain ⟨hj,pj⟩ := mem_filter.mp hj
      obtain ⟨_,ii,ih,_,_,ch,_⟩ := mem_filter.mp hi
      have jl := (mem_filter.mp hj).2.2.2.2.1
      exact ch ((blocked h (by omega : 2 ≤ i) (positive_terms h (j-2))
        (fun k hk => earlier_ne h (by omega)) (jl.trans_lt ih)).mp co.symm)
  have sub : s ⊆ (s.filter fun i => i%2=0) ∪ (s.filter fun i => i%2=1) := by
    intro i hi
    simp only [mem_union, mem_filter, hi, true_and]
    omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (half 0) (half 1)))

lemma one_in_four {i : ℕ} (hi : 5 ≤ i) :
    thueMorse (i-1) = thueMorse i ∨ thueMorse (i-2) = thueMorse (i-1) ∨
    thueMorse (i-3) = thueMorse (i-2) ∨ thueMorse (i-4) = thueMorse (i-3) := by
  let j := (i-2)/4
  have e := (repeat_block j).2.1
  have p : i = 4*j+2 ∨ i = 4*j+3 ∨ i = 4*j+4 ∨ i = 4*j+5 := by dsimp [j]; omega
  rcases p with h | h | h | h
  · left; rw [show i-1 = 4*j+1 by omega, h]; exact e
  · right; left; rw [show i-2 = 4*j+1 by omega, show i-1 = 4*j+2 by omega]; exact e
  · right; right; left; rw [show i-3 = 4*j+1 by omega, show i-2 = 4*j+2 by omega]; exact e
  · right; right; right; rw [show i-4 = 4*j+1 by omega, show i-3 = 4*j+2 by omega]; exact e

/- All but 17K large jumps within one frontier bin have a coprime
transition and a predecessor in that bin. A run of changes has length
at most three, so it suffices to look back three steps. -/
set_option maxHeartbeats 800000 in
lemma one_bin (h : IsA258076 a) {K N B U T : ℕ}
    (wide : ((range N).filter fun i => B < a i).card ≤ K)
    (cross : ∀ s t : Finset ℕ, s ⊆ Icc 1 B → t ⊆ Icc 1 B →
      (∀ x ∈ s, ∀ y ∈ t, x.Coprime y) → K ≤ t.card → s.card ≤ K)
    (skew : ∀ (s : Finset ℕ) (f g : ℕ → ℕ),
      (∀ i ∈ s, 0 < f i ∧ f i ≤ B ∧ 0 < g i ∧ g i ≤ B ∧ (f i).Coprime (g i)) →
      (∀ i ∈ s, ∀ j ∈ s, i < j → ¬ (f i).Coprime (g j)) → s.card ≤ K)
    (ht : T ≤ B) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 5 ≤ i ∧ i < N ∧ T < a i ∧
      (Icc 1 U \ (range i).image a).card < K ∧ K ≤ (Icc 1 T \ (range i).image a).card ∧
      ¬ (thueMorse (i-1) ≠ thueMorse i ∧ U < a (i-1) ∧ a (i-1) ≤ T)) :
    s.card ≤ 17*K := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  let m := s.max' ne
  let l := s.min' ne
  let S := (range (m+1)).filter fun i => 2 ≤ i ∧ T < a i ∧ a (i-1) ≤ B ∧
    thueMorse (i-1) = thueMorse i
  let C := (range N).filter fun i => 3 ≤ i ∧ T < a i ∧ a (i-1) ≤ B ∧ a (i-2) ≤ T ∧
    thueMorse (i-1) ≠ thueMorse i ∧ thueMorse (i-2) ≠ thueMorse (i-1)
  let W := ((range N).filter fun i => B < a i).image (·+1)
  let E := S ∪ C ∪ W
  have sc : S.card ≤ K := few_shares h cross ht (hs m (s.max'_mem ne)).2.2.2.2.1
  have cc : C.card ≤ K+K := few_crossings h skew ht
  have wc : W.card ≤ K := card_image_le.trans wide
  have ec : E.card ≤ 4*K := (card_union_le _ _).trans (by
    have := card_union_le S C
    omega)
  have norm (i : ℕ) (hi : 2 ≤ i) (him : i ≤ m) (hin : i < N) (high : T < a i)
      (ok : i ∉ E) : thueMorse (i-1) ≠ thueMorse i ∧ a (i-1) ≤ B := by
    have small : a (i-1) ≤ B := by
      by_contra! hw
      exact ok (mem_union_right _ (mem_image.mpr
        ⟨i-1, mem_filter.mpr ⟨mem_range.mpr (by omega),hw⟩, by omega⟩))
    exact ⟨fun he => ok (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_range.mpr (by omega),hi,high,small,he⟩))),small⟩
  let low := s.filter fun i => a (i-1) ≤ U
  have lc : low.card ≤ K := by
    let D := Icc 1 U \ (range l).image a
    have dl : D.card < K := (hs l (s.min'_mem ne)).2.2.2.1
    have sub : low ⊆ insert l ((low.erase l)) := by
      intro i hi
      by_cases he : i = l <;> simp [he, hi]
    have bound : (low.erase l).card ≤ D.card := by
      apply card_le_card_of_injOn (fun i => a (i-1))
      · intro i hi
        obtain ⟨il,hl⟩ := mem_erase.mp hi
        obtain ⟨si,ha⟩ := mem_filter.mp hl
        have li : l ≤ i := s.min'_le i si
        refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨positive_terms h _,ha⟩, ?_⟩
        intro he
        obtain ⟨j,hj,eq⟩ := mem_image.mp he
        have := mem_range.mp hj
        exact earlier_ne h (by omega : j < i-1) eq
      · intro i hi j hj eq
        have := (hs i (mem_filter.mp (mem_erase.mp hi).2).1).1
        have := (hs j (mem_filter.mp (mem_erase.mp hj).2).1).1
        have e : i-1 = j-1 := injective_terms h eq
        omega
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  let X := (range 4).biUnion fun k => E.image (·+k)
  have xc : X.card ≤ 4 * (4*K) := by
    simpa only [card_range] using card_biUnion_le_card_mul (range 4)
      (fun k => E.image (·+k)) (4*K) (fun k _ => card_image_le.trans ec)
  have sub : s ⊆ low ∪ X := by
    intro i si
    obtain ⟨hi,hin,high,_,_,bad⟩ := hs i si
    have im : i ≤ m := s.le_max' i si
    by_contra no
    have safe (j : ℕ) (j1 : i-3 ≤ j) (j2 : j ≤ i) : j ∉ E := by
      intro he
      exact no (mem_union_right _ (mem_biUnion.mpr ⟨i-j,mem_range.mpr (by omega),
        mem_image.mpr ⟨_,he,by omega⟩⟩))
    have ni := norm i (by omega) im hin high (safe i (by omega) le_rfl)
    have pu : U < a (i-1) := lt_of_not_ge (fun he => no (mem_union_left _ (mem_filter.mpr ⟨si,he⟩)))
    have pt : T < a (i-1) := lt_of_not_ge (fun he => bad ⟨ni.1,pu,he⟩)
    have np := norm (i-1) (by omega) (by omega) (by omega) pt (safe _ (by omega) (by omega))
    rw [show i-1-1=i-2 by omega] at np
    have q2 : T < a (i-2) := by
      by_contra! le
      exact safe i (by omega) le_rfl (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨mem_range.mpr hin,by omega,high,ni.2,le,ni.1,np.1⟩)))
    have n2 := norm (i-2) (by omega) (by omega) (by omega) q2 (safe _ (by omega) (by omega))
    rw [show i-2-1=i-3 by omega] at n2
    have q : T < a (i-3) := by
      by_contra! le
      apply safe (i-1) (by omega) (by omega)
      apply mem_union_left
      apply mem_union_right
      apply mem_filter.mpr
      rw [show i-1-1=i-2 by omega, show i-1-2=i-3 by omega]
      exact ⟨mem_range.mpr (by omega),by omega,pt,np.2,le,np.1,n2.1⟩
    have n3 := norm (i-3) (by omega) (by omega) (by omega) q (safe _ (by omega) (by omega))
    rw [show i-3-1=i-4 by omega] at n3
    rcases one_in_four hi with e|e|e|e
    · exact ni.1 e
    · exact np.1 e
    · exact n2.1 e
    · exact n3.1 e
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  omega

/-- Some prime shift between V and X has few jumps in the transition
window. Only this one window is discarded, with no boundary averaging. -/
lemma shift_window (a F : ℕ → ℕ) {J V X N : ℕ}
    (hj : 0 < J) (hv : 0 < V) (hx : X = 4^J * V) (hn : N = J * X) :
    ∃ p : ℕ, p.Prime ∧ V ≤ p ∧ p ≤ X ∧
      ((range N).filter fun i => F i+p < a i ∧ a i ≤ F i+p+V).card ≤ X := by
  let A := fun j : ℕ => 4^j * V
  have mono : Monotone A := fun i j h => Nat.mul_le_mul_right V (Nat.pow_le_pow_right (by decide) h)
  let W := fun j => (range N).filter fun i => F i + A j < a i ∧ a i ≤ F i + A (j+1)
  have dis (j k : ℕ) (hjk : j < k) : Disjoint (W j) (W k) := by
    apply disjoint_left.mpr
    intro i hi hk
    have := (mem_filter.mp hi).2.2
    have := (mem_filter.mp hk).2.1
    have hle := mono (show j+1 ≤ k by omega)
    omega
  have pair : (range J : Set ℕ).PairwiseDisjoint W := by
    intro j _ k _ ne
    exact (lt_or_gt_of_ne ne).elim (dis j k) (fun h => (dis k j h).symm)
  have sum : (∑ j ∈ range J, (W j).card) ≤ ∑ _j ∈ range J, X := by
    rw [← card_biUnion pair, sum_const, card_range, smul_eq_mul, ← hn, ← card_range N]
    apply card_le_card
    intro i hi
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp h).1
  obtain ⟨j,hj',small⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hj.ne') sum
  have low : V ≤ A j := by simpa [A] using mono (Nat.zero_le j)
  have high : A (j+1) ≤ X := by rw [hx]; exact mono (mem_range.mp hj')
  have step : A (j+1) = 4*A j := by dsimp [A]; ring
  obtain ⟨p,hp,hpl,hpu⟩ := Nat.bertrand (A j) (by omega)
  refine ⟨p,hp,by omega,by omega,le_trans (card_le_card ?_) small⟩
  intro i hi
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,by omega,by omega⟩

/-- Bound exceptional jumps over all frontier bins. -/
lemma all_bins (h : IsA258076 a) {K N B V D : ℕ} (hk : 0 < K) (kv : K ≤ V)
    (nd : N = D*V) (big : N+K+V ≤ B)
    (wide : ((range N).filter fun i => B < a i).card ≤ K)
    (cross : ∀ s t : Finset ℕ, s ⊆ Icc 1 B → t ⊆ Icc 1 B →
      (∀ x ∈ s, ∀ y ∈ t, x.Coprime y) → K ≤ t.card → s.card ≤ K)
    (skew : ∀ (s : Finset ℕ) (f g : ℕ → ℕ),
      (∀ i ∈ s, 0 < f i ∧ f i ≤ B ∧ 0 < g i ∧ g i ≤ B ∧ (f i).Coprime (g i)) →
      (∀ i ∈ s, ∀ j ∈ s, i < j → ¬ (f i).Coprime (g j)) → s.card ≤ K)
    {F : ℕ → ℕ} (hf : ∀ i, F i ≤ i+K ∧ V ∣ F i ∧
      (Icc 1 (F i) \ (range i).image a).card < K ∧
      K ≤ (Icc 1 (F i+V) \ (range i).image a).card) :
    ((range N).filter fun i => 5 ≤ i ∧ F i+V < a i ∧
      ¬ (thueMorse (i-1) ≠ thueMorse i ∧ F i < a (i-1) ∧ a (i-1) ≤ F i+V)).card ≤
      17*K*(D+2) := by
  have pos : 0 < V := by omega
  rw [← card_range (D+2)]
  apply card_le_mul_card_image_of_maps_to (f := fun i => F i / V)
  · intro i hi
    have := mem_range.mp (mem_filter.mp hi).1
    have := (hf i).1
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul pos, add_mul]
    omega
  intro b hb
  let s := ((range N).filter fun i => 5 ≤ i ∧ F i+V < a i ∧
    ¬ (thueMorse (i-1) ≠ thueMorse i ∧ F i < a (i-1) ∧ a (i-1) ≤ F i+V)).filter
    fun i => F i / V = b
  have hit (i : ℕ) (hi : i ∈ s) : F i = b*V := by
    rw [← (mem_filter.mp hi).2, Nat.div_mul_cancel (hf i).2.1]
  rcases s.eq_empty_or_nonempty with he | ne
  · change s.card ≤ _
    simp [he]
  obtain ⟨i,hi⟩ := ne
  have ht : b*V+V ≤ B := by
    rw [← hit i hi]
    have := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    have := (hf i).1
    omega
  apply one_bin h wide cross skew (U := b*V) ht s
  intro j hj
  rw [← hit j hj]
  obtain ⟨jj,jo,jh,bad⟩ := mem_filter.mp (mem_filter.mp hj).1
  exact ⟨jo,mem_range.mp jj,jh,(hf j).2.2.1,(hf j).2.2.2,bad⟩

lemma few_multiples (h : IsA258076 a) {p V N D : ℕ} (hv : 0 < V)
    (hp : V ≤ p) (hn : N = D*V) :
    ((range N).filter fun i => 2 ≤ i ∧ p ∣ a (i-1) ∧ a (i-1) ≤ N+V+V).card ≤ D+3 := by
  rw [← card_range (D+3)]
  apply card_le_card_of_injOn (fun i => a (i-1) / p)
  · intro i hi
    have := (mem_filter.mp hi).2.2.2
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
    have hle := Nat.mul_le_mul_left (D+3) hp
    rw [add_mul] at hle
    omega
  · intro i hi j hj eq
    obtain ⟨_,ii,ip,_⟩ := mem_filter.mp hi
    obtain ⟨_,jj,jp,_⟩ := mem_filter.mp hj
    have e : a (i-1) / p * p = a (j-1) / p * p := congrArg (· * p) eq
    rw [Nat.div_mul_cancel ip, Nat.div_mul_cancel jp] at e
    have := injective_terms h e
    omega

/-- Assign a normal output to itself. Assign a large jump to its predecessor
plus p. That number was used earlier by greediness, but its owner was not
normal: the frontier was no larger then than it is now. -/
lemma packing (h : IsA258076 a) {N p V : ℕ} (hp : p.Prime)
    {F : ℕ → ℕ} (mono : Monotone F) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < N ∧ (F i+p < a i → 2 ≤ i ∧
      thueMorse (i-1) ≠ thueMorse i ∧ F i < a (i-1) ∧ a (i-1) ≤ F i+V ∧
      ¬ p ∣ a (i-1) ∧ F i+p+V < a i)) :
    s.card ≤ F N+p+V := by
  let f := fun i => if F i+p < a i then a (i-1)+p else a i
  have apart (i : ℕ) (hi : i ∈ s) (jump : F i+p < a i) (j : ℕ)
      (normal : ¬ F j+p < a j) : a (i-1)+p ≠ a j := by
    obtain ⟨ii,ch,lo,up,nd,gap⟩ := (hs i hi).2 jump
    intro eq
    have ij : i < j := by
      by_contra! le
      have := mono le
      omega
    have unused (k : ℕ) (hk : k < i) : a k ≠ a (i-1)+p := by
      rw [eq]
      exact earlier_ne h (by omega)
    exact ch ((blocked h ii (by have := hp.pos; omega) unused (by omega)).mp
      (Nat.coprime_self_add_left.mpr (hp.coprime_iff_not_dvd.mpr nd)))
  have count : s.card ≤ (Icc 1 (F N+p+V)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have mi := mono (hs i hi).1.le
      have := positive_terms h i
      apply mem_Icc.mpr
      dsimp [f]
      split
      · next e =>
          have := (hs i hi).2 e
          have := hp.pos
          omega
      · omega
    · intro i hi j hj e
      dsimp only [f] at e
      split at e <;> split at e
      · next x y =>
          have := ((hs i hi).2 x).1
          have := ((hs j hj).2 y).1
          have z := injective_terms h (Nat.add_right_cancel e)
          omega
      · next x y => exact (apart i hi x j y e).elim
      · next x y => exact (apart j hj y i x e.symm).elim
      · exact injective_terms h e
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using count

/-- Count overshoots using a lower bound on the last frontier. -/
lemma overshoots (h : IsA258076 a) {N U K L : ℕ}
    (hu : (Icc 1 U \ (range N).image a).card < K) (hl : N ≤ U+L) :
    ((range N).filter fun i => N < a i).card ≤ K+L := by
  let A := (range N).image a
  have e : A.card = N := by simp only [A, card_image_of_injective _ (injective_terms h), card_range]
  have small : (Icc 1 N \ A).card ≤ K+L := by
    have sub : Icc 1 N \ A ⊆ (Icc 1 U \ A) ∪ Ioc U N := by
      intro x hx
      obtain ⟨hx,no⟩ := mem_sdiff.mp hx
      obtain ⟨lo,hi⟩ := mem_Icc.mp hx
      rcases le_or_gt x U with le|gt
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨lo,le⟩,no⟩)
      · exact mem_union_right _ (mem_Ioc.mpr ⟨gt,hi⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [Nat.card_Ioc]
    change (Icc 1 U \ A).card < K at hu
    omega
  have comp := card_sdiff_add_card_inter (Icc 1 N) A
  have comp' := card_sdiff_add_card_inter A (Icc 1 N)
  rw [inter_comm, Nat.card_Icc, Nat.add_sub_cancel] at comp
  have bound : (A \ Icc 1 N).card ≤ K+L := by omega
  refine le_trans (card_le_card_of_injOn a ?_ (injective_terms h).injOn) bound
  intro i hi
  obtain ⟨hi,lt⟩ := mem_filter.mp hi
  exact mem_sdiff.mpr ⟨mem_image_of_mem _ hi, fun ha => lt.not_ge (mem_Icc.mp ha).2⟩

/- Discard the initial steps, the exceptional bin transitions, the thin
window and the predecessors divisible by the chosen prime. -/
set_option maxHeartbeats 800000 in
lemma density_bound (h : IsA258076 a) {J D X V K N : ℕ}
    (hj : 0 < J) (kv : K ≤ V) (vx : V ≤ X)
    (hx : X = 4^J * V) (hn : N = J*X) (nd : N = D*V)
    (room : 17*K*(D+2) ≤ V) (dv : D+3 ≤ V) (x5 : 5 ≤ X)
    {F : ℕ → ℕ} (mono : Monotone F) (hf : ∀ i, F i ≤ i+K ∧ V ∣ F i ∧
      (Icc 1 (F i) \ (range i).image a).card < K ∧
      K ≤ (Icc 1 (F i+V) \ (range i).image a).card)
    (bad : ((range N).filter fun i => 5 ≤ i ∧ F i+V < a i ∧
      ¬ (thueMorse (i-1) ≠ thueMorse i ∧ F i < a (i-1) ∧ a (i-1) ≤ F i+V)).card ≤
      17*K*(D+2)) :
    ((range N).filter fun i => N < a i).card ≤ 7*X := by
  have hv : 0 < V := by omega
  obtain ⟨p,hp,vp,px,mid⟩ := shift_window a F hj hv hx hn
  let E := (range N).filter fun i => 5 ≤ i ∧ F i+V < a i ∧
    ¬ (thueMorse (i-1) ≠ thueMorse i ∧ F i < a (i-1) ∧ a (i-1) ≤ F i+V)
  let W := (range N).filter fun i => F i+p < a i ∧ a i ≤ F i+p+V
  let M := (range N).filter fun i => 2 ≤ i ∧ p ∣ a (i-1) ∧ a (i-1) ≤ N+V+V
  let Z := (range 5 ∪ E) ∪ (W ∪ M)
  have z : Z.card ≤ 4*X := by
    have e : E.card ≤ V := bad.trans room
    have w : W.card ≤ X := mid
    have m : M.card ≤ V := (few_multiples h hv vp nd).trans dv
    have l := card_union_le (range 5) E
    rw [card_range] at l
    have r := card_union_le W M
    exact (card_union_le _ _).trans (by omega)
  have pack : (range N \ Z).card ≤ F N+p+V := by
    apply packing h hp mono
    intro i hi
    obtain ⟨ri,good⟩ := mem_sdiff.mp hi
    have lt := mem_range.mp ri
    simp only [Z,mem_union,not_or,mem_range] at good
    refine ⟨lt,fun jump => ?_⟩
    have ok : thueMorse (i-1) ≠ thueMorse i ∧ F i < a (i-1) ∧ a (i-1) ≤ F i+V := by
      by_contra fail
      exact good.1.2 (mem_filter.mpr ⟨ri,by omega,by omega,fail⟩)
    refine ⟨by omega,ok.1,ok.2.1,ok.2.2,fun div => ?_,lt_of_not_ge fun le => ?_⟩
    · have := (hf i).1
      exact good.2.2 (mem_filter.mpr ⟨ri,by omega,div,by omega⟩)
    · exact good.2.1 (mem_filter.mpr ⟨ri,jump,le⟩)
  have count := card_le_card_sdiff_add_card (s := range N) (t := Z)
  rw [card_range] at count
  exact (overshoots h (hf N).2.2.1 (show N ≤ F N+6*X by omega)).trans (by omega)

/-- Fixed resolution J. A sufficiently fine but fixed subdivision suffices
to get a discrepancy of at most seven parts in J at all large scales. -/
lemma density (tight : Tight) (cross : CrossSparse) (skew : SkewSparse)
    (h : IsA258076 a) {r : ℕ} (hr : 0 < r) (miss : ∀ i, a i ≠ r)
    (J : ℕ) (hj : 0 < J) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ K : ℕ in atTop,
      ((range (J*A*K)).filter fun i => J*A*K < a i).card ≤ 7*(A*K) := by
  let D := J*4^J
  let R := 20*(D+3)
  let A := 4^J*R
  have rp : 0 < R := by dsimp [R]; omega
  have ap : 0 < A := by dsimp [A]; positivity
  obtain ⟨C,_,hc⟩ := tight a h r hr miss (J*A)
  let c := C+J*A+1+R
  refine ⟨A,ap,?_⟩
  filter_upwards [hc, cross c, skew c, eventually_ge_atTop 5] with K w cr sk k5
  let V := R*K
  let X := A*K
  let N := J*A*K
  have hk : 0 < K := by omega
  have kv : K ≤ V := Nat.le_mul_of_pos_left _ rp
  have hx : X = 4^J * V := Nat.mul_assoc _ _ _
  have vx : V ≤ X := hx.symm ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have hn : N = J*X := Nat.mul_assoc _ _ _
  have nd : N = D*V := by rw [hn,hx]; exact (Nat.mul_assoc _ _ _).symm
  have big : N+K+V ≤ c*K := by
    dsimp [N,V,c]
    simp only [add_mul,one_mul]
    omega
  have wide : ((range N).filter fun i => c*K < a i).card ≤ K := by
    refine (card_le_card ?_).trans w
    intro i hi
    obtain ⟨ri,lt⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ri,lt_of_le_of_lt (Nat.mul_le_mul_right K (by dsimp [c]; omega)) lt⟩
  have room : 17*K*(D+2) ≤ V := by
    rw [show 17*K*(D+2) = (17*(D+2))*K by ring]
    exact Nat.mul_le_mul_right _ (by dsimp [R]; omega)
  have dv : D+3 ≤ V := (show D+3 ≤ R by dsimp [R]; omega).trans (Nat.le_mul_of_pos_right _ hk)
  obtain ⟨F,mono,hf⟩ := frontier a hk kv
  exact density_bound h hj kv vx hx hn nd room dv (by omega) mono hf
    (all_bins h hk kv nd big wide cr sk hf)

lemma rigidity (tight : Tight) (cross : CrossSparse) (skew : SkewSparse)
    (h : IsA258076 a) {r : ℕ} (hr : 0 < r) (miss : ∀ i, a i ≠ r) :
    3*r.totient = r := by
  obtain ⟨t,switch⟩ := missing_switch h hr miss
  obtain ⟨A,ap,ev⟩ := density tight cross skew h hr miss (100*r) (by omega)
  obtain ⟨z,hz⟩ := eventually_atTop.mp ev
  let b := 100*r*A
  let k := z+t+b
  have kp : k < 4^k := Nat.lt_pow_self (by decide)
  let X := A*4^k
  have big : k < X := kp.trans_le (Nat.le_mul_of_pos_left _ ap)
  have sm := hz (4^k) ((show z ≤ k by dsimp [k]; omega).trans kp.le)
  have dev := deviation h r (b*4^k) t switch
  have sch := schedule b k
  have early := card_filter_le (range b) (fun i => thueMorse i = thueMorse (i+1))
  rw [card_range] at early
  have eq : b*4^k = r*(100*X) := by dsimp [b,X]; ring
  have per := periodic r (100*X)
  rw [← eq] at per
  change ((range (b*4^k)).filter fun i => b*4^k < a i).card ≤ 7*X at sm
  have h1 : b*4^k = 100*(r*X) := by rw [eq]; ring
  have h2 : r.totient*(100*X) = 100*(r.totient*X) := by ring
  have h3 : b ≤ k := by dsimp [k]; omega
  have h4 : t ≤ k := by dsimp [k]; omega
  dsimp only at dev sch
  rcases lt_trichotomy (3*r.totient) r with lt | he | gt
  · have := Nat.mul_le_mul_right X (show 3*r.totient+1 ≤ r by omega)
    rw [add_mul,one_mul,mul_assoc] at this
    omega
  · exact he
  · have := Nat.mul_le_mul_right X (show r+1 ≤ 3*r.totient by omega)
    rw [add_mul,one_mul,mul_assoc] at this
    omega

end OMA.ThueMorseSupport

namespace OMA.ThueMorseSupport

open Finset Filter OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

/-! ## Finite sieve, support size and a second moment for the inverse totient ratio -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/proofs/oeis-a360519.lean#L2789-L2796 (via LTS Wiki)
theorem base_pow_le_of_primeFactors {D R : ℕ} {s : Finset ℕ} (hD : 0 < D)
    (hs : s ⊆ D.primeFactors) (hR : ∀ q ∈ s, R ≤ q) :
    R ^ s.card ≤ D := by
  calc
    R ^ s.card = ∏ _q ∈ s, R := (Finset.prod_const R).symm
    _ ≤ ∏ q ∈ s, q := Finset.prod_le_prod' hR
    _ ≤ D := Nat.le_of_dvd hD
      ((Finset.prod_dvd_prod_of_subset s D.primeFactors id hs).trans (Nat.prod_primeFactors_dvd D))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/proofs/oeis-a360519.lean#L2805-L2826 (via LTS Wiki)
theorem floor_error_pow_le {D : ℕ} (hD : 0 < D) (k : ℕ) :
    (2 ^ D.primeFactors.card) ^ k ≤ (2 ^ k) ^ (2 ^ k) * D := by
  let R := 2 ^ k
  let small := D.primeFactors.filter fun q => q < R
  let large := D.primeFactors.filter fun q => ¬ q < R
  have hsc : small.card ≤ R := by
    have hs : small ⊆ Finset.range R := fun q hq =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
    simpa using Finset.card_le_card hs
  have hl : R ^ large.card ≤ D :=
    base_pow_le_of_primeFactors hD (fun _ hq => (Finset.mem_filter.mp hq).1)
      fun _ hq => Nat.le_of_not_gt (Finset.mem_filter.mp hq).2
  have hcard : small.card + large.card = D.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (s := D.primeFactors) fun q => q < R
  have hs' : R ^ small.card ≤ R ^ R :=
    Nat.pow_le_pow_right (by dsimp [R]; exact Nat.pow_pos (by decide)) hsc
  calc
    (2 ^ D.primeFactors.card) ^ k = R ^ D.primeFactors.card := by
      dsimp [R]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = R ^ small.card * R ^ large.card := by rw [← hcard, pow_add]
    _ ≤ R ^ R * D := Nat.mul_le_mul hs' hl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/proofs/Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H1.lean#L3941-L3974 (via LTS Wiki)
lemma prime_subset_dvd {T : Finset ℕ} (pr : ∀ p∈T, p.Prime) (a : ℕ) :
    (∏ p∈T,p) ∣ a ↔ ∀ p∈T,p∣a := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun q : ℕ => q) hp).trans h
  · exact prod_primes_dvd _ (fun p hp => (pr p hp).prime)

lemma prime_mask {T : Finset ℕ} (pr : ∀ p∈T, p.Prime) (a : ℕ) (B : ℝ) :
    (∏ p∈T, if p∣a then B else 0) = if (∏ p∈T,p)∣a then B^T.card else 0 := by
  classical
  split_ifs with all
  · have hit := (prime_subset_dvd pr a).mp all
    simpa [hit] using (show (∏ p∈T, if p∣a then B else 0) = ∏ _∈T,B by
      apply prod_congr rfl
      intro p hp
      rw [if_pos (hit p hp)])
  · have fail : ¬∀ p∈T,p∣a := fun h => all ((prime_subset_dvd pr a).mpr h)
    push Not at fail
    obtain ⟨p,hp,hp'⟩ := fail
    exact prod_eq_zero hp (if_neg hp')

lemma weight_expansion {P : Finset ℕ} (pr : ∀ p∈P,p.Prime) (a : ℕ) (B : ℝ) :
    (1+B)^((P.filter (·∣a)).card) =
      ∑ T∈P.powerset, (if (∏ p∈T,p)∣a then B^T.card else 0) := by
  classical
  calc (1+B)^((P.filter (·∣a)).card) = ∏ p∈P,(1 + if p∣a then B else 0) := by
        rw [← Finset.prod_const]
        rw [Finset.prod_filter]
        apply prod_congr rfl
        intro p _
        split_ifs <;> simp_all
      _ = ∑ T∈P.powerset, (if (∏ p∈T,p)∣a then B^T.card else 0) := by
        rw [Finset.prod_one_add]
        exact sum_congr rfl fun T hT => prime_mask (fun p hp => pr p (mem_powerset.mp hT hp)) a B

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/proofs/Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H1.lean#L3997-L4026 (via LTS Wiki)
lemma multiples_discrepancy {d : ℕ} (hd : 0<d) (v L : ℕ) :
    |(((Ioc v (v+L)).filter (d∣·)).card : ℝ) - (L:ℝ)/d| ≤ 1 := by
  let F (s : Finset ℕ) := s.filter (d∣·)
  have dis : Disjoint (F (Ioc 0 v)) (F (Ioc v (v+L))) :=
    (Ioc_disjoint_Ioc_of_le le_rfl).mono (filter_subset _ _) (filter_subset _ _)
  have eq : F (Ioc 0 v) ∪ F (Ioc v (v+L)) = F (Ioc 0 (v+L)) := by
    dsimp [F]
    rw [←filter_union, Ioc_union_Ioc_eq_Ioc (by omega) (by omega)]
  have count := card_union_of_disjoint dis
  dsimp [F] at eq count
  rw [eq,Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div] at count
  let b := ((Ioc v (v+L)).filter (d∣·)).card
  change (v+L)/d = v/d+b at count
  have m₁ := Nat.mod_add_div v d
  have m₂ := Nat.mod_add_div (v+L) d
  have r₁ := Nat.mod_lt v hd
  have r₂ := Nat.mod_lt (v+L) hd
  have ns : (v+L)%d+d*b=L+v%d := by
    rw [count,Nat.mul_add] at m₂
    omega
  have realEq : (((v+L)%d:ℕ):ℝ)+(d:ℝ)*(b:ℝ) = (L:ℝ)+((v%d:ℕ):ℝ) := by exact_mod_cast ns
  have rd : 0<(d:ℝ) := by exact_mod_cast hd
  have ra : ((v%d:ℕ):ℝ)<d := by exact_mod_cast r₁
  have rb : (((v+L)%d:ℕ):ℝ)<d := by exact_mod_cast r₂
  change |(b:ℝ)-(L:ℝ)/d| ≤ 1
  rw [← mul_le_mul_iff_of_pos_right rd,←abs_of_pos rd,←abs_mul]
  rw [abs_of_pos rd, sub_mul, div_mul_cancel₀ _ rd.ne']
  apply abs_le.mpr
  constructor <;> linarith [show (0:ℝ)≤((v%d:ℕ):ℝ) by positivity,
    show (0:ℝ)≤(((v+L)%d:ℕ):ℝ) by positivity]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/proofs/Erdos13.erdos_13.variants.general.R1.H1.R1.H3.R1.H1.lean#L4030-L4081 (via LTS Wiki)
theorem interval_sieve {P : Finset ℕ} (pr : ∀ p∈P,p.Prime) (v L : ℕ) :
    |(((Ioc v (v+L)).filter (fun a => ∀ p∈P, ¬p∣a)).card : ℝ) -
      (L:ℝ)*∏ p∈P, (1-1/(p:ℝ))| ≤ 2^P.card := by
  classical
  let I := Ioc v (v+L)
  let hit (T : Finset ℕ) := (I.filter ((T.prod id)∣·)).card
  let d (T : Finset ℕ) := T.prod id
  have split : ((I.filter (fun a => ∀ p∈P, ¬p∣a)).card : ℝ) =
      ∑ T∈P.powerset, (-1:ℝ)^T.card*(hit T:ℝ) := by
    have ind (a : ℕ) : (if ∀ p∈P, ¬p∣a then (1:ℝ) else 0) =
        (1+(-1:ℝ))^((P.filter (·∣a)).card) := by
      by_cases all : ∀ p∈P, ¬p∣a
      · have hz : P.filter (·∣a) = ∅ := filter_eq_empty_iff.mpr all
        rw [if_pos all,hz]
        simp
      · have ne : (P.filter (·∣a)).Nonempty := by
          push Not at all
          obtain ⟨p,hp,div⟩ := all
          exact ⟨p,mem_filter.mpr ⟨hp,div⟩⟩
        simp [all, (card_pos.mpr ne).ne']
    calc ((I.filter (fun a => ∀ p∈P, ¬p∣a)).card : ℝ) =
        ∑ a∈I, (if ∀ p∈P, ¬p∣a then (1:ℝ) else 0) := by rw [←sum_filter]; simp
      _ = ∑ a∈I, ∑ T∈P.powerset, (if d T∣a then (-1:ℝ)^T.card else 0) := by
        apply sum_congr rfl
        intro a _
        exact (ind a).trans (weight_expansion pr a (-1))
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro T _
        rw [←sum_filter]
        simp [hit,d,mul_comm]
  have prof : (L:ℝ)*∏ p∈P,(1-1/(p:ℝ)) =
      ∑ T∈P.powerset, (-1:ℝ)^T.card*((L:ℝ)/(d T:ℝ)) := by
    simp_rw [sub_eq_add_neg,← neg_div]
    rw [prod_one_add,Finset.mul_sum]
    apply sum_congr rfl
    intro T _
    simp [d,Finset.prod_div_distrib]
    ring
  change |((I.filter (fun a => ∀ p∈P,¬p∣a)).card:ℝ) - _| ≤ _
  rw [split,prof,←sum_sub_distrib]
  calc _ ≤ ∑ T∈P.powerset, |(-1:ℝ)^T.card*(hit T:ℝ)-(-1:ℝ)^T.card*((L:ℝ)/(d T:ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T∈P.powerset, (1:ℝ) := by
      apply sum_le_sum
      intro T hT
      rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      apply multiples_discrepancy
      apply prod_pos
      exact fun p hp => (pr p (mem_powerset.mp hT hp)).pos
    _ = _ := by simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/proofs/Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R2.H2.lean#L283-L295 (via LTS Wiki)
lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hs a (mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    rw [prod_insert ha, Nat.squarefree_mul_iff]
    refine ⟨?_, ha_prime.squarefree, ih hs_prime⟩
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp_prime := hs_prime p hp
    have hne : a ≠ p := fun h => ha (h ▸ hp)
    exact (Nat.coprime_primes ha_prime hp_prime).mpr hne

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/proofs/Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R2.H2.lean#L297-L317 (via LTS Wiki)
lemma sum_sqfree_divisors_prod_primeFactors {d : ℕ} (hd : d ≠ 0) (ψ : ℕ → ℝ) :
    ∑ k ∈ d.divisors.filter Squarefree, (∏ p ∈ k.primeFactors, ψ p) =
      ∏ p ∈ d.primeFactors, (1 + ψ p) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun k _ => k.primeFactors) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    rw [mem_powerset]
    have hkd : k ∣ d := (Nat.mem_divisors.mp (mem_filter.mp hk).1).1
    exact Nat.primeFactors_mono hkd hd
  · intro k₁ hk₁ k₂ hk₂ heq
    have hsq1 : Squarefree k₁ := (mem_filter.mp hk₁).2
    have hsq2 : Squarefree k₂ := (mem_filter.mp hk₂).2
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
  · intro s hs
    have hs' : s ⊆ d.primeFactors := mem_powerset.mp hs
    have hprimes : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs' hp)
    refine ⟨∏ p ∈ s, p, ?_, Nat.primeFactors_prod hprimes⟩
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hd⟩, squarefree_prod_primes hprimes⟩
    exact (Finset.prod_dvd_prod_of_subset s d.primeFactors id hs').trans
      (Nat.prod_primeFactors_dvd d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/proofs/Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R2.H2.lean#L1169-L1173 (via LTS Wiki)
lemma totient_real_eq_mul_prod_factors (d : ℕ) :
    (d.totient : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹) := by
  have hq := Nat.totient_eq_mul_prod_factors d
  have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
  simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using hr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/proofs/Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R2.H2.lean#L1570-L1759 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
lemma sum_div_totient_sq_le (h : ℕ) :
    ∑ d ∈ Icc 1 h, ((d : ℝ) / (d.totient : ℝ)) ^ 2 ≤ Real.exp 3 * (h : ℝ) := by
  let ψ : ℕ → ℝ := fun p => (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2
  have hterm : ∀ d ∈ Icc 1 h,
      ((d : ℝ) / (d.totient : ℝ)) ^ 2 =
        ∑ k ∈ d.divisors.filter Squarefree, ∏ p ∈ k.primeFactors, ψ p := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hd_pos : 0 < d := by omega
    rw [sum_sqfree_divisors_prod_primeFactors hd_pos.ne' ψ]
    have hdt : (d : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹)⁻¹ := by
      rw [totient_real_eq_mul_prod_factors d, prod_inv_distrib]
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hprod_ne : (∏ p ∈ d.primeFactors, (1 - ((p : ℝ))⁻¹)) ≠ 0 := by
        refine prod_ne_zero_iff.mpr fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      field_simp
    rw [hdt, ← prod_pow]
    refine prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    dsimp only [ψ]
    field_simp
    ring
  rw [sum_congr rfl hterm]
  let K := (Icc 1 h).filter Squarefree
  have hswap : ∑ d ∈ Icc 1 h, ∑ k ∈ d.divisors.filter Squarefree, (∏ p ∈ k.primeFactors, ψ p) =
      ∑ k ∈ K, (∏ p ∈ k.primeFactors, ψ p) * (((Icc 1 h).filter (k ∣ ·)).card : ℝ) := by
    calc ∑ d ∈ Icc 1 h, ∑ k ∈ d.divisors.filter Squarefree, (∏ p ∈ k.primeFactors, ψ p)
        = ∑ d ∈ Icc 1 h, ∑ k ∈ K, if k ∣ d then ∏ p ∈ k.primeFactors, ψ p else 0 := by
          refine sum_congr rfl fun d hd => ?_
          have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
          have hdh : d ≤ h := (mem_Icc.mp hd).2
          have hsub : d.divisors.filter Squarefree ⊆ K := by
            intro k hk
            simp only [mem_filter, Nat.mem_divisors, mem_Icc, K] at hk ⊢
            exact ⟨⟨Nat.pos_of_ne_zero hk.2.ne_zero, le_trans (Nat.le_of_dvd (by omega) hk.1.1) hdh⟩, hk.2⟩
          rw [← sum_subset hsub]
          · refine sum_congr rfl fun k hk => ?_
            rw [if_pos (Nat.mem_divisors.mp (mem_filter.mp hk).1).1]
          · intro k hk hnot
            rw [if_neg]
            intro hkd
            exact hnot (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkd, by omega⟩, (mem_filter.mp hk).2⟩)
      _ = ∑ k ∈ K, ∑ d ∈ Icc 1 h, if k ∣ d then ∏ p ∈ k.primeFactors, ψ p else 0 := sum_comm
      _ = ∑ k ∈ K, (∏ p ∈ k.primeFactors, ψ p) * (((Icc 1 h).filter (k ∣ ·)).card : ℝ) := by
          refine sum_congr rfl fun k _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  have hmult_card : ∀ k ∈ K, (((Icc 1 h).filter (k ∣ ·)).card : ℝ) ≤ (h : ℝ) / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
    have hnat : ((Icc 1 h).filter (k ∣ ·)).card ≤ h / k := by
      have hsub : ((Icc 1 h).filter (k ∣ ·)) ⊆ (Icc 1 (h / k)).image (fun j => k * j) := by
        intro d hd
        simp only [mem_filter, mem_Icc, mem_image] at hd ⊢
        obtain ⟨⟨hd1, hdh⟩, hkd⟩ := hd
        refine ⟨d / k, ⟨?_, Nat.div_le_div_right hdh⟩, Nat.mul_div_cancel' hkd⟩
        have hmul := Nat.mul_div_cancel' hkd
        exact Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmul.symm ▸ (by omega : d ≠ 0)))
      exact (card_le_card hsub).trans (card_image_le.trans (by simp))
    have hdiv : ((h / k : ℕ) : ℝ) ≤ (h : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < k)]
      exact_mod_cast Nat.div_mul_le_self h k
    exact le_trans (by exact_mod_cast hnat) hdiv
  let φ : ℕ → ℝ := fun p => (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)
  have hφ_nn : ∀ p : ℕ, 2 ≤ p → 0 ≤ φ p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hnum : (0 : ℝ) ≤ 2 * (p : ℝ) - 1 := by linarith
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    dsimp only [φ]
    positivity
  have hstep1 : ∑ k ∈ K, (∏ p ∈ k.primeFactors, ψ p) * (((Icc 1 h).filter (k ∣ ·)).card : ℝ) ≤
      (h : ℝ) * ∑ k ∈ K, ∏ p ∈ k.primeFactors, φ p := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk_sq : Squarefree k := (mem_filter.mp hk).2
    have hψ_nn : 0 ≤ ∏ p ∈ k.primeFactors, ψ p := by
      refine prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hnum : (0 : ℝ) ≤ 2 * (p : ℝ) - 1 := by linarith
      dsimp only [ψ]; positivity
    have hmul : (∏ p ∈ k.primeFactors, ψ p) * ((h : ℝ) / (k : ℝ)) =
        (h : ℝ) * ∏ p ∈ k.primeFactors, φ p := by
      have hk_eq : (k : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hk_sq]
      rw [hk_eq]
      have hdiv : (∏ p ∈ k.primeFactors, ψ p) / (∏ p ∈ k.primeFactors, (p : ℝ)) =
          ∏ p ∈ k.primeFactors, φ p := by
        rw [← prod_div_distrib]
        refine prod_congr rfl fun p _ => ?_
        dsimp only [ψ, φ]
        rw [div_div, mul_comm (((p : ℝ) - 1) ^ 2) (p : ℝ)]
      calc (∏ p ∈ k.primeFactors, ψ p) * ((h : ℝ) / ∏ p ∈ k.primeFactors, (p : ℝ))
          = (h : ℝ) * ((∏ p ∈ k.primeFactors, ψ p) / ∏ p ∈ k.primeFactors, (p : ℝ)) := by ring
        _ = (h : ℝ) * ∏ p ∈ k.primeFactors, φ p := by rw [hdiv]
    calc (∏ p ∈ k.primeFactors, ψ p) * (((Icc 1 h).filter (k ∣ ·)).card : ℝ)
        ≤ (∏ p ∈ k.primeFactors, ψ p) * ((h : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (hmult_card k hk) hψ_nn
      _ = (h : ℝ) * ∏ p ∈ k.primeFactors, φ p := hmul
  let P := (Icc 2 h).filter Nat.Prime
  have hstep2 : ∑ k ∈ K, ∏ p ∈ k.primeFactors, φ p ≤ ∏ p ∈ P, (1 + φ p) := by
    rw [Finset.prod_one_add]
    have hinj : Set.InjOn (fun k : ℕ => k.primeFactors) (K : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hk₁).2,
        ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hk₂).2, heq]
    rw [← Finset.sum_image (f := fun s => ∏ p ∈ s, φ p) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun s hs _ => ?_
    · intro s hs
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
      rw [mem_powerset]
      intro p hp
      simp only [mem_filter, mem_Icc, P]
      have hkh : k ≤ h := (mem_Icc.mp (mem_filter.mp hk).1).2
      have hkpos : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      exact ⟨⟨hp_prime.two_le, le_trans (Nat.le_of_dvd hkpos (Nat.dvd_of_mem_primeFactors hp)) hkh⟩,
        hp_prime⟩
    · refine prod_nonneg fun p hp => hφ_nn p ?_
      have hsub := mem_powerset.mp hs hp
      exact (mem_Icc.mp (mem_filter.mp hsub).1).1
  have hstep3 : ∏ p ∈ P, (1 + φ p) ≤ Real.exp 3 := by
    calc ∏ p ∈ P, (1 + φ p)
        ≤ ∏ p ∈ P, Real.exp (φ p) := by
          refine prod_le_prod (fun p hp => by
            have := hφ_nn p (mem_Icc.mp (mem_filter.mp hp).1).1; linarith) fun p _ => by
              linarith [Real.add_one_le_exp (φ p)]
      _ = Real.exp (∑ p ∈ P, φ p) := (Real.exp_sum P φ).symm
      _ ≤ Real.exp 3 := by
          refine Real.exp_le_exp.mpr ?_
          calc ∑ p ∈ P, φ p
              ≤ ∑ n ∈ Icc 2 h, φ n :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                  fun n hn _ => hφ_nn n (mem_Icc.mp hn).1
            _ ≤ ∑ n ∈ Icc 2 h, 3 * (((n : ℝ) - 1)⁻¹ - ((n : ℝ))⁻¹) := by
                refine sum_le_sum fun n hn => ?_
                have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
                have hn0 : (n : ℝ) > 0 := by linarith
                have hn1 : (n : ℝ) - 1 > 0 := by linarith
                dsimp only [φ]
                have hdiff : ((n : ℝ) - 1)⁻¹ - ((n : ℝ))⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
                  field_simp; ring
                rw [hdiff, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
            _ ≤ 3 := by
                rw [← mul_sum]
                have htele : ∑ n ∈ Icc 2 h, (((n : ℝ) - 1)⁻¹ - ((n : ℝ))⁻¹) ≤ 1 := by
                  by_cases hh : h < 2
                  · have hemp : Icc 2 h = ∅ := Icc_eq_empty (by omega)
                    rw [hemp, sum_empty]; norm_num
                  · push Not at hh
                    have hrew : ∑ n ∈ Icc 2 h, (((n : ℝ) - 1)⁻¹ - ((n : ℝ))⁻¹) =
                        ∑ k ∈ range (h - 1),
                          ((((k + 1 : ℕ) : ℝ))⁻¹ - (((k + 2 : ℕ) : ℝ))⁻¹) := by
                      refine Finset.sum_bij (fun n _ => n - 2) ?_ ?_ ?_ ?_
                      · intro n hn; simp only [mem_Icc, mem_range] at hn ⊢; omega
                      · intro n₁ hn₁ n₂ hn₂ heq; simp only [mem_Icc] at hn₁ hn₂; omega
                      · intro k hk; refine ⟨k + 2, ?_, by omega⟩
                        simp only [mem_range, mem_Icc] at hk ⊢; omega
                      · intro n hn
                        have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
                        have h1 : (n : ℝ) - 1 = ((n - 2 + 1 : ℕ) : ℝ) := by
                          have : n = n - 2 + 1 + 1 := by omega
                          have : (n : ℝ) = ((n - 2 + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
                          linarith
                        have h2 : (n : ℝ) = ((n - 2 + 2 : ℕ) : ℝ) := by
                          exact_mod_cast (show n = n - 2 + 2 by omega)
                        rw [h1, ← h2]
                    rw [hrew]
                    have hsub := Finset.sum_range_sub' (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹) (h - 1)
                    have hmatch : ∑ k ∈ range (h - 1),
                          ((((k + 1 : ℕ) : ℝ))⁻¹ - (((k + 2 : ℕ) : ℝ))⁻¹) =
                        ∑ k ∈ range (h - 1),
                          ((((k + 1 : ℕ) : ℝ))⁻¹ - ((((k + 1) + 1 : ℕ) : ℝ))⁻¹) := rfl
                    rw [hmatch, hsub]
                    simp only [zero_add, Nat.cast_one, inv_one]
                    have : (0 : ℝ) ≤ (((h - 1 + 1 : ℕ) : ℝ))⁻¹ := by positivity
                    linarith
                linarith
  calc ∑ k ∈ K, (∏ p ∈ k.primeFactors, ψ p) * (((Icc 1 h).filter (k ∣ ·)).card : ℝ)
      ≤ (h : ℝ) * ∑ k ∈ K, ∏ p ∈ k.primeFactors, φ p := hstep1
    _ ≤ (h : ℝ) * ∏ p ∈ P, (1 + φ p) := mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg h)
    _ ≤ (h : ℝ) * Real.exp 3 := mul_le_mul_of_nonneg_left hstep3 (Nat.cast_nonneg h)
    _ = Real.exp 3 * (h : ℝ) := mul_comm _ _

end OMA.ThueMorseSupport

namespace OMA.ThueMorseSupport

open Finset Filter

/-! ## Coprimality obstructions for two dense sets and for skew sequences -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/reductions/oeis-a047802.R1.lean#L22-L34 (via LTS Wiki)
lemma prime_mass (C : ℝ) : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ C < ∑ p ∈ P, (1:ℝ)/p := by
  classical
  obtain ⟨T,hT⟩ : ∃ T : Finset ℕ,
      C < ∑ p ∈ T, Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p) p := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_le
      (fun p => Set.indicator_nonneg (fun p _ => by positivity) p) h)
  refine ⟨T.filter Nat.Prime,fun p hp => (mem_filter.mp hp).2,?_⟩
  simpa [sum_filter,Set.indicator_apply] using hT

lemma sieve_product (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) :
    0 ≤ (∏ p ∈ P, (1-1/(p:ℝ))) ∧
    (∏ p ∈ P, (1-1/(p:ℝ))) * (1 + ∑ p ∈ P, (1:ℝ)/p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P np ih =>
    obtain ⟨pos,bd⟩ := ih (fun q hq => pr q (mem_insert_of_mem hq))
    have l : (1:ℝ) ≤ p := by exact_mod_cast (pr p (mem_insert_self _ _)).one_le
    have u : 1/(p:ℝ) ≤ 1 := (div_le_self (by norm_num) l)
    have v : 0 ≤ 1/(p:ℝ) := by positivity
    have sp : 0 ≤ ∑ q ∈ P, (1:ℝ)/q := sum_nonneg (fun _ _ => by positivity)
    rw [prod_insert np,sum_insert np]
    refine ⟨mul_nonneg (by linarith) pos, ?_⟩
    rw [mul_comm (1-1/(p:ℝ)),mul_assoc]
    apply le_trans _ bd
    apply mul_le_mul_of_nonneg_left _ pos
    nlinarith [mul_nonneg v sp]

lemma avoid_sparse {C n : ℕ} {P s : Finset ℕ} (pr : ∀ p ∈ P, p.Prime)
    (hn : 2*2^P.card < n) (hs : s ⊆ Icc 1 (C*n))
    (hm : 2*(C:ℝ) ≤ ∑ p ∈ P, (1:ℝ)/p)
    (avoid : ∀ x ∈ s, ∀ p ∈ P, ¬ p ∣ x) : s.card < n := by
  have sub : s ⊆ (Ioc 0 (0+C*n)).filter (fun x => ∀ p ∈ P, ¬p ∣ x) := by
    intro x hx
    obtain ⟨l,u⟩ := mem_Icc.mp (hs hx)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,by omega⟩,avoid x hx⟩
  have est := (abs_le.mp (interval_sieve pr 0 (C*n))).2
  obtain ⟨pos,bd⟩ := sieve_product P pr
  have prod : (∏ p ∈ P, (1-1/(p:ℝ))) * (2*C) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith : 2*(C:ℝ) ≤ 1+∑ p ∈ P, (1:ℝ)/p) pos).trans bd
  have k : (2:ℝ)*2^P.card < n := by exact_mod_cast hn
  refine lt_of_le_of_lt (card_le_card sub) ?_
  rw [Nat.cast_mul] at est
  apply Nat.cast_lt (α := ℝ) |>.mp
  linarith [mul_le_mul_of_nonneg_right prod (Nat.cast_nonneg (α := ℝ) n)]

lemma cross_sparse : CrossSparse := by
  intro C
  obtain ⟨P,pr,big⟩ := prime_mass (4*C)
  filter_upwards [eventually_gt_atTop (2*2^P.card : ℕ)] with n hn
  intro s t hs ht cop many
  classical
  let Q := P.filter fun p => ∀ x ∈ s, ¬p ∣ x
  let R := P.filter fun p => ¬∀ x ∈ s, ¬p ∣ x
  have part : (∑ p ∈ Q, (1:ℝ)/p) + (∑ p ∈ R, (1:ℝ)/p) = ∑ p ∈ P, (1:ℝ)/p :=
    sum_filter_add_sum_filter_not _ _ _
  have ok (A : Finset ℕ) (ha : A ⊆ P) : 2*2^A.card < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (card_le_card ha))) hn
  by_cases large : 2*(C:ℝ) ≤ ∑ p ∈ Q, (1:ℝ)/p
  · exact (avoid_sparse (fun p hp => pr p (mem_filter.mp hp).1)
      (ok Q (filter_subset _ _)) hs large (fun x hx p hp => (mem_filter.mp hp).2 x hx)).le
  · have mass : 2*(C:ℝ) ≤ ∑ p ∈ R, (1:ℝ)/p := by linarith
    refine (many.not_gt (avoid_sparse (fun p hp => pr p (mem_filter.mp hp).1)
      (ok R (filter_subset _ _)) ht mass ?_)).elim
    intro y hy p hp py
    obtain ⟨pp,no⟩ := mem_filter.mp hp
    apply no
    intro x hx px
    exact (pr p pp).not_dvd_one ((cop x hx y hy) ▸ Nat.dvd_gcd px py)

/-- The colorings extending any one pair have cardinality at least
2^|U| / n. The forced colors only use the prime factors of the product. -/
lemma skew_sparse : SkewSparse := by
  intro C
  let D := (2^4)^(2^4) * C^2
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop 1] with n hn hn1
  intro s f g bound skew
  let U := Icc 1 (C*n)
  let A := fun i => (f i).primeFactors
  let B := fun i => (g i).primeFactors
  let W := fun i => U \ (A i ∪ B i)
  let colors := fun i => (W i).powerset.image (fun z => A i ∪ z)
  have sub {x : ℕ} (hx : 0 < x) (xu : x ≤ C*n) : x.primeFactors ⊆ U := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
      (Nat.le_of_dvd hx (Nat.dvd_of_mem_primeFactors hp)).trans xu⟩
  have fits (i : ℕ) (hi : i ∈ s) : A i ∪ B i ⊆ U := by
    obtain ⟨fp,fl,gp,gl,_⟩ := bound i hi
    exact union_subset (sub fp fl) (sub gp gl)
  have extends' (i : ℕ) (hi : i ∈ s) {z : Finset ℕ} (hz : z ∈ colors i) :
      A i ⊆ z ∧ Disjoint (B i) z ∧ z ⊆ U := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    have inc := mem_powerset.mp hw
    refine ⟨subset_union_left,disjoint_left.mpr ?_,union_subset
      (subset_union_left.trans (fits i hi)) (inc.trans sdiff_subset)⟩
    intro p pb h
    rcases mem_union.mp h with pa|pw
    · have co := (bound i hi).2.2.2.2
      exact (Nat.prime_of_mem_primeFactors pa).not_dvd_one (co ▸
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors pa) (Nat.dvd_of_mem_primeFactors pb))
    · exact (mem_sdiff.mp (inc pw)).2 (mem_union_right _ pb)
  have dis (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (ij : i < j) :
      Disjoint (colors i) (colors j) := by
    apply disjoint_left.mpr
    intro z zi zj
    apply skew i hi j hj ij
    apply Nat.coprime_of_dvd
    intro p hp pf pg
    exact disjoint_left.mp (extends' j hj zj).2.1
      (Nat.mem_primeFactors.mpr ⟨hp,pg,(bound j hj).2.2.1.ne'⟩)
      ((extends' i hi zi).1 (Nat.mem_primeFactors.mpr ⟨hp,pf,(bound i hi).1.ne'⟩))
  have pair : (s : Set ℕ).PairwiseDisjoint colors := by
    intro i hi j hj ne
    exact (lt_or_gt_of_ne ne).elim (dis i hi j hj) (fun h => (dis j hj i hi h).symm)
  have size (i : ℕ) (hi : i ∈ s) : 2^U.card ≤ (colors i).card * n := by
    obtain ⟨fp,fl,gp,gl,_⟩ := bound i hi
    have small : 2^(A i ∪ B i).card ≤ n := by
      apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
      have bd := floor_error_pow_le (Nat.mul_pos fp gp) 4
      rw [Nat.primeFactors_mul fp.ne' gp.ne'] at bd
      refine bd.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul fl gl)).trans ?_)
      calc
        _ = D*n^2 := by dsimp [D]; ring
        _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (hn.trans (by nlinarith))
        _ = n^4 := by ring
    have inj : Set.InjOn (fun z => A i ∪ z) (W i).powerset := by
      have back (z : Finset ℕ) (hz : z ∈ (W i).powerset) : (A i ∪ z) \ A i = z := by
        apply union_sdiff_cancel_left
        exact disjoint_left.mpr (fun p pa pz =>
          (mem_sdiff.mp (mem_powerset.mp hz pz)).2 (mem_union_left _ pa))
      intro x hx y hy e
      exact (back x hx).symm.trans ((congrArg (· \ A i) e).trans (back y hy))
    have eq := card_sdiff_add_card_eq_card (fits i hi)
    dsimp only [colors]
    rw [card_image_of_injOn inj,card_powerset,← eq,pow_add]
    exact Nat.mul_le_mul_left _ small
  have inc : s.biUnion colors ⊆ U.powerset := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    exact mem_powerset.mpr (extends' i hi hz).2.2
  have ct := card_le_card inc
  rw [card_biUnion pair,card_powerset] at ct
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^U.card)
  calc
    2^U.card * s.card = ∑ _i ∈ s, 2^U.card := by simp [mul_comm]
    _ ≤ ∑ i ∈ s, (colors i).card * n := sum_le_sum size
    _ ≤ 2^U.card * n := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ ct

end OMA.ThueMorseSupport

namespace OMA.ThueMorseSupport

open Finset Filter

/-! ## A weighted interval covering argument for the growth bound

For each threshold t, use the first E outputs above it in order of
value, not time. Their distances from t are controlled by the sieve.
Counting the incidences in the other order replaces a sorted list and
the separate estimates for its successive gaps.
-/

noncomputable def weight (d : ℕ) : ℝ := d / (d.totient : ℝ)

lemma weight_nonneg (d : ℕ) : 0 ≤ weight d := by unfold weight; positivity

lemma weight_le {d : ℕ} (hd : 0 < d) : weight d ≤ 2^d.primeFactors.card := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  unfold weight
  rw [div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hd : (0:ℝ) < d.totient)]
  rw [totient_real_eq_mul_prod_factors d,mul_left_comm]
  refine le_mul_of_one_le_right h.le ?_
  rw [← Finset.prod_const, ← prod_mul_distrib]
  apply one_le_prod
  intro p hp
  have l : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) l
  rw [one_div] at inv
  linarith

lemma error_scale {B : ℕ} (hb : 0 < B) :
    ∃ E : ℕ, 0 < E ∧ E^4 ≤ (2^4)^(2^4)*B ∧
      ∀ d : ℕ, 0 < d → d ≤ B → 2^d.primeFactors.card ≤ E := by
  let f := fun d : ℕ => (2:ℕ)^d.primeFactors.card
  let s := Icc 1 B
  have ne : s.Nonempty := ⟨B,mem_Icc.mpr ⟨hb,le_rfl⟩⟩
  obtain ⟨x,hx,eq⟩ := s.exists_mem_eq_sup ne f
  obtain ⟨xp,le⟩ := mem_Icc.mp hx
  refine ⟨s.sup f,?_,?_,fun d dp db => le_sup (f := f) (mem_Icc.mpr ⟨dp,db⟩)⟩
  · rw [eq]; dsimp [f]; positivity
  · rw [eq]
    exact (floor_error_pow_le xp 4).trans (Nat.mul_le_mul_left _ le)

lemma sieve_distance {d t x E : ℕ} (hd : 0 < d) (err : 2^d.primeFactors.card ≤ E)
    (tx : t < x) (few : ((Ioc t x).filter (Nat.Coprime d)).card ≤ E) :
    ((x-t : ℕ) : ℝ) ≤ 2*(E:ℝ)*weight d := by
  have est := (abs_le.mp (interval_sieve
    (P := d.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp) t (x-t))).1
  rw [Nat.add_sub_of_le tx.le] at est
  have sub : ((Ioc t x).filter fun a => ∀ p ∈ d.primeFactors, ¬p ∣ a) ⊆
      (Ioc t x).filter (Nat.Coprime d) := by
    intro a ha
    obtain ⟨ha,avoid⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,Nat.coprime_of_dvd (fun p hp div =>
      avoid p (Nat.mem_primeFactors.mpr ⟨hp,div,hd.ne'⟩))⟩
  have ct : ((((Ioc t x).filter fun a => ∀ p ∈ d.primeFactors, ¬p ∣ a).card) : ℝ) ≤ E :=
    by exact_mod_cast (card_le_card sub).trans few
  have he : (2:ℝ)^d.primeFactors.card ≤ E := by exact_mod_cast err
  have bd : ((x-t : ℕ) : ℝ)*(∏ p ∈ d.primeFactors, (1-1/(p:ℝ))) ≤ 2*(E:ℝ) := by linarith
  simp only [one_div] at bd
  unfold weight
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hd : (0:ℝ) < d.totient),
    totient_real_eq_mul_prod_factors d]
  linarith only [mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg (α := ℝ) d)]

/- For t far enough below Q, choose the smallest output above t which
is too far away. Every smaller output above t must be close. If fewer
than E are close, the sieve distance estimate also covers that output. -/
lemma coverage_at {s : Finset ℕ} {x d : ℕ → ℕ} {E Q t : ℕ}
    (inj : Set.InjOn x s) (top : ∃ i ∈ s, x i = Q)
    (far : t < Q-2*E^2)
    (err : ∀ i ∈ s, 0 < d i ∧ 2^(d i).primeFactors.card ≤ E)
    (incl : ∀ i ∈ s, t < x i →
      ((Ioc t (x i)).filter (Nat.Coprime (d i))).card ≤
        (s.filter fun j => t < x j ∧ x j ≤ x i).card) :
    E ≤ (s.filter fun i => t < x i ∧ x i-t ≤ ⌊2*(E:ℝ)*weight (d i)⌋₊).card := by
  classical
  let close := s.filter fun i => t < x i ∧ x i-t ≤ ⌊2*(E:ℝ)*weight (d i)⌋₊
  let bad := s.filter fun i => t < x i ∧ i ∉ close
  have ne : (bad.image x).Nonempty := by
    obtain ⟨i,hi,eq⟩ := top
    refine ⟨x i,mem_image_of_mem _ (mem_filter.mpr ⟨hi,by omega,?_⟩)⟩
    intro hc
    obtain ⟨pos,bound⟩ := err i hi
    have w : weight (d i) ≤ (E:ℝ) := (weight_le pos).trans (by exact_mod_cast bound)
    have fit : x i-t ≤ 2*E^2 := by
      apply Nat.cast_le (α := ℝ) |>.mp
      have le := (Nat.cast_le (α := ℝ)).mpr (mem_filter.mp hc).2.2
      have fl := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ 2*(E:ℝ)) (weight_nonneg (d i)))
      push_cast
      exact (le.trans fl).trans ((mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 2*(E:ℝ))).trans_eq
        (by ring))
    omega
  obtain ⟨i,hi,eq⟩ := mem_image.mp ((bad.image x).min'_mem ne)
  obtain ⟨si,ti,no⟩ := mem_filter.mp hi
  by_contra! small
  have sub : (s.filter fun j => t < x j ∧ x j ≤ x i) ⊆ insert i close := by
    intro j hj
    obtain ⟨sj,tj,le⟩ := mem_filter.mp hj
    by_cases h : j ∈ close
    · exact mem_insert_of_mem h
    have lo : x i ≤ x j := eq.trans_le ((bad.image x).min'_le _
      (mem_image_of_mem _ (mem_filter.mpr ⟨sj,tj,h⟩)))
    exact mem_insert.mpr (Or.inl (inj sj si (le_antisymm le lo)))
  have count := (incl i si ti).trans ((card_le_card sub).trans (card_insert_le _ _))
  have e := err i si
  exact no (mem_filter.mpr ⟨si,ti,Nat.le_floor (sieve_distance e.1 e.2 ti
    (count.trans (show close.card+1 ≤ E from small)))⟩)

lemma cover_max {s : Finset ℕ} {x d : ℕ → ℕ} {E Q A : ℕ}
    (ep : 0 < E) (inj : Set.InjOn x s) (top : ∃ i ∈ s, x i = Q)
    (err : ∀ i ∈ s, 0 < d i ∧ 2^(d i).primeFactors.card ≤ E)
    (incl : ∀ t ≥ A, ∀ i ∈ s, t < x i →
      ((Ioc t (x i)).filter (Nat.Coprime (d i))).card ≤
        (s.filter fun j => t < x j ∧ x j ≤ x i).card) :
    (Q:ℝ) ≤ (A:ℝ) + 2*(E:ℝ)^2 + 2 * ∑ i ∈ s, weight (d i) := by
  classical
  let L := fun i => ⌊2*(E:ℝ)*weight (d i)⌋₊
  let T := Ico A (Q-2*E^2)
  let R := fun t i => t < x i ∧ x i-t ≤ L i
  have low (t : ℕ) (ht : t ∈ T) : E ≤ (bipartiteAbove R s t).card :=
    coverage_at inj top (mem_Ico.mp ht).2 err (incl t (mem_Ico.mp ht).1)
  have high (i : ℕ) (_hi : i ∈ s) : (bipartiteBelow R T i).card ≤ L i := by
    have sub : bipartiteBelow R T i ⊆ Ico (x i-L i) (x i) := by
      intro t ht
      obtain ⟨_,lt,le⟩ := mem_filter.mp ht
      exact mem_Ico.mpr ⟨by omega,lt⟩
    exact (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)
  have inc : T.card * E ≤ ∑ i ∈ s, L i := by
    have bd := sum_le_sum low
    rw [sum_const,smul_eq_mul,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at bd
    exact bd.trans (sum_le_sum high)
  have count : (T.card:ℝ) ≤ 2*∑ i ∈ s, weight (d i) := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast ep : (0:ℝ) < E)
    calc
      (T.card:ℝ)*E ≤ ∑ i ∈ s, (L i:ℝ) := by exact_mod_cast inc
      _ ≤ ∑ i ∈ s, 2*(E:ℝ)*weight (d i) := sum_le_sum fun i _ =>
        Nat.floor_le (mul_nonneg (by positivity) (weight_nonneg _))
      _ = _ := by rw [← mul_sum]; ring
  have rem : Q ≤ A + 2*E^2 + T.card := by dsimp [T]; rw [Nat.card_Ico]; omega
  have rem' : (Q:ℝ) ≤ (A:ℝ) + 2*(E:ℝ)^2 + T.card := by exact_mod_cast rem
  linarith

lemma weight_sum {s : Finset ℕ} {d : ℕ → ℕ} {B N : ℕ}
    (inj : Set.InjOn d s) (bounded : ∀ i ∈ s, 0 < d i ∧ d i ≤ B)
    (size : s.card ≤ N) :
    (∑ i ∈ s, weight (d i))^2 ≤ (N:ℝ) * (Real.exp 3 * B) := by
  have sum : (∑ i ∈ s, weight (d i)^2) ≤ Real.exp 3 * B := by
    rw [← sum_image (f := fun j => weight j ^ 2) inj]
    refine le_trans ?_ (sum_div_totient_sq_le B)
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr (bounded i hi)
    · intro j _ _
      exact sq_nonneg _
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => weight (d i))
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at cs
  exact cs.trans (mul_le_mul (by exact_mod_cast size) sum
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end OMA.ThueMorseSupport

namespace OMA.ThueMorseSupport

open Finset Filter OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

/-! ## Linear growth under the assumption of a permanent omission -/

variable {a : ℕ → ℕ}

lemma before_share {i : ℕ} (hi : 2 ≤ i) (rep : thueMorse i = thueMorse (i+1)) :
    thueMorse (i-1) ≠ thueMorse i := by
  intro eq
  have no := isolated_repeat (i-1)
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at no
  exact no eq rep

lemma late_change {r t : ℕ}
    (sw : ∀ i ≥ t, r.Coprime (a i) ↔ thueMorse i = thueMorse (i+1))
    {j : ℕ} (large : (range (t+3)).sup a < a j) (co : r.Coprime (a j)) :
    2 ≤ j ∧ thueMorse (j-1) ≠ thueMorse j := by
  have late : t+3 ≤ j := by
    by_contra! lt
    exact large.not_ge (le_sup (f := a) (mem_range.mpr lt))
  exact ⟨by omega, before_share (by omega) ((sw j (by omega)).mp co)⟩

/-- If the predecessor is x, test the first multiple with multiplier
1 mod r constructed above the bound U for changes and early terms. -/
lemma next_multiple {x r U : ℕ} (hr : 0 < r) (hx : 1 < x)
    (co : r.Coprime x) (le : x ≤ U) :
    ∃ z, U < z ∧ z ≤ (r+2)*U ∧ r.Coprime z ∧ ¬ Nat.Coprime z x := by
  let k := U/(x*r)+1
  have pos : 0 < x*r := Nat.mul_pos (by omega) hr
  have lo : U < x*r*k := Nat.lt_mul_div_succ _ pos
  have hi : x*r*k ≤ U+x*r := by
    dsimp [k]
    rw [Nat.mul_add_one]
    exact Nat.add_le_add_right (Nat.mul_div_le U (x*r)) _
  refine ⟨x*(r*k+1),?_,?_,co.mul_right ?_,Nat.not_coprime_of_dvd_of_dvd hx
    (dvd_mul_right _ _) (dvd_refl _)⟩
  · rw [Nat.mul_add_one, ← mul_assoc]; omega
  · have := Nat.mul_le_mul_right r le
    rw [Nat.mul_add_one, ← mul_assoc,add_mul,mul_comm r U]
    omega
  · apply Nat.Coprime.of_dvd_left (dvd_mul_right r k)
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

lemma share_bound (h : IsA258076 a) {r t N : ℕ} (hr : 0 < r)
    (sw : ∀ i ≥ t, r.Coprime (a i) ↔ thueMorse i = thueMorse (i+1))
    (A Q : ℕ) (ha : A = (range (t+3)).sup a)
    (hq : ∀ i < N, 2 ≤ i → thueMorse (i-1) ≠ thueMorse i → a i ≤ Q) :
    (range N).sup a ≤ (r+2)*(A+Q) := by
  apply Finset.sup_le
  intro i hi
  have lt := mem_range.mp hi
  have lim : A+Q ≤ (r+2)*(A+Q) := Nat.le_mul_of_pos_left _ (by omega)
  by_cases small : i < t+3
  · have : a i ≤ A := ha.symm ▸ le_sup (f := a) (mem_range.mpr small)
    omega
  by_cases ch : thueMorse (i-1) ≠ thueMorse i
  · have := hq i lt (by omega) ch
    omega
  have rep := not_not.mp ch
  have rep' : thueMorse (i-1) = thueMorse (i-1+1) := by
    rw [show i-1+1=i by omega]; exact rep
  have co := (sw (i-1) (by omega)).mpr rep'
  have le := hq (i-1) (by omega) (by omega) (before_share (by omega) rep')
  have x : 1 < a (i-1) := by
    have ne := earlier_ne h (by omega : 0 < i-1)
    rw [h.1] at ne
    have := positive_terms h (i-1)
    omega
  obtain ⟨z,zl,zu,zc,no⟩ := next_multiple hr x co (show a (i-1) ≤ A+Q by omega)
  have fresh (j : ℕ) (hj : j < i) : a j ≠ z := by
    intro eq
    have c := late_change sw (j := j) (by omega) (by rw [eq]; exact zc)
    have := hq j (by omega) c.1 c.2
    omega
  exact ((h.2.2 i (by omega)).2 ⟨by omega,fresh,fun _ => no,fun ne => (ne rep).elim⟩).trans zu

/-- An integer y in (u,a i] coprime to r times the predecessor has
already occurred by i, and the missing-value switch puts it at a change. -/
lemma change_inclusion (h : IsA258076 a) {r t N : ℕ}
    (sw : ∀ i ≥ t, r.Coprime (a i) ↔ thueMorse i = thueMorse (i+1))
    (u : ℕ) (hu : (range (t+3)).sup a ≤ u)
    (i : ℕ) (hi : i < N) (ii : 2 ≤ i) (ch : thueMorse (i-1) ≠ thueMorse i) :
    let s := (range N).filter fun j => 2 ≤ j ∧ thueMorse (j-1) ≠ thueMorse j
    ((Ioc u (a i)).filter (Nat.Coprime (r*a (i-1)))).card ≤
      (s.filter fun j => u < a j ∧ a j ≤ a i).card := by
  intro s
  refine le_trans (card_le_card ?_) (card_image_le (f := a))
  intro y hy
  obtain ⟨hy,co⟩ := mem_filter.mp hy
  obtain ⟨lo,up⟩ := mem_Ioc.mp hy
  obtain ⟨rc,bc⟩ := Nat.coprime_mul_iff_left.mp co
  have seen : ∃ j ≤ i, a j = y := by
    rcases up.eq_or_lt with eq|lt
    · exact ⟨i, le_rfl, eq.symm⟩
    by_contra! no
    exact ch ((blocked h ii (by omega : 0 < y) (fun j hj => no j hj.le) lt).mp bc.symm)
  obtain ⟨j,ji,eq⟩ := seen
  have c := late_change sw (j := j) (by omega) (by rw [eq]; exact rc)
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),c⟩,
    by omega,by omega⟩,eq⟩

lemma growth_algebra (M N A Q r E W K : ℝ)
    (mp : 1 ≤ M) (np : 1 ≤ N) (rp : 0 ≤ r) (kp : 0 ≤ K)
    (share : M ≤ (r+2)*(A+Q)) (cov : Q ≤ A + 2*E^2 + 2*W)
    (err : E^4 ≤ K*(r*M)) (mom : W^2 ≤ N*(Real.exp 3*(r*M))) :
    M ≤ ((r+2)^2 * 12 * (A^2 + K*r + Real.exp 3*r))*N := by
  have mpos : 0 < M := by linarith
  have np' : 0 < N := by linarith
  have up : M ≤ (r+2)*(2*(A+E^2+W)) := by
    apply share.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  have sq : (2*(A+E^2+W))^2 ≤ 12*(A^2+E^4+W^2) := by
    nlinarith only [sq_nonneg (A-E^2), sq_nonneg (A-W), sq_nonneg (E^2-W)]
  have a := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le np mp) (sq_nonneg A)
  have e := le_mul_of_one_le_left (by positivity : 0 ≤ K*(r*M)) np
  apply le_of_mul_le_mul_right _ mpos
  calc
    M*M = M^2 := by ring
    _ ≤ ((r+2)*(2*(A+E^2+W)))^2 := pow_le_pow_left₀ mpos.le up _
    _ = (r+2)^2 * (2*(A+E^2+W))^2 := mul_pow _ _ _
    _ ≤ (r+2)^2 * (12*(A^2+E^4+W^2)) := mul_le_mul_of_nonneg_left sq (sq_nonneg _)
    _ ≤ (r+2)^2 * (12*((A^2 + K*r + Real.exp 3*r)*(N*M))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith only [a,err,e,mom]
    _ = _ := by ring

/- The uniform bound involves the early prefix and r, but not the
length of the prefix being estimated. -/
set_option maxHeartbeats 800000 in
lemma linear (h : IsA258076 a) {r : ℕ} (hr : 0 < r) (miss : ∀ i, a i ≠ r) :
    ∃ L : ℕ, ∀ N ≥ 4, (range N).sup a ≤ L*N := by
  obtain ⟨t,sw⟩ := missing_switch h hr miss
  let A := (range (t+3)).sup a
  let K : ℕ := (2^4)^(2^4)
  let C := ((r:ℝ)+2)^2 * 12 * ((A:ℝ)^2 + (K:ℝ)*r + Real.exp 3*r)
  refine ⟨⌈C⌉₊,?_⟩
  intro N hn
  let M := (range N).sup a
  have mp : 1 ≤ M := (positive_terms h 0).trans_le (le_sup (f := a) (mem_range.mpr (by omega : 0 < N)))
  let s := (range N).filter fun i => 2 ≤ i ∧ thueMorse (i-1) ≠ thueMorse i
  let Q := s.sup a
  have ne : s.Nonempty := ⟨3,mem_filter.mpr ⟨mem_range.mpr (by omega),by decide,by decide⟩⟩
  obtain ⟨j,hj,qj⟩ := s.exists_mem_eq_sup ne a
  have sh : M ≤ (r+2)*(A+Q) := share_bound h hr sw A Q rfl
    (fun i hi ii ch => le_sup (mem_filter.mpr ⟨mem_range.mpr hi,ii,ch⟩))
  let d := fun i => r * a (i-1)
  have inj : Set.InjOn d s := by
    intro i hi j hj eq
    have := (mem_filter.mp hi).2.1
    have := (mem_filter.mp hj).2.1
    have diff : i-1 = j-1 := injective_terms h (Nat.eq_of_mul_eq_mul_left hr eq)
    omega
  have bounded (i : ℕ) (hi : i ∈ s) : 0 < d i ∧ d i ≤ r*M := by
    have lt := mem_range.mp (mem_filter.mp hi).1
    exact ⟨Nat.mul_pos hr (positive_terms h _),Nat.mul_le_mul_left _
      (le_sup (f := a) (mem_range.mpr (by omega : i-1 < N)))⟩
  obtain ⟨E,ep,err,uni⟩ := error_scale (Nat.mul_pos hr mp)
  let W := ∑ i ∈ s, weight (d i)
  have mom : W^2 ≤ (N:ℝ) * (Real.exp 3 * ((r*M:ℕ):ℝ)) := weight_sum inj bounded
    ((card_filter_le _ _).trans (card_range N).le)
  have cov : (Q:ℝ) ≤ (A:ℝ) + 2*(E:ℝ)^2 + 2*W := by
    apply cover_max (s := s) (x := a) (d := d) ep (injective_terms h).injOn ⟨j,hj,qj.symm⟩
    · intro i hi
      exact ⟨(bounded i hi).1,uni _ (bounded i hi).1 (bounded i hi).2⟩
    · intro u hu i hi _
      obtain ⟨ri,ii,ch⟩ := mem_filter.mp hi
      exact change_inclusion h sw u hu i (mem_range.mp ri) ii ch
  have bound : (M:ℝ) ≤ C*N := by
    refine growth_algebra M N A Q r E W K (by exact_mod_cast mp)
      (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity) (by positivity) ?_ cov ?_ ?_
    · exact_mod_cast sh
    · exact_mod_cast err
    · rwa [Nat.cast_mul] at mom
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact bound.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))

lemma tightness : Tight := by
  intro a h r hr miss D
  obtain ⟨L,bd⟩ := linear h hr miss
  refine ⟨L*D+1,by omega,?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  by_cases dz : D = 0
  · simp [dz]
  have dn : 4 ≤ D*n := hn.trans (Nat.le_mul_of_pos_left _ (by omega))
  have empty : ((range (D*n)).filter fun i => (L*D+1)*n < a i) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro i hi
    have le := (le_sup (f := a) hi).trans (bd _ dn)
    rw [add_mul,mul_assoc,one_mul]
    omega
  rw [empty,card_empty]
  exact Nat.zero_le _

end OMA.ThueMorseSupport

namespace OMA.ThueMorseSupport

open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

variable {a : ℕ → ℕ}

/-- Every omitted positive value has exactly the prime factors of six.
Compare the two periodic coprimality filters on one period of r. -/
theorem omission_support (h : IsA258076 a) {r : ℕ} (hr : 0 < r)
    (miss : ∀ i, a i ≠ r) : r.primeFactors = (6:ℕ).primeFactors := by
  have eq := rigidity tightness cross_sparse skew_sparse h hr miss
  have even : 2 ∣ r := by
    rcases Nat.even_or_odd r with e | o
    · exact even_iff_two_dvd.mp e
    obtain ⟨i,hi⟩ := odd_occurs h o
    exact (miss i hi).elim
  have div : 6 ∣ r := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd even
    ⟨r.totient,eq.symm⟩
  let I := Ico 1 (1+r)
  have filters : I.filter (Nat.Coprime r) = I.filter (Nat.Coprime 6) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hi,hc⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hi,Nat.Coprime.of_dvd_left div hc⟩
    · have count : (I.filter (Nat.Coprime r)).card = r.totient := by
        simpa only [I,mul_one] using periodic r 1
      obtain ⟨b,hb⟩ := div
      have count6 := periodic 6 b
      rw [← hb] at count6
      rw [count]
      change (I.filter (Nat.Coprime 6)).card = 2*b at count6
      omega
  apply Subset.antisymm _ (Nat.primeFactors_mono div hr.ne')
  intro p hp
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨prime,?_,by decide⟩
  by_contra no
  have member : p ∈ I.filter (Nat.Coprime 6) := mem_filter.mpr
    ⟨mem_Ico.mpr ⟨prime.one_le, by have := Nat.le_of_dvd hr dvd; omega⟩,
      (prime.coprime_iff_not_dvd.mpr no).symm⟩
  rw [← filters] at member
  exact prime.coprime_iff_not_dvd.mp (mem_filter.mp member).2.symm dvd

end OMA.ThueMorseSupport

end

-- H2Prior258
section

-- Reduction oeis-a258076.R1.H2.R1 of step oeis-a258076.R1.H2
-- Credit: @HoganV

/-!
# A258076: odd candidates and fluctuations of the sharing schedule

An even omission would eventually make the coprimality pattern agree
with the schedule. Matching the leading density is not enough: over a
block of length 4^k the mean absolute discrepancy grows at least as
sqrt(k/6). We count the cost of these fluctuations in skipped odd
candidates. The proof uses no distributional estimates about primes.

Source: https://oeis.org/A258076, permutation conjecture.
-/

namespace OMA.R_oeis_a258076_R1_H2_R1

open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

/-! ## Second and fourth moments, computed over a complete block -/

-- The count recurrence adapts the first part of R1.scheduled_count.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f52208a60e09f969509110976a9b8b3a45bb9b18/reductions/oeis-a258076.R1.lean#L190-L214 (via LTS Wiki)
lemma discrepancy :
    ∃ D : ℕ → ℤ, D 0 = 0 ∧
      (∀ j, D (4*j) = D j ∧ D (4*j+1) = D j-1 ∧
        D (4*j+2) = D j+1 ∧ D (4*j+3) = D j) ∧
      ∀ n, D n = 3 * (((range n).filter
        fun i => thueMorse i = thueMorse (i+1)).card : ℤ) - n := by
  let S := fun n => ((range n).filter fun i => thueMorse i = thueMorse (i+1)).card
  have inc (i : ℕ) : S (i+1) = S i + if thueMorse i = thueMorse (i+1) then 1 else 0 := by
    simp only [S, range_add_one, filter_insert]
    split <;> simp_all
  have step (i : ℕ) : S (4*i+1) = S (4*i) ∧ S (4*i+2) = S (4*i)+1 ∧
      S (4*i+3) = S (4*i)+1 := by
    have b := repeat_block i
    have b0 := inc (4*i)
    have b1 := inc (4*i+1)
    have b2 := inc (4*i+2)
    rw [if_neg b.1] at b0
    rw [if_pos b.2.1] at b1
    change S (4*i+2) = S (4*i+1) + 1 at b1
    rw [if_neg b.2.2] at b2
    change S (4*i+3) = S (4*i+2) + 0 at b2
    omega
  have block (i : ℕ) : S (4*i) = i + S i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have b := step i
      have b3 := inc (4*i+3)
      change S (4*i+4) = S (4*i+3) + if thueMorse (4*i+3) = thueMorse (4*i+4) then 1 else 0 at b3
      simp only [repeat_four i] at b3
      rw [show 4*(i+1)=4*i+4 by omega,inc i]
      omega
  refine ⟨fun n => 3*(S n:ℤ)-n,by simp [S],?_,fun _ => rfl⟩
  intro i
  have := step i
  have := block i
  dsimp only
  omega

lemma four_sum (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range (4*n), f i) =
      ∑ i ∈ range n, (f (4*i) + f (4*i+1) + f (4*i+2) + f (4*i+3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4*(n+1) = 4*n+3+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

lemma moments (D : ℕ → ℤ) (zero : D 0 = 0)
    (step : ∀ j, D (4*j) = D j ∧ D (4*j+1) = D j-1 ∧
      D (4*j+2) = D j+1 ∧ D (4*j+3) = D j) (k : ℕ) :
    (∑ i ∈ range (4^k), D i) = 0 ∧
    2*(∑ i ∈ range (4^k), D i ^ 2) = (k:ℤ) * 4^k ∧
    4*(∑ i ∈ range (4^k), D i ^ 4) = (3*(k:ℤ)^2-k) * 4^k := by
  induction k with
  | zero => simp [zero]
  | succ k ih =>
    have blocks (f g : ℤ → ℤ)
        (eq : ∀ z, f z + f (z-1) + f (z+1) + f z = g z) :
        (∑ i ∈ range (4^(k+1)), f (D i)) = ∑ i ∈ range (4^k), g (D i) := by
      rw [pow_succ',four_sum]
      apply sum_congr rfl
      intro i _
      obtain ⟨e0,e1,e2,e3⟩ := step i
      rw [e0,e1,e2,e3,eq]
    have h1 := blocks (fun z => z) (fun z => 4*z) (by intro z; ring)
    have h2 := blocks (fun z => z^2) (fun z => 4*z^2+2) (by intro z; ring)
    have h4 := blocks (fun z => z^4) (fun z => 4*z^4+12*z^2+2) (by intro z; ring)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat] at h1 h2 h4
    rw [h1,h2,h4,pow_succ,Nat.cast_succ]
    constructor
    · rw [ih.1,mul_zero]
    constructor
    · linarith only [ih.2.1]
    · linarith only [ih.2.1,ih.2.2]

/-- Integer interpolation, avoiding division and real square roots.
The first inequality comes by summing xy(x-y)^2 ≥ 0 over ordered pairs. -/
lemma interpolation (s : Finset ℕ) (f : ℕ → ℤ) (pos : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s, f i^2)^3 ≤ (∑ i ∈ s, f i)^2 * ∑ i ∈ s, f i^4 := by
  have one (i : ℕ) :
      2*f i^2 * (∑ j ∈ s, f j^2) ≤
        f i^3 * (∑ j ∈ s, f j) + f i * (∑ j ∈ s, f j^3) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j _ => by
      nlinarith only [mul_nonneg (mul_nonneg (pos i) (pos j)) (sq_nonneg (f i - f j))]
  have pair := sum_le_sum (s := s) (fun i _ => one i)
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,← mul_sum] at pair
  have fst : (∑ i ∈ s, f i^2)^2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, f i^3 := by linarith
  have snd := sum_mul_sq_le_sq_mul_sq s f (fun i => f i^2)
  simp_rw [show ∀ i, f i * f i^2 = f i^3 by intro i; ring,
    show ∀ i, (f i^2)^2 = f i^4 by intro i; ring] at snd
  have nn : 0 ≤ ∑ i ∈ s, f i^2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases nn.eq_or_lt with hz|hp
  · rw [← hz,zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ((∑ i ∈ s, f i^2)^2)^2 := by ring
    _ ≤ ((∑ i ∈ s, f i) * ∑ i ∈ s, f i^3)^2 := pow_le_pow_left₀ (sq_nonneg _) fst _
    _ = (∑ i ∈ s, f i)^2 * (∑ i ∈ s, f i^3)^2 := mul_pow _ _ _
    _ ≤ (∑ i ∈ s, f i)^2 * ((∑ i ∈ s, f i^2) * ∑ i ∈ s, f i^4) :=
      mul_le_mul_of_nonneg_left snd (sq_nonneg _)
    _ = _ := by ring

lemma fluctuation (D : ℕ → ℤ) (zero : D 0 = 0)
    (step : ∀ j, D (4*j) = D j ∧ D (4*j+1) = D j-1 ∧
      D (4*j+2) = D j+1 ∧ D (4*j+3) = D j) (k : ℕ) (hk : 0 < k) :
    (k:ℤ) * ((4:ℤ)^k)^2 ≤ 6 * (∑ i ∈ range (4^k), |D i|)^2 := by
  obtain ⟨_,m2,m4⟩ := moments D zero step k
  have bound := interpolation (range (4^k)) (fun i => |D i|) (fun _ => abs_nonneg _)
  simp_rw [sq_abs,show ∀ z : ℤ, |z|^4 = z^4 by
    intro z; rw [show 4 = 2*2 by rfl,pow_mul,sq_abs,← pow_mul]] at bound
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ) < (k:ℤ)^2*4^k)
  calc
    _ = (2 * ∑ i ∈ range (4^k), D i ^ 2)^3 := by rw [m2]; ring
    _ ≤ 8 * ((∑ i ∈ range (4^k), |D i|)^2 * ∑ i ∈ range (4^k), D i ^ 4) := by
      linarith only [bound]
    _ = 2 * (∑ i ∈ range (4^k), |D i|)^2 * (4 * ∑ i ∈ range (4^k), D i ^ 4) := by ring
    _ ≤ 2 * (∑ i ∈ range (4^k), |D i|)^2 * (3*(k:ℤ)^2 * 4^k) := by
      rw [m4]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)) (by positivity)
    _ = _ := by ring

lemma odds (j : ℕ) : ((Icc 1 (2*j)).filter Odd).card = j := by
  have eq : (Icc 1 (2*j)).filter Odd = (range j).image (fun i => 2*i+1) := by
    ext y
    simp only [mem_filter,mem_Icc,Nat.odd_iff,mem_image,mem_range]
    constructor
    · intro h
      exact ⟨y/2,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [eq,card_image_of_injective,card_range]
  intro i j eq
  change 2*i+1=2*j+1 at eq
  omega

lemma periodic (m b : ℕ) :
    ((Icc 1 (m*b)).filter (Nat.Coprime m)).card = m.totient * b := by
  have eq : Icc 1 (m*b) = Ico 1 (1 + m*b) := by ext; simp; omega
  rw [eq]
  clear eq
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Ico_union_Ico_eq_Ico (by omega : 1 ≤ 1+m*b)
      (by omega : 1+m*b ≤ 1+m*b+m), filter_union, card_union_of_disjoint, ih,
      Nat.filter_coprime_Ico_eq_totient, Nat.mul_succ]
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_Ico.mp (mem_filter.mp hi).1).2.not_ge (mem_Ico.mp (mem_filter.mp hj).1).1

/-- Only one side of the fluctuation is needed. It depends on which
side of one third the density of totatives falls on. -/
lemma periodic_side (m n : ℕ) (hm : 0 < m) :
    let c := ((Icc 1 n).filter (Nat.Coprime m)).card
    (3*m.totient ≤ m → 3*c ≤ n+m) ∧ (m ≤ 3*m.totient → n ≤ 3*c+m) := by
  intro c
  have up := Nat.lt_mul_div_succ n hm
  have lo := Nat.mul_div_le n m
  have mono (x y : ℕ) (xy : x ≤ y) :
      ((Icc 1 x).filter (Nat.Coprime m)).card ≤ ((Icc 1 y).filter (Nat.Coprime m)).card :=
    card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl xy))
  have p := mono n _ up.le
  have q := mono _ n lo
  rw [periodic] at p q
  dsimp [c]
  constructor
  · intro h
    have := Nat.mul_le_mul_right (n/m+1) h
    rw [mul_assoc,Nat.mul_add_one m] at this
    omega
  · intro h
    have := Nat.mul_le_mul_right (n/m) h
    rw [mul_assoc] at this
    rw [Nat.mul_add_one] at up
    omega

end OMA.R_oeis_a258076_R1_H2_R1

end

-- Blocks258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t : ℕ}

def Tail (a : ℕ → ℕ) (t : ℕ) :=
  ∀ i ≥ t, Nat.Coprime 6 (a i) ↔ thueMorse i = thueMorse (i+1)

lemma tail_of_miss (h : IsA258076 a) {m : ℕ} (pos : 0 < m) (hm : ∀ i, a i ≠ m) :
    ∃ t, Tail a t := by
  obtain ⟨t,sw⟩ := missing_switch h pos hm
  have eq := OMA.ThueMorseSupport.omission_support h pos hm
  refine ⟨t, fun i hi => ?_⟩
  have nz := (positive_terms h i).ne'
  rw [←sw i hi, ←Nat.disjoint_primeFactors pos.ne' nz,
    ←Nat.disjoint_primeFactors (by decide : 6 ≠ 0) nz, eq]

def pick (a : ℕ → ℕ) (i : ℕ) :=
  if Odd (a (4*i+3)) then 4*i+3 else 4*i+4

def S (n : ℕ) :=
  ((range n).filter fun i => thueMorse i = thueMorse (i+1)).card

lemma pick_bounds (i : ℕ) : 4*i+3 ≤ pick a i ∧ pick a i ≤ 4*i+4 := by
  unfold pick
  split <;> omega

lemma pick_inj : Function.Injective (pick a) := by
  intro i j he
  have := pick_bounds (a:=a) i
  have := pick_bounds (a:=a) j
  omega

lemma pick_long (h : IsA258076 a) (sw : Tail a t) {i : ℕ} (hi : t ≤ i)
    (hc : thueMorse i ≠ thueMorse (i+1)) :
    Odd (a (pick a i)) ∧ ¬Nat.Coprime 6 (a (pick a i)) ∧
      thueMorse (pick a i-1) ≠ thueMorse (pick a i) := by
  have hl := mt (repeat_four i).mp hc
  unfold pick
  split
  next ho =>
    exact ⟨ho,mt (sw (4*i+3) (by omega)).mp hl,
      by rw [show 4*i+3-1 = 4*i+2 by omega]; exact (repeat_block i).2.2⟩
  next hn =>
    have ev := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn)
    have eq : 4*i+4-1 = 4*i+3 := by omega
    have co := (h.2.2 (4*i+4) (by omega)).1.2.2.2 (by rw [eq]; exact hl)
    rw [eq] at co
    have no : thueMorse (4*i+4) ≠ thueMorse (4*i+4+1) := by
      rw [show 4*i+4 = 4*(i+1) by omega]
      exact (repeat_block _).1
    exact ⟨Nat.coprime_two_right.mp (co.of_dvd_right ev), mt (sw _ (by omega)).mp no,
      by rw [eq]; exact hl⟩

def holes (a : ℕ → ℕ) (i N : ℕ) :=
  ((range (min (a (pick a i)) (4*N))).filter fun y =>
    Nat.Coprime 6 y ∧ y ∉ (range (pick a i)).image a).card

def charge (a : ℕ → ℕ) (i N : ℕ) :=
  if thueMorse i = thueMorse (i+1) then 0 else holes a i N

lemma counts (n : ℕ) : S (4*n) = n + S n := by
  obtain ⟨D,_,step,rule⟩ := discrepancy
  have e : 3*(S (4*n):ℤ) - (↑(4*n : ℕ):ℤ) = 3*(S n:ℤ) - n :=
    (rule (4*n)).symm.trans ((step n).1.trans (rule n))
  omega

end Cross258

end

-- Row258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t : ℕ}

def Cross (t : ℕ) (a : ℕ → ℕ) (j i : ℕ) :=
  t ≤ i ∧ i < j ∧ thueMorse i ≠ thueMorse (i+1) ∧
    4*j < a (pick a i) ∧ 3*S j < j

instance decCross (j i : ℕ) : Decidable (Cross t a j i) := by
  unfold Cross
  infer_instance

def units (j : ℕ) := (Icc 1 (4*j)).filter (Nat.Coprime 6)

lemma count_units (j : ℕ) : 4*j ≤ 3 * (units j).card + 6 :=
  (periodic_side 6 (4*j) (by decide)).2 (by decide)

lemma units_odd (j : ℕ) : units j ⊆ (Icc 1 (4*j)).filter Odd := by
  intro x hx
  obtain ⟨hj,hc⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hj,Nat.coprime_two_right.mp (hc.symm.of_dvd_right (by decide))⟩

lemma row (h : IsA258076 a) (sw : Tail a t) {j N : ℕ} (hj : j < N) :
    j ≤ 3*S j + 3*(bipartiteAbove (Cross t a) (range N) j).card + (3*t+6) := by
  by_cases neg : 3*S j < j
  swap
  · omega
  let small := (range j).filter fun i =>
    t ≤ i ∧ thueMorse i ≠ thueMorse (i+1) ∧ a (pick a i) ≤ 4*j
  let z := small.image (fun i => a (pick a i))
  have hz : z.card = small.card :=
    card_image_of_injective small ((injective_terms h).comp pick_inj)
  have sub : units j ∪ z ⊆ (Icc 1 (4*j)).filter Odd := by
    apply union_subset (units_odd j)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨_,ht,hn,ha⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨positive_terms h _,ha⟩,(pick_long h sw ht hn).1⟩
  have dis : Disjoint (units j) z := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨_,ht,hn,_⟩ := mem_filter.mp hi
    exact (pick_long h sw ht hn).2.1 (mem_filter.mp hx).2
  have n := card_le_card sub
  have eq : ((Icc 1 (4*j)).filter Odd).card = 2*j := by
    rw [show 4*j = 2*(2*j) by omega, odds]
  rw [card_union_of_disjoint dis,hz,eq] at n
  let rep := (range j).filter fun i => thueMorse i = thueMorse (i+1)
  let rises := bipartiteAbove (Cross t a) (range N) j
  have cover : range j ⊆ range t ∪ rep ∪ small ∪ rises := by
    intro i hi
    have ij := mem_range.mp hi
    by_cases early : i < t
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_range.mpr early)))
    by_cases same : thueMorse i = thueMorse (i+1)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,same⟩)))
    by_cases lo : a (pick a i) ≤ 4*j
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,by omega,same,lo⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),by
      exact ⟨by omega,ij,same,by omega,neg⟩⟩)
  have c := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at c
  have b := card_union_le (range t ∪ rep) small
  have f := card_union_le (range t) rep
  rw [card_range] at f
  have : rep.card = S j := rfl
  have := count_units j
  change j ≤ 3*S j + 3*rises.card + _
  omega

end Cross258

end

-- Rank258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

/- Dates are grouped into pairs of indices 2r+1,2r+2.
One distinguished odd output is selected per late pair. -/
def slot (a : ℕ → ℕ) (r : ℕ) := if Even r then 2*r+1 else pick a (r/2)
def oddOut (a : ℕ → ℕ) (r : ℕ) := a (slot a r)
def blockVal (a : ℕ → ℕ) (r : ℕ) := a (slot a r - 1)
def labels (a : ℕ → ℕ) (r : ℕ) := (range (2*r+1)).image a
def oddSet (r s : ℕ) := (Ioc (2*r) (2*s)).filter Odd
def evenSet (r s : ℕ) := (Ioc (2*r) (2*s)).filter Even
def served (a : ℕ → ℕ) (r s : ℕ) := (Ico r s).image (blockVal a)
def waiting (a : ℕ → ℕ) (r s : ℕ) := oddSet 0 s \ labels a r
def left (a : ℕ → ℕ) (r s : ℕ) := (waiting a r s).card
def lag (a : ℕ → ℕ) (r : ℕ) := left a r r

lemma slot_even (a : ℕ → ℕ) (i : ℕ) : slot a (2*i) = 4*i+1 := by
  rw [slot, if_pos (even_two_mul i)]
  omega

lemma slot_odd (a : ℕ → ℕ) (i : ℕ) : slot a (2*i+1) = pick a i := by
  rw [slot, if_neg (by rw [Nat.even_iff];omega), show (2*i+1)/2=i by omega]

lemma slot_bound (a : ℕ → ℕ) (r : ℕ) :
    2*r+1 ≤ slot a r ∧ slot a r ≤ 2*r+2 := by
  rcases Nat.even_or_odd r with he|⟨i,rfl⟩
  · simp [slot,he]
  rw [slot_odd]
  have := pick_bounds (a:=a) i
  omega

lemma mon_slot (a : ℕ → ℕ) : StrictMono (slot a) := by
  intro i j h
  have := slot_bound a i
  have := slot_bound a j
  omega

lemma block_inj (h : IsA258076 a) : Function.Injective (blockVal a) := by
  intro i j hi
  have e : slot a i - 1 = slot a j - 1 := injective_terms h hi
  have := slot_bound a i
  have := slot_bound a j
  omega

lemma primary (h : IsA258076 a) (sw : Tail a t) (hr : 2*t+2 ≤ r) :
    Odd (oddOut a r) ∧ thueMorse (slot a r - 1) ≠ thueMorse (slot a r) := by
  unfold oddOut
  rcases Nat.even_or_odd r with he|⟨i,rfl⟩
  · obtain ⟨i, hi⟩ : ∃ i, r = 2*i := by
      obtain ⟨i, hi⟩ := he
      exact ⟨i, by omega⟩
    subst r
    rw [slot_even]
    have co := (sw (4*i+1) (by omega)).mpr (repeat_block i).2.1
    exact ⟨Nat.coprime_two_right.mp (co.symm.of_dvd_right (by decide)), (repeat_block i).1⟩
  rw [slot_odd]
  by_cases same : thueMorse i = thueMorse (i+1)
  · have co := (sw (4*i+3) (by omega)).mpr ((repeat_four i).mpr same)
    have ho := Nat.coprime_two_right.mp (co.symm.of_dvd_right (by decide))
    rw [pick, if_pos ho]
    exact ⟨ho, (repeat_block i).2.2⟩
  have pl := pick_long h sw (by omega : t ≤ i) same
  exact ⟨pl.1, pl.2.2⟩

lemma primary_min (h : IsA258076 a) (sw : Tail a t) (hr : 2*t+2 ≤ r)
    (rs : r < s) (hk : 0 < k) (miss : k ∉ labels a s)
    (co : Nat.Coprime k (blockVal a r)) : oddOut a r ≤ k := by
  have := slot_bound a r
  have ns := (primary h sw hr).2
  exact (h.2.2 (slot a r) (by omega)).2 (show k ∈ _ from
    ⟨hk, fun j hj eq => miss (mem_image.mpr ⟨j,mem_range.mpr (by omega),eq⟩),
     fun e => (ns e).elim,fun _ => co⟩)

end Cross258

end

-- RankSets258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

lemma mem_oddSet {x : ℕ} : x ∈ oddSet r s ↔ 2*r < x ∧ x ≤ 2*s ∧ Odd x := by
  simp only [oddSet,mem_filter,mem_Ioc,and_assoc]

lemma mem_evenSet {x : ℕ} : x ∈ evenSet r s ↔ 2*r < x ∧ x ≤ 2*s ∧ Even x := by
  simp only [evenSet,mem_filter,mem_Ioc,and_assoc]

lemma size_odds (r s : ℕ) : (oddSet r s).card = s-r := by
  have eq : oddSet r s = (Ico r s).image (fun i => 2*i+1) := by
    ext x
    rw [mem_oddSet,mem_image]
    constructor
    · rintro ⟨hr,hs,i,rfl⟩
      exact ⟨i,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩
    · rintro ⟨i,h,rfl⟩
      have := mem_Ico.mp h
      exact ⟨by omega,by omega,i,rfl⟩
  rw [eq,card_image_of_injective, Nat.card_Ico]
  intro i j e
  change 2*i+1 = 2*j+1 at e
  omega

lemma size_evens (r s : ℕ) : (evenSet r s).card = s-r := by
  have eq : evenSet r s = (Ioc r s).image (fun i => 2*i) := by
    ext x
    rw [mem_evenSet,mem_image]
    constructor
    · rintro ⟨hr,hs,i,hi⟩
      exact ⟨i,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨i,h,rfl⟩
      have := mem_Ioc.mp h
      exact ⟨by omega,by omega,even_two_mul i⟩
  rw [eq,card_image_of_injective, Nat.card_Ioc]
  intro i j e
  change 2*i=2*j at e
  omega

lemma labels_mono (a : ℕ → ℕ) : Monotone (labels a) := by
  intro r s h
  exact image_mono a (range_mono (by omega))

lemma releases_mono (a : ℕ → ℕ) (n : ℕ) (h : r ≤ s) :
    waiting a s n ⊆ waiting a r n :=
  sdiff_subset_sdiff (Subset.refl _) (labels_mono a h)

lemma release_count (a : ℕ → ℕ) (n : ℕ) (h : r ≤ s) :
    (waiting a r n \ waiting a s n).card + left a s n = left a r n := by
  exact card_sdiff_add_card_eq_card (releases_mono a n h)

lemma increase (a : ℕ → ℕ) (j : ℕ) (h : r ≤ s) :
    left a j s = left a j r + (oddSet r s \ labels a j).card := by
  have eq : waiting a j s = waiting a j r ∪ (oddSet r s \ labels a j) := by
    ext x
    simp only [waiting,mem_union,mem_sdiff,mem_oddSet]
    grind
  have dis : Disjoint (waiting a j r) (oddSet r s \ labels a j) := by
    rw [disjoint_left]
    intro x h1 h2
    have := mem_oddSet.mp (mem_sdiff.mp h1).1
    have := mem_oddSet.mp (mem_sdiff.mp h2).1
    omega
  unfold left
  rw [eq,card_union_of_disjoint dis]

lemma strip (a : ℕ → ℕ) (j : ℕ) (h : r ≤ s) :
    left a j r ≤ left a j s ∧ left a j s ≤ left a j r + (s-r) := by
  have e := card_le_card (sdiff_subset (s:=oddSet r s) (t:=labels a j))
  rw [size_odds] at e
  rw [increase a j h]
  omega

lemma size_served (h : IsA258076 a) (r s : ℕ) :
    (served a r s).card = s-r := by
  rw [served,card_image_of_injective _ (block_inj h),Nat.card_Ico]

end Cross258

end

-- Equip258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


lemma by_time (a : ℕ → ℕ) (h : r < s) : oddOut a r ∈ labels a s := by
  have := slot_bound a r
  exact mem_image.mpr ⟨slot a r,mem_range.mpr (by omega),rfl⟩

lemma after_time (h : IsA258076 a) (hr : j ≤ r) : oddOut a r ∉ labels a j := by
  have := slot_bound a r
  intro mem
  obtain ⟨l,lt,he⟩ := mem_image.mp mem
  have := mem_range.mp lt
  have : l = slot a r := injective_terms h he
  omega

lemma out_inj (h : IsA258076 a) : Function.Injective (oddOut a) :=
  (injective_terms h).comp (mon_slot a).injective

def lowDates (a : ℕ → ℕ) (r s n : ℕ) := (Ico r s).filter fun i => oddOut a i ≤ 2*n

lemma low_release (h : IsA258076 a) (sw : Tail a t) (ht : 2*t+2 ≤ r)
    (rs : r ≤ s) (n : ℕ) :
    (lowDates a r s n).card + left a s n ≤ left a r n := by
  rw [← release_count a n rs]
  apply Nat.add_le_add_right
  rw [← card_image_of_injective _ (out_inj h)]
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hri, hlo⟩ := mem_filter.mp hi
  obtain ⟨ir,islt⟩ := mem_Ico.mp hri
  have ho := (primary h sw (by omega : 2*t+2 ≤ i)).1
  have hx := by_time a islt
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_oddSet.mpr
    ⟨positive_terms h _,hlo,ho⟩,after_time h ir⟩,?_⟩
  exact fun e => (mem_sdiff.mp e).2 hx

def unusedBlock (a : ℕ → ℕ) (r s n : ℕ) (E : Finset ℕ) :=
  E ∩ (served a r s \ (lowDates a r s n).image (blockVal a))

lemma unused_no (h : IsA258076 a) (sw : Tail a t) (ht : 2*t+2 ≤ r)
    {x b : ℕ} {E : Finset ℕ} (hx : x ∈ waiting a s n)
    (hb : b ∈ unusedBlock a r s n E) : ¬ Nat.Coprime x b := by
  obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
  obtain ⟨hp,hx,_⟩ := mem_oddSet.mp hx
  obtain ⟨hb,lo⟩ := mem_sdiff.mp (mem_inter.mp hb).2
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  obtain ⟨ir,islt⟩ := mem_Ico.mp hi
  intro co
  have hlow := primary_min h sw (by omega : 2*t+2 ≤ i) islt (by omega : 0 < x) miss co
  exact lo (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hlow.trans hx⟩,rfl⟩)

lemma unused_charge (h : IsA258076 a) (sw : Tail a t) (ht : 2*t+2 ≤ r)
    (rs : r ≤ s) (n : ℕ) (E : Finset ℕ) :
    E.card + left a s n ≤
      (unusedBlock a r s n E).card + (E \ served a r s).card + left a r n := by
  let B := unusedBlock a r s n E
  let F := E \ served a r s
  let G := (lowDates a r s n).image (blockVal a)
  have sub : E ⊆ B ∪ F ∪ G := by
    intro x hx
    simp only [B,unusedBlock,F,mem_sdiff,mem_inter,mem_union,G]
    grind
  have e := (card_le_card sub).trans (card_union_le _ _)
  have e' := card_union_le B F
  have e'' : G.card ≤ (lowDates a r s n).card := card_image_le
  have b := low_release h sw ht rs n
  change _ ≤ B.card + F.card + left a r n
  omega
end Cross258

end

-- GridHall258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


def HallAt (d : ℕ) (ε : ℝ) :=
  ∀ x y : ℕ, ∀ A B : Finset ℕ,
    (∀ a ∈ A, 2*x < a ∧ a ≤ 2*(x+d) ∧ Odd a ∧ a.primeFactors.card ≤ Nat.sqrt d) →
    (∀ b ∈ B, 2*y < b ∧ b ≤ 2*(y+d) ∧ Even b) →
    (∀ a ∈ A, ∀ b ∈ B, ¬ Nat.Coprime a b) →
    (B.card:ℝ)*d ≤ ((d:ℝ) - A.card)^2 + ε*(d:ℝ)^2

def service (a : ℕ → ℕ) (r d : ℕ) (ε : ℝ) :=
  ∃ y : ℕ, (((evenSet y (y+d) \ served a r (r+d)).card):ℝ) ≤ ε*d

def factorBound (l u d : ℕ) := ∀ b ∈ oddSet l u, b.primeFactors.card ≤ Nat.sqrt d

lemma rate_algebra {d A B η x z e : ℝ} (hd : 0 < d)
    (hx : A = x*d) (he : e ≤ η*d)
    (hs : B*d ≤ (d-A)^2 + η*d^2) (hz : d ≤ B+e+z) :
    (2*x-x^2-2*η)*d ≤ z := by
  rw [hx] at hs
  apply le_of_mul_le_mul_right _ hd
  linarith only [mul_le_mul_of_nonneg_right hz hd.le,
    mul_le_mul_of_nonneg_right he hd.le, hs]

lemma hall_speed {d : ℕ} {ε x : ℝ} (h : IsA258076 a) (sw : Tail a t) (ht : 2*t+2 ≤ r)
    (hd : 0 < d) (serv : service a r d ε) (hal : HallAt d ε)
    (ij : n+d ≤ j) (fac : factorBound n (n+d) d)
    (hx : (left a (r+d) (n+d):ℝ) - left a (r+d) n = x*d) :
    (2*x-x^2-2*ε)*d ≤ (left a r j:ℝ) - left a (r+d) j := by
  obtain ⟨y,hy⟩ := serv
  let E := evenSet y (y+d)
  let A := oddSet n (n+d) \ labels a (r+d)
  let B := unusedBlock a r (r+d) j E
  have ha (v) (hv : v ∈ A) : 2*n < v ∧ v ≤ 2*(n+d) ∧ Odd v ∧ v.primeFactors.card ≤ Nat.sqrt d := by
    have m := (mem_sdiff.mp hv).1
    obtain ⟨l,u,o⟩ := mem_oddSet.mp m
    exact ⟨l,u,o,fac v m⟩
  have hb (v) (hv : v ∈ B) : 2*y < v ∧ v ≤ 2*(y+d) ∧ Even v :=
    mem_evenSet.mp (mem_inter.mp hv).1
  have hv (v) (vA : v ∈ A) : v ∈ waiting a (r+d) j := by
    obtain ⟨nlt,le,odd,_⟩ := ha v vA
    exact mem_sdiff.mpr ⟨mem_oddSet.mpr ⟨by omega,by omega,odd⟩,(mem_sdiff.mp vA).2⟩
  have bound := hal n y A B ha hb (fun v va b vb => unused_no h sw ht (hv v va) vb)
  have ax : (A.card:ℝ) = x*d := by
    rw [increase a (r+d) (show n ≤ n+d by omega),Nat.cast_add,add_sub_cancel_left] at hx
    exact hx
  have hz : d + left a (r+d) j ≤ B.card + (E \ served a r (r+d)).card + left a r j := by
    have := unused_charge h sw ht (show r ≤ r+d by omega) j E
    rw [show E.card = d by rw [show E = evenSet y (y+d) from rfl, size_evens];omega] at this
    exact this
  have hre : (d:ℝ) + left a (r+d) j ≤ (B.card:ℝ) +
      (E \ served a r (r+d)).card + left a r j := by exact_mod_cast hz
  exact rate_algebra (by positivity : (0:ℝ) < d) ax hy bound (by unfold E at *; linarith only [hre])

end Cross258

end

-- LocalTest258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


def remaining (a : ℕ → ℕ) (r : ℕ) :=
   (labels a r).filter (fun y => Nat.Coprime 6 y ∧ 2*r < y)

def probes (x d b : ℕ) := (Ioc x (x+d)).filter (fun y => Nat.Coprime y (6*b))

lemma early_unit (h : IsA258076 a) (sw : Tail a t) (ht : 2*t+2 ≤ r)
    {d : ℕ} (hi : 2*r+d < oddOut a r) :
    (probes (2*r) d (blockVal a r)).card ≤ (remaining a r).card + 1 := by
  have sub : probes (2*r) d (blockVal a r) ⊆ insert (blockVal a r) (remaining a r) := by
    intro y hy
    obtain ⟨ys,yc⟩ := mem_filter.mp hy
    obtain ⟨lo,up⟩ := mem_Ioc.mp ys
    obtain ⟨co,cb⟩ := Nat.coprime_mul_iff_right.mp yc
    by_cases hb : y = blockVal a r
    · exact mem_insert.mpr (.inl hb)
    refine mem_insert.mpr (.inr (mem_filter.mpr ⟨?_,co.symm,lo⟩))
    by_contra miss
    have := slot_bound a r
    have ns := (primary h sw ht).2
    have b : oddOut a r ≤ y := by
      refine (h.2.2 (slot a r) (by omega)).2 (show y ∈ _ from
        ⟨by omega, ?_,fun e => (ns e).elim,fun _ => cb⟩)
      intro j hj he
      by_cases q : j < 2*r+1
      · exact miss (mem_image.mpr ⟨j,mem_range.mpr q,he⟩)
      apply hb
      unfold blockVal
      rw [← he,show j = slot a r-1 by omega]
    omega
  exact (card_le_card sub).trans (card_insert_le _ _)

lemma release_probe (h : IsA258076 a) (sw : Tail a t)
    {b x : ℕ} (hr : r ≤ s) (miss : b ∈ waiting a s r) :
    (probes x (s-r) b).card ≤
      (evenSet x (x+(s-r)) \ served a r s).card + lag a r + (2*t+2) := by
  obtain ⟨u,nu⟩ := mem_sdiff.mp miss
  obtain ⟨bp,bu,bo⟩ := mem_oddSet.mp u
  let A := probes x (s-r) b
  let E := evenSet x (x+(s-r))
  let L := lowDates a (max r (2*t+2)) s r
  have inc : A.image (fun y => 2*y) ⊆
      (E \ served a r s) ∪ L.image (blockVal a) ∪ (range (2*t+2)).image (blockVal a) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨ys,yc⟩ := mem_filter.mp hy
    obtain ⟨lo,up⟩ := mem_Ioc.mp ys
    have m : 2*y ∈ E := mem_evenSet.mpr ⟨by omega,by omega,even_two_mul y⟩
    by_cases f : 2*y ∈ served a r s
    swap
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_sdiff.mpr ⟨m,f⟩))))
    obtain ⟨i,hi,eq⟩ := mem_image.mp f
    obtain ⟨ri,islt⟩ := mem_Ico.mp hi
    by_cases ht : 2*t+2 ≤ i
    swap
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_range.mpr (by omega),eq⟩))
    have co : Nat.Coprime b (blockVal a i) := by
      rw [eq,Nat.coprime_mul_iff_right]
      exact ⟨Nat.coprime_two_right.mpr bo,(Nat.coprime_mul_iff_right.mp yc).2.symm⟩
    have low := (primary_min h sw ht islt bp nu co).trans bu
    exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,islt⟩,low⟩,eq⟩))))
  have small : L.card ≤ lag a r := by
    by_cases rh : max r (2*t+2) ≤ s
    · have b := low_release h sw (le_max_right r (2*t+2)) rh r
      have c : left a (max r (2*t+2)) r ≤ lag a r :=
        card_le_card (releases_mono a r (le_max_left _ _))
      exact (Nat.le_add_right _ _).trans (b.trans c)
    · simp [L,lowDates,Ico_eq_empty_of_le (by omega : s ≤ max r (2*t+2))]
  have inc' := (card_le_card inc).trans (card_union_le _ _)
  rw [card_image_of_injective A (show Function.Injective (fun y : ℕ => 2*y) from
    fun i j e => by dsimp at e;omega)] at inc'
  exact inc'.trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans small) _)) (card_image_le.trans (card_range _).le))

end Cross258

end

-- Strip258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


lemma sweep_add {P a b T : ℝ} (hp : 0 ≤ P) (ha : 0 ≤ a)
    (front : (P+1)^2*a ≤ T) (tail : (P+1)*b ≤ T) :
    P*(a+b) ≤ T := by
  apply le_of_mul_le_mul_left _ (show 0 < P+1 by linarith)
  linarith only [mul_nonneg (show 0 ≤ P+1 by linarith) ha,
    mul_le_mul_of_nonneg_left tail hp,front]

lemma sweep (A : Finset ℕ) (z : ℕ → ℕ) (H K : ℕ) (T : ℝ)
    (hn : 0 ≤ T)
    (hh : ∀ j : ℕ, ((K:ℝ)+j+1)^2 *
        ((A.filter fun i => j*H ≤ z i ∧ z i < (j+1)*H).card:ℝ) ≤ T)
    (n : ℕ) (he : ∀ i ∈ A, z i < n*H) :
    (K:ℝ)*A.card ≤ T := by
  let f (j : ℕ) := A.filter fun i => j*H ≤ z i
  let g (j : ℕ) := A.filter fun i => j*H ≤ z i ∧ z i < (j+1)*H
  have b (d j : ℕ) (end' : n = j+d) : ((K:ℝ)+j)*(f j).card ≤ T := by
    induction d generalizing j with
    | zero =>
      have eq : f j = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨m,l⟩ := mem_filter.mp hi
        have := he i m
        rw [end',add_zero] at this
        omega
      simpa [eq] using hn
    | succ d ih =>
      have t := ih (j+1) (by omega)
      rw [Nat.cast_add,Nat.cast_one,← add_assoc] at t
      have eq : (f j).card = (g j).card + (f (j+1)).card := by
        have e : f j = g j ∪ f (j+1) := by
          ext i
          simp only [f,g,mem_filter,mem_union,add_mul,one_mul]
          constructor
          · rintro ⟨h,k⟩
            by_cases p : z i < j*H+H
            · exact Or.inl ⟨h,k,p⟩
            exact Or.inr ⟨h,by omega⟩
          · rintro (⟨h,k,_⟩|⟨h,k⟩)
            · exact ⟨h,k⟩
            exact ⟨h,by omega⟩
        have dis : Disjoint (g j) (f (j+1)) := by
          rw [disjoint_left]
          intro i hi hu
          exact ((mem_filter.mp hi).2.2).not_ge (mem_filter.mp hu).2
        rw [e, card_union_of_disjoint dis]
      rw [eq,Nat.cast_add]
      exact sweep_add (by positivity) (by positivity) (hh j) t
  simpa [f] using b n 0 (by omega)

lemma weight_card (A : Finset ℕ) (w : ℕ → ℝ) {k B T : ℝ}
    (kn : 0 ≤ k) (hz : ∀ i ∈ A, k ≤ B*w i)
    (mom : ∑ i ∈ A, w i ^ 2 ≤ T) :
    k^2 * A.card ≤ B^2 * T := by
  calc
    k^2 * A.card = ∑ _i ∈ A, k^2 := by simp [mul_comm]
    _ ≤ ∑ i ∈ A, B^2 * w i ^ 2 := by
      apply sum_le_sum
      intro i hi
      rw [← mul_pow]
      exact pow_le_pow_left₀ kn (hz i hi) _
    _ ≤ B^2*T := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left mom (sq_nonneg _)

end Cross258

end

-- Cover258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


lemma band_count (S : Finset ℕ) (p : ℕ → ℕ) (w : ℕ → ℝ) (H K D : ℕ) (B C : ℝ)
    (hp : 0 < H) (cp : 0 ≤ C)
    (weight : ∀ i ∈ S, 0 < p i ∧ p i ≤ D ∧
      ((K+1)*H+(D-p i) : ℕ) ≤ B*w i*H)
    (mom : ∀ (A : Finset ℕ), A ⊆ S → ∀ b, (∀ i ∈ A, b < p i ∧ p i ≤ b+H) →
        ∑ i ∈ A, w i^2 ≤ C*H) :
    (K:ℝ)*S.card ≤ B^2*(C*H) := by
  let z i := D-p i
  refine sweep S z H K _ (by positivity) ?_ (D+1) ?_
  swap
  · intro i hi
    exact lt_of_lt_of_le (show z i < D+1 by dsimp [z];omega) (Nat.le_mul_of_pos_right _ hp)
  intro j
  let A := S.filter fun i => j*H ≤ z i ∧ z i < (j+1)*H
  have am : ∑ i ∈ A, w i ^ 2 ≤ C*H := by
    apply mom A (filter_subset _ _) (D-(j+1)*H)
    intro i hi
    obtain ⟨mem,l,u⟩ := mem_filter.mp hi
    obtain ⟨pp,up,_⟩ := weight i mem
    unfold z at l u
    simp only [add_mul, one_mul] at u ⊢
    omega
  apply weight_card A w (by positivity) _ am
  intro i hi
  obtain ⟨mem,l,_⟩ := mem_filter.mp hi
  have b := (weight i mem).2.2
  have c : (j:ℝ)*H ≤ ↑(D-p i) := by exact_mod_cast l
  push_cast at b
  apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ) by positivity)
  linarith only [b,c]

lemma small_count {H K M : ℕ} {B C : ℝ}
    (hk : 8 * B^2*C ≤ K) (kp : 0 < K)
    (h : (K:ℝ)*M ≤ B^2*(C*H)) : 8*M ≤ H := by
  have a : (8:ℝ)*M ≤ H := by
    apply le_of_mul_le_mul_left _ (show 0 < (K:ℝ) by positivity)
    linarith only [h,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg H)]
  exact_mod_cast a

end Cross258

end

-- Trajectory258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


def highDates (a : ℕ → ℕ) (r s n : ℕ) := (Ico r s).filter fun i => 2*n < oddOut a i

lemma ahead (h : IsA258076 a) (sw : Tail a t) (ht : 2*t+2 ≤ r) (z : ℕ) :
    left a r (r+z) ≤ z + (2*t+2) + (highDates a (2*t+2) r (r+z)).card := by
  have e := low_release h sw le_rfl ht (r+z)
  have b : left a (2*t+2) (r+z) ≤ r+z := by
    apply (card_le_card (sdiff_subset (s:=oddSet 0 (r+z)) (t:=labels a (2*t+2)))).trans
    rw [size_odds];omega
  have s := card_filter_add_card_filter_not (s:=Ico (2*t+2) r)
    (fun i => oddOut a i ≤ 2*(r+z))
  simp only [not_le, Nat.card_Ico] at s
  change (lowDates a (2*t+2) r (r+z)).card +
    (highDates a (2*t+2) r (r+z)).card = _ at s
  omega

def chart (a : ℕ → ℕ) (r l d j n : ℕ) : ℝ := left a (r+j*d) (l+n*d)

lemma chart_row (a : ℕ → ℕ) (r l d j n : ℕ) :
    chart a r l d j n ≤ chart a r l d j (n+1) ∧
    chart a r l d j (n+1) ≤ chart a r l d j n + d := by
  unfold chart
  have s := strip a (r+j*d) (show l+n*d ≤ l+(n+1)*d by rw [add_mul]; omega)
  rw [show l+(n+1)*d - (l+n*d) = d by rw [add_mul];omega] at s
  exact_mod_cast s

lemma chart_hall {l d m : ℕ} {ε : ℝ}
    (h : IsA258076 a) (sw : Tail a t) (ht : 2*t+2 ≤ r)
    (hd : 0 < d) (serv : ∀ j < m, service a (r+j*d) d ε)
    (hal : HallAt d ε) (fac : factorBound l (l+(m+2*k+1)*d) d)
    (j : ℕ) (hj : j < m) (n : ℕ) (hn : n+1 ≤ j+2*k+1)
    (i : ℕ) (hi : i ≤ n) (x : ℝ)
    (hx : chart a r l d (j+1) (i+1) - chart a r l d (j+1) i = x*d) :
    (2*x-x^2-2*ε)*d ≤ chart a r l d j (n+1) - chart a r l d (j+1) (n+1) := by
  have b : l+i*d+d ≤ l+n*d+d := by gcongr
  have f : factorBound (l+i*d) (l+i*d+d) d := by
    have v : l+i*d+d ≤ l+(m+2*k+1)*d := by
      rw [add_mul _ 1,one_mul,← add_assoc]
      have : i ≤ m+2*k := by omega
      gcongr
    intro y hy
    obtain ⟨s,u,o⟩ := mem_oddSet.mp hy
    exact fac y (mem_oddSet.mpr ⟨by omega,by omega,o⟩)
  have sh (v w : ℕ) : v+(w+1)*d = v+w*d+d := by ring
  simp only [chart, sh] at hx ⊢
  exact hall_speed h sw (by omega) hd (serv j hj) hal b f hx

end Cross258

end

-- Cut258Defs
section

namespace Cut258

structure Data (m k q : ℕ) (H d η A : ℝ) (B : ℕ → ℕ → ℝ) : Prop where
  hp : 0 < H
  dp : 0 < d
  ep : 0 ≤ η
  ap : 1 ≤ A
  kl : H ≤ k*d
  ku : k*d ≤ A*H
  step : 128*A*(d + k*η*d) ≤ H
  duration : 256*A^3*H ≤ m*d
  qp : 0 < q
  qu : q*d ≤ H/8
  drift : m*(d + q*η*d) ≤ q*H/4
  nn : ∀ j ≤ m, ∀ n ≤ j+2*k+1, 0 ≤ B j n
  row : ∀ j ≤ m, ∀ n, n+1 ≤ j+2*k+1 → B j n ≤ B j (n+1) ∧ B j (n+1) ≤ B j n+d
  lo : ∀ j ≤ m, B j j ≤ H/4
  hi : ∀ j ≤ m, B j (j+2*k) ≤ k*d + H/4
  bound : ∀ j ≤ m, B j (j+k) ≤ 2*H
  peak : H ≤ B m (m+k)
  hall : ∀ j < m, ∀ n, n+1 ≤ j+2*k+1 → ∀ a ≤ n, ∀ x : ℝ,
    B (j+1) (a+1) - B (j+1) a = x*d →
    (2*x-x^2-η)*d ≤ B j (n+1) - B (j+1) (n+1)

end Cut258

end

-- Cut258Step
section

namespace Cut258
open Finset

variable {m k q : ℕ} {H d η A : ℝ} {B : ℕ → ℕ → ℝ}

def pot (B : ℕ → ℕ → ℝ) (k j u : ℕ) : ℝ :=
  ∑ i ∈ range u, B j (j+k+1+i+1)

lemma telescope (B : ℕ → ℕ → ℝ) (j b u : ℕ) :
    (∑ i ∈ range u, (B j (b+i+1) - B j (b+i))) = B j (b+u) - B j b := by
  simpa only [← Nat.add_assoc, Nat.add_zero] using
    sum_range_sub (fun i => B j (b+i)) u

lemma gain (h : Data m k q H d η A B) {j n a : ℕ} (hj : j < m)
    (hn : n+1 ≤ j+2*k+1) (ha : a ≤ n) {θ : ℝ} (ht : 0 ≤ θ)
    (hr : (2*θ-η)*d ≤ B j (n+1) - B (j+1) (n+1) ∨ θ = 0) :
    let r := B (j+1) (a+1) - B (j+1) a
    r + θ*(d-r) - η*d ≤ B j (n+1) - B (j+1) (n+1) := by
  let x := (B (j+1) (a+1) - B (j+1) a)/d
  have e : B (j+1) (a+1) - B (j+1) a = x*d :=
    (div_mul_cancel₀ _ h.dp.ne').symm
  obtain ⟨h₁,h₂⟩ := h.row (j+1) hj a (by omega)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr h₁) h.dp.le
  have hy : x ≤ 1 := (div_le_iff₀ h.dp).mpr (by linarith)
  dsimp only
  rw [e]
  rcases le_total θ x with hle | hge
  · have p := mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hy)) h.dp.le
    linarith only [p,h.hall j hj n hn a ha x e]
  · have hp := mul_le_mul_of_nonneg_right hge h.dp.le
    have hn' := mul_nonneg ht (mul_nonneg hx h.dp.le)
    rcases hr with r|r
    · linarith only [hp,hn',r]
    · have e' := le_antisymm (hge.trans_eq r) hx
      rw [e',r]
      have := h.hall j hj n hn a ha x e
      rw [e'] at this
      linarith

lemma release (h : Data m k q H d η A B) {j n : ℕ} (hj : j < m)
    (hn : n+1 ≤ j+2*k+1) (hl : j+k ≤ n)
    (hc : H/2 ≤ B (j+1) (j+1+k)) :
    (2*(1/(8*A))-η)*d ≤ B j (n+1) - B (j+1) (n+1) := by
  have da := h.ap
  have ap : 0 < A := by linarith
  have dp := h.dp
  have hk := h.hp.trans_le h.kl
  have kp : 0 < (k : ℝ) := pos_of_mul_pos_left hk dp.le
  let R := B j (n+1) - B (j+1) (n+1)
  have bd : H/4 ≤ k*(R+η*d) := by
    calc
      _ ≤ B (j+1) (j+1+k) - B (j+1) (j+1) := by linarith only [hc,h.lo (j+1) hj]
      _ = _ := (telescope B (j+1) (j+1) k).symm
      _ ≤ ∑ _i ∈ range k, (R+η*d) := by
        refine sum_le_sum fun i hi => ?_
        have := mem_range.mp hi
        have b := gain h hj hn (a:=j+1+i) (by omega) le_rfl (.inr rfl)
        dsimp only [R]
        linarith
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ kp
  have frac : k*(2*(1/(8*A))*d) ≤ H/4 := by
    field_simp
    linarith only [h.ku]
  dsimp only [R] at bd
  linarith only [frac,bd]

lemma step (h : Data m k q H d η A B) {j u : ℕ} (hj : j < m) (hu : u ≤ k)
    {θ : ℝ} (ht : 0 ≤ θ)
    (hs : θ = 0 ∨ θ = 1/(8*A) ∧ H/2 ≤ B (j+1) (j+1+k)) :
    pot B k (j+1) u - pot B k j u ≤ d + u*η*d -
      θ*(u*d - (B (j+1) (j+k+1+u) - B (j+1) (j+k+1))) := by
  let b := j+k+1
  let v := fun i => B (j+1) (b+i+1) - B (j+1) (b+i)
  have sum : (∑ i ∈ range u, v i) = B (j+1) (b+u) - B (j+1) b :=
    telescope _ _ _ _
  have trans : (∑ i ∈ range u, (v (i+1)-v i)) ≤ d := by
    rw [sum_range_sub]
    have a := (h.row (j+1) hj (b+u) (by dsimp [b]; omega)).2
    have c := (h.row (j+1) hj (b+0) (by dsimp [b]; omega)).1
    unfold v
    linarith only [a,c]
  have bound : pot B k (j+1) u - pot B k j u ≤
      ∑ i ∈ range u, ((v (i+1) - v i) + (η*d - θ*(d - v i))) := by
    unfold pot
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have := mem_range.mp hi
    have hn : b+i+1 ≤ j+2*k+1 := by dsimp [b]; omega
    have r : (2*θ-η)*d ≤ B j (b+i+1) - B (j+1) (b+i+1) ∨ θ = 0 := by
      rcases hs with hz | ⟨hz,hc⟩
      · exact .inr hz
      · left
        rw [hz]
        exact release h hj hn (by dsimp [b]; omega) hc
    have a := gain h hj hn (a:=b+i) le_rfl ht r
    rw [show j+1+k+1+i+1 = b+(i+1)+1 by dsimp [b]; omega]
    change B (j+1) (b+(i+1)+1) - B j (b+i+1) ≤ _
    unfold v
    dsimp only at a
    rw [show b+(i+1) = b+i+1 by omega] at *
    linarith only [a]
  rw [sum_add_distrib, sum_sub_distrib _ (fun i => θ*(d-v i)), sum_const, ← mul_sum,
    sum_sub_distrib (fun _ => d) v, sum, sum_const] at bound
  simp only [card_range, nsmul_eq_mul] at bound
  change _ ≤ d + _ - θ*(_ - (B (j+1) (b+u) - B (j+1) b))
  linarith only [bound,trans]

end Cut258

end

-- Cut258Proof
section

namespace Cut258
open Finset

variable {m k q : ℕ} {H d η A : ℝ} {B : ℕ → ℕ → ℝ}

lemma moves {a b : ℕ} (ab : a ≤ b) {F : ℕ → ℝ} {C : ℝ}
    (bound : ∀ i, a ≤ i → i < b → F (i+1)-F i ≤ C) :
    F b - F a ≤ ((b:ℝ)-a)*C := by
  have h : (∑ i ∈ range (b-a), (F (a+i+1) - F (a+i))) ≤ ∑ _i ∈ range (b-a), C :=
    sum_le_sum fun i hi => bound _ (by omega) (by have := mem_range.mp hi; omega)
  have e : (∑ i ∈ range (b-a), (F (a+i+1) - F (a+i))) = F b - F a := by
    simpa only [← Nat.add_assoc, Nat.add_zero, Nat.add_sub_of_le ab] using
      sum_range_sub (fun i => F (a+i)) (b-a)
  rwa [e,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub ab] at h

lemma upper (h : Data m k q H d η A B) {j u : ℕ} (hj : j ≤ m) (hu : u ≤ k) :
    pot B k j u ≤ u*(B j (j+k) + 2*u*d) := by
  unfold pot
  rw [← nsmul_eq_mul, ← card_range u, ← sum_const, card_range]
  refine sum_le_sum fun i hi => ?_
  have li := mem_range.mp hi
  have st : ∀ a, j+k ≤ a → a < j+k+1+i+1 → B j (a+1) - B j a ≤ d := by
    intro a _ ha
    exact sub_le_iff_le_add'.mpr (h.row j hj a (by omega)).2
  have mov := moves (by omega : j+k ≤ j+k+1+i+1) st
  have hd : (↑(j+k+1+i+1 : ℕ) : ℝ) - ↑(j+k : ℕ) ≤ 2*u := by
    have h' : (↑(j+k+1+i+1 : ℕ) : ℝ) ≤ (↑(j+k+2*u : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j+k+1+i+1 ≤ j+k+2*u)
    push_cast at h' ⊢
    linarith
  linarith only [mov,mul_le_mul_of_nonneg_right hd h.dp.le]

lemma middle (h : Data m k q H d η A B) {j : ℕ} (hj : j ≤ m) :
    H/2 ≤ B j (j+k) := by
  have dp := h.dp
  have qp : 0 < (q : ℝ) := by exact_mod_cast h.qp
  have qk : q ≤ k := by
    have : (q:ℝ) ≤ k := le_of_mul_le_mul_right
      (by linarith only [h.kl,h.qu,h.hp] : (q:ℝ)*d ≤ k*d) dp
    exact_mod_cast this
  have ep := h.ep
  let e := d + q*η*d
  have ep' : 0 ≤ e := by dsimp [e]; positivity
  have ste : ∀ l, j ≤ l → l < m → pot B k (l+1) q - pot B k l q ≤ e := by
    intro l _ hl
    simpa only [e,zero_mul,sub_zero] using
      step h hl qk (θ:=0) le_rfl (.inl rfl)
  have tm : pot B k m q - pot B k j q ≤ q*H/4 := by
    have a := moves (F:=fun l => pot B k l q) hj ste
    apply a.trans
    apply le_trans _ h.drift
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) ep'
  have endcap : (q:ℝ)*H ≤ pot B k m q := by
    calc
      _ = ∑ _i ∈ range q, H := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have li := mem_range.mp hi
        have z := moves (F:=fun w => -B m w) (C:=0)
          (by omega : m+k ≤ m+k+1+i+1) (fun a _ ha => by
          linarith only [(h.row m le_rfl a (by omega)).1])
        linarith only [z,h.peak]
  apply le_of_mul_le_mul_left _ qp
  linarith only [upper h hj qk,endcap,tm,mul_le_mul_of_nonneg_left h.qu qp.le]

lemma push (h : Data m k q H d η A B) {j : ℕ} (hj : j < m) :
    128*A * pot B k (j+1) k - 128*A * pot B k j k ≤ -3*H := by
  have ap : 0 < A := by linarith only [h.ap]
  have center := middle h (j:=j+1) hj
  have drop := step h hj (u:=k) le_rfl (θ:=1/(8*A)) (by positivity)
    (.inr ⟨rfl,center⟩)
  have gap : H/4 ≤ k*d - (B (j+1) (j+k+1+k) - B (j+1) (j+k+1)) := by
    rw [show j+k+1+k = j+1+2*k by omega,show j+k+1 = j+1+k by omega]
    linarith only [h.hi (j+1) hj,center]
  rw [← mul_sub]
  apply le_trans (mul_le_mul_of_nonneg_left drop (by positivity))
  rw [mul_sub, ← mul_assoc, show 128*A*(1/(8*A)) = 16 by field_simp; ring]
  linarith only [gap,h.step]

theorem grid (h : Data m k q H d η A B) : False := by
  have ap : 0 < A := by linarith only [h.ap]
  have hp := h.hp
  have dp := h.dp
  have tot := moves (a:=0) (b:=m) (F:=fun i => 128*A * pot B k i k)
    (C:= -3*H) (Nat.zero_le m) fun i _ hi => push h hi
  rw [Nat.cast_zero,sub_zero] at tot
  have fin : 0 ≤ pot B k m k := by
    refine sum_nonneg fun i hi => ?_
    have := mem_range.mp hi
    exact h.nn _ le_rfl _ (by omega)
  have init : pot B k 0 k ≤ k*(4*A*H) := by
    apply (upper h (Nat.zero_le m) le_rfl).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h.ku,h.bound 0 (Nat.zero_le m),mul_le_mul_of_nonneg_right h.ap hp.le]
  have lower : 3*(m:ℝ) ≤ 512*A^2*k := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [tot,mul_le_mul_of_nonneg_left init (by positivity : 0 ≤ 128*A),
      mul_nonneg (show 0 ≤ 128*A by positivity) fin]
  linarith only [mul_le_mul_of_nonneg_right lower dp.le,h.duration,
    mul_le_mul_of_nonneg_left h.ku (show 0 ≤ 512*A^2 by positivity),
    mul_pos (show 0 < A^3 by positivity) hp]

end Cut258

end

-- Cut258Param
section

namespace Cut258
structure Params (m k q : ℕ) (H d η A : ℝ) : Prop where
  hp : 0 < H
  dp : 0 < d
  ep : 0 ≤ η
  ap : 1 ≤ A
  kl : H ≤ k*d
  ku : k*d ≤ A*H
  step : 128*A*(d + k*η*d) ≤ H
  duration : 256*A^3*H ≤ m*d
  qp : 0 < q
  qu : q*d ≤ H/8
  drift : m*(d + q*η*d) ≤ q*H/4

theorem contra {m k q : ℕ} {H d η A : ℝ} {B : ℕ → ℕ → ℝ}
    (p : Params m k q H d η A)
    (nn : ∀ j ≤ m, ∀ n ≤ j+2*k+1, 0 ≤ B j n)
    (row : ∀ j ≤ m, ∀ n, n+1 ≤ j+2*k+1 → B j n ≤ B j (n+1) ∧ B j (n+1) ≤ B j n+d)
    (lo : ∀ j ≤ m, B j j ≤ H/4)
    (hi : ∀ j ≤ m, B j (j+2*k) ≤ k*d + H/4)
    (bound : ∀ j ≤ m, B j (j+k) ≤ 2*H)
    (peak : H ≤ B m (m+k))
    (hall : ∀ j < m, ∀ n, n+1 ≤ j+2*k+1 → ∀ a ≤ n, ∀ x : ℝ,
      B (j+1) (a+1) - B (j+1) a = x*d →
      (2*x-x^2-η)*d ≤ B j (n+1) - B (j+1) (n+1)) : False :=
  grid (m:=m) (k:=k) (q:=q) (H:=H) (d:=d) (η:=η) (A:=A) (B:=B)
    ⟨p.hp,p.dp,p.ep,p.ap,p.kl,p.ku,p.step,p.duration,p.qp,p.qu,p.drift,
      nn,row,lo,hi,bound,peak,hall⟩

lemma make {m k q : ℕ} {H d K : ℝ} (hk : 1 ≤ K)
    (eqQ : (q:ℝ)=8192*(2*K)^3) (eqK : (k:ℝ)=32*K*q) (eqM : (m:ℝ)=(q:ℝ)^2)
    (ql : 32*K ≤ q) (dp : 0 < d) (lb : 16*q*d ≤ H) (ub : H ≤ 32*q*d) :
    Params m k q H d (1/k) (2*K) ∧ K*H ≤ k*d := by
  have kp : 0 < K := by linarith
  have qp : 0 < (q:ℝ) := by linarith
  have kp' : 0 < (k:ℝ) := eqK.symm ▸ (by positivity : (0:ℝ) < 32*K*q)
  have hp : 0 < H := lt_of_lt_of_le (by positivity) lb
  have dc : K*H ≤ k*d := by rw [eqK]; linarith only [mul_le_mul_of_nonneg_left ub kp.le]
  have kh : H ≤ k*d := le_trans (le_mul_of_one_le_left hp.le hk) dc
  have ke : (k:ℝ)*(1/k) = 1 := by field_simp
  refine ⟨⟨hp, dp, by positivity, by linarith, kh, ?_, ?_, ?_, ?_, ?_, ?_⟩, dc⟩
  · rw [eqK]
    linarith only [mul_le_mul_of_nonneg_left lb kp.le]
  · rw [ke]
    linarith only [lb,mul_le_mul_of_nonneg_right ql dp.le, mul_pos kp dp]
  · have e : 256*(2*K)^3 = (q:ℝ)/32 := by rw [eqQ]; ring
    rw [e,eqM]
    linarith only [mul_le_mul_of_nonneg_left ub qp.le]
  · exact_mod_cast qp
  · linarith
  · have qk : (q:ℝ) ≤ k := by
      rw [eqK]
      exact le_mul_of_one_le_left qp.le (by linarith)
    have b := (mul_le_mul_of_nonneg_right qk (by positivity : 0 ≤ 1/(k:ℝ))).trans_eq ke
    have c : d + q * (1/(k:ℝ)) * d ≤ 2*d := by
      linarith only [mul_le_mul_of_nonneg_right b dp.le]
    rw [eqM]
    linarith only [mul_le_mul_of_nonneg_left c (sq_nonneg (q:ℝ)),
      mul_le_mul_of_nonneg_left lb qp.le, mul_pos (sq_pos_of_pos qp) dp]

lemma q_bound {K : ℕ} (hk : 1 ≤ K) :
    32*K ≤ 8192*(2*K)^3 ∧ (8192*(2*K)^3)^2 ≤ (100000*K)^10 := by
  constructor
  · calc
      _ ≤ 32*K^3 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) K)
      _ ≤ _ := by rw [mul_pow]; omega
  · calc
      _ = (8192*2^3)^2 * K^6 := by ring
      _ ≤ 100000^10 * K^10 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hk (by decide : 6 ≤ 10))
      _ = _ := (mul_pow _ _ _).symm

theorem choose_params' (K H : ℕ) (hk : 1 ≤ K) (hh : 32*(8192*(2*K)^3) ≤ H) :
    ∃ m k q d : ℕ, ∃ η A : ℝ, Params m k q H d η A ∧
    m ≤ (100000*K)^10 ∧ k ≤ (100000*K)^10 ∧ 1/((100000*(K:ℝ))^10) ≤ η ∧
    1 ≤ d ∧ (H:ℝ) ≤ (100000*(K:ℝ))^10*d ∧ (K:ℝ)*H ≤ k*(d:ℝ) := by
  let q := 8192*(2*K)^3
  let k := 32*K*q
  let d := H/(16*q)
  obtain ⟨ql,qu⟩ := q_bound hk
  change 32*K ≤ q at ql
  change q^2 ≤ _ at qu
  have qp : 0 < q := by omega
  have kp : 0 < k := by dsimp [k]; positivity
  have kl : k ≤ (100000*K)^10 := by
    have b := Nat.mul_le_mul_right q ql
    rw [← sq] at b
    exact b.trans qu
  have dl : 1 ≤ d := Nat.div_pos (by change 32*q ≤ H at hh; omega) (by omega)
  have lb : 16*q*d ≤ H := Nat.mul_div_le H (16*q)
  have ub : H ≤ 32*q*d := by
    have a : H < 16*q*(d+1) := by
      rw [Nat.mul_add,mul_one]
      have hh' := Nat.div_add_mod H (16*q)
      have hm := Nat.mod_lt H (show 0 < 16*q by omega)
      unfold d
      omega
    have b := Nat.mul_le_mul_left (16*q) (by omega : d+1 ≤ 2*d)
    exact le_trans a.le (b.trans_eq (by ring))
  have kk : 32*q ≤ (100000*K)^10 := by
    have b := Nat.mul_le_mul_right q (by omega : 32 ≤ q)
    rw [← sq] at b
    exact b.trans qu
  refine ⟨q^2,k,q,d,1/(k:ℝ),2*(K:ℝ),?_⟩
  obtain ⟨p,hp⟩ := make (m:=q^2) (k:=k) (q:=q) (H:=H) (d:=d) (K:=K)
    (by exact_mod_cast hk) (by dsimp [q]; push_cast; rfl)
    (by dsimp [k]; push_cast; rfl) (by push_cast; rfl)
    (by exact_mod_cast ql) (by exact_mod_cast dl) (by exact_mod_cast lb) (by exact_mod_cast ub)
  refine ⟨p,qu,kl,one_div_le_one_div_of_le (by positivity) (by exact_mod_cast kl),dl,?_,hp⟩
  exact_mod_cast ub.trans (Nat.mul_le_mul_right d kk)

theorem choose_params (K H : ℕ) (hk : 1 ≤ K) (hh : (100000*K)^10 ≤ H) :
    ∃ m k q d : ℕ, ∃ η A : ℝ, Params m k q H d η A ∧
    m ≤ (100000*K)^10 ∧ k ≤ (100000*K)^10 ∧ 1/((100000*(K:ℝ))^10) ≤ η ∧
    1 ≤ d ∧ (H:ℝ) ≤ (100000*(K:ℝ))^10*d ∧ (K:ℝ)*H ≤ k*(d:ℝ) := by
  obtain ⟨ql,qu⟩ := q_bound hk
  apply choose_params' K H hk
  exact le_trans (Nat.mul_le_mul_right _ (by omega : 32 ≤ 8192*(2*K)^3))
    ((sq _).symm.le.trans (qu.trans hh))

end Cut258

end

-- Window258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


lemma window {m k q d H K l : ℕ} {η A : ℝ}
    (h : IsA258076 a) (sw : Tail a t) (ht : 2*t+2 ≤ r)
    (p : Cut258.Params m k q H d η A)
    (rk : l+k*d = r) (width : K*H ≤ k*d)
    (small : 8*(2*t+2) ≤ H)
    (low : ∀ i, r ≤ i → i ≤ r+m*d → 4*left a i (i-K*H) ≤ H)
    (high : ∀ i, r ≤ i → i ≤ r+m*d →
      8*(highDates a (2*t+2) i (i+K*H)).card ≤ H)
    (bd : ∀ i, r ≤ i → i ≤ r+m*d → lag a i ≤ 2*H)
    (pk : H ≤ lag a (r+m*d))
    (serv : ∀ j < m, service a (r+j*d) d (η/2))
    (hal : HallAt d (η/2)) (fac : factorBound l (l+(m+2*k+1)*d) d) : False := by
  have hd : 0 < d := by exact_mod_cast p.dp
  apply Cut258.contra (B:=chart a r l d) p
  · intro j hj n hn
    unfold chart
    positivity
  · intro j hj n hn
    exact chart_row a r l d j n
  · intro j hj
    have h' := Nat.mul_le_mul_right d hj
    have b := low (r+j*d) (by omega) (by omega)
    have x := (strip a (r+j*d) (show l+j*d ≤ r+j*d-K*H by omega)).1
    unfold chart
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact_mod_cast (show left a (r+j*d) (l+j*d) * 4 ≤ H by omega)
  · intro j hj
    have h' := Nat.mul_le_mul_right d hj
    have b := high (r+j*d) (by omega) (by omega)
    have x := ahead h sw (by omega : 2*t+2 ≤ r+j*d) (k*d)
    have e : highDates a (2*t+2) (r+j*d) (r+j*d+k*d) ⊆
        highDates a (2*t+2) (r+j*d) (r+j*d+K*H) := by
      intro z hz
      obtain ⟨hz,qz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,by omega⟩
    have h'' := card_le_card e
    have g : 4*left a (r+j*d) (r+j*d+k*d) ≤ 4*(k*d)+H := by omega
    have v : (4:ℝ)*left a (r+j*d) (r+j*d+k*d) ≤ 4*(k*(d:ℝ))+H := by exact_mod_cast g
    rw [chart,show l+(j+2*k)*d = r+j*d+k*d by rw [← rk];ring]
    linarith only [v]
  · intro j hj
    have h' := Nat.mul_le_mul_right d hj
    rw [chart,show l+(j+k)*d = r+j*d by rw [← rk];ring]
    exact_mod_cast bd (r+j*d) (by omega) (by omega)
  · rw [chart,show l+(m+k)*d = r+m*d by rw [← rk];ring]
    exact_mod_cast pk
  · have u := chart_hall h sw ht hd serv hal fac
    rw [show 2*(η/2) = η by ring] at u
    exact u

end Cross258

end

-- Hall258Base
section

open Finset
namespace Hall258

def tape (x n : ℕ) (e : Bool) :=
  (Ioc (2*x) (2*(x+n))).filter (fun z => if e then 2 ∣ z else ¬ 2 ∣ z)

theorem mult_span (a l d : ℕ) :
    a/d + ((Ioc a (a+l)).filter (d ∣ ·)).card = (a+l)/d := by
  have hi : Disjoint ((Ioc 0 a).filter (d ∣ ·)) ((Ioc a (a+l)).filter (d ∣ ·)) :=
    (Ioc_disjoint_Ioc_of_le le_rfl).mono (filter_subset _ _) (filter_subset _ _)
  have hc := (card_union_of_disjoint hi).symm
  rw [← filter_union, Ioc_union_Ioc_eq_Ioc (by omega) (by omega),
    Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hc
  exact hc

theorem mult_exact (a l d : ℕ) (hd : 0 < d) (h : d ∣ l) :
    ((Ioc a (a+l)).filter (d ∣ ·)).card = l / d := by
  apply Nat.add_left_cancel (n := a/d)
  rw [mult_span]
  obtain ⟨t,rfl⟩ := h
  rw [Nat.add_mul_div_left _ _ hd, Nat.mul_div_cancel_left _ hd]

theorem mult_tape (x n d : ℕ) (e : Bool) (hd : 0 < d)
    (ho : ¬ 2 ∣ d) (h : d ∣ n) :
    ((tape x n e).filter (d ∣ ·)).card = n/d := by
  let T := Ioc (2*x) (2*(x+n))
  have he : ((T.filter (2 ∣ ·)).filter (d ∣ ·)).card = n/d := by
    rw [filter_filter]
    have hc : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr ho
    have eq : T.filter (fun z => 2 ∣ z ∧ d ∣ z) = T.filter ((2*d) ∣ ·) := by
      ext z
      simp only [mem_filter]
      exact and_congr_right fun _ => ⟨fun g => hc.mul_dvd_of_dvd_of_dvd g.1 g.2,
        fun g => ⟨dvd_trans (dvd_mul_right _ _) g, dvd_trans (dvd_mul_left _ _) g⟩⟩
    rw [eq]
    unfold T
    rw [Nat.mul_add, mult_exact _ _ _ (by omega) (Nat.mul_dvd_mul_left 2 h),
      Nat.mul_div_mul_left _ _ (by decide)]
  cases e
  · have hsum := card_filter_add_card_filter_not (s := T.filter (d ∣ ·)) (fun z => 2 ∣ z)
    have ht : (T.filter (d ∣ ·)).card = 2*(n/d) := by
      unfold T
      rw [Nat.mul_add, mult_exact _ _ _ hd (dvd_mul_of_dvd_right h 2)]
      obtain ⟨t,rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ hd, mul_left_comm, Nat.mul_div_cancel_left _ hd]
    change ((T.filter (fun z => if false = true then 2 ∣ z else ¬ 2 ∣ z)).filter _).card = _
    simp only [Bool.false_eq_true, if_false]
    rw [filter_comm]
    rw [filter_comm] at he
    omega
  · exact he

theorem tape_card (x n : ℕ) (e : Bool) : (tape x n e).card = n := by
  simpa using mult_tape x n 1 e (by decide) (by decide) (one_dvd _)

end Hall258

end

-- Hall258Mean
section

open Finset
namespace Hall258

def Good (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p ∧ 2 < p

theorem avgAux (x n : ℕ) (e : Bool) (f g : ℕ → ℝ)
    {S : Finset ℕ} (hs : Good S) {d : ℕ} (hd : 0 < d)
    (ho : ¬ 2 ∣ d) (hv : d * (∏ p ∈ S, p) ∣ n)
    (hn : ∀ p ∈ S, ¬ p ∣ d) :
    ∑ z ∈ (tape x n e).filter (d ∣ ·), ∏ p ∈ S, (if p ∣ z then g p else f p) =
    (n:ℝ)/d * ∏ p ∈ S, ((g p + ((p:ℝ)-1)*f p)/p) := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    simp only [prod_empty, mul_one] at hv ⊢
    rw [sum_const, nsmul_eq_mul, mult_tape x n d e hd ho hv, mul_one,
      Nat.cast_div hv (by positivity : (d:ℝ) ≠ 0)]
  | @insert p S hp ih =>
    have pr := hs p (mem_insert_self _ _)
    have hh : Good S := fun r hr => hs r (mem_insert_of_mem hr)
    have he := hn p (mem_insert_self _ _)
    have h0 : ∀ r ∈ S, ¬ r ∣ d := fun r hr => hn r (mem_insert_of_mem hr)
    have h1 : ∀ r ∈ S, ¬ r ∣ d*p := by
      intro r hr h
      rcases (hh r hr).1.dvd_mul.mp h with h | h
      · exact h0 r hr h
      · exact hp (((Nat.prime_dvd_prime_iff_eq (hh r hr).1 pr.1).mp h) ▸ hr)
    have h2 : ¬ 2 ∣ d*p := by
      intro h
      rcases Nat.prime_two.dvd_mul.mp h with h | h
      · exact ho h
      · have ht := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr.1).mp h
        exact pr.2.ne ht
    rw [prod_insert hp, ← mul_assoc] at hv
    have h3 : d * (∏ r ∈ S, r) ∣ n := dvd_trans
      (mul_dvd_mul_right (dvd_mul_right _ p) _) hv
    have hd' := Nat.mul_pos hd pr.1.pos
    have hc := (pr.1.coprime_iff_not_dvd.mpr he).symm
    let T := (tape x n e).filter (d ∣ ·)
    let W := fun z : ℕ => ∏ r ∈ S, if r ∣ z then g r else f r
    have eq : T.filter (p ∣ ·) = (tape x n e).filter ((d*p) ∣ ·) := by
      unfold T
      rw [filter_filter]
      ext z
      simp only [mem_filter]
      exact and_congr_right fun _ => ⟨fun g => hc.mul_dvd_of_dvd_of_dvd g.1 g.2,
        fun g => ⟨dvd_trans (dvd_mul_right _ _) g, dvd_trans (dvd_mul_left _ _) g⟩⟩
    calc
      _ = ∑ z ∈ T, (f p * W z + if p ∣ z then (g p - f p) * W z else 0) := by
        apply sum_congr rfl
        intro z _
        rw [prod_insert hp]
        change (if p ∣ z then g p else f p) * W z = _
        split_ifs <;> ring
      _ = f p * (∑ z ∈ T, W z) + (g p - f p) * ∑ z ∈ T.filter (p ∣ ·), W z := by
        rw [sum_add_distrib, ← sum_filter, mul_sum, mul_sum]
      _ = _ := by
        rw [eq]
        dsimp only [T, W]
        rw [ih hh hd ho h3 h0, ih hh hd' h2 hv h1, prod_insert hp, Nat.cast_mul]
        have pd : (p : ℝ) ≠ 0 := by exact_mod_cast pr.1.ne_zero
        have dd : (d : ℝ) ≠ 0 := by positivity
        field_simp
        ring

theorem avg (x n : ℕ) (e : Bool) (f g : ℕ → ℝ)
    {S : Finset ℕ} (hs : Good S) (hv : (∏ p ∈ S, p) ∣ n) :
    ∑ z ∈ tape x n e, ∏ p ∈ S, (if p ∣ z then g p else f p) =
    (n:ℝ) * ∏ p ∈ S, ((g p + ((p:ℝ)-1)*f p)/p) := by
  have hm := avgAux x n e f g hs (d := 1) (by decide) (by decide)
    (by simpa using hv) (fun p hp => fun h => (hs p hp).1.ne_one (Nat.dvd_one.mp h))
  simpa using hm

end Hall258

end

-- Hall258Kernel
section

open Finset
namespace Hall258

noncomputable def factor (p : ℕ) : ℝ := p / ((p:ℝ) - 1)
noncomputable def aFactor (p z : ℕ) : ℝ := if p ∣ z then 0 else factor p
noncomputable def atB (p b : ℕ) (v : ℝ) : ℝ :=
  if p ∣ b then v else ((p:ℝ)-v) / (p-1)
noncomputable def kernel (S : Finset ℕ) (a z b : ℕ) : ℝ :=
  ∏ p ∈ S, atB p b (aFactor p a * aFactor p z)

theorem factor_rng {p : ℕ} (hp : 2 < p) :
    0 ≤ factor p ∧ factor p ≤ 3/2 := by
  have ge : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold factor
  exact ⟨by have : 0 < (p:ℝ)-1 := by linarith
            positivity, (div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)⟩

theorem aF {p z : ℕ} (hp : 2 < p) :
    0 ≤ aFactor p z ∧ aFactor p z ≤ factor p := by
  unfold aFactor
  split <;> simp [(factor_rng hp).1]

theorem atB_nonneg {p b : ℕ} {v : ℝ} (hp : 2 < p)
    (h : 0 ≤ v) (hv : v ≤ p) : 0 ≤ atB p b v := by
  have ge : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold atB
  split
  · exact h
  · exact div_nonneg (by linarith) (by linarith)

theorem kernel_nonneg {S : Finset ℕ} (hs : Good S) (a z b : ℕ) :
    0 ≤ kernel S a z b := by
  apply prod_nonneg
  intro p hp
  have h := (hs p hp).2
  apply atB_nonneg h (mul_nonneg (aF h).1 (aF h).1)
  have u : (3:ℝ) ≤ p := by exact_mod_cast h
  calc
    _ ≤ factor p * factor p := mul_le_mul (aF h).2 (aF h).2 (aF h).1 (factor_rng h).1
    _ ≤ _ := by nlinarith [(factor_rng h).1,(factor_rng h).2]

theorem Ksymm (S : Finset ℕ) (a z b : ℕ) : kernel S z a b = kernel S a z b :=
  prod_congr rfl fun p _ => by rw [mul_comm]

theorem Kzero {S : Finset ℕ} {p a b : ℕ}
    (h : p ∈ S) (ha : p ∣ a) (hb : p ∣ b) (z : ℕ) : kernel S a z b = 0 := by
  apply prod_eq_zero h
  simp [atB, hb, aFactor, ha]

theorem Kb {S : Finset ℕ} (hs : Good S) {n : ℕ} (hv : (∏ p ∈ S, p) ∣ n)
    (a z y : ℕ) : ∑ b ∈ tape y n true, kernel S a z b = (n:ℝ) := by
  let v := fun p => aFactor p a * aFactor p z
  unfold kernel atB
  rw [avg y n true (fun p => ((p:ℝ)-v p)/(p-1)) v hs hv, prod_eq_one, mul_one]
  intro p hp
  have hp' : (2:ℝ) < p := by exact_mod_cast (hs p hp).2
  have u : (p:ℝ)-1 ≠ 0 := by linarith
  have w : (p:ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem decouple {S : Finset ℕ} (hs : Good S) {n : ℕ} (hv : (∏ p ∈ S, p) ∣ n)
    (x b : ℕ) (v : ℕ → ℝ) :
    ∑ z ∈ tape x n false, ∏ p ∈ S, atB p b (v p * aFactor p z)
      = (n:ℝ) * ∏ p ∈ S, atB p b (v p) := by
  calc
    _ = ∑ z ∈ tape x n false, ∏ p ∈ S,
         if p ∣ z then atB p b 0 else atB p b (v p * factor p) := by
      apply sum_congr rfl
      intro z _
      apply prod_congr rfl
      intro p _
      unfold aFactor
      split <;> simp
    _ = _ := by
      rw [avg x n false (fun p => atB p b (v p * factor p)) (fun p => atB p b 0) hs hv]
      congr 1
      apply prod_congr rfl
      intro p hp
      have hp' : (2:ℝ) < p := by exact_mod_cast (hs p hp).2
      have u : (p:ℝ)-1 ≠ 0 := by linarith
      have w : (p:ℝ) ≠ 0 := by linarith
      unfold atB factor
      split_ifs <;> field_simp <;> ring

theorem Kab {S : Finset ℕ} (hs : Good S) {n : ℕ} (hv : (∏ p ∈ S, p) ∣ n)
    (x b : ℕ) : ∑ a ∈ tape x n false, ∑ z ∈ tape x n false, kernel S a z b = (n:ℝ)^2 := by
  calc
    _ = ∑ a ∈ tape x n false, (n:ℝ) * ∏ p ∈ S, atB p b (aFactor p a) :=
      sum_congr rfl fun a _ => decouple hs hv x b (fun p => aFactor p a)
    _ = _ := by
      rw [← mul_sum]
      have t := decouple hs hv x b (fun _ => 1)
      simp only [one_mul] at t
      rw [t, prod_eq_one, mul_one, sq]
      intro p hp
      have hh : (2:ℝ) < p := by exact_mod_cast (hs p hp).2
      simp [atB, div_self (by linarith : (p:ℝ)-1 ≠ 0)]

theorem Kpair {S : Finset ℕ} (hs : Good S) {n : ℕ} (hv : (∏ p ∈ S, p) ∣ n)
    (x a b : ℕ) : ∑ z ∈ tape x n false, kernel S a z b ≤ (n:ℝ) * ∏ p ∈ S, factor p := by
  rw [show ∑ z ∈ tape x n false, kernel S a z b =
    (n:ℝ) * ∏ p ∈ S, atB p b (aFactor p a) from
    decouple hs hv x b (fun p => aFactor p a)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply prod_le_prod
  · intro p hp
    have h := (hs p hp).2
    have u : (3:ℝ) ≤ p := by exact_mod_cast h
    apply atB_nonneg h (aF h).1
    exact (aF h).2.trans ((factor_rng h).2.trans (by linarith))
  · intro p hp
    have h := (hs p hp).2
    have u : (3:ℝ) ≤ p := by exact_mod_cast h
    unfold atB
    split
    · exact (aF h).2
    · exact div_le_div_of_nonneg_right (sub_le_self _ (aF h).1) (by linarith)

end Hall258

end

-- Hall258Tail
section

open Finset
namespace Hall258

theorem price {S : Finset ℕ} {r : ℕ} (hs : Good S)
    (hr : 0 < r) (h : ∀ p ∈ S, p ≤ r) :
    (∏ p ∈ S, factor p)^2 ≤ (r:ℝ) := by
  induction S using Finset.induction_on_max generalizing r with
  | empty =>
    simp only [prod_empty, one_pow]
    exact_mod_cast hr
  | insert p S hp ih =>
    have h0 := hs p (mem_insert_self _ _)
    have h1 : Good S := fun q hq => hs q (mem_insert_of_mem hq)
    have h2 : ∀ q ∈ S, q ≤ p - 2 := by
      intro q hq
      obtain ⟨i,hi⟩ := h0.1.odd_of_ne_two h0.2.ne'
      obtain ⟨j,hj⟩ := (h1 q hq).1.odd_of_ne_two (h1 q hq).2.ne'
      have := hp q hq
      omega
    have hl : 2 < p := h0.2
    have H := ih h1 (show 0 < p-2 by omega) h2
    rw [Nat.cast_sub hl.le, Nat.cast_ofNat] at H
    have hg : (2:ℝ) < p := by exact_mod_cast hl
    rw [prod_insert (show p ∉ S from fun h => (hp p h).false), mul_pow]
    calc
      _ ≤ factor p ^ 2 * ((p:ℝ)-2) := mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _ ≤ (p:ℝ) := by
        unfold factor
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by linarith : 0 < (p:ℝ)-1) 2)]
        nlinarith
      _ ≤ (r:ℝ) := by exact_mod_cast h p (mem_insert_self _ _)

theorem mult_upper {S : Finset ℕ} {x n p : ℕ} (hp : 0 < p)
    (h : S ⊆ Ioc (2*x) (2*(x+n))) :
    (((S.filter (p ∣ ·)).card):ℝ) ≤ 2*(n:ℝ)/p + 1 := by
  have hsub := card_le_card (filter_subset_filter (p ∣ ·) h)
  rw [Nat.mul_add] at hsub
  have h0 := mult_span (2*x) (2*n) p
  have h1 := Nat.mod_add_div (2*x) p
  have h2 := Nat.mod_lt (2*x) hp
  have h3 := Nat.div_mul_le_self (2*x+2*n) p
  rw [← h0, add_mul] at h3
  have h4 := Nat.mul_le_mul_right p hsub
  have hb : (S.filter (p ∣ ·)).card * p ≤ 2*n+p := by nlinarith
  have hr : (0:ℝ) < p := by positivity
  rw [← sub_le_iff_le_add, le_div_iff₀ hr]
  have : (((S.filter (p ∣ ·)).card):ℝ)*p ≤ 2*(n:ℝ)+p := by exact_mod_cast hb
  linarith

theorem tail_sum (r n : ℕ) (hr : 0 < r) :
    ∑ p ∈ Ioc r n, 1 / (p:ℝ)^2 ≤ 1 / (r:ℝ) := by
  by_cases cl : n ≤ r
  · simp only [Ioc_eq_empty_of_le cl, sum_empty]
    positivity
  have h0 : r ≤ n := by omega
  suffices ∑ p ∈ Ioc r n, 1 / (p:ℝ)^2 ≤ 1 / (r:ℝ) - 1 / (n:ℝ) from
    this.trans (sub_le_self _ (by positivity))
  clear cl
  induction n, h0 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [show Ioc r (n+1) = insert (n+1) (Ioc r n) by ext x; simp; omega,
      sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    have hh : (0:ℝ) < n := by exact_mod_cast hr.trans_le hn
    have h1 : 1 / ((n:ℝ)+1)^2 ≤ 1 / (n:ℝ) - 1 / ((n:ℝ)+1) := by
      field_simp
      nlinarith
    linarith

def largePair (r : ℕ) (A B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter (fun t => ∃ p ∈ t.1.primeFactors, r < p ∧ p ∣ t.2)

theorem tail_card (A B : Finset ℕ) {r n x y : ℕ} (hr : 0 < r)
    (ha : A ⊆ Ioc (2*x) (2*(x+n))) (hb : B ⊆ Ioc (2*y) (2*(y+n)))
    (hA : A.card ≤ n) (ho : ∀ a ∈ A, a.primeFactors.card ≤ Nat.sqrt n) :
    ((largePair r A B).card:ℝ) ≤ 9 * (n:ℝ)^2 / r + 3*n*Nat.sqrt n := by
  let small := (Ioc r n).biUnion (fun p => (A.filter (p ∣ ·)) ×ˢ (B.filter (p ∣ ·)))
  let big := A.biUnion (fun a => (a.primeFactors.filter (n < ·)).biUnion
    (fun p => ({a} : Finset ℕ) ×ˢ (B.filter (p ∣ ·))))
  have hs : (small.card:ℝ) ≤ 9 * (n:ℝ)^2 / r := by
    calc
      _ ≤ ∑ p ∈ Ioc r n, ((((A.filter (p ∣ ·)) ×ˢ (B.filter (p ∣ ·))).card):ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ p ∈ Ioc r n, 9*(n:ℝ)^2 * (1 / (p:ℝ)^2) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp,hpn⟩ := mem_Ioc.mp hp
        have h0 := hr.trans hp
        have h1 : (p:ℝ) ≤ n := by exact_mod_cast hpn
        have h2 : (0:ℝ) < p := by positivity
        have h3 : 2*(n:ℝ)/p + 1 ≤ 3*(n:ℝ)/p := by field_simp; linarith
        rw [card_product, Nat.cast_mul]
        calc
          _ ≤ (3*(n:ℝ)/p)*(3*(n:ℝ)/p) := mul_le_mul
            ((mult_upper h0 ha).trans h3) ((mult_upper h0 hb).trans h3)
            (by positivity) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← mul_sum]
        simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left (tail_sum r n hr)
          (by positivity : (0:ℝ) ≤ 9*(n:ℝ)^2)
  have hg : (big.card:ℝ) ≤ 3*(n:ℝ)*Nat.sqrt n := by
    have hl : big.card ≤ ∑ a ∈ A, 3 * Nat.sqrt n := by
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro a ha'
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _p ∈ a.primeFactors.filter (n < ·), 3 := by
          apply sum_le_sum
          intro p hp
          have hn := (mem_filter.mp hp).2
          have hu := mult_upper (show 0 < p by omega) hb
          have h1 : (n:ℝ) < p := by exact_mod_cast hn
          have h2 : (0:ℝ) < p := lt_of_le_of_lt (by positivity) h1
          have h3 : 2*(n:ℝ)/p + 1 ≤ 3 := by field_simp; linarith
          rw [card_product, card_singleton, one_mul]
          exact_mod_cast hu.trans h3
        _ ≤ _ := by
          rw [sum_const, smul_eq_mul, mul_comm]
          exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (ho a ha'))
    rw [sum_const, smul_eq_mul] at hl
    have : big.card ≤ 3*n*Nat.sqrt n := by nlinarith [Nat.mul_le_mul_right (3*Nat.sqrt n) hA]
    exact_mod_cast this
  have sub : largePair r A B ⊆ small ∪ big := by
    rintro ⟨a,b⟩ h
    obtain ⟨h, p, hp, hpr, hpb⟩ := mem_filter.mp h
    obtain ⟨ha',hb'⟩ := mem_product.mp h
    change p ∈ a.primeFactors at hp
    by_cases hpn : p ≤ n
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p, mem_Ioc.mpr ⟨hpr,hpn⟩, mem_product.mpr
        ⟨mem_filter.mpr ⟨ha', Nat.dvd_of_mem_primeFactors hp⟩, mem_filter.mpr ⟨hb',hpb⟩⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a, ha', mem_biUnion.mpr
        ⟨p,mem_filter.mpr ⟨hp,lt_of_not_ge hpn⟩,mem_product.mpr
          ⟨mem_singleton_self _,mem_filter.mpr ⟨hb',hpb⟩⟩⟩⟩)
  have hsum := (card_le_card sub).trans (card_union_le _ _)
  exact (show ((largePair r A B).card:ℝ) ≤ (small.card:ℝ) + big.card by exact_mod_cast hsum).trans
    (add_le_add hs hg)

end Hall258

end

-- Hall258Mass
section

open Finset
namespace Hall258

theorem split_bad {T A : Finset ℕ} (h : A ⊆ T)
    (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b) (hs : ∀ a b, f a b = f b a) :
    ∑ a ∈ T, ∑ b ∈ T, f a b ≤ (∑ a ∈ T \ A, ∑ b ∈ T \ A, f a b)
      + 2 * (∑ a ∈ A, ∑ b ∈ T, f a b) := by
  have h0 : ∑ a ∈ T \ A, ∑ b ∈ A, f a b ≤ ∑ a ∈ A, ∑ b ∈ T, f a b := by
    rw [sum_comm]
    exact sum_le_sum fun a _ => calc
      _ = ∑ b ∈ T \ A, f a b := sum_congr rfl fun b _ => hs b a
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => hf _ _)
  have h1 := sum_sdiff h (f := fun a => ∑ b ∈ T, f a b)
  have h2 : (∑ a ∈ T \ A, ∑ b ∈ T \ A, f a b) + (∑ a ∈ T \ A, ∑ b ∈ A, f a b) =
      ∑ a ∈ T \ A, ∑ b ∈ T, f a b := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_sdiff h
  linarith

def pool (r : ℕ) : Finset ℕ := (range (r+1)).filter (fun p => p.Prime ∧ 2 < p)

theorem good_pool (r : ℕ) : Good (pool r) := fun _ hp => (mem_filter.mp hp).2

theorem mass {x y n r : ℕ} {A B : Finset ℕ}
    (hv : (∏ p ∈ pool r, p) ∣ n) (ha : A ⊆ tape x n false) (hb : B ⊆ tape y n true)
    (hc : ∀ a ∈ A, ∀ b ∈ B, ¬ Nat.Coprime a b) :
    (B.card:ℝ)*n^2 ≤ ((n:ℝ)-A.card)^2*n +
      2*((largePair r A B).card*(n * ∏ p ∈ pool r, factor p)) := by
  let S := pool r
  let T := tape x n false
  have hs := good_pool r
  have hg : ∑ b ∈ B, ∑ a ∈ T \ A, ∑ z ∈ T \ A, kernel S a z b ≤
      ((n:ℝ)-A.card)^2*n := by
    rw [sum_comm]
    have e : (T \ A).card = n - A.card := by
      rw [card_sdiff_of_subset ha, tape_card]
    have h0 : A.card ≤ n := (card_le_card ha).trans (tape_card _ _ _).le
    calc
      _ ≤ ∑ _a ∈ T \ A, ∑ _z ∈ T \ A, (n:ℝ) := by
        apply sum_le_sum
        intro a _
        rw [sum_comm]
        exact sum_le_sum fun z _ => calc
          _ ≤ ∑ b ∈ tape y n true, kernel S a z b :=
            sum_le_sum_of_subset_of_nonneg hb (fun b _ _ => kernel_nonneg hs a z b)
          _ = _ := Kb hs hv a z y
      _ = _ := by simp only [sum_const, nsmul_eq_mul, e, Nat.cast_sub h0]; ring
  have he : ∑ b ∈ B, ∑ a ∈ A, ∑ z ∈ T, kernel S a z b ≤
      (largePair r A B).card*(n * ∏ p ∈ S, factor p) := by
    rw [sum_comm]
    let f := fun u : ℕ × ℕ => ∑ z ∈ T, kernel S u.1 z u.2
    calc
      _ = ∑ u ∈ A ×ˢ B, f u := (sum_product _ _ f).symm
      _ = ∑ u ∈ largePair r A B, f u := by
        symm
        apply sum_subset (filter_subset _ _)
        rintro ⟨a,b⟩ hab hnot
        obtain ⟨h1,h2⟩ := mem_product.mp hab
        obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hc _ h1 _ h2)
        obtain ⟨h3,h4⟩ := mem_filter.mp (ha h1)
        have hn : a ≠ 0 := ne_of_gt (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp h3).1)
        have hu : ¬ 2 ∣ a := by simpa using h4
        have hw : 2 < p := by
          have h5 := hp.two_le
          by_contra! h
          rw [show p = 2 by omega] at hpa
          exact hu hpa
        have hx : p ≤ r := by
          by_contra! hr
          exact hnot (mem_filter.mpr ⟨hab,p,hp.mem_primeFactors hpa hn,hr,hpb⟩)
        have hm : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hw⟩
        exact sum_eq_zero fun z _ => Kzero hm hpa hpb z
      _ ≤ ∑ _u ∈ largePair r A B, ((n:ℝ) * ∏ p ∈ S, factor p) :=
        sum_le_sum fun u _ => Kpair hs hv x u.1 u.2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  calc
    _ = ∑ b ∈ B, ∑ a ∈ T, ∑ z ∈ T, kernel S a z b := by
      simp only [T, S, Kab hs hv, sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ B, ((∑ a ∈ T \ A, ∑ z ∈ T \ A, kernel S a z b) +
        2 * (∑ a ∈ A, ∑ z ∈ T, kernel S a z b)) :=
      sum_le_sum fun b _ => split_bad ha (fun a z => kernel S a z b)
        (fun a z => kernel_nonneg hs a z b) (fun a z => Ksymm S z a b)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add hg (mul_le_mul_of_nonneg_left he (by norm_num))

end Hall258

end

-- Hall258Bound
section

namespace Hall258

theorem lastBound {ε k n m A B u d g : ℝ}
    (hk : 1 ≤ k) (he : 27 ≤ ε*k) (hn : 0 < n) (hm : n ≤ m)
    (hs : k*(m-n) ≤ n) (hu : k^2*u ≤ n)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ d) (hg : g ≤ k)
    (hcard : d ≤ 9*n^2/k^2 + 3*n*u)
    (hw : B*m^2 ≤ (m-A)^2*m + 2*(d*(m*g))) :
    B*n ≤ (n-A)^2+ε*n^2 := by
  have hk' : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hw1 : B*n ≤ (m-A)^2 + 2*d*k := by
    apply (mul_le_mul_iff_left₀ (hn.trans_le hm)).mp
    calc
      _ ≤ B*m^2 := by
        have h0 := mul_le_mul_of_nonneg_left hm (mul_nonneg hb (hn.le.trans hm))
        linarith
      _ ≤ _ := hw
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_left hg
          (show 0 ≤ d*m from mul_nonneg hd (le_trans hn.le hm))
        linarith
  have hw2 : k*((m-A)^2 - (n-A)^2) ≤ 3*n^2 := by
    have h0 : m ≤ 2*n := by nlinarith
    have h1 : m+n-2*A ≤ 3*n := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hk'.le (sub_nonneg.mpr hm))
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ 3*n by positivity)]
  have hw3 : d*k^2 ≤ 12*n^2 := by
    have h0 := mul_le_mul_of_nonneg_right hcard (sq_nonneg k)
    rw [add_mul, div_mul_cancel₀ _ (by positivity : k^2 ≠ 0)] at h0
    linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 3*n by positivity)]
  apply (mul_le_mul_iff_right₀ hk').mp
  linarith [mul_le_mul_of_nonneg_left hw1 hk'.le, mul_le_mul_of_nonneg_right he (sq_nonneg n)]

end Hall258

end

-- Hall258
section

open Finset
namespace Hall258

theorem hall : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    ∀ x y : ℕ, ∀ A B : Finset ℕ,
    (∀ a ∈ A, 2*x < a ∧ a ≤ 2*(x+n) ∧ Odd a ∧ a.primeFactors.card ≤ Nat.sqrt n) →
    (∀ b ∈ B, 2*y < b ∧ b ≤ 2*(y+n) ∧ Even b) →
    (∀ a ∈ A, ∀ b ∈ B, ¬ Nat.Coprime a b) →
    (B.card:ℝ)*n ≤ ((n:ℝ) - A.card)^2 + ε*n^2 := by
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (27 / ε)
  have hk0 : 0 < k := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < 27/ε) hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
  have hk2 : (27:ℝ) ≤ ε*k := (div_lt_iff₀' he).mp hk |>.le
  let v := ∏ p ∈ pool (k^2), p
  have hv : 0 < v := prod_pos fun p hp => (good_pool _ p hp).1.pos
  refine ⟨k*v+(k^2)^2+1, ?_⟩
  intro n hn x y A B ha hb hc
  have hn0 : 0 < n := by omega
  have h1 : k*v ≤ n := by omega
  have h2 : k^2 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
  let m := v*(n/v+1)
  have hm : n ≤ m := by
    have h3 := Nat.mod_add_div n v
    have h4 := Nat.mod_lt n hv
    unfold m
    rw [mul_add, mul_one]
    omega
  have hm1 : m ≤ n+v := by
    have h3 := Nat.mod_add_div n v
    unfold m
    rw [mul_add, mul_one]
    omega
  have hv1 : v ∣ m := dvd_mul_right _ _
  have hA (l : ℕ) (hl : n ≤ l) : A ⊆ tape x l false := by
    intro a ha'
    obtain ⟨u,w,o,_⟩ := ha a ha'
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨u,by omega⟩,?_⟩
    simpa [even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr o)
  have hB : B ⊆ tape y m true := by
    intro b hb'
    obtain ⟨u,w,o⟩ := hb b hb'
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨u,by omega⟩,?_⟩
    simpa using even_iff_two_dvd.mp o
  have hw := mass hv1 (hA m hm) hB hc
  have hAN : A.card ≤ n := (card_le_card (hA n le_rfl)).trans (tape_card x n false).le
  have hAT : A ⊆ Ioc (2*x) (2*(x+n)) := fun a ha' =>
    mem_Ioc.mpr ⟨(ha a ha').1, (ha a ha').2.1⟩
  have hBT : B ⊆ Ioc (2*y) (2*(y+n)) := fun b hb' =>
    mem_Ioc.mpr ⟨(hb b hb').1, (hb b hb').2.1⟩
  have htail := tail_card A B (show 0 < k^2 by positivity) hAT hBT hAN
    (fun a ha' => (ha a ha').2.2.2)
  rw [Nat.cast_pow] at htail
  have hw0 := price (good_pool (k^2)) (show 0 < k^2 by positivity)
    (fun p hp => Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1))
  rw [Nat.cast_pow] at hw0
  have hcost : ∏ p ∈ pool (k^2), factor p ≤ (k:ℝ) :=
    le_of_sq_le_sq hw0 (by positivity)
  have u : (k:ℝ)^2 * Nat.sqrt n ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (Nat.sqrt_le n)
  have v1 : (k:ℝ)*((m:ℝ)-n) ≤ n := by
    have g : (m:ℝ) ≤ n + (v:ℝ) := by exact_mod_cast hm1
    have t : (k:ℝ)*v ≤ n := by exact_mod_cast h1
    linarith [mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ k)]
  exact lastBound hk1 hk2 (by positivity) (by exact_mod_cast hm)
    v1 u (by positivity) (by positivity) (by positivity) hcost htail hw

end Hall258

end

-- WindowApply258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


lemma service_mono {d : ℕ} {ε η : ℝ} (se : service a r d ε) (le : ε ≤ η) : service a r d η := by
  obtain ⟨y,h⟩ := se
  exact ⟨y,h.trans (mul_le_mul_of_nonneg_right le (by positivity))⟩

lemma hall_mono {d : ℕ} {ε η : ℝ} (ha : HallAt d ε) (le : ε ≤ η) : HallAt d η :=
  fun x y A B ha' hb hno => (ha x y A B ha' hb hno).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right le (by positivity)) _)

lemma setup (K : ℕ) (hk : 1 ≤ K) :
    ∃ J : ℕ, K ≤ J ∧ ∀ H : ℕ, J ≤ H → ∃ m k q d : ℕ, ∃ η A : ℝ,
    Cut258.Params m k q H d η A ∧ m ≤ J ∧ k ≤ J ∧ d ≤ H ∧
    H ≤ J*d ∧ K*H ≤ k*d ∧ 1/(2*(J:ℝ)) ≤ η/2 ∧ HallAt d (η/2) := by
  let U := (100000*K)^10
  have up : 0 < U := by dsimp [U]; positivity
  have eu : 0 < 1/(2*(U:ℝ)) := by positivity
  obtain ⟨n,hn⟩ := Hall258.hall _ eu
  let J := K+U+n*U
  have uj : U ≤ J := by dsimp [J]; omega
  refine ⟨J,by dsimp [J];omega,fun H jh => ?_⟩
  obtain ⟨m,k,q,d,η,A,p,mu,ku,lb,dl,hd,width⟩ := Cut258.choose_params K H hk (uj.trans jh)
  have dh : H ≤ U*d := by unfold U; exact_mod_cast hd
  have nd : n ≤ d := by
    apply le_of_mul_le_mul_right _ up
    rw [Nat.mul_comm d]
    dsimp [J] at jh
    omega
  have ub : d ≤ H := by
    have b := (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ q by exact_mod_cast p.qp)).trans p.qu
    have e : (d:ℝ) ≤ H := by linarith [p.hp]
    exact_mod_cast e
  have le : 1/(2*(U:ℝ)) ≤ η/2 := by
    rw [mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right (by unfold U;push_cast;exact lb) (by norm_num)
  refine ⟨m,k,q,d,η,A,p,mu.trans uj,ku.trans uj,ub,
    dh.trans (Nat.mul_le_mul_right _ uj),by exact_mod_cast width,?_,hall_mono (hn d nd) le⟩
  apply le_trans _ le
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

end Cross258

end

-- Contact258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


def EndControl (a : ℕ → ℕ) (t s H R K : ℕ) : Prop :=
  ∀ i, s-R ≤ i → i ≤ s →
    (4*left a i (i-K*H) ≤ H) ∧
    (8*(highDates a (2*t+2) i (i+K*H)).card ≤ H) ∧ lag a i ≤ 2*H

def NearControl (a : ℕ → ℕ) (s H R J : ℕ) : Prop :=
  ∀ d, d ≤ H → H ≤ J*d →
    (∀ i, s-R ≤ i → i+d ≤ s → service a i d (1/(2*(J:ℝ)))) ∧
    factorBound (s-R) (s+R) d

lemma window_impossible (K : ℕ) (hk : 1 ≤ K) :
    ∃ J : ℕ, K ≤ J ∧ ∀ (a : ℕ → ℕ) (t s H R : ℕ),
      IsA258076 a → Tail a t → J ≤ H → 8*(2*t+2) ≤ H → 4*J*H ≤ R →
      2*t+2+R ≤ s → H ≤ lag a s →
      EndControl a t s H R K → NearControl a s H R J → False := by
  obtain ⟨J,kj,hj⟩ := setup K hk
  refine ⟨J,kj,?_⟩
  intro a t s H R h sw jh small jhr sr peak ctrl near
  obtain ⟨m,k,q,d,η,A,p,mj,kj',dh,hd,width,err,hal⟩ := hj H jh
  have md : m*d ≤ J*H := Nat.mul_le_mul mj dh
  have kd : k*d ≤ J*H := Nat.mul_le_mul kj' dh
  have dd : d ≤ J*H := dh.trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [mul_assoc] at jhr
  let r := s-m*d
  let l := r-k*d
  have rmd : r+m*d = s := by dsimp [r];omega
  have lr : l+k*d = r := by dsimp [l];omega
  have fe : l+(m+2*k+1)*d ≤ s+R := by
    rw [add_mul,add_mul,one_mul,mul_assoc]
    omega
  have c (i : ℕ) (hir : r ≤ i) (hi : i ≤ r+m*d) := ctrl i (by omega) (by omega)
  obtain ⟨sv,fc⟩ := near d dh hd
  apply window h sw (by omega : 2*t+2 ≤ r) p lr width small
    (fun i e f => (c i e f).1) (fun i e f => (c i e f).2.1)
    (fun i e f => (c i e f).2.2) (rmd.symm ▸ peak) _ hal
  · intro b hb
    obtain ⟨bl,bu,bo⟩ := mem_oddSet.mp hb
    exact fc b (mem_oddSet.mpr ⟨by omega,by omega,bo⟩)
  · intro j hj
    have b := Nat.mul_le_mul_right d hj
    rw [Nat.succ_mul] at b
    exact service_mono (sv (r+j*d) (by omega) (by omega)) err

end Cross258

end

-- End258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


def rankOf (b : ℕ) := (b+1)/2

lemma rankOf_mem {b : ℕ} (hb : b ∈ waiting a r s) :
    0 < rankOf b ∧ rankOf b ≤ s ∧ b ∈ waiting a r (rankOf b) := by
  obtain ⟨m,u⟩ := mem_sdiff.mp hb
  obtain ⟨l,q,h⟩ := mem_oddSet.mp m
  unfold rankOf
  exact ⟨by omega,by omega,mem_sdiff.mpr ⟨mem_oddSet.mpr ⟨l,by omega,h⟩,u⟩⟩

lemma low_tail {i H K : ℕ} {w : ℕ → ℝ} {B C : ℝ} (hp : 0 < H) (cp : 0 ≤ C)
    (hk : 8*B^2*C ≤ K) (kp : 0 < K)
    (mom : ∀ b, ∑ x ∈ Ioc (2*b) (2*(b+H)), w x ^ 2 ≤ C*H)
    (price : ∀ x ∈ waiting a i (i-(K+1)*H),
      ((i-rankOf x:ℕ):ℝ) ≤ B*w x*H) :
    4*left a i (i-(K+1)*H) ≤ H := by
  let A := waiting a i (i-(K+1)*H)
  suffices hh : 8*A.card ≤ H by change 4*A.card ≤ H; omega
  apply small_count hk kp
  apply band_count A rankOf w H K (i-(K+1)*H) B C hp cp
  · intro x hx
    obtain ⟨px,lo,_⟩ := rankOf_mem hx
    exact ⟨px,lo,by rw [show (K+1)*H+(i-(K+1)*H-rankOf x) = i-rankOf x by omega]; exact price x hx⟩
  · intro S sub b s
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => sq_nonneg (w i))) (mom b)
    intro x hx
    obtain ⟨l,u⟩ := s x hx
    unfold rankOf at l u
    exact mem_Ioc.mpr ⟨by omega,by omega⟩

lemma high_tail {i H K : ℕ} {w : ℕ → ℝ} {B C : ℝ} (hp : 0 < H) (cp : 0 ≤ C)
    (hk : 8*B^2*C ≤ K) (kp : 0 < K)
    (mom : ∀ (A : Finset ℕ), A ⊆ highDates a (2*t+2) i (i+(K+1)*H) →
        ∀ b, A ⊆ Ico b (b+H) → ∑ v ∈ A, w (blockVal a v) ^ 2 ≤ C*H)
    (price : ∀ v ∈ highDates a (2*t+2) i (i+(K+1)*H),
      ((i+(K+1)*H-v:ℕ):ℝ) ≤ B*w (blockVal a v)*H) :
    8*(highDates a (2*t+2) i (i+(K+1)*H)).card ≤ H := by
  apply small_count hk kp
  apply band_count _ (fun v => v+1) (fun v => w (blockVal a v)) H K i B C hp cp
  · intro v hv
    obtain ⟨_,vi⟩ := mem_Ico.mp (mem_filter.mp hv).1
    refine ⟨by omega,vi,le_trans ?_ (price v hv)⟩
    exact_mod_cast (show (K+1)*H+(i-(v+1)) ≤ i+(K+1)*H-v by omega)
  · intro S sub b s
    apply mom S sub b
    intro v hv
    obtain ⟨l,u⟩ := s v hv
    exact mem_Ico.mpr ⟨by omega,by omega⟩

end Cross258

end

-- Sieve258Core
section

namespace Sieve258
open Finset

def mass (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

def indicator (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

lemma mass_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) : 0 < mass S :=
  Finset.prod_pos fun p hp => (hS p hp).pos

lemma mass_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {n : ℕ} (hn : n ≠ 0) :
    mass S ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  have h := Nat.prod_primeFactors_dvd_iff (n := mass S) hn
  have hfac : (mass S).primeFactors = S := Nat.primeFactors_prod hS
  rw [hfac] at h
  refine h.trans ⟨fun hs p hp => Nat.dvd_of_mem_primeFactors (hs hp), ?_⟩
  exact fun hd p hp => (Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨hS p hp, hd p hp⟩

lemma prod_indicator {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ S, indicator p n = indicator (mass S) n := by
  by_cases h : mass S ∣ n
  · rw [show indicator (mass S) n = 1 by simp [indicator, h]]
    exact prod_eq_one fun p hp => if_pos ((mass_dvd hS hn).mp h p hp)
  · rw [show indicator (mass S) n = 0 by simp [indicator, h]]
    rw [mass_dvd hS hn] at h
    push Not at h
    obtain ⟨p, hp, hpn⟩ := h
    exact prod_eq_zero hp (if_neg hpn)

lemma count_initial (d x : ℕ) :
    ∑ n ∈ Ioc 0 x, indicator d n = ((x/d : ℕ) : ℝ) := by
  simp [indicator, Nat.Ioc_filter_dvd_card_eq_div]

lemma count_error (x H d : ℕ) (hd : 0 < d) :
    |(∑ n ∈ Ioc x (x+H), indicator d n) - (H:ℝ) * (d:ℝ)⁻¹| ≤ 1 := by
  have h := sum_Ioc_consecutive (indicator d) (Nat.zero_le x) (Nat.le_add_right x H)
  rw [count_initial, count_initial] at h
  have h₁ : ((x % d : ℕ):ℝ) + d * ((x/d : ℕ):ℝ) = x := by exact_mod_cast Nat.mod_add_div x d
  have h₂ : (((x+H) % d : ℕ):ℝ) + d * (((x+H)/d : ℕ):ℝ) = x+H := by
    exact_mod_cast Nat.mod_add_div (x+H) d
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h₃ : ((x % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt x hd
  have h₄ : (((x+H) % d : ℕ):ℝ) < d := by exact_mod_cast Nat.mod_lt (x+H) hd
  rw [← div_eq_mul_inv, ← mul_le_mul_iff_left₀ hd', ← abs_of_pos hd', ← abs_mul,
    abs_of_pos hd', sub_mul, div_mul_cancel₀ _ hd'.ne']
  rw [abs_le]
  constructor <;> linarith [congrArg ((d:ℝ) * ·) h, Nat.cast_nonneg (α := ℝ) (x % d),
    Nat.cast_nonneg (α := ℝ) ((x+H) % d)]

def block (S U : Finset ℕ) (b a : ℕ → ℝ) :=
  (∏ p ∈ U, b p) * ∏ p ∈ S \ U, a p

lemma expand_block (S : Finset ℕ) (b a c : ℕ → ℝ) :
    (∏ p ∈ S, (b p * c p + a p)) =
    ∑ U ∈ S.powerset, block S U b a * ∏ p ∈ U, c p := by
  rw [prod_add]
  apply sum_congr rfl
  intro U _
  rw [prod_mul_distrib, block]
  ring

lemma block_bound (x H : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (b a : ℕ → ℝ) :
    (∑ n ∈ Ioc x (x+H), ∏ p ∈ S, (b p * indicator p n + a p)) ≤
      H * (∏ p ∈ S, (b p * (p:ℝ)⁻¹ + a p)) + ∏ p ∈ S, (|b p| + |a p|) := by
  simp_rw [expand_block S b a]
  rw [sum_comm, mul_sum, prod_add, ← sum_add_distrib]
  apply sum_le_sum
  intro U hU
  have hp : ∀ p ∈ U, Nat.Prime p := fun p h => hS p (mem_powerset.mp hU h)
  have he : (∑ n ∈ Ioc x (x+H), block S U b a * ∏ p ∈ U, indicator p n) =
      block S U b a * ∑ n ∈ Ioc x (x+H), indicator (mass U) n := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [prod_indicator hp (by have := (mem_Ioc.mp hn).1; omega)]
  have hv : (∏ p ∈ U, (p:ℝ)⁻¹) = (mass U:ℝ)⁻¹ := by simp [mass, prod_inv_distrib]
  rw [he, hv, ← abs_prod, ← abs_prod, ← abs_mul]
  have h := mul_le_mul_of_nonneg_left (count_error x H (mass U) (mass_pos hp))
    (abs_nonneg (block S U b a))
  rw [← abs_mul, mul_one] at h
  unfold block at h ⊢
  linarith only [(abs_le.mp h).2]

end Sieve258

end

-- Sieve258LocalDefs
section

namespace Sieve258
open Finset

noncomputable def factor (p : ℕ) : ℝ := p / ((p:ℝ)-1)
noncomputable def product (U : Finset ℕ) : ℝ := ∏ p ∈ U, factor p

def multiplier : ℕ := 10000 * 2^512
def cut (u : ℕ) := multiplier * u^512
def small (u : ℕ) := (cut u).primesLE
def part (P : Finset ℕ) (z : ℕ) := P.filter fun p => p ∣ z
noncomputable def w (u z : ℕ) : ℝ := product (part (small u) z)

lemma factor_ge {p : ℕ} (hp : p.Prime) : 1 ≤ factor p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [factor, one_le_div (by linarith : (0:ℝ) < (p:ℝ)-1)]
  linarith

lemma product_ge {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) : 1 ≤ product P :=
  one_le_prod fun p h => factor_ge (hp p h)

lemma product_mono {P Q : Finset ℕ} (hq : ∀ p ∈ Q, Nat.Prime p) (hs : P ⊆ Q) :
    product P ≤ product Q :=
  prod_le_prod_of_subset_of_one_le hs
    (fun p h => zero_le_one.trans (factor_ge (hq p (hs h)))) (fun p h _ => factor_ge (hq p h))

lemma product_union {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ p ∈ Q, Nat.Prime p) : product (P ∪ Q) ≤ product P * product Q := by
  have hpu : ∀ p ∈ P ∪ Q, Nat.Prime p := fun p h => (mem_union.mp h).elim (hp p) (hq p)
  have hpi : ∀ p ∈ P ∩ Q, Nat.Prime p := fun p h => hp p (mem_inter.mp h).1
  have hh := mul_le_mul_of_nonneg_left (product_ge hpi) (zero_le_one.trans (product_ge hpu))
  rw [mul_one] at hh
  unfold product at *
  rw [← prod_union_inter]
  exact hh

lemma hp_small {u p : ℕ} (hp : p ∈ small u) : p.Prime := Nat.prime_of_mem_primesLE hp

lemma w_ge (u z : ℕ) : 1 ≤ w u z :=
  product_ge fun _ h => hp_small (mem_filter.mp h).1

lemma w_le (u z : ℕ) : w u z ≤ product (small u) :=
  product_mono (fun _ h => hp_small h) (filter_subset _ _)

lemma w_scale (u t z : ℕ) (ht : 0 < t) :
    w u (t*z) ≤ product t.primeFactors * w u z := by
  have hp : ∀ p ∈ t.primeFactors, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have hq : ∀ p ∈ part (small u) z, Nat.Prime p := fun _ h => hp_small (mem_filter.mp h).1
  refine (product_mono (fun p h => (mem_union.mp h).elim (hp p) (hq p)) ?_).trans
    (product_union hp hq)
  intro p h
  obtain ⟨hm,hd⟩ := mem_filter.mp h
  have hpm := hp_small hm
  rw [mem_union]
  exact (hpm.dvd_mul.mp hd).imp (fun ht' =>
    (Nat.mem_primeFactors_of_ne_zero ht.ne').mpr ⟨hpm,ht'⟩) (fun hz' => mem_filter.mpr ⟨hm,hz'⟩)

end Sieve258

end

-- Sieve258Cover
section

namespace Sieve258
open Finset

def family (P : Finset ℕ) (T : ℕ) := P.powerset.filter (fun S => mass S ≤ T)

noncomputable def level (P : Finset ℕ) (T : ℕ) : ℝ :=
  ∑ S ∈ family P T, (mass S:ℝ)⁻¹

lemma mem_family {S P : Finset ℕ} {T : ℕ} :
    S ∈ family P T ↔ S ⊆ P ∧ mass S ≤ T := by simp [family]

lemma level_lb (P : Finset ℕ) {T : ℕ} (ht : 1 ≤ T) : 1 ≤ level P T := by
  have he : ∅ ∈ family P T := mem_family.mpr ⟨empty_subset _, by simpa [mass]⟩
  simpa [mass,level] using single_le_sum (f := fun S => (mass S:ℝ)⁻¹)
    (fun _ _ => by positivity) he

lemma family_size (P : Finset ℕ) (T : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (family P T).card ≤ T := by
  have hu : ∀ S ∈ family P T, ∀ p ∈ S, Nat.Prime p :=
    fun _ hs p hp => hP p ((mem_family.mp hs).1 hp)
  have hi : Set.InjOn mass (family P T) := by
    intro S hs R hr h
    have hS : (mass S).primeFactors = S := Nat.primeFactors_prod (hu S hs)
    have hR : (mass R).primeFactors = R := Nat.primeFactors_prod (hu R hr)
    exact hS.symm.trans ((congrArg Nat.primeFactors h).trans hR)
  have hsub : (family P T).image mass ⊆ Icc 1 T := by
    intro d hd
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨mass_pos (hu S hs), (mem_family.mp hs).2⟩
  simpa [card_image_of_injOn hi] using card_le_card hsub

lemma inv_sq_sum (T : ℕ) : (∑ d ∈ Icc 1 T, ((d:ℝ)⁻¹)^2) ≤ 2 := by
  suffices (∑ d ∈ Icc 1 T, ((d:ℝ)⁻¹)^2) ≤ 2 - 2/((T:ℝ)+1) by
    exact this.trans (sub_le_self _ (by positivity))
  induction T with
  | zero => norm_num
  | succ k ih =>
    have he : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    have hnext : (((k:ℝ)+1)⁻¹)^2 ≤ 2/(k+1:ℝ) - 2/(k+1+1:ℝ) := by
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith

def recover (a : ℕ × Finset ℕ × Finset ℕ) : ℕ := a.1^2 * (mass a.2.1 * mass a.2.2)

lemma cover (T : ℕ) (P Q : Finset ℕ) (hf : ∀ p ≤ T, Nat.Prime p → p ∈ P ∪ Q) :
    Icc 1 T ⊆ ((Icc 1 T) ×ˢ (family P T ×ˢ family Q T)).image recover := by
  intro n hn
  obtain ⟨hn1, hnt⟩ := mem_Icc.mp hn
  obtain ⟨a,b,ha,hb,hn',hs⟩ := Nat.sq_mul_squarefree_of_pos hn1
  have hat : a ≤ T := (Nat.le_of_dvd hn1 (hn' ▸ dvd_mul_left a (b^2))).trans hnt
  have hbt : b ≤ T := by
    have : b^2 ≤ n := Nat.le_of_dvd hn1 (hn' ▸ dvd_mul_right (b^2) a)
    nlinarith
  let S := a.primeFactors.filter (· ∈ P)
  let R := a.primeFactors.filter (· ∉ P)
  have hu (U : Finset ℕ) (h : U ⊆ a.primeFactors) : mass U ≤ T := by
    have hd : mass U ∣ a := by
      apply (mass_dvd (fun p hp => Nat.prime_of_mem_primeFactors (h hp)) ha.ne').mpr
      exact fun p hp => Nat.dvd_of_mem_primeFactors (h hp)
    exact (Nat.le_of_dvd ha hd).trans hat
  have hS : S ∈ family P T :=
    mem_family.mpr ⟨fun p hp => (mem_filter.mp hp).2, hu S (filter_subset _ _)⟩
  have hR : R ∈ family Q T := by
    refine mem_family.mpr ⟨?_, hu R (filter_subset _ _)⟩
    intro p hp
    obtain ⟨hm, hh⟩ := mem_filter.mp hp
    exact (mem_union.mp (hf p ((Nat.le_of_dvd ha (Nat.dvd_of_mem_primeFactors hm)).trans hat)
      (Nat.prime_of_mem_primeFactors hm))).resolve_left hh
  refine mem_image.mpr ⟨(b,S,R), mem_product.mpr ⟨mem_Icc.mpr ⟨hb,hbt⟩,
      mem_product.mpr ⟨hS,hR⟩⟩, ?_⟩
  change b^2 * ((∏ p ∈ S, p) * ∏ p ∈ R, p) = n
  unfold S R
  rw [prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hs, hn']

lemma level_pair (T : ℕ) (P Q : Finset ℕ) (hf : ∀ p ≤ T, Nat.Prime p → p ∈ P ∪ Q) :
    Real.log ↑(T+1) ≤ 2 * (level P T * level Q T) := by
  let V := (Icc 1 T) ×ˢ (family P T ×ˢ family Q T)
  calc
    _ ≤ (harmonic T : ℝ) := log_add_one_le_harmonic T
    _ = ∑ d ∈ Icc 1 T, (d:ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]; simp
    _ ≤ ∑ d ∈ V.image recover, (d:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (cover T P Q hf) (fun _ _ _ => by positivity)
    _ ≤ ∑ a ∈ V, (recover a:ℝ)⁻¹ :=
      sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = (∑ d ∈ Icc 1 T, ((d:ℝ)⁻¹)^2) * (level P T * level Q T) := by
      simp only [V, sum_product, recover, Nat.cast_mul, Nat.cast_pow, mul_inv, inv_pow, level,
        ← mul_sum]
      simp only [← sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_sq_sum T) (by unfold level; positivity)

end Sieve258

end

-- Sieve258Second
section

namespace Sieve258
open Finset

noncomputable def excess (p : ℕ) : ℝ := (factor p)^2 - 1

lemma excess_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ excess p := by
  unfold excess
  nlinarith [factor_ge hp]

lemma excess_upper {p : ℕ} (hp : Nat.Prime p) :
    excess p * (p:ℝ)⁻¹ ≤ 8 * ((p:ℝ)⁻¹)^2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hpos' : 0 < (p:ℝ) := by linarith
  unfold excess factor
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (p:ℝ)-1 by linarith)]

lemma w_sq_eq (u y : ℕ) :
    w u y ^ 2 = ∏ p ∈ small u, (excess p * indicator p y + 1) := by
  rw [w, product, part, prod_filter, ← prod_pow]
  refine prod_congr rfl fun p h => ?_
  by_cases hp : p ∣ y <;> simp [excess, indicator, hp]

lemma product_bound (P n : ℕ) (hp : ∀ p ∈ P.primesLE, Nat.Prime p)
    (hu : P.primesLE ⊆ Icc 1 n) :
    (∏ p ∈ P.primesLE, (excess p * (p:ℝ)⁻¹ + 1)) ≤ Real.exp 16 := by
  have hv := (sum_le_sum_of_subset_of_nonneg hu (f := fun i : ℕ => ((i:ℝ)⁻¹)^2)
    (fun i _ _ => sq_nonneg _)).trans (inv_sq_sum n)
  calc
    _ ≤ ∏ p ∈ P.primesLE, Real.exp (8 * ((p:ℝ)⁻¹)^2) := by
      apply prod_le_prod
      · intro p h
        have := excess_nonneg (hp _ h)
        positivity
      intro p h
      exact (add_le_add_left (excess_upper (hp _ h)) 1).trans (Real.add_one_le_exp _)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum]
      apply Real.exp_le_exp.mpr
      linarith

lemma second_moment (x d u : ℕ) :
    (∑ y ∈ Ioc x (x+d), (w u y)^2) ≤ d * Real.exp 16 + (product (small u))^2 := by
  have h := block_bound x d (small u) (fun _ h => hp_small h) excess (fun _ => 1)
  have he : (∏ p ∈ small u, (|excess p| + |(1:ℝ)|)) = (product (small u))^2 := by
    rw [product, ← prod_pow]
    refine prod_congr rfl fun p hp => ?_
    rw [abs_one, abs_of_nonneg (excess_nonneg (hp_small hp)), excess, sub_add_cancel]
  rw [he] at h
  simp_rw [w_sq_eq]
  have hu : small u ⊆ Icc 1 (cut u) := fun p h =>
    mem_Icc.mpr ⟨(hp_small h).one_lt.le,Nat.le_of_mem_primesLE h⟩
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (product_bound (cut u) (cut u) (fun p h => hp_small h) hu) (Nat.cast_nonneg d)) le_rfl)

end Sieve258

end

-- Sieve258Rough
section

namespace Sieve258
open Finset

lemma block_lower (x H : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (b a : ℕ → ℝ) :
    H * (∏ p ∈ S, (b p * (p:ℝ)⁻¹ + a p)) ≤
      (∑ n ∈ Ioc x (x+H), ∏ p ∈ S, (b p * indicator p n + a p)) + ∏ p ∈ S, (|b p| + |a p|) := by
  simp_rw [expand_block S b a]
  rw [mul_sum, sum_comm (s := Ioc x (x+H)), prod_add, ← sum_add_distrib]
  apply sum_le_sum
  intro U hU
  have hp : ∀ p ∈ U, Nat.Prime p := fun p h => hS p (mem_powerset.mp hU h)
  have he : (∑ n ∈ Ioc x (x+H), block S U b a * ∏ p ∈ U, indicator p n) =
      block S U b a * ∑ n ∈ Ioc x (x+H), indicator (mass U) n := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [prod_indicator hp (by have := (mem_Ioc.mp hn).1; omega)]
  have hv : (∏ p ∈ U, (p:ℝ)⁻¹) = (mass U:ℝ)⁻¹ := by simp [mass, prod_inv_distrib]
  rw [he, hv, ← abs_prod, ← abs_prod, ← abs_mul]
  have h := mul_le_mul_of_nonneg_left (count_error x H (mass U) (mass_pos hp))
    (abs_nonneg (block S U b a))
  rw [← abs_mul, mul_one] at h
  unfold block at h ⊢
  linarith only [(abs_le.mp h).1]

def avoid (S : Finset ℕ) (n : ℕ) : ℝ := ∏ p ∈ S, (-1 * indicator p n + 1)

lemma avoid_eq (S : Finset ℕ) (n : ℕ) :
    avoid S n = if ∀ p ∈ S, ¬ p ∣ n then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one fun p hp => by simp [indicator, h p hp]
  · rename_i h
    push Not at h
    obtain ⟨p, hp, hpn⟩ := h
    exact prod_eq_zero hp (by simp [indicator, hpn])

lemma avoid_prod (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, (-1 * (p:ℝ)⁻¹ + 1)) = (product S)⁻¹ := by
  rw [product, ← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
  rw [factor, inv_div]
  have h₁ : (p:ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma avoid_count (x d : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (d:ℝ) * (product S)⁻¹ ≤ (∑ n ∈ Ioc x (x+d), avoid S n) + 2^S.card ∧
    (∑ n ∈ Ioc x (x+d), avoid S n) ≤ d * (product S)⁻¹ + 2^S.card := by
  have h₁ := block_lower x d S hS (fun _ => -1) (fun _ => 1)
  have h₂ := block_bound x d S hS (fun _ => -1) (fun _ => 1)
  rw [avoid_prod S hS] at h₁ h₂
  norm_num [avoid] at h₁ h₂
  simpa [avoid] using And.intro h₁ h₂

lemma avoid_violation (S : Finset ℕ) (n z : ℕ) (hz : 0 < z) :
    avoid S n - (if n.Coprime z then 1 else 0) ≤
      ∑ p ∈ z.primeFactors \ S, (avoid S n - avoid (insert p S) n) := by
  have hge (p : ℕ) : 0 ≤ avoid S n - avoid (insert p S) n := by
    rw [avoid_eq,avoid_eq]
    by_cases hs : ∀ q ∈ S, ¬ q ∣ n
    · rw [if_pos hs]; split <;> norm_num
    · rw [if_neg hs, if_neg (fun h => hs (fun q hq => h q (mem_insert_of_mem hq)))]
      norm_num
  have hsum := sum_nonneg (s := z.primeFactors \ S) (fun p _ => hge p)
  by_cases hs : ∀ q ∈ S, ¬ q ∣ n
  · by_cases hn : n.Coprime z
    · exact le_trans (by rw [avoid_eq, if_pos hs, if_pos hn]; norm_num) hsum
    obtain ⟨p,hp,hpn,hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hmem : p ∈ z.primeFactors \ S :=
      mem_sdiff.mpr ⟨(Nat.mem_primeFactors_of_ne_zero hz.ne').mpr ⟨hp,hpz⟩,fun h => hs p h hpn⟩
    apply le_trans _ (single_le_sum (fun p _ => hge p) hmem)
    have hi : ¬ ∀ q ∈ insert p S, ¬ q ∣ n := fun h => h p (mem_insert_self p S) hpn
    rw [avoid_eq (insert p S), if_neg hi, if_neg hn]
  · apply le_trans _ hsum
    rw [avoid_eq, if_neg hs]
    split <;> norm_num

lemma avoid_difference (x d : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {p : ℕ} (hp : p.Prime) (hn : p ∉ S) :
    (∑ n ∈ Ioc x (x+d), (avoid S n - avoid (insert p S) n)) ≤
      d * (product S)⁻¹ * (p:ℝ)⁻¹ + 3 * 2^S.card := by
  have hi : ∀ q ∈ insert p S, Nat.Prime q := fun q h =>
    (mem_insert.mp h).elim (fun e => e ▸ hp) (hS q)
  have hlow := (avoid_count x d (insert p S) hi).1
  rw [← avoid_prod _ hi, prod_insert hn, avoid_prod _ hS, card_insert_of_notMem hn, pow_succ] at hlow
  rw [sum_sub_distrib]
  linarith only [hlow,(avoid_count x d S hS).2]

end Sieve258

end

-- Sieve258Supply
section

namespace Sieve258
open Finset

lemma avoid_few (x d z : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (hz : 0 < z) :
    d * (product S)⁻¹ ≤
    (((Ioc x (x+d)).filter (fun y => Nat.Coprime y z)).card : ℝ) +
      (d * (product S)⁻¹) * (∑ p ∈ z.primeFactors \ S, (p:ℝ)⁻¹) +
      (3 * ((z.primeFactors \ S).card : ℝ) + 1) * 2^S.card := by
  have h := sum_le_sum (s := Ioc x (x+d)) (fun n _ => avoid_violation S n z hz)
  rw [sum_sub_distrib, sum_comm] at h
  have h' := h.trans (sum_le_sum fun p h =>
    avoid_difference x d S hs (Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1)
      (mem_sdiff.mp h).2)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h'
  have he : (∑ n ∈ Ioc x (x+d), if n.Coprime z then (1:ℝ) else 0) =
      (((Ioc x (x+d)).filter (fun y => Nat.Coprime y z)).card : ℝ) := by simp
  rw [he] at h'
  linarith only [h',(avoid_count x d S hs).1]

lemma error_absorb (K M W E d : ℝ) (hk : 1 ≤ K) (hm : M ≤ K)
    (hw : 1 ≤ W) (hw' : W ≤ K) (herr : 100*K^2*E ≤ d) (he : 0 ≤ E) :
    (3 * M + 1) * E ≤ (d*W⁻¹)/4 := by
  have hw0 := lt_of_lt_of_le zero_lt_one hw
  rw [← div_eq_mul_inv, ← div_mul_eq_div_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (4*K)*E*(K*4) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : 3*M+1 ≤ 4*K) he)
        (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by linarith [mul_nonneg (sq_nonneg K) he]

lemma coprime_supply (x d z K : ℕ) (hz : 0 < z) (hk : 1 ≤ K)
    (hcard : 4 * z.primeFactors.card ≤ K) (hw : product (part K.primesLE z) ≤ K)
    (herr : 100*(K:ℝ)^2*2^K.primesLE.card ≤ d) :
    (d:ℝ) / (2 * product (part K.primesLE z)) ≤
      (((Ioc x (x+d)).filter (fun y => Nat.Coprime y z)).card : ℝ) := by
  let S := part K.primesLE z
  let D := z.primeFactors \ S
  have hs : ∀ p ∈ S, Nat.Prime p := fun p h => Nat.prime_of_mem_primesLE (mem_filter.mp h).1
  have hge := product_ge hs
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hK0 : (0:ℝ) < K := by linarith
  have hm : 4*(D.card : ℝ) ≤ K := by
    exact_mod_cast ((Nat.mul_le_mul_left 4 (card_le_card (show D ⊆ z.primeFactors
      from sdiff_subset))).trans hcard)
  have htail : (∑ p ∈ D, (p:ℝ)⁻¹) ≤ 1/4 := by
    calc
      _ ≤ ∑ _p ∈ D, (K:ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h,h'⟩ := mem_sdiff.mp hp
        have hpK : K ≤ p := by
          by_contra! hlt
          exact h' (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hlt.le,Nat.prime_of_mem_primeFactors h⟩,
            Nat.dvd_of_mem_primeFactors h⟩)
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le hK0 (by exact_mod_cast hpK)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hK0]
        linarith
  have herrS : 100*(K:ℝ)^2*2^S.card ≤ d := by
    apply le_trans _ herr
    have hsmall : S.card ≤ K.primesLE.card := card_le_card (filter_subset _ _)
    gcongr
    norm_num
  have he := error_absorb _ (D.card : ℝ) _ _ _ hK (by linarith [Nat.cast_nonneg (α := ℝ) D.card])
    hge hw herrS (by positivity)
  have htail' := mul_le_mul_of_nonneg_left htail
    (show 0 ≤ d * (product S)⁻¹ by positivity)
  rw [mul_comm (2:ℝ), div_mul_eq_div_div, div_eq_mul_inv (d:ℝ)]
  linarith only [avoid_few x d z S hs hz, he, htail']

end Sieve258

end

-- Sieve258Mean
section

namespace Sieve258
open Finset

lemma log_multiple_sum (U : Finset ℕ) (hp : ∀ p ∈ U, Nat.Prime p)
    (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ U, Real.log p * indicator p n) ≤ Real.log n := by
  let S := U.filter (fun p => p ∣ n)
  have hs : ∀ p ∈ S, Nat.Prime p := fun p h => hp p (mem_filter.mp h).1
  have hd : mass S ∣ n := (mass_dvd hs hn.ne').mpr fun p h => (mem_filter.mp h).2
  have he : (∑ p ∈ U, Real.log p * indicator p n) = ∑ p ∈ S, Real.log p := by
    unfold S
    rw [sum_filter]
    simp [indicator]
  rw [he, ← Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hs p h).ne_zero),
    ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast mass_pos hs) (by exact_mod_cast Nat.le_of_dvd hn hd)

lemma floor_twice {p P : ℕ} (hp : p.Prime) (h : p ≤ P) :
    (P:ℝ) * (Real.log p * (p:ℝ)⁻¹) ≤ 2 * (Real.log p * ↑(P/p)) := by
  have hab : P ≤ 2*(P/p)*p := by
    have hb := Nat.le_mul_of_pos_right p (Nat.div_pos h hp.pos)
    nlinarith [Nat.mod_add_div P p, Nat.mod_lt P hp.pos]
  have hreal : (P:ℝ) * (p:ℝ)⁻¹ ≤ 2 * ↑(P/p) := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)]
    exact_mod_cast hab
  have hlog := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1:ℝ) ≤ p)
  linarith only [mul_le_mul_of_nonneg_left hreal hlog]

lemma prime_log_sum (P : ℕ) (hP : 0 < P) (U : Finset ℕ)
    (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ P) :
    (∑ p ∈ U, Real.log p * (p:ℝ)⁻¹) ≤ 2 * Real.log P := by
  have hp : ∀ p ∈ U, Nat.Prime p := fun p h => (hu p h).1
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P by exact_mod_cast hP)
  calc
    _ ≤ ∑ p ∈ U, 2 * (Real.log p * ↑(P/p)) := by
      rw [mul_sum]
      exact sum_le_sum fun p h => floor_twice (hp p h) (hu p h).2
    _ = 2 * ∑ n ∈ Ioc 0 P, ∑ p ∈ U, Real.log p * indicator p n := by
      rw [← mul_sum, sum_comm (s := Ioc 0 P)]
      simp_rw [← mul_sum, count_initial]
    _ ≤ 2 * ∑ _n ∈ Ioc 0 P, Real.log P := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun n h => (log_multiple_sum U hp n (mem_Ioc.mp h).1).trans ?_
      exact Real.log_le_log (by exact_mod_cast (mem_Ioc.mp h).1)
        (by exact_mod_cast (mem_Ioc.mp h).2)
    _ = _ := by simp; ring

noncomputable def total (U : Finset ℕ) := ∏ p ∈ U, (1 + (p:ℝ)⁻¹)
noncomputable def firstMoment (U : Finset ℕ) :=
  ∑ S ∈ U.powerset, Real.log (mass S) * (mass S:ℝ)⁻¹

lemma total_eq (U : Finset ℕ) : total U = ∑ S ∈ U.powerset, (mass S:ℝ)⁻¹ := by
  simp only [total, prod_one_add, mass, Nat.cast_prod, prod_inv_distrib]

lemma moment_ins (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p) {p : ℕ}
    (hp : Nat.Prime p) (hpu : p ∉ U) :
    firstMoment (insert p U) =
    firstMoment U * (1 + (p:ℝ)⁻¹) + (Real.log p * (p:ℝ)⁻¹) * total U := by
  have h (S : Finset ℕ) (hs : S ∈ U.powerset) :
      Real.log (mass (insert p S)) * (mass (insert p S):ℝ)⁻¹ =
      (Real.log (mass S) * (mass S:ℝ)⁻¹) * (p:ℝ)⁻¹ +
      (Real.log p * (p:ℝ)⁻¹) * (mass S:ℝ)⁻¹ := by
    have hnot : p ∉ S := notMem_mono (mem_powerset.mp hs) hpu
    have hpos := mass_pos (S := S) (fun q h => hu q (mem_powerset.mp hs h))
    rw [show mass (insert p S) = p * mass S by unfold mass; rw [prod_insert hnot],
      Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hpos.ne'), mul_inv]
    ring
  unfold firstMoment
  rw [sum_powerset_insert hpu, sum_congr rfl h, sum_add_distrib, ← sum_mul, ← mul_sum,
    ← total_eq]
  ring

lemma moment_total_bound (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p) :
    firstMoment U ≤ (∑ p ∈ U, Real.log p * (p:ℝ)⁻¹) * total U := by
  induction U using Finset.induction_on with
  | empty => simp [firstMoment, mass]
  | @insert p U h ih =>
    have hp := hu p (mem_insert_self p U)
    have hu' : ∀ q ∈ U, Nat.Prime q := fun q hq => hu q (mem_insert_of_mem hq)
    have ht : 0 ≤ total U := by unfold total; positivity
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hp' : 0 ≤ (p:ℝ)⁻¹ := by positivity
    rw [moment_ins U hu' hp h, sum_insert h,
      show total (insert p U) = (1+(p:ℝ)⁻¹)*total U by unfold total; rw [prod_insert h]]
    linarith only [mul_le_mul_of_nonneg_right (ih hu') (add_nonneg zero_le_one hp'),
      mul_nonneg (mul_nonneg hl hp') (mul_nonneg hp' ht)]

end Sieve258

end

-- Sieve258Mertens
section

namespace Sieve258
open Finset

lemma level_le (P : ℕ) (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p) :
    level U P ≤ 1 + Real.log P := by
  have hp : ∀ S ∈ family U P, ∀ p ∈ S, Nat.Prime p :=
    fun S h p hp => hu p ((mem_family.mp h).1 hp)
  have hi : Set.InjOn mass (family U P) := by
    intro S hs R hr h
    have hS : (mass S).primeFactors = S := Nat.primeFactors_prod (hp S hs)
    have hR : (mass R).primeFactors = R := Nat.primeFactors_prod (hp R hr)
    exact hS.symm.trans ((congrArg Nat.primeFactors h).trans hR)
  have hsub : (family U P).image mass ⊆ Icc 1 P := by
    intro d hd
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨mass_pos (hp S hs), (mem_family.mp hs).2⟩
  calc
    _ = ∑ d ∈ (family U P).image mass, (d:ℝ)⁻¹ := by rw [sum_image hi,level]
    _ ≤ ∑ d ∈ Icc 1 P, (d:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (harmonic P : ℝ) := by rw [harmonic_eq_sum_Icc]; simp
    _ ≤ _ := harmonic_le_one_add_log P

lemma total_le (P : ℕ) (hP : 2 ≤ P) (U : Finset ℕ)
    (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ P) : total U ≤ 16 * Real.log P := by
  have h : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hlo : 1/2 ≤ Real.log P := by
    have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hlog
    linarith [Real.log_le_log (by norm_num) h]
  have hpr : ∀ p ∈ U, Nat.Prime p := fun p hp => (hu p hp).1
  have hpos : 0 < P := by omega
  have h₁ : firstMoment U ≤ (2 * Real.log P) * total U :=
    (moment_total_bound U hpr).trans (mul_le_mul_of_nonneg_right (prime_log_sum P hpos U hu)
      (by unfold total; positivity))
  have h₂ : 4 * Real.log P * total U ≤
      4 * Real.log P * level U (P^4) + firstMoment U := by
    rw [total_eq, level, family, sum_filter, firstMoment, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro S hs
    have hd : 1 ≤ mass S := mass_pos (fun p hp => hpr p (mem_powerset.mp hs hp))
    split
    · exact le_add_of_nonneg_right (mul_nonneg (Real.log_nonneg (by exact_mod_cast hd))
        (by positivity))
    · rename_i hg
      have hlt : Real.log ((P:ℝ)^4) ≤ Real.log (mass S) :=
        Real.log_le_log (by positivity) (by exact_mod_cast le_of_not_ge hg)
      rw [Real.log_pow] at hlt
      norm_num at hlt
      rw [mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right hlt (by positivity)
  have h₃ := level_le (P^4) U hpr
  rw [Nat.cast_pow, Real.log_pow] at h₃
  norm_num at h₃
  have h₄ : total U ≤ 2 * level U (P^4) := by
    apply le_of_mul_le_mul_left _ (show 0 < Real.log P by linarith)
    linarith
  linarith

lemma euler_remainder (P : ℕ) (hP : 1 ≤ P) :
    (∏ i ∈ Icc 2 P, (i:ℝ)^2 / ((i:ℝ)^2-1)) = 2*P/(P+1:ℝ) := by
  induction P, hP using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have he : Icc 2 (k+1) = insert (k+1) (Icc 2 k) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, prod_insert (by simp), ih, Nat.cast_add, Nat.cast_one]
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hne : ((k:ℝ)+1)^2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring

theorem mertens_of_primes (P : ℕ) (hP : 2 ≤ P) (U : Finset ℕ)
    (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ P) :
    (∏ p ∈ U, (p:ℝ) / ((p:ℝ)-1)) ≤ 32 * Real.log P := by
  have he (p : ℕ) (hp : p ∈ Icc 2 P) : 1 ≤ (p:ℝ)^2 / ((p:ℝ)^2-1) := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    apply (one_le_div (by nlinarith : (0:ℝ) < (p:ℝ)^2-1)).mpr
    linarith
  have hs : U ⊆ Icc 2 P := fun p hp => mem_Icc.mpr ⟨(hu p hp).1.two_le,(hu p hp).2⟩
  have hu₂ : (∏ p ∈ U, (p:ℝ)^2 / ((p:ℝ)^2-1)) ≤ 2 := by
    apply (prod_le_prod_of_subset_of_one_le hs (fun p h => zero_le_one.trans (he p (hs h)))
      (fun p h _ => he p h)).trans
    rw [euler_remainder P (by omega), div_le_iff₀ (by positivity)]
    linarith
  calc
    _ = total U * ∏ p ∈ U, (p:ℝ)^2 / ((p:ℝ)^2-1) := by
      rw [total, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      have h : (2:ℝ) ≤ p := by exact_mod_cast (hu p hp).1.two_le
      have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
      have h₂ : (p:ℝ)^2-1 ≠ 0 := by nlinarith
      have h₃ : (p:ℝ) ≠ 0 := by linarith
      field_simp
      ring
    _ ≤ total U * 2 := mul_le_mul_of_nonneg_left hu₂ (by unfold total; positivity)
    _ ≤ _ := by linarith [total_le P hP U hu]

theorem mertens (P : ℕ) (hP : 2 ≤ P) :
    (∏ p ∈ P.factorial.primeFactors, (p:ℝ) / ((p:ℝ)-1)) ≤ 32 * Real.log P := by
  refine mertens_of_primes P hP _ fun p h => ?_
  have hp := Nat.prime_of_mem_primeFactors h
  exact ⟨hp, hp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors h)⟩

end Sieve258

end

-- Sieve258Scale
section

namespace Sieve258
open Finset Filter

lemma log_small (A : ℝ) (ha : 0 < A) : ∀ᶠ n : ℕ in atTop, A * Real.log n ≤ n := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (Real.isLittleO_log_id_atTop.bound (inv_pos.mpr ha))] with n hn
  change ‖Real.log (n:ℝ)‖ ≤ A⁻¹ * ‖(n:ℝ)‖ at hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), inv_mul_eq_div] at hn
  rw [mul_comm]
  exact (le_div_iff₀ ha).mp ((Real.le_norm_self _).trans hn)

lemma pi_small (A : ℝ) (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * (n.primeCounting:ℝ) ≤ n := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)),
    (Real.tendsto_log_atTop.comp h).eventually_ge_atTop (A * (Real.log 4 + 1)),
    eventually_ge_atTop 2] with n hp hl hn
  change A * (Real.log 4 + 1) ≤ Real.log n at hl
  rw [Nat.floor_natCast] at hp
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  apply (mul_le_mul_of_nonneg_left hp ha.le).trans
  rw [← mul_div_assoc, div_le_iff₀ hlog]
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)]

lemma rounding_small (A : ℕ) (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (n:ℝ) ≤ 4*A*Real.log d →
      100*(n:ℝ)^2 * 2^n.primeCounting ≤ d := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc : 0 < (64:ℝ)*A := by positivity
  filter_upwards [pi_small _ hc, log_small _ hc, h.eventually_ge_atTop (64*A*Real.log 100),
    eventually_ge_atTop 1] with n hpi hl hcst hn
  intro d hd
  have hdp : (0:ℝ) < d := by
    by_cases hdz : d = 0
    · simp [hdz] at hd
      omega
    · positivity
  apply (Real.log_le_log_iff (by positivity) hdp).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hlog : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
  apply le_of_mul_le_mul_left _ hc
  push_cast
  linarith only [hpi, hl, hcst, hd, Nat.cast_nonneg (α := ℝ) n,
    mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ 64*A*n.primeCounting by positivity)]

lemma cut_grows (A : ℕ) (ha : 0 < A) :
    ∀ᶠ u : ℕ in atTop, 2 ≤ A*u^512 ∧ u ≤ A*u^512 ∧
      32 * Real.log ↑(A*u^512) ≤ u ∧
      ∀ d : ℕ, (u:ℝ)^512 ≤ 4*Real.log d →
        100 * (↑(A*u^512):ℝ)^2 * 2^(A*u^512).primeCounting ≤ d := by
  have htop : Tendsto (fun u : ℕ => A*u^512) atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_pow_atTop (by decide : (512:ℕ) ≠ 0))
    exact fun u => Nat.le_mul_of_pos_left _ ha
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually (rounding_small A ha), eventually_ge_atTop 2,
    h.eventually_ge_atTop (64*Real.log A), log_small (64*512) (by norm_num)] with u hrd hu hc hl
  have hu₁ : u ≤ A*u^512 :=
    (Nat.le_self_pow (by decide : (512:ℕ) ≠ 0) u).trans (Nat.le_mul_of_pos_left _ ha)
  refine ⟨hu.trans hu₁,hu₁,?_,?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith
  · intro d hd
    apply hrd d
    rw [Nat.cast_mul, Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) A)]

lemma cutoff_ok :
    ∀ᶠ u : ℕ in atTop, 2 ≤ cut u ∧ u ≤ cut u ∧ product (small u) ≤ u ∧
      ∀ d : ℕ, (u:ℝ)^512 ≤ 4 * Real.log d →
        100 * (cut u:ℝ)^2 * 2^(small u).card ≤ d := by
  have ha : 0 < multiplier := by unfold multiplier; positivity
  filter_upwards [cut_grows multiplier ha] with u h
  refine ⟨h.1,h.2.1,?_,?_⟩
  · refine (mertens_of_primes (cut u) h.1 (small u)
      (fun _ hm => ⟨hp_small hm,Nat.le_of_mem_primesLE hm⟩)).trans h.2.2.1
  · intro d hd
    rw [small, Nat.primesLE_card_eq_primeCounting]
    exact h.2.2.2 d hd

end Sieve258

end

-- Sieve258Local
section

namespace Sieve258
open Finset Filter

lemma six_pf : (6:ℕ).primeFactors.card ≤ 6 := by
  have h : (6:ℕ).primeFactors ⊆ Icc 1 6 := fun p hp =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
      Nat.le_of_dvd (by norm_num) (Nat.dvd_of_mem_primeFactors hp)⟩
  simpa using card_le_card h

lemma six_card {u z : ℕ} (hu : 0 < u) (hz : 0 < z)
    (hc : z.primeFactors.card ≤ 100 * (2*u)^512) :
    4 * (6*z).primeFactors.card ≤ cut u := by
  have hi : 1 ≤ (2*u)^512 := one_le_pow₀ (show 1 ≤ 2*u by omega)
  have h : cut u = 10000 * (2*u)^512 := by
    rw [cut, multiplier, mul_pow, mul_assoc]
  rw [h, Nat.primeFactors_mul (by decide) hz.ne']
  have h₆ := six_pf
  have hb := card_union_le (6:ℕ).primeFactors z.primeFactors
  omega

lemma square_absorb (n d a : ℕ) (W : ℝ) (hw : 1 ≤ W) (hw' : W ≤ n)
    (h : 100 * (n:ℝ)^2 * 2^a ≤ d) : W^2 ≤ d := by
  have h₁ := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := a)
  calc
    _ ≤ (n:ℝ)^2 := by gcongr
    _ ≤ 100 * (n:ℝ)^2 * 2^a :=
      by nlinarith only [sq_nonneg (n:ℝ), mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℝ))]
    _ ≤ _ := h

lemma w_transfer (u d z : ℕ) {C : ℝ} (hc : 2 * product (6:ℕ).primeFactors ≤ C) :
    (d:ℝ) / (C*w u z) ≤ d / (2 * w u (6*z)) := by
  have h₁ := w_scale u 6 z (by decide)
  have h₂ := w_ge u z
  have h₃ := w_ge u (6*z)
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg d) (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one h₃))
  linarith only [h₁,mul_le_mul_of_nonneg_right hc (zero_le_one.trans h₂)]

theorem local_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ u : ℕ in atTop,
    (∀ z : ℕ, w u z ≤ (u:ℝ)) ∧ ∀ x d : ℕ, (u:ℝ)^512 ≤ 4 * Real.log d →
    ((∑ y ∈ Ioc x (x+d), (w u y)^2) ≤ C*d) ∧
    ∀ z : ℕ, 0 < z → z.primeFactors.card ≤ 100 * (2*u)^512 →
    (d:ℝ) / (C*w u z) ≤ ((Ioc x (x+d)).filter (fun y => Nat.Coprime y (6*z))).card := by
  let C := max (Real.exp 16 + 1) (2 * product (6:ℕ).primeFactors)
  have hC : Real.exp 16 + 1 ≤ C := le_max_left _ _
  refine ⟨C, by linarith [Real.exp_pos 16],?_⟩
  filter_upwards [cutoff_ok, eventually_gt_atTop 0] with u h hu
  obtain ⟨hk,hku,hwp,hd⟩ := h
  refine ⟨fun z => (w_le u z).trans hwp,?_⟩
  intro x d hlog
  have hpp := product_ge (P := small u) (fun p h => hp_small h)
  have hw := hwp.trans (show (u:ℝ) ≤ cut u by exact_mod_cast hku)
  constructor
  · have hsmall := square_absorb _ _ _ _ hpp hw (hd d hlog)
    exact (second_moment x d u).trans (by
      linarith only [hsmall,mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) d)])
  intro z hz hc
  apply (w_transfer u d z (C := C) (le_max_right _ _)).trans
  exact coprime_supply x d (6*z) (cut u) (by positivity) (by omega)
    (six_card hu hz hc) ((w_le u (6*z)).trans hw) (hd d hlog)

end Sieve258

end

-- Cut258Band
section

namespace Cut258
open Finset Cross258

def bandIdx (r : ℕ) := Nat.log 2 (Nat.log 2 r) / 512
def U (r : ℕ) := 2^(bandIdx r)

lemma idx_mono : Monotone bandIdx :=
  fun _ _ h => Nat.div_le_div_right (Nat.log_mono_right (Nat.log_mono_right h))

lemma U_mono : Monotone U := fun _ _ h =>
  Nat.pow_le_pow_right (by decide) (idx_mono h)

lemma U_pos (r : ℕ) : 0 < U r := by unfold U; positivity

lemma U_band {r : ℕ} (hr : 2 ≤ r) :
    2^(U r ^ 512) ≤ r ∧ r < 2^((2*U r)^512) := by
  let b := Nat.log 2 r
  have bp : 0 < b := Nat.log_pos (by decide) hr
  have l : bandIdx r * 512 ≤ Nat.log 2 b := Nat.div_mul_le_self _ _
  have u : Nat.log 2 b < (bandIdx r + 1)*512 := by unfold bandIdx b; omega
  have d : U r ^ 512 ≤ b := by
    unfold U
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) l).trans (Nat.pow_log_le_self 2 bp.ne')
  have e : b < (2*U r)^512 := by
    unfold U
    rw [mul_comm,← pow_succ, ← pow_mul]
    exact Nat.lt_pow_of_log_lt (by decide) u
  exact ⟨(Nat.pow_le_pow_right (by decide) d).trans (Nat.pow_log_le_self _ (by omega)),
    Nat.lt_pow_of_log_lt (by decide) e⟩

lemma geometric {a b C : ℕ} (f : ℕ → ℕ) (h : ∀ j ∈ Icc a b, 2^j * f j ≤ C) :
    2^a * (∑ j ∈ Icc a b, f j) ≤ 2*C := by
  by_cases l : a ≤ b
  swap
  · simp [Icc_eq_empty_of_lt (by omega : b < a)]
  induction l using Nat.decreasingInduction with
  | self =>
    have := h b (by simp)
    simp only [Icc_self,sum_singleton]
    omega
  | of_succ a l ih =>
    have p := ih (fun j hj => h _ (mem_Icc.mpr (by have := mem_Icc.mp hj; omega)))
    have q := h a (by simp; omega)
    rw [pow_succ, mul_comm _ 2, mul_assoc] at p
    have e : Icc a b = insert a (Icc (a+1) b) := by ext x; simp; omega
    rw [e, sum_insert (by simp), mul_add]
    omega

lemma bands_cost {N B L : ℕ} (E : ℕ → Finset ℕ)
    (h : ∀ j ∈ Icc (bandIdx L) (bandIdx N), 2^j*(E j).card ≤ B*N) :
    U L * ((Icc (bandIdx L) (bandIdx N)).biUnion E).card ≤ 2*B*N := by
  rw [mul_assoc]
  exact le_trans (Nat.mul_le_mul_left _ card_biUnion_le) (geometric _ h)

def Light (a : ℕ → ℕ) (L N t : ℕ) : Prop :=
  ∀ r ∈ Icc L N, (∀ n : ℕ, 2*(t-8*r) ≤ n → n ≤ 2*(t+8*r) →
    2^n.primeFactors.card ≤ r^50) ∧
    ∀ v ≤ t, t ≤ v+8*r → 2^(blockVal a v).primeFactors.card ≤ r^50

lemma light_omega {r z : ℕ} (hr : 2 ≤ r) (hz : 2^z.primeFactors.card ≤ r^50) :
    z.primeFactors.card ≤ 100*(2*U r)^512 := by
  have p := lt_of_le_of_lt hz (Nat.pow_lt_pow_left (U_band hr).2 (by decide : (50:ℕ) ≠ 0))
  rw [← pow_mul] at p
  by_contra! e
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide)
    (by omega : (2*U r)^512*50 ≤ z.primeFactors.card))) p


lemma pseries {a b C : ℕ} (f : ℕ → ℕ) (pa : 0 < a)
    (h : ∀ j ∈ Icc a b, j^2 * f j ≤ C) :
    a * (∑ j ∈ Icc a b, f j) ≤ 2*C := by
  by_cases l : a ≤ b
  swap
  · simp [Icc_eq_empty_of_lt (by omega : b < a)]
  induction l using Nat.decreasingInduction with
  | self =>
    have c := h b (by simp)
    simp only [Icc_self,sum_singleton]
    have e := Nat.mul_le_mul_right (f b) (Nat.le_self_pow (by decide : 2 ≠ 0) b)
    omega
  | of_succ a l ih =>
    have p := ih (by omega) (fun j hj => h _ (mem_Icc.mpr (by have := mem_Icc.mp hj; omega)))
    have q := h a (by simp; omega)
    have e : Icc a b = insert a (Icc (a+1) b) := by ext x; simp; omega
    rw [e, sum_insert (by simp)]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a+1 by omega)
    have q' := Nat.mul_le_mul_right (f a) (Nat.le_self_pow (by decide : 2 ≠ 0) a)
    linarith only [q,q',Nat.mul_le_mul_left a p]

end Cut258

end

-- ServiceDefs258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


structure Scale (N b u : ℕ) : Prop where
  ub : 2 ≤ u
  bp : 1 ≤ b
  np : 1 ≤ N
  logb : (u:ℝ)^512 ≤ 5*Real.log b
  thin : b*b ≤ N
  divide : b ∣ N
  logs : Real.log (Real.log N) ≤ ((3:ℝ)*u)^512

def share (p : ℕ) := thueMorse (2*p+1) = thueMorse (2*p+2)
instance (p : ℕ) : Decidable (share p) := by unfold share; infer_instance

def triggers (a : ℕ → ℕ) (b j t : ℕ) :=
  (Ico (j*b) ((j+1)*b)).filter fun p => share p ∧ t < a (2*p+2)

def Strong (a : ℕ → ℕ) (N b u j : ℕ) :=
  ∀ t : ℕ, b ≤ u^6*(triggers a b j t).card →
  ∀ x : ℕ, ∀ A : Finset ℕ, A ⊆ Ioc x (x+b) →
    (∀ v ∈ A, v ≤ t ∧ ∃ i, 2*((j+1)*b) < i ∧ i ≤ 2*N+2 ∧ a i = v) →
    u^30*A.card ≤ b

def badY (a E : ℕ → ℕ) (N b : ℕ) :=
  (range N).filter fun p => share p ∧ E (p/b+1) < a (2*p+2)

noncomputable def lateLabel (a E : ℕ → ℕ) (N b : ℕ) : Finset ℕ := by
  classical
  exact ((range (2*N+3)).filter fun i => ∃ p < N, 2*p+1 ≤ i ∧ a i ≤ E (p/b) : Finset ℕ)

def badBlock (a E : ℕ → ℕ) (N b : ℕ) :=
  (range N).filter fun p => ¬(E (p/b) < blockVal a (p+1) ∧
    blockVal a (p+1) ≤ E (p/b+1) ∧ Even (blockVal a (p+1)))

end Cross258

end

-- Focus258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


def UniformServe (a : ℕ → ℕ) (t r u : ℕ) : Prop :=
  ∀ i d, t-8*r ≤ i → i+d ≤ t →
   ∃ y, u^3*(evenSet y (y+d) \ served a i (i+d)).card ≤ 8*r

def ServeEstimate (a : ℕ → ℕ) : Prop :=
  ∀ᶠ u : ℕ in Filter.atTop, ∀ N b : ℕ, Cross258.Scale N b u →
   ∃ F : Finset ℕ, u*F.card ≤ 30*N ∧ ∀ t < N, t ∉ F → ∀ r : ℕ, u^8*b ≤ r →
       UniformServe a t r u

end Cross258

end

-- Weights258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

open Cut258 Sieve258 Filter
variable {N L H K G R u i d y v : ℕ} {C : ℝ}


lemma missed_eq (h : IsA258076 a) (i d y : ℕ) :
    (served a i (i+d) \ evenSet y (y+d)).card =
     (evenSet y (y+d) \ served a i (i+d)).card := by
  have c := card_sdiff_add_card_inter (served a i (i+d)) (evenSet y (y+d))
  have b := card_sdiff_add_card_inter (evenSet y (y+d)) (served a i (i+d))
  rw [size_served h] at c
  rw [inter_comm,size_evens] at b
  omega

lemma even_sum_bound (w : ℕ → ℝ) (U : ℝ) (D : ℝ) (A : Finset ℕ)
    (hw : ∀ v, 1 ≤ w v) (hu : ∀ v, w v ≤ U)
    (hm : ∑ x ∈ Ioc (2*y) (2*y+2*d), w x ^ 2 ≤ D) :
    ∑ x ∈ A, w x ^ 2 ≤ D + (A \ evenSet y (y+d)).card * U^2 := by
  let E := evenSet y (y+d)
  have a : ∑ x ∈ A \ E, w x ^ 2 ≤ ∑ _x ∈ A \ E, U^2 :=
    sum_le_sum fun v _ => pow_le_pow_left₀ (zero_le_one.trans (hw v)) (hu v) _
  rw [sum_const,nsmul_eq_mul] at a
  have b : ∑ x ∈ A ∩ E, w x ^ 2 ≤ D := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => sq_nonneg _) hm
    intro v hv
    obtain ⟨l,r,_⟩ := mem_evenSet.mp (mem_inter.mp hv).2
    exact mem_Ioc.mpr ⟨l,by omega⟩
  have e := sum_sdiff (show A ∩ E ⊆ A from inter_subset_left) (f:=fun x => w x ^ 2)
  have diff : A \ (A ∩ E) = A \ E := by ext x; simp
  rw [diff] at e
  rw [← e,add_comm]
  exact add_le_add b a

lemma transfer_cost (u R z G H : ℕ)
    (pos : 0 < u) (rh : R ≤ G*u*H)
    (small : u^3*z ≤ 8*R) :
    (z:ℝ)*(u:ℝ)^2 ≤ 8*(G:ℝ)*H := by
  suffices z*u^2 ≤ 8*G*H by exact_mod_cast this
  apply le_of_mul_le_mul_left _ pos
  calc
    u*(z*u^2) = u^3*z := by ring
    _ ≤ 8*R := small
    _ ≤ u*(8*G*H) := by linarith only [rh]

end Cross258

end

-- Cut258Scale
section

namespace Cut258
open Filter Cross258

theorem U_tendsto : Tendsto U atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_ge_atTop (2^((2*b)^512):ℕ)] with r hr h
  by_contra! z
  have e : (2*U r)^512 ≤ (2*b)^512 := Nat.pow_le_pow_left (by omega) _
  exact (not_le_of_gt (U_band hr).2) ((Nat.pow_le_pow_right (by decide) e).trans h)

def base (u : ℕ) := 2^(u^512/2)

lemma base_pos (u : ℕ) : 0 < base u := by unfold base; positivity

lemma base_width {u : ℕ} (hu : 2 ≤ u) : u^100 ≤ base u := by
  have z : 200 ≤ u^511 := by
    have h : 2^8 ≤ u^8 := Nat.pow_le_pow_left hu _
    exact le_trans (by omega : 200 ≤ u^8)
      (Nat.pow_le_pow_right (by omega) (by decide))
  have e : u*100 ≤ u^512/2 := by
    have a := Nat.mul_le_mul_right u z
    rw [pow_succ]
    omega
  calc
    _ ≤ (2^u)^100 := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _
    _ = 2^(u*100) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) e

lemma base_small {u r : ℕ} (hu : 2 ≤ u) (hr : 2^(u^512) ≤ r) :
    u^100 * base u ≤ r := by
  apply le_trans (Nat.mul_le_mul_right _ (base_width hu))
  unfold base
  rw [← pow_add]
  exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : u^512/2+u^512/2 ≤ u^512)) hr

lemma base_log {u : ℕ} (hu : 2 ≤ u) :
    (u:ℝ)^512 ≤ 4 * Real.log (base u) := by
  let n := u^512
  have hp : 1 ≤ n/2 := by
    have e := Nat.le_self_pow (by decide : 512 ≠ 0) u
    unfold n
    omega
  have a : 3*(n:ℝ) ≤ 8*(↑(n/2 : ℕ) : ℝ) := by
    have l : 8 ≤ n := le_trans (Nat.pow_le_pow_left (show 2 ≤ u from hu) 3)
      (Nat.pow_le_pow_right (by omega) (show 3 ≤ 512 by decide))
    exact_mod_cast (by omega : 3*n ≤ 8*(n/2))
  rw [base,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,← Nat.cast_pow]
  have b : 2 ≤ 3 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  change (n:ℝ) ≤ 4*((↑(n/2 : ℕ) : ℝ)*Real.log 2)
  linarith only [a,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (n/2))]

lemma U_log : ∀ᶠ L : ℕ in atTop, ∀ r ≥ L, ∀ d : ℕ, r ≤ (U r)^100*d →
    (U r:ℝ)^512 ≤ 4*Real.log d := by
  filter_upwards [eventually_ge_atTop (2:ℕ),U_tendsto.eventually (eventually_ge_atTop 2)]
    with L hl hu
  intro r hr d hd
  have u := hu.trans (U_mono hr)
  have m := base_small u (U_band (hl.trans hr)).1
  have e : base (U r) ≤ d := Nat.le_of_mul_le_mul_left (m.trans hd) (pow_pos (U_pos r) _)
  have f : Real.log (base (U r)) ≤ Real.log d :=
    Real.log_le_log (by exact_mod_cast base_pos _) (by exact_mod_cast e)
  exact (base_log u).trans (by linarith only [f])

lemma upper_logs {L r u : ℕ} (hL : 2 ≤ L) (hr : L ≤ r) (hu : 2 ≤ u)
    (hm : r < 2^((2*u)^512)) :
    Real.log (Real.log ((2*4^(L^4):ℕ):ℝ)) ≤ ((3:ℝ)*u)^512 := by
  have lp : 1 ≤ L^4 := Nat.one_le_pow _ _ (by omega)
  let e := 2*(L^4)+1
  let n := 2*4^(L^4)
  have eq : n = 2^e := by
    unfold n e
    rw [pow_add,pow_mul,mul_comm (2:ℕ) (4^_)]
    rfl
  have ln : Real.log n ≤ (2*(L:ℝ))^4 := by
    rw [eq,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have p : (e:ℝ) ≤ (2*(L:ℝ))^4 := by
      exact_mod_cast (show e ≤ (2*L)^4 by rw [mul_pow]; unfold e; omega)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [Real.log_two_lt_d9])).trans p
  let j := (2*u)^512
  have lj : Real.log (2*(L:ℝ)) ≤ 1+(j:ℝ) := by
    have a : 2*L ≤ 2^(1+j) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (hr.trans hm.le)
    have ap : 0 < (2*(L:ℝ)) := by positivity
    have b := Real.log_le_log ap (show 2*(L:ℝ) ≤ (2:ℝ)^(1+j) by exact_mod_cast a)
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at b
    exact b.trans (mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9]))
  have nl := Real.log_pos (show 1 < (n:ℝ) by
    exact_mod_cast (by unfold n; have z := Nat.one_le_pow (L^4) 4 (by decide); omega : 1 < n))
  have l := Real.log_le_log nl ln
  rw [Real.log_pow] at l
  have ju : 4*(1+(j:ℝ)) ≤ ((3:ℝ)*u)^512 := by
    have b : 8 ≤ ((3:ℝ)/2)^512 :=
      le_trans (show (8:ℝ) ≤ (3/2:ℝ)^6 by norm_num)
        (pow_le_pow_right₀ (by norm_num) (show 6 ≤ 512 by decide))
    have q : (j:ℝ) = (2*(u:ℝ))^512 := by unfold j; push_cast; try rfl
    have a : 1 ≤ (j:ℝ) := by rw [q]; apply one_le_pow₀; linarith only [show (2:ℝ) ≤ u by exact_mod_cast hu]
    have f := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) j)
    have w : ((3:ℝ)/2)^512 * j = ((3:ℝ)*u)^512 := by
      rw [q,← mul_pow,← mul_assoc]; norm_num
    rw [w] at f
    linarith only [a,f]
  exact l.trans (le_trans (by norm_num; linarith only [lj]) ju)

lemma band_scale {L r : ℕ} (hL : 2 ≤ L) (hr : L ≤ r)
    (hn : r ≤ 2*4^(L^4)) (hu : 2 ≤ U r) :
    Scale (2*4^(L^4)) (base (U r)) (U r) ∧ U r ^8 * base (U r) ≤ r := by
  obtain ⟨lo,hi⟩ := U_band (hL.trans hr)
  have b : base (U r)*base (U r) ≤ r := by
    unfold base
    rw [← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lo
  have p := base_pos (U r)
  have lb := base_log hu
  refine ⟨⟨hu,p,by exact (show 1 ≤ r by omega).trans hn,?_,b.trans hn,?_,upper_logs hL hr hu hi⟩,?_⟩
  · linarith only [lb,show 0 ≤ (U r:ℝ)^512 by positivity]
  · have nl : base (U r) ≤ 2*4^(L^4) :=
      (Nat.le_mul_of_pos_left _ p).trans (b.trans hn)
    have eq : 2*4^(L^4) = 2^(2*(L^4)+1) := by
      rw [pow_add,pow_mul,mul_comm (2:ℕ) (4^_)]
      rfl
    rw [eq] at nl ⊢
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp nl)
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 8 ≤ 100))).trans
      (base_small hu lo)

end Cut258

end

-- Frame258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

open Cut258 Sieve258 Filter
variable {N L H K G R u i d y v : ℕ} {C : ℝ}


noncomputable def allowance (G r : ℕ) : ℝ := (r:ℝ)/(G*↑(U r))
def tax (t r : ℕ) := (t+100)*(1+Nat.log 2 (4*r+2)) + (2*t+3)

structure FieldAt (a : ℕ → ℕ) (t T r G : ℕ) (C : ℝ) : Prop where
  gp : 1 ≤ G
  cp : 1 ≤ C
  rg : 0 < r
  gu : 8*G ≤ U r
  paid : G*U r*tax t r ≤ r
  up : ∀ z : ℕ, w (U r) z ≤ (U r:ℝ)
  mom : ∀ x d : ℕ, r ≤ (U r)^100*d →
    (∑ y ∈ Ioc x (x+d), w (U r) y ^ 2) ≤ C*d
  lower : ∀ x d : ℕ, r ≤ (U r)^100*d → ∀ z : ℕ,
    0 < z → z.primeFactors.card ≤ 100*(2*U r)^512 →
    (d:ℝ) / (C*w (U r) z) ≤ (probes x d z).card
  light : ∀ z : ℕ, 2*(T-8*r) ≤ z → z ≤ 2*(T+8*r) →
    z.primeFactors.card ≤ 100*(2*U r)^512
  time : ∀ v ≤ T, T ≤ v+8*r →
    (blockVal a v).primeFactors.card ≤ 100*(2*U r)^512
  serve : UniformServe a T r (U r)

variable {T : ℕ}

lemma allowance_nonneg (G r : ℕ) : 0 ≤ allowance G r := by unfold allowance; positivity

lemma allowance_spec (h : 1 ≤ G) (r : ℕ) {x : ℝ} : x ≤ allowance G r ↔
    (G:ℝ)*(U r:ℝ)*x ≤ r := by
  have := U_pos r
  rw [allowance,le_div_iff₀ (by positivity),mul_comm x]

lemma field_tax (f : FieldAt a t T r G C) :
    (tax t r:ℝ) ≤ allowance G r :=
  (allowance_spec f.gp r).mpr (by exact_mod_cast f.paid)

lemma field_err (f : FieldAt a t T r G C) {z : ℕ}
    (err : (U r)^3*z ≤ 8*r) : (z:ℝ) ≤ allowance G r := by
  rw [allowance_spec f.gp]
  have up := U_pos r
  have b : 8*G*U r ≤ (U r)^3 := by
    have v := Nat.mul_le_mul_right (U r) f.gu
    rw [pow_succ, sq]
    exact v.trans (Nat.le_mul_of_pos_right _ up)
  have l := (Nat.mul_le_mul_right z b).trans err
  exact_mod_cast (show G*U r*z ≤ r by linarith only [l])

lemma field_width (f : FieldAt a t T r G C) (rh : r ≤ G*U r*d) :
    r ≤ (U r)^100*d := by
  have b : G ≤ U r := by have := f.gu;omega
  apply rh.trans
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_right _ b).trans (by rw [← sq]; exact Nat.pow_le_pow_right (U_pos r) (by decide))

lemma field_high (f : FieldAt a t T r G C) (h : IsA258076 a) (sw : Tail a t)
    (anchor : (remaining a v).card ≤ lag a v + (t+100)*(1+Nat.log 2 (T-v+2)))
    (ht : 2*t+2 ≤ v) (vt : v ≤ T) (tv : T ≤ v+4*r)
    (dd : r ≤ G*U r*d) (hi : 2*v+d < oddOut a v) :
    (d:ℝ) / (C*w (U r) (blockVal a v)) ≤ lag a v + allowance G r + allowance G r := by
  have low := f.lower (2*v) d (field_width f dd) (blockVal a v) (positive_terms h _)
    (f.time v vt (by omega))
  have p := early_unit h sw ht hi
  have g := Nat.log_mono_right (b:=2) (show T-v+2 ≤ 4*r+2 by omega)
  have b := Nat.mul_le_mul_left (t+100) (Nat.add_le_add_left g 1)
  have z : ((probes (2*v) d (blockVal a v)).card:ℝ) ≤ (lag a v:ℝ)+tax t r := by
    exact_mod_cast (show (probes (2*v) d (blockVal a v)).card ≤ lag a v+tax t r by
      unfold tax;omega)
  exact low.trans (z.trans (by linarith only [field_tax f,allowance_nonneg G r]))

lemma field_low (f : FieldAt a t T r G C) (h : IsA258076 a) (sw : Tail a t)
    {x : ℕ} (hx : x ∈ waiting a i v) (vx : v = rankOf x)
    (vi : v ≤ i) (it : i ≤ T) (tv : T ≤ v+4*r)
    (dd : r ≤ G*U r*(i-v)) :
    ((i-v:ℕ):ℝ) / (C*w (U r) x) ≤ lag a v + allowance G r + allowance G r := by
  obtain ⟨y,err⟩ := f.serve v (i-v) (by omega) (by omega)
  rw [Nat.add_sub_of_le vi] at err
  have er := field_err f err
  have p := release_probe (x:=y) h sw vi hx
  obtain ⟨pos,le,_⟩ := mem_oddSet.mp (mem_sdiff.mp hx).1
  unfold rankOf at vx
  have low := f.lower y (i-v) (field_width f dd) x pos (f.light x (by have := f.rg; omega) (by omega))
  have b : ((probes y (i-v) x).card:ℝ) ≤
      (↑((evenSet y (y+(i-v)) \ served a v i).card):ℝ) + lag a v + tax t r := by
    exact_mod_cast (show (probes y (i-v) x).card ≤
      (evenSet y (y+(i-v)) \ served a v i).card + lag a v + tax t r by unfold tax;omega)
  exact low.trans (b.trans (by linarith only [field_tax f,er]))

end Cross258

end

-- Cut258Contact
section

namespace Cut258
open Finset Cross258

lemma lag_le (a : ℕ → ℕ) (r : ℕ) : lag a r ≤ r := by
  have b : waiting a r r ⊆ oddSet 0 r := sdiff_subset
  simpa [size_odds,lag,Cross258.left] using card_le_card b

lemma lag_up (a : ℕ → ℕ) {r s : ℕ} (rs : r ≤ s) :
    lag a s ≤ lag a r + (s-r) := by
  exact (card_le_card (releases_mono a s rs)).trans (strip a r rs).2

lemma lag_down (a : ℕ → ℕ) {r s : ℕ} (rs : r ≤ s) :
    lag a r ≤ lag a s + 2*(s-r) := by
  let I := Ico (2*r+1) (2*s+1)
  have b : waiting a r r ⊆ waiting a s s ∪ I.image a := by
    intro x hx
    obtain ⟨ho,hn⟩ := mem_sdiff.mp hx
    rw [mem_union]
    by_cases c : x ∈ labels a s
    · right
      obtain ⟨j,hj,rfl⟩ := mem_image.mp c
      refine mem_image.mpr ⟨j,mem_Ico.mpr ⟨?_,mem_range.mp hj⟩,rfl⟩
      by_contra! h
      exact hn (mem_image.mpr ⟨j,mem_range.mpr h,rfl⟩)
    · left
      obtain ⟨l,u,h⟩ := mem_oddSet.mp ho
      exact mem_sdiff.mpr ⟨mem_oddSet.mpr ⟨l,by omega,h⟩,c⟩
  have he : I.card = 2*(s-r) := by unfold I; rw [Nat.card_Ico]; omega
  exact (card_le_card b).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans_eq he) _))

theorem choose_contact (a : ℕ → ℕ) (δ : ℕ → ℝ) (L t : ℕ)
    (hanti : Antitone δ) (hpos : ∀ r, 0 < δ r) (hl : 0 < L)
    (hsmall : δ L ≤ 1) (hsize : 2*L ≤ lag a t) :
    ∃ R, L ≤ R ∧ R < t ∧ δ R * R ≤ lag a (t-R) ∧
      (lag a (t-R) : ℝ) ≤ δ R * (R+1) + 2 ∧
      ∀ u, R < u → u ≤ t → (lag a (t-u) : ℝ) < δ u * u := by
  classical
  let S := (Icc L t).filter fun r => δ r * r ≤ lag a (t-r)
  have lt : L ≤ t := by have := lag_le a t; omega
  have hL : L ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨le_rfl,lt⟩, ?_⟩
    have b := lag_up a (Nat.sub_le t L)
    have : L ≤ lag a (t-L) := by omega
    exact (mul_le_of_le_one_left (by positivity) hsmall).trans (by exact_mod_cast this)
  let R := S.max' ⟨L,hL⟩
  have rh : R ∈ S := S.max'_mem _
  obtain ⟨rc,rd⟩ := mem_filter.mp rh
  obtain ⟨rl,rt⟩ := mem_Icc.mp rc
  have rt' : R < t := by
    refine lt_of_le_of_ne rt fun eq => ?_
    have d : lag a (t-R) = 0 := by have := lag_le a (t-R); omega
    rw [d,Nat.cast_zero] at rd
    have rp : (0:ℝ) < R := by exact_mod_cast hl.trans_le rl
    exact (not_lt_of_ge rd) (mul_pos (hpos R) rp)
  have big : ∀ u, R < u → u ≤ t → (lag a (t-u) : ℝ) < δ u * u := by
    intro u ur ut
    by_contra! hu
    have us : u ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ut⟩,hu⟩
    exact (Nat.not_le_of_lt ur) (S.le_max' u us)
  refine ⟨R,rl,rt',rd,?_,big⟩
  have b := lag_up a (by omega : t-(R+1) ≤ t-R)
  have c : lag a (t-R) ≤ lag a (t-(R+1)) + 1 := by omega
  have c' : (lag a (t-R) : ℝ) ≤ lag a (t-(R+1)) + 1 := by exact_mod_cast c
  have d := big (R+1) (by omega) rt'
  rw [Nat.cast_add,Nat.cast_one] at d
  linarith only [c',d,mul_le_mul_of_nonneg_right
    (hanti (Nat.le_succ R)) (show 0 ≤ (R:ℝ)+1 by positivity)]

lemma contact_small {δ : ℕ → ℝ} {t R h : ℕ} (hanti : Antitone δ) (hpos : 0 < δ t)
    (rt : R ≤ t) (lo : δ R * R ≤ h) (hi : (h:ℝ) ≤ δ t * t / 16) :
    16 * R ≤ t := by
  have u : δ t * R ≤ h := (mul_le_mul_of_nonneg_right (hanti rt) (by positivity)).trans lo
  have v : 16*(R:ℝ) ≤ t := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [u,hi]
  exact_mod_cast v

end Cut258

end

-- Cut258Anchor
section

namespace Cut258
open Finset Cross258 OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1_H2_R1

lemma lag_near {a : ℕ → ℕ} {δ : ℕ → ℝ} {t R : ℕ}
    (ant : Antitone δ) (hp : 0 < δ R) (rp : 0 < R)
    (lo : δ R * R ≤ lag a (t-R))
    (big : ∀ u, R < u → u ≤ t → (lag a (t-u):ℝ) < δ u*u)
    (u v : ℕ) (hu : R ≤ u) (huv : u ≤ v*R) (ut : u ≤ t) :
    lag a (t-u) ≤ v*lag a (t-R) := by
  rcases hu.eq_or_lt with e|e
  · subst u
    apply Nat.le_mul_of_pos_left
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at huv
    omega
  · have h : (lag a (t-u):ℝ) ≤ v * (lag a (t-R):ℝ) := by
      calc
        _ ≤ _ := (big u e ut).le
        _ ≤ δ R*u := mul_le_mul_of_nonneg_right (ant hu) (by positivity)
        _ ≤ δ R*(v*R) := mul_le_mul_of_nonneg_left (by exact_mod_cast huv) hp.le
        _ = v*(δ R*R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)
    exact_mod_cast h

def Steps (D : ℕ → ℤ) : Prop :=
  ∀ j, D (4*j) = D j ∧ D (4*j+1) = D j-1 ∧
    D (4*j+2) = D j+1 ∧ D (4*j+3) = D j

lemma digits {D : ℕ → ℤ} (st : Steps D) (i : ℕ) :
    D i ≤ D (i/4) + 1 ∧ D (i/4) ≤ D i + 1 := by
  obtain ⟨e,f,g,h⟩ := st (i/4)
  rcases show i = 4*(i/4) ∨ i = 4*(i/4)+1 ∨ i = 4*(i/4)+2 ∨ i = 4*(i/4)+3
    by omega with a|a|a|a
  · rw [← a] at e; omega
  · rw [← a] at f; omega
  · rw [← a] at g; omega
  · rw [← a] at h; omega

lemma variation {D : ℕ → ℤ} (st : Steps D) (rule : ∀ i, D i = 3 * (S i:ℤ) - i)
    (b i j : ℕ) (ij : i ≤ j) (lt : j-i ≤ 2^b) :
    D i ≤ D j + (2*b+1 : ℤ) := by
  induction b generalizing i j with
  | zero =>
    have sm : S i ≤ S j := card_le_card (filter_subset_filter _ (range_mono ij))
    rw [rule,rule]
    simp only [pow_zero,Nat.cast_zero] at *
    omega
  | succ b ih =>
    rw [pow_succ] at lt
    have p : 0 < 2^b := by positivity
    have c := ih (i/4) (j/4) (by omega) (by omega)
    have l := digits st i
    have r := digits st j
    omega

lemma units_bound {a : ℕ → ℕ} {t0 : ℕ} (sw : Tail a t0) (v : ℕ) :
    3*((labels a v).filter (fun x => Nat.Coprime 6 x ∧ 2*v < x)).card + 2*v ≤
      3*(t0+1 + S (2*v) + lag a v) + 6 := by
  let high := (labels a v).filter fun x => Nat.Coprime 6 x ∧ 2*v < x
  let low := (Icc 1 (2*v)).filter (Nat.Coprime 6)
  let units := (labels a v).filter (Nat.Coprime 6)
  have un : units.card ≤ t0+1+S (2*v) := by
    let dates := (range (2*v)).filter fun i => thueMorse i = thueMorse (i+1)
    have sub : units ⊆ ((insert (2*v) (range t0)) ∪ dates).image a := by
      intro x hx
      obtain ⟨hs,hc⟩ := mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
      refine mem_image.mpr ⟨j,?_,rfl⟩
      have jl := mem_range.mp hj
      rw [mem_union,mem_insert,mem_range]
      by_cases ht : j < t0
      · exact .inl (.inr ht)
      by_cases hv : j = 2*v
      · exact .inl (.inl hv)
      exact .inr (mem_filter.mpr ⟨mem_range.mpr (by omega),(sw j (by omega)).mp hc⟩)
    have h := ((card_le_card sub).trans card_image_le).trans (card_union_le _ _)
    have r := card_insert_le (2*v) (range t0)
    rw [card_range] at r
    exact h.trans (Nat.add_le_add_right r dates.card)
  have dl : Disjoint high low := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (Nat.not_le_of_lt (mem_filter.mp hx).2.2) (mem_Icc.mp (mem_filter.mp hy).1).2
  have sub : high ∪ low ⊆ units ∪ waiting a v v := by
    intro x hx
    rw [mem_union]
    rcases mem_union.mp hx with h|h
    · obtain ⟨hm,hc,_⟩ := mem_filter.mp h
      exact .inl (mem_filter.mpr ⟨hm,hc⟩)
    obtain ⟨hi,hc⟩ := mem_filter.mp h
    by_cases m : x ∈ labels a v
    · exact .inl (mem_filter.mpr ⟨m,hc⟩)
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    have ho := Nat.coprime_two_right.mp (hc.symm.of_dvd_right (by decide))
    exact .inr (mem_sdiff.mpr ⟨mem_oddSet.mpr ⟨by omega,up,ho⟩,m⟩)
  have both := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint dl] at both
  change high.card + low.card ≤ units.card + lag a v at both
  have hl : 2*v ≤ 3*low.card+6 := (periodic_side 6 (2*v) (by decide)).2 (by decide)
  change 3*high.card + 2*v ≤ _
  omega

def Good (a : ℕ → ℕ) (t0 L t : ℕ) : Prop :=
  2*L ≤ lag a t ∧
    ∀ v ≤ t, ((labels a v).filter (fun x => Nat.Coprime 6 x ∧ 2*v < x)).card ≤
      lag a v + (t0+100)*(1+Nat.log 2 (t-v+2))

lemma anchor {a : ℕ → ℕ} {t0 : ℕ} (sw : Tail a t0)
    {D : ℕ → ℤ} (st : Steps D) (rule : ∀ i, D i = 3*(S i:ℤ)-i)
    {t L : ℕ} (neg : D (2*t) ≤ -((6*L+3*t0+12:ℕ):ℤ)) :
    Good a t0 L t := by
  constructor
  · have b := units_bound sw t
    rw [rule] at neg
    omega
  intro v hv
  have r := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t-v+2)
  have b := variation st rule (Nat.log 2 (t-v+2)+1+1) (2*v) (2*t) (by omega)
    (by rw [pow_succ]; omega)
  rw [rule,rule] at b
  rw [rule] at neg
  have u := units_bound sw v
  have p : t0+100 ≤ (t0+100)*(1+Nat.log 2 (t-v+2)) := Nat.le_mul_of_pos_right _ (by omega)
  have p' : 100*(1+Nat.log 2 (t-v+2)) ≤ (t0+100)*(1+Nat.log 2 (t-v+2)) := by gcongr; omega
  omega

end Cut258

end

-- Cost258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

open Cut258 Sieve258 Filter
variable {N L H K G R u i d y v : ℕ} {C : ℝ}

variable {T J : ℕ}

lemma loss_small (f : FieldAt a t T r G C) (g : 16*C ≤ G)
    (lo : (r:ℝ) ≤ 2*d) (lagv : (lag a v:ℝ) ≤ allowance G r)
    (bad : (d:ℝ) / (C*w (U r) i) ≤ lag a v + allowance G r + allowance G r) : False := by
  have cp := f.cp
  have gp := f.gp
  have up := U_pos r
  have wg := w_ge (U r) i
  have e := (div_le_iff₀ (show 0 < C*w (U r) i by linarith [one_le_mul_of_one_le_of_one_le cp wg])).mp bad
  have identity : allowance G r * (G * (U r:ℝ)) = r :=
    div_mul_cancel₀ _ (by positivity)
  have k := allowance_nonneg G r
  have l : C*w (U r) i ≤ C*(U r:ℝ) :=
    mul_le_mul_of_nonneg_left (f.up i) (by linarith)
  have z : 0 < (r:ℝ) := by exact_mod_cast f.rg
  have yn : (lag a v:ℝ) + allowance G r + allowance G r ≤ 3*allowance G r :=
    by linarith only [lagv]
  have b := mul_le_mul yn l (by have := one_le_mul_of_one_le_of_one_le cp wg;linarith)
    (by linarith only [k] : 0 ≤ 3*allowance G r)
  have q := mul_le_mul_of_nonneg_right g
    (show 0 ≤ allowance G r * (U r:ℝ) from mul_nonneg k (by positivity))
  linarith only [identity,b,e,q,z,lo]

lemma loss_near (f : FieldAt a t T R G C) (rh : R ≤ G*U R*H)
    (lagv : lag a v ≤ 4*H)
    (bad : (d:ℝ) / (C*w (U R) i) ≤ lag a v + allowance G R + allowance G R) :
    (d:ℝ) ≤ 6*C*w (U R) i*H := by
  have ah : allowance G R ≤ H := by
    have := f.gp
    have := U_pos R
    rw [allowance,div_le_iff₀ (by positivity),mul_comm (H:ℝ)]
    exact_mod_cast rh
  have lv : (lag a v:ℝ) ≤ 4*H := by exact_mod_cast lagv
  have pn := one_le_mul_of_one_le_of_one_le f.cp (w_ge (U R) i)
  have v' : (d:ℝ)/(C*w (U R) i) ≤ 6*H := by linarith only [bad,lv,ah]
  have := (div_le_iff₀ (by linarith : 0 < C*w (U R) i)).mp v'
  linarith only [this]

structure Peak (a : ℕ → ℕ) (t T R G H : ℕ) (C : ℝ) : Prop where
  f : ∀ r, R ≤ r → r ≤ T → FieldAt a t T r G C
  g : 16*C ≤ G
  size : R ≤ G*U R*H
  wide : H ≤ R
  loc : 16*R ≤ T
  near : ∀ v, v ≤ T-R → T ≤ v+4*R → lag a v ≤ 4*H
  far : ∀ v, T > v+R → (lag a v:ℝ) ≤ allowance G (T-v)
  anchor : ∀ v ≤ T, (remaining a v).card ≤ lag a v + (t+100)*(1+Nat.log 2 (T-v+2))

lemma peak_field (p : Peak a t T R G H C) : FieldAt a t T R G C :=
  p.f R le_rfl (by have := p.loc;omega)

lemma far_width (f : FieldAt a t T r G C) (le : r ≤ 2*d) :
    r ≤ G*U r*d := by
  have u := f.gu
  have g := f.gp
  exact le.trans (Nat.mul_le_mul_right _ (by nlinarith))

end Cross258

end

-- Distant258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

open Cut258 Sieve258 Filter
variable {N L H K G R u i d y v : ℕ} {C : ℝ}

variable {T : ℕ}

lemma old_price (p : Peak a t T R G H C) (h : IsA258076 a) (sw : Tail a t)
    (si : T-R-R ≤ i) (is' : i ≤ T-R) {x : ℕ}
    (hx : x ∈ waiting a i v) (vx : v = rankOf x) (vh : v+H ≤ i) :
    ((i-v:ℕ):ℝ) ≤ 6*C*w (U R) x*H := by
  have it : i ≤ T := by omega
  have rg := (peak_field p).rg
  have tv : T ≤ v+4*R := by
    by_contra! far
    have f := p.f (T-v) (by omega) (by omega)
    have b : T-v ≤ 2*(i-v) := by omega
    have w := field_low f h sw hx vx (by omega) it (by omega) (far_width f b)
    exact loss_small f p.g (by exact_mod_cast b) (p.far v (by omega)) w
  have r : R ≤ G*U R*(i-v) := p.size.trans (Nat.mul_le_mul_left _ (by omega))
  exact loss_near (peak_field p) p.size (p.near v (by omega) tv)
    (field_low (peak_field p) h sw hx vx (by omega) it tv r)

lemma fast_price (p : Peak a t T R G H C) (h : IsA258076 a) (sw : Tail a t)
    (si : T-R-R ≤ i) (is' : i ≤ T-R) {z : ℕ} (zh : i+H ≤ z)
    (hv : v ∈ highDates a (2*t+2) i z) :
    T ≤ v+4*R ∧ ((z-v:ℕ):ℝ) ≤ 6*C*w (U R) (blockVal a v)*H := by
  obtain ⟨m,hi⟩ := mem_filter.mp hv
  obtain ⟨ht,vi⟩ := mem_Ico.mp m
  have it : v ≤ T := by omega
  have high : 2*v+(z-v) < oddOut a v := by omega
  have tv : T ≤ v+4*R := by
    by_contra! far
    have f := p.f (T-v) (by omega) (by omega)
    have b : T-v ≤ 2*(z-v) := by omega
    have w := field_high f h sw (p.anchor v it) ht it (by omega) (far_width f b) high
    exact loss_small f p.g (by exact_mod_cast b) (p.far v (by omega)) w
  have r : R ≤ G*U R*(z-v) := p.size.trans (Nat.mul_le_mul_left _ (by omega))
  exact ⟨tv,loss_near (peak_field p) p.size (p.near v (by omega) tv)
    (field_high (peak_field p) h sw (p.anchor v it) ht it tv r high)⟩

end Cross258

end

-- NearMom258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

open Cut258 Sieve258 Filter
variable {N L H K G R u i d y v : ℕ} {C : ℝ}

variable {T : ℕ}

lemma mass_scale (p : Peak a t T R G H C) (b : ℕ) :
    (∑ x ∈ Ioc (2*b) (2*b+2*H), w (U R) x ^ 2) ≤ 2*C*H := by
  have f := peak_field p
  have w := field_width f p.size
  have v := f.mom (2*b) (2*H) (w.trans (Nat.mul_le_mul_left _ (by omega)))
  push_cast at v
  linarith only [v]

lemma charge_moment (p : Peak a t T R G H C) (h : IsA258076 a) (b : ℕ)
    (lo : T-8*R ≤ b) (hi : b+H ≤ T) :
    (∑ v ∈ Ico b (b+H), w (U R) (blockVal a v)^2) ≤ (2*C+8*(G:ℝ))*H := by
  have f := peak_field p
  obtain ⟨y,err⟩ := f.serve b H lo hi
  rw [← missed_eq h] at err
  have q := transfer_cost (U R) R _ G H (U_pos R) p.size err
  have z := even_sum_bound (w (U R)) (U R) _ (served a b (b+H))
    (w_ge (U R)) f.up (mass_scale p y)
  unfold served at z q
  rw [sum_image (block_inj h).injOn] at z
  rw [add_mul]
  exact z.trans (add_le_add le_rfl q)

lemma part_moment (p : Peak a t T R G H C) (h : IsA258076 a)
    {A : Finset ℕ} {b : ℕ} (sub : A ⊆ Ico b (b+H))
    (near : ∀ v ∈ A, T ≤ v+4*R ∧ v < T) :
    (∑ v ∈ A, w (U R) (blockVal a v)^2) ≤ (2*C+8*(G:ℝ))*H := by
  let c := max (T-8*R) (min b (T-H))
  have ht := p.wide
  have rt := p.loc
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => sq_nonneg _)
    (charge_moment p h c (by dsimp [c];omega) (by dsimp [c];omega))
  intro z hz
  obtain ⟨l,u⟩ := near z hz
  have m := mem_Ico.mp (sub hz)
  unfold c
  exact mem_Ico.mpr ⟨by omega,by omega⟩

end Cross258

end

-- EndFull258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

open Cut258 Sieve258 Filter
variable {N L H K G R u i d y v : ℕ} {C : ℝ}

variable {T : ℕ}

lemma all_tails (p : Peak a t T R G H C) (h : IsA258076 a) (sw : Tail a t)
    (hp : 0 < H) (kp : 0 < K) (size : 8*(6*C)^2*(2*C+8*(G:ℝ)) ≤ K)
    (bound : ∀ i, T-R-R ≤ i → i ≤ T-R → lag a i ≤ 2*H) :
    EndControl a t (T-R) H R (K+1) := by
  have ch := (peak_field p).cp
  have cp : 0 ≤ 2*C+8*(G:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) G]
  have hd : H ≤ (K+1)*H := Nat.le_mul_of_pos_left _ (by omega)
  intro i si is'
  refine ⟨low_tail (w:=w (U R)) hp cp size kp ?_ ?_,
    high_tail (w:=w (U R)) hp cp size kp ?_ ?_,bound i si is'⟩
  · intro b
    rw [mul_add]
    exact (mass_scale p b).trans (by rw [add_mul];exact le_add_of_nonneg_right (by positivity))
  · intro x hx
    obtain ⟨pp,le,mem⟩ := rankOf_mem hx
    exact old_price p h sw si is' mem rfl (by omega)
  · intro A sub b sb
    apply part_moment p h sb
    intro v hv
    have m := sub hv
    have vi := (mem_Ico.mp (mem_filter.mp m).1).2
    exact ⟨(fast_price p h sw si is' (by omega) m).1,by omega⟩
  · intro v hv
    exact (fast_price p h sw si is' (by omega) hv).2

noncomputable def taper (G r : ℕ) : ℝ := 1/((G:ℝ)*U r)

lemma taper_anti (G : ℕ) (gp : 1 ≤ G) : Antitone (taper G) := by
  intro i j ij
  have := U_pos i
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast U_mono ij) (by positivity))

lemma taper_pos (gp : 1 ≤ G) (r : ℕ) : 0 < taper G r := by
  have := U_pos r
  unfold taper
  positivity

lemma taper_le_one (gp : 1 ≤ G) (r : ℕ) : taper G r ≤ 1 := by
  have e : (1:ℝ) ≤ (G:ℝ)*U r := by exact_mod_cast Nat.mul_pos gp (U_pos r)
  exact div_le_self zero_le_one e

lemma taper_allow (G r : ℕ) : taper G r * r = allowance G r := by
  rw [taper,div_mul_eq_mul_div,one_mul,allowance]

end Cross258

end

-- Cut258Peak
section

namespace Cut258

theorem peak {G J R H t : ℕ} (gp : 1 ≤ G) (jp : 1 ≤ J)
    (ug : 32*J+16*G*J ≤ U R) (rp : 2 ≤ R) (large : (16*(2*t+2)+J)*G*U R ≤ R)
    (low : (1/((G:ℝ)*U R)) * R ≤ H)
    (high : (H:ℝ) ≤ (1/((G:ℝ)*U R)) * (R+1) + 2) :
    R ≤ G*U R*H ∧ 4*J*H ≤ R ∧ J ≤ H ∧ 8*(2*t+2) ≤ H := by
  let D := G*U R
  have p := U_pos R
  have dp : 0 < D := Nat.mul_pos gp p
  have dr : 0 < (D:ℝ) := by positivity
  have eq : (G:ℝ)*U R = D := by unfold D; rw [Nat.cast_mul]
  rw [eq,div_mul_eq_mul_div,one_mul,div_le_iff₀ dr,mul_comm] at low
  have lo : R ≤ D*H := by exact_mod_cast low
  rw [eq,div_mul_eq_mul_div,one_mul,← sub_le_iff_le_add,le_div_iff₀ dr] at high
  have hi : D*H ≤ R+1+2*D := by
    have z : (D:ℝ)*H ≤ R+1+2*(D:ℝ) := by linarith only [high]
    exact_mod_cast z
  rw [mul_assoc] at large
  have hs := Nat.le_of_mul_le_mul_right (large.trans (lo.trans_eq (Nat.mul_comm D H))) dp
  have a : D ≤ R := (Nat.le_mul_of_pos_left D (by omega : 0 < 16*(2*t+2)+J)).trans large
  have b : 16*J ≤ D := le_trans (by omega : 16*J ≤ U R) (Nat.le_mul_of_pos_left _ gp)
  have c := Nat.mul_le_mul_right H b
  rw [mul_assoc] at c
  exact ⟨lo,by rw [mul_assoc]; omega,by omega,by omega⟩

end Cut258

end

-- Cut258Near
section

namespace Cut258
open Finset Cross258

private lemma fast_exp {n : ℕ} (hn : 32 ≤ n) : 10000*n^3 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    have q := Nat.pow_le_pow_left (by omega : 8*(n+1) ≤ 9*n) 3
    linarith only [q,ih,Nat.zero_le (n^3)]

private lemma small_factors {R u d G J n : ℕ} (gj : 1 ≤ G) (jp : 1 ≤ J)
    (rp : 2 ≤ R) (ju : 32*J + 16*G*J ≤ u) (bu : 2^(u^512) ≤ R)
    (rd : R ≤ G*u*(J*d)) (hp : 2^n.primeFactors.card ≤ R^50) :
    n.primeFactors.card ≤ Nat.sqrt d := by
  let k := Nat.log 2 R
  have uk : u^512 ≤ k := by
    have t := Nat.log_mono_right (b:=2) bu
    rw [Nat.log_pow (by decide)] at t
    exact t
  have kn : 32 ≤ k := le_trans (by omega : 32 ≤ u)
    ((Nat.le_self_pow (by decide) _).trans uk)
  have hk : n.primeFactors.card ≤ 100*k := by
    have t := hp.trans_lt (Nat.pow_lt_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R) (by decide : 50 ≠ 0))
    rw [← pow_mul] at t
    have e : n.primeFactors.card < (k+1)*50 := by
      by_contra! e
      exact (not_le_of_gt t) (Nat.pow_le_pow_right (by decide) e)
    omega
  have mul : G*u*J ≤ k := by
    rw [mul_right_comm]
    apply (Nat.mul_le_mul_right u (by linarith only [ju,Nat.zero_le (G*J),Nat.zero_le J] : G*J ≤ u)).trans
    rw [← pow_two]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 512)).trans uk
  apply Nat.le_sqrt.mpr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < G*u*J by
    have : 0 < u := by omega
    positivity)
  rw [mul_assoc (G*u) J d]
  calc
    _ ≤ k*((100*k)*(100*k)) := Nat.mul_le_mul mul (Nat.mul_le_mul hk hk)
    _ = 10000*k^3 := by ring
    _ ≤ 2^k := fast_exp kn
    _ ≤ R := Nat.pow_log_le_self 2 (by omega)
    _ ≤ _ := rd

private lemma small_service {R u d G J z : ℕ}
    (ju : 32*J + 16*G*J ≤ u) (up : 0 < u) (jp : 1 ≤ J)
    (rd : R ≤ G*u*(J*d)) (hz : u^3*z ≤ 8*R) :
    (z:ℝ) ≤ 1 / (2*(J:ℝ))*d := by
  have c : 16*G*J ≤ u := by omega
  have q : (16*G*J)*J ≤ u*u := Nat.mul_le_mul c (by omega)
  have w : z*(2*J) ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < u^3 by positivity)
    calc
      _ = (u^3*z)*(2*J) := by ring
      _ ≤ (8*(G*u*(J*d)))*(2*J) :=
        Nat.mul_le_mul_right _ (hz.trans (Nat.mul_le_mul_left _ rd))
      _ = (16*G*J*J)*(u*d) := by ring
      _ ≤ (u*u)*(u*d) := Nat.mul_le_mul_right _ q
      _ = _ := by ring
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast w

theorem small_at {a : ℕ → ℕ} {G J R H t : ℕ} (gj : 1 ≤ G) (jp : 1 ≤ J)
    (rp : 2 ≤ R) (ju : 32*J + 16*G*J ≤ U R)
    (rh : R ≤ G*U R*H) (hs : H ≤ R)
    (srv : UniformServe a t R (U R))
    (light : ∀ n : ℕ, 2*(t-8*R) ≤ n → n ≤ 2*(t+8*R) → 2^n.primeFactors.card ≤ R^50) :
    NearControl a (t-R) H R J := by
  intro d hd h
  have rd := rh.trans (Nat.mul_le_mul_left _ h)
  constructor
  · intro i hi j
    obtain ⟨y,hy⟩ := srv i d (by omega) (by omega)
    exact ⟨y,small_service ju (U_pos _) jp rd hy⟩
  · intro n hn
    obtain ⟨l,m,_⟩ := mem_oddSet.mp hn
    exact small_factors gj jp rp ju (U_band rp).1 rd (light n (by omega) (by omega))

end Cut258

end

-- PeakBuild258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

open Cut258 Sieve258 Filter
variable {N L H K G R u i d y v : ℕ} {C : ℝ}

variable {T J : ℕ}

lemma peak_build
    (h : IsA258076 a) (sw : Tail a t) (gp : 1 ≤ G) (g : 16*C ≤ G)
    (kp : 0 < K) (size : 8*(6*C)^2*(2*C+8*(G:ℝ)) ≤ K)
    (ant : ∀ (b : ℕ → ℕ) (t s H R : ℕ),
      IsA258076 b → Tail b t → J ≤ H → 8*(2*t+2) ≤ H → 4*J*H ≤ R →
      2*t+2+R ≤ s → H ≤ lag b s →
      EndControl b t s H R (K+1) → NearControl b s H R J → False)
    (jp : 1 ≤ J) (rp : 2 ≤ R) (rt : R < T) (ug : 32*J+16*G*J ≤ U R)
    (large : (16*(2*t+2)+J)*G*U R ≤ R)
    (sep : ∀ s, R ≤ G*U R*lag a s → 16*R ≤ s)
    (low : taper G R * R ≤ lag a (T-R))
    (high : (lag a (T-R):ℝ) ≤ taper G R * (R+1) + 2)
    (maxi : ∀ u, R < u → u ≤ T → (lag a (T-u):ℝ) < taper G u * u)
    (anchor : ∀ v ≤ T, (remaining a v).card ≤ lag a v + (t+100)*(1+Nat.log 2 (T-v+2)))
    (f : ∀ r, R ≤ r → r ≤ T → FieldAt a t T r G C)
    (light : ∀ n : ℕ, 2*(T-8*R) ≤ n → n ≤ 2*(T+8*R) → 2^n.primeFactors.card ≤ R^50) :
    False := by
  let s := T-R
  let H := lag a s
  obtain ⟨rh,jh,jle,small⟩ := Cut258.peak (H:=H) gp jp ug rp large low high
  have loc := sep s rh
  have wide : H ≤ R := (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*J)).trans jh
  have near (v c : ℕ) (vs : v ≤ T-R) (ul : T ≤ v+c*R) : lag a v ≤ c*H := by
    have z := lag_near (taper_anti G gp) (taper_pos gp R) (by omega) low maxi
      (T-v) c (by omega) (by omega) (by omega)
    rw [show T-(T-v) = v by omega] at z
    exact z
  have top (v : ℕ) (rv : T > v+R) : (lag a v:ℝ) ≤ allowance G (T-v) := by
    have b := maxi (T-v) (by omega) (by omega)
    rw [show T-(T-v) = v by omega,taper_allow] at b
    exact b.le
  have p : Peak a t T R G H C :=
    ⟨f,g,rh,wide,by unfold s at loc;omega,fun v vs ul => near v 4 vs ul,top,anchor⟩
  have bnd (i : ℕ) (si : T-R-R ≤ i) (is' : i ≤ T-R) : lag a i ≤ 2*H :=
    near i 2 is' (by omega)
  apply ant a t s H R h sw jle small jh (by omega) le_rfl
  · exact all_tails p h sw (by omega) kp size bnd
  · exact small_at gp jp rp ug rh wide (peak_field p).serve light

end Cross258

end

-- Bundle258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

variable {N b u : ℕ} {E : ℕ → ℕ} {F : Finset ℕ}

def segment (a E : ℕ → ℕ) (N b p q : ℕ) :=
  Ico (p*b) (q*b) ∩ badBlock a E N b

lemma segment_mem {p q i : ℕ} (_pq : p ≤ q) (qb : q*b ≤ N) (em : Monotone E)
    (hi : i ∈ Ico (p*b) (q*b)) (good : i ∉ segment a E N b p q) :
    blockVal a (i+1) ∈ evenSet (E p/2) (E q/2) := by
  obtain ⟨lo,up⟩ := mem_Ico.mp hi
  have bp : 0 < b := by
    by_contra! h
    have : b = 0 := by omega
    subst b
    simp at up
  have e : E p ≤ E (i/b) := em ((Nat.le_div_iff_mul_le bp).mpr lo)
  have f : E (i/b+1) ≤ E q := em ((Nat.div_lt_iff_lt_mul bp).mpr up)
  have ok : E (i/b) < blockVal a (i+1) ∧ blockVal a (i+1) ≤ E (i/b+1) ∧
      Even (blockVal a (i+1)) := by
    by_contra h
    exact good (mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩⟩)
  obtain ⟨l,u,x,eq⟩ := ok
  exact mem_evenSet.mpr ⟨by omega,by omega,⟨x,eq⟩⟩

lemma segment_bound {p q : ℕ} (h : IsA258076 a) (pq : p ≤ q)
    (qb : q*b ≤ N) (em : Monotone E) :
    q*b + E p/2 ≤ p*b + E q/2 + (segment a E N b p q).card := by
  let W := Ico (p*b) (q*b)
  let S := segment a E N b p q
  let f i := blockVal a (i+1)
  have cov : (W \ S).image f ⊆ evenSet (E p/2) (E q/2) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact segment_mem pq qb em (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  have inj : Function.Injective f := fun _ _ e => Nat.add_right_cancel (block_inj h e)
  have c := card_le_card cov
  rw [card_image_of_injective _ inj,size_evens] at c
  have r := card_le_card_sdiff_add_card (s:=W) (t:=S)
  have u : W.card = q*b-p*b := Nat.card_Ico _ _
  have v := em pq
  change q*b + E p/2 ≤ p*b + E q/2 + S.card
  omega

lemma segment_add (a E : ℕ → ℕ) (N b : ℕ) {p q : ℕ} (pq : p ≤ q) :
    (segment a E N b p (q+1)).card = (segment a E N b p q).card +
      (segment a E N b q (q+1)).card := by
  have g := Nat.mul_le_mul_right b pq
  have e : segment a E N b p (q+1) = segment a E N b p q ∪ segment a E N b q (q+1) := by
    ext x
    simp only [segment,mem_inter,mem_union,mem_Ico,add_mul,one_mul]
    by_cases m : x ∈ badBlock a E N b <;> simp [m]
    omega
  have d : Disjoint (segment a E N b p q) (segment a E N b q (q+1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact ((mem_Ico.mp (mem_inter.mp hx).1).2).not_ge (mem_Ico.mp (mem_inter.mp hy).1).1
  rw [e,card_union_of_disjoint d]

end Cross258

end

-- Tariff258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

variable {N b u : ℕ} {E : ℕ → ℕ} {F : Finset ℕ}


def price (a E : ℕ → ℕ) (N b j : ℕ) :=
  2*(segment a E N b j (j+1)).card + (j*b + E (j+1)/2) - ((j+1)*b + E j/2)

lemma price_sum {p q : ℕ} (h : IsA258076 a) (pq : p ≤ q) (qb : q*b ≤ N)
    (em : Monotone E) :
    (∑ j ∈ Ico p q, price a E N b j) + q*b + E p/2 =
    2*(segment a E N b p q).card + p*b + E q/2 := by
  induction q, pq using Nat.le_induction with
  | base => simp [segment]
  | succ q pq ih =>
    have z := segment_bound h (Nat.le_succ q) qb em
    have w := ih ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans qb)
    rw [sum_Ico_succ_top pq, segment_add _ _ _ _ pq]
    unfold price at *
    simp only [Nat.succ_eq_add_one] at z
    omega

def tariff (a E : ℕ → ℕ) (N b p : ℕ) :=
  ∑ j ∈ range (N/b), if j*b = p then price a E N b j else 0

lemma tariff_total (h : IsA258076 a) (sc : Scale N b u) (em : Monotone E)
    (cap : ∀ j, E j ≤ 2*N) (small : u^4*(badBlock a E N b).card ≤ N) :
    u^4*(∑ p ∈ range N, tariff a E N b p) ≤ 3*N := by
  have le : (∑ p ∈ range N, tariff a E N b p) ≤ ∑ j ∈ range (N/b), price a E N b j := by
    unfold tariff
    rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    simp only [sum_ite_eq]
    split <;> omega
  have s := price_sum h (Nat.zero_le (N/b)) (Nat.div_mul_le_self N b) em
  rw [Nat.div_mul_cancel sc.divide, zero_mul,Nat.Ico_zero_eq_range] at s
  have k : (segment a E N b 0 (N/b)).card ≤ (badBlock a E N b).card :=
    card_le_card inter_subset_right
  have c := cap (N/b)
  have r : (∑ p ∈ range N, tariff a E N b p) ≤ 2*(badBlock a E N b).card := by omega
  have w := Nat.mul_le_mul_left (u^4) r
  linarith only [w,small]

lemma tariff_local {p q s t : ℕ} (pq : p ≤ q) (qb : q*b ≤ N) (bp : 0 < b)
    (l : s ≤ p*b) (k : q*b ≤ t) :
    (∑ j ∈ Ico p q, price a E N b j) ≤ ∑ i ∈ Ico s t, tariff a E N b i := by
  unfold tariff
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset (s:=Ico p q) ?_)
  · apply sum_le_sum
    intro j hj
    obtain ⟨u,v⟩ := mem_Ico.mp hj
    have ss := Nat.mul_le_mul_right b u
    have tt := Nat.mul_lt_mul_of_pos_right v bp
    have mem := mem_Ico.mpr (show s ≤ j*b ∧ j*b < t by omega)
    simp only [sum_ite_eq,if_pos mem]
    exact le_rfl
  · intro j hj
    have v := (mem_Ico.mp hj).2
    exact mem_range.mpr (v.trans_le ((Nat.le_div_iff_mul_le bp).mpr qb))

end Cross258

end

-- Interval258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

variable {N b u : ℕ} {E : ℕ → ℕ} {F : Finset ℕ}


lemma segment_use {p q i d : ℕ} (h : IsA258076 a) (pq : p ≤ q)
    (qb : q*b ≤ N) (em : Monotone E) (l : i ≤ p*b) (k : q*b < i+d) :
    (evenSet (E p/2) (E p/2+d) \ served a i (i+d)).card + q*b ≤
      i+d-i + p*b + ∑ j ∈ Ico p q, price a E N b j := by
  let W := Ico (p*b) (q*b)
  let S := segment a E N b p q
  let T := evenSet (E p/2) (E p/2+d)
  let V := served a i (i+d)
  let U := evenSet (E p/2+d) (E q/2)
  let f z := blockVal a (z+1)
  have inj : Function.Injective f := fun _ _ e => Nat.add_right_cancel (block_inj h e)
  have sub : (W \ S).image f ⊆ (T ∩ V) ∪ U := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨m,g⟩ := mem_sdiff.mp hz
    obtain ⟨a',b',e⟩ := mem_evenSet.mp (segment_mem pq qb em m g)
    have c : f z ∈ V := by
      obtain ⟨rz,zq⟩ := mem_Ico.mp m
      exact mem_image.mpr ⟨z+1,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩
    by_cases y : f z ≤ 2*(E p/2+d)
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨mem_evenSet.mpr ⟨a',y,e⟩,c⟩))
    exact mem_union.mpr (.inr (mem_evenSet.mpr ⟨lt_of_not_ge y,b',e⟩))
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj] at c
  have r := card_le_card_sdiff_add_card (s:=W) (t:=S)
  have y : W.card = q*b-p*b := Nat.card_Ico _ _
  have td : T.card = d := by unfold T; rw [size_evens];omega
  have uu : U.card = E q/2-(E p/2+d) := size_evens _ _
  have z := card_sdiff_add_card_inter T V
  have v := price_sum h pq qb em
  have m := segment_bound h pq qb em
  have o := Nat.mul_le_mul_right b pq
  change (T \ V).card + q*b ≤ _
  unfold S at r c
  omega

lemma local_use (h : IsA258076 a) (sc : Scale N b u) (em : Monotone E)
    {i d : ℕ} (hr : u^8*b ≤ r) (ht : t < N)
    (near : t-8*r ≤ i) (end' : i+d ≤ t)
    (small : u^3 * (∑ p ∈ Ico (t-8*r) t, tariff a E N b p) ≤ r) :
    ∃ y, u^3*(evenSet y (y+d) \ served a i (i+d)).card ≤ 8*r := by
  have ub : u^3*b ≤ r := (Nat.mul_le_mul_right b
    (Nat.pow_le_pow_right (by have := sc.ub;omega : 0 < u) (show 3 ≤ 8 by decide))).trans hr
  by_cases low : d ≤ 2*b
  · refine ⟨0,?_⟩
    have x : (evenSet 0 (0+d) \ served a i (i+d)).card ≤ 2*b :=
      (card_le_card sdiff_subset).trans (by rw [size_evens];omega)
    have y := Nat.mul_le_mul_left (u^3) x
    linarith only [ub,y]
  let p := i/b+1
  let q := (i+d-1)/b
  have pos := sc.bp
  have ip : i < p*b := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have pi : p*b ≤ i+b := by unfold p; rw [add_mul,one_mul];exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have qi : q*b ≤ i+d-1 := Nat.div_mul_le_self _ _
  have iq : i+d-1 < (q+1)*b := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at iq
  have pq : p ≤ q := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have x := segment_use h pq (by omega : q*b ≤ N) em ip.le (by omega : q*b < i+d)
  have z := tariff_local (a:=a) (E:=E) pq (by omega : q*b ≤ N) pos
    (by omega : t-8*r ≤ p*b) (by omega : q*b ≤ t)
  refine ⟨E p/2,?_⟩
  have y := Nat.mul_le_mul_left (u^3) (show
    (evenSet (E p/2) (E p/2+d) \ served a i (i+d)).card ≤
      2*b+∑ p ∈ Ico (t-8*r) t, tariff a E N b p by omega)
  linarith only [ub,y,small]

end Cross258

end

-- Envelope258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


def threshold (a : ℕ → ℕ) (N b u j : ℕ) :=
  ((range (2*N+1)).filter fun v => b ≤ u^6 * (triggers a b j v).card).sup id

lemma threshold_le (a : ℕ → ℕ) (N b u j : ℕ) :
    threshold a N b u j ≤ 2*N :=
  Finset.sup_le fun _ h => Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp h).1)

lemma threshold_ge {N b u v : ℕ} (hv : v ≤ 2*N)
    (h : b ≤ u^6*(triggers a b j v).card) : v ≤ threshold a N b u j :=
  le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)

lemma threshold_hit {N b u : ℕ} (hp : 0 < threshold a N b u j) :
    b ≤ u^6*(triggers a b j (threshold a N b u j)).card := by
  let A := (range (2*N+1)).filter fun v => b ≤ u^6*(triggers a b j v).card
  have e : A.Nonempty := by
    by_contra! h
    have h' : A = ∅ := h
    change 0 < A.sup id at hp
    simp [h'] at hp
  obtain ⟨v,hv,eq⟩ := exists_mem_eq_sup A e id
  change b ≤ u^6*(triggers a b j (A.sup id)).card
  rw [eq]
  exact (mem_filter.mp hv).2

def ceilingSeq (a : ℕ → ℕ) (N b u : ℕ) (F : Finset ℕ) (j : ℕ) :=
  ((range j) \ F).sup (threshold a N b u)

structure Envelope (a E : ℕ → ℕ) (N b u : ℕ) (F : Finset ℕ) : Prop where
  mono : Monotone E
  zero : E 0 = 0
  cap : ∀ j, E j ≤ 2*N
  hit : ∀ j, E j < E (j+1) → j ∉ F ∧ b ≤ u^6*(triggers a b j (E (j+1))).card
  stop : ∀ j, j ∉ F → E (j+1) < 2*N → u^6*(triggers a b j (E (j+1)+1)).card < b

lemma make_envelope (a : ℕ → ℕ) (N b u : ℕ) (F : Finset ℕ) :
    Envelope a (ceilingSeq a N b u F) N b u F := by
  let E := ceilingSeq a N b u F
  let c := threshold a N b u
  have step (j) (hj : j ∉ F) : c j ≤ E (j+1) :=
    le_sup (f:=c) (mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_self j),hj⟩)
  constructor
  · intro i j h
    exact sup_mono (sdiff_subset_sdiff (range_mono h) (Subset.refl F))
  · simp [ceilingSeq]
  · intro j
    exact Finset.sup_le fun x _ => threshold_le _ _ _ _ _
  · intro j lt
    have bnd : E (j+1) ≤ max (E j) (if j ∈ F then 0 else c j) := by
      apply Finset.sup_le
      intro x hx
      obtain ⟨g,nf⟩ := mem_sdiff.mp hx
      rcases (Nat.lt_succ_iff.mp (mem_range.mp g)).eq_or_lt with eq|less
      · subst x
        rw [if_neg nf]
        exact le_max_right _ _
      exact (show c x ≤ E j from le_sup (f:=c)
        (mem_sdiff.mpr ⟨mem_range.mpr less,nf⟩)).trans (le_max_left _ _)
    change E j < E (j+1) at lt
    by_cases bad : j ∈ F
    · rw [if_pos bad] at bnd
      omega
    rw [if_neg bad] at bnd
    have e : E (j+1) = c j := by have := step j bad; omega
    refine ⟨bad,?_⟩
    change b ≤ u^6*(triggers a b j (E (j+1))).card
    rw [e]
    exact threshold_hit (show 0 < c j by omega)
  · intro j good low
    by_contra! h
    have g := (threshold_ge (by omega) h).trans (step j good)
    exact (Nat.lt_irrefl _ g)

end Cross258

end

-- Lates258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


variable {N b u : ℕ} {E : ℕ → ℕ} {F : Finset ℕ}

lemma pile {A : Finset ℕ} {x y : ℕ} (bp : 0 < b)
    (sub : A ⊆ Ioc x y) (xy : x ≤ y)
    (per : ∀ z, ∀ S : Finset ℕ, S ⊆ A → S ⊆ Ioc z (z+b) → u*S.card ≤ b) :
    u*A.card ≤ y-x+b := by
  by_cases last : y ≤ x+b
  · exact (per x A (Subset.refl _) (sub.trans (Ioc_subset_Ioc le_rfl last))).trans
      (Nat.le_add_left _ _)
  let L := A.filter (fun v => v ≤ x+b)
  let R := A.filter (fun v => ¬v ≤ x+b)
  have ls : L ⊆ Ioc x (x+b) := by
    intro v hv
    obtain ⟨m,h⟩ := mem_filter.mp hv
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (sub m)).1,h⟩
  have rs : R ⊆ Ioc (x+b) y := by
    intro v hv
    obtain ⟨m,h⟩ := mem_filter.mp hv
    exact mem_Ioc.mpr ⟨by omega,(mem_Ioc.mp (sub m)).2⟩
  have ll := per x L (filter_subset _ _) ls
  have rr := pile (A:=R) bp rs (by omega)
    (fun z S p => per z S (p.trans (filter_subset _ _)))
  have eq : L.card + R.card = A.card := card_filter_add_card_filter_not _
  rw [← eq,mul_add]
  omega
termination_by y-x
decreasing_by omega

def charged (a E : ℕ → ℕ) (N b j : ℕ) :=
  ((Ioc (2*((j+1)*b)) (2*N+2)).image a).filter fun v => E j < v ∧ v ≤ E (j+1)

lemma each_charge (bp : 0 < b) (env : Envelope a E N b u F)
    (reg : ∀ j < N/b, j ∉ F → Strong a N b u j) (hj : j < N/b) :
    u^30*(charged a E N b j).card ≤ E (j+1)-E j+b := by
  apply pile bp _ (env.mono (Nat.le_succ j))
  · intro z S ss sz
    by_cases hs : S.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hs];simp
    obtain ⟨v,hv⟩ := hs
    obtain ⟨_,gv,hv'⟩ := mem_filter.mp (ss hv)
    obtain ⟨good,high⟩ := env.hit j (gv.trans_le hv')
    apply reg j hj good _ high z S sz
    intro x hx
    obtain ⟨g,_,bound⟩ := mem_filter.mp (ss hx)
    obtain ⟨i,h1,rfl⟩ := mem_image.mp g
    exact ⟨bound,i,(mem_Ioc.mp h1).1,(mem_Ioc.mp h1).2,rfl⟩
  · exact fun x h => mem_Ioc.mpr (mem_filter.mp h).2

end Cross258

end

-- LateSum258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

variable {N b u : ℕ} {E : ℕ → ℕ} {F : Finset ℕ}

lemma sum_charge (bp : 0 < b) (env : Envelope a E N b u F)
    (reg : ∀ j < N/b, j ∉ F → Strong a N b u j) (m : ℕ) (hm : m ≤ N/b) :
    u^30*((range m).biUnion (charged a E N b)).card ≤ E m+m*b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_add_one,biUnion_insert, Nat.succ_mul]
    have x := each_charge bp env reg (show m < N/b from hm)
    have y := ih (by omega)
    apply le_trans (Nat.mul_le_mul_left _ (card_union_le _ _))
    rw [mul_add]
    have := env.mono (Nat.le_succ m)
    simp only [Nat.succ_eq_add_one] at this x ⊢
    omega

lemma locate (env : Envelope a E N b u F) {p i : ℕ} (hp : p ≤ N/b)
    (ip : 2*(p*b) < i) (in' : i ≤ 2*N+2) (il : 0 < a i) (iu : a i ≤ E p) :
    a i ∈ (range p).biUnion (charged a E N b) := by
  induction p with
  | zero => rw [env.zero] at iu; omega
  | succ p ih =>
    rw [range_add_one,biUnion_insert,mem_union]
    by_cases le : a i ≤ E p
    · simp only [Nat.succ_eq_add_one,add_mul,one_mul] at ip
      exact .inr (ih (by omega) (by omega) le)
    exact .inl (mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_Ioc.mpr ⟨ip,in'⟩,rfl⟩,by omega,iu⟩)

lemma late_control (h : IsA258076 a) (sc : Scale N b u) (env : Envelope a E N b u F)
    (reg : ∀ j < N/b, j ∉ F → Strong a N b u j) :
    u^5*(lateLabel a E N b).card ≤ N := by
  classical
  have sub : (lateLabel a E N b).image a ⊆ (range (N/b)).biUnion (charged a E N b) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨ti,p,hp,ip,low⟩ := mem_filter.mp hi
    have u' := show p/b ≤ N/b from Nat.div_le_div_right hp.le
    have l := Nat.div_mul_le_self p b
    have e := mem_range.mp ti
    obtain ⟨j,hj,hc⟩ := mem_biUnion.mp
      (locate env u' (by omega) (by omega) (positive_terms h i) low)
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) u'),hc⟩
  have d := Nat.mul_le_mul_left (u^30) (card_le_card sub)
  rw [card_image_of_injective _ (injective_terms h)] at d
  have y := d.trans (sum_charge sc.bp env reg (N/b) le_rfl)
  have cap := env.cap (N/b)
  have l := Nat.div_mul_le_self N b
  have w : 3*u^5 ≤ u^30 := by
    have g := Nat.pow_le_pow_left sc.ub 25
    rw [show (30:ℕ) = 25+5 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have r := Nat.mul_le_mul_right (lateLabel a E N b).card w
  rw [mul_assoc] at r
  omega

end Cross258

end

-- Density258Pad
section

namespace Density258
open Finset Filter OMA.ThueMorseSupport OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

lemma step_size {J N : ℕ} (hj : 100 ≤ J) (lg : (J:ℝ)^100 ≤ Real.log N) :
    (3 * J^10 * (J^2).factorial)^3 ≤ N := by
  have jp : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have jn : 0 < J := by omega
  have np : 0 < N := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,Real.log_zero] at lg
    exact not_lt_of_ge lg (by positivity)
  have bd : 3 * J^10 * (J^2).factorial ≤ J^(11+2*J^2) := by
    rw [pow_add, pow_mul, show J^11 = J * J^10 by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.factorial_le_pow _)
  refine (Nat.pow_le_pow_left bd 3).trans ?_
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_pow,Real.log_pow]
  push_cast
  apply le_trans _ lg
  calc
    _ ≤ 3 * ((11 + 2 * (J:ℝ)^2) * J) := by
      have hv : Real.log (J:ℝ) ≤ (J:ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (J:ℝ))]
      gcongr
    _ ≤ (J:ℝ)^4 := by
      have h0 : (100:ℝ) ≤ J := by exact_mod_cast hj
      have h1 := mul_le_mul_of_nonneg_right h0 (pow_nonneg (Nat.cast_nonneg (α := ℝ) J) 3)
      have h2 : (J:ℝ) ≤ (J:ℝ)^3 := le_self_pow₀ jp (by decide)
      linarith
    _ ≤ _ := pow_le_pow_right₀ jp (by decide)

lemma padded {N M : ℕ} (hm : 0 < M) (hb : M^3 ≤ N) :
    ∃ T : ℕ, M^2 ≤ T ∧ N ≤ M*T ∧ M*T ≤ N+M := by
  refine ⟨N / M + 1,?_,?_,?_⟩
  · apply Nat.le.step
    apply (Nat.le_div_iff_mul_le hm).mpr
    rwa [← pow_succ]
  · rw [Nat.mul_succ]
    have := Nat.mod_add_div N M
    have := Nat.mod_lt N hm
    omega
  · rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le N M) _

lemma restrict {a : ℕ → ℕ} (h : IsA258076 a) {N n : ℕ} (hn : N ≤ n) :
    ((range N).filter fun i => N < a i).card ≤
      ((range n).filter fun i => n < a i).card + (n-N) := by
  let s := (range N).filter fun i => N < a i
  let t := (range n).filter fun i => n < a i
  have sub : s ⊆ t ∪ (s.filter fun i => a i ≤ n) := by
    intro i hi
    by_cases ha : a i ≤ n
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,ha⟩)
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hi).1).trans_le hn),lt_of_not_ge ha⟩)
  apply (card_le_card sub).trans
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  rw [← Nat.card_Ioc]
  apply card_le_card_of_injOn a _ (injective_terms h).injOn
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  exact mem_Ioc.mpr ⟨(mem_filter.mp hi).2,hn⟩

end Density258

end

-- Density258Shift
section

namespace Density258
open Finset

lemma countStep {s q h : ℕ} (A : ℕ) (hq : 0 < q) :
    ((range s).filter fun k => q ∣ (A + k)*h+1).card ≤ s / q + 1 := by
  have div {k l : ℕ} (hk : q ∣ (A+k)*h+1) (hl : q ∣ (A+l)*h+1)
      (le : k < l) : k / q < l / q := by
    have co : q.Coprime h := by
      apply Nat.Coprime.of_dvd_left hk
      apply Nat.coprime_of_dvd
      intro p hp pu ph
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right ph (A+k))).mp pu)
    have dv : q ∣ (l-k)*h := by
      rw [Nat.sub_mul, show l*h-k*h = (A+l)*h+1-((A+k)*h+1) by
        rw [add_mul, add_mul]; omega]
      exact Nat.dvd_sub hl hk
    have lp := Nat.le_of_dvd (by omega : 0 < l-k) (co.dvd_of_dvd_mul_right dv)
    have h0 := Nat.div_le_div_right (show k+q ≤ l by omega) (c := q)
    rw [Nat.add_div_right _ hq] at h0
    exact h0
  rw [← card_range (s/q+1)]
  apply card_le_card_of_injOn (fun k => k / q)
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hk).1).le))
  intro k hk l hl eq
  rcases lt_trichotomy k l with h|h|h
  · exact ((div (mem_filter.mp hk).2 (mem_filter.mp hl).2 h).ne eq).elim
  · exact h
  · exact ((div (mem_filter.mp hl).2 (mem_filter.mp hk).2 h).ne eq.symm).elim

lemma chooseStep {s R n : ℕ} (A h : ℕ) (hr : 0 < R) (hs : 0 < s)
    (size : R*n ≤ s^2) :
    ∃ k < s, (∑ q ∈ (Ioc R n).filter (· ∣ (A+k)*h+1), 1 / (q:ℝ)) ≤ 3 / R := by
  have hp : 0 < (s:ℝ) := by positivity
  have hp' : 0 < (R:ℝ) := by positivity
  simp_rw [← mem_range]
  refine exists_le_of_sum_le (s := range s) (g := fun _ => (3:ℝ)/R)
    (nonempty_range_iff.mpr hs.ne') ?_
  simp_rw [sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ Ioc R n, (2*s * (1 / (q:ℝ)^2) + 1 / s) := by
      apply sum_le_sum
      intro q hq
      have hq' := hr.trans (mem_Ioc.mp hq).1
      have hq'' : 0 < (q:ℝ) := by positivity
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have bd := countStep (s := s) (h := h) A hq'
      have bd' := Nat.mul_le_mul_right q bd
      rw [add_mul, one_mul] at bd'
      have bd'' : (((range s).filter fun k => q ∣ (A+k)*h+1).card:ℝ)*q ≤ (s:ℝ)+q := by
        exact_mod_cast bd'.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right bd'' hp.le, sq_nonneg ((q:ℝ)-s)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_const,
        card_range, nsmul_eq_mul]
      have st := Hall258.tail_sum R n hr
      have co : ((Ioc R n).card:ℝ) ≤ n := by
        rw [Nat.card_Ioc]
        exact_mod_cast Nat.sub_le n R
      have siz : (R:ℝ)*n ≤ (s:ℝ)^2 := by exact_mod_cast size
      have sp : ((Ioc R n).card:ℝ)*(1/s) ≤ (s:ℝ)/R := by
        field_simp
        nlinarith
      exact (add_le_add (mul_le_mul_of_nonneg_left st (by positivity : (0:ℝ) ≤ 2*s)) sp).trans (by apply le_of_eq; ring)

lemma shift {s R n X : ℕ} (A : ℕ) (hr : 0 < R) (hs : 0 < s)
    (size : R*n ≤ s^2) (hn : n = R*X) (hd : (A+s)*R.factorial ≤ n) :
    ∃ p : ℕ, A*R.factorial < p ∧ p ≤ (A+s)*R.factorial ∧
      ((Ioc 0 (3*n)).filter fun b => ¬ p.Coprime b).card ≤ 9*X := by
  obtain ⟨k,hk,hb⟩ := chooseStep A R.factorial hr hs size
  let p := (A+k)*R.factorial+1
  have hl : A*R.factorial < p := Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))
  have hu : p ≤ (A+s)*R.factorial := Nat.mul_lt_mul_of_pos_right (by omega)
    (Nat.factorial_pos _)
  refine ⟨p,hl,hu,?_⟩
  let Q := (Ioc R n).filter (· ∣ p)
  let B := (Ioc 0 (3*n)).filter fun b => ¬ p.Coprime b
  have sub : B ⊆ Q.biUnion (fun q => (Ioc 0 (3*n)).filter (q ∣ ·)) := by
    intro b h
    obtain ⟨h,bad⟩ := mem_filter.mp h
    obtain ⟨q,hq,hqp,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have qr : R < q := by
      by_contra! le
      exact hq.not_dvd_one ((Nat.dvd_add_right
        (dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos le) (A+k))).mp hqp)
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨qr,(Nat.le_of_dvd (show 0 < p by omega) hqp).trans (hu.trans hd)⟩,hqp⟩,
        mem_filter.mpr ⟨h,hqb⟩⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  calc
    (B.card:ℝ) ≤ ∑ q ∈ Q, (((Ioc 0 (3*n)).filter (q ∣ ·)).card:ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ q ∈ Q, (3*n)*(1/(q:ℝ)) := by
      apply sum_le_sum
      intro q hq
      have pos := hr.trans (mem_Ioc.mp (mem_filter.mp hq).1).1
      have : 0 < (q:ℝ) := by positivity
      rw [Nat.Ioc_filter_dvd_card_eq_div, ← mul_div_assoc, mul_one, le_div_iff₀ this]
      exact_mod_cast Nat.div_mul_le_self (3*n) q
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 3*n)).trans
      rw [hn]
      push_cast
      have : 0 < (R:ℝ) := by positivity
      field_simp
      linarith

end Density258

end

-- Density258Pack
section

namespace Density258
open Finset Filter OMA.ThueMorseSupport OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1
variable {a : ℕ → ℕ}

-- Adapted from HoganV, R1.H1. Average over shifts with few conflicting labels.
lemma window (a F : ℕ → ℕ) {J V X N s : ℕ}
    (hj : 0 < J) (hs : 0 < s) (hx : X = 3 * J * V) (hn : N = J * X)
    (hv : V = s * J.factorial) (size : J*N ≤ s^2) :
    ∃ p : ℕ, V ≤ p ∧ p ≤ X ∧
      ((Ioc 0 (3*N)).filter fun b => ¬ p.Coprime b).card ≤ 9*X ∧
      ((range N).filter fun i => F i+p < a i ∧ a i ≤ F i+p+V).card ≤ X := by
  let A := fun j : ℕ => (2*j+1)*V
  have mono : Monotone A := fun i j h => Nat.mul_le_mul_right V (by omega)
  let W := fun j => (range N).filter fun i => F i + A j < a i ∧ a i ≤ F i + A (j+1)
  have dis (j k : ℕ) (hjk : j < k) : Disjoint (W j) (W k) := by
    apply disjoint_left.mpr
    intro i hi hk
    have := (mem_filter.mp hi).2.2
    have := (mem_filter.mp hk).2.1
    have hle := mono (show j+1 ≤ k by omega)
    omega
  have pair : (range J : Set ℕ).PairwiseDisjoint W := by
    intro j _ k _ ne
    exact (lt_or_gt_of_ne ne).elim (dis j k) (fun h => (dis k j h).symm)
  have sum : (∑ j ∈ range J, (W j).card) ≤ ∑ _j ∈ range J, X := by
    rw [← card_biUnion pair, sum_const, card_range, smul_eq_mul, ← hn, ← card_range N]
    apply card_le_card
    intro i hi
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp h).1
  obtain ⟨j,hj',small⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hj.ne') sum
  have low : V ≤ A j := by simpa [A] using mono (Nat.zero_le j)
  have j' := mem_range.mp hj'
  have high : A (j+1) ≤ X := by rw [hx]; exact Nat.mul_le_mul_right V (by omega)
  have step : A (j+1) = A j + V + V := by dsimp [A]; ring
  have eq : (2*j+1)*s*J.factorial = A j := by dsimp [A]; rw [hv, mul_assoc]
  have eq' : ((2*j+1)*s+s)*J.factorial = A j+V := by rw [add_mul,eq,← hv]
  have xn : X ≤ N := by rw [hn]; exact Nat.le_mul_of_pos_left _ hj
  obtain ⟨p,hpl,hpu,hp⟩ := shift ((2*j+1)*s) hj hs size hn (by omega)
  refine ⟨p,by omega,by omega,hp,le_trans (card_le_card ?_) small⟩
  intro i hi
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,by omega,by omega⟩

lemma pack (h : IsA258076 a) {N p V : ℕ} (hp : 0 < p)
    {F : ℕ → ℕ} (mono : Monotone F) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < N ∧ (F i+p < a i → 2 ≤ i ∧
      thueMorse (i-1) ≠ thueMorse i ∧ F i < a (i-1) ∧ a (i-1) ≤ F i+V ∧
      p.Coprime (a (i-1)) ∧ F i+p+V < a i)) :
    s.card ≤ F N+p+V := by
  let f := fun i => if F i+p < a i then a (i-1)+p else a i
  have apart (i : ℕ) (hi : i ∈ s) (jump : F i+p < a i) (j : ℕ)
      (normal : ¬ F j+p < a j) : a (i-1)+p ≠ a j := by
    obtain ⟨ii,ch,lo,up,nd,gap⟩ := (hs i hi).2 jump
    intro eq
    have ij : i < j := by
      by_contra! le
      have := mono le
      omega
    have unused (k : ℕ) (hk : k < i) : a k ≠ a (i-1)+p := by
      rw [eq]
      exact earlier_ne h (by omega)
    exact ch ((blocked h ii (by omega) unused (by omega)).mp
      (Nat.coprime_self_add_left.mpr nd))
  have count : s.card ≤ (Icc 1 (F N+p+V)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have mi := mono (hs i hi).1.le
      have := positive_terms h i
      apply mem_Icc.mpr
      dsimp [f]
      split
      · next e =>
          have := (hs i hi).2 e
          omega
      · omega
    · intro i hi j hj e
      dsimp only [f] at e
      split at e <;> split at e
      · next x y =>
          have := ((hs i hi).2 x).1
          have := ((hs j hj).2 y).1
          have z := injective_terms h (Nat.add_right_cancel e)
          omega
      · next x y => exact (apart i hi x j y e).elim
      · next x y => exact (apart j hj y i x e.symm).elim
      · exact injective_terms h e
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using count

set_option maxHeartbeats 800000 in
lemma pack_bound (h : IsA258076 a) {J D X V K N s : ℕ}
    (hj : 0 < J) (hk : 0 < K) (kv : K ≤ V) (vx : V ≤ X)
    (hs : 0 < s) (hx : X = 3 * J * V) (hn : N = J * X)
    (vs : V = s * J.factorial) (size : J*N ≤ s^2)
    (room : 17*K*(D+2) ≤ V) (x5 : 5 ≤ X)
    {F : ℕ → ℕ} (mono : Monotone F) (hf : ∀ i, F i ≤ i+K ∧ V ∣ F i ∧
      (Icc 1 (F i) \ (range i).image a).card < K ∧
      K ≤ (Icc 1 (F i+V) \ (range i).image a).card)
    (bad : ((range N).filter fun i => 5 ≤ i ∧ F i+V < a i ∧
      ¬ (thueMorse (i-1) ≠ thueMorse i ∧ F i < a (i-1) ∧ a (i-1) ≤ F i+V)).card ≤
      17*K*(D+2)) :
    ((range N).filter fun i => N < a i).card ≤ 15*X := by
  have hv : 0 < V := by omega
  obtain ⟨p,vp,px,hp,mid⟩ := window a F hj hs hx hn vs size
  let E := (range N).filter fun i => 5 ≤ i ∧ F i+V < a i ∧
    ¬ (thueMorse (i-1) ≠ thueMorse i ∧ F i < a (i-1) ∧ a (i-1) ≤ F i+V)
  let W := (range N).filter fun i => F i+p < a i ∧ a i ≤ F i+p+V
  let M := (range N).filter fun i => 2 ≤ i ∧ ¬ p.Coprime (a (i-1)) ∧ a (i-1) ≤ N+V+V
  let Z := (range 5 ∪ E) ∪ (W ∪ M)
  have z : Z.card ≤ 12*X := by
    have e : E.card ≤ V := bad.trans room
    have w : W.card ≤ X := mid
    have m : M.card ≤ 9*X := by
      refine (card_le_card_of_injOn (fun i => a (i-1)) ?_ ?_).trans hp
      · intro i hi
        obtain ⟨_,_,c,e⟩ := mem_filter.mp hi
        have xn : X ≤ N := by rw [hn]; exact Nat.le_mul_of_pos_left _ hj
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨positive_terms h _,by dsimp; omega⟩,c⟩
      intro i hi j hj eq
      have := (mem_filter.mp hi).2.1
      have := (mem_filter.mp hj).2.1
      have z : i-1 = j-1 := injective_terms h eq
      omega
    have l := card_union_le (range 5) E
    rw [card_range] at l
    have r := card_union_le W M
    exact (card_union_le _ _).trans (by omega)
  have pack : (range N \ Z).card ≤ F N+p+V := by
    apply pack h (hv.trans_le vp) mono
    intro i hi
    obtain ⟨ri,good⟩ := mem_sdiff.mp hi
    have lt := mem_range.mp ri
    simp only [Z,mem_union,not_or,mem_range] at good
    refine ⟨lt,fun jump => ?_⟩
    have ok : thueMorse (i-1) ≠ thueMorse i ∧ F i < a (i-1) ∧ a (i-1) ≤ F i+V := by
      by_contra fail
      exact good.1.2 (mem_filter.mpr ⟨ri,by omega,by omega,fail⟩)
    refine ⟨by omega,ok.1,ok.2.1,ok.2.2,of_not_not fun div => ?_,lt_of_not_ge fun le => ?_⟩
    · have := (hf i).1
      exact good.2.2 (mem_filter.mpr ⟨ri,by omega,div,by omega⟩)
    · exact good.2.1 (mem_filter.mpr ⟨ri,jump,le⟩)
  have count := card_le_card_sdiff_add_card (s := range N) (t := Z)
  rw [card_range] at count
  exact (overshoots h (hf N).2.2.1 (show N ≤ F N+14*X by omega)).trans (by omega)
end Density258

end

-- Sieve258Weights
section

namespace Sieve258
open Finset

noncomputable def kernel (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ S, ((p:ℝ)⁻¹ - indicator p n)

noncomputable def beta (I : Finset ℕ) (p : ℕ) : ℝ := if p ∈ I then 1 - 2*(p:ℝ)⁻¹ else -1
noncomputable def alpha (I : Finset ℕ) (p : ℕ) : ℝ := if p ∈ I then ((p:ℝ)⁻¹)^2 else (p:ℝ)⁻¹

lemma kernel_extend {S D : Finset ℕ} (h : S ⊆ D) (n : ℕ) :
    kernel S n = ∏ p ∈ D, if p ∈ S then (p:ℝ)⁻¹ - indicator p n else 1 := by
  rw [← prod_filter]
  have he : D.filter (· ∈ S) = S := by
    ext p
    exact mem_filter.trans ⟨And.right, fun hs => ⟨h hs,hs⟩⟩
  rw [he, kernel]

lemma kernel_pair (S R : Finset ℕ) (n : ℕ) :
    kernel S n * kernel R n =
    ∏ p ∈ S ∪ R, (beta (S ∩ R) p * indicator p n + alpha (S ∩ R) p) := by
  rw [kernel_extend (show S ⊆ S ∪ R from subset_union_left) n,
    kernel_extend (show R ⊆ S ∪ R from subset_union_right) n, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases hs : p ∈ S
  · by_cases hr : p ∈ R
    · by_cases hd : p ∣ n <;> simp [beta, alpha, indicator, hs, hr, hd] <;> ring
    · simp [hs, hr, beta, alpha]; ring
  · have hr := (mem_union.mp hp).resolve_left hs
    simp [hs, hr, beta, alpha]; ring

lemma inv_small {p : ℕ} (hp : p.Prime) : (p:ℝ)⁻¹ ≤ 1/2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h

lemma pair_main (S R : Finset ℕ) (hp : ∀ p ∈ S ∪ R, Nat.Prime p) :
    (∏ p ∈ S ∪ R, (beta (S ∩ R) p * (p:ℝ)⁻¹ + alpha (S ∩ R) p)) ≤
    if R = S then (mass S:ℝ)⁻¹ else 0 := by
  by_cases he : R = S
  · subst R
    simp only [Finset.union_idempotent, Finset.inter_self, if_true] at *
    rw [mass, Nat.cast_prod, ← prod_inv_distrib]
    have hx (p : ℕ) (h : p ∈ S) : 0 ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ 1/2 :=
      ⟨by positivity, inv_small (hp p h)⟩
    apply prod_le_prod
    · intro p h
      simp only [beta, alpha, if_pos h]
      nlinarith [(hx p h).1,(hx p h).2]
    · intro p h
      simp only [beta, alpha, if_pos h]
      nlinarith [sq_nonneg ((p:ℝ)⁻¹)]
  · rw [if_neg he]
    have hex : ∃ p ∈ S ∪ R, p ∉ S ∩ R := by
      by_contra! h
      apply he
      exact Subset.antisymm (fun p hp => (mem_inter.mp (h p (mem_union.mpr (.inr hp)))).1)
        (fun p hp => (mem_inter.mp (h p (mem_union.mpr (.inl hp)))).2)
    obtain ⟨p, hp, h⟩ := hex
    exact le_of_eq (prod_eq_zero hp (by simp [h, beta, alpha]))

lemma pair_error (S R : Finset ℕ) (hp : ∀ p ∈ S ∪ R, Nat.Prime p) :
    (∏ p ∈ S ∪ R, (|beta (S ∩ R) p| + |alpha (S ∩ R) p|)) ≤
    (mass S:ℝ) * mass R := by
  have h₁ : mass (S ∪ R) ≤ mass S * mass R := by
    unfold mass
    rw [← prod_union_inter]
    exact Nat.le_mul_of_pos_right _ (mass_pos (fun p h => hp p (mem_union.mpr (.inl (mem_inter.mp h).1))))
  apply le_trans _ (show (mass (S ∪ R):ℝ) ≤ (mass S:ℝ) * mass R by exact_mod_cast h₁)
  rw [mass, Nat.cast_prod]
  apply prod_le_prod (by intros; positivity)
  intro p h
  have hsmall := inv_small (hp p h)
  have hbig : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
  have hpos : 0 ≤ (p:ℝ)⁻¹ := by positivity
  by_cases hm : p ∈ S ∩ R
  · simp only [beta, alpha, if_pos hm, abs_of_nonneg (show 0 ≤ 1-2*(p:ℝ)⁻¹ by linarith),
      abs_of_nonneg (sq_nonneg ((p:ℝ)⁻¹))]
    nlinarith
  · simp only [beta, alpha, if_neg hm, abs_neg, abs_one, abs_of_nonneg hpos]
    linarith

lemma orthog (x H T : ℕ) (S R : Finset ℕ) (hp : ∀ p ∈ S ∪ R, Nat.Prime p)
    (hS : mass S ≤ T) (hR : mass R ≤ T) :
    (∑ n ∈ Ioc x (x+H), kernel S n * kernel R n) ≤
    H * (if R = S then (mass S:ℝ)⁻¹ else 0) + (T:ℝ)^2 := by
  simp_rw [kernel_pair]
  apply (block_bound x H _ hp _ _).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (pair_main _ _ hp) (by positivity))
    ((pair_error _ _ hp).trans (by rw [sq]; gcongr))

end Sieve258

end

-- Sieve258
section

namespace Sieve258
open Finset

lemma moment (x H T : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ n ∈ Ioc x (x+H), (∑ S ∈ family P T, kernel S n)^2) ≤
      H * level P T + (T:ℝ)^4 := by
  let F := family P T
  have hsize : (F.card:ℝ) ≤ T := by exact_mod_cast family_size P T hP
  calc
    _ = ∑ S ∈ F, ∑ R ∈ F, ∑ n ∈ Ioc x (x+H), kernel S n * kernel R n := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ S ∈ F, ∑ R ∈ F, (H * (if R = S then (mass S:ℝ)⁻¹ else 0) + (T:ℝ)^2) := by
      refine sum_le_sum fun S hs => sum_le_sum fun R hr => orthog x H T S R ?_
        (mem_family.mp hs).2 (mem_family.mp hr).2
      exact fun p hp => hP p (union_subset (mem_family.mp hs).1 (mem_family.mp hr).1 hp)
    _ = H * level P T + (F.card:ℝ) * (F.card * (T:ℝ)^2) := by
      rw [level, mul_sum]
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      congr 1
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro S h
      simp [h]
    _ ≤ _ := by
      rw [show (T:ℝ)^4 = T * (T * (T:ℝ)^2) by ring]
      gcongr

lemma avoided (n : ℕ) {P : Finset ℕ} (T : ℕ) (hn : ∀ p ∈ P, ¬ p ∣ n) :
    (∑ S ∈ family P T, kernel S n) = level P T := by
  refine sum_congr rfl fun S hs => ?_
  rw [kernel, mass, Nat.cast_prod, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  simp [indicator, hn p ((mem_family.mp hs).1 hp)]

lemma single (x H T : ℕ) (ht : 1 ≤ T) (htH : T^4 ≤ H)
    (A P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (ha : A ⊆ Ioc x (x+H)) (hp : ∀ n ∈ A, ∀ p ∈ P, ¬ p ∣ n) :
    (A.card:ℝ) * level P T ≤ 2*H := by
  have h₁ := level_lb P ht
  apply le_of_mul_le_mul_right _ (show 0 < level P T by linarith)
  calc
    _ = ∑ n ∈ A, (∑ S ∈ family P T, kernel S n)^2 := by
      rw [mul_assoc, ← sq, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun n hn => by rw [avoided n T (hp n hn)]
    _ ≤ ∑ n ∈ Ioc x (x+H), (∑ S ∈ family P T, kernel S n)^2 :=
      sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => sq_nonneg _
    _ ≤ _ := (moment x H T P hP).trans (by
      have : (T:ℝ)^4 ≤ H := by exact_mod_cast htH
      nlinarith [Nat.cast_nonneg (α := ℝ) H])

lemma root_four {n : ℕ} (hn : 1 ≤ n) :
    ∃ T : ℕ, 1 ≤ T ∧ T^4 ≤ n ∧ n < (T+1)^4 := by
  let P := fun i : ℕ => i^4 ≤ n
  let T := Nat.findGreatest P n
  have h : P 1 := by simpa [P]
  refine ⟨T, Nat.le_findGreatest hn h, Nat.findGreatest_spec hn h, ?_⟩
  by_contra! hT
  have he : T+1 ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hT
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self T) he hT

theorem cross : ∃ C : ℝ, 0 < C ∧ ∀ x y H W : ℕ, 1 ≤ H → 1 ≤ W →
    ∀ A B : Finset ℕ, A ⊆ Ioc x (x+H) → B ⊆ Ioc y (y+W) →
    (∀ a ∈ A, ∀ b ∈ B, Nat.Coprime a b) →
    (A.card:ℝ)*B.card*Real.log (min H W:ℕ) ≤ C*H*W := by
  refine ⟨32, by norm_num, ?_⟩
  intro x y H W hH hW A B ha hb hc
  have hm := le_min hH hW
  obtain ⟨T,ht,hlo,hhi⟩ := root_four hm
  let U := (Icc 1 T).filter Nat.Prime
  let P := U.filter (fun p => ∀ a ∈ A, ¬ p ∣ a)
  let Q := U \ P
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  have hq : ∀ p ∈ Q, Nat.Prime p := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have hcov : ∀ p ≤ T, Nat.Prime p → p ∈ P ∪ Q := by
    intro p hpt prime
    have hu : p ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.one_lt.le, hpt⟩, prime⟩
    by_cases h : p ∈ P
    · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hu,h⟩))
  have hA := single x H T ht (le_min_iff.mp hlo).1 A P hp ha
    (fun a had p hpd => (mem_filter.mp hpd).2 a had)
  have hB : (B.card:ℝ) * level Q T ≤ 2*W := by
    apply single y W T ht (le_min_iff.mp hlo).2 B Q hq hb
    intro b hbb p hpp hpb
    refine (mem_sdiff.mp hpp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hpp).1, ?_⟩)
    intro a haa hpa
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hq p hpp,hpa,hpb⟩) (hc a haa b hbb)
  have hlog : Real.log (min H W:ℕ) ≤ 4 * (2 * (level P T * level Q T)) := by
    calc
      _ ≤ Real.log ((↑(T+1):ℝ)^4) := by
        apply Real.log_le_log
        · exact_mod_cast (show 0 < min H W from hm)
        · exact_mod_cast hhi.le
      _ = 4 * Real.log ↑(T+1) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (level_pair T P Q hcov) (by norm_num)
  calc
    _ ≤ A.card * B.card * (4 * (2 * (level P T * level Q T))) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 8 * ((A.card:ℝ) * level P T) * (B.card * level Q T) := by ring
    _ ≤ 8 * (2*(H:ℝ)) * (2*W) := by
      have hpos := level_lb Q ht
      have hpos' := level_lb P ht
      gcongr
    _ = _ := by ring

end Sieve258

end

-- Density258Skew
section

namespace Density258
open Finset Filter OMA.ThueMorseSupport

-- Finite-threshold form of HoganV, R1.H1, skew_sparse.
lemma skew {C n : ℕ} (hn : (2^4)^(2^4)*C^2 ≤ n) :
    ∀ (s : Finset ℕ) (f g : ℕ → ℕ),
      (∀ i ∈ s, 0 < f i ∧ f i ≤ C*n ∧ 0 < g i ∧ g i ≤ C*n ∧ (f i).Coprime (g i)) →
      (∀ i ∈ s, ∀ j ∈ s, i < j → ¬ (f i).Coprime (g j)) → s.card ≤ n := by
  let D := (2^4)^(2^4)*C^2
  intro s f g bound skew
  let U := Icc 1 (C*n)
  let A := fun i => (f i).primeFactors
  let B := fun i => (g i).primeFactors
  let W := fun i => U \ (A i ∪ B i)
  let colors := fun i => (W i).powerset.image (fun z => A i ∪ z)
  have sub {x : ℕ} (hx : 0 < x) (xu : x ≤ C*n) : x.primeFactors ⊆ U := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
      (Nat.le_of_dvd hx (Nat.dvd_of_mem_primeFactors hp)).trans xu⟩
  have fits (i : ℕ) (hi : i ∈ s) : A i ∪ B i ⊆ U := by
    obtain ⟨fp,fl,gp,gl,_⟩ := bound i hi
    exact union_subset (sub fp fl) (sub gp gl)
  have extends' (i : ℕ) (hi : i ∈ s) {z : Finset ℕ} (hz : z ∈ colors i) :
      A i ⊆ z ∧ Disjoint (B i) z ∧ z ⊆ U := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    have inc := mem_powerset.mp hw
    refine ⟨subset_union_left,disjoint_left.mpr ?_,union_subset
      (subset_union_left.trans (fits i hi)) (inc.trans sdiff_subset)⟩
    intro p pb h
    rcases mem_union.mp h with pa|pw
    · have co := (bound i hi).2.2.2.2
      exact (Nat.prime_of_mem_primeFactors pa).not_dvd_one (co ▸
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors pa) (Nat.dvd_of_mem_primeFactors pb))
    · exact (mem_sdiff.mp (inc pw)).2 (mem_union_right _ pb)
  have dis (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (ij : i < j) :
      Disjoint (colors i) (colors j) := by
    apply disjoint_left.mpr
    intro z zi zj
    apply skew i hi j hj ij
    apply Nat.coprime_of_dvd
    intro p hp pf pg
    exact disjoint_left.mp (extends' j hj zj).2.1
      (Nat.mem_primeFactors.mpr ⟨hp,pg,(bound j hj).2.2.1.ne'⟩)
      ((extends' i hi zi).1 (Nat.mem_primeFactors.mpr ⟨hp,pf,(bound i hi).1.ne'⟩))
  have pair : (s : Set ℕ).PairwiseDisjoint colors := by
    intro i hi j hj ne
    exact (lt_or_gt_of_ne ne).elim (dis i hi j hj) (fun h => (dis j hj i hi h).symm)
  have size (i : ℕ) (hi : i ∈ s) : 2^U.card ≤ (colors i).card * n := by
    obtain ⟨fp,fl,gp,gl,_⟩ := bound i hi
    have small : 2^(A i ∪ B i).card ≤ n := by
      apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
      have bd := floor_error_pow_le (Nat.mul_pos fp gp) 4
      rw [Nat.primeFactors_mul fp.ne' gp.ne'] at bd
      refine bd.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul fl gl)).trans ?_)
      calc
        _ = D*n^2 := by dsimp [D]; ring
        _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (hn.trans (by nlinarith))
        _ = n^4 := by ring
    have inj : Set.InjOn (fun z => A i ∪ z) (W i).powerset := by
      have back (z : Finset ℕ) (hz : z ∈ (W i).powerset) : (A i ∪ z) \ A i = z := by
        apply union_sdiff_cancel_left
        exact disjoint_left.mpr (fun p pa pz =>
          (mem_sdiff.mp (mem_powerset.mp hz pz)).2 (mem_union_left _ pa))
      intro x hx y hy e
      exact (back x hx).symm.trans ((congrArg (· \ A i) e).trans (back y hy))
    have eq := card_sdiff_add_card_eq_card (fits i hi)
    dsimp only [colors]
    rw [card_image_of_injOn inj,card_powerset,← eq,pow_add]
    exact Nat.mul_le_mul_left _ small
  have inc : s.biUnion colors ⊆ U.powerset := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    exact mem_powerset.mpr (extends' i hi hz).2.2
  have ct := card_le_card inc
  rw [card_biUnion pair,card_powerset] at ct
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^U.card)
  calc
    2^U.card * s.card = ∑ _i ∈ s, 2^U.card := by simp [mul_comm]
    _ ≤ ∑ i ∈ s, (colors i).card * n := sum_le_sum size
    _ ≤ 2^U.card * n := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ ct

lemma cross : ∃ c : ℝ, 0 < c ∧ ∀ C J K : ℕ, 0 < C → 0 < J → 0 < K →
    c*(3*C)^2 ≤ (J:ℝ) →
    let B : ℕ := (3*C*J^10)*K
    (J:ℝ)^100 ≤ Real.log B →
    ∀ s t : Finset ℕ, s ⊆ Icc 1 B → t ⊆ Icc 1 B →
      (∀ x ∈ s, ∀ y ∈ t, x.Coprime y) → K ≤ t.card → s.card ≤ K := by
  obtain ⟨c,hc,hu⟩ := Sieve258.cross
  refine ⟨c,hc,?_⟩
  intro C J K c0 j0 k0 cj B lg s t hs ht cp tk
  have bp : 0 < B := by dsimp [B]; positivity
  have inc {u : Finset ℕ} (h : u ⊆ Icc 1 B) : u ⊆ Ioc 0 (0+B) := by
    intro a ha
    obtain ⟨hl,hh⟩ := mem_Icc.mp (h ha)
    exact mem_Ioc.mpr ⟨hl, by omega⟩
  have eq := hu 0 0 B B bp bp s t (inc hs) (inc ht) cp
  rw [min_self] at eq
  have jp : (1:ℝ) ≤ J := by exact_mod_cast j0
  have kp : (0:ℝ) < K := by positivity
  have tl : (K:ℝ) ≤ t.card := by exact_mod_cast tk
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < K * (J:ℝ)^100)
  calc
    _ ≤ (s.card:ℝ)*t.card*Real.log B := by
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left tl (by positivity)) lg (by positivity) (by positivity)
    _ ≤ _ := eq
    _ = c*(3*C)^2 * ((J:ℝ)^20 * K^2) := by dsimp [B]; push_cast; ring
    _ ≤ (J:ℝ) * ((J:ℝ)^20 * K^2) := mul_le_mul_of_nonneg_right cj (by positivity)
    _ = (K:ℝ) * (K * (J:ℝ)^21) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ jp (by decide)) kp.le) kp.le

end Density258

end

-- Density258
section

namespace Density258
open Finset Filter OMA.ThueMorseSupport OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

set_option maxHeartbeats 900000 in
theorem density {a : ℕ → ℕ} (h : IsA258076 a)
    {r : ℕ} (hr : 0 < r) (miss : ∀ i, a i ≠ r) :
    ∀ᶠ J : ℕ in atTop, ∀ N : ℕ, (J:ℝ)^100 ≤ Real.log N →
      J * ((range N).filter fun i => N < a i).card ≤ N := by
  obtain ⟨L,lin⟩ := linear h hr miss
  let C := L+3
  obtain ⟨c,_,cr⟩ := Density258.cross
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop ((2^4)^(2^4)*C^2),
    eventually_ge_atTop ⌈c*(3*C)^2⌉₊] with J hj hj' hj''
  intro N lg
  have j0 : 0 < J := by omega
  have c0 : 0 < C := Nat.succ_pos _
  let f := (J^2).factorial
  let M := 3*J^10*f
  have jf : J ≤ f := (Nat.le_self_pow (by decide : 2 ≠ 0) J).trans (Nat.self_le_factorial _)
  have f0 : 0 < f := j0.trans_le jf
  have fm : 3*f ≤ M := by
    exact Nat.mul_le_mul_right f (Nat.le_mul_of_pos_right _ (by positivity))
  have m0 : 0 < M := by omega
  have ms := step_size hj lg
  obtain ⟨T,mt,lo,hi⟩ := padded m0 ms
  have mn := (Nat.le_self_pow (by decide : 3 ≠ 0) M).trans ms
  have tm : M ≤ T := (Nat.le_self_pow (by decide : 2 ≠ 0) M).trans mt
  have t0 : 0 < T := m0.trans_le tm
  let K := f*T
  let V := J^6*K
  let s := J^6*T
  let X := 3*J^2*V
  let n := M*T
  let B := (3*C*J^10)*K
  have k0 : 0 < K := Nat.mul_pos f0 t0
  have tk : T ≤ K := Nat.le_mul_of_pos_left _ f0
  have kv : K ≤ V := Nat.le_mul_of_pos_left _ (by positivity)
  have vx : V ≤ X := Nat.le_mul_of_pos_left _ (by positivity)
  have xn : n = J^2*X := by dsimp [n,M,X,V,K]; ring
  have nx : X ≤ n := by rw [xn]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have bn : B = (L+3)*n := by dsimp [B,C,n,M,K]; ring
  have n4 : 4 ≤ n := by omega
  have big : n+K+V ≤ B := by rw [bn,add_mul]; omega
  have wide : ((range n).filter fun i => B < a i).card ≤ K := by
    suffices ((range n).filter fun i => B < a i) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,lt⟩ := mem_filter.mp hi
    have := (le_sup (f := a) hi).trans (lin n n4)
    rw [bn,add_mul] at lt
    omega
  have sk : (2^4)^(2^4)*(3*C*J^10)^2 ≤ K := by
    calc
      _ = ((2^4)^(2^4)*C^2)*(3*J^10)^2 := by ring
      _ ≤ f^2*(3*J^10)^2 := Nat.mul_le_mul_right _
        ((hj'.trans jf).trans (Nat.le_self_pow (by decide : 2 ≠ 0) f))
      _ = M^2 := by dsimp [M]; ring
      _ ≤ K := mt.trans tk
  have lc : (J:ℝ)^100 ≤ Real.log B :=
    lg.trans (Real.log_le_log (by exact_mod_cast (m0.trans_le mn)) (by exact_mod_cast
      (show N ≤ B by omega)))
  have cj : c*(3*C)^2 ≤ (J:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hj'')
  obtain ⟨F,mono,hf⟩ := frontier a k0 kv
  have nd : n = (3*J^4)*V := by rw [xn]; dsimp [X]; ring
  have bad := all_bins h k0 kv nd big wide (cr C J K c0 j0 k0 cj lc) (skew sk) hf
  have size : J^2*n ≤ s^2 := by
    calc
      _ = (3*f)*(J^12*T) := by dsimp [n,M]; ring
      _ ≤ T*(J^12*T) := Nat.mul_le_mul_right _ (fm.trans tm)
      _ = s^2 := by dsimp [s]; ring
  have room : 17*K*(3*J^4+2) ≤ V := by
    have lb : 100 ≤ J^2 := hj.trans (Nat.le_self_pow (by decide) _)
    have jp : 0 < J^4 := by positivity
    calc
      _ = K*(51*J^4+34) := by ring
      _ ≤ K*(J^2*J^4) := Nat.mul_le_mul_left K (by
        have := Nat.mul_le_mul_right (J^4) lb
        omega)
      _ = V := by dsimp [V]; ring
  have bd := pack_bound h (by positivity : 0 < J^2) k0 kv vx
    (by dsimp [s]; positivity : 0 < s) rfl xn (by dsimp [s,V,K,f]; ring)
    size room (by omega) mono hf bad
  have out : ((range N).filter fun i => N < a i).card ≤ 16*X := by
    refine (restrict h lo).trans ?_
    change ((range n).filter fun i => n < a i).card + (n-N) ≤ 16*X
    omega
  apply (Nat.mul_le_mul_left J out).trans
  have : 2 * (J * (16*X)) ≤ n := by
    rw [xn, show 2*(J*(16*X)) = 32*J*X by ring, sq]
    exact Nat.mul_le_mul_right X (Nat.mul_le_mul_right J (by omega))
  omega

end Density258

end

-- Over258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

variable {N b u : ℕ} {E : ℕ → ℕ} {F : Finset ℕ}

def blockOver (a E : ℕ → ℕ) (N b j : ℕ) :=
   (Ico (j*b) ((j+1)*b)).filter fun p =>
     share p ∧ E (j+1) < a (2*p+2) ∧ a (2*p+2) ≤ 2*N+1

lemma blockOver_price (h : IsA258076 a) (env : Envelope a E N b u F)
    (ub : u^6 ≤ b) (good : j ∉ F) :
    u^6 * (blockOver a E N b j).card ≤ 2*b := by
  let i := E (j+1)+1
  let W := (Ico (j*b) ((j+1)*b)).filter (fun p => a (2*p+2) = i)
  have w : W.card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    have eq : 2*x+2 = 2*y+2 := injective_terms h
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    omega
  by_cases low : E (j+1) < 2*N
  · have cov : blockOver a E N b j ⊆ W ∪ triggers a b j i := by
      intro p hp
      obtain ⟨mem,sh,l,q⟩ := mem_filter.mp hp
      rw [mem_union]
      by_cases e : a (2*p+2) = i
      · exact Or.inl (mem_filter.mpr ⟨mem,e⟩)
      exact Or.inr (mem_filter.mpr ⟨mem,sh,by unfold i at *;omega⟩)
    have c := Nat.mul_le_mul_left (u^6) ((card_le_card cov).trans (card_union_le _ _))
    rw [mul_add] at c
    have x : u^6*W.card ≤ b := (Nat.mul_le_mul_left _ w).trans (by simpa using ub)
    have y : u^6 * (triggers a b j i).card < b := env.stop j good low
    omega
  have cov : blockOver a E N b j ⊆ W := by
    intro p hp
    obtain ⟨mem,_,l,q⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem,by dsimp [i];omega⟩
  exact (Nat.mul_le_mul_left _ ((card_le_card cov).trans w)).trans (by simpa using (ub.trans (by omega : b ≤ 2*b)))

lemma blockOver_total (h : IsA258076 a) (env : Envelope a E N b u F)
    (ub : u^6 ≤ b) (cost : u^6*(F.card*b) ≤ N) :
    u^6*((range (N/b)).biUnion (blockOver a E N b)).card ≤ 3*N := by
  let g := blockOver a E N b
  have price (j) (_hj : j ∈ range (N/b)) :
      u^6*(g j).card ≤ 2*b + (if j ∈ F then u^6*b else 0) := by
    split
    next =>
      have x : (g j).card ≤ b := by
        apply (card_le_card (filter_subset _ _)).trans
        rw [Nat.card_Ico,add_mul,one_mul];omega
      exact (Nat.mul_le_mul_left _ x).trans (Nat.le_add_left _ _)
    next h' => simpa using blockOver_price h env ub h'
  apply le_trans (Nat.mul_le_mul_left _ (card_biUnion_le))
  rw [mul_sum]
  apply le_trans (sum_le_sum price)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  have f := Nat.mul_le_mul_right (u^6*b) (card_le_card
    (show ((range (N/b)).filter fun j => j ∈ F) ⊆ F from fun _ h' => (mem_filter.mp h').2))
  have r := Nat.div_mul_le_self N b
  linarith only [r,f,cost]

end Cross258

end

-- OverCap258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

variable {N b u : ℕ} {E : ℕ → ℕ} {F : Finset ℕ}

open Filter

lemma scale_size (sc : Scale N b u) (ub : 5*8^100 ≤ u) :
    u^6 ≤ b ∧ ((↑(8*u^5:ℕ):ℝ)^100 ≤ Real.log ↑(2*N+1:ℕ)) := by
  have g := sc.logb
  have x : 1 ≤ u := by omega
  have y : (5:ℝ)*8^100 ≤ u := by exact_mod_cast ub
  have z : (1:ℝ) ≤ u := by exact_mod_cast x
  have bu := sc.bp
  constructor
  · have w : (5:ℝ)*(u:ℝ)^6 ≤ (u:ℝ)^512 := by
      rw [show (512:ℕ) = 506+6 from rfl,pow_add]
      have r : (5:ℝ) ≤ u := by exact_mod_cast (show 5 ≤ u by omega)
      exact mul_le_mul_of_nonneg_right (r.trans (le_self_pow₀ z (by decide))) (by positivity)
    have : (u:ℝ)^6 ≤ b := by linarith only [g,w,Real.log_le_self (Nat.cast_nonneg (α:=ℝ) b)]
    exact_mod_cast this
  have e : 5*(8*(u:ℝ)^5)^100 ≤ (u:ℝ)^512 := by
    rw [mul_pow,←pow_mul,←mul_assoc,show (512:ℕ) = 12 + 5*100 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (y.trans (le_self_pow₀ z (by decide))) (by positivity)
  have le : b ≤ 2*N+1 :=
    (Nat.le_mul_of_pos_left b bu).trans (sc.thin.trans (by omega))
  have m := Real.log_le_log (show (0:ℝ) < b by positivity)
    (show (b:ℝ) ≤ ↑(2*N+1:ℕ) by exact_mod_cast le)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith only [e,g,m]

lemma cap_price (h : IsA258076 a) {r : ℕ} (hr : 0 < r) (miss : ∀ i, a i ≠ r) :
    ∀ᶠ u : ℕ in atTop, ∀ N b : ℕ, Scale N b u →
    ∀ (E : ℕ → ℕ) (F : Finset ℕ), Envelope a E N b u F → u^6*(F.card*b) ≤ N →
    u^5*(badY a E N b).card ≤ N := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Density258.density h hr miss)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (5*8^100)] with u hu ug
  intro N b sc E F env cost
  obtain ⟨ub,log⟩ := scale_size sc ug
  have un : 1 ≤ u := by omega
  have uk : k ≤ 8*u^5 :=
    hu.trans ((le_self_pow₀ un (by decide)).trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hi := hk _ uk _ log
  have low := blockOver_total h env ub cost
  let I := (range (2*N+1)).filter fun i => 2*N+1 < a i
  let A := (range (N/b)).biUnion (blockOver a E N b)
  let B := (range N).filter fun p => 2*N+1 < a (2*p+2)
  have bnd : B.card ≤ I.card := by
    rw [← card_image_of_injective B (f:=fun p => 2*p+2) (by intro i j e; dsimp at e;omega)]
    apply card_le_card
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨m,l⟩ := mem_filter.mp hp
    have := mem_range.mp m
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),l⟩
  have sub : badY a E N b ⊆ A ∪ B := by
    intro p hp
    obtain ⟨m,sh,gt⟩ := mem_filter.mp hp
    by_cases e : 2*N+1 < a (2*p+2)
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨m,e⟩))
    have lp := mem_range.mp m
    have g := sc.bp
    have t : p/b < N/b := (Nat.div_lt_iff_lt_mul g).mpr (by rw [Nat.div_mul_cancel sc.divide]; exact lp)
    have q : p ∈ Ico (p/b*b) ((p/b+1)*b) := mem_Ico.mpr
      ⟨Nat.div_mul_le_self p b, (Nat.div_lt_iff_lt_mul g).mp (Nat.lt_succ_self _)⟩
    exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨p/b,mem_range.mpr t,mem_filter.mpr ⟨q,sh,gt,by omega⟩⟩))
  have v := Nat.mul_le_mul_left (8*u^5) ((card_le_card sub).trans (card_union_le _ _))
  have f := Nat.mul_le_mul_left (8*u^5) bnd
  have z : 8*u^5 ≤ u^6 := by
    rw [show (6:ℕ) = 5+1 by decide,pow_succ u 5,mul_comm (u^5)]
    exact Nat.mul_le_mul_right _ (by omega)
  have w := (Nat.mul_le_mul_right A.card z).trans low
  change 8*u^5*I.card ≤ 2*N+1 at hi
  have := sc.np
  linarith only [hi,v,f,w,this]

end Cross258

end

-- Cut258Max
section

namespace Cut258
open Finset

private lemma weak (N z : ℕ) (g : ℕ → ℕ) :
    ∃ F : Finset ℕ, F.card ≤ 8*(z * ∑ p ∈ range N, g p) ∧
      ∀ t < N, t ∉ F → ∀ r : ℕ, z * (∑ p ∈ Ico (t-8*r) t, g p) ≤ r := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
  cases N with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ t =>
    have e : z * (∑ p ∈ range t, g p) ≤ z * ∑ p ∈ range (t+1), g p := by
      rw [sum_range_succ]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    by_cases h : ∀ r : ℕ, z * (∑ p ∈ Ico (t-8*r) t, g p) ≤ r
    · obtain ⟨F,f,a⟩ := ih t (Nat.lt_succ_self _)
      refine ⟨F,by omega,fun i hi hf => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact a i hi hf
      exact h
    push_neg at h
    obtain ⟨r,hr⟩ := h
    let m := t-8*r
    have hm : m ≤ t := Nat.sub_le _ _
    obtain ⟨F,f,a⟩ := ih m (by omega)
    refine ⟨F ∪ Icc m t,?_,fun i hi hf => ?_⟩
    · have c : (Icc m t).card ≤ 8*r+1 := by rw [Nat.card_Icc]; unfold m; omega
      rw [← sum_range_add_sum_Ico g hm,mul_add] at e
      change r < z * (∑ p ∈ Ico m t, g p) at hr
      exact le_trans (card_union_le _ _) (by omega)
    · simp only [mem_union,not_or,mem_Icc] at hf
      exact a i (by omega) hf.1

theorem maximal (N u : ℕ) (g : ℕ → ℕ) (h : u^4 * (∑ p ∈ range N, g p) ≤ 3*N) :
    ∃ F : Finset ℕ, u*F.card ≤ 30*N ∧
      ∀ t < N, t ∉ F → ∀ r : ℕ, u^3 * (∑ p ∈ Ico (t-8*r) t, g p) ≤ r := by
  obtain ⟨F,hF,f⟩ := weak N (u^3) g
  refine ⟨F,?_,f⟩
  linarith only [Nat.mul_le_mul_left u hF,h,Nat.zero_le N]

end Cut258

end

-- Service258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

open Filter

def Transition (a : ℕ → ℕ) :=
  ∀ᶠ u : ℕ in atTop, ∀ N b : ℕ, Scale N b u → ∀ E : ℕ → ℕ,
    Monotone E → (∀ j, E j ≤ 2*N) → u^5*(badY a E N b).card ≤ N →
    u^5*(lateLabel a E N b).card ≤ N → u^4*(badBlock a E N b).card ≤ N

def Crossings (a : ℕ → ℕ) :=
  ∀ᶠ u : ℕ in atTop, ∀ N b : ℕ, Scale N b u →
  ∃ E : Finset ℕ, u^6*(E.card*b) ≤ N ∧ ∀ j < N/b, j ∉ E → Strong a N b u j

lemma intervals (h : IsA258076 a) (hr : 0 < r) (miss : ∀ i, a i ≠ r)
    (trans : Transition a) (cross : Crossings a) : ServeEstimate a := by
  unfold ServeEstimate
  unfold Transition at trans
  unfold Crossings at cross
  filter_upwards [trans,cross,cap_price h hr miss] with u tr cr cap
  intro N b sc
  obtain ⟨F,cost,reg⟩ := cr N b sc
  let E := ceilingSeq a N b u F
  have env : Envelope a E N b u F := make_envelope a N b u F
  have small := tr N b sc E env.mono env.cap (cap N b sc E F env cost)
    (late_control h sc env reg)
  have bnd := tariff_total h sc env.mono env.cap small
  obtain ⟨G,hw,hg⟩ := Cut258.maximal N u _ bnd
  refine ⟨G,hw,?_⟩
  intro t ht tg R w i d lo top
  exact local_use h sc env.mono w ht lo top (hg t ht tg R)

end Cross258

end

-- Density258Shade
section

namespace Density258
open Finset Sieve258

lemma same_bin {x y b q : ℕ} (hb : 0 < b) (h : x / b = y / b) (hq : b < q)
    (hx : q ∣ x) (hy : q ∣ y) : x = y := by
  have lp := Nat.div_mul_le_self x b
  have rp := Nat.div_mul_le_self y b
  have xl := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (x/b))
  have yl := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (y/b))
  rw [Nat.succ_mul, h] at xl
  rw [Nat.succ_mul] at yl
  rw [h] at lp
  rcases lt_trichotomy x y with lt|e|gt
  · have := Nat.le_of_dvd (by omega : 0 < y-x) (Nat.dvd_sub hy hx)
    omega
  · exact e
  · have := Nat.le_of_dvd (by omega : 0 < x-y) (Nat.dvd_sub hx hy)
    omega

lemma shade {s : Finset ℕ} {b T : ℕ} (hb : 0 < b) (f g : ℕ → ℕ)
    (gf : ∀ i ∈ s, 0 < f i ∧ (f i).Coprime (g i) ∧
      (f i).primeFactors.card < T ∧
      2^(part b.primesLE (f i)).card ≤ T ∧ 2^(part b.primesLE (g i)).card ≤ T)
    (ginj : Function.Injective g)
    (bin : ∀ i ∈ s, ∀ j ∈ s, g i / b = g j / b)
    (sk : ∀ i ∈ s, ∀ j ∈ s, i < j → ¬ (f i).Coprime (g j)) :
    s.card ≤ T^3 := by
  let U := b.primesLE
  let A := fun i => part U (f i)
  let B := fun i => part U (g i)
  let W := fun i => U \ (A i ∪ B i)
  let colors := fun i => (W i).powerset.image (fun z => A i ∪ z)
  have fits (i : ℕ) : A i ∪ B i ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
  have extends' (i : ℕ) (hi : i ∈ s) {z : Finset ℕ} (hz : z ∈ colors i) :
      A i ⊆ z ∧ Disjoint (B i) z ∧ z ⊆ U := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    have inc := mem_powerset.mp hw
    refine ⟨subset_union_left,disjoint_left.mpr ?_,union_subset
      (subset_union_left.trans (fits i)) (inc.trans sdiff_subset)⟩
    intro p pb h
    rcases mem_union.mp h with pa|pw
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,
        Nat.prime_of_mem_primesLE (mem_filter.mp pa).1,(mem_filter.mp pa).2,
        (mem_filter.mp pb).2⟩) (gf i hi).2.1
    · exact (mem_sdiff.mp (inc pw)).2 (mem_union_right _ pb)
  have size (i : ℕ) (hi : i ∈ s) : 2^U.card ≤ (colors i).card * (T*T) := by
    have small : 2^(A i ∪ B i).card ≤ T*T := by
      apply (Nat.pow_le_pow_right (by decide : 0 < 2) (card_union_le _ _)).trans
      rw [pow_add]
      exact Nat.mul_le_mul (gf i hi).2.2.2.1 (gf i hi).2.2.2.2
    have inj : Set.InjOn (fun z => A i ∪ z) (W i).powerset := by
      have back (z : Finset ℕ) (hz : z ∈ (W i).powerset) : (A i ∪ z) \ A i = z := by
        apply union_sdiff_cancel_left
        exact disjoint_left.mpr (fun p pa pz =>
          (mem_sdiff.mp (mem_powerset.mp hz pz)).2 (mem_union_left _ pa))
      intro x hx y hy e
      exact (back x hx).symm.trans ((congrArg (· \ A i) e).trans (back y hy))
    have eq := card_sdiff_add_card_eq_card (fits i)
    dsimp only [colors]
    rw [card_image_of_injOn inj,card_powerset,← eq,pow_add]
    exact Nat.mul_le_mul_left _ small
  have mono (z : Finset ℕ) : (s.filter fun i => z ∈ colors i).card ≤ T := by
    let L := s.filter fun i => z ∈ colors i
    change L.card ≤ T
    rcases L.eq_empty_or_nonempty with he|ne
    · simp [he]
    let i := L.min' ne
    have hi : i ∈ L := min'_mem L ne
    obtain ⟨is',iz⟩ := mem_filter.mp hi
    have lh := (gf i is').2.2.1
    have ct : (L.erase i).card ≤ (f i).primeFactors.card := by
      have claim (j : ℕ) (hj : j ∈ L.erase i) :
          ∃ q ∈ (f i).primeFactors, b < q ∧ q ∣ g j := by
        obtain ⟨ne',hj⟩ := mem_erase.mp hj
        obtain ⟨js,jz⟩ := mem_filter.mp hj
        have ij : i < j := lt_of_le_of_ne (min'_le _ _ hj) ne'.symm
        obtain ⟨q,hq,hf,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp (sk i is' j js ij)
        refine ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hf,(gf i is').1.ne'⟩,?_,hg⟩
        by_contra! hq'
        have qu := Nat.mem_primesLE.mpr ⟨hq',hq⟩
        exact disjoint_left.mp (extends' j js jz).2.1 (mem_filter.mpr ⟨qu,hg⟩)
          ((extends' i is' iz).1 (mem_filter.mpr ⟨qu,hf⟩))
      choose! q hq hq' using claim
      apply card_le_card_of_injOn q (fun j hj => hq j hj)
      intro j hj k hk eq
      have bs := bin j (mem_filter.mp (mem_erase.mp hj).2).1 k
        (mem_filter.mp (mem_erase.mp hk).2).1
      exact ginj (same_bin hb bs (hq' j hj).1 (hq' j hj).2 (eq.symm ▸ (hq' k hk).2))
    rw [card_erase_of_mem hi] at ct
    omega
  have upper : ∑ i ∈ s, (colors i).card ≤ 2^U.card*T := by
    calc
      _ = ∑ i ∈ s, ∑ z ∈ U.powerset, if z ∈ colors i then 1 else 0 := by
        apply sum_congr rfl
        intro i hi
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        have sub : colors i ⊆ U.powerset :=
          fun _ hz => mem_powerset.mpr (extends' i hi hz).2.2
        rw [show (U.powerset.filter fun z => z ∈ colors i) = colors i by
          rw [filter_mem_eq_inter, inter_eq_right.mpr sub]]
      _ ≤ ∑ _z ∈ U.powerset, T := by
        rw [sum_comm]
        apply sum_le_sum
        intro z _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact mono z
      _ = _ := by rw [sum_const,smul_eq_mul,card_powerset]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^U.card)
  calc
    2^U.card * s.card = ∑ _i ∈ s, 2^U.card := by simp [mul_comm]
    _ ≤ ∑ i ∈ s, (colors i).card * (T*T) := sum_le_sum size
    _ ≤ 2^U.card * T * (T*T) := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ upper
    _ = _ := by ring

end Density258

end

-- Density258Code
section

namespace Density258
open Finset Cross258 Sieve258 OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.ThueMorseSupport

set_option maxHeartbeats 700000 in
lemma code_cost {a E : ℕ → ℕ} {N b u T : ℕ} (h : IsA258076 a) (scale : Scale N b u)
    (mono : Monotone E) (hi : ∀ j, E j ≤ 2*N)
    (cost : u^5 * (4*T^3) ≤ b) (s : Finset ℕ)
    (facts : ∀ i ∈ s, i < N ∧ 0 < i ∧ ¬ share i ∧
      E ((i-1)/b) < a (2*i) ∧ a (2*i) ≤ E ((i-1)/b+1) ∧ E (i/b+1) < a (2*i+2) ∧
      (a (2*i+1)).primeFactors.card < T ∧
      2^(part b.primesLE (a (2*i+1))).card ≤ T ∧ 2^(part b.primesLE (a (2*i))).card ≤ T) :
    u^5 * s.card ≤ N := by
  let code (i : ℕ) := (i-1)/b + a (2*i)/b
  have sep (i : ℕ) (hii : i ∈ s) (j : ℕ) (hjj : j ∈ s) (eq : code i = code j) :
      (i-1)/b = (j-1)/b ∧ a (2*i)/b = a (2*j)/b := by
    have low (i j : ℕ) (hx : i ∈ s) (hy : j ∈ s) (lt : (i-1)/b < (j-1)/b) :
        code i < code j := by
      have le := (facts i hx).2.2.2.2.1.trans (mono (show (i-1)/b+1 ≤ (j-1)/b from lt))
      have la := le.trans (facts j hy).2.2.2.1.le
      exact Nat.add_lt_add_of_lt_of_le lt (Nat.div_le_div_right la)
    have ne : (i-1)/b = (j-1)/b := le_antisymm
      (le_of_not_gt fun lt => (low j i hjj hii lt).ne eq.symm)
      (le_of_not_gt fun lt => (low i j hii hjj lt).ne eq)
    dsimp only [code] at eq
    exact ⟨ne,by omega⟩
  have hb : 0 < b := scale.bp
  have count : s.card ≤ T^3 * (3*N/b+1) := by
    rw [← card_range (3*N/b+1)]
    apply card_le_mul_card_image_of_maps_to (f := code)
    · intro i h0
      have it := (facts i h0).1
      have ht := (facts i h0).2.2.2.2.1.trans (hi _)
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      rw [Nat.le_div_iff_mul_le hb]
      dsimp only [code]
      rw [Nat.add_mul]
      have := Nat.div_mul_le_self (i-1) b
      have := Nat.div_mul_le_self (a (2*i)) b
      omega
    intro r _
    apply shade hb (fun i => a (2*i+1)) (fun i => a (2*i))
    · intro i h0
      obtain ⟨h0,_⟩ := mem_filter.mp h0
      obtain ⟨_,ip,_,_,_,_,hd⟩ := facts i h0
      have co := (h.2.2 (2*i+1) (by omega)).1.2.2.2
      rw [Nat.add_sub_cancel] at co
      exact ⟨positive_terms h _,co (double_switch _),hd⟩
    · intro i j e
      have e' : 2*i = 2*j := injective_terms h e
      omega
    · intro i hi j hj
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      obtain ⟨hj,e'⟩ := mem_filter.mp hj
      exact (sep i hi j hj (e.trans e'.symm)).2
    intro i hi j hj lt
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    obtain ⟨hj,e'⟩ := mem_filter.mp hj
    have eq := (sep i hi j hj (e.trans e'.symm)).1
    have le : a (2*j) ≤ E (i/b+1) := by
      apply (facts j hj).2.2.2.2.1.trans
      apply mono
      rw [← eq]
      exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le i 1)) _
    have forced := blocked h (by omega : 2 ≤ 2*i+2) (positive_terms h (2*j))
      (fun k hk => earlier_ne h (by omega)) (le.trans_lt (facts i hi).2.2.2.2.2.1)
    rw [show 2*i+2-1 = 2*i+1 by omega] at forced
    intro co
    exact (facts i hi).2.2.1 (forced.mp (Nat.Coprime.symm co))
  have bn := (Nat.le_mul_of_pos_left b hb).trans scale.thin
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    b * (u^5*s.card) ≤ b * (u^5 * (T^3 * (3*N/b+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ count)
    _ = u^5*T^3 * (3*N/b*b + b) := by ring
    _ ≤ u^5*T^3 * (4*N) := Nat.mul_le_mul_left _ (by
      have := Nat.div_mul_le_self (3*N) b
      omega)
    _ = u^5 * (4*T^3) * N := by ring
    _ ≤ b*N := Nat.mul_le_mul_right _ cost

end Density258

end

-- Density258Parity
section

namespace Density258
open Finset Cross258 OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1
variable {a : ℕ → ℕ} {t N : ℕ}

lemma first_slot {p : ℕ} (ho : Odd (a (2*p+1))) : slot a p = 2*p+1 := by
  rcases Nat.even_or_odd p with h|⟨j,rfl⟩
  · exact if_pos h
  rw [show 2*(2*j+1)+1 = 4*j+3 by omega] at ho
  rw [slot_odd, pick, if_pos ho]
  omega

lemma next_odd (h : IsA258076 a) {p : ℕ} (hp : 0 < p) (he : Even (a (2*p))) :
    Odd (a (2*p+1)) := by
  have hc := (h.2.2 (2*p+1) (by omega)).1.2.2.2
  rw [Nat.add_sub_cancel] at hc
  exact Nat.coprime_two_right.mp ((hc (double_switch _)).of_dvd_right
    (even_iff_two_dvd.mp he))

def doubleOdd (a : ℕ → ℕ) (N : ℕ) :=
  (range N).filter fun p => Odd (a (2*p+1)) ∧ Odd (a (2*p+2))

lemma double_count (h : IsA258076 a) (sw : Tail a t) (N : ℕ) :
    (doubleOdd a N).card ≤
      ((range (2*N+1)).filter fun i => 2*N+1 < a i).card + (2*t+3) := by
  let A := (Ico (2*t+2) N).image (slot a)
  let B := (doubleOdd a N).image fun p => 2*p+2
  let L := (range (2*N+1)).filter fun i => 2*N+1 < a i
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro i hi hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,eq⟩ := mem_image.mp hb
    have := slot_bound a p
    have : p = q := by omega
    subst q
    rw [first_slot (mem_filter.mp hq).2.1] at eq
    omega
  have sub : (A ∪ B).image a ⊆ oddSet 0 (N+1) ∪ L.image a := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have facts : i < 2*N+1 ∧ Odd (a i) := by
      rcases mem_union.mp hi with h1|h2
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h1
        have := slot_bound a p
        obtain ⟨h0,hp'⟩ := mem_Ico.mp hp
        exact ⟨by omega,(primary h sw h0).1⟩
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h2
        have := mem_range.mp (mem_filter.mp hp).1
        exact ⟨by omega,(mem_filter.mp hp).2.2⟩
    by_cases e : 2*N+1 < a i
    · exact mem_union_right _ (mem_image_of_mem a
        (show i ∈ L from mem_filter.mpr ⟨mem_range.mpr facts.1,e⟩))
    exact mem_union_left _ (mem_oddSet.mpr ⟨positive_terms h _,by omega,facts.2⟩)
  have ct := (card_le_card sub).trans (card_union_le _ _)
  have inj : Function.Injective (fun p : ℕ => 2*p+2) := by
    intro i j e
    change 2*i+2 = 2*j+2 at e
    omega
  rw [card_image_of_injective _ (injective_terms h), card_union_of_disjoint dis, size_odds,
    card_image_of_injective _ (injective_terms h)] at ct
  dsimp only [A,B,L] at ct
  rw [card_image_of_injective _ (mon_slot a).injective, card_image_of_injective _ inj,
    Nat.card_Ico] at ct
  omega

def oddEnd (a : ℕ → ℕ) (N : ℕ) := (range N).filter fun p => Odd (a (2*p+2))

lemma odd_count (h : IsA258076 a) (sw : Tail a t) (N : ℕ) :
    (oddEnd a N).card ≤
      2*((range (2*N+1)).filter fun i => 2*N+1 < a i).card + 6*t+9 := by
  have first (j : ℕ) (hj : t ≤ j) : Odd (a (4*j+1)) := by
    have co := (sw (4*j+1) (by omega)).mpr (repeat_block j).2.1
    exact Nat.coprime_two_right.mp (co.symm.of_dvd_right (by decide))
  have sub : oddEnd a N ⊆ range (2*t+2) ∪ doubleOdd a N ∪
      (doubleOdd a N).image (· + 1) := by
    intro p hp
    obtain ⟨h0,ho⟩ := mem_filter.mp hp
    by_cases he : p < 2*t+2
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr he))
    by_cases e : Odd (a (2*p+1))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h0,e,ho⟩))
    have prev : Odd (a (2*p)) := Nat.not_even_iff_odd.mp (fun ev => e (next_odd h (by omega) ev))
    rcases Nat.even_or_odd p with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [show 2*(j+j)+1 = 4*j+1 by omega] at e
      exact (e (first j (by omega))).elim
    have := mem_range.mp h0
    refine mem_union_right _ (mem_image.mpr ⟨2*j,mem_filter.mpr
      ⟨mem_range.mpr (by omega),?_,?_⟩,rfl⟩)
    · rw [show 2*(2*j)+1 = 4*j+1 by omega]
      exact first j (by omega)
    · rwa [show 2*(2*j)+2=2*(2*j+1) by omega]
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 := card_union_le (range (2*t+2)) (doubleOdd a N)
  rw [card_range] at h2
  have h3 := card_image_le (s := doubleOdd a N) (f := (· + 1))
  have := double_count h sw N
  omega

lemma blocker_ok (h : IsA258076 a) {p : ℕ} (he : Even (a (2*p+2))) :
    blockVal a (p+1) = a (2*p+2) := by
  have ho := next_odd h (show 0 < p+1 by omega) (by rwa [show 2*(p+1) = 2*p+2 by omega])
  rw [blockVal,first_slot ho,Nat.add_sub_cancel,show 2*(p+1)=2*p+2 by omega]

end Density258

end

-- Sieve258Omega
section

namespace Sieve258
open Finset Filter Cross258

lemma omega_expand (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p)
    (n : ℕ) (hn : 0 < n) :
    (2:ℝ)^(part U n).card = ∑ S ∈ U.powerset, indicator (mass S) n := by
  have he : U.powerset.filter (fun S => mass S ∣ n) = (part U n).powerset := by
    ext S
    rw [mem_filter, mem_powerset, mem_powerset]
    constructor
    · rintro ⟨h,hd⟩ p hp
      exact mem_filter.mpr ⟨h hp,(mass_dvd (fun p hp => hu p (h hp)) hn.ne').mp hd p hp⟩
    · intro h
      have hs : S ⊆ U := h.trans (filter_subset _ _)
      exact ⟨hs,(mass_dvd (fun p hp => hu p (hs hp)) hn.ne').mpr
        (fun p hp => (mem_filter.mp (h hp)).2)⟩
  calc
    _ = (((part U n).powerset.card):ℝ) := by simp
    _ = _ := by rw [← he]; simp [indicator]

lemma initial_upper (N d : ℕ) :
    (∑ n ∈ Ioc 0 N, indicator d n) ≤ (d:ℝ)⁻¹ * N := by
  rw [count_initial, inv_mul_eq_div]
  by_cases h : d = 0
  · simp [h]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < d)]
  exact_mod_cast Nat.div_mul_le_self N d

lemma omega_sum (N b : ℕ) (hb : 2 ≤ b) :
    (∑ n ∈ Ioc 0 N, (2:ℝ)^((part b.primesLE n).card)) ≤ 16 * Real.log b * N := by
  have hp : ∀ p ∈ b.primesLE, Nat.Prime p := fun p h => Nat.prime_of_mem_primesLE h
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ S ∈ b.primesLE.powerset, indicator (mass S) n :=
      sum_congr rfl fun n h => omega_expand b.primesLE hp n (mem_Ioc.mp h).1
    _ ≤ total b.primesLE * N := by
      rw [sum_comm, total_eq, sum_mul]
      exact sum_le_sum fun _ _ => initial_upper _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (total_le b hb b.primesLE
      (fun p h => ⟨hp p h,Nat.le_of_mem_primesLE h⟩)) (by positivity)

lemma big_exp (N C T : ℕ) (hN : 0 < N) (hc : 1 ≤ C) (hC : C ≤ T)
    (hl : Real.log (Real.log N) ≤ T) :
    T * (16 * Real.log ↑(C*N) * C) ≤ (2:ℝ)^(100*T) := by
  have ht := hc.trans hC
  have h₂ : 1/2 ≤ Real.log 2 := by
    have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hlog
    linarith
  have hu : Real.log N ≤ (2:ℝ)^(2*T) := by
    refine Real.le_exp_of_log_le hl |>.trans ?_
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_exp,Real.log_pow]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  have ht' : (T:ℝ) ≤ (2:ℝ)^T := by exact_mod_cast T.lt_two_pow_self.le
  have hc' : (C:ℝ) ≤ (2:ℝ)^T := (Nat.cast_le.mpr hC).trans ht'
  have hl' : Real.log ↑(C*N) ≤ (2:ℝ)^(2*T+1) := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), pow_succ]
    have hp : (2:ℝ)^T ≤ (2:ℝ)^(2*T) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [hu,hp,hc',Real.log_le_self (Nat.cast_nonneg (α := ℝ) C)]
  have hlog : 0 ≤ Real.log ↑(C*N) :=
    Real.log_nonneg (by exact_mod_cast (Nat.mul_pos hc hN) : (1:ℝ) ≤ ↑(C*N))
  calc
    _ ≤ (2:ℝ)^T * (2^4 * 2^(2*T+1) * 2^T) := by
      rw [show (2:ℝ)^4 = 16 by norm_num]
      gcongr
    _ ≤ _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma few_aux (C N T : ℕ) (hN : 2 ≤ N) (hc : 1 ≤ C) (hC : C ≤ T)
    (hl : Real.log (Real.log N) ≤ T) :
    T * ((Ioc 0 (C*N)).filter (fun z => 100*T < z.primeFactors.card)).card ≤ N := by
  let U := ((Ioc 0 (C*N)).filter (fun z => 100*T < z.primeFactors.card))
  have hm : 2 ≤ C*N := hN.trans (Nat.le_mul_of_pos_left _ hc)
  have hu : (U.card:ℝ) * 2^(100*T) ≤ 16 * Real.log ↑(C*N) * ↑(C*N) := by
    calc
      _ = ∑ _z ∈ U, (2:ℝ)^(100*T) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ z ∈ U, (2:ℝ)^((part (C*N).primesLE z).card) := by
        apply sum_le_sum
        intro z h
        obtain ⟨hz,hpop⟩ := mem_filter.mp h
        obtain ⟨hz0,hz1⟩ := mem_Ioc.mp hz
        have hsub : z.primeFactors ⊆ part (C*N).primesLE z := by
          intro p hp
          have hd := Nat.dvd_of_mem_primeFactors hp
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hz0 hd).trans hz1,
            Nat.prime_of_mem_primeFactors hp⟩,hd⟩
        exact pow_le_pow_right₀ (by norm_num) (hpop.le.trans (card_le_card hsub))
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
          (omega_sum (C*N) (C*N) hm)
  have hb := big_exp N C T (by omega) hc hC hl
  have hmul := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) T)
  rw [Nat.cast_mul C N] at hmul hb
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(100*T) by positivity)
  change (T:ℝ) * U.card * 2^(100*T) ≤ N * 2^(100*T)
  linarith only [hmul,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) N)]

theorem few_many (C : ℕ) (hc : 1 ≤ C) : ∀ᶠ u : ℕ in atTop, ∀ N b : ℕ, Scale N b u →
    u^40 * ((Ioc 0 (C*N)).filter (fun z => 100*(3*u)^512 < z.primeFactors.card)).card ≤ N := by
  filter_upwards [eventually_ge_atTop C] with u hu
  intro N b h
  have hN : 2 ≤ N := by
    have hu' := h.ub
    have ht := h.thin
    have hb := h.bp
    have hn := h.np
    by_contra! hh
    have he : b = 1 := by nlinarith
    have hlog := h.logb
    rw [he, Nat.cast_one, Real.log_one, mul_zero] at hlog
    exact not_lt_of_ge hlog (by positivity)
  have ht : u^40 ≤ (3*u)^512 :=
    (Nat.pow_le_pow_left (show u ≤ 3*u by omega) 40).trans
      (Nat.pow_le_pow_right (by have := h.ub; omega) (by decide))
  have hu' : u ≤ u^40 := Nat.le_self_pow (by decide : (40:ℕ) ≠ 0) u
  exact (Nat.mul_le_mul_right _ ht).trans (few_aux C N _ hN hc (hu.trans (hu'.trans ht))
    (by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h.logs))

end Sieve258

end

-- Density258Strip
section

namespace Density258
open Finset Filter Cross258 Sieve258 OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

lemma trim (s t : Finset ℕ) (f : ℕ → ℕ) (inj : Function.Injective f) :
    ∃ w : Finset ℕ, s.card ≤ t.card + w.card ∧ ∀ i ∈ w, i ∈ s ∧ f i ∉ t := by
  refine ⟨s.filter (fun i => f i ∉ t),?_,fun _ h => mem_filter.mp h⟩
  have sub : (s.filter fun i => f i ∈ t).card ≤ t.card :=
    card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) inj.injOn
  have ct := card_filter_add_card_filter_not (s := s) (fun i => f i ∈ t)
  omega

lemma share_even {p : ℕ} (hp : Even p) : share p := by
  obtain ⟨j,rfl⟩ := hp
  rw [share,show 2*(j+j) = 4*j by omega]
  exact (repeat_block _).2.1

set_option maxHeartbeats 700000 in
lemma strip {a : ℕ → ℕ} (h : IsA258076 a) (E : ℕ → ℕ) (N b : ℕ) :
    ∃ s : Finset ℕ, (badBlock a E N b).card ≤ (oddEnd a N).card +
      2*(badY a E N b).card + 2*(lateLabel a E N b).card + s.card ∧
      ∀ i ∈ s, i < N ∧ 0 < i ∧ ¬ share i ∧ E ((i-1)/b) < a (2*i) ∧
        a (2*i) ≤ E ((i-1)/b+1) ∧ E (i/b+1) < a (2*i+2) := by
  classical
  obtain ⟨s₁,h₁,k₁⟩ := trim (badBlock a E N b) (oddEnd a N) id Function.injective_id
  obtain ⟨s₂,h₂,k₂⟩ := trim s₁ (badY a E N b) id Function.injective_id
  obtain ⟨s₃,h₃,k₃⟩ := trim s₂ ((badY a E N b).image (·+1)) id Function.injective_id
  obtain ⟨s₄,h₄,k₄⟩ := trim s₃ (lateLabel a E N b) (fun i => 2*i) (by
    intro i j h
    change 2*i=2*j at h
    omega)
  obtain ⟨s,h₅,k₅⟩ := trim s₄ (lateLabel a E N b) (fun i => 2*i+2) (by
    intro i j h
    change 2*i+2=2*j+2 at h
    omega)
  refine ⟨s,?_,?_⟩
  · have := card_image_le (s := badY a E N b) (f := (·+1))
    omega
  intro i hi
  obtain ⟨hi,l₁⟩ := k₅ i hi
  obtain ⟨hi,l₂⟩ := k₄ i hi
  obtain ⟨hi,y₂⟩ := k₃ i hi
  obtain ⟨hi,y₁⟩ := k₂ i hi
  obtain ⟨hi,yo⟩ := k₁ i hi
  obtain ⟨hi,fail⟩ := mem_filter.mp hi
  have lt := mem_range.mp hi
  have ev : Even (a (2*i+2)) :=
    Nat.not_odd_iff_even.mp (fun hh => yo (mem_filter.mpr ⟨hi,hh⟩))
  have top : E (i/b+1) < a (2*i+2) := by
    rw [blocker_ok h ev] at fail
    by_contra! le
    apply fail
    exact ⟨lt_of_not_ge fun ht => l₁ (mem_filter.mpr
      ⟨mem_range.mpr (by omega),i,lt,by omega,ht⟩),le,ev⟩
  have ns : ¬share i := fun hh => y₁ (mem_filter.mpr ⟨hi,hh,top⟩)
  obtain ⟨j,eq⟩ := Nat.not_even_iff_odd.mp (fun e => ns (share_even e))
  have sh : share (i-1) := share_even (by rw [show i-1 = 2*j by omega]; exact even_two_mul _)
  refine ⟨lt,by omega,ns,?_,?_,top⟩
  · exact lt_of_not_ge fun ht => l₂ (mem_filter.mpr ⟨mem_range.mpr (by omega),
      i-1,by omega,by omega,ht⟩)
  · by_contra! bad
    apply y₂
    have it := mem_range.mpr (show i-1 < N by omega)
    refine mem_image.mpr ⟨i-1,mem_filter.mpr ⟨it,sh,?_⟩,by dsimp;omega⟩
    rwa [show 2*(i-1)+2 = 2*i by omega]

lemma few_parts (C N b T u : ℕ) (hb : 2 ≤ b)
    (lb : (u:ℝ)^5*16*C*Real.log b ≤ T) (tp : 0 < T) :
    u^5 * ((Ioc 0 (C*N)).filter fun z => T < 2^(part b.primesLE z).card).card ≤ N := by
  let s := (Ioc 0 (C*N)).filter fun z => T < 2^(part b.primesLE z).card
  have ct : (s.card:ℝ)*T ≤ 16 * Real.log b * ↑(C*N) := by
    apply le_trans _ (omega_sum _ _ hb)
    calc
      _ = ∑ _i ∈ s, (T:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, (2:ℝ)^(part b.primesLE i).card := by
        apply sum_le_sum
        intro i hi
        exact_mod_cast (mem_filter.mp hi).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (T:ℝ))
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc]
  calc
    _ ≤ (u:ℝ)^5 * (16 * Real.log b * ↑(C*N)) := mul_le_mul_of_nonneg_left ct (by positivity)
    _ = (N:ℝ) * ((u:ℝ)^5*16*C*Real.log b) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lb (by positivity)

end Density258

end

-- Density258Power
section

namespace Density258
open Finset Cross258 Filter

lemma log_power (b : ℕ) (hb : 0 < b) (hl : (32:ℝ)*8^8 ≤ Real.log b) :
    32 * (Real.log b)^7 ≤ b := by
  have lb : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
  have eu : Real.log b / 8 ≤ Real.exp (Real.log b / 8) := by
    linarith [Real.add_one_le_exp (Real.log b / 8)]
  have eu' := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log b / 8) eu 8
  rw [← Real.exp_nat_mul, show ((8:ℕ):ℝ) * (Real.log b/8) = Real.log b by norm_num; ring,
    Real.exp_log (by positivity)] at eu'
  apply le_trans _ eu'
  rw [div_pow, le_div_iff₀ (by norm_num : 0 < (8:ℝ)^8)]
  linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg lb 7)]

lemma power_margin {X Y A : ℝ} (ha : 0 < A) (hy : 0 < Y)
    (p : X ≤ 5*Y) (q : 501*A ≤ Y) : 100*(A*X) < Y^2 := by
  linarith only [mul_le_mul_of_nonneg_left p ha.le,
    mul_le_mul_of_nonneg_right q hy.le, mul_pos ha hy]

set_option maxHeartbeats 450000 in
lemma setup (C K : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∀ N b, Scale N b u →
      2 ≤ b ∧ u^5*K ≤ N ∧ ((u^5:ℕ):ℝ)^100 ≤ Real.log (2*N+1:ℕ) ∧
      ∃ T : ℕ, 100*(3*u)^512 < T ∧
        (u:ℝ)^5*16*C*Real.log b ≤ T ∧ u^5 * (4*T^3) ≤ b := by
  have top : Tendsto (fun u : ℕ => (u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let A := (3:ℝ)^512
  filter_upwards [eventually_ge_atTop 10, eventually_ge_atTop (5*K),
    eventually_ge_atTop (80*C),top.eventually_ge_atTop (5 * (32*8^8)),
    top.eventually_ge_atTop (5*(501*A))] with u hu hk hc h1 h2
  intro N b h
  have u10 : (10:ℝ) ≤ u := by exact_mod_cast hu
  have u1 : (1:ℝ) ≤ u := by linarith only [u10]
  have lb := h.logb
  have bp : 0 < b := h.bp
  have bl : b ≤ N := (Nat.le_mul_of_pos_left b bp).trans h.thin
  have lu : (u:ℝ) ≤ (u:ℝ)^512 := le_self_pow₀ u1 (by decide)
  have ll : (32:ℝ)*8^8 ≤ Real.log b := by linarith only [lb,lu,h1]
  have lh : 501*A ≤ Real.log b :=
    le_of_mul_le_mul_left ((h2.trans lu).trans lb) (by norm_num : (0:ℝ) < 5)
  have lo : 1 ≤ Real.log b := by linarith only [ll]
  have be : 2 ≤ b := by
    by_contra! ne
    rw [show b = 1 by omega,Nat.cast_one,Real.log_one] at lo
    norm_num at lo
  have f6 : (u:ℝ)^6 ≤ (u:ℝ)^512 := pow_le_pow_right₀ u1 (by decide)
  have l5 : (u:ℝ)^5 ≤ Real.log b := by
    have hh := mul_le_mul_of_nonneg_right u10 (pow_nonneg (Nat.cast_nonneg (α := ℝ) u) 5)
    linarith only [hh,lb,f6,pow_nonneg (Nat.cast_nonneg (α := ℝ) u) 5]
  refine ⟨be,?_,?_,⌈(Real.log b)^2⌉₊,?_,?_,?_⟩
  · have kb : 5*(K:ℝ) ≤ u := by exact_mod_cast hk
    have hh := mul_le_mul_of_nonneg_right kb (pow_nonneg (Nat.cast_nonneg (α := ℝ) u) 5)
    have bn : (b:ℝ) ≤ N := by exact_mod_cast bl
    have bv : Real.log b ≤ b := Real.log_le_self (by positivity)
    have : (u:ℝ)^5*K ≤ N := by linarith only [hh,f6,lb,bn,bv]
    exact_mod_cast this
  · rw [Nat.cast_pow,← pow_mul]
    apply le_trans _ (Real.log_le_log (by positivity : 0 < (b:ℝ))
      (by exact_mod_cast (show b ≤ 2*N+1 by omega)))
    change (u:ℝ)^500 ≤ Real.log b
    have gg : (u:ℝ)^501 ≤ (u:ℝ)^512 := pow_le_pow_right₀ u1 (by decide)
    have hh := mul_le_mul_of_nonneg_right u10 (pow_nonneg (Nat.cast_nonneg (α := ℝ) u) 500)
    rw [show (501:ℕ) = 500+1 from rfl, pow_succ'] at gg
    linarith only [hh,gg,lb,pow_nonneg (Nat.cast_nonneg (α := ℝ) u) 500]
  · apply Nat.cast_lt (α := ℝ) |>.mp
    refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
    push_cast
    rw [mul_pow]
    change 100*(A*(u:ℝ)^512) < (Real.log b)^2
    have ha : 0 < A := by dsimp [A]; positivity
    exact power_margin ha (by linarith only [lo]) lb lh
  · apply le_trans _ (Nat.le_ceil _)
    have cc : (80:ℝ)*C ≤ u := by exact_mod_cast hc
    have hh := mul_le_mul_of_nonneg_right cc (pow_nonneg (Nat.cast_nonneg (α := ℝ) u) 5)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hh,f6,lb]) (by linarith only [lo])
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    have hc' : (⌈(Real.log b)^2⌉₊:ℝ) ≤ 2*(Real.log b)^2 := by
      nlinarith only [lo,Nat.ceil_lt_add_one (sq_nonneg (Real.log b))]
    calc
      _ ≤ Real.log b * (4 * (2*(Real.log b)^2)^3) := by gcongr
      _ = 32*(Real.log b)^7 := by ring
      _ ≤ _ := log_power b bp ll

end Density258

end

-- Density258Block
section

namespace Density258
open Finset Filter Cross258 Sieve258 OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.ThueMorseSupport

set_option maxHeartbeats 900000 in
theorem block_bad {a : ℕ → ℕ} (h : IsA258076 a) {r : ℕ} (hr : 0 < r)
    (miss : ∀ i, a i ≠ r) :
    ∀ᶠ u : ℕ in atTop, ∀ N b : ℕ, Scale N b u → ∀ E : ℕ → ℕ, Monotone E →
      (∀ j, E j ≤ 2*N) → u^5 * (badY a E N b).card ≤ N →
      u^5 * (lateLabel a E N b).card ≤ N → u^4 * (badBlock a E N b).card ≤ N := by
  obtain ⟨L,lin⟩ := linear h hr miss
  obtain ⟨t,sw⟩ := tail_of_miss h hr miss
  let C := 2*L+1
  have hp : 1 ≤ C := Nat.succ_pos _
  have den := (tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0)).eventually (Density258.density h hr miss)
  filter_upwards [eventually_ge_atTop 20, den,setup C (6*t+9),few_many C hp] with u hu hd st mg
  intro N b sc E mono hi bad late
  obtain ⟨b2,et,logn,T,tk,tp,cost⟩ := st N b sc
  have N4 := sc.thin
  have np : 2 ≤ N := b2.trans ((Nat.le_mul_of_pos_left _ sc.bp).trans N4)
  have odd : u^5*(oddEnd a N).card ≤ 7*N := by
    have dp : u^5*((range (2*N+1)).filter fun i => 2*N+1 < a i).card ≤ 2*N+1 := hd _ logn
    have en := Nat.mul_le_mul_left (u^5) (odd_count h sw N)
    rw [mul_add,mul_add,mul_left_comm] at en
    rw [mul_add] at et
    omega
  have bounds (i : ℕ) (hi : i < 2*N) : a i ∈ Ioc 0 (C*N) := by
    have lt := (le_sup (f := a) (mem_range.mpr hi)).trans (lin (2*N) (by omega))
    apply mem_Ioc.mpr
    exact ⟨positive_terms h _, lt.trans (by dsimp [C]; nlinarith)⟩
  let many := (Ioc 0 (C*N)).filter (fun z => 100*(3*u)^512 < z.primeFactors.card)
  let parts := (Ioc 0 (C*N)).filter fun z => T < 2^(part b.primesLE z).card
  have hm : u^5*many.card ≤ N := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < u)
      (by decide : 5 ≤ 40))).trans (mg N b sc)
  have ht : u^5*parts.card ≤ N := few_parts C N b T u b2 tp (by omega)
  have inj : Function.Injective (fun i => a (2*i+1)) := by
    intro i j eq
    have : 2*i+1 = 2*j+1 := injective_terms h eq
    omega
  obtain ⟨S,ct,ft⟩ := strip h E N b
  obtain ⟨s₁,c₁,h₁⟩ := trim S many (fun i => a (2*i+1)) inj
  obtain ⟨s₂,c₂,h₂⟩ := trim s₁ parts (fun i => a (2*i+1)) inj
  obtain ⟨s,c₃,h₃⟩ := trim s₂ parts (fun i => a (2*i)) (by
    intro i j eq
    have : 2*i = 2*j := injective_terms h eq
    omega)
  have hc : u^5*s.card ≤ N := by
    apply code_cost h sc mono hi cost
    intro i hi
    obtain ⟨hi,ff⟩ := h₃ i hi
    obtain ⟨hi,gg⟩ := h₂ i hi
    obtain ⟨hi,ag⟩ := h₁ i hi
    obtain ⟨ii,ip,ns,e1,e2,e3⟩ := ft i hi
    have lo := bounds (2*i) (by omega)
    have up := bounds (2*i+1) (by omega)
    exact ⟨ii,ip,ns,e1,e2,e3,lt_of_le_of_lt
      (le_of_not_gt (fun bad => ag (mem_filter.mpr ⟨up,bad⟩))) tk,
      le_of_not_gt (fun bad => gg (mem_filter.mpr ⟨up,bad⟩)),
      le_of_not_gt (fun bad => ff (mem_filter.mpr ⟨lo,bad⟩))⟩
  have bd : (badBlock a E N b).card ≤ (oddEnd a N).card + 2*(badY a E N b).card +
      2*(lateLabel a E N b).card + many.card + 2*parts.card + s.card := by omega
  have bound : u^5*(badBlock a E N b).card ≤ 16*N := by
    apply (Nat.mul_le_mul_left (u^5) bd).trans
    simp only [mul_add,mul_left_comm (u^5) 2]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < u)
  rw [← mul_assoc,← pow_succ']
  exact bound.trans (Nat.mul_le_mul_right _ (by omega))

end Density258

end

-- Sieve258Tails
section

namespace Sieve258
open Finset Filter Cross258

def residual (P z : ℕ) := z.primeFactors.filter (fun p => P < p)
noncomputable def skewness (P z : ℕ) := ∑ p ∈ residual P z, (p:ℝ)⁻¹

lemma inv_sq_tail (P M : ℕ) (hp : 1 ≤ P) :
    (∑ d ∈ Ioc P M, ((d:ℝ)⁻¹)^2) ≤ (P:ℝ)⁻¹ := by
  by_cases h : M < P
  · rw [Ioc_eq_empty_of_le h.le, sum_empty]; positivity
  suffices (∑ d ∈ Ioc P M, ((d:ℝ)⁻¹)^2) ≤ (P:ℝ)⁻¹ - (M:ℝ)⁻¹ by
    exact this.trans (sub_le_self _ (by positivity))
  have he := le_of_not_gt h
  clear h
  induction M, he using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one hk, sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast (hp.trans hk : 0 < k)
    have hnext : (((k:ℝ)+1)⁻¹)^2 ≤ (k:ℝ)⁻¹ - ((k:ℝ)+1)⁻¹ := by
      field_simp
      linarith
    linarith

lemma skewness_sum (P M : ℕ) (hp : 1 ≤ P) :
    (∑ z ∈ Ioc 0 M, skewness P z) ≤ (P:ℝ)⁻¹*M := by
  calc
    _ ≤ ∑ z ∈ Ioc 0 M, ∑ p ∈ Ioc P M, (p:ℝ)⁻¹ * indicator p z := by
      apply sum_le_sum
      intro z h
      obtain ⟨hz, hz'⟩ := mem_Ioc.mp h
      have hs : residual P z ⊆ Ioc P M := by
        intro p h
        obtain ⟨hf, hq⟩ := mem_filter.mp h
        exact mem_Ioc.mpr ⟨hq, (Nat.le_of_dvd hz (Nat.dvd_of_mem_primeFactors hf)).trans hz'⟩
      have he : skewness P z = ∑ p ∈ residual P z, (p:ℝ)⁻¹ * indicator p z := by
        refine sum_congr rfl fun p hp => ?_
        simp [indicator,Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1]
      rw [he]
      exact sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by unfold indicator; split <;> positivity)
    _ ≤ (∑ p ∈ Ioc P M, ((p:ℝ)⁻¹)^2) * M := by
      rw [sum_comm, sum_mul]
      apply sum_le_sum
      intro p h
      rw [← mul_sum,sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (initial_upper M p) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_sq_tail P M hp) (by positivity)

lemma skewness_upper (u C N : ℕ) (hu : 1 ≤ u) :
    u^20 * ((Ioc 0 (C*N)).filter (fun z => 1 < (u:ℝ)^20 * skewness (u^40) z)).card ≤ C*N := by
  let E := (Ioc 0 (C*N)).filter (fun z => 1 < (u:ℝ)^20 * skewness (u^40) z)
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have h : (E.card:ℝ) ≤ (u:ℝ)^20 * ((↑(u^40):ℝ)⁻¹ * ↑(C*N)) := by
    calc
      _ = ∑ _z ∈ E, (1:ℝ) := by simp
      _ ≤ ∑ z ∈ E, (u:ℝ)^20 * skewness (u^40) z := sum_le_sum fun z hz =>
        (mem_filter.mp hz).2.le
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => by unfold skewness; positivity)).trans (skewness_sum _ _ (one_le_pow₀ hu))
  change u^20 * E.card ≤ C*N
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (u:ℝ)^20)).trans
  rw [Nat.cast_pow]
  field_simp
  exact le_rfl

lemma blocked_size (A : Finset ℕ) (x m P z : ℕ) (ha : A ⊆ Ioc x (x+m))
    (h : ∀ n ∈ A, ∃ p ∈ residual P z, p ∣ n) :
    (A.card:ℝ) ≤ m * skewness P z + z.primeFactors.card := by
  calc
    _ = ∑ _n ∈ A, (1:ℝ) := by simp
    _ ≤ ∑ n ∈ A, ∑ p ∈ residual P z, indicator p n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨p,hp,hpn⟩ := h n hn
      have he : (1:ℝ) = indicator p n := if_pos hpn |>.symm
      rw [he]
      exact single_le_sum (f := fun p => indicator p n) (fun _ _ => by unfold indicator; split <;> norm_num) hp
    _ ≤ ∑ p ∈ residual P z, (m * (p:ℝ)⁻¹ + 1) := by
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      apply (sum_le_sum_of_subset_of_nonneg ha (fun n _ _ => by
        unfold indicator; split <;> norm_num)).trans
      have h := count_error x m p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
      linarith only [(abs_le.mp h).2]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, skewness]
      apply add_le_add le_rfl
      have hs : (residual P z).card ≤ z.primeFactors.card := card_filter_le _ _
      simpa using Nat.cast_le (α := ℝ) |>.mpr hs

end Sieve258

end

-- Sieve258Budget
section

namespace Sieve258
open Finset Filter Cross258

structure Budget (N b u C m : ℕ) : Prop where
  base : Scale N b u
  cpos : 1 ≤ C
  smallC : C ≤ u
  largeU : 10000 ≤ u
  pos : 1 ≤ m
  cost : m * 2^(u^40).primesLE.card ≤ b
  rate : u^20 * (100*(3*u)^512) ≤ m
  few : u^40 * ((Ioc 0 (C*N)).filter (fun z => 100*(3*u)^512 < z.primeFactors.card)).card ≤ N
  pairs : ∀ x y : ℕ, ∀ A B : Finset ℕ, A ⊆ Ioc x (x+m) → B ⊆ Ioc y (y+b) →
    (∀ a ∈ A, ∀ z ∈ B, a.Coprime z) → b < u^30 * B.card → u^20 * A.card ≤ m

lemma bin_scale {u b : ℕ} (hu : 10000 ≤ u) (hb : 1 ≤ b)
    (hl : (u:ℝ)^512 ≤ 5 * Real.log b) :
    2^(u^100) * 2^(u^40).primesLE.card ≤ b := by
  have hu₁ : (10000:ℝ) ≤ u := by exact_mod_cast hu
  have h₁ : (1:ℝ) ≤ u := by linarith
  have hpr : (u^40).primesLE.card ≤ u^40 := by
    have hsub : (u^40).primesLE ⊆ Icc 1 (u^40) :=
      fun p h => mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h).one_lt.le,Nat.le_of_mem_primesLE h⟩
    simpa using card_le_card hsub
  have hpr' : ((u^40).primesLE.card : ℝ) ≤ (u:ℝ)^100 := by
    exact_mod_cast hpr.trans (Nat.pow_le_pow_right (by omega) (by decide : 40 ≤ 100))
  apply (Nat.cast_le (α := ℝ)).mp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [← pow_add, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_pow]
  have hh := pow_le_pow_right₀ h₁ (by decide : 101 ≤ 512)
  rw [show (u:ℝ)^101 = (u:ℝ)^100*u from pow_succ (u:ℝ) 100] at hh
  have hsmall := Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)
  linarith only [hpr',hl,hh,
    mul_le_mul_of_nonneg_left hu₁ (show (0:ℝ) ≤ (u:ℝ)^100 by positivity),
    mul_le_mul_of_nonneg_left hsmall (show (0:ℝ) ≤ (u:ℝ)^100 + (u^40).primesLE.card by positivity)]

lemma bin_rate {u : ℕ} (hu : 10000 ≤ u) : u^20 * (100*(3*u)^512) ≤ 2^(u^100) := by
  have h : 1 ≤ u := by omega
  have hu' : 3*u ≤ u^2 := by nlinarith
  calc
    _ ≤ u^20 * (u * (u^2)^512) := by gcongr; omega
    _ = u^1045 := by rw [← pow_mul, ← pow_succ', ← pow_add]
    _ ≤ (2^u)^1045 := Nat.pow_le_pow_left u.lt_two_pow_self.le _
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) ((show u*1045 ≤ u^2 by nlinarith).trans
        (Nat.pow_le_pow_right h (by decide)))

lemma crossing_arith {m b u : ℕ} {c : ℝ} (hu : 1 ≤ u) (hb : 1 ≤ b)
    (hc : c ≤ (u:ℝ)) (hl : (u:ℝ)^100 ≤ 2 * Real.log m)
    (A B : ℕ) (hB : b < u^30 * B)
    (h : (A:ℝ)*B*Real.log m ≤ c*m*b) (hu₂ : 2 ≤ u) : u^20*A ≤ m := by
  have hub : (2:ℝ) ≤ u := by exact_mod_cast hu₂
  have hup : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hbig : (b:ℝ) ≤ (u:ℝ)^30*B := by exact_mod_cast hB.le
  have hsp : 2 * c * (u:ℝ)^50 ≤ (u:ℝ)^100 := by
    calc
      _ ≤ (u:ℝ) * u * (u:ℝ)^50 :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans
          (mul_le_mul_of_nonneg_right hub (by positivity))) (by positivity)
      _ = (u:ℝ)^52 := by ring
      _ ≤ _ := pow_le_pow_right₀ hup (by decide)
  have hm : 0 ≤ Real.log m := by nlinarith [show (0:ℝ) ≤ (u:ℝ)^100 by positivity]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_of_mul_le_mul_right _ (show 0 < (u:ℝ)^100*b by positivity)
  calc
    _ ≤ ((u:ℝ)^20 * A) * ((2 * Real.log m) * ((u:ℝ)^30*B)) := by gcongr
    _ = 2*(u:ℝ)^50 * (A*B*Real.log m) := by ring
    _ ≤ 2*(u:ℝ)^50 * (c*m*b) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2*c*(u:ℝ)^50) * (m*b) := by ring
    _ ≤ _ := by
      rw [show (m:ℝ) * ((u:ℝ)^100*b) = (u:ℝ)^100 * (m*b) by ring]
      exact mul_le_mul_of_nonneg_right hsp (by positivity)

lemma budget_exists (C : ℕ) (hc : 1 ≤ C) :
    ∀ᶠ u : ℕ in atTop, ∀ N b : ℕ, Scale N b u → ∃ m, Budget N b u C m := by
  obtain ⟨c,_,hc'⟩ := cross
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [few_many C hc, eventually_ge_atTop C, eventually_ge_atTop 10000,
    hnat.eventually_ge_atTop c] with u hmany hcu hu huc
  intro N b hs
  have hm := bin_scale hu hs.bp hs.logb
  let m := 2^(u^100)
  have hpos : 1 ≤ m := one_le_pow₀ (by decide : (1:ℕ) ≤ 2)
  have hmb : m ≤ b := (Nat.le_mul_of_pos_right _
    (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))).trans hm
  refine ⟨m,hs,hc,hcu,hu,hpos,hm,bin_rate hu,hmany N b hs,?_⟩
  intro x y A B ha hb hcop hB
  have h := hc' x y m b hpos hs.bp A B ha hb hcop
  rw [min_eq_left hmb] at h
  refine crossing_arith (by omega) hs.bp huc ?_ _ _ hB h hs.ub
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at hl
  rw [show m = 2^(u^100) from rfl, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow]
  nlinarith [show (0:ℝ) ≤ (u:ℝ)^100 by positivity]

end Sieve258

end

-- Sieve258Visits
section

namespace Sieve258
open Finset Cross258 OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

def sig (a : ℕ → ℕ) (u p : ℕ) := part (u^40).primesLE (a (2*p+1))

def good (a : ℕ → ℕ) (u p : ℕ) : Prop :=
  (a (2*p)).primeFactors.card ≤ 100*(3*u)^512 ∧ (u:ℝ)^20 * skewness (u^40) (a (2*p)) ≤ 1

def bin (m n : ℕ) := (n-1)/m

lemma in_bin {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    n ∈ Ioc (bin m n * m) (bin m n * m + m) := by
  have h := Nat.div_mul_le_self (n-1) m
  have hu := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self ((n-1)/m))
  rw [Nat.succ_mul] at hu
  rw [mem_Ioc, bin]
  omega

lemma sig_sub {a : ℕ → ℕ} {u p : ℕ} : sig a u p ⊆ (u^40).primesLE := filter_subset _ _

lemma sig_dvd {a : ℕ → ℕ} (h : IsA258076 a) (u p : ℕ) :
    mass (sig a u p) ∣ a (2*p+1) := by
  have hp : ∀ k ∈ sig a u p, Nat.Prime k := fun k h => Nat.prime_of_mem_primesLE (sig_sub h)
  exact (mass_dvd hp (positive_terms h _).ne').mpr (fun _ h => (mem_filter.mp h).2)

lemma lag_skip {a : ℕ → ℕ} (h : IsA258076 a) {p q : ℕ}
    (hq : share q) (hqp : q < p) (hlt : a (2*p+1) < a (2*q+1)) :
    (a (2*q)).Coprime (a (2*q+1)) ∧ ¬ (a (2*q)).Coprime (a (2*p+1)) := by
  have q0 : q ≠ 0 := by
    rintro rfl
    simp [h.2.1] at hlt
    have hne : a (2*p+1) ≠ 1 := fun e =>
      absurd (injective_terms h (e.trans h.1.symm)) (by omega)
    have hp := positive_terms h (2*p+1)
    omega
  have hn := OMA.ThueMorseSupport.before_share (i := 2*q+1) (by omega) hq
  have hspec := h.2.2 (2*q+1) (by omega)
  constructor
  · have hc := hspec.1.2.2.2 hn
    rw [Nat.add_sub_cancel] at hc
    exact hc.symm
  · intro hm
    apply not_le_of_gt hlt
    apply hspec.2
    refine ⟨positive_terms h _,?_,fun e => (hn e).elim,?_⟩
    · intro i hi hi'
      have := injective_terms h hi'
      omega
    · intro _
      rw [Nat.add_sub_cancel]
      exact hm.symm

lemma lag_prime {a : ℕ → ℕ} (h : IsA258076 a) {u p q d : ℕ}
    (hq : share q) (hqp : q < p) (hlt : a (2*p+1) < a (2*q+1))
    (he : sig a u p = sig a u q) (hd : d = mass (sig a u p)) :
    ∃ k ∈ residual (u^40) (a (2*q)), k ∣ a (2*p+1) / d := by
  obtain ⟨hc,hbad⟩ := lag_skip h hq hqp hlt
  obtain ⟨k,hk,hkq,hkp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hlarge : u^40 < k := by
    by_contra! hsmall
    have hsig : k ∈ sig a u p := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hsmall,hk⟩,hkp⟩
    rw [he] at hsig
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨k,hk,hkq,(mem_filter.mp hsig).2⟩ hc
  have hn : ¬ k ∣ d := by
    rw [hd]
    intro hdiv
    have hfac := Nat.primeFactors_prod (s := sig a u p) (fun _ h => Nat.prime_of_mem_primesLE (sig_sub h))
    have hp := mass_pos (S := sig a u p) (fun _ h => Nat.prime_of_mem_primesLE (sig_sub h))
    have hm := (Nat.mem_primeFactors_of_ne_zero hp.ne').mpr ⟨hk,hdiv⟩
    unfold mass at hm
    rw [hfac] at hm
    exact Nat.not_le.mpr hlarge (Nat.le_of_mem_primesLE (sig_sub hm))
  have hdiv := sig_dvd h u p
  rw [← hd] at hdiv
  refine ⟨k,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hk,hkq,(positive_terms h _).ne'⟩,hlarge⟩,?_⟩
  exact (hk.dvd_mul.mp (show k ∣ d * (a (2*p+1)/d) by rw [Nat.mul_div_cancel' hdiv]; exact hkp)).resolve_left hn

lemma lag_count {N b u C m : ℕ} (g : Budget N b u C m) {x z : ℕ} {A : Finset ℕ}
    (hω : z.primeFactors.card ≤ 100*(3*u)^512) (hw : (u:ℝ)^20 * skewness (u^40) z ≤ 1)
    (ha : A ⊆ Ioc x (x+m)) (h : ∀ n ∈ A, ∃ p ∈ residual (u^40) z, p ∣ n) :
    u^20*A.card ≤ 2*m := by
  have hr : (u:ℝ)^20 * z.primeFactors.card ≤ m := by
    exact_mod_cast (Nat.mul_le_mul_left (u^20) hω).trans g.rate
  have hA := blocked_size A x m (u^40) z ha h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [hr,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hA (by positivity : (0:ℝ) ≤ (u:ℝ)^20)]

end Sieve258

end

-- Sieve258Grid
section

namespace Sieve258
open Finset

lemma fiber_bound {F : Finset ℕ} (f : ℕ → ℕ) {L K m : ℕ}
    (hb : ∀ p ∈ F, f p < L) (hc : ∀ k, ∀ G ⊆ F, G.Nonempty →
      (∀ p ∈ G, f p = k) → K * G.card ≤ m) : K * F.card ≤ L*m := by
  have h : (F : Set ℕ).MapsTo f (range L) := fun p hp => mem_range.mpr (hb p hp)
  rw [card_eq_sum_card_fiberwise h, mul_sum]
  apply le_trans (b := ∑ _ ∈ range L, m) _ (by simp)
  apply sum_le_sum
  intro k _
  let G := F.filter (fun p => f p = k)
  by_cases hg : G.Nonempty
  · exact hc k G (filter_subset _ _) hg (fun p hp => (mem_filter.mp hp).2)
  · have he := not_nonempty_iff_eq_empty.mp hg
    change K * G.card ≤ m
    simp [he]

lemma grid_bound {F : Finset ℕ} (t l : ℕ → ℕ) {J H K m : ℕ}
    (ht : ∀ p ∈ F, t p < J) (hl : ∀ p ∈ F, l p < H)
    (front : ∀ i k : ℕ, ∀ G ⊆ F, (∀ p ∈ G, t p = i ∧ l p = k) → K*G.card ≤ m)
    (late : ∀ q ∈ F, ∀ k < l q, ∀ G ⊆ F, (∀ p ∈ G, t q < t p ∧ l p = k) → K*G.card ≤ 2*m) :
    K*F.card ≤ 3*(J+H)*m := by
  let B := fun p => ∃ q ∈ F, t q < t p ∧ l p < l q
  have ha : K*(F.filter B).card ≤ H*(2*m) := by
    apply fiber_bound l (fun p hp => hl p (mem_filter.mp hp).1)
    intro k G hs hn hk
    have hn' : (G.image t).Nonempty := hn.image t
    obtain ⟨p',hp',ht'⟩ := mem_image.mp (min'_mem _ hn')
    obtain ⟨q',hq',htq',hlq'⟩ := (mem_filter.mp (hs hp')).2
    refine late q' hq' k (by rw [← hk p' hp']; exact hlq') G
      (hs.trans (filter_subset _ _)) (fun j hj => ⟨?_,hk j hj⟩)
    exact htq'.trans_le (ht'.trans_le (min'_le _ _ (mem_image_of_mem t hj)))
  have hb : K*(F.filter (fun p => ¬ B p)).card ≤ (J+H)*m := by
    apply fiber_bound (fun p => t p + l p)
      (fun p hp => Nat.add_lt_add (ht p (mem_filter.mp hp).1) (hl p (mem_filter.mp hp).1))
    intro k G hs hn hk
    obtain ⟨q,hq⟩ := hn
    obtain ⟨hqf,hqb⟩ := mem_filter.mp (hs hq)
    apply front (t q) (l q) G (hs.trans (filter_subset _ _))
    intro p hp
    obtain ⟨hpf,hpb⟩ := mem_filter.mp (hs hp)
    have he : t p + l p = t q + l q := (hk p hp).trans (hk q hq).symm
    rcases lt_trichotomy (t p) (t q) with h|h|h
    · exact (hqb ⟨p,hpf,h,by omega⟩).elim
    · exact ⟨h,by omega⟩
    · exact (hpb ⟨q,hqf,h,by omega⟩).elim
  rw [← card_filter_add_card_filter_not B,mul_add]
  nlinarith

end Sieve258

end

-- Sieve258Class
section

namespace Sieve258
open Finset Cross258 OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

def charged (a : ℕ → ℕ) (F : Finset ℕ) (b u : ℕ) :=
  ∀ p ∈ F, ∃ (x : ℕ) (B : Finset ℕ), B ⊆ Ioc x (x+b) ∧ b < u^30 * B.card ∧
    ∀ q ∈ F, q/b = p/b → ∀ z ∈ B, (a (2*q+1)).Coprime z

lemma class_bound {N b u C m : ℕ} {a : ℕ → ℕ} (h : IsA258076 a) (g : Budget N b u C m)
    (F : Finset ℕ) (S : Finset ℕ) (ss : S ⊆ (u^40).primesLE)
    (hf : ∀ p ∈ F, share p ∧ p < N ∧ a (2*p+1) ≤ C*N ∧ good a u p ∧ sig a u p = S)
    (hfee : charged a F b u) :
    u^20*F.card ≤ 3*(N/b + (C*N/mass S/m+1))*m := by
  let d := mass S
  let v := fun p => a (2*p+1)/d
  have hd : 0 < d := mass_pos (fun p hp => Nat.prime_of_mem_primesLE (ss hp))
  have hbp := g.base.bp
  have he (p : ℕ) (hp : p ∈ F) : d * v p = a (2*p+1) := by
    have hdiv := sig_dvd h u p
    rw [(hf p hp).2.2.2.2] at hdiv
    exact Nat.mul_div_cancel' hdiv
  have hp (p : ℕ) (hpf : p ∈ F) : 0 < v p := by
    by_contra! hn
    have h₀ := he p hpf
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at h₀
    exact (positive_terms h _).ne h₀
  have hsub (G : Finset ℕ) (hs : G ⊆ F) (k : ℕ) (hk : ∀ p ∈ G, bin m (v p) = k) :
      G.image v ⊆ Ioc (k*m) (k*m+m) := by
    intro n hn
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hn
    rw [← hk p hp']
    exact in_bin g.pos (hp p (hs hp'))
  have hi (G : Finset ℕ) (hs : G ⊆ F) : (G.image v).card = G.card := by
    apply card_image_of_injOn
    intro p hpf q hqf hh
    have h₁ : a (2*p+1) = a (2*q+1) := by rw [← he p (hs hpf), ← he q (hs hqf),hh]
    have := injective_terms h h₁
    omega
  apply grid_bound (fun p => p/b) (fun p => bin m (v p))
  · exact fun p hpf => (Nat.div_lt_iff_lt_mul hbp).mpr
      (by rw [Nat.div_mul_cancel g.base.divide]; exact (hf p hpf).2.1)
  · intro p hpf
    apply Nat.lt_succ_of_le
    exact Nat.div_le_div_right ((Nat.sub_le _ _).trans
      (Nat.div_le_div_right (hf p hpf).2.2.1))
  · intro j k G hs hk
    by_cases hn : G.Nonempty
    · obtain ⟨p,hpg⟩ := hn
      obtain ⟨x,B,hB,hb,hc⟩ := hfee p (hs hpg)
      rw [← hi G hs]
      apply g.pairs _ _ _ B (hsub G hs k (fun q hq => (hk q hq).2)) hB _ hb
      intro vq hvq z hz
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hvq
      refine (hc q (hs hq) ((hk q hq).1.trans (hk p hpg).1.symm) z hz).coprime_dvd_left ?_
      exact ⟨d, (he q (hs hq)).symm.trans (Nat.mul_comm d (v q))⟩
    · simp [not_nonempty_iff_eq_empty.mp hn]
  · intro q hq k hlt G hs hk
    have hgood := (hf q hq).2.2.2.1
    rw [← hi G hs]
    apply lag_count g hgood.1 hgood.2 (hsub G hs k (fun p h => (hk p h).2))
    intro n hn
    obtain ⟨p,hpg,rfl⟩ := mem_image.mp hn
    have hpf := hs hpg
    have hqp : q < p := lt_of_not_ge fun h => (hk p hpg).1.not_ge (Nat.div_le_div_right h)
    have hlt' : v p < v q := by
      have hbin : bin m (v p) < bin m (v q) := (hk p hpg).2.trans_lt hlt
      by_contra! h
      exact hbin.not_ge (Nat.div_le_div_right (Nat.sub_le_sub_right h 1))
    have hlt'' : a (2*p+1) < a (2*q+1) := by
      rw [← he p hpf, ← he q hq]
      exact Nat.mul_lt_mul_of_pos_left hlt' hd
    exact lag_prime h (hf q hq).1 hqp hlt''
      ((hf p hpf).2.2.2.2.trans (hf q hq).2.2.2.2.symm)
      (congrArg mass (hf p hpf).2.2.2.2.symm)

end Sieve258

end

-- Sieve258Packet
section

namespace Sieve258
open Finset Filter Cross258 OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

lemma location {a : ℕ → ℕ} {b p j t : ℕ} (hb : 0 < b)
    (hp : p ∈ triggers a b j t) : p / b = j ∧ share p ∧ t < a (2*p+2) := by
  obtain ⟨hi,h⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have h₁ := (Nat.le_div_iff_mul_le hb).mpr hl
  have h₂ := (Nat.div_lt_iff_lt_mul hb).mpr hu
  exact ⟨by omega,h⟩

lemma trigger_cross {a : ℕ → ℕ} (h : IsA258076 a) {b p j t v : ℕ}
    (hp : p ∈ triggers a b j t)
    (hv : v ≤ t ∧ ∃ i, 2*((j+1)*b) < i ∧ a i = v) : (a (2*p+1)).Coprime v := by
  obtain ⟨hi,hs,hl⟩ := mem_filter.mp hp
  obtain ⟨hv',i,hii,rfl⟩ := hv
  obtain ⟨_,hup⟩ := mem_Ico.mp hi
  have hm : thueMorse (2*p+2-1) = thueMorse (2*p+2) := hs
  by_contra hc
  apply not_le_of_gt (hv'.trans_lt hl)
  apply (h.2.2 (2*p+2) (by omega)).2
  refine ⟨positive_terms h i,?_,fun _ => ?_,fun e => (e hm).elim⟩
  · intro k hk he
    have := injective_terms h he
    omega
  · exact fun e => hc e.symm

lemma packet {a : ℕ → ℕ} (h : IsA258076 a) {N b u : ℕ} (sc : Scale N b u) :
    ∃ E F : Finset ℕ, E.card * b ≤ u^6 * F.card ∧
      (∀ j < N/b, j ∉ E → Strong a N b u j) ∧
      (∀ p ∈ F, share p ∧ p < N) ∧ charged a F b u := by
  classical
  let E := (range (N/b)).filter fun j => ¬ Strong a N b u j
  have hex : ∀ j ∈ E, ∃ t x : ℕ, ∃ B : Finset ℕ, b ≤ u^6*(triggers a b j t).card ∧
      B ⊆ Ioc x (x+b) ∧ b < u^30 * B.card ∧
      ∀ v ∈ B, v ≤ t ∧ ∃ i, 2*((j+1)*b) < i ∧ a i = v := by
    intro j hj
    have nh := (mem_filter.mp hj).2
    unfold Strong at nh
    push Not at nh
    obtain ⟨t,ht,x,B,hx,hb,hB⟩ := nh
    refine ⟨t,x,B,ht,hx,hB,?_⟩
    intro v hv
    obtain ⟨hv',i,hi,_,he⟩ := hb v hv
    exact ⟨hv',i,hi,he⟩
  choose! t x B hw using hex
  let G := fun j => triggers a b j (t j)
  let F := E.biUnion G
  have hin {p : ℕ} (hp : p ∈ F) : p/b ∈ E ∧ p ∈ G (p/b) := by
    obtain ⟨j,hj,hpg⟩ := mem_biUnion.mp hp
    rw [(location sc.bp hpg).1]
    exact ⟨hj,hpg⟩
  refine ⟨E,F,?_,?_,?_,?_⟩
  · have hpair : (E : Set ℕ).PairwiseDisjoint G := by
      intro i _ j _ hij
      exact disjoint_left.mpr fun p hpi hpj =>
        hij ((location sc.bp hpi).1.symm.trans (location sc.bp hpj).1)
    rw [show F.card = ∑ i ∈ E, (G i).card from card_biUnion hpair, mul_sum]
    simpa using sum_le_sum (s := E) (f := fun _ => b) (g := fun i => u^6*(G i).card)
      (fun i h => (hw i h).1)
  · intro j hj he
    exact of_not_not (fun h => he (mem_filter.mpr ⟨mem_range.mpr hj,h⟩))
  · intro p hp
    obtain ⟨h₁,h₂⟩ := hin hp
    have hlt := (Nat.div_lt_iff_lt_mul sc.bp).mp (mem_range.mp (mem_filter.mp h₁).1)
    exact ⟨(location sc.bp h₂).2.1,hlt.trans_le (Nat.div_mul_le_self N b)⟩
  · intro p hp
    have hy := hw (p/b) (hin hp).1
    refine ⟨x (p/b), B (p/b), hy.2.1, hy.2.2.1, ?_⟩
    intro q hq he v hv
    have hq' := (hin hq).2
    rw [he] at hq'
    exact trigger_cross h hq' (hy.2.2.2 v hv)

end Sieve258

end

-- Sieve258Bill
section

namespace Sieve258
open Finset Filter Cross258

lemma overhead {N b u C m : ℕ} (g : Budget N b u C m) :
    ((N/b+1)*m)*2^(u^40).primesLE.card ≤ 2*N := by
  have hb : b ≤ N := (Nat.le_mul_of_pos_right _ g.base.bp).trans g.base.thin
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ g.cost).trans ?_
  rw [add_mul,Nat.div_mul_cancel g.base.divide]
  omega

lemma unit_weight {u : ℕ} (hu : 2 ≤ u) : total (u^40).primesLE ≤ 640 * u := by
  have ht : 2 ≤ u^40 := hu.trans (Nat.le_self_pow (by decide) _)
  have h := total_le (u^40) ht (u^40).primesLE (fun p hp => ⟨Nat.prime_of_mem_primesLE hp,
    Nat.le_of_mem_primesLE hp⟩)
  rw [Nat.cast_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h, Real.log_le_self (Nat.cast_nonneg (α := ℝ) u)]

lemma div_bill (N C m : ℕ) (U : Finset ℕ) :
    (↑(∑ S ∈ U.powerset, C*N/mass S/m*m) : ℝ) ≤ total U * C * N := by
  rw [total_eq,Nat.cast_sum, sum_mul, sum_mul]
  apply sum_le_sum
  intro S h
  have h₁ := Nat.div_mul_le_self (C*N/mass S) m
  have h₂ := initial_upper (C*N) (mass S)
  rw [count_initial, Nat.cast_mul C N] at h₂
  rw [mul_assoc]
  exact (Nat.cast_le.mpr h₁).trans h₂

lemma sum_budget {N b u C m : ℕ} (g : Budget N b u C m) :
    (∑ S ∈ (u^40).primesLE.powerset, 3*(N/b + (C*N/mass S/m+1))*m) ≤ u^3*N := by
  let U := (u^40).primesLE
  have hu := g.largeU
  have h₁ : (∑ _S ∈ U.powerset, (N/b+1)*m) ≤ 2*N := by
    rw [sum_const,smul_eq_mul,card_powerset,Nat.mul_comm (2^U.card)]
    exact overhead g
  have h₂ : (∑ S ∈ U.powerset, C*N/mass S/m*m) ≤ 640*u^2*N := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply (div_bill N C m U).trans
    push_cast
    rw [sq, ← mul_assoc (640:ℝ)]
    have hC : (C:ℝ) ≤ u := by exact_mod_cast g.smallC
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (unit_weight g.base.ub) hC (by positivity) (by positivity)) (by positivity)
  calc
    _ = 3*((∑ _S ∈ U.powerset, (N/b+1)*m) + ∑ S ∈ U.powerset, C*N/mass S/m*m) := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ ≤ 3*(2*N+640*u^2*N) := Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)
    _ ≤ _ := by
      rw [← add_mul, ← mul_assoc]
      apply Nat.mul_le_mul_right
      nlinarith [Nat.mul_le_mul_right (u^2) hu]

lemma affordable {u N C A B : ℕ} (hu : 10000 ≤ u) (hC : C ≤ u)
    (hgood : u^20 * A ≤ u^3 * N) (hbad : u^20 * B ≤ N + C*N) :
    u^12 * (A+B) ≤ N := by
  have hp : 0 < u := by omega
  have h : u^3 + (1+C) ≤ u^8 := by
    have h₁ : u ≤ u^3 := Nat.le_self_pow (by decide) _
    have h₂ := Nat.mul_le_mul_right (u^3) hu
    refine le_trans ?_ (Nat.pow_le_pow_right hp (by decide : 4 ≤ 8))
    rw [show u^4 = u * u^3 by ring]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u^8 by positivity)
  rw [← mul_assoc,← pow_add,mul_add]
  calc
    _ ≤ u^3*N + (N+C*N) := Nat.add_le_add hgood hbad
    _ = (u^3+(1+C))*N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

end Sieve258

end

-- Sieve258Blocks
section

namespace Sieve258
open Finset Filter Cross258 OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

lemma atypical {a : ℕ → ℕ} {N b u C m : ℕ} (h : IsA258076 a)
    (g : Budget N b u C m) (F : Finset ℕ) (hf : ∀ p ∈ F, a (2*p) ≤ C*N ∧ ¬ good a u p) :
    u^20 * F.card ≤ N + C*N := by
  let V := (Ioc 0 (C*N)).filter fun z => 100*(3*u)^512 < z.primeFactors.card
  let W := (Ioc 0 (C*N)).filter fun z => 1 < (u:ℝ)^20 * skewness (u^40) z
  have hsub : F.image (fun p => a (2*p)) ⊆ V ∪ W := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hh,hbad⟩ := hf p hp
    have hm := mem_Ioc.mpr ⟨positive_terms h _, hh⟩
    unfold good at hbad
    by_cases hc : (a (2*p)).primeFactors.card ≤ 100*(3*u)^512
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hm,lt_of_not_ge fun he => hbad ⟨hc,he⟩⟩))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨hm,lt_of_not_ge hc⟩))
  have hi : Function.Injective (fun p => a (2*p)) := fun p q he =>
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (injective_terms h he)
  have hs := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ hi] at hs
  apply (Nat.mul_le_mul_left _ hs).trans
  rw [mul_add]
  have hu : 1 ≤ u := (show 1 ≤ 2 by decide).trans g.base.ub
  exact Nat.add_le_add ((Nat.mul_le_mul_right V.card (Nat.pow_le_pow_right hu
    (by decide : 20 ≤ 40))).trans g.few) (skewness_upper u C N hu)

lemma many_good {a : ℕ → ℕ} {N b u C m : ℕ} (h : IsA258076 a)
    (g : Budget N b u C m) (F : Finset ℕ)
    (hf : ∀ p ∈ F, share p ∧ p < N ∧ a (2*p+1) ≤ C*N ∧ good a u p)
    (hfee : charged a F b u) :
    u^20 * F.card ≤ u^3*N := by
  have hm : (F : Set ℕ).MapsTo (sig a u) (u^40).primesLE.powerset :=
    fun p _ => mem_powerset.mpr sig_sub
  rw [card_eq_sum_card_fiberwise hm, mul_sum]
  apply le_trans _ (sum_budget g)
  apply sum_le_sum
  intro S hs
  apply class_bound h g _ S (mem_powerset.mp hs)
  · intro p hp
    obtain ⟨hf',he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hf p hf'
    exact ⟨h₁,h₂,h₃,h₄,he⟩
  intro p hp
  obtain ⟨x,B,hB,hc,hcop⟩ := hfee p (mem_filter.mp hp).1
  exact ⟨x,B,hB,hc,fun q hq => hcop q (mem_filter.mp hq).1⟩

theorem strong_blocks {a : ℕ → ℕ} (h : IsA258076 a) {r : ℕ} (hr : 0 < r)
    (miss : ∀ i, a i ≠ r) : ∀ᶠ u : ℕ in atTop, ∀ N b : ℕ, Scale N b u →
    ∃ E : Finset ℕ, u^6*(E.card*b) ≤ N ∧ ∀ j < N/b, j ∉ E → Strong a N b u j := by
  classical
  obtain ⟨L,hL⟩ := OMA.ThueMorseSupport.linear h hr miss
  let C := 4*L+1
  filter_upwards [budget_exists C (by unfold C; omega)] with u hB
  intro N b sc
  obtain ⟨m,g⟩ := hB N b sc
  obtain ⟨E,F,hE,hstrong,hf,hfee⟩ := packet h sc
  have hn := sc.np
  have high (i : ℕ) (hi : i < 4*N) : a i ≤ C*N := by
    apply (le_sup (f := a) (mem_range.mpr hi)).trans
    apply (hL (4*N) (by omega)).trans
    dsimp only [C]
    nlinarith
  have hgood := many_good h g (F.filter (good a u)) (by
    intro p hp
    obtain ⟨hpf,hg⟩ := mem_filter.mp hp
    obtain ⟨hs,hl⟩ := hf p hpf
    exact ⟨hs,hl,high _ (by omega),hg⟩) (by
    intro p hp
    obtain ⟨x,B,hB,hc,hcop⟩ := hfee p (mem_filter.mp hp).1
    exact ⟨x,B,hB,hc,fun q hq => hcop q (mem_filter.mp hq).1⟩)
  have hbad := atypical h g (F.filter (fun p => ¬ good a u p)) (by
    intro p hp
    obtain ⟨hpf,hg⟩ := mem_filter.mp hp
    have hl := (hf p hpf).2
    exact ⟨high _ (by omega),hg⟩)
  have hh := affordable g.largeU g.smallC hgood hbad
  rw [card_filter_add_card_filter_not] at hh
  refine ⟨E, (Nat.mul_le_mul_left _ hE).trans ?_, hstrong⟩
  rw [← mul_assoc,← pow_add]
  exact hh

end Sieve258

end

-- ServiceFull258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}


lemma service_full (h : IsA258076 a) (hr : 0 < r) (miss : ∀ i, a i ≠ r) :
    ServeEstimate a :=
  intervals h hr miss (Density258.block_bad h hr miss) (Sieve258.strong_blocks h hr miss)

end Cross258

end

-- Cut258Numeric
section

namespace Cut258
open Filter

private lemma small_log_aux {n : ℕ} (h : 8 ≤ n) : n*(4+n) ≤ 2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    linarith only [ih,hn,Nat.zero_le (n^2)]

lemma large_log_pow (B m : ℕ) (hm : m ≤ 511) :
    ∀ᶠ L : ℕ in atTop, ∀ r ≥ L, B*(U r)^m*(1+Nat.log 2 (4*r+2)) ≤ r := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    U_tendsto.eventually (eventually_ge_atTop (max B 8))] with L hL hu
  intro r hr
  have u : max B 8 ≤ U r := hu.trans (U_mono hr)
  have up := U_pos r
  let n := Nat.log 2 r
  have l : (U r)^512 ≤ n := by
    have c := Nat.log_mono_right (b:=2) (U_band (hL.trans hr)).1
    rw [Nat.log_pow (by decide)] at c
    exact c
  have b : B*(U r)^m ≤ n := by
    calc
      _ ≤ U r*(U r)^m := Nat.mul_le_mul_right _ ((le_max_left _ _).trans u)
      _ = U r^(m+1) := (pow_succ' _ _).symm
      _ ≤ _ := (Nat.pow_le_pow_right up (by omega : m+1 ≤ 512)).trans l
  have d : 1+Nat.log 2 (4*r+2) ≤ 4+n := by
    have q : r < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide) r
    have w : 4*r+2 < 2^(n+3) := by
      rw [show n+3 = (n+1)+2 by omega,pow_add]
      omega
    have q' := Nat.log_lt_of_lt_pow (by omega) w
    omega
  have n₀ : 8 ≤ n := le_trans ((le_max_right _ _).trans u)
    ((Nat.le_self_pow (by decide) _).trans l)
  exact (Nat.mul_le_mul b d).trans ((small_log_aux n₀).trans (Nat.pow_log_le_self 2 (by omega)))

lemma large_log (B : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ r ≥ L, B*(U r)^10*(1+Nat.log 2 (4*r+2)) ≤ r :=
  large_log_pow _ _ (by decide)

end Cut258

end

-- FieldBuild258
section

namespace Cross258
open Finset Cut258 Filter

theorem field_build (t : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ G : ℕ, 1 ≤ G → ∀ᶠ L : ℕ in atTop, ∀ (a : ℕ → ℕ) (N T : ℕ),
      Light a L N T → (∀ r ∈ Icc L N, UniformServe a T r (U r)) →
      ∀ r ∈ Icc L N, FieldAt a t T r G C := by
  obtain ⟨C,hc,ev⟩ := Sieve258.local_bounds
  obtain ⟨u₀,hu₀⟩ := eventually_atTop.mp ev
  refine ⟨C,hc,?_⟩
  intro G gp
  let A := (t+100)+(2*t+3)
  filter_upwards [eventually_ge_atTop 2,U_tendsto.eventually_ge_atTop (8*G+u₀),
    U_log, large_log_pow (G*A) 1 (by decide)] with L hl hu hlog cost
  intro a N T light serve r hr
  have lr := (mem_Icc.mp hr).1
  have rl := hl.trans lr
  have gu := hu.trans (U_mono lr)
  obtain ⟨up,loc⟩ := hu₀ (U r) (by omega)
  obtain ⟨sz,st⟩ := light r hr
  refine ⟨gp,hc,by omega,by omega,?_,up,
    fun x d hd => (loc x d (hlog r lr d hd)).1,
    fun x d hd => (loc x d (hlog r lr d hd)).2,
    fun z lo hi => light_omega rl (sz z lo hi),
    fun v le tv => light_omega rl (st v le tv),serve r hr⟩
  calc
    _ ≤ G*U r * (A*(1+Nat.log 2 (4*r+2))) := by
      apply Nat.mul_le_mul_left
      dsimp [tax,A]
      rw [add_mul (t+100) (2*t+3)]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
    _ = G*A*(U r)^1*(1+Nat.log 2 (4*r+2)) := by ring
    _ ≤ _ := cost r lr

end Cross258

end

-- Cut258Div
section

namespace Cut258
open Finset

lemma divisor_lower {n : ℕ} (hn : n ≠ 0) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn]
  calc
    2^n.primeFactors.card = ∏ _i ∈ n.primeFactors, 2 := by simp
    _ ≤ _ := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
      have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp)
      omega

lemma harmonic (Y e : ℕ) : ∑ d ∈ Ico 1 (2^e), Y/d ≤ e*Y := by
  induction e with
  | zero => simp
  | succ e ih =>
    have b : 0 < 2^e := by positivity
    rw [← sum_Ico_consecutive _ b (by rw [pow_succ]; omega)]
    have c : ∑ d ∈ Ico (2^e) (2^(e+1)), Y/d ≤ Y := by
      calc
        _ ≤ ∑ _d ∈ Ico (2^e) (2^(e+1)), Y/2^e :=
          sum_le_sum fun d hd => Nat.div_le_div_left (mem_Ico.mp hd).1 b
        _ = 2^e * (Y/2^e) := by
          rw [sum_const,Nat.card_Ico,pow_succ,nsmul_eq_mul,
            show 2^e * 2 - 2^e = 2^e by omega]; simp
        _ ≤ _ := Nat.mul_div_le _ _
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih c

lemma divisors_total {Y e : ℕ} (h : Y < 2^e) :
    ∑ n ∈ range (Y+1), n.divisors.card ≤ e*Y := by
  let R := fun (n d : ℕ) => n ≠ 0 ∧ d ∣ n
  have dec : ∀ n d, Decidable (R n d) := fun n d => by unfold R; infer_instance
  calc
    _ ≤ ∑ n ∈ range (Y+1), (bipartiteAbove R (Ico 1 (2^e)) n).card := by
      refine sum_le_sum fun n hn => card_le_card fun d hd => ?_
      obtain ⟨dvd,nz⟩ := Nat.mem_divisors.mp hd
      have lo : 0 < d := Nat.pos_of_dvd_of_pos dvd (Nat.pos_of_ne_zero nz)
      have hi := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dvd
      have := mem_range.mp hn
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,nz,dvd⟩
    _ = ∑ d ∈ Ico 1 (2^e), Y/d := by
      rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
      apply sum_congr rfl
      intro d _
      rw [← Nat.card_multiples' Y d]
      congr 1
      ext x
      simp [bipartiteBelow,R]
    _ ≤ _ := harmonic _ _

def crowded (r Y : ℕ) := (range (Y+1)).filter fun n => r^50 < 2^n.primeFactors.card

lemma crowded_cost {Y e r : ℕ} (h : Y < 2^e) (hr : 1 ≤ r) :
    (crowded r Y).card * r^50 ≤ e*Y := by
  calc
    _ = ∑ _n ∈ crowded r Y, r^50 := by simp
    _ ≤ ∑ n ∈ crowded r Y, n.divisors.card := by
      refine sum_le_sum fun n hn => ?_
      have low := (mem_filter.mp hn).2
      apply low.le.trans
      apply divisor_lower
      intro eq
      have u : 1 ≤ r^50 := Nat.one_le_pow 50 r hr
      rw [eq] at low
      simp at low
      omega
    _ ≤ ∑ n ∈ range (Y+1), n.divisors.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := divisors_total h

end Cut258

end

-- Cut258Light
section

namespace Cut258
open Finset Cross258 OMA.S_oeis_a258076

def zone (a : ℕ → ℕ) (r Y N : ℕ) :=
  ((crowded r Y).biUnion fun n => Icc (n/2-8*r) (n/2+8*r)) ∪
  (((range N).filter fun v => blockVal a v ∈ crowded r Y).biUnion
    fun v => Icc v (v+8*r))

lemma zone_bound {a : ℕ → ℕ} (h : IsA258076 a) {r Y N : ℕ} (hr : 0 < r) :
    (zone a r Y N).card ≤ 28*(crowded r Y).card*r := by
  let P := (range N).filter fun v => blockVal a v ∈ crowded r Y
  have hp : P.card ≤ (crowded r Y).card := by
    rw [← card_image_of_injective P (block_inj h)]
    apply card_le_card
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hv).2
  have b : ((crowded r Y).biUnion fun n => Icc (n/2-8*r) (n/2+8*r)).card ≤
      (crowded r Y).card * (17*r) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _n ∈ crowded r Y, 17*r := by
        refine sum_le_sum fun i hi => ?_
        rw [Nat.card_Icc]
        omega
      _ = _ := by simp
  have c : (P.biUnion fun v => Icc v (v+8*r)).card ≤ (crowded r Y).card * (9*r) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ P, 9*r := by
        refine sum_le_sum fun i hi => ?_
        rw [Nat.card_Icc]
        omega
      _ = P.card * (9*r) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  exact (card_union_le _ _).trans ((Nat.add_le_add b c).trans
    (by linarith only [Nat.zero_le ((crowded r Y).card*r)]))

lemma light_zones {a : ℕ → ℕ} {C L N t : ℕ} (ht : t < N)
    (lin : ∀ v < N, blockVal a v ≤ C*N)
    (good : t ∉ (Icc L N).biUnion (fun r => zone a r ((C+20)*N) N)) :
    Light a L N t := by
  intro r hr
  have b := (mem_Icc.mp hr).2
  have out : t ∉ zone a r ((C+20)*N) N := fun e => good (mem_biUnion.mpr ⟨r,hr,e⟩)
  rw [zone,mem_union,not_or] at out
  constructor
  · intro n hn lo
    by_contra! e
    have u : n ≤ (C+20)*N := by rw [add_mul]; omega
    exact out.1 (mem_biUnion.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩,
      mem_Icc.mpr ⟨by omega,by omega⟩⟩)
  · intro v hv vt
    by_contra! e
    have vn := lt_of_le_of_lt hv ht
    have u : blockVal a v ≤ (C+20)*N := (lin v vn).trans (Nat.mul_le_mul_right _ (by omega))
    exact out.2 (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_range.mpr vn,
      mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩⟩,mem_Icc.mpr ⟨hv,vt⟩⟩)

lemma zone_cost {a : ℕ → ℕ} (h : IsA258076 a) {C L N r : ℕ}
    (hl : 2 ≤ L) (hn : N ≤ 2*4^(L^4)) (hr : L ≤ r) :
    r^2*(L^2 * (zone a r ((C+20)*N) N).card) ≤ 128*(C+20)^2*N := by
  let e := C+20 + (2*L^4+1)
  have g : (C+20)*N < 2^e := by
    unfold e
    rw [pow_add,pow_add _ (2*L^4) 1, pow_mul]
    calc
      _ ≤ (C+20)*(2*4^(L^4)) := Nat.mul_le_mul_left _ hn
      _ < 2^(C+20)*(2*4^(L^4)) := Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by decide : 1 < 2)) (by positivity)
      _ = _ := by rw [mul_comm (2:ℕ) (4^_)]; try rfl
  have rp : 0 < r := by omega
  have l1 : 1 ≤ L^4 := Nat.one_le_pow _ _ (by omega)
  have g' : e ≤ 4*(C+20)*L^4 := by
    unfold e
    linarith only [l1,Nat.mul_le_mul_left (C+20) l1,Nat.zero_le (C*L^4)]
  have val := crowded_cost g rp
  have e' : r^3*L^6 ≤ r^50 := by
    calc
      _ ≤ r^3*r^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
      _ = r^9 := by ring
      _ ≤ _ := Nat.pow_le_pow_right rp (by decide)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r^50 by positivity)
  calc
    _ ≤ r^50 * (r^2 * (L^2 * (28*(crowded r ((C+20)*N)).card*r))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (zone_bound h rp)))
    _ = ((crowded r ((C+20)*N)).card*r^50) * (28*r^3*L^2) := by ring
    _ ≤ (4*(C+20)*L^4*((C+20)*N))*(28*r^3*L^2) :=
      Nat.mul_le_mul_right _ (val.trans (Nat.mul_le_mul_right _ g'))
    _ = r^3*L^6 * (112*(C+20)^2*N) := by ring
    _ ≤ _ := Nat.mul_le_mul e' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

open scoped Classical in
theorem light_cost {a : ℕ → ℕ} {C L N : ℕ} (h : IsA258076 a)
    (lin : ∀ v < N, blockVal a v ≤ C*N)
    (hl : 2 ≤ L) (hn : N ≤ 2*4^(L^4)) :
    L^2 * ((range N).filter (fun t => ¬ Light a L N t)).card ≤ 100000*(C+20)^2*N := by
  let Z := fun r => zone a r ((C+20)*N) N
  have f := pseries (a:=L) (b:=N) (C:=128*(C+20)^2*N) (fun i => L^2*(Z i).card)
    (by omega) (fun _ hi => zone_cost h hl hn (mem_Icc.mp hi).1)
  have s : (range N).filter (fun t => ¬ Light a L N t) ⊆ (Icc L N).biUnion Z := by
    intro t ht
    obtain ⟨ut,nt⟩ := mem_filter.mp ht
    exact not_not.mp fun no => nt (light_zones (mem_range.mp ut) lin no)
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card s).trans card_biUnion_le))
  rw [mul_sum]
  apply le_trans (Nat.le_mul_of_pos_left _ (show 0 < L by omega))
  apply f.trans
  linarith only [Nat.zero_le ((C+20)^2*N)]

end Cut258

end

-- Cut258Many
section

namespace Cut258
open Finset Cross258 OMA.R_oeis_a258076_R1_H2_R1

lemma frequency {k b : ℕ} (h : 96*b^2 ≤ k) (pos : 0 < k)
    {D : ℕ → ℤ} (zero : D 0 = 0) (st : Steps D) :
    4^k ≤ 48 * ((range (4^k)).filter (fun i => D i ≤ -(b:ℤ))).card := by
  let A := range (4^k)
  let F := A.filter (fun i => D i ≤ -(b:ℤ))
  let V := (4:ℤ)^k
  let X := ∑ i ∈ A, |D i|
  let W := ∑ i ∈ F, |D i|
  obtain ⟨mean,m2,_⟩ := moments D zero st k
  have low : (k:ℤ)*V^2 ≤ 6*X^2 := fluctuation D zero st k pos
  have ub : X ≤ 2*b*V + 2*W := by
    have row : ∀ i ∈ A, |D i|-D i ≤ 2*(b:ℤ) +
        2*(if D i ≤ -(b:ℤ) then |D i| else 0) := by
      intro i _
      split
      · next hi => rw [abs_of_nonpos (by omega : D i ≤ 0)]; omega
      · rcases le_total 0 (D i) with p|p
        · rw [abs_of_nonneg p]; omega
        · rw [abs_of_nonpos p]; omega
    have a := sum_le_sum row
    rw [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, ← sum_filter,
        nsmul_eq_mul] at a
    have e : (A.card:ℤ) = V := by simp [A,V]
    change ∑ i ∈ A, D i = 0 at mean
    rw [e,mean,sub_zero] at a
    change X ≤ V*(2*b)+2*W at a
    linarith only [a]
  have l2 : 2*W^2 ≤ (F.card:ℤ)*((k:ℤ)*V) := by
    have b := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℤ)) (fun i => |D i|)
    simp only [one_mul,sq_abs,one_pow,sum_const,nsmul_eq_mul,mul_one] at b
    change W^2 ≤ (F.card:ℤ)*∑ i ∈ F, D i^2 at b
    have sn : ∑ i ∈ F, D i^2 ≤ ∑ i ∈ A, D i^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)
    have c := b.trans (mul_le_mul_of_nonneg_left sn (by positivity))
    rw [← show 2*∑ i ∈ A, D i^2 = k*V from m2]
    linarith only [c]
  have xn : 0 ≤ X := sum_nonneg fun _ _ => abs_nonneg _
  have xu : X^2 ≤ 8*((b:ℤ)^2*V^2+W^2) := by
    linarith only [pow_le_pow_left₀ xn ub 2,sq_nonneg ((b:ℤ)*V-W)]
  have h' : 96*(b:ℤ)^2 ≤ k := by exact_mod_cast h
  have goal : V ≤ 48*(F.card:ℤ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℤ)*V by dsimp [V]; positivity)
    linarith only [xu,low,l2,mul_le_mul_of_nonneg_right h' (sq_nonneg V)]
  change 4^k ≤ 48*F.card
  dsimp [V] at goal
  exact_mod_cast goal

theorem many {a : ℕ → ℕ} {t0 k L : ℕ} (sw : Tail a t0)
    (hk : 96*(6*L+3*t0+12)^2 ≤ k) :
    ∃ S : Finset ℕ, S ⊆ range (2*4^k) ∧ 2*4^k ≤ 96*S.card ∧
      ∀ t ∈ S, 2*L ≤ lag a t ∧
        ∀ v ≤ t, ((labels a v).filter (fun x => Nat.Coprime 6 x ∧ 2*v < x)).card ≤
          lag a v + (t0+100)*(1+Nat.log 2 (t-v+2)) := by
  obtain ⟨D,zero,st,rule⟩ := discrepancy
  let F := (range (4^k)).filter (fun i => D i ≤ -((6*L+3*t0+12:ℕ):ℤ))
  have freq : 4^k ≤ 48*F.card := frequency hk (lt_of_lt_of_le (by positivity) hk) zero st
  refine ⟨F.image (fun i => 2*i),?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (by have := mem_range.mp (mem_filter.mp hi).1; omega)
  · rw [card_image_of_injective]
    · omega
    · intro i j e
      change 2*i=2*j at e
      omega
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    apply anchor sw (D:=D) st rule
    rw [show 2*(2*i)=4*i by omega, (st i).1]
    exact (mem_filter.mp hi).2

end Cut258

end

-- Cut258Point
section

namespace Cut258
open Filter Finset Cross258 OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1_H2_R1

private lemma band_exception {a : ℕ → ℕ} (est : ServeEstimate a) :
    ∀ᶠ L : ℕ in atTop, let N := 2*4^(L^4)
    ∃ E : Finset ℕ, U L*E.card ≤ 60*N ∧
      ∀ t < N, t ∉ E → ∀ r ∈ Icc L N, UniformServe a t r (U r) := by
  classical
  obtain ⟨u₀,he⟩ := eventually_atTop.1 est
  filter_upwards [eventually_ge_atTop (2:ℕ),U_tendsto.eventually
    (eventually_ge_atTop (max u₀ 2))] with L hl hU
  let N := 2*4^(L^4)
  let E := fun j => (range N).filter fun t => ∃ r ∈ Icc L N,
    bandIdx r = j ∧ ¬ UniformServe a t r (U r)
  let J := Icc (bandIdx L) (bandIdx N)
  have sz : ∀ j ∈ J, 2^j*(E j).card ≤ 30*N := by
    intro j _
    by_cases e : (E j).Nonempty
    · obtain ⟨s,hs⟩ := e
      obtain ⟨_,r,hr,rj,_⟩ := mem_filter.mp hs
      obtain ⟨l,u⟩ := mem_Icc.mp hr
      have z : max u₀ 2 ≤ U r := hU.trans (U_mono l)
      obtain ⟨sc,_⟩ := band_scale hl l u ((le_max_right _ _).trans z)
      obtain ⟨F,hF,q⟩ := he (U r) ((le_max_left _ _).trans z) N _ sc
      have b : E j ⊆ F := by
        intro t ht
        obtain ⟨tn,k,hk,kj,nk⟩ := mem_filter.mp ht
        have ku : U k = U r := by rw [U,U,kj,rj]
        rw [ku] at nk
        obtain ⟨kl,kn⟩ := mem_Icc.mp hk
        have rlow := (band_scale hl kl kn (show 2 ≤ U k by
          rw [ku]; exact (le_max_right _ _).trans z)).2
        rw [ku] at rlow
        by_contra out
        exact nk (q t (mem_range.mp tn) out k rlow)
      rw [show 2^j = U r by rw [U,rj]]
      exact (Nat.mul_le_mul_left _ (card_le_card b)).trans hF
    · simp [not_nonempty_iff_eq_empty.mp e]
  refine ⟨J.biUnion E,bands_cost E sz,?_⟩
  intro t tn out r hr
  obtain ⟨l,u⟩ := mem_Icc.mp hr
  by_contra h
  exact out (mem_biUnion.mpr ⟨bandIdx r,mem_Icc.mpr ⟨idx_mono l,idx_mono u⟩,
    mem_filter.mpr ⟨mem_range.mpr tn,r,hr,rfl,h⟩⟩)

private lemma long_digits {L t0 : ℕ} (h : t0+4 ≤ L) (hl : 10000 ≤ L) :
    96*(6*L+3*t0+12)^2 ≤ L^4 := by
  have p : 96*9^2 ≤ L^2 := le_trans (by omega : 96*9^2 ≤ L)
    (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ 96*(9*L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 96*9^2*L^2 := by ring
    _ ≤ L^2*L^2 := Nat.mul_le_mul_right _ p
    _ = _ := by ring

theorem point {a : ℕ → ℕ} {t0 : ℕ} (h : IsA258076 a) {r : ℕ}
    (hr : 0 < r) (miss : ∀ i, a i ≠ r) (sw : Tail a t0) (est : ServeEstimate a) :
    ∀ᶠ L : ℕ in atTop, let N := 2*4^(L^4)
    ∃ t < N, 2*L ≤ lag a t ∧
      (∀ v ≤ t, ((labels a v).filter (fun x => Nat.Coprime 6 x ∧ 2*v < x)).card ≤
        lag a v + (t0+100)*(1+Nat.log 2 (t-v+2))) ∧
      Light a L N t ∧ ∀ r ∈ Icc L N, UniformServe a t r (U r) := by
  classical
  obtain ⟨A,hh⟩ := OMA.ThueMorseSupport.linear h hr miss
  let C := A*4
  let B := 100000*(C+20)^2
  filter_upwards [eventually_ge_atTop (t0+4),eventually_ge_atTop (10000:ℕ),
    eventually_ge_atTop (1000*B),U_tendsto.eventually (eventually_ge_atTop 60000),
    band_exception est] with L hl hl' hB hu be
  let N := 2*4^(L^4)
  have np : 0 < N := by unfold N; positivity
  have bd : ∀ v < N, blockVal a v ≤ C*N := by
    intro v hv
    have m : slot a v - 1 ∈ range (4*N) := mem_range.mpr (by have := slot_bound a v; omega)
    rw [show C*N = A*(4*N) from Nat.mul_assoc _ _ _]
    unfold blockVal
    exact le_trans (le_sup m) (hh (4*N) (by omega))
  obtain ⟨E,sz,us⟩ := be
  have ec : 1000*E.card ≤ N := by
    have u := (Nat.mul_le_mul_right E.card hu).trans sz
    change 60000*E.card ≤ 60*N at u
    omega
  let W := (range N).filter (fun t => ¬ Light a L N t)
  have wc : 1000*W.card ≤ N := by
    have p : 1000*B ≤ L^2 := hB.trans (Nat.le_self_pow (by decide) _)
    have q : L^2*W.card ≤ B*N := light_cost h bd (by omega) le_rfl
    apply Nat.le_of_mul_le_mul_left _ (show 0 < B by unfold B; positivity)
    rw [← mul_assoc,mul_comm B]
    exact (Nat.mul_le_mul_right _ p).trans q
  obtain ⟨S,sn,sc,good⟩ := many sw (long_digits hl hl')
  have e : ¬ S ⊆ E ∪ W := by
    intro b
    change N ≤ 96*S.card at sc
    have : S.card ≤ E.card + W.card := (card_le_card b).trans (card_union_le _ _)
    omega
  obtain ⟨t,ht,ho⟩ := not_subset.mp e
  have tn : t < N := mem_range.mp (sn ht)
  have m := good t ht
  refine ⟨t,tn,m.1,m.2,?_,us t tn (fun j => ho (mem_union.mpr (Or.inl j)))⟩
  by_contra z
  exact ho (mem_union.mpr (.inr (mem_filter.mpr ⟨sn ht,z⟩)))

end Cut258

end

-- Density258Sep
section

namespace Density258
open Finset Filter Cross258 Cut258 OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.ThueMorseSupport

lemma lag_out {a : ℕ → ℕ} (h : IsA258076 a) (s : ℕ) :
    lag a s ≤ ((range (2*s+1)).filter fun i => 2*s+1 < a i).card := by
  let n := 2*s+1
  let A := (range n).image a
  let B := Icc 1 n
  have sz : A.card = B.card := by
    dsimp [A,B]
    rw [card_image_of_injective _ (injective_terms h), card_range, Nat.card_Icc]
    omega
  have sub : waiting a s s ⊆ B \ A := by
    apply sdiff_subset_sdiff _ (Subset.refl _)
    intro i hi
    obtain ⟨hl,hu,_⟩ := mem_oddSet.mp hi
    exact mem_Icc.mpr ⟨hl,by dsimp [n]; omega⟩
  have eq : (B \ A).card = (A \ B).card := by
    have p := card_sdiff_add_card_inter A B
    have q := card_sdiff_add_card_inter B A
    rw [inter_comm] at p
    omega
  apply (card_le_card sub).trans
  rw [eq]
  refine le_trans ?_ (card_image_le (f := a))
  apply card_le_card
  intro x hx
  obtain ⟨hx,no⟩ := mem_sdiff.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem a (mem_filter.mpr
    ⟨hi,lt_of_not_ge fun e => no (mem_Icc.mpr ⟨positive_terms h _,e⟩)⟩)

theorem separation {a : ℕ → ℕ} (h : IsA258076 a) {r : ℕ} (hr : 0 < r)
    (miss : ∀ i, a i ≠ r) (G : ℕ) (gp : 1 ≤ G) :
    ∀ᶠ L : ℕ in atTop, ∀ R ≥ L, ∀ s : ℕ, R ≤ G * U R * lag a s → 16*R ≤ s := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (Density258.density h hr miss)
  filter_upwards [U_log, U_tendsto.eventually_ge_atTop (128*G+J),
    eventually_ge_atTop 1] with L hl hu h1
  intro R hr s hm
  have u := hu.trans (U_mono hr)
  have up : 1 ≤ U R := U_pos _
  have ls : lag a s ≤ s := by
    unfold lag left waiting
    simpa only [size_odds, Nat.sub_zero] using card_le_card
      (show oddSet 0 s \ labels a s ⊆ oddSet 0 s from sdiff_subset)
  have ju : 128*G*U R ≤ U R^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have l := hl R hr (2*s+1) (hm.trans (Nat.mul_le_mul
    ((Nat.mul_le_mul_right _ (show G ≤ 128*G by omega)).trans
      (ju.trans (Nat.pow_le_pow_right up (by decide : 2 ≤ 100)))) (by omega)))
  have lg : ((↑(128*G*U R):ℝ))^100 ≤ Real.log (↑(2*s+1:ℕ)) := by
    have p : 4*(128*G*U R)^100 ≤ U R^512 := by
      calc
        _ ≤ U R*(U R^2)^100 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ju _)
        _ = U R^201 := by rw [← pow_mul, ← pow_succ']
        _ ≤ _ := Nat.pow_le_pow_right up (by decide)
    have q : 4*((↑(128*G*U R):ℝ))^100 ≤ (U R:ℝ)^512 := by exact_mod_cast p
    linarith only [q,l]
  have j0 : J ≤ 128*G*U R := (show J ≤ U R by omega).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have bd := (Nat.mul_le_mul_left _ (lag_out h s)).trans (hJ (128*G*U R) j0 _ lg)
  have x := Nat.mul_le_mul_left 128 hm
  rw [← mul_assoc,← mul_assoc] at x
  omega

end Density258

end

-- Complete258
section

namespace Cross258
open Finset OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 OMA.R_oeis_a258076_R1_H2_R1
variable {a : ℕ → ℕ} {t r s j n k : ℕ}

open Cut258 Sieve258 Filter
variable {N L H K G R u i d y v : ℕ} {C : ℝ}


theorem all_hits (h : IsA258076 a) (hr : 0 < r) : ∃ i, a i = r := by
  by_contra! miss
  obtain ⟨t,sw⟩ := tail_of_miss h hr miss
  obtain ⟨C,cp,hc⟩ := field_build t
  obtain ⟨G,g⟩ := exists_nat_gt (16*C)
  have gp : 1 ≤ G := by exact_mod_cast (show (1:ℝ) ≤ G by linarith)
  obtain ⟨K,hk⟩ := exists_nat_gt (8*(6*C)^2*(2*C+8*(G:ℝ)))
  have kp : 0 < K := by
    have a : 0 < C := by linarith
    exact_mod_cast (show (0:ℝ) < K from lt_trans (by positivity) hk)
  obtain ⟨J,kj,ant⟩ := window_impossible (K+1) (by omega)
  have jp : 1 ≤ J := by omega
  have est := service_full h hr miss
  let B := (16*(2*t+2)+J)*G
  have together := (point h hr miss sw est).and ((hc G gp).and
    ((Density258.separation h hr miss G gp).and ((large_log B).and
      ((eventually_ge_atTop 2).and (U_tendsto.eventually_ge_atTop (32*J+16*G*J))))))
  obtain ⟨L,pts,fc,sep,big,ll,ug⟩ := together.exists
  let N := 2*4^(L^4)
  obtain ⟨T,tn,test,anchor,light,serve⟩ := pts
  obtain ⟨R,lr,rt,low,high,maxi⟩ := choose_contact a (taper G) L T (taper_anti G gp)
    (fun i => taper_pos gp i) (by omega) (taper_le_one gp _) test
  have f := fc a N T light serve
  have width : B*U R ≤ R := by
    have q : U R ≤ (U R)^10 := le_self_pow₀ (U_pos R) (by decide)
    exact (Nat.mul_le_mul_left _ q).trans
      ((Nat.le_mul_of_pos_right _ (by omega)).trans (big R lr))
  exact peak_build h sw gp g.le kp hk.le ant jp (ll.trans lr) rt (ug.trans (U_mono lr))
    width (sep R lr) low high maxi anchor
    (fun D rd dt => f D (mem_Icc.mpr ⟨lr.trans rd,dt.trans tn.le⟩))
    (light R (mem_Icc.mpr ⟨lr,rt.le.trans tn.le⟩)).1

end Cross258

end

open OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1 Cross258

theorem OMA.solution : type_of% @OMA.S_oeis_a258076.main := by
  intro a h
  exact ⟨⟨injective_terms h,fun _ hm => all_hits h hm⟩,
    fun _ _ hij => primes_in_order h hij⟩
