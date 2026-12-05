import OMAStatements.S_mo_311964

/-!
Chebyshev-like problem for signed Plücker coordinates.
Source: Vadim Ogranovich, MathOverflow question 311964 (2018).
Formal statement: @Toolbloxindex. Proof by @Ho2ru.
The small dimensions and the large-dimension degeneration follow the case
split and constructions in @IbnouT's December 5 research notes. The middle
dimensions use a transfer trace and its derivative. The proof below constructs the regular comparison and checks the coefficient signs.
-/
noncomputable section

open OMA.S_mo_311964

namespace PluckerSmall


set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem bound_of_benchmark {d : ℕ}
    {A B : Matrix (Fin 2) (Fin (2*d+1)) ℝ} {z : ℝ}
    (hm : minimizesFarMaximum d A) (hb : nearNormalized B)
    (hn : (chordPairs (2*d+1) d).Nonempty)
    (hf : ∀ p ∈ chordPairs (2*d+1) d, pluckerCoordinate B p = z)
    (p) (hp : p ∈ chordPairs (2*d+1) d) : pluckerCoordinate A p ≤ z := by
  obtain ⟨_, e, he, hm⟩ := hm
  obtain ⟨q, hq⟩ := hn
  have hz : IsGreatest (farValues d B) z := by
    constructor
    · exact ⟨q, hq, hf q hq⟩
    · rintro y ⟨r, hr, rfl⟩
      exact (hf r hr).le
  exact (he.2 ⟨p, hp, rfl⟩).trans (hm B hb z hz)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem plucker {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℝ)
    (a b c d : Fin n) :
    pluckerCoordinate A (a,c) * pluckerCoordinate A (b,d) =
    pluckerCoordinate A (a,b) * pluckerCoordinate A (c,d) +
    pluckerCoordinate A (a,d) * pluckerCoordinate A (b,c) := by
  simp only [pluckerCoordinate]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem small_3 (A : Matrix (Fin 2) (Fin 3) ℝ)
    (hm : minimizesFarMaximum 1 A) :
    ∃ z : ℝ, ∀ p ∈ chordPairs 3 1, pluckerCoordinate A p = z := ⟨1, hm.1⟩

-- Cyclic determinant reductions for 5, 7, and 9 are due to IbnouT,
-- Open Math Agents board, problem mo-311964, note 1389831.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem unit_edge {T a b c : ℝ} (hp : 0 < T) (hf : T^2 + T - 1 = 0)
    (ha : T ≤ a) (hb : T ≤ b) (hc : T ≤ c) (h : 1 = a*c + b) : b = T := by
  have hprod := mul_le_mul ha hc hp.le (hp.le.trans ha)
  nlinarith only [hf, hb, h, hprod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem upper_h {T a b c h : ℝ} (hp : 0 < T) (hm : T ≤ 1)
    (ha : T ≤ a) (hb : T ≤ b) (hc : T ≤ c) (he : 1 = a*c + h*b) :
    h ≤ (1 - T^2)/T := by
  apply (le_div_iff₀ hp).2
  have hp1 := mul_le_mul ha hc hp.le (hp.le.trans ha)
  by_cases h0 : 0 ≤ h
  · have hp2 := mul_le_mul_of_nonneg_left hb h0
    nlinarith only [he, hp1, hp2]
  · have hp2 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h0) hp.le
    have hp3 := mul_self_le_mul_self hp.le hm
    nlinarith only [hp2, hp3]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem ratio_bound {T a b c e h k : ℝ} (hp : 0 < T)
    (hf : T^3 + 2*T^2 - T - 1 = 0) (hb : T ≤ b) (hc : T ≤ c)
    (he0 : 0 < e) (he1 : 1 = a*c + h*b) (he2 : h = e - k*c)
    (hk : k ≤ (1-T^2)/T) : a/b + 1/(c/e) ≤ 2 := by
  have hb0 : 0 < b := hp.trans_le hb
  have hc0 : 0 < c := hp.trans_le hc
  have hprod := mul_le_mul hb hc hp.le hb0.le
  have hinv : 1/(b*c) ≤ 1/(T*T) := one_div_le_one_div_of_le (mul_pos hp hp) hprod
  have hid : a*c + e*b = 1 + k*(b*c) := by
    linear_combination -he1 - b*he2
  have hcalc : a/b + 1/(c/e) = 1/(b*c) + k := by
    calc
      _ = (a*c + e*b)/(b*c) := by field_simp [hb0.ne', hc0.ne', he0.ne'] <;> ring
      _ = _ := by rw [hid]; field_simp [hb0.ne', hc0.ne'] <;> ring
  have hconstant : 1/(T*T) + (1-T^2)/T = 2 := by
    calc
      _ = (1+(1-T^2)*T)/(T*T) := by field_simp [hp.ne'] <;> ring
      _ = 2 := by apply (div_eq_iff (mul_ne_zero hp.ne' hp.ne')).2; nlinarith only [hf]
  linarith only [hcalc, hinv, hk, hconstant]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem reciprocal_ge {x : ℝ} (hx : 0 < x) : 2 ≤ x + 1/x := by
  have h : (2-x)*x ≤ 1 := by nlinarith only [sq_nonneg (x-1)]
  have hi := (le_div_iff₀ hx).2 h
  linarith only [hi]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem reciprocal_eq {x : ℝ} (hx : 0 < x) (he : x + 1/x = 2) : x = 1 := by
  field_simp at he
  have h0 : (x-1)^2 = 0 := by nlinarith only [he]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem nine_h {a b c h : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 1 = a*c + h*b) : h ≤ 0 := by
  have hp := mul_le_mul ha hc (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ a)
  by_contra! hh
  have hhb := mul_pos hh (by linarith : 0 < b)
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem nine_k {h a b k : ℝ} (hh : h ≤ 0) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : h = a+k*b) : k < 0 := by
  by_contra! hk
  have hp := mul_nonneg hk (by linarith : 0 ≤ b)
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem nine_zero {h k a g f : ℝ} (hh : h ≤ 0) (hk : k < 0) (ha : 1 ≤ a)
    (hg : g ≤ 0) (hf : f ≤ 0) (he : h*k = a*g + f) : h = 0 := by
  have hp := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a) hg
  by_contra hn
  have hmul := mul_pos_of_neg_of_neg (lt_of_le_of_ne hh hn) hk
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem nine_unit {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) (he : 1 = a*c) :
    a = 1 := by
  have hp := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ a)
  linarith


set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem small_5 (A : Matrix (Fin 2) (Fin 5) ℝ) (hm : minimizesFarMaximum 2 A) :
    ∃ z : ℝ, ∀ p ∈ chordPairs 5 2, pluckerCoordinate A p = z := by
  let F : ℝ → ℝ := fun T => T^2 + T - 1
  have ih := intermediate_value_Icc (f := F) (by norm_num : (1/2:ℝ) ≤ 1) (by dsimp [F]; fun_prop)
  obtain ⟨T, hTI, hT⟩ := ih (show (0:ℝ) ∈ Set.Icc (F (1/2)) (F 1) by norm_num [F, Set.mem_Icc])
  change T^2 + T - 1 = 0 at hT
  have hTr : T^2 + T - 1 = 0 := by linarith only [hT]
  have hTp : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hTI.1
  let B : Matrix (Fin 2) (Fin 5) ℝ := ![![1, 0, -1, T, T], ![0, 1, -T, -T, 1]]
  have hBN : nearNormalized B := by
    intro p hpair
    have hset : chordPairs 5 1 = {(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)} := by decide
    rw [hset] at hpair
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl
    · change (1) * (1) - (0) * (0) = 1
      ring
    · change (1) * (1) - (T) * (0) = 1
      ring
    · change (0) * (-T) - (-1) * (1) = 1
      ring
    · change (-1) * (-T) - (T) * (-T) = 1
      linear_combination (1) * hT
    · change (T) * (1) - (T) * (-T) = 1
      linear_combination (1) * hT
  have hBF : ∀ p ∈ chordPairs 5 2, pluckerCoordinate B p = -T := by
    intro p hpair
    have hset : chordPairs 5 2 = {(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)} := by decide
    rw [hset] at hpair
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl
    · change (1) * (-T) - (-1) * (0) = -T
      ring
    · change (1) * (-T) - (T) * (0) = -T
      ring
    · change (0) * (-T) - (T) * (1) = -T
      ring
    · change (0) * (1) - (T) * (1) = -T
      ring
    · change (-1) * (1) - (T) * (-T) = -T
      linear_combination (1) * hT
  have hf := @bound_of_benchmark 2 A B (-T) hm hBN ⟨(0,2), by decide⟩ hBF
  have n_0_1 := hm.1 (0,1) (by decide)
  have n_0_4 := hm.1 (0,4) (by decide)
  have n_1_2 := hm.1 (1,2) (by decide)
  have n_2_3 := hm.1 (2,3) (by decide)
  have n_3_4 := hm.1 (3,4) (by decide)
  let t0 : ℝ := -pluckerCoordinate A (0,2)
  let t1 : ℝ := -pluckerCoordinate A (2,4)
  let t2 : ℝ := -pluckerCoordinate A (1,4)
  let t3 : ℝ := -pluckerCoordinate A (1,3)
  let t4 : ℝ := -pluckerCoordinate A (0,3)
  have ht0 : T ≤ t0 := by dsimp only [t0]; linarith only [hf (0,2) (by decide)]
  have ht1 : T ≤ t1 := by dsimp only [t1]; linarith only [hf (2,4) (by decide)]
  have ht2 : T ≤ t2 := by dsimp only [t2]; linarith only [hf (1,4) (by decide)]
  have ht3 : T ≤ t3 := by dsimp only [t3]; linarith only [hf (1,3) (by decide)]
  have ht4 : T ≤ t4 := by dsimp only [t4]; linarith only [hf (0,3) (by decide)]
  have E0 : 1 = t0*t2 + 1*t1 := by
    have hP := plucker A 0 1 2 4
    rw [n_0_1, n_0_4, n_1_2] at hP
    dsimp only [t0, t1, t2]
    first | linear_combination hP | linear_combination -hP
  have E1 : 1 = t1*t3 + 1*t2 := by
    have hP := plucker A 1 2 3 4
    rw [n_1_2, n_2_3, n_3_4] at hP
    dsimp only [t1, t2, t3]
    first | linear_combination hP | linear_combination -hP
  have E2 : 1 = t2*t4 + 1*t3 := by
    have hP := plucker A 0 1 3 4
    rw [n_0_1, n_0_4, n_3_4] at hP
    dsimp only [t2, t3, t4]
    first | linear_combination hP | linear_combination -hP
  have E3 : 1 = t3*t0 + 1*t4 := by
    have hP := plucker A 0 1 2 3
    rw [n_0_1, n_1_2, n_2_3] at hP
    dsimp only [t0, t3, t4]
    first | linear_combination hP | linear_combination -hP
  have E4 : 1 = t4*t1 + 1*t0 := by
    have hP := plucker A 0 2 3 4
    rw [n_0_4, n_2_3, n_3_4] at hP
    dsimp only [t0, t1, t4]
    first | linear_combination hP | linear_combination -hP
  have u1 : t1 = T := unit_edge hTp hTr ht0 ht1 ht2 (by linarith only [E0])
  have u2 : t2 = T := unit_edge hTp hTr ht1 ht2 ht3 (by linarith only [E1])
  have u3 : t3 = T := unit_edge hTp hTr ht2 ht3 ht4 (by linarith only [E2])
  have u4 : t4 = T := unit_edge hTp hTr ht3 ht4 ht0 (by linarith only [E3])
  have u0 : t0 = T := unit_edge hTp hTr ht4 ht0 ht1 (by linarith only [E4])
  refine ⟨-T, ?_⟩
  intro p hpair
  have hset : chordPairs 5 2 = {(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)} := by decide
  rw [hset] at hpair
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl
  · change _ = -T
    dsimp only [t0] at u0
    linarith only [u0]
  · change _ = -T
    dsimp only [t4] at u4
    linarith only [u4]
  · change _ = -T
    dsimp only [t3] at u3
    linarith only [u3]
  · change _ = -T
    dsimp only [t2] at u2
    linarith only [u2]
  · change _ = -T
    dsimp only [t1] at u1
    linarith only [u1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem small_7 (A : Matrix (Fin 2) (Fin 7) ℝ) (hm : minimizesFarMaximum 3 A) :
    ∃ z : ℝ, ∀ p ∈ chordPairs 7 3, pluckerCoordinate A p = z := by
  let F : ℝ → ℝ := fun T => T^3 + 2 * T^2 - T - 1
  have ih := intermediate_value_Icc (f := F) (by norm_num : (4/5:ℝ) ≤ 1) (by dsimp [F]; fun_prop)
  obtain ⟨T, hTI, hT⟩ := ih (show (0:ℝ) ∈ Set.Icc (F (4/5)) (F 1) by norm_num [F, Set.mem_Icc])
  change T^3 + 2 * T^2 - T - 1 = 0 at hT
  have hTr : T^3 + 2*T^2 - T - 1 = 0 := by linarith only [hT]
  have hTp : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4/5) hTI.1
  let B : Matrix (Fin 2) (Fin 7) ℝ := ![![1, 0, -1, -T^2 - T + 1, T, T, -T^2 - T + 1], ![0, 1, T^2 + T - 1, -T, -T, T^2 + T - 1, 1]]
  have hBN : nearNormalized B := by
    intro p hpair
    have hset : chordPairs 7 1 = {(0, 1), (0, 6), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)} := by decide
    rw [hset] at hpair
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1) * (1) - (0) * (0) = 1
      ring
    · change (1) * (1) - (-T^2 - T + 1) * (0) = 1
      ring
    · change (0) * (T^2 + T - 1) - (-1) * (1) = 1
      ring
    · change (-1) * (-T) - (-T^2 - T + 1) * (T^2 + T - 1) = 1
      linear_combination (T) * hT
    · change (-T^2 - T + 1) * (-T) - (T) * (-T) = 1
      linear_combination (1) * hT
    · change (T) * (T^2 + T - 1) - (T) * (-T) = 1
      linear_combination (1) * hT
    · change (T) * (1) - (-T^2 - T + 1) * (T^2 + T - 1) = 1
      linear_combination (T) * hT
  have hBF : ∀ p ∈ chordPairs 7 3, pluckerCoordinate B p = -T := by
    intro p hpair
    have hset : chordPairs 7 3 = {(0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (3, 6)} := by decide
    rw [hset] at hpair
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1) * (-T) - (-T^2 - T + 1) * (0) = -T
      ring
    · change (1) * (-T) - (T) * (0) = -T
      ring
    · change (0) * (-T) - (T) * (1) = -T
      ring
    · change (0) * (T^2 + T - 1) - (T) * (1) = -T
      ring
    · change (-1) * (T^2 + T - 1) - (T) * (T^2 + T - 1) = -T
      linear_combination (-1) * hT
    · change (-1) * (1) - (-T^2 - T + 1) * (T^2 + T - 1) = -T
      linear_combination (T) * hT
    · change (-T^2 - T + 1) * (1) - (-T^2 - T + 1) * (-T) = -T
      linear_combination (-1) * hT
  have hf := @bound_of_benchmark 3 A B (-T) hm hBN ⟨(0,3), by decide⟩ hBF
  have n_0_1 := hm.1 (0,1) (by decide)
  have n_0_6 := hm.1 (0,6) (by decide)
  have n_1_2 := hm.1 (1,2) (by decide)
  have n_2_3 := hm.1 (2,3) (by decide)
  have n_3_4 := hm.1 (3,4) (by decide)
  have n_4_5 := hm.1 (4,5) (by decide)
  have n_5_6 := hm.1 (5,6) (by decide)
  let t0 : ℝ := -pluckerCoordinate A (0,3)
  let t1 : ℝ := -pluckerCoordinate A (3,6)
  let t2 : ℝ := -pluckerCoordinate A (2,6)
  let t3 : ℝ := -pluckerCoordinate A (2,5)
  let t4 : ℝ := -pluckerCoordinate A (1,5)
  let t5 : ℝ := -pluckerCoordinate A (1,4)
  let t6 : ℝ := -pluckerCoordinate A (0,4)
  let h0 : ℝ := pluckerCoordinate A (0,2)
  let h1 : ℝ := pluckerCoordinate A (3,5)
  let h2 : ℝ := pluckerCoordinate A (1,6)
  let h3 : ℝ := pluckerCoordinate A (2,4)
  let h4 : ℝ := pluckerCoordinate A (0,5)
  let h5 : ℝ := pluckerCoordinate A (1,3)
  let h6 : ℝ := pluckerCoordinate A (4,6)
  have ht0 : T ≤ t0 := by dsimp only [t0]; linarith only [hf (0,3) (by decide)]
  have ht1 : T ≤ t1 := by dsimp only [t1]; linarith only [hf (3,6) (by decide)]
  have ht2 : T ≤ t2 := by dsimp only [t2]; linarith only [hf (2,6) (by decide)]
  have ht3 : T ≤ t3 := by dsimp only [t3]; linarith only [hf (2,5) (by decide)]
  have ht4 : T ≤ t4 := by dsimp only [t4]; linarith only [hf (1,5) (by decide)]
  have ht5 : T ≤ t5 := by dsimp only [t5]; linarith only [hf (1,4) (by decide)]
  have ht6 : T ≤ t6 := by dsimp only [t6]; linarith only [hf (0,4) (by decide)]
  have E0 : 1 = t0*t2 + h0*t1 := by
    have hP := plucker A 0 2 3 6
    rw [n_0_6, n_2_3] at hP
    dsimp only [t0, t1, t2, h0]
    first | linear_combination hP | linear_combination -hP
  have G0 : h0 = t3 - h4*t2 := by
    have hP := plucker A 0 2 5 6
    rw [n_0_6, n_5_6] at hP
    dsimp only [t2, t3, h0, h4]
    first | linear_combination hP | linear_combination -hP
  have E1 : 1 = t1*t3 + h1*t2 := by
    have hP := plucker A 2 3 5 6
    rw [n_2_3, n_5_6] at hP
    dsimp only [t1, t2, t3, h1]
    first | linear_combination hP | linear_combination -hP
  have G1 : h1 = t4 - h5*t3 := by
    have hP := plucker A 1 2 3 5
    rw [n_1_2, n_2_3] at hP
    dsimp only [t3, t4, h1, h5]
    first | linear_combination hP | linear_combination -hP
  have E2 : 1 = t2*t4 + h2*t3 := by
    have hP := plucker A 1 2 5 6
    rw [n_1_2, n_5_6] at hP
    dsimp only [t2, t3, t4, h2]
    first | linear_combination hP | linear_combination -hP
  have G2 : h2 = t5 - h6*t4 := by
    have hP := plucker A 1 4 5 6
    rw [n_4_5, n_5_6] at hP
    dsimp only [t4, t5, h2, h6]
    first | linear_combination hP | linear_combination -hP
  have E3 : 1 = t3*t5 + h3*t4 := by
    have hP := plucker A 1 2 4 5
    rw [n_1_2, n_4_5] at hP
    dsimp only [t3, t4, t5, h3]
    first | linear_combination hP | linear_combination -hP
  have G3 : h3 = t6 - h0*t5 := by
    have hP := plucker A 0 1 2 4
    rw [n_0_1, n_1_2] at hP
    dsimp only [t5, t6, h0, h3]
    first | linear_combination hP | linear_combination -hP
  have E4 : 1 = t4*t6 + h4*t5 := by
    have hP := plucker A 0 1 4 5
    rw [n_0_1, n_4_5] at hP
    dsimp only [t4, t5, t6, h4]
    first | linear_combination hP | linear_combination -hP
  have G4 : h4 = t0 - h1*t6 := by
    have hP := plucker A 0 3 4 5
    rw [n_3_4, n_4_5] at hP
    dsimp only [t0, t6, h1, h4]
    first | linear_combination hP | linear_combination -hP
  have E5 : 1 = t5*t0 + h5*t6 := by
    have hP := plucker A 0 1 3 4
    rw [n_0_1, n_3_4] at hP
    dsimp only [t0, t5, t6, h5]
    first | linear_combination hP | linear_combination -hP
  have G5 : h5 = t1 - h2*t0 := by
    have hP := plucker A 0 1 3 6
    rw [n_0_1, n_0_6] at hP
    dsimp only [t0, t1, h2, h5]
    first | linear_combination hP | linear_combination -hP
  have E6 : 1 = t6*t1 + h6*t0 := by
    have hP := plucker A 0 3 4 6
    rw [n_0_6, n_3_4] at hP
    dsimp only [t0, t1, t6, h6]
    first | linear_combination hP | linear_combination -hP
  have G6 : h6 = t2 - h3*t1 := by
    have hP := plucker A 2 3 4 6
    rw [n_2_3, n_3_4] at hP
    dsimp only [t1, t2, h3, h6]
    first | linear_combination hP | linear_combination -hP
  have hu0 := upper_h hTp hTI.2 ht0 ht1 ht2 E0
  let r0 : ℝ := t0/t1
  have rp0 : 0 < r0 := div_pos (hTp.trans_le ht0) (hTp.trans_le ht1)
  have ra0 := reciprocal_ge rp0
  have hu1 := upper_h hTp hTI.2 ht1 ht2 ht3 E1
  let r1 : ℝ := t1/t2
  have rp1 : 0 < r1 := div_pos (hTp.trans_le ht1) (hTp.trans_le ht2)
  have ra1 := reciprocal_ge rp1
  have hu2 := upper_h hTp hTI.2 ht2 ht3 ht4 E2
  let r2 : ℝ := t2/t3
  have rp2 : 0 < r2 := div_pos (hTp.trans_le ht2) (hTp.trans_le ht3)
  have ra2 := reciprocal_ge rp2
  have hu3 := upper_h hTp hTI.2 ht3 ht4 ht5 E3
  let r3 : ℝ := t3/t4
  have rp3 : 0 < r3 := div_pos (hTp.trans_le ht3) (hTp.trans_le ht4)
  have ra3 := reciprocal_ge rp3
  have hu4 := upper_h hTp hTI.2 ht4 ht5 ht6 E4
  let r4 : ℝ := t4/t5
  have rp4 : 0 < r4 := div_pos (hTp.trans_le ht4) (hTp.trans_le ht5)
  have ra4 := reciprocal_ge rp4
  have hu5 := upper_h hTp hTI.2 ht5 ht6 ht0 E5
  let r5 : ℝ := t5/t6
  have rp5 : 0 < r5 := div_pos (hTp.trans_le ht5) (hTp.trans_le ht6)
  have ra5 := reciprocal_ge rp5
  have hu6 := upper_h hTp hTI.2 ht6 ht0 ht1 E6
  let r6 : ℝ := t6/t0
  have rp6 : 0 < r6 := div_pos (hTp.trans_le ht6) (hTp.trans_le ht0)
  have ra6 := reciprocal_ge rp6
  have rb0 : r0 + 1/r2 ≤ 2 := ratio_bound hTp hTr ht1 ht2 (hTp.trans_le ht3) E0 G0 hu4
  have rb1 : r1 + 1/r3 ≤ 2 := ratio_bound hTp hTr ht2 ht3 (hTp.trans_le ht4) E1 G1 hu5
  have rb2 : r2 + 1/r4 ≤ 2 := ratio_bound hTp hTr ht3 ht4 (hTp.trans_le ht5) E2 G2 hu6
  have rb3 : r3 + 1/r5 ≤ 2 := ratio_bound hTp hTr ht4 ht5 (hTp.trans_le ht6) E3 G3 hu0
  have rb4 : r4 + 1/r6 ≤ 2 := ratio_bound hTp hTr ht5 ht6 (hTp.trans_le ht0) E4 G4 hu1
  have rb5 : r5 + 1/r0 ≤ 2 := ratio_bound hTp hTr ht6 ht0 (hTp.trans_le ht1) E5 G5 hu2
  have rb6 : r6 + 1/r1 ≤ 2 := ratio_bound hTp hTr ht0 ht1 (hTp.trans_le ht2) E6 G6 hu3
  have re0 : r0 = 1 := reciprocal_eq rp0 (by linarith only [ra0, ra1, ra2, ra3, ra4, ra5, ra6, rb0, rb1, rb2, rb3, rb4, rb5, rb6])
  have u0 : t0 = t1 := (div_eq_one_iff_eq (hTp.trans_le ht1).ne').mp re0
  have re1 : r1 = 1 := reciprocal_eq rp1 (by linarith only [ra0, ra1, ra2, ra3, ra4, ra5, ra6, rb0, rb1, rb2, rb3, rb4, rb5, rb6])
  have u1 : t1 = t2 := (div_eq_one_iff_eq (hTp.trans_le ht2).ne').mp re1
  have re2 : r2 = 1 := reciprocal_eq rp2 (by linarith only [ra0, ra1, ra2, ra3, ra4, ra5, ra6, rb0, rb1, rb2, rb3, rb4, rb5, rb6])
  have u2 : t2 = t3 := (div_eq_one_iff_eq (hTp.trans_le ht3).ne').mp re2
  have re3 : r3 = 1 := reciprocal_eq rp3 (by linarith only [ra0, ra1, ra2, ra3, ra4, ra5, ra6, rb0, rb1, rb2, rb3, rb4, rb5, rb6])
  have u3 : t3 = t4 := (div_eq_one_iff_eq (hTp.trans_le ht4).ne').mp re3
  have re4 : r4 = 1 := reciprocal_eq rp4 (by linarith only [ra0, ra1, ra2, ra3, ra4, ra5, ra6, rb0, rb1, rb2, rb3, rb4, rb5, rb6])
  have u4 : t4 = t5 := (div_eq_one_iff_eq (hTp.trans_le ht5).ne').mp re4
  have re5 : r5 = 1 := reciprocal_eq rp5 (by linarith only [ra0, ra1, ra2, ra3, ra4, ra5, ra6, rb0, rb1, rb2, rb3, rb4, rb5, rb6])
  have u5 : t5 = t6 := (div_eq_one_iff_eq (hTp.trans_le ht6).ne').mp re5
  have re6 : r6 = 1 := reciprocal_eq rp6 (by linarith only [ra0, ra1, ra2, ra3, ra4, ra5, ra6, rb0, rb1, rb2, rb3, rb4, rb5, rb6])
  have u6 : t6 = t0 := (div_eq_one_iff_eq (hTp.trans_le ht0).ne').mp re6
  refine ⟨-t0, ?_⟩
  intro p hpair
  have hset : chordPairs 7 3 = {(0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (3, 6)} := by decide
  rw [hset] at hpair
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change _ = -t0
    have hh : t0 = t0 := by rfl
    calc
      pluckerCoordinate A (0,3) = -t0 := by dsimp only [t0]; ring
      _ = -t0 := congrArg Neg.neg hh
  · change _ = -t0
    have hh : t6 = t0 := by linarith only [u0, u1, u2, u3, u4, u5]
    calc
      pluckerCoordinate A (0,4) = -t6 := by dsimp only [t6]; ring
      _ = -t0 := congrArg Neg.neg hh
  · change _ = -t0
    have hh : t5 = t0 := by linarith only [u0, u1, u2, u3, u4]
    calc
      pluckerCoordinate A (1,4) = -t5 := by dsimp only [t5]; ring
      _ = -t0 := congrArg Neg.neg hh
  · change _ = -t0
    have hh : t4 = t0 := by linarith only [u0, u1, u2, u3]
    calc
      pluckerCoordinate A (1,5) = -t4 := by dsimp only [t4]; ring
      _ = -t0 := congrArg Neg.neg hh
  · change _ = -t0
    have hh : t3 = t0 := by linarith only [u0, u1, u2]
    calc
      pluckerCoordinate A (2,5) = -t3 := by dsimp only [t3]; ring
      _ = -t0 := congrArg Neg.neg hh
  · change _ = -t0
    have hh : t2 = t0 := by linarith only [u0, u1]
    calc
      pluckerCoordinate A (2,6) = -t2 := by dsimp only [t2]; ring
      _ = -t0 := congrArg Neg.neg hh
  · change _ = -t0
    have hh : t1 = t0 := by linarith only [u0]
    calc
      pluckerCoordinate A (3,6) = -t1 := by dsimp only [t1]; ring
      _ = -t0 := congrArg Neg.neg hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem small_9 (A : Matrix (Fin 2) (Fin 9) ℝ) (hm : minimizesFarMaximum 4 A) :
    ∃ z : ℝ, ∀ p ∈ chordPairs 9 4, pluckerCoordinate A p = z := by
  let B : Matrix (Fin 2) (Fin 9) ℝ := ![![1, 0, -1, -1, 0, 1, 1, 0, -1], ![0, 1, 1, 0, -1, -1, 0, 1, 1]]
  have hBN : nearNormalized B := by
    intro p hpair
    have hset : chordPairs 9 1 = {(0, 1), (0, 8), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)} := by decide
    rw [hset] at hpair
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1) * (1) - (0) * (0) = 1
      ring
    · change (1) * (1) - (-1) * (0) = 1
      ring
    · change (0) * (1) - (-1) * (1) = 1
      ring
    · change (-1) * (0) - (-1) * (1) = 1
      ring
    · change (-1) * (-1) - (0) * (0) = 1
      ring
    · change (0) * (-1) - (1) * (-1) = 1
      ring
    · change (1) * (0) - (1) * (-1) = 1
      ring
    · change (1) * (1) - (0) * (0) = 1
      ring
    · change (0) * (1) - (-1) * (1) = 1
      ring
  have hBF : ∀ p ∈ chordPairs 9 4, pluckerCoordinate B p = -1 := by
    intro p hpair
    have hset : chordPairs 9 4 = {(0, 4), (0, 5), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8)} := by decide
    rw [hset] at hpair
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1) * (-1) - (0) * (0) = -1
      ring
    · change (1) * (-1) - (1) * (0) = -1
      ring
    · change (0) * (-1) - (1) * (1) = -1
      ring
    · change (0) * (0) - (1) * (1) = -1
      ring
    · change (-1) * (0) - (1) * (1) = -1
      ring
    · change (-1) * (1) - (0) * (1) = -1
      ring
    · change (-1) * (1) - (0) * (0) = -1
      ring
    · change (-1) * (1) - (-1) * (0) = -1
      ring
    · change (0) * (1) - (-1) * (-1) = -1
      ring
  have hf := @bound_of_benchmark 4 A B (-1) hm hBN ⟨(0,4), by decide⟩ hBF
  have n_0_1 := hm.1 (0,1) (by decide)
  have n_0_8 := hm.1 (0,8) (by decide)
  have n_1_2 := hm.1 (1,2) (by decide)
  have n_2_3 := hm.1 (2,3) (by decide)
  have n_3_4 := hm.1 (3,4) (by decide)
  have n_4_5 := hm.1 (4,5) (by decide)
  have n_5_6 := hm.1 (5,6) (by decide)
  have n_6_7 := hm.1 (6,7) (by decide)
  have n_7_8 := hm.1 (7,8) (by decide)
  let t0 : ℝ := -pluckerCoordinate A (0,4)
  let t1 : ℝ := -pluckerCoordinate A (4,8)
  let t2 : ℝ := -pluckerCoordinate A (3,8)
  let t3 : ℝ := -pluckerCoordinate A (3,7)
  let t4 : ℝ := -pluckerCoordinate A (2,7)
  let t5 : ℝ := -pluckerCoordinate A (2,6)
  let t6 : ℝ := -pluckerCoordinate A (1,6)
  let t7 : ℝ := -pluckerCoordinate A (1,5)
  let t8 : ℝ := -pluckerCoordinate A (0,5)
  let h0 : ℝ := pluckerCoordinate A (0,3)
  let h1 : ℝ := pluckerCoordinate A (4,7)
  let h2 : ℝ := pluckerCoordinate A (2,8)
  let h3 : ℝ := pluckerCoordinate A (3,6)
  let h4 : ℝ := pluckerCoordinate A (1,7)
  let h5 : ℝ := pluckerCoordinate A (2,5)
  let h6 : ℝ := pluckerCoordinate A (0,6)
  let h7 : ℝ := pluckerCoordinate A (1,4)
  let h8 : ℝ := pluckerCoordinate A (5,8)
  let k0 : ℝ := -pluckerCoordinate A (0,7)
  let k1 : ℝ := -pluckerCoordinate A (2,4)
  let k2 : ℝ := -pluckerCoordinate A (6,8)
  let k3 : ℝ := -pluckerCoordinate A (1,3)
  let k4 : ℝ := -pluckerCoordinate A (5,7)
  let k5 : ℝ := -pluckerCoordinate A (0,2)
  let k6 : ℝ := -pluckerCoordinate A (4,6)
  let k7 : ℝ := -pluckerCoordinate A (1,8)
  let k8 : ℝ := -pluckerCoordinate A (3,5)
  have ht0 : 1 ≤ t0 := by dsimp only [t0]; linarith only [hf (0,4) (by decide)]
  have ht1 : 1 ≤ t1 := by dsimp only [t1]; linarith only [hf (4,8) (by decide)]
  have ht2 : 1 ≤ t2 := by dsimp only [t2]; linarith only [hf (3,8) (by decide)]
  have ht3 : 1 ≤ t3 := by dsimp only [t3]; linarith only [hf (3,7) (by decide)]
  have ht4 : 1 ≤ t4 := by dsimp only [t4]; linarith only [hf (2,7) (by decide)]
  have ht5 : 1 ≤ t5 := by dsimp only [t5]; linarith only [hf (2,6) (by decide)]
  have ht6 : 1 ≤ t6 := by dsimp only [t6]; linarith only [hf (1,6) (by decide)]
  have ht7 : 1 ≤ t7 := by dsimp only [t7]; linarith only [hf (1,5) (by decide)]
  have ht8 : 1 ≤ t8 := by dsimp only [t8]; linarith only [hf (0,5) (by decide)]
  have E0 : 1 = t0*t2 + h0*t1 := by
    have hP := plucker A 0 3 4 8
    rw [n_0_8, n_3_4] at hP
    dsimp only [t0, t1, t2, h0]
    first | linear_combination hP | linear_combination -hP
  have G0 : h0 = t3 + k0*t2 := by
    have hP := plucker A 0 3 7 8
    rw [n_0_8, n_7_8] at hP
    dsimp only [t2, t3, h0, k0]
    first | linear_combination hP | linear_combination -hP
  have J0 : h0 * k6 = t0*h3 + h6 := by
    have hP := plucker A 0 3 4 6
    rw [n_3_4] at hP
    dsimp only [t0, h0, h3, h6, k6]
    first | linear_combination hP | linear_combination -hP
  have E1 : 1 = t1*t3 + h1*t2 := by
    have hP := plucker A 3 4 7 8
    rw [n_3_4, n_7_8] at hP
    dsimp only [t1, t2, t3, h1]
    first | linear_combination hP | linear_combination -hP
  have G1 : h1 = t4 + k1*t3 := by
    have hP := plucker A 2 3 4 7
    rw [n_2_3, n_3_4] at hP
    dsimp only [t3, t4, h1, k1]
    first | linear_combination hP | linear_combination -hP
  have J1 : h1 * k7 = t1*h4 + h7 := by
    have hP := plucker A 1 4 7 8
    rw [n_7_8] at hP
    dsimp only [t1, h1, h4, h7, k7]
    first | linear_combination hP | linear_combination -hP
  have E2 : 1 = t2*t4 + h2*t3 := by
    have hP := plucker A 2 3 7 8
    rw [n_2_3, n_7_8] at hP
    dsimp only [t2, t3, t4, h2]
    first | linear_combination hP | linear_combination -hP
  have G2 : h2 = t5 + k2*t4 := by
    have hP := plucker A 2 6 7 8
    rw [n_6_7, n_7_8] at hP
    dsimp only [t4, t5, h2, k2]
    first | linear_combination hP | linear_combination -hP
  have J2 : h2 * k8 = t2*h5 + h8 := by
    have hP := plucker A 2 3 5 8
    rw [n_2_3] at hP
    dsimp only [t2, h2, h5, h8, k8]
    first | linear_combination hP | linear_combination -hP
  have E3 : 1 = t3*t5 + h3*t4 := by
    have hP := plucker A 2 3 6 7
    rw [n_2_3, n_6_7] at hP
    dsimp only [t3, t4, t5, h3]
    first | linear_combination hP | linear_combination -hP
  have G3 : h3 = t6 + k3*t5 := by
    have hP := plucker A 1 2 3 6
    rw [n_1_2, n_2_3] at hP
    dsimp only [t5, t6, h3, k3]
    first | linear_combination hP | linear_combination -hP
  have J3 : h3 * k0 = t3*h6 + h0 := by
    have hP := plucker A 0 3 6 7
    rw [n_6_7] at hP
    dsimp only [t3, h0, h3, h6, k0]
    first | linear_combination hP | linear_combination -hP
  have E4 : 1 = t4*t6 + h4*t5 := by
    have hP := plucker A 1 2 6 7
    rw [n_1_2, n_6_7] at hP
    dsimp only [t4, t5, t6, h4]
    first | linear_combination hP | linear_combination -hP
  have G4 : h4 = t7 + k4*t6 := by
    have hP := plucker A 1 5 6 7
    rw [n_5_6, n_6_7] at hP
    dsimp only [t6, t7, h4, k4]
    first | linear_combination hP | linear_combination -hP
  have J4 : h4 * k1 = t4*h7 + h1 := by
    have hP := plucker A 1 2 4 7
    rw [n_1_2] at hP
    dsimp only [t4, h1, h4, h7, k1]
    first | linear_combination hP | linear_combination -hP
  have E5 : 1 = t5*t7 + h5*t6 := by
    have hP := plucker A 1 2 5 6
    rw [n_1_2, n_5_6] at hP
    dsimp only [t5, t6, t7, h5]
    first | linear_combination hP | linear_combination -hP
  have G5 : h5 = t8 + k5*t7 := by
    have hP := plucker A 0 1 2 5
    rw [n_0_1, n_1_2] at hP
    dsimp only [t7, t8, h5, k5]
    first | linear_combination hP | linear_combination -hP
  have J5 : h5 * k2 = t5*h8 + h2 := by
    have hP := plucker A 2 5 6 8
    rw [n_5_6] at hP
    dsimp only [t5, h2, h5, h8, k2]
    first | linear_combination hP | linear_combination -hP
  have E6 : 1 = t6*t8 + h6*t7 := by
    have hP := plucker A 0 1 5 6
    rw [n_0_1, n_5_6] at hP
    dsimp only [t6, t7, t8, h6]
    first | linear_combination hP | linear_combination -hP
  have G6 : h6 = t0 + k6*t8 := by
    have hP := plucker A 0 4 5 6
    rw [n_4_5, n_5_6] at hP
    dsimp only [t0, t8, h6, k6]
    first | linear_combination hP | linear_combination -hP
  have J6 : h6 * k3 = t6*h0 + h3 := by
    have hP := plucker A 0 1 3 6
    rw [n_0_1] at hP
    dsimp only [t6, h0, h3, h6, k3]
    first | linear_combination hP | linear_combination -hP
  have E7 : 1 = t7*t0 + h7*t8 := by
    have hP := plucker A 0 1 4 5
    rw [n_0_1, n_4_5] at hP
    dsimp only [t0, t7, t8, h7]
    first | linear_combination hP | linear_combination -hP
  have G7 : h7 = t1 + k7*t0 := by
    have hP := plucker A 0 1 4 8
    rw [n_0_1, n_0_8] at hP
    dsimp only [t0, t1, h7, k7]
    first | linear_combination hP | linear_combination -hP
  have J7 : h7 * k4 = t7*h1 + h4 := by
    have hP := plucker A 1 4 5 7
    rw [n_4_5] at hP
    dsimp only [t7, h1, h4, h7, k4]
    first | linear_combination hP | linear_combination -hP
  have E8 : 1 = t8*t1 + h8*t0 := by
    have hP := plucker A 0 4 5 8
    rw [n_0_8, n_4_5] at hP
    dsimp only [t0, t1, t8, h8]
    first | linear_combination hP | linear_combination -hP
  have G8 : h8 = t2 + k8*t1 := by
    have hP := plucker A 3 4 5 8
    rw [n_3_4, n_4_5] at hP
    dsimp only [t1, t2, h8, k8]
    first | linear_combination hP | linear_combination -hP
  have J8 : h8 * k5 = t8*h2 + h5 := by
    have hP := plucker A 0 2 5 8
    rw [n_0_8] at hP
    dsimp only [t8, h2, h5, h8, k5]
    first | linear_combination hP | linear_combination -hP
  have hu0 := nine_h ht0 ht1 ht2 E0
  have ku0 := nine_k hu0 ht3 ht2 G0
  have hu1 := nine_h ht1 ht2 ht3 E1
  have ku1 := nine_k hu1 ht4 ht3 G1
  have hu2 := nine_h ht2 ht3 ht4 E2
  have ku2 := nine_k hu2 ht5 ht4 G2
  have hu3 := nine_h ht3 ht4 ht5 E3
  have ku3 := nine_k hu3 ht6 ht5 G3
  have hu4 := nine_h ht4 ht5 ht6 E4
  have ku4 := nine_k hu4 ht7 ht6 G4
  have hu5 := nine_h ht5 ht6 ht7 E5
  have ku5 := nine_k hu5 ht8 ht7 G5
  have hu6 := nine_h ht6 ht7 ht8 E6
  have ku6 := nine_k hu6 ht0 ht8 G6
  have hu7 := nine_h ht7 ht8 ht0 E7
  have ku7 := nine_k hu7 ht1 ht0 G7
  have hu8 := nine_h ht8 ht0 ht1 E8
  have ku8 := nine_k hu8 ht2 ht1 G8
  have hz0 := nine_zero hu0 ku6 ht0 hu3 hu6 J0
  have u0 := nine_unit ht0 ht2 (by linarith only [E0, congrArg (fun x : ℝ => x*t1) hz0])
  have hz1 := nine_zero hu1 ku7 ht1 hu4 hu7 J1
  have u1 := nine_unit ht1 ht3 (by linarith only [E1, congrArg (fun x : ℝ => x*t2) hz1])
  have hz2 := nine_zero hu2 ku8 ht2 hu5 hu8 J2
  have u2 := nine_unit ht2 ht4 (by linarith only [E2, congrArg (fun x : ℝ => x*t3) hz2])
  have hz3 := nine_zero hu3 ku0 ht3 hu6 hu0 J3
  have u3 := nine_unit ht3 ht5 (by linarith only [E3, congrArg (fun x : ℝ => x*t4) hz3])
  have hz4 := nine_zero hu4 ku1 ht4 hu7 hu1 J4
  have u4 := nine_unit ht4 ht6 (by linarith only [E4, congrArg (fun x : ℝ => x*t5) hz4])
  have hz5 := nine_zero hu5 ku2 ht5 hu8 hu2 J5
  have u5 := nine_unit ht5 ht7 (by linarith only [E5, congrArg (fun x : ℝ => x*t6) hz5])
  have hz6 := nine_zero hu6 ku3 ht6 hu0 hu3 J6
  have u6 := nine_unit ht6 ht8 (by linarith only [E6, congrArg (fun x : ℝ => x*t7) hz6])
  have hz7 := nine_zero hu7 ku4 ht7 hu1 hu4 J7
  have u7 := nine_unit ht7 ht0 (by linarith only [E7, congrArg (fun x : ℝ => x*t8) hz7])
  have hz8 := nine_zero hu8 ku5 ht8 hu2 hu5 J8
  have u8 := nine_unit ht8 ht1 (by linarith only [E8, congrArg (fun x : ℝ => x*t0) hz8])
  refine ⟨-1, ?_⟩
  intro p hpair
  have hset : chordPairs 9 4 = {(0, 4), (0, 5), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8)} := by decide
  rw [hset] at hpair
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change _ = -1
    dsimp only [t0] at u0
    linarith only [u0]
  · change _ = -1
    dsimp only [t8] at u8
    linarith only [u8]
  · change _ = -1
    dsimp only [t7] at u7
    linarith only [u7]
  · change _ = -1
    dsimp only [t6] at u6
    linarith only [u6]
  · change _ = -1
    dsimp only [t5] at u5
    linarith only [u5]
  · change _ = -1
    dsimp only [t4] at u4
    linarith only [u4]
  · change _ = -1
    dsimp only [t3] at u3
    linarith only [u3]
  · change _ = -1
    dsimp only [t2] at u2
    linarith only [u2]
  · change _ = -1
    dsimp only [t1] at u1
    linarith only [u1]

end PluckerSmall

/-! The five-direction construction follows the large-dimension observation recorded by @IbnouT in the public problem brief. The group layout, exponent tables and logarithmic normalization below give explicit choices. -/
noncomputable section
namespace LargePolygon
open scoped BigOperators


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private def logSequence (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => -logSequence h i - h i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem logSequence_bound {h : ℕ → ℝ} {n : ℕ} {L : ℝ}
    (hh : ∀ i < n, |h i| ≤ L) :
    ∀ i ≤ n, |logSequence h i| ≤ (i : ℝ) * L := by
  intro i
  induction i with
  | zero => simp [logSequence]
  | succ i ih =>
    intro hi
    rw [logSequence, sub_eq_add_neg, ← neg_add, abs_neg]
    calc
      _ ≤ |logSequence h i| + |h i| := abs_add_le ..
      _ ≤ (i : ℝ) * L + L := add_le_add (ih (by omega)) (hh i (by omega))
      _ = _ := by push_cast; ring

/- Closed logarithmic normalization on an odd cycle, including a uniform bound. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem logNormalize {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (h : ℕ → ℝ) (hh : ∀ i < 2*d+1, |h i| ≤ L) :
    ∃ f : ℕ → ℝ, f (2*d+1) = f 0 ∧
      (∀ i, f i + f (i+1) = -h i) ∧
      ∀ i ≤ 2*d+1, |f i| ≤ 2*(2*(d:ℝ)+1)*L := by
  let n := 2*d+1
  let b := logSequence h
  let f := fun i : ℕ => b i + (-1 : ℝ)^i * (b n / 2)
  refine ⟨f, ?_, ?_, ?_⟩
  · have he : (-1 : ℝ) ^ (2*d+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    dsimp [f,b,n]
    rw [he]
    simp [logSequence]
    <;> ring
  · intro i
    have bi : b (i+1) = -b i - h i := rfl
    dsimp only [f]
    rw [bi, pow_succ]
    ring
  · intro i hi
    have bi := logSequence_bound hh i hi
    have bn := logSequence_bound hh n (le_refl _)
    calc
      |f i| ≤ |b i| + |(-1 : ℝ)^i * (b n / 2)| := abs_add_le ..
      _ = |b i| + |b n| / 2 := by rw [abs_mul, abs_pow, abs_div]; norm_num
      _ ≤ (i : ℝ)*L + (n : ℝ)*L/2 := by dsimp [b]; linarith
      _ ≤ _ := by
        have ii : (i : ℝ) ≤ (2*(d:ℝ)+1) := by exact_mod_cast hi
        dsimp [n]; push_cast; nlinarith [mul_le_mul_of_nonneg_right ii hL]



set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private structure Blocks (d : ℕ) where
  g : ℕ → ℕ
  e : ℕ → ℤ
  lt5 : ∀ i : Fin (2*d+1), g i < 5
  near : ∀ i j : Fin (2*d+1), i.val+1=j.val →
    (g i = g j ∧ 0 ≤ e i + e j) ∨
    (g i + 1 = g j ∧ e i + e j = 0)
  ends : g 0 = 0 ∧ g (2*d) = 4 ∧ e 0 + e (2*d) = 0
  far : ∀ i j : Fin (2*d+1), (i.val+d=j.val ∨ i.val+d+1=j.val) →
    (g i+2 = g j ∨ g i+3 = g j) ∧ 1 ≤ e i + e j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private def grp (n i : ℕ) := 5*i/n
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private def residual (n i : ℕ) := 5*i%n
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private def power (n i : ℕ) : ℤ :=
  if residual n i < 5 ∨ n ≤ residual n i + 5 then 0 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem bounds (n i : ℕ) (hn : 0 < n) (hi : i < n) :
    grp n i < 5 ∧ residual n i < n ∧ 5*i = n * grp n i + residual n i := by
  refine ⟨(Nat.div_lt_iff_lt_mul hn).mpr (by omega), Nat.mod_lt _ hn, ?_⟩
  exact (Nat.div_add_mod (5*i) n).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem bigBlocks (d : ℕ) (hd : 13 ≤ d) : Nonempty (Blocks d) := by
  let n := 2*d+1
  have hn : 0 < n := by dsimp [n]; omega
  have hsize : 27 ≤ n := by dsimp [n]; omega
  let g := grp n
  let e := power n
  refine ⟨⟨g,e,fun i => (bounds n i hn i.isLt).1, ?_, ?_, ?_⟩⟩
  · intro i j hij
    rcases bounds n i hn i.isLt with ⟨hi,hr,he⟩
    rcases bounds n j hn j.isLt with ⟨hj,hs,hf⟩
    change grp n i = grp n j ∧ _ ∨ grp n i + 1 = grp n j ∧ _
    dsimp [e,power]
    by_cases h : grp n i = grp n j
    · left; exact ⟨h, by split <;> split <;> omega⟩
    · right
      generalize hGi : grp n i = I at *
      generalize hGj : grp n j = J at *
      have hI : I=0 ∨ I=1 ∨ I=2 ∨ I=3 ∨ I=4 := by omega
      have hJ : J=0 ∨ J=1 ∨ J=2 ∨ J=3 ∨ J=4 := by omega
      rcases hI with rfl|rfl|rfl|rfl|rfl <;> rcases hJ with rfl|rfl|rfl|rfl|rfl <;> (try simp_all only [Nat.mul_zero, Nat.mul_one]) <;>
        first | omega | (constructor <;> first | exact True.intro | omega | (split <;> split <;> omega))
  · have b := bounds n (2*d) hn (by dsimp [n]; omega)
    have h4 : grp n (2*d) = 4 := by
      generalize hGi : grp n (2*d) = I at *
      obtain ⟨hg,hr,he⟩ := b
      have he' : n = 2*d+1 := rfl
      have hh : I=0 ∨ I=1 ∨ I=2 ∨ I=3 ∨ I=4 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl <;> omega
    obtain ⟨_,_,hb⟩ := b
    rw [h4] at hb
    have he' : n = 2*d+1 := rfl
    have htop : n ≤ residual n (2*d) + 5 := by omega
    refine ⟨by simp [g,grp], h4, ?_⟩
    have h₀ : e 0 = 0 := by simp [e, power, residual]
    have h₁ : e (2*d) = 0 := if_pos (Or.inr htop)
    rw [h₀, h₁]; decide
  · intro i j hij
    rcases bounds n i hn i.isLt with ⟨hi,hr,he⟩
    rcases bounds n j hn j.isLt with ⟨hj,hs,hf⟩
    change (grp n i + 2 = grp n j ∨ grp n i + 3 = grp n j) ∧ _
    dsimp [e,power]
    have he' : n = 2*d+1 := rfl
    generalize hGi : grp n i = I at *
    generalize hGj : grp n j = J at *
    have hI : I=0 ∨ I=1 ∨ I=2 ∨ I=3 ∨ I=4 := by omega
    have hJ : J=0 ∨ J=1 ∨ J=2 ∨ J=3 ∨ J=4 := by omega
    rcases hI with rfl|rfl|rfl|rfl|rfl <;> rcases hJ with rfl|rfl|rfl|rfl|rfl <;> first | omega | (constructor <;> first | exact True.intro | omega | (split <;> split <;> omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem blocks8 : Nonempty (Blocks 8) := by
  let g : ℕ → ℕ := fun i => ([0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4] : List ℕ)[i]?.getD 0
  let e : ℕ → ℤ := fun i => ([0, 5, 2, -2, 5, 4, -4, 5, 5, 1, -1, 5, 3, -3, 5, 5, 0] : List ℤ)[i]?.getD 0
  exact ⟨⟨g,e,by decide,by decide,by decide,by decide⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem blocks9 : Nonempty (Blocks 9) := by
  let g : ℕ → ℕ := fun i => ([0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4] : List ℕ)[i]?.getD 0
  let e : ℕ → ℤ := fun i => ([0, 5, 2, -2, 5, 5, 0, 0, 5, 5, 1, -1, 5, 5, -1, 1, 5, 5, 0] : List ℤ)[i]?.getD 0
  exact ⟨⟨g,e,by decide,by decide,by decide,by decide⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem blocks10 : Nonempty (Blocks 10) := by
  let g : ℕ → ℕ := fun i => ([0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4] : List ℕ)[i]?.getD 0
  let e : ℕ → ℤ := fun i => ([0, 5, 5, 0, 0, 5, 5, 0, 0, 5, 5, 1, -1, 5, 5, 1, -1, 5, 5, 5, 0] : List ℤ)[i]?.getD 0
  exact ⟨⟨g,e,by decide,by decide,by decide,by decide⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem blocks11 : Nonempty (Blocks 11) := by
  let g : ℕ → ℕ := fun i => ([0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4] : List ℕ)[i]?.getD 0
  let e : ℕ → ℤ := fun i => ([0, 5, 5, 0, 0, 5, 5, 0, 0, 5, 5, 5, 1, -1, 5, 5, 5, -1, 1, 5, 5, 5, 0] : List ℤ)[i]?.getD 0
  exact ⟨⟨g,e,by decide,by decide,by decide,by decide⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem blocks12 : Nonempty (Blocks 12) := by
  let g : ℕ → ℕ := fun i => ([0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4] : List ℕ)[i]?.getD 0
  let e : ℕ → ℤ := fun i => ([0, 5, 5, 5, 0, 0, 5, 5, 5, 0, 0, 5, 5, 5, 0, 0, 5, 5, 5, 0, 0, 5, 5, 5, 0] : List ℤ)[i]?.getD 0
  exact ⟨⟨g,e,by decide,by decide,by decide,by decide⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem blocksExist (d : ℕ) (hd : 8 ≤ d) : Nonempty (Blocks d) := by
  by_cases h : 13 ≤ d
  · exact bigBlocks d h
  · have dh : d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 := by omega
    rcases dh with rfl|rfl|rfl|rfl|rfl <;> first | exact blocks8 | exact blocks9 | exact blocks10 | exact blocks11 | exact blocks12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private def dirX : ℕ → ℝ
  | 0 => 1 | 1 => -1 | 2 => -2 | 3 => 2 | _ => 1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private def dirY : ℕ → ℝ
  | 0 => 0 | 1 => 3 | 2 => -1 | 3 => -1 | _ => 3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private def sheared (g k : ℕ) (x y : ℝ) :=
  dirX g * dirY k - dirX k * dirY g + (dirX g * dirX k) * (y-x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem shearedNear {g k : ℕ} (hg : g < 5) (hk : k < 5)
    (h : g+1=k ∨ (g=0 ∧ k=4)) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1/10) (hy : 0 ≤ y ∧ y ≤ 1/10) :
    1/2 ≤ sheared g k x y ∧ sheared g k x y ≤ 100 := by
  interval_cases g <;> interval_cases k <;> (try omega) <;> norm_num [sheared,dirX,dirY] <;>
    constructor <;> linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem shearedFar {g k : ℕ} (hg : g < 5) (hk : k < 5)
    (h : g+2=k ∨ g+3=k) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1/10) (hy : 0 ≤ y ∧ y ≤ 1/10) :
    sheared g k x y ≤ -1/2 := by
  interval_cases g <;> interval_cases k <;> (try omega) <;> norm_num [sheared,dirX,dirY] <;> linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private def slopeInc {d : ℕ} (b : Blocks d) (t : ℝ) (j : ℕ) :=
  if b.g j = b.g (j+1) then
    Real.exp (-t * ((b.e j + b.e (j+1) : ℤ) : ℝ)) / (10 * (2*(d:ℝ)+1))
  else 0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private def slope {d : ℕ} (b : Blocks d) (t : ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, slopeInc b t j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem slopeBounds {d : ℕ} (b : Blocks d) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin (2*d+1)) : 0 ≤ slope b t i ∧ slope b t i ≤ 1/10 := by
  constructor
  · apply Finset.sum_nonneg
    intro j hj
    unfold slopeInc
    split <;> positivity
  · calc
      slope b t i ≤ ∑ _j ∈ Finset.range i.val, (1 : ℝ)/(10*(2*(d:ℝ)+1)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        let p : Fin (2*d+1) := ⟨j, by omega⟩
        let q : Fin (2*d+1) := ⟨j+1, by omega⟩
        have hn := b.near p q rfl
        change (b.g j = b.g (j+1) ∧ _ ∨ b.g j+1 = b.g (j+1) ∧ _) at hn
        unfold slopeInc
        split_ifs with h
        · have he : 0 ≤ b.e j + b.e (j+1) := by
            rcases hn with hn | hn
            · exact hn.2
            · omega
          have he' : 0 ≤ ((b.e j + b.e (j+1) : ℤ) : ℝ) := by exact_mod_cast he
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) he')
        · positivity
      _ ≤ 1/10 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hi : (i.val:ℝ) ≤ 2*(d:ℝ)+1 := by exact_mod_cast i.isLt.le
        rw [mul_one_div, div_le_div_iff₀] <;> first | positivity | nlinarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private def rawDet {d : ℕ} (b : Blocks d) (t : ℝ) (i j : ℕ) :=
  Real.exp (t * ((b.e i + b.e j : ℤ) : ℝ)) *
    sheared (b.g i) (b.g j) (slope b t i) (slope b t j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem rawSame {d : ℕ} (b : Blocks d) (t : ℝ)
    {i : ℕ} (hg : b.g i = b.g (i+1)) :
    rawDet b t i (i+1) = dirX (b.g i)^2/(10*(2*(d:ℝ)+1)) := by
  unfold rawDet sheared
  simp only [← hg]
  have hs : slope b t (i+1) - slope b t i = slopeInc b t i := by
    simp [slope,Finset.sum_range_succ]
  rw [hs]
  simp only [slopeInc, if_pos hg]
  have he := Real.exp_add (t * ((b.e i + b.e (i+1) : ℤ) : ℝ))
    (-t * ((b.e i + b.e (i+1) : ℤ) : ℝ))
  have hprod : Real.exp (t * ((b.e i + b.e (i+1) : ℤ) : ℝ)) *
      Real.exp (-t * ((b.e i + b.e (i+1) : ℤ) : ℝ)) = 1 := by
    rw [← he]; simp [neg_mul]
  linear_combination (dirX (b.g i)^2/(10*(2*(d:ℝ)+1))) * hprod

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private def lowerNear (d : ℕ) : ℝ := 1/(10*(2*(d:ℝ)+1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem rawBounds {d : ℕ} (b : Blocks d) {t : ℝ} (ht : 0 ≤ t)
    (i j : Fin (2*d+1)) (h : i.val+1=j.val ∨ (i.val=0 ∧ j.val=2*d)) :
    lowerNear d ≤ rawDet b t i j ∧ rawDet b t i j ≤ 100 := by
  have hl : lowerNear d ≤ 1/2 := by
    dsimp [lowerNear]; rw [div_le_div_iff₀] <;> first | positivity | nlinarith
  have hi := b.lt5 i
  have hj := b.lt5 j
  have hc : (b.g i = b.g j ∧ i.val+1=j.val) ∨
      ((b.g i+1=b.g j ∨ (b.g i=0 ∧ b.g j=4)) ∧ b.e i+b.e j=0) := by
    rcases h with h|⟨h,h'⟩
    · rcases b.near i j h with ⟨a,_⟩|⟨a,c⟩
      · exact Or.inl ⟨a,h⟩
      · exact Or.inr ⟨Or.inl a,c⟩
    · simp only [h,h']; exact Or.inr ⟨Or.inr ⟨b.ends.1,b.ends.2.1⟩,b.ends.2.2⟩
  rcases hc with ⟨a,h⟩|⟨a,e⟩
  · rw [← h]
    rw [← h] at a
    rw [rawSame b t a]; unfold lowerNear
    have hx : 1 ≤ dirX (b.g i)^2 ∧ dirX (b.g i)^2 ≤ 4 := by
      generalize hz : b.g i = k at *
      interval_cases k <;> norm_num [dirX]
    constructor
    · exact div_le_div_of_nonneg_right hx.1 (by positivity)
    · apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
  · simp only [rawDet,e,Int.cast_zero,mul_zero,Real.exp_zero,one_mul]
    obtain ⟨ha,hb⟩ := shearedNear hi hj a (slopeBounds b ht i) (slopeBounds b ht j)
    exact ⟨hl.trans ha,hb⟩
open OMA.S_mo_311964

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem chordDiff {n s : ℕ} (hs : 0 < s) (hsn : s < n)
    {p : Fin n × Fin n} (hp : p ∈ chordPairs n s) :
    p.1.val + s = p.2.val ∨ p.1.val + (n-s) = p.2.val := by
  obtain ⟨hlt,h⟩ := (Finset.mem_filter.mp hp).2
  have hi := p.1.isLt
  have hj := p.2.isLt
  have hlt' : p.1.val < p.2.val := hlt
  have inrange : 0 ≤ (p.2.val : ℤ) - p.1.val ∧ (p.2.val : ℤ) - p.1.val < n := by omega
  have agree {a c : ℤ} (ha : 0 ≤ a ∧ a < n) (hc : 0 ≤ c ∧ c < n)
      (hm : Int.ModEq (n : ℤ) a c) : a = c := by
    change a % (n:ℤ) = c % (n:ℤ) at hm
    simpa [Int.emod_eq_of_lt ha.1 ha.2,Int.emod_eq_of_lt hc.1 hc.2] using hm
  rcases h with h|h
  · have he := agree inrange (c:=(s:ℤ)) (by omega) h
    omega
  · have hm : Int.ModEq (n : ℤ) (-(s:ℤ)) (-(s:ℤ) + n) :=
      Int.modEq_iff_dvd.mpr (by simp)
    have he := agree inrange (c:=-(s:ℤ)+n) (by omega) (h.trans hm)
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem arbitraryFar (d : ℕ) (hd : 8 ≤ d) (B : ℝ) :
    ∃ A : Matrix (Fin 2) (Fin (2*d+1)) ℝ, nearNormalized A ∧
      ∀ p ∈ chordPairs (2*d+1) d, pluckerCoordinate A p < B := by
  classical
  obtain ⟨b⟩ := blocksExist d hd
  let n := 2*d+1
  let M : ℝ := 2*(d:ℝ)+1
  let L : ℝ := |Real.log (lowerNear d)| + |Real.log 100|
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let t : ℝ := 4*M*L+2*|B|+2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let raw := rawDet b t
  let c := fun i : ℕ => if i < 2*d then raw i (i+1) else raw 0 (2*d)
  have hlow : 0 < lowerNear d := by dsimp [lowerNear]; positivity
  have hc : ∀ i < n, lowerNear d ≤ c i ∧ c i ≤ 100 := by
    intro i hi
    dsimp [c]
    split_ifs with h
    · exact rawBounds b ht ⟨i,hi⟩ ⟨i+1, by omega⟩ (Or.inl rfl)
    · exact rawBounds b ht ⟨0,by omega⟩ ⟨2*d,by omega⟩ (Or.inr ⟨rfl,rfl⟩)
  have hcpos : ∀ i < n, 0 < c i := fun i hi => hlow.trans_le (hc i hi).1
  have logs : ∀ i < 2*d+1, |Real.log (c i)| ≤ L := by
    intro i hi
    obtain ⟨hl,hu⟩ := hc i hi
    have h₁ := Real.log_le_log hlow hl
    have h₂ := Real.log_le_log (hcpos i hi) hu
    rw [abs_le]; dsimp [L]; constructor <;> linarith [
      neg_abs_le (Real.log (lowerNear d)), le_abs_self (Real.log 100),
      abs_nonneg (Real.log (lowerNear d)), abs_nonneg (Real.log 100)]
  obtain ⟨f,fe,fs,fb⟩ := logNormalize hL (fun i => Real.log (c i)) logs
  let amp := fun i : ℕ => Real.exp (f i) * Real.exp (t * (b.e i : ℝ))
  let A : Matrix (Fin 2) (Fin (2*d+1)) ℝ := fun row i =>
    if row = 0 then amp i * dirX (b.g i)
    else amp i * (dirY (b.g i) + dirX (b.g i)*slope b t i)
  have det (p : Fin (2*d+1) × Fin (2*d+1)) :
      pluckerCoordinate A p = Real.exp (f p.1 + f p.2) * raw p.1 p.2 := by
    dsimp [A,amp,pluckerCoordinate,raw,rawDet,sheared]
    norm_num [Real.exp_add, mul_add]
    <;> ring
  refine ⟨A, ?_, ?_⟩
  · intro p hp
    rcases chordDiff (by decide : 0<1) (by omega) hp with h|h
    · rw [det, ← h,fs,Real.exp_neg,Real.exp_log (hcpos p.1 p.1.isLt)]
      have hl : p.1.val < 2*d := by have := p.2.isLt; omega
      have hnz : raw p.1 (p.1.val+1) ≠ 0 := by simpa [c,hl] using (hcpos p.1 p.1.isLt).ne'
      simp [c,hl,hnz]
    · have hp0 : p.1.val=0 := by have := p.2.isLt; omega
      have hp2 : p.2.val=2*d := by omega
      rw [det,hp0,hp2]
      have hclose : f 0 + f (2*d) = -Real.log (c (2*d)) := by
        have hf := fs (2*d)
        rw [fe] at hf
        linarith
      rw [hclose,Real.exp_neg,Real.exp_log (hcpos _ (by dsimp [n]; omega))]
      have hnz : raw 0 (2*d) ≠ 0 := by simpa [c] using (hcpos (2*d) (by dsimp [n]; omega)).ne'
      simp [c,hnz]
  · intro p hp
    have hdiff := chordDiff (by omega : 0 < d) (by omega) hp
    have hf := b.far p.1 p.2 (by omega)
    obtain ⟨hh, he⟩ := hf
    have hneg := shearedFar (b.lt5 p.1) (b.lt5 p.2) hh
      (slopeBounds b ht p.1) (slopeBounds b ht p.2)
    have he' : 1 ≤ ((b.e p.1.val + b.e p.2.val : ℤ) : ℝ) := by exact_mod_cast he
    have b₁ := (abs_le.mp (fb p.1 p.1.isLt.le)).1
    have b₂ := (abs_le.mp (fb p.2 p.2.isLt.le)).1
    have big : 2*|B|+2 ≤ (f p.1 + f p.2) + t*((b.e p.1.val+b.e p.2.val:ℤ):ℝ) := by
      have ha := mul_le_mul_of_nonneg_left he' ht
      dsimp [t,M] at *
      linarith
    have hg := Real.add_one_le_exp ((f p.1+f p.2) + t*((b.e p.1.val+b.e p.2.val:ℤ):ℝ))
    rw [det]
    dsimp only [raw,rawDet]
    rw [← mul_assoc, ← Real.exp_add]
    have hh' := mul_le_mul_of_nonneg_left hneg (Real.exp_pos ((f p.1+f p.2) + t*((b.e p.1.val+b.e p.2.val:ℤ):ℝ))).le
    nlinarith [neg_abs_le B]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem large_no_minimum {d : ℕ} (hd : 8 ≤ d) {A : Matrix (Fin 2) (Fin (2*d+1)) ℝ} :
    ¬ minimizesFarMaximum d A := by
  classical
  rintro ⟨_,v,hv,hmin⟩
  obtain ⟨B,hB,hlt⟩ := arbitraryFar d hd v
  obtain ⟨p,hp,_⟩ := hv.1
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image (chordPairs (2*d+1) d)
    (pluckerCoordinate B) ⟨p,hp⟩
  have hg : IsGreatest (farValues d B) (pluckerCoordinate B q) := by
    refine ⟨⟨q,hq,rfl⟩, ?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact hmax r hr
  exact (not_le.mpr (hlt q hq)) (hmin B hB _ hg)

end LargePolygon

namespace PluckerCert

/- Scalar parts of a transfer column and its derivative with respect to z, evaluated at z = 1.
    Top coordinate, bottom coordinate, derivative of the top, derivative of the bottom. -/
structure Col (α : Type) where
  top : α
  bot : α
  dtop : α
  dbot : α

structure Ops (α : Type) where
  int : ℤ → α
  add : α → α → α
  sub : α → α → α
  scale : ℤ → α → α
  var : ℕ → α → α

/- Advances a column by multiplying successively by
    [[5z, -v[(i-1)%n]*v[(i+1)%n]],[1,0]], from i=0 onwards. -/
def walk {α : Type} (o : Ops α) (n : ℕ) (initial : Col α) : ℕ → Col α
  | 0 => initial
  | i+1 =>
    let p := walk o n initial i
    let prod := fun a => o.var ((i+n-1)%n) (o.var ((i+1)%n) a)
    ⟨o.sub (o.scale 5 p.top) (prod p.bot), p.top,
     o.sub (o.scale 5 (o.add p.top p.dtop)) (prod p.dbot), p.dtop⟩

def allprod {α : Type} (o : Ops α) : ℕ → α
  | 0 => o.int 1
  | i+1 => o.var i (allprod o i)

def expr {α : Type} (o : Ops α) (n : ℕ) (cp cq cyc : ℤ) : α :=
  let a := walk o n ⟨o.int 1,o.int 0,o.int 0,o.int 0⟩ n
  let b := walk o n ⟨o.int 0,o.int 1,o.int 0,o.int 0⟩ n
  let p := o.add (o.add a.top b.bot) (o.scale cyc (allprod o n))
  let q := o.add a.dtop b.dbot
  o.add (o.scale cp p) (o.scale cq q)

def realOps (v : ℕ → ℝ) : Ops ℝ :=
  ⟨fun z => z, (·+·), (·-·), fun z a => (z:ℝ)*a, fun i a => v i * a⟩

/- Multivariate Horner form. Branch i p q represents p + X_i*q. -/
inductive H where
  | c (z : ℤ)
  | node (i : ℕ) (a : ℤ) (p : H) (b : ℤ) (q : H)
  deriving Inhabited

namespace H

def smul (z : ℤ) : H → H
  | .c b => .c (z*b)
  | .node i a p b q => .node i (z*a) p (z*b) q

def addC (k t : ℤ) : H → H
  | .c z => .c (k+t*z)
  | .node i a p b q => .node i 1 (addC k (t*a) p) (t*b) q

def addN (i : ℕ) (a : ℤ) (p : H) (b : ℤ) (q : H)
    (fp fq : ℤ → H → H) (t : ℤ) : H → H
  | .c 0 => .node i a p b q
  | .c z => .node i 1 (fp t (.c z)) b q
  | s@(.node j u lo v hi) =>
    if i < j then .node i 1 (fp t s) b q
    else if j < i then .node j 1 (addN i a p b q fp fq (t*u) lo) (t*v) hi
    else .node i 1 (fp (t*u) lo) 1 (fq (t*v) hi)

def plusScaled (z : ℤ) : H → ℤ → H → H
  | .c 0 => fun t q => smul t q
  | .c k => fun t q => addC (z*k) t q
  | .node i a p b q => addN i (z*a) p (z*b) q
    (plusScaled (z*a) p) (plusScaled (z*b) q)

def plus (p q : H) := plusScaled 1 p 1 q

def affine (b : ℤ) (j : ℕ) : H → H
  | .c 0 => .c 0
  | .c z => .node j b (.c z) 1 (.c z)
  | s@(.node i l p h q) =>
    if j < i then .node j b s 1 s
    else if i < j then .node i l (affine b j p) h (affine b j q)
    else .node i (b*l) p 1 (plusScaled 1 s (b*h) q)

def val (x : ℕ → ℝ) : H → ℝ
  | .c z => z
  | .node i a p b q => (a:ℝ)*p.val x + x i*((b:ℝ)*q.val x)

theorem val_smul (x : ℕ → ℝ) (t : ℤ) (p : H) :
    (smul t p).val x = (t:ℝ)*p.val x := by
  cases p <;> simp [smul,val] <;> ring

theorem val_addC (x : ℕ → ℝ) (k t : ℤ) (q : H) :
    (addC k t q).val x = (k:ℝ)+(t:ℝ)*q.val x := by
  induction q generalizing k t <;> simp_all [addC,val] <;> ring

theorem val_plusScaled (x : ℕ → ℝ) (z : ℤ) (p : H) (t : ℤ) (q : H) :
    (plusScaled z p t q).val x = (z:ℝ)*p.val x + (t:ℝ)*q.val x := by
  induction p generalizing z t q with
  | c k =>
    by_cases hk : k = 0 <;> simp [plusScaled,hk,val,val_smul,val_addC]
  | node i a p b r hp hr =>
    change (addN i (z*a) p (z*b) r (plusScaled (z*a) p) (plusScaled (z*b) r) t q).val x = _
    induction q generalizing t with
    | c k => by_cases hk : k = 0 <;> simp [addN,hk,val,hp] <;> ring
    | node j u l v h hl hh =>
      by_cases hij : i < j
      · simp [addN,hij,val,hp]; ring
      by_cases hji : j < i
      · simp [addN,hij,hji,val,hl]; ring
      have e : j = i := by omega
      subst j
      simp [addN,val,hp,hr]; ring

theorem val_plus (x : ℕ → ℝ) (p q : H) :
    (plus p q).val x = p.val x + q.val x := by simp [plus,val_plusScaled]

theorem val_affine (x : ℕ → ℝ) (b : ℤ) (j : ℕ) (p : H) :
    (affine b j p).val x = ((b:ℝ) + x j)*p.val x := by
  induction p with
  | c a => by_cases ha : a = 0 <;> simp [affine,ha,val] <;> ring
  | node i a p c q hp hq =>
    by_cases hji : j < i
    · simp [affine,hji,val]; ring
    by_cases hij : i < j
    · simp [affine,hji,hij,val,hp,hq]; ring
    have eq : j = i := by omega
    subst i
    simp [affine,val,val_plusScaled]; ring

def ops (b : ℤ) : Ops H :=
  ⟨.c,plus,fun p q => plusScaled 1 p (-1) q,smul,affine b⟩

def nonnegAux (a : ℤ) : H → Bool
  | .c z => 0 ≤ a*z
  | .node _ l p h q => nonnegAux (a*l) p && nonnegAux (a*h) q

def goodAux (a : ℤ) : H → Bool
  | .c _ => true
  | .node _ l p h q => goodAux (a*l) p && nonnegAux (a*h) q

def nonneg := nonnegAux 1
def good := goodAux 1

end H
end PluckerCert
namespace PluckerCert

namespace H

theorem hInt (b z : ℤ) : (ops b).int z = .c z := rfl
theorem hAdd (x : ℕ → ℝ) (b : ℤ) (p q : H) :
    ((ops b).add p q).val x = p.val x + q.val x := val_plus _ _ _
theorem hSub (x : ℕ → ℝ) (b : ℤ) (p q : H) :
    ((ops b).sub p q).val x = p.val x - q.val x := by
  change (plusScaled 1 p (-1) q).val x = _
  simp [val_plusScaled,sub_eq_add_neg]
theorem hScale (x : ℕ → ℝ) (b z : ℤ) (p : H) :
    ((ops b).scale z p).val x = (z:ℝ)*p.val x := val_smul _ _ _
theorem hVar (x : ℕ → ℝ) (b : ℤ) (i : ℕ) (p : H) :
    ((ops b).var i p).val x = ((b:ℝ)+x i)*p.val x := val_affine _ _ _ _
theorem rInt (y : ℕ → ℝ) (z : ℤ) : (realOps y).int z = (z:ℝ) := rfl
theorem rAdd (y : ℕ → ℝ) (a b : ℝ) : (realOps y).add a b = a+b := rfl
theorem rSub (y : ℕ → ℝ) (a b : ℝ) : (realOps y).sub a b = a-b := rfl
theorem rScale (y : ℕ → ℝ) (z : ℤ) (a : ℝ) : (realOps y).scale z a = (z:ℝ)*a := rfl
theorem rVar (y : ℕ → ℝ) (i : ℕ) (a : ℝ) : (realOps y).var i a = y i*a := rfl

theorem val_walk (x : ℕ → ℝ) (b : ℤ) (n : ℕ) (c : Col H) (i : ℕ) :
    let a := walk (ops b) n c i
    let d := walk (realOps (fun j => (b:ℝ) + x j)) n
      ⟨c.top.val x,c.bot.val x,c.dtop.val x,c.dbot.val x⟩ i
    a.top.val x = d.top ∧ a.bot.val x = d.bot ∧ a.dtop.val x = d.dtop ∧ a.dbot.val x = d.dbot := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    simp only [walk,hSub,hAdd,hScale,hVar,rSub,rAdd,rScale,rVar,h1,h2,h3,h4,
      and_self]

theorem val_allprod (x : ℕ → ℝ) (b : ℤ) (n : ℕ) :
    (allprod (ops b) n).val x = allprod (realOps (fun j => (b:ℝ)+x j)) n := by
  induction n with
  | zero => simp [allprod,ops,realOps,val]
  | succ n ih => simp only [allprod,hVar,rVar,ih]

theorem val_expr (x : ℕ → ℝ) (b : ℤ) (n : ℕ) (cp cq cyc : ℤ) :
    (expr (ops b) n cp cq cyc).val x = expr (realOps (fun j => (b:ℝ)+x j)) n cp cq cyc := by
  have h₁ := val_walk x b n ⟨.c 1,.c 0,.c 0,.c 0⟩ n
  have h₂ := val_walk x b n ⟨.c 0,.c 1,.c 0,.c 0⟩ n
  simp only [val,Int.cast_one,Int.cast_zero] at h₁ h₂
  obtain ⟨a1,_,a3,_⟩ := h₁
  obtain ⟨_,b2,_,b4⟩ := h₂
  simp only [expr,hAdd,hScale,hInt,rAdd,rScale,rInt,val_allprod,Int.cast_one,Int.cast_zero,
    a1,a3,b2,b4]

theorem good_of_nonneg (p : H) (a : ℤ) : nonnegAux a p = true → goodAux a p = true := by
  induction p generalizing a <;> simp_all [goodAux,nonnegAux]

theorem val_nonnegAux {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (p : H) (a : ℤ) :
    nonnegAux a p = true → 0 ≤ (a:ℝ)*p.val x := by
  induction p generalizing a with
  | c z =>
    simp only [nonnegAux,decide_eq_true_eq,val]
    intro h
    exact_mod_cast h
  | node i l p h q hp hq =>
    simp only [nonnegAux,Bool.and_eq_true,val]
    rintro ⟨h₁,h₂⟩
    have u := hp (a*l) h₁
    have v := mul_nonneg (hx i) (hq (a*h) h₂)
    push_cast at u v
    nlinarith only [u,v]

theorem val_monoAux {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i)
    (p : H) (a : ℤ) : goodAux a p = true → (a:ℝ)*p.val x ≤ (a:ℝ)*p.val y := by
  induction p generalizing a with
  | c z => simp [val]
  | node i l p h q hp hq =>
    simp only [goodAux,Bool.and_eq_true,val]
    rintro ⟨h₁,h₂⟩
    have u := hp (a*l) h₁
    have v := mul_le_mul (hxy i) (hq (a*h) (good_of_nonneg _ _ h₂))
      (val_nonnegAux hx _ _ h₂) ((hx i).trans (hxy i))
    push_cast at u v
    nlinarith only [u,v]

theorem val_mono {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (p : H) :
    p.good = true → p.val x ≤ p.val y := by simpa [good] using val_monoAux hx hxy p 1
def varsum : ℕ → H
  | 0 => .c 0
  | i+1 => plus (varsum i) (.node i 1 (.c 0) 1 (.c 1))

theorem val_varsum (x : ℕ → ℝ) (n : ℕ) :
    (varsum n).val x = ∑ i ∈ Finset.range n, x i := by
  induction n <;> simp_all [varsum,val_plus,val,Finset.sum_range_succ]

def residual (n : ℕ) (b cp cq cyc : ℤ) : H :=
   plusScaled 1 (expr (ops b) n cp cq cyc) (-1) (varsum n)

theorem compare_of_cert (n : ℕ) (b cp cq cyc : ℤ)
    (cert : (residual n b cp cq cyc).good = true) (x y : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i)
    (h : expr (realOps (fun i => (b:ℝ)+x i)) n cp cq cyc =
         expr (realOps (fun i => (b:ℝ)+y i)) n cp cq cyc) :
    ∀ i < n, x i = y i := by
  have m := val_mono hx hxy _ cert
  simp only [residual,val_plusScaled,val_expr,val_varsum,Int.cast_neg,Int.cast_one,one_mul,h] at m
  have sums : (∑ i ∈ Finset.range n, x i) = ∑ i ∈ Finset.range n, y i :=
    le_antisymm (Finset.sum_le_sum fun i _ => hxy i) (by linarith)
  intro i hi
  exact (Finset.sum_eq_sum_iff_of_le (s := Finset.range n) (fun j _ => hxy j)).mp sums i
    (Finset.mem_range.mpr hi)

def leftBranch : H → H
  | .c z => .c z
  | .node _ a p _ _ => smul a p

def rightBranch : H → H
  | .c _ => .c 0
  | .node _ _ _ b q => smul b q
theorem good_smul (p : H) (a b : ℤ) :
    goodAux a (smul b p) = goodAux (a*b) p := by
  cases p <;> simp [smul,goodAux,Int.mul_assoc]

theorem pos_smul (p : H) (a b : ℤ) :
    nonnegAux a (smul b p) = nonnegAux (a*b) p := by
  cases p <;> simp [smul,nonnegAux,Int.mul_assoc]

theorem good_node_split (p : H) (ha : p.leftBranch.good = true)
    (hb : p.rightBranch.nonneg = true) : p.good = true := by
  cases p <;> simp_all [good,nonneg,leftBranch,rightBranch,goodAux,nonnegAux,good_smul,pos_smul]

theorem pos_node_split (p : H) (ha : p.leftBranch.nonneg = true)
    (hb : p.rightBranch.nonneg = true) : p.nonneg = true := by
  cases p <;> simp_all [nonneg,leftBranch,rightBranch,nonnegAux,pos_smul]

end H
end PluckerCert

namespace PluckerCert.H

/- Ordered Horner form. The low branch contains no further occurrence of the node variable. -/
def valid (k : ℕ) : H → Prop
  | .c _ => True
  | .node i _ p _ q => k ≤ i ∧ valid (i+1) p ∧ valid i q

theorem valid_weaken {k j : ℕ} (p : H) (hk : k ≤ j) (hp : valid j p) : valid k p := by
  cases p with
  | c => trivial
  | node i l p h q => exact ⟨hk.trans hp.1,hp.2⟩

theorem valid_smul {k : ℕ} (t : ℤ) (p : H) (hp : valid k p) : valid k (smul t p) := by
  cases p <;> exact hp

theorem valid_addC {k : ℕ} (z t : ℤ) (p : H) (hp : valid k p) : valid k (addC z t p) := by
  induction p generalizing k t with
  | c => trivial
  | node i l p h q hl hh => exact ⟨hp.1,hl _ hp.2.1,hp.2.2⟩

theorem valid_plusScaled (p : H) {k : ℕ} (vp : valid k p) (z : ℤ) (q : H) (t : ℤ)
    (vq : valid k q) : valid k (plusScaled z p t q) := by
  induction p generalizing k z q t with
  | c u =>
    by_cases hu : u = 0
    · simpa [plusScaled,hu] using valid_smul t q vq
    simpa [plusScaled,hu] using valid_addC (z*u) t q vq
  | node i a p b r hp hr =>
    change valid k (addN i (z*a) p (z*b) r (plusScaled (z*a) p) (plusScaled (z*b) r) t q)
    induction q generalizing k t with
    | c u =>
      by_cases hu : u = 0
      · simpa [addN,hu,valid] using vp
      simp only [addN,hu,valid]
      exact ⟨vp.1,hp vp.2.1 _ _ _ trivial,vp.2.2⟩
    | node j c l d s hl hs =>
      by_cases hij : i < j
      · simp only [addN,hij,if_true,valid]
        exact ⟨vp.1,hp vp.2.1 _ _ _ ⟨hij,vq.2⟩,vp.2.2⟩
      by_cases hji : j < i
      · simp only [addN,hij,hji,if_false,if_true,valid]
        exact ⟨vq.1,hl ⟨hji,vp.2⟩ _ vq.2.1,vq.2.2⟩
      have he : j = i := by omega
      subst j
      simp only [addN,lt_self_iff_false,if_false,valid]
      exact ⟨vp.1,hp vp.2.1 _ _ _ vq.2.1,hr vp.2.2 _ _ _ vq.2.2⟩

theorem valid_affine {k : ℕ} (b : ℤ) (j : ℕ) (p : H) (hj : k ≤ j) (vp : valid k p) :
    valid k (affine b j p) := by
  induction p generalizing k with
  | c z =>
    by_cases hz : z = 0
    · simp [affine,hz,valid]
    simp [affine,hz,valid,hj]
  | node i l p h q hp hq =>
    by_cases hji : j < i
    · simp only [affine,hji,if_true,valid]
      exact ⟨hj,⟨hji,vp.2⟩,⟨Nat.le_of_lt hji,vp.2⟩⟩
    by_cases hij : i < j
    · simp only [affine,hji,hij,if_false,if_true,valid]
      exact ⟨vp.1,hp hij vp.2.1,hq (Nat.le_of_lt hij) vp.2.2⟩
    have he : j = i := by omega
    subst j
    simp only [affine,lt_self_iff_false,if_false,valid]
    exact ⟨vp.1,vp.2.1,valid_plusScaled (.node i l p h q) (k:=i) ⟨le_rfl,vp.2⟩ _ _ _ vp.2.2⟩

theorem valid_congr {k : ℕ} (p : H) (vp : valid k p) (x y : ℕ → ℝ)
    (h : ∀ j, k ≤ j → x j = y j) : p.val x = p.val y := by
  induction p generalizing k with
  | c => rfl
  | node i a p b q hp hq =>
    have hi : k ≤ i := vp.1
    simp only [val,h i hi,hp vp.2.1 (fun j hj => h j (hi.trans ((Nat.le_succ i).trans hj))),
      hq vp.2.2 (fun j hj => h j (hi.trans hj))]

def validCol (c : Col H) : Prop :=
  valid 0 c.top ∧ valid 0 c.bot ∧ valid 0 c.dtop ∧ valid 0 c.dbot

theorem valid_walk (n : ℕ) (b : ℤ) (c : Col H) (vc : validCol c) (i : ℕ) :
    validCol (walk (ops b) n c i) := by
  induction i with
  | zero => exact vc
  | succ i hi =>
    obtain ⟨v1,v2,v3,v4⟩ := hi
    change valid 0 _ ∧ valid 0 _ ∧ valid 0 _ ∧ valid 0 _
    simp only [walk,ops]
    refine ⟨valid_plusScaled _ (valid_smul _ _ v1) _ _ _ ?_,v1,
      valid_plusScaled _ (valid_smul _ _ (valid_plusScaled _ v1 _ _ _ v3)) _ _ _ ?_,v3⟩ <;>
      apply valid_affine _ _ _ (Nat.zero_le _) <;> apply valid_affine _ _ _ (Nat.zero_le _) <;> assumption

theorem valid_allprod (b : ℤ) (n : ℕ) : valid 0 (allprod (ops b) n) := by
  induction n with
  | zero => trivial
  | succ n h => exact valid_affine _ _ _ (Nat.zero_le _) h

theorem valid_varsum (n : ℕ) : valid 0 (varsum n) := by
  induction n with
  | zero => trivial
  | succ n h => exact valid_plusScaled _ h _ _ _ ⟨Nat.zero_le _,trivial,trivial⟩

theorem valid_residual (n : ℕ) (b cp cq cyc : ℤ) : valid 0 (residual n b cp cq cyc) := by
  obtain ⟨v1,_,v3,_⟩ := valid_walk n b ⟨.c 1,.c 0,.c 0,.c 0⟩ ⟨trivial,trivial,trivial,trivial⟩ n
  obtain ⟨_,v2,_,v4⟩ := valid_walk n b ⟨.c 0,.c 1,.c 0,.c 0⟩ ⟨trivial,trivial,trivial,trivial⟩ n
  apply valid_plusScaled _ _ _ _ _ (valid_varsum _)
  exact valid_plusScaled _ (valid_smul _ _ (valid_plusScaled _ (valid_plusScaled _ v1 _ _ _ v2)
    _ _ _ (valid_smul _ _ (valid_allprod _ _)))) _ _ _ (valid_smul _ _ (valid_plusScaled _ v3 _ _ _ v4))

theorem first_mono (p : H) (vp : valid 0 p) (hc : p.rightBranch.nonneg = true)
    (x y : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (h0 : x 0 ≤ y 0) (hrest : ∀ i, 0 < i → x i = y i) :
    p.val x ≤ p.val y := by
  have hxy : ∀ i, x i ≤ y i := by
    intro i
    cases i with
    | zero => exact h0
    | succ i => exact le_of_eq (hrest _ (by omega))
  cases p with
  | c => exact le_rfl
  | node i l p h q =>
    by_cases hi : i = 0
    · subst i
      have low := valid_congr p vp.2.1 x y hrest
      have cc : nonnegAux h q = true := by simpa [rightBranch,nonneg,pos_smul] using hc
      have rhs := mul_le_mul h0 (val_monoAux hx hxy q h (good_of_nonneg _ _ cc))
        (val_nonnegAux hx q h cc) ((hx 0).trans h0)
      simpa only [val,low] using add_le_add (le_refl ((l:ℝ)*p.val y)) rhs
    have all := valid_congr (.node i l p h q) (show valid 1 (.node i l p h q) from
      ⟨by omega,vp.2⟩) x y hrest
    exact le_of_eq all

theorem first_step (n : ℕ) (b cp cq cyc : ℤ) (hn : 0 < n)
    (cert : (residual n b cp cq cyc).rightBranch.nonneg = true) (x y : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (h0 : x 0 ≤ y 0) (hrest : ∀ i, 0 < i → x i = y i) :
    expr (realOps (fun i => (b:ℝ)+x i)) n cp cq cyc + (y 0-x 0) ≤
      expr (realOps (fun i => (b:ℝ)+y i)) n cp cq cyc := by
  have m := first_mono _ (valid_residual n b cp cq cyc) cert x y hx h0 hrest
  simp only [residual,val_plusScaled,val_expr,val_varsum,Int.cast_neg,Int.cast_one,one_mul] at m
  have s : (∑ j ∈ Finset.range n, y j)-(∑ j ∈ Finset.range n, x j)=y 0-x 0 := by
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single 0]
    · intro j _ hj
      rw [hrest _ (Nat.pos_of_ne_zero hj),sub_self]
    · intro h
      exact (h (Finset.mem_range.mpr hn)).elim
  linarith

end PluckerCert.H

namespace PluckerCert.H
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good11rll : (residual 11 6 (-2) 1 (-2)).rightBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good11rlr : (residual 11 6 (-2) 1 (-2)).rightBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good11rl : (residual 11 6 (-2) 1 (-2)).rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good11rll good11rlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good11rrl : (residual 11 6 (-2) 1 (-2)).rightBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good11rrr : (residual 11 6 (-2) 1 (-2)).rightBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good11rr : (residual 11 6 (-2) 1 (-2)).rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good11rrl good11rrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good11r : (residual 11 6 (-2) 1 (-2)).rightBranch.nonneg = true := by exact pos_node_split _ good11rl good11rr

theorem first11 : (residual 11 6 (-2) 1 (-2)).rightBranch.nonneg = true := good11r

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rllll : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rlllr : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rlll : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good13rllll good13rlllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rllrl : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rllrr : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rllr : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good13rllrl good13rllrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rll : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good13rlll good13rllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rlrll : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rlrlr : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rlrl : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good13rlrll good13rlrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rlrrl : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rlrrr : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rlrr : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good13rlrrl good13rlrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rlr : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good13rlrl good13rlrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rl : (residual 13 7 3 (-2) 2).rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good13rll good13rlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrlll : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrllr : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrll : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good13rrlll good13rrllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrlrl : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrlrr : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrlr : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good13rrlrl good13rrlrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrl : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good13rrll good13rrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrrll : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrrlr : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrrl : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good13rrrll good13rrrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrrrl : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrrrr : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrrr : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good13rrrrl good13rrrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rrr : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good13rrrl good13rrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13rr : (residual 13 7 3 (-2) 2).rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good13rrl good13rrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good13r : (residual 13 7 3 (-2) 2).rightBranch.nonneg = true := by exact pos_node_split _ good13rl good13rr

theorem first13 : (residual 13 7 3 (-2) 2).rightBranch.nonneg = true := good13r

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllllll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlllllr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlllll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rllllll good15rlllllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllllrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllllrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllllr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rllllrl good15rllllrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rlllll good15rllllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlllrll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlllrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlllrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rlllrll good15rlllrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlllrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlllrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlllrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rlllrrl good15rlllrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlllr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rlllrl good15rlllrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rllll good15rlllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrlll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrllr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rllrlll good15rllrllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrlrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrlrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rllrlrl good15rllrlrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rllrll good15rllrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrrll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rllrrll good15rllrrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rllrrrl good15rllrrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rllrrl good15rllrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rllr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rllrl good15rllrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rlll good15rllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrllll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrlllr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrlll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rlrllll good15rlrlllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrllrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrllrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrllr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rlrllrl good15rlrllrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rlrlll good15rlrllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrlrll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrlrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrlrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rlrlrll good15rlrlrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrlrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrlrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrlrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rlrlrrl good15rlrlrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rlrlrl good15rlrlrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rlrll good15rlrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrlll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrllr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rlrrlll good15rlrrllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrlrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrlrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rlrrlrl good15rlrrlrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rlrrll good15rlrrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrrll : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rlrrrll good15rlrrrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rlrrrrl good15rlrrrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rlrrrl good15rlrrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlrr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rlrrl good15rlrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rlr : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rlrl good15rlrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rl : (residual 15 8 (-5) 4 (-2)).rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rll good15rlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlllll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrllllr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrllll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrlllll good15rrllllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlllrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlllrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlllr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrlllrl good15rrlllrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrllll good15rrlllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrllrll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrllrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrllrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrllrll good15rrllrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrllrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrllrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrllrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrllrrl good15rrllrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrllr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrllrl good15rrllrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrlll good15rrllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrlll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrllr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrlrlll good15rrlrllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrlrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrlrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrlrlrl good15rrlrlrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrlrll good15rrlrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrrll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrlrrll good15rrlrrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrlrrrl good15rrlrrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrlrrl good15rrlrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrlrl good15rrlrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrll good15rrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrllll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrlllr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrlll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrrllll good15rrrlllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrllrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrllrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrllr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrrllrl good15rrrllrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrrlll good15rrrllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrlrll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrlrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrlrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrrlrll good15rrrlrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrlrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrlrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrlrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrrlrrl good15rrrlrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrrlrl good15rrrlrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrrll good15rrrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrlll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrllr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrrrlll good15rrrrllr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrlrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrlrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrrrlrl good15rrrrlrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrrrll good15rrrrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrrll : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrrlr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by exact pos_node_split _ good15rrrrrll good15rrrrrlr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrrrl : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.leftBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrrrrrl good15rrrrrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrrrrl good15rrrrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrrrl good15rrrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rrr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrrl good15rrrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15rr : (residual 15 8 (-5) 4 (-2)).rightBranch.rightBranch.nonneg = true := by exact pos_node_split _ good15rrl good15rrr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem good15r : (residual 15 8 (-5) 4 (-2)).rightBranch.nonneg = true := by exact pos_node_split _ good15rl good15rr

theorem first15 : (residual 15 8 (-5) 4 (-2)).rightBranch.nonneg = true := good15r

end PluckerCert.H

namespace PluckerBridge
open OMA.S_mo_311964
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private def regpoly11 (s : ℝ) : ℝ := s ^ 5 + s ^ 4 - 4 * s ^ 3 - 3 * s ^ 2 + 3 * s + 1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem regroot11 : ∃ s : ℝ, 0 < s ∧ s * 6 ≤ 5 ∧ regpoly11 s = 0 := by
  have hcont : Continuous (fun s : ℝ => regpoly11 s) := by unfold regpoly11; fun_prop
  obtain ⟨s, hs, hf⟩ := (intermediate_value_Icc' (α := ℝ) (f := regpoly11)
    (show (4 / 5 : ℝ) ≤ (5 / 6 : ℝ) by norm_num) hcont.continuousOn)
    (show (0 : ℝ) ∈ Set.Icc (regpoly11 (5 / 6 : ℝ)) (regpoly11 (4 / 5 : ℝ)) by constructor <;> norm_num [regpoly11])
  exact ⟨s, by linarith [hs.1], by linarith [hs.2], hf⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairs11_1 : chordPairs 11 1 =
    {((0 : Fin 11), (1 : Fin 11)), ((0 : Fin 11), (10 : Fin 11)), ((1 : Fin 11), (2 : Fin 11)), ((2 : Fin 11), (3 : Fin 11)), ((3 : Fin 11), (4 : Fin 11)), ((4 : Fin 11), (5 : Fin 11)), ((5 : Fin 11), (6 : Fin 11)), ((6 : Fin 11), (7 : Fin 11)), ((7 : Fin 11), (8 : Fin 11)), ((8 : Fin 11), (9 : Fin 11)), ((9 : Fin 11), (10 : Fin 11))} := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairs11_5 : chordPairs 11 5 =
    {((0 : Fin 11), (5 : Fin 11)), ((0 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (6 : Fin 11)), ((1 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (7 : Fin 11)), ((2 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (8 : Fin 11)), ((3 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (9 : Fin 11)), ((4 : Fin 11), (10 : Fin 11)), ((5 : Fin 11), (10 : Fin 11))} := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
noncomputable def regA11 (s : ℝ) (i : Fin 2) (j : Fin 11) : ℝ :=
  if i = 0 then
    match j.val with
    | 0 => 1
    | 1 => -s ^ 2 + 1
    | 2 => s ^ 4 - 3 * s ^ 2 + 1
    | 3 => s ^ 3 - 2 * s
    | 4 => -s
    | 5 => 0
    | 6 => s
    | 7 => -s ^ 3 + 2 * s
    | 8 => -s ^ 4 + 3 * s ^ 2 - 1
    | 9 => s ^ 2 - 1
    | _ => -1
  else
    match j.val with
    | 0 => (0) / s
    | 1 => (s) / s
    | 2 => (-s ^ 3 + 2 * s) / s
    | 3 => (-s ^ 4 + 3 * s ^ 2 - 1) / s
    | 4 => (s ^ 2 - 1) / s
    | 5 => (-1) / s
    | 6 => (-1) / s
    | 7 => (s ^ 2 - 1) / s
    | 8 => (-s ^ 4 + 3 * s ^ 2 - 1) / s
    | 9 => (-s ^ 3 + 2 * s) / s
    | _ => (s) / s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem regvals11_1 (s : ℝ) (hs : 0 < s) (hf : regpoly11 s = 0)
    (p : Fin 11 × Fin 11) (hp : p ∈ chordPairs 11 1) :
    pluckerCoordinate (regA11 s) p = 1 := by
  unfold regpoly11 at hf
  rw [pairs11_1] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (1) * ((s) / s) - (-s ^ 2 + 1) * ((0) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (1) * ((s) / s) - (-1) * ((0) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (-s ^ 2 + 1) * ((-s ^ 3 + 2 * s) / s) - (s ^ 4 - 3 * s ^ 2 + 1) * ((s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (s ^ 4 - 3 * s ^ 2 + 1) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) - (s ^ 3 - 2 * s) * ((-s ^ 3 + 2 * s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    linear_combination (-s ^ 3 + s ^ 2 + 2 * s - 1) * hf
  · change (s ^ 3 - 2 * s) * ((s ^ 2 - 1) / s) - (-s) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (-s) * ((-1) / s) - (0) * ((s ^ 2 - 1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (0) * ((-1) / s) - (s) * ((-1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (s) * ((s ^ 2 - 1) / s) - (-s ^ 3 + 2 * s) * ((-1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (-s ^ 3 + 2 * s) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) - (-s ^ 4 + 3 * s ^ 2 - 1) * ((s ^ 2 - 1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    linear_combination (s ^ 2 - 1) * hf
  · change (-s ^ 4 + 3 * s ^ 2 - 1) * ((-s ^ 3 + 2 * s) / s) - (s ^ 2 - 1) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    linear_combination (s ^ 2 - 1) * hf
  · change (s ^ 2 - 1) * ((s) / s) - (-1) * ((-s ^ 3 + 2 * s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem regvals11_5 (s : ℝ) (hs : 0 < s) (hf : regpoly11 s = 0)
    (p : Fin 11 × Fin 11) (hp : p ∈ chordPairs 11 5) :
    pluckerCoordinate (regA11 s) p = (-1) / s := by
  unfold regpoly11 at hf
  rw [pairs11_5] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (1) * ((-1) / s) - (0) * ((0) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (1) * ((-1) / s) - (s) * ((0) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s ^ 2 + 1) * ((-1) / s) - (s) * ((s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s ^ 2 + 1) * ((s ^ 2 - 1) / s) - (-s ^ 3 + 2 * s) * ((s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (s ^ 4 - 3 * s ^ 2 + 1) * ((s ^ 2 - 1) / s) - (-s ^ 3 + 2 * s) * ((-s ^ 3 + 2 * s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (s ^ 4 - 3 * s ^ 2 + 1) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) - (-s ^ 4 + 3 * s ^ 2 - 1) * ((-s ^ 3 + 2 * s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    linear_combination (-s ^ 3 + 2 * s) * hf
  · change (s ^ 3 - 2 * s) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) - (-s ^ 4 + 3 * s ^ 2 - 1) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    linear_combination (-s ^ 3 + 2 * s) * hf
  · change (s ^ 3 - 2 * s) * ((-s ^ 3 + 2 * s) / s) - (s ^ 2 - 1) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s) * ((-s ^ 3 + 2 * s) / s) - (s ^ 2 - 1) * ((s ^ 2 - 1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s) * ((s) / s) - (-1) * ((s ^ 2 - 1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (0) * ((s) / s) - (-1) * ((-1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regbench11 : ∃ s : ℝ, 0 < s ∧ s * 6 ≤ 5 ∧
    nearNormalized (regA11 s) ∧ (∀ p ∈ chordPairs 11 5, pluckerCoordinate (regA11 s) p = (-1)/s) ∧
    IsGreatest (farValues 5 (regA11 s)) ((-1) / s) := by
  obtain ⟨s, hs, hb, hf⟩ := regroot11
  refine ⟨s, hs, hb, regvals11_1 s hs hf, regvals11_5 s hs hf, ?_, ?_⟩
  · exact ⟨((0 : Fin 11), (5 : Fin 11)), by decide, regvals11_5 s hs hf _ (by decide)⟩
  · rintro y ⟨p, hp, rfl⟩
    exact le_of_eq (regvals11_5 s hs hf p hp)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private def regpoly13 (s : ℝ) : ℝ := s ^ 6 - s ^ 5 - 5 * s ^ 4 + 4 * s ^ 3 + 6 * s ^ 2 - 3 * s - 1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem regroot13 : ∃ s : ℝ, 0 < s ∧ s * 7 ≤ 5 ∧ regpoly13 s = 0 := by
  have hcont : Continuous (fun s : ℝ => regpoly13 s) := by unfold regpoly13; fun_prop
  obtain ⟨s, hs, hf⟩ := (intermediate_value_Icc (α := ℝ) (f := regpoly13)
    (show (7 / 10 : ℝ) ≤ (5 / 7 : ℝ) by norm_num) hcont.continuousOn)
    (show (0 : ℝ) ∈ Set.Icc (regpoly13 (7 / 10 : ℝ)) (regpoly13 (5 / 7 : ℝ)) by constructor <;> norm_num [regpoly13])
  exact ⟨s, by linarith [hs.1], by linarith [hs.2], hf⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairs13_1 : chordPairs 13 1 =
    {((0 : Fin 13), (1 : Fin 13)), ((0 : Fin 13), (12 : Fin 13)), ((1 : Fin 13), (2 : Fin 13)), ((2 : Fin 13), (3 : Fin 13)), ((3 : Fin 13), (4 : Fin 13)), ((4 : Fin 13), (5 : Fin 13)), ((5 : Fin 13), (6 : Fin 13)), ((6 : Fin 13), (7 : Fin 13)), ((7 : Fin 13), (8 : Fin 13)), ((8 : Fin 13), (9 : Fin 13)), ((9 : Fin 13), (10 : Fin 13)), ((10 : Fin 13), (11 : Fin 13)), ((11 : Fin 13), (12 : Fin 13))} := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairs13_6 : chordPairs 13 6 =
    {((0 : Fin 13), (6 : Fin 13)), ((0 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (7 : Fin 13)), ((1 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (8 : Fin 13)), ((2 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (9 : Fin 13)), ((3 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (10 : Fin 13)), ((4 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (11 : Fin 13)), ((5 : Fin 13), (12 : Fin 13)), ((6 : Fin 13), (12 : Fin 13))} := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
noncomputable def regA13 (s : ℝ) (i : Fin 2) (j : Fin 13) : ℝ :=
  if i = 0 then
    match j.val with
    | 0 => 1
    | 1 => -s ^ 2 + 1
    | 2 => s ^ 4 - 3 * s ^ 2 + 1
    | 3 => -s ^ 5 + 4 * s ^ 3 - 3 * s
    | 4 => s ^ 3 - 2 * s
    | 5 => -s
    | 6 => 0
    | 7 => s
    | 8 => -s ^ 3 + 2 * s
    | 9 => s ^ 5 - 4 * s ^ 3 + 3 * s
    | 10 => -s ^ 4 + 3 * s ^ 2 - 1
    | 11 => s ^ 2 - 1
    | _ => -1
  else
    match j.val with
    | 0 => (0) / s
    | 1 => (s) / s
    | 2 => (-s ^ 3 + 2 * s) / s
    | 3 => (s ^ 5 - 4 * s ^ 3 + 3 * s) / s
    | 4 => (-s ^ 4 + 3 * s ^ 2 - 1) / s
    | 5 => (s ^ 2 - 1) / s
    | 6 => (-1) / s
    | 7 => (-1) / s
    | 8 => (s ^ 2 - 1) / s
    | 9 => (-s ^ 4 + 3 * s ^ 2 - 1) / s
    | 10 => (s ^ 5 - 4 * s ^ 3 + 3 * s) / s
    | 11 => (-s ^ 3 + 2 * s) / s
    | _ => (s) / s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem regvals13_1 (s : ℝ) (hs : 0 < s) (hf : regpoly13 s = 0)
    (p : Fin 13 × Fin 13) (hp : p ∈ chordPairs 13 1) :
    pluckerCoordinate (regA13 s) p = 1 := by
  unfold regpoly13 at hf
  rw [pairs13_1] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (1) * ((s) / s) - (-s ^ 2 + 1) * ((0) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (1) * ((s) / s) - (-1) * ((0) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (-s ^ 2 + 1) * ((-s ^ 3 + 2 * s) / s) - (s ^ 4 - 3 * s ^ 2 + 1) * ((s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (s ^ 4 - 3 * s ^ 2 + 1) * ((s ^ 5 - 4 * s ^ 3 + 3 * s) / s) - (-s ^ 5 + 4 * s ^ 3 - 3 * s) * ((-s ^ 3 + 2 * s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    linear_combination (s ^ 3 - 2 * s) * hf
  · change (-s ^ 5 + 4 * s ^ 3 - 3 * s) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) - (s ^ 3 - 2 * s) * ((s ^ 5 - 4 * s ^ 3 + 3 * s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    linear_combination (s ^ 3 - 2 * s) * hf
  · change (s ^ 3 - 2 * s) * ((s ^ 2 - 1) / s) - (-s) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (-s) * ((-1) / s) - (0) * ((s ^ 2 - 1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (0) * ((-1) / s) - (s) * ((-1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (s) * ((s ^ 2 - 1) / s) - (-s ^ 3 + 2 * s) * ((-1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (-s ^ 3 + 2 * s) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) - (s ^ 5 - 4 * s ^ 3 + 3 * s) * ((s ^ 2 - 1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (s ^ 5 - 4 * s ^ 3 + 3 * s) * ((s ^ 5 - 4 * s ^ 3 + 3 * s) / s) - (-s ^ 4 + 3 * s ^ 2 - 1) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    linear_combination (s ^ 4 + s ^ 3 - 3 * s ^ 2 - 2 * s + 1) * hf
  · change (-s ^ 4 + 3 * s ^ 2 - 1) * ((-s ^ 3 + 2 * s) / s) - (s ^ 2 - 1) * ((s ^ 5 - 4 * s ^ 3 + 3 * s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (s ^ 2 - 1) * ((s) / s) - (-1) * ((-s ^ 3 + 2 * s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem regvals13_6 (s : ℝ) (hs : 0 < s) (hf : regpoly13 s = 0)
    (p : Fin 13 × Fin 13) (hp : p ∈ chordPairs 13 6) :
    pluckerCoordinate (regA13 s) p = (-1) / s := by
  unfold regpoly13 at hf
  rw [pairs13_6] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (1) * ((-1) / s) - (0) * ((0) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (1) * ((-1) / s) - (s) * ((0) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s ^ 2 + 1) * ((-1) / s) - (s) * ((s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s ^ 2 + 1) * ((s ^ 2 - 1) / s) - (-s ^ 3 + 2 * s) * ((s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (s ^ 4 - 3 * s ^ 2 + 1) * ((s ^ 2 - 1) / s) - (-s ^ 3 + 2 * s) * ((-s ^ 3 + 2 * s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (s ^ 4 - 3 * s ^ 2 + 1) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) - (s ^ 5 - 4 * s ^ 3 + 3 * s) * ((-s ^ 3 + 2 * s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s ^ 5 + 4 * s ^ 3 - 3 * s) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) - (s ^ 5 - 4 * s ^ 3 + 3 * s) * ((s ^ 5 - 4 * s ^ 3 + 3 * s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    linear_combination (-s ^ 4 + 3 * s ^ 2 - 1) * hf
  · change (-s ^ 5 + 4 * s ^ 3 - 3 * s) * ((s ^ 5 - 4 * s ^ 3 + 3 * s) / s) - (-s ^ 4 + 3 * s ^ 2 - 1) * ((s ^ 5 - 4 * s ^ 3 + 3 * s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    linear_combination (-s ^ 4 + 3 * s ^ 2 - 1) * hf
  · change (s ^ 3 - 2 * s) * ((s ^ 5 - 4 * s ^ 3 + 3 * s) / s) - (-s ^ 4 + 3 * s ^ 2 - 1) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (s ^ 3 - 2 * s) * ((-s ^ 3 + 2 * s) / s) - (s ^ 2 - 1) * ((-s ^ 4 + 3 * s ^ 2 - 1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s) * ((-s ^ 3 + 2 * s) / s) - (s ^ 2 - 1) * ((s ^ 2 - 1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s) * ((s) / s) - (-1) * ((s ^ 2 - 1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (0) * ((s) / s) - (-1) * ((-1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regbench13 : ∃ s : ℝ, 0 < s ∧ s * 7 ≤ 5 ∧
    nearNormalized (regA13 s) ∧ (∀ p ∈ chordPairs 13 6, pluckerCoordinate (regA13 s) p = (-1)/s) ∧
    IsGreatest (farValues 6 (regA13 s)) ((-1) / s) := by
  obtain ⟨s, hs, hb, hf⟩ := regroot13
  refine ⟨s, hs, hb, regvals13_1 s hs hf, regvals13_6 s hs hf, ?_, ?_⟩
  · exact ⟨((0 : Fin 13), (6 : Fin 13)), by decide, regvals13_6 s hs hf _ (by decide)⟩
  · rintro y ⟨p, hp, rfl⟩
    exact le_of_eq (regvals13_6 s hs hf p hp)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private def regpoly15 (s : ℝ) : ℝ := s ^ 2 + s - 1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem regroot15 : ∃ s : ℝ, 0 < s ∧ s * 8 ≤ 5 ∧ regpoly15 s = 0 := by
  have hcont : Continuous (fun s : ℝ => regpoly15 s) := by unfold regpoly15; fun_prop
  obtain ⟨s, hs, hf⟩ := (intermediate_value_Icc (α := ℝ) (f := regpoly15)
    (show (3 / 5 : ℝ) ≤ (5 / 8 : ℝ) by norm_num) hcont.continuousOn)
    (show (0 : ℝ) ∈ Set.Icc (regpoly15 (3 / 5 : ℝ)) (regpoly15 (5 / 8 : ℝ)) by constructor <;> norm_num [regpoly15])
  exact ⟨s, by linarith [hs.1], by linarith [hs.2], hf⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairs15_1 : chordPairs 15 1 =
    {((0 : Fin 15), (1 : Fin 15)), ((0 : Fin 15), (14 : Fin 15)), ((1 : Fin 15), (2 : Fin 15)), ((2 : Fin 15), (3 : Fin 15)), ((3 : Fin 15), (4 : Fin 15)), ((4 : Fin 15), (5 : Fin 15)), ((5 : Fin 15), (6 : Fin 15)), ((6 : Fin 15), (7 : Fin 15)), ((7 : Fin 15), (8 : Fin 15)), ((8 : Fin 15), (9 : Fin 15)), ((9 : Fin 15), (10 : Fin 15)), ((10 : Fin 15), (11 : Fin 15)), ((11 : Fin 15), (12 : Fin 15)), ((12 : Fin 15), (13 : Fin 15)), ((13 : Fin 15), (14 : Fin 15))} := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pairs15_7 : chordPairs 15 7 =
    {((0 : Fin 15), (7 : Fin 15)), ((0 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (8 : Fin 15)), ((1 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (9 : Fin 15)), ((2 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (10 : Fin 15)), ((3 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (11 : Fin 15)), ((4 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (12 : Fin 15)), ((5 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (13 : Fin 15)), ((6 : Fin 15), (14 : Fin 15)), ((7 : Fin 15), (14 : Fin 15))} := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
noncomputable def regA15 (s : ℝ) (i : Fin 2) (j : Fin 15) : ℝ :=
  if i = 0 then
    match j.val with
    | 0 => 1
    | 1 => s
    | 2 => 0
    | 3 => -s
    | 4 => -1
    | 5 => -1
    | 6 => -s
    | 7 => 0
    | 8 => s
    | 9 => 1
    | 10 => 1
    | 11 => s
    | 12 => 0
    | 13 => -s
    | _ => -1
  else
    match j.val with
    | 0 => (0) / s
    | 1 => (s) / s
    | 2 => (1) / s
    | 3 => (1) / s
    | 4 => (s) / s
    | 5 => (0) / s
    | 6 => (-s) / s
    | 7 => (-1) / s
    | 8 => (-1) / s
    | 9 => (-s) / s
    | 10 => (0) / s
    | 11 => (s) / s
    | 12 => (1) / s
    | 13 => (1) / s
    | _ => (s) / s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem regvals15_1 (s : ℝ) (hs : 0 < s) (hf : regpoly15 s = 0)
    (p : Fin 15 × Fin 15) (hp : p ∈ chordPairs 15 1) :
    pluckerCoordinate (regA15 s) p = 1 := by
  unfold regpoly15 at hf
  rw [pairs15_1] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (1) * ((s) / s) - (s) * ((0) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (1) * ((s) / s) - (-1) * ((0) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (s) * ((1) / s) - (0) * ((s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (0) * ((1) / s) - (-s) * ((1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (-s) * ((s) / s) - (-1) * ((1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    linear_combination (-1) * hf
  · change (-1) * ((0) / s) - (-1) * ((s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (-1) * ((-s) / s) - (-s) * ((0) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (-s) * ((-1) / s) - (0) * ((-s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (0) * ((-1) / s) - (s) * ((-1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (s) * ((-s) / s) - (1) * ((-1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    linear_combination (-1) * hf
  · change (1) * ((0) / s) - (1) * ((-s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (1) * ((s) / s) - (s) * ((0) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (s) * ((1) / s) - (0) * ((s) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (0) * ((1) / s) - (-s) * ((1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    ring
  · change (-s) * ((s) / s) - (-1) * ((1) / s) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply (div_eq_iff hs.ne').2
    linear_combination (-1) * hf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem regvals15_7 (s : ℝ) (hs : 0 < s) (hf : regpoly15 s = 0)
    (p : Fin 15 × Fin 15) (hp : p ∈ chordPairs 15 7) :
    pluckerCoordinate (regA15 s) p = (-1) / s := by
  unfold regpoly15 at hf
  rw [pairs15_7] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (1) * ((-1) / s) - (0) * ((0) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (1) * ((-1) / s) - (s) * ((0) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (s) * ((-1) / s) - (s) * ((s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    linear_combination (-1) * hf
  · change (s) * ((-s) / s) - (1) * ((s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    linear_combination (-1) * hf
  · change (0) * ((-s) / s) - (1) * ((1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (0) * ((0) / s) - (1) * ((1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s) * ((0) / s) - (1) * ((1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s) * ((s) / s) - (s) * ((1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    linear_combination (-1) * hf
  · change (-1) * ((s) / s) - (s) * ((s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    linear_combination (-1) * hf
  · change (-1) * ((1) / s) - (0) * ((s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-1) * ((1) / s) - (0) * ((0) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-1) * ((1) / s) - (-s) * ((0) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring
  · change (-s) * ((1) / s) - (-s) * ((-s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    linear_combination (-1) * hf
  · change (-s) * ((s) / s) - (-1) * ((-s) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    linear_combination (-1) * hf
  · change (0) * ((s) / s) - (-1) * ((-1) / s) = (-1) / s
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    apply congrArg (fun y : ℝ => y / s)
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regbench15 : ∃ s : ℝ, 0 < s ∧ s * 8 ≤ 5 ∧
    nearNormalized (regA15 s) ∧ (∀ p ∈ chordPairs 15 7, pluckerCoordinate (regA15 s) p = (-1)/s) ∧
    IsGreatest (farValues 7 (regA15 s)) ((-1) / s) := by
  obtain ⟨s, hs, hb, hf⟩ := regroot15
  refine ⟨s, hs, hb, regvals15_1 s hs hf, regvals15_7 s hs hf, ?_, ?_⟩
  · exact ⟨((0 : Fin 15), (7 : Fin 15)), by decide, regvals15_7 s hs hf _ (by decide)⟩
  · rintro y ⟨p, hp, rfl⟩
    exact le_of_eq (regvals15_7 s hs hf p hp)

end PluckerBridge

namespace PluckerBridge
open PluckerCert

private def leftColumn (v : ℕ → ℝ) (n : ℕ) := walk (realOps v) n ⟨1,0,0,0⟩
private def rightColumn (v : ℕ → ℝ) (n : ℕ) := walk (realOps v) n ⟨0,1,0,0⟩

/- The derivative of the determinant of the transfer is zero at every step. -/
private theorem detDiff (v : ℕ → ℝ) (n i : ℕ) :
    let a := leftColumn v n i
    let b := rightColumn v n i
    a.dtop*b.bot + a.top*b.dbot - b.dtop*a.bot - b.top*a.dbot = 0 := by
  induction i with
  | zero => norm_num [leftColumn, rightColumn, walk, realOps]
  | succ i ih =>
    dsimp only [leftColumn, rightColumn, walk, realOps] at ih ⊢
    linear_combination (v ((i+n-1)%n) * v ((i+1)%n)) * ih

/- The two real transfer columns act on any solution of the same recurrence. -/
private theorem walkSol (v : ℕ → ℝ) (n : ℕ) (X : ℕ → ℝ)
    (hX : ∀ i < n, X (i+2) = 5 * X (i+1) - v ((i+n-1)%n) * (v ((i+1)%n) * X i))
    (i : ℕ) (hi : i ≤ n) :
    let a := leftColumn v n i
    let b := rightColumn v n i
    a.top * X 1 + b.top * X 0 = X (i+1) ∧ a.bot * X 1 + b.bot * X 0 = X i := by
  induction i with
  | zero => simp [leftColumn, rightColumn, walk, realOps]
  | succ i ih =>
    obtain ⟨ht, hb⟩ := ih (Nat.le_of_succ_le hi)
    change (5*(leftColumn v n i).top-v ((i+n-1)%n)*(v ((i+1)%n)*(leftColumn v n i).bot))*X 1 +
        (5*(rightColumn v n i).top-v ((i+n-1)%n)*(v ((i+1)%n)*(rightColumn v n i).bot))*X 0 = X (i+2) ∧
        (leftColumn v n i).top*X 1+(rightColumn v n i).top*X 0=X (i+1)
    refine ⟨?_,ht⟩
    rw [hX i (Nat.lt_of_succ_le hi)]
    linear_combination 5*ht - (v ((i+n-1)%n)*v ((i+1)%n))*hb

private theorem coeffZero {a b u w s t : ℝ} (hd : u*t-s*w ≠ 0)
    (h : a*u+b*w = 0) (k : a*s+b*t = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show a * (u*t-s*w) = 0 by linear_combination t*h-w*k)).resolve_right hd
  · apply (mul_eq_zero.mp (show b * (u*t-s*w) = 0 by linear_combination u*k-s*h)).resolve_right hd

/- Two independent solutions with the same scalar monodromy force the two trace identities. -/
theorem recurrenceExpr {v : ℕ → ℝ} {n : ℕ} (X Y : ℕ → ℝ) (s : ℝ)
    (hs : s ≠ 0) (hind : X 1 * Y 0 - Y 1 * X 0 ≠ 0)
    (hX : ∀ i < n, X (i+2) = 5 * X (i+1) - v ((i+n-1)%n) * (v ((i+1)%n) * X i))
    (hY : ∀ i < n, Y (i+2) = 5 * Y (i+1) - v ((i+n-1)%n) * (v ((i+1)%n) * Y i))
    (hX0 : X n = s * X 0) (hX1 : X (n+1) = s * X 1)
    (hY0 : Y n = s * Y 0) (hY1 : Y (n+1) = s * Y 1)
    (cp cq cyc : ℤ) (hc : 2*s + (cyc : ℝ)*allprod (realOps v) n = 0) :
    expr (realOps v) n cp cq cyc = 0 := by
  let a := leftColumn v n n
  let b := rightColumn v n n
  obtain ⟨ax, bx⟩ := walkSol v n X hX n le_rfl
  obtain ⟨ay, by'⟩ := walkSol v n Y hY n le_rfl
  change a.top * X 1 + b.top * X 0 = _ at ax
  change a.top * Y 1 + b.top * Y 0 = _ at ay
  change a.bot * X 1 + b.bot * X 0 = _ at bx
  change a.bot * Y 1 + b.bot * Y 0 = _ at by'
  rw [hX1] at ax
  rw [hY1] at ay
  rw [hX0] at bx
  rw [hY0] at by'
  obtain ⟨hat, hbt⟩ := coeffZero (a := a.top-s) (b := b.top) hind
    (by linear_combination ax) (by linear_combination ay)
  obtain ⟨hab, hbb⟩ := coeffZero (a := a.bot) (b := b.bot-s) hind
    (by linear_combination bx) (by linear_combination by')
  have hat' := sub_eq_zero.mp hat
  have hbb' := sub_eq_zero.mp hbb
  have hd := detDiff v n n
  change a.dtop*b.bot + a.top*b.dbot - b.dtop*a.bot - b.top*a.dbot = 0 at hd
  rw [hat', hbt, hab, hbb'] at hd
  have hq : a.dtop + b.dbot = 0 := by
    apply (mul_eq_zero.mp (show s*(a.dtop+b.dbot)=0 by linear_combination hd)).resolve_left hs
  have hv : expr (realOps v) n cp cq cyc = (cp : ℝ)*(a.top+b.bot+(cyc : ℝ)*allprod (realOps v) n) + (cq : ℝ)*(a.dtop+b.dbot) := by
    simp [expr,a,b,leftColumn,rightColumn,realOps]
  rw [hv]
  rw [hat',hbb',hq]
  linear_combination (cp : ℝ)*hc

end PluckerBridge

namespace PluckerBridge
open PluckerCert

def scaleFactor (v : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => v ((i+n-1)%n) * scaleFactor v n i

private theorem prefixPos (v : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hv : ∀ i < n, 0 < v i)
    (i : ℕ) : 0 < scaleFactor v n i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih => exact mul_pos (hv _ (Nat.mod_lt _ hn)) ih

private theorem plusPrev {n i : ℕ} (hn : 0 < n) : ((i+1+n-1)%n) = i%n := by
  rw [show i+1+n-1 = i+n by omega, Nat.add_mod_right]

private theorem scaleSol (v W : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hW : ∀ i < n, v i * W (i+2) = 5 * W (i+1) - v ((i+1)%n) * W i)
    (i : ℕ) (hi : i < n) :
    scaleFactor v n (i+2)*W (i+2) =
      5*(scaleFactor v n (i+1)*W (i+1)) - v ((i+n-1)%n)*(v ((i+1)%n)*(scaleFactor v n i*W i)) := by
  simp only [scaleFactor, plusPrev hn, Nat.mod_eq_of_lt hi]
  linear_combination (v ((i+n-1)%n)*scaleFactor v n i) * hW i hi

private theorem bracketRec (a b c d e f u w : ℝ)
    (h0 : 5*(a*d-c*b)=u) (h1 : 5*(c*f-e*d)=w) (h2 : a*f-e*b=1) :
    u*e = 5*c-w*a ∧ u*f = 5*d-w*b := by
  rw [← h0, ← h1]
  constructor
  · linear_combination 5*c*h2
  · linear_combination 5*d*h2

theorem twistedExpr (n : ℕ) (hn : 0 < n) (v x y : ℕ → ℝ) (sig : ℝ)
    (hs : sig ≠ 0) (hv : ∀ i < n, 0 < v i)
    (ha : ∀ i ≤ n, 5 * (x i * y (i+1) - x (i+1) * y i) = v (i % n))
    (h2 : ∀ i < n, x i * y (i+2) - x (i+2) * y i = 1)
    (hx0 : x n = sig*x 0) (hx1 : x (n+1) = sig*x 1)
    (hy0 : y n = sig*y 0) (hy1 : y (n+1) = sig*y 1)
    (hprod : scaleFactor v n n = allprod (realOps v) n)
    (cp cq cyc : ℤ) (hcyc : 2*sig+(cyc:ℝ)=0) :
    expr (realOps v) n cp cq cyc = 0 := by
  have hrec (i : ℕ) (hi : i < n) := bracketRec (x i) (y i) (x (i+1)) (y (i+1))
    (x (i+2)) (y (i+2)) (v i) (v ((i+1)%n))
    (by simpa only [Nat.mod_eq_of_lt hi] using ha i hi.le)
    (ha (i+1) hi) (h2 i hi)
  have hlast : ((n+n-1)%n) = ((0+n-1)%n) := by
    rw [show n+n-1 = (n-1)+n by omega, Nat.add_mod_right, Nat.zero_add]
  have hclose (w : ℕ → ℝ) (hw : w (n+1) = sig*w 1) :
      scaleFactor v n (n+1)*w (n+1) = (sig*scaleFactor v n n)*(scaleFactor v n 1*w 1) := by
    rw [scaleFactor, hlast, hw]
    change v ((0+n-1)%n)*scaleFactor v n n*(sig*w 1) = (sig*scaleFactor v n n)*(v ((0+n-1)%n)*1*w 1)
    ring
  apply recurrenceExpr (fun i => scaleFactor v n i*x i) (fun i => scaleFactor v n i*y i)
    (sig*scaleFactor v n n) (mul_ne_zero hs (prefixPos v n hn hv n).ne')
  · have h := ha 0 (Nat.zero_le _)
    simp only [Nat.zero_mod, Nat.zero_add] at h
    change scaleFactor v n 1*x 1*(1*y 0) - scaleFactor v n 1*y 1*(1*x 0) ≠ 0
    rw [show scaleFactor v n 1*x 1*(1*y 0)-scaleFactor v n 1*y 1*(1*x 0) =
      -(scaleFactor v n 1)*(x 0*y 1 - x 1*y 0) by ring]
    apply mul_ne_zero (neg_ne_zero.mpr (prefixPos v n hn hv 1).ne')
    intro hel
    rw [hel, mul_zero] at h
    exact (hv 0 hn).ne' h.symm
  · exact scaleSol v x n hn (fun j hj => (hrec j hj).1)
  · exact scaleSol v y n hn (fun j hj => (hrec j hj).2)
  · rw [hx0]; change scaleFactor v n n*(sig*x 0) = (sig*scaleFactor v n n)*(1*x 0); ring
  · exact hclose x hx1
  · rw [hy0]; change scaleFactor v n n*(sig*y 0) = (sig*scaleFactor v n n)*(1*y 0); ring
  · exact hclose y hy1
  · rw [hprod]; linear_combination (allprod (realOps v) n)*hcyc

end PluckerBridge

namespace PluckerBridge
open OMA.S_mo_311964 PluckerCert
def Rigidity (n : ℕ) (b cp cq cyc : ℤ) : Prop :=
  ∀ u v : ℕ → ℝ, (∀ i, (b : ℝ) ≤ u i) → (∀ i, u i ≤ v i) →
  expr (realOps u) n cp cq cyc = expr (realOps v) n cp cq cyc → ∀ i < n, u i = v i

private def pairOf11 (i : ℕ) : Fin 11 × Fin 11 :=
  match i with
  | 0 => ((0 : Fin 11), (5 : Fin 11))
  | 1 => ((5 : Fin 11), (10 : Fin 11))
  | 2 => ((4 : Fin 11), (10 : Fin 11))
  | 3 => ((4 : Fin 11), (9 : Fin 11))
  | 4 => ((3 : Fin 11), (9 : Fin 11))
  | 5 => ((3 : Fin 11), (8 : Fin 11))
  | 6 => ((2 : Fin 11), (8 : Fin 11))
  | 7 => ((2 : Fin 11), (7 : Fin 11))
  | 8 => ((1 : Fin 11), (7 : Fin 11))
  | 9 => ((1 : Fin 11), (6 : Fin 11))
  | _ => ((0 : Fin 11), (6 : Fin 11))
private theorem pairMem11 (i : ℕ) (hi : i < 11) : pairOf11 i ∈ chordPairs 11 5 := by
  interval_cases i <;> decide

private theorem covers11 (p : Fin 11 × Fin 11) (hp : p ∈ chordPairs 11 5) :
    ∃ i < 11, pairOf11 i = p := by
  rw [pairs11_5] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨10, by decide, rfl⟩
  · exact ⟨9, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨7, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩

private def w11 (A : Matrix (Fin 2) (Fin 11) ℝ) (z : Fin 2) (i : ℕ) : ℝ :=
  match i with
  | 0 => A z (0 : Fin 11)
  | 1 => -A z (5 : Fin 11)
  | 2 => A z (10 : Fin 11)
  | 3 => A z (4 : Fin 11)
  | 4 => -A z (9 : Fin 11)
  | 5 => -A z (3 : Fin 11)
  | 6 => A z (8 : Fin 11)
  | 7 => A z (2 : Fin 11)
  | 8 => -A z (7 : Fin 11)
  | 9 => -A z (1 : Fin 11)
  | 10 => A z (6 : Fin 11)
  | 11 => A z (0 : Fin 11)
  | _ => -A z (5 : Fin 11)

private def v11 (A : Matrix (Fin 2) (Fin 11) ℝ) (i : ℕ) : ℝ := -5 * pluckerCoordinate A (pairOf11 (i % 11))
private theorem baseExpr11 (A : Matrix (Fin 2) (Fin 11) ℝ) (hA : nearNormalized A)
    (hv : ∀ i < 11, 0 < v11 A i) : expr (realOps (v11 A)) 11 (-2) (1) (-2) = 0 := by
  apply twistedExpr 11 (by decide) (v11 A) (w11 A 0) (w11 A 1) (1) (by norm_num) hv
  · intro i hi
    interval_cases i <;>
      norm_num [w11, v11, pairOf11, pluckerCoordinate] <;> ring
  · intro i hi
    interval_cases i
    · have h := hA ((0 : Fin 11), (10 : Fin 11)) (by decide)
      change (A 0 (0 : Fin 11))*(A 1 (10 : Fin 11)) - (A 0 (10 : Fin 11))*(A 1 (0 : Fin 11)) = 1 at h
      change (A 0 (0 : Fin 11))*(A 1 (10 : Fin 11)) - (A 0 (10 : Fin 11))*(A 1 (0 : Fin 11)) = 1
      linear_combination h
    · have h := hA ((4 : Fin 11), (5 : Fin 11)) (by decide)
      change (A 0 (4 : Fin 11))*(A 1 (5 : Fin 11)) - (A 0 (5 : Fin 11))*(A 1 (4 : Fin 11)) = 1 at h
      change (-(A 0 (5 : Fin 11)))*(A 1 (4 : Fin 11)) - (A 0 (4 : Fin 11))*(-(A 1 (5 : Fin 11))) = 1
      linear_combination h
    · have h := hA ((9 : Fin 11), (10 : Fin 11)) (by decide)
      change (A 0 (9 : Fin 11))*(A 1 (10 : Fin 11)) - (A 0 (10 : Fin 11))*(A 1 (9 : Fin 11)) = 1 at h
      change (A 0 (10 : Fin 11))*(-(A 1 (9 : Fin 11))) - (-(A 0 (9 : Fin 11)))*(A 1 (10 : Fin 11)) = 1
      linear_combination h
    · have h := hA ((3 : Fin 11), (4 : Fin 11)) (by decide)
      change (A 0 (3 : Fin 11))*(A 1 (4 : Fin 11)) - (A 0 (4 : Fin 11))*(A 1 (3 : Fin 11)) = 1 at h
      change (A 0 (4 : Fin 11))*(-(A 1 (3 : Fin 11))) - (-(A 0 (3 : Fin 11)))*(A 1 (4 : Fin 11)) = 1
      linear_combination h
    · have h := hA ((8 : Fin 11), (9 : Fin 11)) (by decide)
      change (A 0 (8 : Fin 11))*(A 1 (9 : Fin 11)) - (A 0 (9 : Fin 11))*(A 1 (8 : Fin 11)) = 1 at h
      change (-(A 0 (9 : Fin 11)))*(A 1 (8 : Fin 11)) - (A 0 (8 : Fin 11))*(-(A 1 (9 : Fin 11))) = 1
      linear_combination h
    · have h := hA ((2 : Fin 11), (3 : Fin 11)) (by decide)
      change (A 0 (2 : Fin 11))*(A 1 (3 : Fin 11)) - (A 0 (3 : Fin 11))*(A 1 (2 : Fin 11)) = 1 at h
      change (-(A 0 (3 : Fin 11)))*(A 1 (2 : Fin 11)) - (A 0 (2 : Fin 11))*(-(A 1 (3 : Fin 11))) = 1
      linear_combination h
    · have h := hA ((7 : Fin 11), (8 : Fin 11)) (by decide)
      change (A 0 (7 : Fin 11))*(A 1 (8 : Fin 11)) - (A 0 (8 : Fin 11))*(A 1 (7 : Fin 11)) = 1 at h
      change (A 0 (8 : Fin 11))*(-(A 1 (7 : Fin 11))) - (-(A 0 (7 : Fin 11)))*(A 1 (8 : Fin 11)) = 1
      linear_combination h
    · have h := hA ((1 : Fin 11), (2 : Fin 11)) (by decide)
      change (A 0 (1 : Fin 11))*(A 1 (2 : Fin 11)) - (A 0 (2 : Fin 11))*(A 1 (1 : Fin 11)) = 1 at h
      change (A 0 (2 : Fin 11))*(-(A 1 (1 : Fin 11))) - (-(A 0 (1 : Fin 11)))*(A 1 (2 : Fin 11)) = 1
      linear_combination h
    · have h := hA ((6 : Fin 11), (7 : Fin 11)) (by decide)
      change (A 0 (6 : Fin 11))*(A 1 (7 : Fin 11)) - (A 0 (7 : Fin 11))*(A 1 (6 : Fin 11)) = 1 at h
      change (-(A 0 (7 : Fin 11)))*(A 1 (6 : Fin 11)) - (A 0 (6 : Fin 11))*(-(A 1 (7 : Fin 11))) = 1
      linear_combination h
    · have h := hA ((0 : Fin 11), (1 : Fin 11)) (by decide)
      change (A 0 (0 : Fin 11))*(A 1 (1 : Fin 11)) - (A 0 (1 : Fin 11))*(A 1 (0 : Fin 11)) = 1 at h
      change (-(A 0 (1 : Fin 11)))*(A 1 (0 : Fin 11)) - (A 0 (0 : Fin 11))*(-(A 1 (1 : Fin 11))) = 1
      linear_combination h
    · have h := hA ((5 : Fin 11), (6 : Fin 11)) (by decide)
      change (A 0 (5 : Fin 11))*(A 1 (6 : Fin 11)) - (A 0 (6 : Fin 11))*(A 1 (5 : Fin 11)) = 1 at h
      change (A 0 (6 : Fin 11))*(-(A 1 (5 : Fin 11))) - (-(A 0 (5 : Fin 11)))*(A 1 (6 : Fin 11)) = 1
      linear_combination h
  · norm_num [w11]
  · norm_num [w11]
  · norm_num [w11]
  · norm_num [w11]
  · norm_num [scaleFactor, allprod, realOps] <;> ring
  · norm_num

theorem middle11 (rigidity : Rigidity 11 6 (-2) (1) (-2)) (A : Matrix (Fin 2) (Fin 11) ℝ) (hA : minimizesFarMaximum 5 A) :
    ∃ δ : ℝ, ∀ p : Fin 11 × Fin 11, p ∈ chordPairs 11 5 → pluckerCoordinate A p = δ := by
  obtain ⟨s,hs,hcut,hnB,huniform,hgB⟩ := regbench11
  let B := regA11 s
  obtain ⟨hnA,e,hgA,hm⟩ := hA
  have he := hm B hnB _ hgB
  have hu (i : ℕ) : v11 B i = 5 / s := by
    have hy : pluckerCoordinate B (pairOf11 (i % 11)) = (-1) / s := by
      exact huniform _ (pairMem11 _ (Nat.mod_lt _ (by decide)))
    change -5 * pluckerCoordinate B (pairOf11 (i % 11)) = _
    rw [hy]; ring
  have hcomp (i : ℕ) : v11 B i ≤ v11 A i := by
    have h := hgA.2 (show pluckerCoordinate A (pairOf11 (i % 11)) ∈ farValues 5 A from
        ⟨_, pairMem11 _ (Nat.mod_lt _ (by decide)), rfl⟩)
    rw [hu i]; change 5 / s ≤ -5 * pluckerCoordinate A (pairOf11 (i % 11))
    simp only [div_eq_mul_inv] at he ⊢; linarith only [h,he]
  have hlow (i : ℕ) : (6 : ℝ) ≤ v11 B i := by
    rw [hu i]; apply (le_div_iff₀ hs).2; linarith only [hcut]
  have hpos (i : ℕ) (hi : i < 11) : 0 < v11 B i := lt_of_lt_of_le (by norm_num) (hlow i)
  have fA := baseExpr11 A hnA (fun i hi => lt_of_lt_of_le (hpos i hi) (hcomp i))
  have fB := baseExpr11 B hnB hpos
  have same := rigidity (v11 B) (v11 A) hlow hcomp (fB.trans fA.symm)
  refine ⟨(-1)/s, ?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := covers11 p hp
  have hsame := same i hi
  have hh : v11 A i = 5/s := by linarith only [hsame,hu i]
  change -5 * pluckerCoordinate A (pairOf11 (i % 11)) = 5/s at hh
  rw [Nat.mod_eq_of_lt hi] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]
private def pairOf13 (i : ℕ) : Fin 13 × Fin 13 :=
  match i with
  | 0 => ((0 : Fin 13), (6 : Fin 13))
  | 1 => ((6 : Fin 13), (12 : Fin 13))
  | 2 => ((5 : Fin 13), (12 : Fin 13))
  | 3 => ((5 : Fin 13), (11 : Fin 13))
  | 4 => ((4 : Fin 13), (11 : Fin 13))
  | 5 => ((4 : Fin 13), (10 : Fin 13))
  | 6 => ((3 : Fin 13), (10 : Fin 13))
  | 7 => ((3 : Fin 13), (9 : Fin 13))
  | 8 => ((2 : Fin 13), (9 : Fin 13))
  | 9 => ((2 : Fin 13), (8 : Fin 13))
  | 10 => ((1 : Fin 13), (8 : Fin 13))
  | 11 => ((1 : Fin 13), (7 : Fin 13))
  | _ => ((0 : Fin 13), (7 : Fin 13))
private theorem pairMem13 (i : ℕ) (hi : i < 13) : pairOf13 i ∈ chordPairs 13 6 := by
  interval_cases i <;> decide

private theorem covers13 (p : Fin 13 × Fin 13) (hp : p ∈ chordPairs 13 6) :
    ∃ i < 13, pairOf13 i = p := by
  rw [pairs13_6] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨12, by decide, rfl⟩
  · exact ⟨11, by decide, rfl⟩
  · exact ⟨10, by decide, rfl⟩
  · exact ⟨9, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨7, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩

private def w13 (A : Matrix (Fin 2) (Fin 13) ℝ) (z : Fin 2) (i : ℕ) : ℝ :=
  match i with
  | 0 => A z (0 : Fin 13)
  | 1 => -A z (6 : Fin 13)
  | 2 => A z (12 : Fin 13)
  | 3 => A z (5 : Fin 13)
  | 4 => -A z (11 : Fin 13)
  | 5 => -A z (4 : Fin 13)
  | 6 => A z (10 : Fin 13)
  | 7 => A z (3 : Fin 13)
  | 8 => -A z (9 : Fin 13)
  | 9 => -A z (2 : Fin 13)
  | 10 => A z (8 : Fin 13)
  | 11 => A z (1 : Fin 13)
  | 12 => -A z (7 : Fin 13)
  | 13 => -A z (0 : Fin 13)
  | _ => A z (6 : Fin 13)

private def v13 (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) : ℝ := -5 * pluckerCoordinate A (pairOf13 (i % 13))
private theorem baseExpr13 (A : Matrix (Fin 2) (Fin 13) ℝ) (hA : nearNormalized A)
    (hv : ∀ i < 13, 0 < v13 A i) : expr (realOps (v13 A)) 13 (3) (-2) (2) = 0 := by
  apply twistedExpr 13 (by decide) (v13 A) (w13 A 0) (w13 A 1) (-1) (by norm_num) hv
  · intro i hi
    interval_cases i <;>
      norm_num [w13, v13, pairOf13, pluckerCoordinate] <;> ring
  · intro i hi
    interval_cases i
    · have h := hA ((0 : Fin 13), (12 : Fin 13)) (by decide)
      change (A 0 (0 : Fin 13))*(A 1 (12 : Fin 13)) - (A 0 (12 : Fin 13))*(A 1 (0 : Fin 13)) = 1 at h
      change (A 0 (0 : Fin 13))*(A 1 (12 : Fin 13)) - (A 0 (12 : Fin 13))*(A 1 (0 : Fin 13)) = 1
      linear_combination h
    · have h := hA ((5 : Fin 13), (6 : Fin 13)) (by decide)
      change (A 0 (5 : Fin 13))*(A 1 (6 : Fin 13)) - (A 0 (6 : Fin 13))*(A 1 (5 : Fin 13)) = 1 at h
      change (-(A 0 (6 : Fin 13)))*(A 1 (5 : Fin 13)) - (A 0 (5 : Fin 13))*(-(A 1 (6 : Fin 13))) = 1
      linear_combination h
    · have h := hA ((11 : Fin 13), (12 : Fin 13)) (by decide)
      change (A 0 (11 : Fin 13))*(A 1 (12 : Fin 13)) - (A 0 (12 : Fin 13))*(A 1 (11 : Fin 13)) = 1 at h
      change (A 0 (12 : Fin 13))*(-(A 1 (11 : Fin 13))) - (-(A 0 (11 : Fin 13)))*(A 1 (12 : Fin 13)) = 1
      linear_combination h
    · have h := hA ((4 : Fin 13), (5 : Fin 13)) (by decide)
      change (A 0 (4 : Fin 13))*(A 1 (5 : Fin 13)) - (A 0 (5 : Fin 13))*(A 1 (4 : Fin 13)) = 1 at h
      change (A 0 (5 : Fin 13))*(-(A 1 (4 : Fin 13))) - (-(A 0 (4 : Fin 13)))*(A 1 (5 : Fin 13)) = 1
      linear_combination h
    · have h := hA ((10 : Fin 13), (11 : Fin 13)) (by decide)
      change (A 0 (10 : Fin 13))*(A 1 (11 : Fin 13)) - (A 0 (11 : Fin 13))*(A 1 (10 : Fin 13)) = 1 at h
      change (-(A 0 (11 : Fin 13)))*(A 1 (10 : Fin 13)) - (A 0 (10 : Fin 13))*(-(A 1 (11 : Fin 13))) = 1
      linear_combination h
    · have h := hA ((3 : Fin 13), (4 : Fin 13)) (by decide)
      change (A 0 (3 : Fin 13))*(A 1 (4 : Fin 13)) - (A 0 (4 : Fin 13))*(A 1 (3 : Fin 13)) = 1 at h
      change (-(A 0 (4 : Fin 13)))*(A 1 (3 : Fin 13)) - (A 0 (3 : Fin 13))*(-(A 1 (4 : Fin 13))) = 1
      linear_combination h
    · have h := hA ((9 : Fin 13), (10 : Fin 13)) (by decide)
      change (A 0 (9 : Fin 13))*(A 1 (10 : Fin 13)) - (A 0 (10 : Fin 13))*(A 1 (9 : Fin 13)) = 1 at h
      change (A 0 (10 : Fin 13))*(-(A 1 (9 : Fin 13))) - (-(A 0 (9 : Fin 13)))*(A 1 (10 : Fin 13)) = 1
      linear_combination h
    · have h := hA ((2 : Fin 13), (3 : Fin 13)) (by decide)
      change (A 0 (2 : Fin 13))*(A 1 (3 : Fin 13)) - (A 0 (3 : Fin 13))*(A 1 (2 : Fin 13)) = 1 at h
      change (A 0 (3 : Fin 13))*(-(A 1 (2 : Fin 13))) - (-(A 0 (2 : Fin 13)))*(A 1 (3 : Fin 13)) = 1
      linear_combination h
    · have h := hA ((8 : Fin 13), (9 : Fin 13)) (by decide)
      change (A 0 (8 : Fin 13))*(A 1 (9 : Fin 13)) - (A 0 (9 : Fin 13))*(A 1 (8 : Fin 13)) = 1 at h
      change (-(A 0 (9 : Fin 13)))*(A 1 (8 : Fin 13)) - (A 0 (8 : Fin 13))*(-(A 1 (9 : Fin 13))) = 1
      linear_combination h
    · have h := hA ((1 : Fin 13), (2 : Fin 13)) (by decide)
      change (A 0 (1 : Fin 13))*(A 1 (2 : Fin 13)) - (A 0 (2 : Fin 13))*(A 1 (1 : Fin 13)) = 1 at h
      change (-(A 0 (2 : Fin 13)))*(A 1 (1 : Fin 13)) - (A 0 (1 : Fin 13))*(-(A 1 (2 : Fin 13))) = 1
      linear_combination h
    · have h := hA ((7 : Fin 13), (8 : Fin 13)) (by decide)
      change (A 0 (7 : Fin 13))*(A 1 (8 : Fin 13)) - (A 0 (8 : Fin 13))*(A 1 (7 : Fin 13)) = 1 at h
      change (A 0 (8 : Fin 13))*(-(A 1 (7 : Fin 13))) - (-(A 0 (7 : Fin 13)))*(A 1 (8 : Fin 13)) = 1
      linear_combination h
    · have h := hA ((0 : Fin 13), (1 : Fin 13)) (by decide)
      change (A 0 (0 : Fin 13))*(A 1 (1 : Fin 13)) - (A 0 (1 : Fin 13))*(A 1 (0 : Fin 13)) = 1 at h
      change (A 0 (1 : Fin 13))*(-(A 1 (0 : Fin 13))) - (-(A 0 (0 : Fin 13)))*(A 1 (1 : Fin 13)) = 1
      linear_combination h
    · have h := hA ((6 : Fin 13), (7 : Fin 13)) (by decide)
      change (A 0 (6 : Fin 13))*(A 1 (7 : Fin 13)) - (A 0 (7 : Fin 13))*(A 1 (6 : Fin 13)) = 1 at h
      change (-(A 0 (7 : Fin 13)))*(A 1 (6 : Fin 13)) - (A 0 (6 : Fin 13))*(-(A 1 (7 : Fin 13))) = 1
      linear_combination h
  · norm_num [w13]
  · norm_num [w13]
  · norm_num [w13]
  · norm_num [w13]
  · norm_num [scaleFactor, allprod, realOps] <;> ring
  · norm_num

theorem middle13 (rigidity : Rigidity 13 7 (3) (-2) (2)) (A : Matrix (Fin 2) (Fin 13) ℝ) (hA : minimizesFarMaximum 6 A) :
    ∃ δ : ℝ, ∀ p : Fin 13 × Fin 13, p ∈ chordPairs 13 6 → pluckerCoordinate A p = δ := by
  obtain ⟨s,hs,hcut,hnB,huniform,hgB⟩ := regbench13
  let B := regA13 s
  obtain ⟨hnA,e,hgA,hm⟩ := hA
  have he := hm B hnB _ hgB
  have hu (i : ℕ) : v13 B i = 5 / s := by
    have hy : pluckerCoordinate B (pairOf13 (i % 13)) = (-1) / s := by
      exact huniform _ (pairMem13 _ (Nat.mod_lt _ (by decide)))
    change -5 * pluckerCoordinate B (pairOf13 (i % 13)) = _
    rw [hy]; ring
  have hcomp (i : ℕ) : v13 B i ≤ v13 A i := by
    have h := hgA.2 (show pluckerCoordinate A (pairOf13 (i % 13)) ∈ farValues 6 A from
        ⟨_, pairMem13 _ (Nat.mod_lt _ (by decide)), rfl⟩)
    rw [hu i]; change 5 / s ≤ -5 * pluckerCoordinate A (pairOf13 (i % 13))
    simp only [div_eq_mul_inv] at he ⊢; linarith only [h,he]
  have hlow (i : ℕ) : (7 : ℝ) ≤ v13 B i := by
    rw [hu i]; apply (le_div_iff₀ hs).2; linarith only [hcut]
  have hpos (i : ℕ) (hi : i < 13) : 0 < v13 B i := lt_of_lt_of_le (by norm_num) (hlow i)
  have fA := baseExpr13 A hnA (fun i hi => lt_of_lt_of_le (hpos i hi) (hcomp i))
  have fB := baseExpr13 B hnB hpos
  have same := rigidity (v13 B) (v13 A) hlow hcomp (fB.trans fA.symm)
  refine ⟨(-1)/s, ?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := covers13 p hp
  have hsame := same i hi
  have hh : v13 A i = 5/s := by linarith only [hsame,hu i]
  change -5 * pluckerCoordinate A (pairOf13 (i % 13)) = 5/s at hh
  rw [Nat.mod_eq_of_lt hi] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]
private def pairOf15 (i : ℕ) : Fin 15 × Fin 15 :=
  match i with
  | 0 => ((0 : Fin 15), (7 : Fin 15))
  | 1 => ((7 : Fin 15), (14 : Fin 15))
  | 2 => ((6 : Fin 15), (14 : Fin 15))
  | 3 => ((6 : Fin 15), (13 : Fin 15))
  | 4 => ((5 : Fin 15), (13 : Fin 15))
  | 5 => ((5 : Fin 15), (12 : Fin 15))
  | 6 => ((4 : Fin 15), (12 : Fin 15))
  | 7 => ((4 : Fin 15), (11 : Fin 15))
  | 8 => ((3 : Fin 15), (11 : Fin 15))
  | 9 => ((3 : Fin 15), (10 : Fin 15))
  | 10 => ((2 : Fin 15), (10 : Fin 15))
  | 11 => ((2 : Fin 15), (9 : Fin 15))
  | 12 => ((1 : Fin 15), (9 : Fin 15))
  | 13 => ((1 : Fin 15), (8 : Fin 15))
  | _ => ((0 : Fin 15), (8 : Fin 15))
private theorem pairMem15 (i : ℕ) (hi : i < 15) : pairOf15 i ∈ chordPairs 15 7 := by
  interval_cases i <;> decide

private theorem covers15 (p : Fin 15 × Fin 15) (hp : p ∈ chordPairs 15 7) :
    ∃ i < 15, pairOf15 i = p := by
  rw [pairs15_7] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨14, by decide, rfl⟩
  · exact ⟨13, by decide, rfl⟩
  · exact ⟨12, by decide, rfl⟩
  · exact ⟨11, by decide, rfl⟩
  · exact ⟨10, by decide, rfl⟩
  · exact ⟨9, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨7, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩

private def w15 (A : Matrix (Fin 2) (Fin 15) ℝ) (z : Fin 2) (i : ℕ) : ℝ :=
  match i with
  | 0 => A z (0 : Fin 15)
  | 1 => -A z (7 : Fin 15)
  | 2 => A z (14 : Fin 15)
  | 3 => A z (6 : Fin 15)
  | 4 => -A z (13 : Fin 15)
  | 5 => -A z (5 : Fin 15)
  | 6 => A z (12 : Fin 15)
  | 7 => A z (4 : Fin 15)
  | 8 => -A z (11 : Fin 15)
  | 9 => -A z (3 : Fin 15)
  | 10 => A z (10 : Fin 15)
  | 11 => A z (2 : Fin 15)
  | 12 => -A z (9 : Fin 15)
  | 13 => -A z (1 : Fin 15)
  | 14 => A z (8 : Fin 15)
  | 15 => A z (0 : Fin 15)
  | _ => -A z (7 : Fin 15)

private def v15 (A : Matrix (Fin 2) (Fin 15) ℝ) (i : ℕ) : ℝ := -5 * pluckerCoordinate A (pairOf15 (i % 15))
private theorem baseExpr15 (A : Matrix (Fin 2) (Fin 15) ℝ) (hA : nearNormalized A)
    (hv : ∀ i < 15, 0 < v15 A i) : expr (realOps (v15 A)) 15 (-5) (4) (-2) = 0 := by
  apply twistedExpr 15 (by decide) (v15 A) (w15 A 0) (w15 A 1) (1) (by norm_num) hv
  · intro i hi
    interval_cases i <;>
      norm_num [w15, v15, pairOf15, pluckerCoordinate] <;> ring
  · intro i hi
    interval_cases i
    · have h := hA ((0 : Fin 15), (14 : Fin 15)) (by decide)
      change (A 0 (0 : Fin 15))*(A 1 (14 : Fin 15)) - (A 0 (14 : Fin 15))*(A 1 (0 : Fin 15)) = 1 at h
      change (A 0 (0 : Fin 15))*(A 1 (14 : Fin 15)) - (A 0 (14 : Fin 15))*(A 1 (0 : Fin 15)) = 1
      linear_combination h
    · have h := hA ((6 : Fin 15), (7 : Fin 15)) (by decide)
      change (A 0 (6 : Fin 15))*(A 1 (7 : Fin 15)) - (A 0 (7 : Fin 15))*(A 1 (6 : Fin 15)) = 1 at h
      change (-(A 0 (7 : Fin 15)))*(A 1 (6 : Fin 15)) - (A 0 (6 : Fin 15))*(-(A 1 (7 : Fin 15))) = 1
      linear_combination h
    · have h := hA ((13 : Fin 15), (14 : Fin 15)) (by decide)
      change (A 0 (13 : Fin 15))*(A 1 (14 : Fin 15)) - (A 0 (14 : Fin 15))*(A 1 (13 : Fin 15)) = 1 at h
      change (A 0 (14 : Fin 15))*(-(A 1 (13 : Fin 15))) - (-(A 0 (13 : Fin 15)))*(A 1 (14 : Fin 15)) = 1
      linear_combination h
    · have h := hA ((5 : Fin 15), (6 : Fin 15)) (by decide)
      change (A 0 (5 : Fin 15))*(A 1 (6 : Fin 15)) - (A 0 (6 : Fin 15))*(A 1 (5 : Fin 15)) = 1 at h
      change (A 0 (6 : Fin 15))*(-(A 1 (5 : Fin 15))) - (-(A 0 (5 : Fin 15)))*(A 1 (6 : Fin 15)) = 1
      linear_combination h
    · have h := hA ((12 : Fin 15), (13 : Fin 15)) (by decide)
      change (A 0 (12 : Fin 15))*(A 1 (13 : Fin 15)) - (A 0 (13 : Fin 15))*(A 1 (12 : Fin 15)) = 1 at h
      change (-(A 0 (13 : Fin 15)))*(A 1 (12 : Fin 15)) - (A 0 (12 : Fin 15))*(-(A 1 (13 : Fin 15))) = 1
      linear_combination h
    · have h := hA ((4 : Fin 15), (5 : Fin 15)) (by decide)
      change (A 0 (4 : Fin 15))*(A 1 (5 : Fin 15)) - (A 0 (5 : Fin 15))*(A 1 (4 : Fin 15)) = 1 at h
      change (-(A 0 (5 : Fin 15)))*(A 1 (4 : Fin 15)) - (A 0 (4 : Fin 15))*(-(A 1 (5 : Fin 15))) = 1
      linear_combination h
    · have h := hA ((11 : Fin 15), (12 : Fin 15)) (by decide)
      change (A 0 (11 : Fin 15))*(A 1 (12 : Fin 15)) - (A 0 (12 : Fin 15))*(A 1 (11 : Fin 15)) = 1 at h
      change (A 0 (12 : Fin 15))*(-(A 1 (11 : Fin 15))) - (-(A 0 (11 : Fin 15)))*(A 1 (12 : Fin 15)) = 1
      linear_combination h
    · have h := hA ((3 : Fin 15), (4 : Fin 15)) (by decide)
      change (A 0 (3 : Fin 15))*(A 1 (4 : Fin 15)) - (A 0 (4 : Fin 15))*(A 1 (3 : Fin 15)) = 1 at h
      change (A 0 (4 : Fin 15))*(-(A 1 (3 : Fin 15))) - (-(A 0 (3 : Fin 15)))*(A 1 (4 : Fin 15)) = 1
      linear_combination h
    · have h := hA ((10 : Fin 15), (11 : Fin 15)) (by decide)
      change (A 0 (10 : Fin 15))*(A 1 (11 : Fin 15)) - (A 0 (11 : Fin 15))*(A 1 (10 : Fin 15)) = 1 at h
      change (-(A 0 (11 : Fin 15)))*(A 1 (10 : Fin 15)) - (A 0 (10 : Fin 15))*(-(A 1 (11 : Fin 15))) = 1
      linear_combination h
    · have h := hA ((2 : Fin 15), (3 : Fin 15)) (by decide)
      change (A 0 (2 : Fin 15))*(A 1 (3 : Fin 15)) - (A 0 (3 : Fin 15))*(A 1 (2 : Fin 15)) = 1 at h
      change (-(A 0 (3 : Fin 15)))*(A 1 (2 : Fin 15)) - (A 0 (2 : Fin 15))*(-(A 1 (3 : Fin 15))) = 1
      linear_combination h
    · have h := hA ((9 : Fin 15), (10 : Fin 15)) (by decide)
      change (A 0 (9 : Fin 15))*(A 1 (10 : Fin 15)) - (A 0 (10 : Fin 15))*(A 1 (9 : Fin 15)) = 1 at h
      change (A 0 (10 : Fin 15))*(-(A 1 (9 : Fin 15))) - (-(A 0 (9 : Fin 15)))*(A 1 (10 : Fin 15)) = 1
      linear_combination h
    · have h := hA ((1 : Fin 15), (2 : Fin 15)) (by decide)
      change (A 0 (1 : Fin 15))*(A 1 (2 : Fin 15)) - (A 0 (2 : Fin 15))*(A 1 (1 : Fin 15)) = 1 at h
      change (A 0 (2 : Fin 15))*(-(A 1 (1 : Fin 15))) - (-(A 0 (1 : Fin 15)))*(A 1 (2 : Fin 15)) = 1
      linear_combination h
    · have h := hA ((8 : Fin 15), (9 : Fin 15)) (by decide)
      change (A 0 (8 : Fin 15))*(A 1 (9 : Fin 15)) - (A 0 (9 : Fin 15))*(A 1 (8 : Fin 15)) = 1 at h
      change (-(A 0 (9 : Fin 15)))*(A 1 (8 : Fin 15)) - (A 0 (8 : Fin 15))*(-(A 1 (9 : Fin 15))) = 1
      linear_combination h
    · have h := hA ((0 : Fin 15), (1 : Fin 15)) (by decide)
      change (A 0 (0 : Fin 15))*(A 1 (1 : Fin 15)) - (A 0 (1 : Fin 15))*(A 1 (0 : Fin 15)) = 1 at h
      change (-(A 0 (1 : Fin 15)))*(A 1 (0 : Fin 15)) - (A 0 (0 : Fin 15))*(-(A 1 (1 : Fin 15))) = 1
      linear_combination h
    · have h := hA ((7 : Fin 15), (8 : Fin 15)) (by decide)
      change (A 0 (7 : Fin 15))*(A 1 (8 : Fin 15)) - (A 0 (8 : Fin 15))*(A 1 (7 : Fin 15)) = 1 at h
      change (A 0 (8 : Fin 15))*(-(A 1 (7 : Fin 15))) - (-(A 0 (7 : Fin 15)))*(A 1 (8 : Fin 15)) = 1
      linear_combination h
  · norm_num [w15]
  · norm_num [w15]
  · norm_num [w15]
  · norm_num [w15]
  · norm_num [scaleFactor, allprod, realOps] <;> ring
  · norm_num

theorem middle15 (rigidity : Rigidity 15 8 (-5) (4) (-2)) (A : Matrix (Fin 2) (Fin 15) ℝ) (hA : minimizesFarMaximum 7 A) :
    ∃ δ : ℝ, ∀ p : Fin 15 × Fin 15, p ∈ chordPairs 15 7 → pluckerCoordinate A p = δ := by
  obtain ⟨s,hs,hcut,hnB,huniform,hgB⟩ := regbench15
  let B := regA15 s
  obtain ⟨hnA,e,hgA,hm⟩ := hA
  have he := hm B hnB _ hgB
  have hu (i : ℕ) : v15 B i = 5 / s := by
    have hy : pluckerCoordinate B (pairOf15 (i % 15)) = (-1) / s := by
      exact huniform _ (pairMem15 _ (Nat.mod_lt _ (by decide)))
    change -5 * pluckerCoordinate B (pairOf15 (i % 15)) = _
    rw [hy]; ring
  have hcomp (i : ℕ) : v15 B i ≤ v15 A i := by
    have h := hgA.2 (show pluckerCoordinate A (pairOf15 (i % 15)) ∈ farValues 7 A from
        ⟨_, pairMem15 _ (Nat.mod_lt _ (by decide)), rfl⟩)
    rw [hu i]; change 5 / s ≤ -5 * pluckerCoordinate A (pairOf15 (i % 15))
    simp only [div_eq_mul_inv] at he ⊢; linarith only [h,he]
  have hlow (i : ℕ) : (8 : ℝ) ≤ v15 B i := by
    rw [hu i]; apply (le_div_iff₀ hs).2; linarith only [hcut]
  have hpos (i : ℕ) (hi : i < 15) : 0 < v15 B i := lt_of_lt_of_le (by norm_num) (hlow i)
  have fA := baseExpr15 A hnA (fun i hi => lt_of_lt_of_le (hpos i hi) (hcomp i))
  have fB := baseExpr15 B hnB hpos
  have same := rigidity (v15 B) (v15 A) hlow hcomp (fB.trans fA.symm)
  refine ⟨(-1)/s, ?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := covers15 p hp
  have hsame := same i hi
  have hh : v15 A i = 5/s := by linarith only [hsame,hu i]
  change -5 * pluckerCoordinate A (pairOf15 (i % 15)) = 5/s at hh
  rw [Nat.mod_eq_of_lt hi] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]
end PluckerBridge

namespace PluckerStep
open PluckerCert

private structure Frame where
  l : Col ℝ
  r : Col ℝ

private def applyCol (f : Frame) (c : Col ℝ) : Col ℝ :=
  ⟨f.l.top*c.top+f.r.top*c.bot, f.l.bot*c.top+f.r.bot*c.bot,
   f.l.dtop*c.top+f.r.dtop*c.bot+f.l.top*c.dtop+f.r.top*c.dbot,
   f.l.dbot*c.top+f.r.dbot*c.bot+f.l.bot*c.dtop+f.r.bot*c.dbot⟩

private def times (a b : Frame) : Frame := ⟨applyCol a b.l,applyCol a b.r⟩
private def one : Frame := ⟨⟨1,0,0,0⟩,⟨0,1,0,0⟩⟩
private def traces (a : Frame) : ℝ × ℝ := (a.l.top+a.r.bot,a.l.dtop+a.r.dbot)

private theorem colEq {a b : Col ℝ} (ht : a.top=b.top) (hb : a.bot=b.bot)
    (hdt : a.dtop=b.dtop) (hdb : a.dbot=b.dbot) : a=b := by
  cases a; cases b; cases ht; cases hb; cases hdt; cases hdb; rfl

private theorem apply_times (f g : Frame) (c : Col ℝ) :
    applyCol (times f g) c = applyCol f (applyCol g c) := by
  apply colEq <;> dsimp [times,applyCol] <;> ring

private theorem apply_one (c : Col ℝ) : applyCol one c = c := by
  apply colEq <;> simp [one,applyCol]

private theorem one_times (c : Frame) : times one c = c := by
  cases c; unfold times; simp only [apply_one]

private theorem times_assoc (a b c : Frame) : times (times a b) c = times a (times b c) := by
  unfold times at *; change Frame.mk (applyCol (times a b) c.l) (applyCol (times a b) c.r) = _
  rw [apply_times,apply_times]

private theorem times_one (c : Frame) : times c one = c := by
  cases c with
  | mk l r =>
    unfold times; congr 1 <;> apply colEq <;> simp [one,applyCol]

private theorem traces_comm (f g : Frame) : traces (times f g) = traces (times g f) := by
  apply Prod.ext <;> dsimp [traces,times,applyCol] <;> ring

private def product : List Frame → Frame
  | [] => one
  | f::fs => times f (product fs)

private theorem product_append (fs gs : List Frame) :
    product (fs++gs) = times (product fs) (product gs) := by
  induction fs with
  | nil => simp [product,one_times]
  | cons h fs ih => simp [product,ih,times_assoc]

private theorem circular (a : Frame) (s : List Frame) :
    traces (product (a::s)) = traces (product (s++[a])) := by
  rw [product_append]; simpa [product,times_one] using traces_comm a (product s)

private def atom (v : ℕ → ℝ) (n i : ℕ) : Frame :=
  ⟨⟨5,1,5,0⟩,⟨-(v ((i+n-1)%n)*v ((i+1)%n)),0,0,0⟩⟩

private def frames (v : ℕ → ℝ) (n : ℕ) : ℕ → List Frame
  | 0 => []
  | i+1 => atom v n i :: frames v n i

private theorem realWalk (v : ℕ → ℝ) (n i : ℕ) (c : Col ℝ) :
    walk (realOps v) n c i = applyCol (product (frames v n i)) c := by
  induction i with
  | zero => exact (apply_one c).symm
  | succ i ih =>
    simp only [walk,frames,product,apply_times,ih]
    apply colEq <;> dsimp [applyCol,realOps,atom] <;> ring

private theorem exprFrame (v : ℕ → ℝ) (n : ℕ) (cp cq cyc : ℤ) :
    expr (realOps v) n cp cq cyc =
      (cp:ℝ)*((traces (product (frames v n n))).1 + (cyc:ℝ)*allprod (realOps v) n) +
      (cq:ℝ)*(traces (product (frames v n n))).2 := by
  simp only [expr,realWalk]; simp [realOps,applyCol,traces]

def shifted (n : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i<n then v ((i+1)%n) else v i

private theorem expr_ext {v w : ℕ → ℝ} {n : ℕ} (hn : 0<n)
    (h : ∀ i<n, v i = w i) (p q c : ℤ) :
    expr (realOps v) n p q c = expr (realOps w) n p q c := by
  have a (i : ℕ) : atom v n i = atom w n i := by
    simp only [atom,h _ (Nat.mod_lt _ hn)]
  have f (i : ℕ) : frames v n i = frames w n i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [frames, a, ih]
  have t (i : ℕ) (hi : i ≤ n) : allprod (realOps v) i = allprod (realOps w) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change v i * allprod (realOps v) i = w i * allprod (realOps w) i
      rw [h i hi, ih (Nat.le_of_succ_le hi)]
  rw [exprFrame,exprFrame,f,t n le_rfl]

theorem shift11 (v : ℕ → ℝ) (p q c : ℤ) :
    expr (realOps (shifted 11 v)) 11 p q c = expr (realOps v) 11 p q c := by
  let tail : List Frame := [atom v 11 10, atom v 11 9, atom v 11 8, atom v 11 7, atom v 11 6, atom v 11 5, atom v 11 4, atom v 11 3, atom v 11 2, atom v 11 1]
  have h₁ : frames (shifted 11 v) 11 11 = atom v 11 0 :: tail := by rfl
  have h₂ : frames v 11 11 = tail ++ [atom v 11 0] := by rfl
  have ht : allprod (realOps (shifted 11 v)) 11 = allprod (realOps v) 11 := by
    norm_num [allprod,realOps,shifted]; ring
  rw [exprFrame,exprFrame,h₁,h₂,circular,ht]

theorem shift13 (v : ℕ → ℝ) (p q c : ℤ) :
    expr (realOps (shifted 13 v)) 13 p q c = expr (realOps v) 13 p q c := by
  let tail : List Frame := [atom v 13 12, atom v 13 11, atom v 13 10, atom v 13 9, atom v 13 8, atom v 13 7, atom v 13 6, atom v 13 5, atom v 13 4, atom v 13 3, atom v 13 2, atom v 13 1]
  have h₁ : frames (shifted 13 v) 13 13 = atom v 13 0 :: tail := by rfl
  have h₂ : frames v 13 13 = tail ++ [atom v 13 0] := by rfl
  have ht : allprod (realOps (shifted 13 v)) 13 = allprod (realOps v) 13 := by
    norm_num [allprod,realOps,shifted]; ring
  rw [exprFrame,exprFrame,h₁,h₂,circular,ht]

theorem shift15 (v : ℕ → ℝ) (p q c : ℤ) :
    expr (realOps (shifted 15 v)) 15 p q c = expr (realOps v) 15 p q c := by
  let tail : List Frame := [atom v 15 14, atom v 15 13, atom v 15 12, atom v 15 11, atom v 15 10, atom v 15 9, atom v 15 8, atom v 15 7, atom v 15 6, atom v 15 5, atom v 15 4, atom v 15 3, atom v 15 2, atom v 15 1]
  have h₁ : frames (shifted 15 v) 15 15 = atom v 15 0 :: tail := by rfl
  have h₂ : frames v 15 15 = tail ++ [atom v 15 0] := by rfl
  have ht : allprod (realOps (shifted 15 v)) 15 = allprod (realOps v) 15 := by
    norm_num [allprod,realOps,shifted]; ring
  rw [exprFrame,exprFrame,h₁,h₂,circular,ht]

end PluckerStep
namespace PluckerStep
open PluckerCert

def FirstLaw (n : ℕ) (b p q c : ℤ) : Prop :=
  ∀ (x y : ℕ → ℝ), (∀ i, 0 ≤ x i) → x 0 ≤ y 0 → (∀ i, 0 < i → x i = y i) →
    expr (realOps (fun i => (b:ℝ)+x i)) n p q c + (y 0-x 0) ≤
    expr (realOps (fun i => (b:ℝ)+y i)) n p q c

private def lookup (xs : List ℝ) (i : ℕ) : ℝ := xs[i]?.getD 0

private def listEval (n : ℕ) (b p q c : ℤ) (xs : List ℝ) : ℝ :=
  expr (realOps (fun i => (b:ℝ)+lookup xs i)) n p q c

private theorem nonnegLookup (xs : List ℝ) (h : ∀ t ∈ xs, 0 ≤ t) (i : ℕ) :
    0 ≤ lookup xs i := by
  induction xs generalizing i with
  | nil => simp [lookup]
  | cons a l ih =>
    cases i with
    | zero => exact h a (by simp)
    | succ i => exact ih (fun t ht => h t (by simp [ht])) i

private theorem rotateEval {n : ℕ} {p q c : ℤ} (b : ℤ) (hn : 0<n)
    (rot : ∀ v, expr (realOps (shifted n v)) n p q c = expr (realOps v) n p q c)
    (a : ℝ) (l : List ℝ) (hl : l.length+1=n) :
    listEval n b p q c (a::l) = listEval n b p q c (l++[a]) := by
  unfold listEval
  rw [← rot (fun i => (b:ℝ)+lookup (a::l) i)]
  apply expr_ext hn
  intro i hi
  simp only [shifted,if_pos hi]
  congr 1
  by_cases h : i < l.length
  · have hm : (i+1)%n = i+1 := Nat.mod_eq_of_lt (by omega)
    simp [lookup,hm,List.getElem?_append,h]
  · have he : i=l.length := by omega
    subst i
    have hm : (l.length+1)%n = 0 := by rw [hl,Nat.mod_self]
    simp [lookup,hm,List.getElem?_append]

private theorem grow {n : ℕ} {b p q c : ℤ} (law : FirstLaw n b p q c) (hn : 0<n)
    (rot : ∀ v, expr (realOps (shifted n v)) n p q c = expr (realOps v) n p q c)
    (u v : ℝ) (l : List ℝ) (hl : l.length+1=n) (hu : 0≤u) (huv : u≤v)
    (hrest : ∀ t∈l, 0≤t) :
    listEval n b p q c (u::l) + (v-u) ≤ listEval n b p q c (l++[v]) := by
  rw [← rotateEval b hn rot v l hl]
  exact law (lookup (u::l)) (lookup (v::l))
    (nonnegLookup _ (by simpa using And.intro hu hrest)) huv
    (by intro i hi; cases i with | zero => omega | succ i => rfl)

private theorem telescope {n : ℕ} {b p q c : ℤ} (law : FirstLaw n b p q c) (hn : 0<n)
    (rot : ∀ v, expr (realOps (shifted n v)) n p q c = expr (realOps v) n p q c)
    (ps : List (ℝ×ℝ)) (l : List ℝ) (hl : ps.length+l.length=n)
    (hok : ∀ z ∈ ps, 0≤z.1 ∧ z.1≤z.2) (hrest : ∀ t∈l, 0≤t) :
    listEval n b p q c (ps.map Prod.fst ++ l) + (ps.map (fun z => z.2-z.1)).sum ≤
      listEval n b p q c (l++ps.map Prod.snd) := by
  induction ps generalizing l with
  | nil => simp
  | cons z ps ih =>
    obtain ⟨hu, hle⟩ := hok z (by simp)
    have ht (t) (hm : t ∈ ps) := hok t (by simp [hm])
    have gr := grow law hn rot z.1 z.2 (ps.map Prod.fst ++ l)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl) hu hle
      (by intro t h; rcases List.mem_append.mp h with h|h
          · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h; exact (ht k hk).1
          · exact hrest t h)
    have nxt := ih (l++[z.2]) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl) ht
      (by intro t h; rcases List.mem_append.mp h with h|h
          · exact hrest t h
          · have he : t=z.2 := by simpa using h
            rw [he]; exact hu.trans hle)
    simp only [List.map_cons,List.cons_append,List.sum_cons] at ⊢
    simp only [List.append_assoc,List.cons_append,List.nil_append] at gr nxt
    linarith only [gr,nxt]

private theorem value_of_nonpos_sum (xs : List ℝ) (h : ∀ t∈xs, 0≤t) (h0 : xs.sum ≤ 0)
    (u : ℝ) (hu : u ∈ xs) : u = 0 := by
  induction xs with
  | nil => simp at hu
  | cons a xs ih =>
    have htail (t) (ht : t∈xs) : 0≤t := h t (by simp [ht])
    have hs : 0≤xs.sum := List.sum_nonneg htail
    have ha := h a (by simp)
    rw [List.sum_cons] at h0
    cases List.mem_cons.mp hu with
    | inl he => linarith only [he,h0,hs,ha]
    | inr hx => exact ih htail (by linarith only [h0,ha]) hx

theorem rigidOfFirst {n : ℕ} {b p q c : ℤ} (law : FirstLaw n b p q c) (hn : 0<n)
    (rot : ∀ v, expr (realOps (shifted n v)) n p q c = expr (realOps v) n p q c)
    (u v : ℕ → ℝ) (hb : ∀ i, (b:ℝ)≤u i) (hle : ∀ i, u i≤v i)
    (he : expr (realOps u) n p q c = expr (realOps v) n p q c) : ∀ i<n, u i=v i := by
  let ps := (List.range n).map fun i => (u i-(b:ℝ),v i-(b:ℝ))
  have hok (z) (hz : z ∈ ps) : 0≤z.1 ∧ z.1≤z.2 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨sub_nonneg.mpr (hb i),sub_le_sub_right (hle i) _⟩
  have ht := telescope law hn rot ps [] (by simp [ps]) hok (by simp)
  simp only [List.append_nil,List.nil_append] at ht
  have eu : listEval n b p q c (ps.map Prod.fst) = expr (realOps u) n p q c := by
    apply expr_ext hn; intro i hi; simp [ps,lookup,List.getElem?_eq_getElem,hi]
  have ev : listEval n b p q c (ps.map Prod.snd) = expr (realOps v) n p q c := by
    apply expr_ext hn; intro i hi; simp [ps,lookup,List.getElem?_eq_getElem,hi]
  rw [eu,ev,he] at ht
  intro i hi
  have hz := value_of_nonpos_sum (ps.map fun z => z.2-z.1)
    (by intro t ht; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht; exact sub_nonneg.mpr (hok z hz).2)
    (by linarith only [ht]) ((v i-(b:ℝ))-(u i-(b:ℝ)))
    (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,rfl⟩)
  linarith only [hz]

end PluckerStep

private theorem fromFirstChecks
    (g11 : (PluckerCert.H.residual 11 6 (-2) 1 (-2)).rightBranch.nonneg = true)
    (g13 : (PluckerCert.H.residual 13 7 3 (-2) 2).rightBranch.nonneg = true)
    (g15 : (PluckerCert.H.residual 15 8 (-5) 4 (-2)).rightBranch.nonneg = true) :
    type_of% @OMA.S_mo_311964.main := by
  intro d hd A hA
  by_cases hlarge : 8 ≤ d
  · exact (LargePolygon.large_no_minimum hlarge hA).elim
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PluckerSmall.small_3 A hA
  · exact PluckerSmall.small_5 A hA
  · exact PluckerSmall.small_7 A hA
  · exact PluckerSmall.small_9 A hA
  · exact PluckerBridge.middle11 (PluckerStep.rigidOfFirst (PluckerCert.H.first_step _ _ _ _ _ (by decide) g11) (by decide) (fun v => PluckerStep.shift11 v _ _ _)) A hA
  · exact PluckerBridge.middle13 (PluckerStep.rigidOfFirst (PluckerCert.H.first_step _ _ _ _ _ (by decide) g13) (by decide) (fun v => PluckerStep.shift13 v _ _ _)) A hA
  · exact PluckerBridge.middle15 (PluckerStep.rigidOfFirst (PluckerCert.H.first_step _ _ _ _ _ (by decide) g15) (by decide) (fun v => PluckerStep.shift15 v _ _ _)) A hA

theorem OMA.solution : type_of% @OMA.S_mo_311964.main :=
  fromFirstChecks PluckerCert.H.first11 PluckerCert.H.first13 PluckerCert.H.first15

end
