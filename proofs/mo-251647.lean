import OMAStatements.S_mo_251647


namespace CubicNorm

def cubic (t : ℝ) : ℝ := t ^ 3 - 3 * t + 1

private theorem rootBetween {a b : ℝ} (hab : a ≤ b)
    (hsign : (cubic a < 0 ∧ 0 < cubic b) ∨ (cubic b < 0 ∧ 0 < cubic a)) :
    ∃ t, a < t ∧ t < b ∧ cubic t = 0 := by
  have hcontinuous : ContinuousOn cubic (Set.Icc a b) := by
    unfold cubic
    fun_prop
  have himage : 0 ∈ cubic '' Set.Icc a b := by
    rcases hsign with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact intermediate_value_Icc hab hcontinuous ⟨ha.le, hb.le⟩
    · exact intermediate_value_Icc' hab hcontinuous ⟨hb.le, ha.le⟩
  have hneA : cubic a ≠ 0 := by
    rcases hsign with ⟨ha, _⟩ | ⟨_, ha⟩
    · exact ha.ne
    · exact ha.ne'
  have hneB : cubic b ≠ 0 := by
    rcases hsign with ⟨_, hb⟩ | ⟨hb, _⟩
    · exact hb.ne'
    · exact hb.ne
  obtain ⟨t, ht, heval⟩ := himage
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_, heval⟩
  · intro h
    exact hneA (h.symm ▸ heval)
  · intro h
    exact hneB (h ▸ heval)

theorem threeRoots :
    ∃ x y z : ℝ, (-2 < x ∧ x < -1) ∧ (0 < y ∧ y < 1) ∧ (1 < z ∧ z < 2) ∧
      cubic x = 0 ∧ cubic y = 0 ∧ cubic z = 0 := by
  obtain ⟨x, hxlo, hxhi, hx⟩ := rootBetween (a := -2) (b := -1) (by norm_num)
    (Or.inl ⟨by norm_num [cubic], by norm_num [cubic]⟩)
  obtain ⟨y, hylo, hyhi, hy⟩ := rootBetween (a := 0) (b := 1) (by norm_num)
    (Or.inr ⟨by norm_num [cubic], by norm_num [cubic]⟩)
  obtain ⟨z, hzlo, hzhi, hz⟩ := rootBetween (a := 1) (b := 2) (by norm_num)
    (Or.inl ⟨by norm_num [cubic], by norm_num [cubic]⟩)
  exact ⟨x, y, z, ⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩, ⟨hzlo, hzhi⟩, hx, hy, hz⟩

private theorem pairIdentity {u v : ℝ} (huv : u ≠ v) (hu : cubic u = 0)
    (hv : cubic v = 0) : u ^ 2 + u * v + v ^ 2 = 3 := by
  have hfactor : (u - v) * (u ^ 2 + u * v + v ^ 2 - 3) = 0 := by
    unfold cubic at hu hv
    linear_combination hu - hv
  have hzero := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr huv)
  linarith

private theorem rootIdentities {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : cubic x = 0) (hy : cubic y = 0) (hz : cubic z = 0) :
    x + y + z = 0 ∧ x * y + x * z + y * z = -3 ∧ x * y * z = -1 := by
  have hpairXY := pairIdentity hxy.ne hx hy
  have hpairXZ := pairIdentity (hxy.trans hyz).ne hx hz
  have hfactor : (y - z) * (x + y + z) = 0 := by
    linear_combination hpairXY - hpairXZ
  have hsum := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hyz.ne)
  have hsub : z = -x - y := by linarith
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsub]
    linear_combination -hpairXY
  · rw [hsub]
    unfold cubic at hx
    linear_combination -x * hpairXY + hx

private def normForm {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 3 + 6 * a ^ 2 * c - 3 * a * b ^ 2 + 3 * a * b * c + 9 * a * c ^ 2 -
    b ^ 3 + 3 * b * c ^ 2 + c ^ 3

private theorem productFormula {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : cubic x = 0) (hy : cubic y = 0) (hz : cubic z = 0) (a b c : ℝ) :
    (a + b * x + c * x ^ 2) * (a + b * y + c * y ^ 2) * (a + b * z + c * z ^ 2) =
      normForm a b c := by
  obtain ⟨hsum, hpairs, hproduct⟩ := rootIdentities hxy hyz hx hy hz
  let s := x + y + z
  let p := x * y + x * z + y * z
  let r := x * y * z
  change s = 0 at hsum
  change p = -3 at hpairs
  change r = -1 at hproduct
  calc
    _ = a ^ 3 + a ^ 2 * b * s + a ^ 2 * c * (s ^ 2 - 2 * p) + a * b ^ 2 * p +
        a * b * c * (s * p - 3 * r) + a * c ^ 2 * (p ^ 2 - 2 * s * r) +
        b ^ 3 * r + b ^ 2 * c * s * r + b * c ^ 2 * p * r + c ^ 3 * r ^ 2 := by
      dsimp [s, p, r]
      ring
    _ = normForm a b c := by
      rw [hsum, hpairs, hproduct]
      unfold normForm
      ring

private theorem normModTwo :
    ∀ a b c : ZMod 2, normForm a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  decide +kernel

private theorem normZeroEven {a b c : ℤ} (h : normForm a b c = 0) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have hmod : normForm (a : ZMod 2) (b : ZMod 2) (c : ZMod 2) = 0 := by
    simpa [normForm] using congrArg (fun n : ℤ => (n : ZMod 2)) h
  obtain ⟨ha, hb, hc⟩ := normModTwo _ _ _ hmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp hc⟩

private theorem normNonzeroAux (n : ℕ) :
    ∀ a b c : ℤ, c.natAbs = n → c ≠ 0 → normForm a b c ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c hsize hc hz
    obtain ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc'⟩⟩ := normZeroEven hz
    have hc'ne : c' ≠ 0 := by
      intro he
      apply hc
      simp [hc', he]
    have hnatAbs : c.natAbs = 2 * c'.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hc'
    have hpos : 0 < c'.natAbs :=
      Nat.pos_of_ne_zero (fun h => hc'ne (Int.natAbs_eq_zero.mp h))
    have hsmall : c'.natAbs < n := by omega
    have hscaled : normForm a b c = 8 * normForm a' b' c' := by
      rw [ha, hb, hc']
      unfold normForm
      ring
    apply ih c'.natAbs hsmall a' b' c' rfl hc'ne
    omega

theorem productAbsGeOne {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : cubic x = 0) (hy : cubic y = 0) (hz : cubic z = 0) (a b c : ℤ) (hc : c ≠ 0) :
    (1 : ℝ) ≤ |((a : ℝ) + (b : ℝ) * x + (c : ℝ) * x ^ 2) *
      ((a : ℝ) + (b : ℝ) * y + (c : ℝ) * y ^ 2) *
      ((a : ℝ) + (b : ℝ) * z + (c : ℝ) * z ^ 2)| := by
  rw [productFormula hxy hyz hx hy hz]
  have hcast : (↑(normForm a b c) : ℝ) = normForm (a : ℝ) (b : ℝ) (c : ℝ) := by
    simp [normForm]
  rw [← hcast]
  exact_mod_cast Int.one_le_abs (normNonzeroAux c.natAbs a b c rfl hc)

end CubicNorm

namespace LittlewoodSequenceResearch

/-- Evaluate the rounded quadratic at a real embedding. The two rounding
targets make its unrounded version vanish at the first two embeddings. -/
private noncomputable def coordinate (r s t : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * t^2 - (⌊(n : ℝ) * (-(r*s))⌋ : ℝ) -
    (⌊(n : ℝ) * (r+s)⌋ : ℝ) * t

private theorem coordinate_eq (r s t : ℝ) (n : ℕ) :
    coordinate r s t n = (n : ℝ)*(t-r)*(t-s) +
      Int.fract ((n : ℝ)*(-(r*s))) + Int.fract ((n : ℝ)*(r+s))*t := by
  unfold coordinate Int.fract
  ring

private theorem abs_fract_le (v : ℝ) : |Int.fract v| ≤ 1 := by
  rw [abs_of_nonneg (Int.fract_nonneg v)]
  exact (Int.fract_lt_one v).le

private theorem abs_fract_sub_le (v u : ℝ) : |Int.fract v - Int.fract u| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> linarith [Int.fract_nonneg v, Int.fract_nonneg u,
    Int.fract_lt_one v, Int.fract_lt_one u]

private theorem abs_coordinate_le (r s t : ℝ) (n : ℕ) (ht : |t| ≤ 2)
    (hzero : (t-r)*(t-s) = 0) : |coordinate r s t n| ≤ 3 := by
  rw [coordinate_eq, mul_assoc, hzero, mul_zero, zero_add]
  calc
    _ ≤ |Int.fract ((n : ℝ)*(-(r*s)))| + |Int.fract ((n : ℝ)*(r+s))*t| := abs_add_le _ _
    _ ≤ 1 + 2 := by
      rw [abs_mul]
      exact add_le_add (abs_fract_le _) (by
        simpa only [one_mul] using
          mul_le_mul (abs_fract_le ((n : ℝ)*(r+s))) ht (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 1))
    _ = 3 := by norm_num

private theorem coordinate_sub_bound (r s t : ℝ) (n m : ℕ)
    (hr : |r| ≤ 2) (hs : |s| ≤ 2) (ht : |t| ≤ 2)
    (hgap : 1 ≤ |(n : ℝ)-(m : ℝ)|) :
    |coordinate r s t n - coordinate r s t m| ≤ 20 * |(n : ℝ)-(m : ℝ)| := by
  let fa : ℕ → ℝ := fun i => Int.fract ((i : ℝ)*(-(r*s)))
  let fb : ℕ → ℝ := fun i => Int.fract ((i : ℝ)*(r+s))
  let d : ℝ := (n : ℝ) - (m : ℝ)
  have heq : coordinate r s t n - coordinate r s t m =
      d*(t-r)*(t-s) + (fa n-fa m) + (fb n-fb m)*t := by
    rw [coordinate_eq, coordinate_eq]
    dsimp [fa, fb, d]
    ring
  have htr : |t-r| ≤ 4 := (abs_sub _ _).trans (by linarith)
  have hts : |t-s| ≤ 4 := (abs_sub _ _).trans (by linarith)
  have hquad : |d*(t-r)*(t-s)| ≤ |d| *4*4 := by
    rw [abs_mul, abs_mul]
    apply mul_le_mul _ hts (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left htr (abs_nonneg _)
  have hfa : |fa n-fa m| ≤ 1 := abs_fract_sub_le _ _
  have hfb : |(fb n-fb m)*t| ≤ 2 := by
    rw [abs_mul]
    simpa only [one_mul] using
      mul_le_mul (abs_fract_sub_le ((n : ℝ)*(r+s)) ((m : ℝ)*(r+s))) ht (abs_nonneg t)
        (by norm_num : (0:ℝ) ≤ 1)
  rw [heq]
  calc
    _ ≤ |d*(t-r)*(t-s) + (fa n-fa m)| + |(fb n-fb m)*t| := abs_add_le _ _
    _ ≤ (|d*(t-r)*(t-s)| + |fa n-fa m|) + |(fb n-fb m)*t| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |d| *4*4 + 1 + 2 := add_le_add (add_le_add hquad hfa) hfb
    _ ≤ 20 * |(n : ℝ)-(m : ℝ)| := by dsimp [d]; linarith

/-- Use the integer norm of differences and scale the first coordinate. -/
theorem sequence_of_cubic_norm (r s t : ℝ)
    (hr : |r| ≤ 2) (hs : |s| ≤ 2) (ht : |t| ≤ 2)
    (hnorm : ∀ a b c : ℤ, c ≠ 0 →
      1 ≤ |((a : ℝ) + (b : ℝ)*r + (c : ℝ)*r^2) *
           ((a : ℝ) + (b : ℝ)*s + (c : ℝ)*s^2) *
           ((a : ℝ) + (b : ℝ)*t + (c : ℝ)*t^2)|) :
    ∃ (B : ℝ) (x y : ℕ → ℝ),
      0 < B ∧ (∀ n, |x n| ≤ B ∧ |y n| ≤ B) ∧
      ∀ n m : ℕ, n ≠ m →
        1 / |(n : ℝ) - (m : ℝ)| ≤ |x n - x m| * |y n - y m| := by
  refine ⟨60, fun n => 20 * coordinate r s r n, coordinate r s s, by norm_num, ?_, ?_⟩
  · intro n
    have h₁ := abs_coordinate_le r s r n hr (by simp)
    have h₂ := abs_coordinate_le r s s n hs (by simp)
    constructor
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20)]
      linarith
    · linarith
  · intro n m hnm
    let a : ℤ := ⌊(m : ℝ)*(-(r*s))⌋ - ⌊(n : ℝ)*(-(r*s))⌋
    let b : ℤ := ⌊(m : ℝ)*(r+s)⌋ - ⌊(n : ℝ)*(r+s)⌋
    let c : ℤ := (n : ℤ) - (m : ℤ)
    have hc : c ≠ 0 := by dsimp [c]; omega
    have hgap : 1 ≤ |(n : ℝ)-(m : ℝ)| := by
      have hz := Int.one_le_abs hc
      dsimp [c] at hz
      exact_mod_cast hz
    have heval (v : ℝ) : coordinate r s v n - coordinate r s v m =
        (a : ℝ) + (b : ℝ)*v + (c : ℝ)*v^2 := by
      dsimp [coordinate, a, b, c]
      push_cast
      ring
    have hn := hnorm a b c hc
    rw [← heval r, ← heval s, ← heval t, abs_mul, abs_mul] at hn
    have hz := coordinate_sub_bound r s t n m hr hs ht hgap
    have hprod : 1 ≤ (20 *
        (|coordinate r s r n - coordinate r s r m| *
         |coordinate r s s n - coordinate r s s m|)) * |(n : ℝ)-(m : ℝ)| := by
      calc
        _ ≤ (|coordinate r s r n - coordinate r s r m| *
            |coordinate r s s n - coordinate r s s m|) * |coordinate r s t n - coordinate r s t m| := hn
        _ ≤ (|coordinate r s r n - coordinate r s r m| *
            |coordinate r s s n - coordinate r s s m|) * (20* |(n : ℝ)-(m : ℝ)|) :=
          mul_le_mul_of_nonneg_left hz (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = _ := by ring
    apply (div_le_iff₀ (by linarith : 0 < |(n : ℝ)-(m : ℝ)|)).mpr
    rw [show 20 * coordinate r s r n - 20 * coordinate r s r m =
        20 * (coordinate r s r n - coordinate r s r m) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    simpa only [mul_assoc] using hprod

theorem separatedSequence :
    ∃ (B : ℝ) (x y : ℕ → ℝ),
      0 < B ∧ (∀ n, |x n| ≤ B ∧ |y n| ≤ B) ∧
      ∀ n m : ℕ, n ≠ m →
        1 / |(n : ℝ) - (m : ℝ)| ≤ |x n - x m| * |y n - y m| := by
  obtain ⟨r, s, t, hr, hs, ht, hrootR, hrootS, hrootT⟩ := CubicNorm.threeRoots
  apply sequence_of_cubic_norm r s t
  · exact abs_le.mpr ⟨hr.1.le, by linarith [hr.2]⟩
  · exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · exact abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  · exact CubicNorm.productAbsGeOne (by linarith [hr.2, hs.1])
      (by linarith [hs.2, ht.1]) hrootR hrootS hrootT

end LittlewoodSequenceResearch

theorem OMA.solution : type_of% @OMA.S_mo_251647.main :=
  LittlewoodSequenceResearch.separatedSequence
