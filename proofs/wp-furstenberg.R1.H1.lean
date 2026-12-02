import OMAReductions.R_wp_furstenberg_R1

namespace FurstenbergAtomic

open OMA.S_wp_furstenberg

def grandOrbit (x₀ : Circle1) : Set Circle1 :=
  {y | ∃ a b c d : ℕ, (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x₀}

theorem grandOrbit_mem (x₀ : Circle1) : x₀ ∈ grandOrbit x₀ :=
  ⟨0, 0, 0, 0, rfl⟩

private theorem grandOrbit_scale_two (x : Circle1) (a b : ℕ) :
    (2 ^ a * 3 ^ b) • mulBy 2 x = (2 ^ (a + 1) * 3 ^ b) • x := by
  change (2 ^ a * 3 ^ b) • ((2 : ℕ) • x) = _
  rw [pow_succ, Nat.mul_right_comm (2 ^ a) 2 (3 ^ b)]
  exact (mul_nsmul' x (2 ^ a * 3 ^ b) 2).symm

private theorem grandOrbit_scale_three (x : Circle1) (a b : ℕ) :
    (2 ^ a * 3 ^ b) • mulBy 3 x = (2 ^ a * 3 ^ (b + 1)) • x := by
  change (2 ^ a * 3 ^ b) • ((3 : ℕ) • x) = _
  rw [pow_succ, ← Nat.mul_assoc]
  exact (mul_nsmul' x (2 ^ a * 3 ^ b) 3).symm

private theorem grandOrbit_scale_eq {x y : Circle1} {a b : ℕ} (k : ℕ)
    (h : a • x = b • y) : a • mulBy k x = b • mulBy k y := by
  change a • (k • x) = b • (k • y)
  calc
    _ = k • (a • x) := nsmul_left_comm _ _ _
    _ = k • (b • y) := congrArg (mulBy k) h
    _ = _ := nsmul_left_comm _ _ _

theorem grandOrbit_preimage_two (x₀ : Circle1) :
    mulBy 2 ⁻¹' grandOrbit x₀ = grandOrbit x₀ := by
  ext y
  change mulBy 2 y ∈ grandOrbit x₀ ↔ y ∈ grandOrbit x₀
  constructor
  · rintro ⟨a, b, c, d, h⟩
    exact ⟨a + 1, b, c, d, (grandOrbit_scale_two y a b).symm.trans h⟩
  · rintro ⟨a, b, c, d, h⟩
    exact ⟨a, b, c + 1, d, (grandOrbit_scale_eq 2 h).trans (grandOrbit_scale_two x₀ c d)⟩

theorem grandOrbit_preimage_three (x₀ : Circle1) :
    mulBy 3 ⁻¹' grandOrbit x₀ = grandOrbit x₀ := by
  ext y
  change mulBy 3 y ∈ grandOrbit x₀ ↔ y ∈ grandOrbit x₀
  constructor
  · rintro ⟨a, b, c, d, h⟩
    exact ⟨a, b + 1, c, d, (grandOrbit_scale_three y a b).symm.trans h⟩
  · rintro ⟨a, b, c, d, h⟩
    exact ⟨a, b, c, d + 1, (grandOrbit_scale_eq 3 h).trans (grandOrbit_scale_three x₀ c d)⟩

private theorem nsmul_fiber_finite (n : ℕ) (hn : 0 < n) (x : Circle1) :
    {y : Circle1 | n • y = x}.Finite := by
  rcases Set.eq_empty_or_nonempty {y : Circle1 | n • y = x} with he | ⟨z, hz⟩
  · rw [he]
    exact Set.finite_empty
  · change n • z = x at hz
    have hTranslate := (AddCircle.finite_torsion (1 : ℝ) hn).image (fun y => y + z)
    apply hTranslate.subset
    intro y hy
    change n • y = x at hy
    refine ⟨y - z, ?_, sub_add_cancel y z⟩
    change n • (y - z) = 0
    rw [nsmul_sub, hy, hz, sub_self]

/-- Each fiber is finite and the exponent quadruples are countable. -/
theorem grandOrbit_countable (x₀ : Circle1) : (grandOrbit x₀).Countable := by
  have horbit : grandOrbit x₀ = ⋃ a : ℕ, ⋃ b : ℕ, ⋃ c : ℕ, ⋃ d : ℕ,
      {y : Circle1 | (2 ^ a * 3 ^ b : ℕ) • y = (2 ^ c * 3 ^ d : ℕ) • x₀} := by
    ext y
    simp only [grandOrbit, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [horbit]
  refine Set.countable_iUnion fun a => Set.countable_iUnion fun b =>
    Set.countable_iUnion fun c => Set.countable_iUnion fun d => ?_
  exact (nsmul_fiber_finite (2 ^ a * 3 ^ b) (by positivity) ((2 ^ c * 3 ^ d : ℕ) • x₀)).countable

end FurstenbergAtomic

open MeasureTheory OMA.S_wp_furstenberg

theorem OMA.solution : OMA.R_wp_furstenberg_R1.H1 := by
  classical
  intro hNonatomic μ hProbability hTwo hThree hErgodic
  by_cases hNoAtoms : ∀ x : Circle1, μ {x} = 0
  · exact Or.inl (hNonatomic μ hProbability hTwo hThree hErgodic hNoAtoms)
  obtain ⟨x₀, hx₀⟩ := not_forall.mp hNoAtoms
  let S := FurstenbergAtomic.grandOrbit x₀
  have hCount : S.Countable := FurstenbergAtomic.grandOrbit_countable x₀
  have hNonzero : μ S ≠ 0 := by
    intro hZero
    exact hx₀ (measure_mono_null
      (Set.singleton_subset_iff.mpr (FurstenbergAtomic.grandOrbit_mem x₀)) hZero)
  have hComplement : μ Sᶜ = 0 :=
    (hErgodic S hCount.measurableSet
      (FurstenbergAtomic.grandOrbit_preimage_two x₀)
      (FurstenbergAtomic.grandOrbit_preimage_three x₀)).resolve_left hNonzero
  exact Or.inr ⟨S, hCount, hComplement⟩
