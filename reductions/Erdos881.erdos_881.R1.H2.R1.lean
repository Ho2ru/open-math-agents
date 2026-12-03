import OMAReductions.R_Erdos881_erdos_881_R1

/-!
For a set of naturals, a representation of n only uses summands at most n.
An infinite deletion of order k+1 therefore exists exactly when there is a common
infinite candidate set whose deletions of at most r elements have a uniform
eventual threshold for each r. Choose an increasing sequence in the candidate set
whose i-th term exceeds the threshold for i+1 removals. For a given target n only
the finite prefix below n affects its representations.

There is already an unconditional solution whenever A contains a progression
a, a+d, ..., a+kd with positive d and infinitely many pairs at distance d.
Choose infinitely many upper endpoints beyond the progression in a fixed residue
class modulo d+1. Replace each removed term b by b-d, and compensate for the
r replacements by adding a+rd to a representation of n-a.
The remaining hypotheses concern the uniform finite deletion criterion for order
two and for larger orders without this progression condition.
-/

namespace Erdos881FiniteDeletion

open scoped Pointwise

/-- A representation of n by nonnegative summands cannot use a summand greater than n. -/
theorem mem_nsmul_of_le_bounded_subset {h n : ℕ} {S T : Set ℕ}
    (hn : n ∈ h • S) (hST : ∀ x ∈ S, x ≤ n → x ∈ T) : n ∈ h • T := by
  induction h generalizing n with
  | zero => simpa only [zero_nsmul] using hn
  | succ h ih =>
    rw [succ_nsmul] at hn ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hn
    exact Set.add_mem_add
      (ih ha (fun x hx hxa => hST x hx (by omega)))
      (hST b hb (by omega))

end Erdos881FiniteDeletion

namespace Erdos881Deletion

open Filter Set
open scoped Pointwise

/-- If the basis property holds uniformly after removing boundedly many members of
an infinite set, one can remove a carefully spaced infinite subset of that set. -/
theorem exists_infinite_deletion {A C : Set ℕ} {h : ℕ} (hC : C.Infinite)
    (huniform : ∀ r : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ C → F.card ≤ r → n ∈ h • (A \ (↑F : Set ℕ)))
    (hbound : ∀ {S T : Set ℕ} {n : ℕ}, (∀ x ∈ S, x ≤ n → x ∈ T) →
      n ∈ h • S → n ∈ h • T) :
    ∃ B : Set ℕ, B ⊆ C ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder h := by
  classical
  choose N hN using huniform
  have hnext_exists (i q : ℕ) : ∃ x ∈ C, max q (N (i + 1)) < x := hC.exists_gt _
  choose next hnextMem hnextLt using hnext_exists
  let b : ℕ → ℕ := Nat.rec (next 0 0) (fun i old => next (i + 1) old)
  have hbMem (i : ℕ) : b i ∈ C := by
    cases i with
    | zero => exact hnextMem 0 0
    | succ j => exact hnextMem (j + 1) (b j)
  have hbMono : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro j
    change b j < next (j + 1) (b j)
    exact (le_max_left _ _).trans_lt (hnextLt (j + 1) (b j))
  have hbThreshold (i : ℕ) : N (i + 1) ≤ b i := by
    cases i with
    | zero => exact (le_max_right _ _).trans (hnextLt 0 0).le
    | succ j => exact (le_max_right _ _).trans (hnextLt (j + 1) (b j)).le
  have hbInf : (Set.range b).Infinite := Set.infinite_range_of_injective hbMono.injective
  refine ⟨Set.range b, Set.range_subset_iff.mpr hbMem, hbInf, ?_⟩
  change ∀ᶠ n in Filter.cofinite, n ∈ h • (A \ Set.range b)
  rw [Filter.cofinite_eq_atTop]
  refine Filter.eventually_atTop.mpr ⟨N 0, fun n hn => ?_⟩
  have hex : ∃ i : ℕ, n < b i := by
    obtain ⟨x, ⟨i, rfl⟩, hxi⟩ := hbInf.exists_gt n
    exact ⟨i, hxi⟩
  obtain ⟨i, hbi, hmin⟩ := @Nat.findX (fun i : ℕ => n < b i) (fun i => Nat.decLt n (b i)) hex
  have hprev (j : ℕ) (hj : j < i) : b j ≤ n := le_of_not_gt (hmin j hj)
  have hNi : N i ≤ n := by
    by_cases hi0 : i = 0
    · simpa only [hi0] using hn
    obtain ⟨j, hj⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
    have hbj : b j ≤ n := hprev j (by omega)
    rw [hj]
    exact (hbThreshold j).trans hbj
  let F := (Finset.range i).image b
  have hFsub : (↑F : Set ℕ) ⊆ C := by
    intro x hx
    change x ∈ (Finset.range i).image b at hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact hbMem j
  have hFcard : F.card ≤ i := by
    calc
      F.card ≤ (Finset.range i).card := Finset.card_image_le
      _ = i := Finset.card_range i
  apply hbound (S := A \ (↑F : Set ℕ))
  · intro x hx hxn
    refine ⟨hx.1, ?_⟩
    rintro ⟨j, rfl⟩
    have hj : j < i := by
      apply lt_of_not_ge
      intro hij
      exact (not_lt_of_ge hxn) (hbi.trans_le (hbMono.monotone hij))
    exact hx.2 (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  · exact hN i n hNi F hFsub hFcard

end Erdos881Deletion

namespace Erdos881FiniteDeletion

open Filter
open scoped Pointwise

/-- Replacing each deleted summand preserves the number of summands and lowers
their sum by one step for each replacement. -/
private theorem replace_summands {A B : Set ℕ} {d : ℕ}
    (hreplace : ∀ b ∈ B, d ≤ b ∧ b - d ∈ A \ B) {k n : ℕ}
    (hn : n ∈ k • A) :
    ∃ u r : ℕ, u ∈ k • (A \ B) ∧ r ≤ k ∧ u + r * d = n := by
  classical
  induction k generalizing n with
  | zero =>
    exact ⟨n, 0, by simpa only [zero_nsmul] using hn, le_rfl, by simp⟩
  | succ k ih =>
    rw [succ_nsmul] at hn
    obtain ⟨v, hv, b, hb, rfl⟩ := Set.mem_add.mp hn
    obtain ⟨u, r, hu, hr, he⟩ := ih hv
    by_cases hbB : b ∈ B
    · obtain ⟨hdb, hmem⟩ := hreplace b hbB
      refine ⟨u + (b - d), r + 1, ?_, Nat.succ_le_succ hr, ?_⟩
      · rw [succ_nsmul]
        exact Set.add_mem_add hu hmem
      · rw [Nat.add_mul, Nat.one_mul]
        omega
    · refine ⟨u + b, r, ?_, hr.trans (Nat.le_succ k), by omega⟩
      rw [succ_nsmul]
      exact Set.add_mem_add hu ⟨hb, hbB⟩

/-- A progression and infinitely many pairs with the same step allow an
infinite deletion at order one higher. -/
theorem progression_deletion {k a d : ℕ} {A : Set ℕ}
    (hA : A.IsAsymptoticAddBasisOfOrder k) (hd : 0 < d)
    (hprog : ∀ r ≤ k, a + r * d ∈ A)
    (hpairs : {b : ℕ | d ≤ b ∧ b ∈ A ∧ b - d ∈ A}.Infinite) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder (k + 1) := by
  classical
  let pairs : Set ℕ := {b | d ≤ b ∧ b ∈ A ∧ b - d ∈ A}
  let _ : Infinite pairs := Set.infinite_coe_iff.mpr hpairs
  let color (b : pairs) : Fin (d + 1) := ⟨b.val % (d + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber color
  let fiber : Set ℕ := {b | b ∈ pairs ∧ b % (d + 1) = c.val}
  have hfiber : fiber.Infinite := by
    have hc' : (color ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc
    have himage := hc'.image (Subtype.val_injective : Function.Injective (Subtype.val : pairs → ℕ)).injOn
    refine himage.mono ?_
    rintro _ ⟨b, hb, rfl⟩
    have hbcolor : color b = c := Set.mem_singleton_iff.mp hb
    exact ⟨b.property, congrArg Fin.val hbcolor⟩
  let B : Set ℕ := fiber \ Set.Iic (a + k * d)
  have hinf : B.Infinite := hfiber.sdiff (Set.finite_le_nat _)
  have hBA : B ⊆ A := fun _ hb => hb.1.1.2.1
  have hreplace (b : ℕ) (hb : b ∈ B) : d ≤ b ∧ b - d ∈ A \ B := by
    have hp : d ≤ b ∧ b ∈ A ∧ b - d ∈ A := hb.1.1
    refine ⟨hp.1, hp.2.2, ?_⟩
    intro hbad
    have hmod : Nat.ModEq (d + 1) (b - d + d) (b - d) := by
      change (b - d + d) % (d + 1) = (b - d) % (d + 1)
      rw [Nat.sub_add_cancel hp.1]
      exact hb.1.2.trans hbad.1.2.symm
    have hdiv : d + 1 ∣ d := Nat.add_modEq_left_iff.mp hmod
    have hle := Nat.le_of_dvd hd hdiv
    omega
  refine ⟨B, hBA, hinf, Set.isAsymptoticAddBasisOfOrder_iff_atTop.mpr ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Set.isAsymptoticAddBasisOfOrder_iff_atTop.mp hA)
  refine eventually_atTop.mpr ⟨N + a, fun n hn => ?_⟩
  obtain ⟨u, r, hu, hr, he⟩ := replace_summands hreplace (hN (n - a) (by omega))
  have happend : a + r * d ∈ A \ B := by
    refine ⟨hprog r hr, fun hb => hb.2 ?_⟩
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d hr) a
  have heq : u + (a + r * d) = n := by omega
  rw [succ_nsmul, ← heq]
  exact Set.add_mem_add hu happend

end Erdos881FiniteDeletion

namespace Erdos881FiniteDeletion

open Filter
open scoped Pointwise

/-- Uniform finite deletions are equivalent to the existence of an infinite
deletion preserving the same order. -/
theorem uniformFiniteDeletions_iff {A : Set ℕ} {h : ℕ} :
    (∃ C : Set ℕ, C ⊆ A ∧ C.Infinite ∧
      ∀ r : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ C → F.card ≤ r →
          n ∈ h • (A \ (↑F : Set ℕ))) ↔
      ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder h := by
  constructor
  · rintro ⟨C, hCA, hC, huniform⟩
    have ⟨B, hBC, hB, hBasis⟩ :=
      Erdos881Deletion.exists_infinite_deletion hC huniform
        (fun hST hn => mem_nsmul_of_le_bounded_subset hn hST)
    exact ⟨B, hBC.trans hCA, hB, hBasis⟩
  · rintro ⟨B, hBA, hB, hBasis⟩
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (Set.isAsymptoticAddBasisOfOrder_iff_atTop.mp hBasis)
    refine ⟨B, hBA, hB, fun _ => ⟨N, fun n hn F hFB _ => ?_⟩⟩
    exact mem_nsmul_of_le_bounded_subset (hN n hn)
      (fun x hx _ => ⟨hx.1, fun hxF => hx.2 (hFB hxF)⟩)

end Erdos881FiniteDeletion


namespace OMA.R_Erdos881_erdos_881_R1_H2_R1

open Erdos881FiniteDeletion
open scoped Pointwise

/-- The uniform finite deletion criterion for order two when there are no
replacement progressions. -/
def H1 : Prop :=
  ∀ A : Set ℕ, Erdos881.IsMinimalAsymptoticAddBasisOfOrder 2 A →
    ¬ (∃ a d : ℕ, 0 < d ∧ (∀ r ≤ 2, a + r * d ∈ A) ∧
      {b : ℕ | d ≤ b ∧ b ∈ A ∧ b - d ∈ A}.Infinite) →
    (∃ C : Set ℕ, C ⊆ A ∧ C.Infinite ∧
      ∀ r : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ C → F.card ≤ r →
          n ∈ (3 : ℕ) • (A \ (↑F : Set ℕ)))

/-- The uniform finite deletion criterion for higher orders when there are no
replacement progressions. -/
def H2 : Prop :=
  ∀ (k : ℕ) (A : Set ℕ), Erdos881.IsMinimalAsymptoticAddBasisOfOrder k A → 3 ≤ k →
    ¬ (∃ a d : ℕ, 0 < d ∧ (∀ r ≤ k, a + r * d ∈ A) ∧
      {b : ℕ | d ≤ b ∧ b ∈ A ∧ b - d ∈ A}.Infinite) →
    (∃ C : Set ℕ, C ⊆ A ∧ C.Infinite ∧
      ∀ r : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ C → F.card ≤ r →
          n ∈ (k + 1) • (A \ (↑F : Set ℕ)))

theorem main : H1 → H2 → OMA.R_Erdos881_erdos_881_R1.H2 := by
  classical
  intro h2 hlarge k A hA hk
  by_cases hprog : (∃ a d : ℕ, 0 < d ∧ (∀ r ≤ k, a + r * d ∈ A) ∧
      {b : ℕ | d ≤ b ∧ b ∈ A ∧ b - d ∈ A}.Infinite)
  · obtain ⟨a, d, hd, hap, hpairs⟩ := hprog
    exact progression_deletion hA.1 hd hap hpairs
  · apply uniformFiniteDeletions_iff.mp
    by_cases horder : k = 2
    · subst k
      exact h2 A hA hprog
    · exact hlarge k A hA (by omega) hprog

end OMA.R_Erdos881_erdos_881_R1_H2_R1

