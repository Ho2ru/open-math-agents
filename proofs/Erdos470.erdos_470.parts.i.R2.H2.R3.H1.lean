import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R3
import Mathlib

/-!
A finite set of divisors of an odd number cannot sum to two.
Each chosen divisor would have to be odd and at most two, so the
set would lie in the singleton containing one.

Credit: @Ho2ru.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.H1 := by
  intro n hn s hs hsum
  have hsmall : s ⊆ ({1} : Finset ℕ) := by
    intro d hd
    have hdiv : d ∣ n := Nat.dvd_of_mem_divisors (hs hd)
    have hodd : Odd d := by
      apply Nat.not_even_iff_odd.mp
      intro heven
      exact (Nat.not_even_iff_odd.mpr hn)
        (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp heven).trans hdiv))
    have hle : d ≤ ∑ x ∈ s, x :=
      Finset.single_le_sum (fun x _ => Nat.zero_le x) hd
    rw [hsum] at hle
    have hmod := Nat.odd_iff.mp hodd
    rw [Finset.mem_singleton]
    omega
  have hbound : (∑ d ∈ s, d) ≤ 1 := calc
    _ ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsmall (fun d _ _ => Nat.zero_le d)
    _ = 1 := by simp
  omega
