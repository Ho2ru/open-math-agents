import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

import Mathlib

/-! Elementary constraints on finite centerless groups with the coprime power conjugacy property. -/


namespace ClassSizeCore

theorem odd_factor_and_order (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (hc : Subgroup.center G = ⊥) (hEven : Even (Nat.card G)) :
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G) ∧ 6 ≤ Nat.card G := by
  have hOddFactor : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G := by
    by_contra hnone
    have hsupport : (Nat.card G).primeFactors ⊆ (2 : ℕ).primeFactors := by
      intro p hp
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      rcases hprime.eq_two_or_odd' with rfl | hodd
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩
      · exact (hnone ⟨p, hprime, hodd, hdvd⟩).elim
    have hgroup : IsPGroup 2 G :=
      (isPGroup_iff_primeFactors_card_subset (p := 2) (G := G) (by decide)).mpr hsupport
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcenter := hgroup.bot_lt_center
    rw [hc] at hcenter
    exact (lt_irrefl (⊥ : Subgroup G)) hcenter
  refine ⟨hOddFactor, ?_⟩
  obtain ⟨p, hp, hodd, hpdiv⟩ := hOddFactor
  have hpne : p ≠ 2 := fun he => (by decide : ¬ Odd (2 : ℕ)) (he ▸ hodd)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hpne.symm
  have hdiv : 2 * p ∣ Nat.card G := hcop.mul_dvd_of_dvd_of_dvd hEven.two_dvd hpdiv
  exact (Nat.mul_le_mul_left 2 hp3).trans (Nat.le_of_dvd Nat.card_pos hdiv)

end ClassSizeCore

namespace ClassSizeCore

/-- A nontrivial group with trivial center has a noncommuting pair. -/
theorem noncommuting_pair (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (hc : Subgroup.center G = ⊥) : ∃ g h : G, g * h ≠ h * g := by
  classical
  by_contra! hcomm
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hcentral : g ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun h => hcomm h g
  exact hg (by simpa only [hc, Subgroup.mem_bot] using hcentral)

/-- Conjugacy to all coprime powers includes conjugacy to the inverse. -/
theorem conjugate_inverse (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (hconj : ∀ (x : G) (n : ℕ), (Nat.card G).Coprime n → IsConj x (x ^ n)) :
    ∀ x : G, IsConj x x⁻¹ := by
  intro x
  have hcard : 0 < Nat.card G := Nat.card_pos
  have hpred : Nat.card G - 1 + 1 = Nat.card G := Nat.sub_add_cancel (by omega)
  have hcop : (Nat.card G).Coprime (Nat.card G - 1) := by
    simpa only [hpred] using
      (show (Nat.card G - 1 + 1).Coprime (Nat.card G - 1) by simp)
  have hinv : x ^ (Nat.card G - 1) = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, hpred]
    exact pow_card_eq_one'
  simpa only [hinv] using hconj x (Nat.card G - 1) hcop

end ClassSizeCore

theorem OMA.solution :
    OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1 := by
  intro hclassify G group finite nontrivial hDistinct hConj hCenter hEven
  obtain ⟨hOdd, hOrder⟩ := ClassSizeCore.odd_factor_and_order G hCenter hEven
  exact hclassify G hDistinct hConj hCenter hEven hOrder hOdd
    (ClassSizeCore.noncommuting_pair G hCenter) (ClassSizeCore.conjugate_inverse G hConj)
