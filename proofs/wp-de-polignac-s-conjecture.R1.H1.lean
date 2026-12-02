import OMAReductions.R_wp_de_polignac_s_conjecture_R1

-- Step wp-de-polignac-s-conjecture.R1.H1: hypothesis H1 of reduction wp-de-polignac-s-conjecture.R1
-- Credit: @Ho2ru
-- H1 := (∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p % 2 = 1 ∧ p.Prime ∧ (p + 2 * k).Prime ∧     ∀ j : ℕ, 1 ≤ j → j < k → ¬ (p + 2 * j).Prime) →   (∀ n : ℕ, 0 < n → Even n →     {p : ℕ | p.Prime ∧ (p + n).Prime ∧ ∀ q : ℕ, p < q → q < p + n → ¬ q.Prime}.Infinite)

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro witnesses n hn heven
  obtain ⟨k, hk⟩ := heven
  have hgap : n = 2 * k := by omega
  have hkPos : 1 ≤ k := by omega
  rw [hgap]
  apply Set.infinite_of_forall_exists_gt
  intro bound
  obtain ⟨p, hpBound, hpOdd, hpPrime, hpEnd, hInterior⟩ :=
    witnesses k hkPos (max (bound + 1) 3)
  have hpAbove : bound + 1 ≤ p := (le_max_left _ _).trans hpBound
  have hpLarge : 3 ≤ p := (le_max_right _ _).trans hpBound
  refine ⟨p, ⟨hpPrime, hpEnd, ?_⟩, by omega⟩
  intro q hpq hqEnd hqPrime
  have hqOdd : q % 2 = 1 := hqPrime.eq_two_or_odd.resolve_left (by omega)
  let j := (q - p) / 2
  have hqOffset : p + 2 * j = q := by
    dsimp [j]
    omega
  have hjPos : 1 ≤ j := by omega
  have hjLt : j < k := by omega
  exact hInterior j hjPos hjLt (hqOffset.symm ▸ hqPrime)

