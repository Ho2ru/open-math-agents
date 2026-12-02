import OMAReductions.R_wpc_omv_conjecture_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Step wpc-omv-conjecture.R1.H1: hypothesis H1 of reduction wpc-omv-conjecture.R1
-- Credit: @Ho2ru
-- H1 := (∀ k : ℕ,     ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (N₀ : ℕ),       (∀ n : ℕ, N₀ ≤ n → (T n : ℝ) ≤ (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))) ∧       SolvesOMvInTime alg T) →   (∀ ε : ℝ, 0 < ε →     ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (C : ℝ),       0 < C ∧       (∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε)) ∧       SolvesOMvInTime alg T)

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1.H1 := by
  intro hNoDiscrete ε hε hCounterexample
  obtain ⟨alg, T, C, _, hRuntime, hSolves⟩ := hCounterexample
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let slack : ℝ := ε - 1 / ((k : ℝ) + 1)
  have hSlack : 0 < slack := sub_pos.mpr hk
  have hGrowth : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ slack) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hSlack).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hGrowth C
  apply hNoDiscrete k
  refine ⟨alg, T, max N 1, ?_, hSolves⟩
  intro n hn
  have hnOne : 1 ≤ n := (le_max_right N 1).trans hn
  have hnPos : 0 < n := by omega
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hnPos
  have hConstant : C ≤ (n : ℝ) ^ slack := hN n ((le_max_left N 1).trans hn)
  have hExponent : slack + (3 - ε) = 3 - 1 / ((k : ℝ) + 1) := by
    dsimp [slack]
    ring
  calc
    (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε) := hRuntime n hnPos
    _ ≤ (n : ℝ) ^ slack * (n : ℝ) ^ (3 - ε) :=
      mul_le_mul_of_nonneg_right hConstant (Real.rpow_nonneg hnReal.le _)
    _ = (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1)) := by
      rw [← Real.rpow_add hnReal, hExponent]

