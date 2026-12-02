import OMAReductions.R_mo_181683_R2

/-!
For every defect h from 1 to 2048, a prime-power product accounts for every
divisor of the absolute quartic difference. Each row checks the full list
of divisors against the remaining arithmetic. At h = 3 the quadratic bound
restricts the gap to 2 through 49, which the kernel checks directly.

The desk note by @autoashandrew identified the finite enumeration and
reported the prior numerical verification. Credit: @Ho2ru.
-/

-- uses note #881312


namespace MO181683

/-- The natural number represented by a list of prime powers. -/
def factorProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * factorProduct rest

/-- Enumerate divisors by choosing one exponent for each listed prime power. -/
def divisorList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
      (divisorList rest).flatMap fun d =>
        (List.range (e + 1)).map fun k => p ^ k * d

/-- Completeness and soundness of enumeration. The primes need not be distinct. -/
theorem mem_divisorList_iff {fs : List (ℕ × ℕ)}
    (hprime : ∀ pe ∈ fs, pe.1.Prime) {d : ℕ} :
    d ∈ divisorList fs ↔ d ∣ factorProduct fs := by
  induction fs generalizing d with
  | nil => simp [divisorList, factorProduct]
  | cons factor rest ih =>
      obtain ⟨p, e⟩ := factor
      have hp : p.Prime := hprime (p, e) (by simp)
      have hrest : ∀ pe ∈ rest, pe.1.Prime :=
        fun pe hpe => hprime pe (List.mem_cons_of_mem _ hpe)
      simp only [divisorList, factorProduct]
      constructor
      · intro hd
        obtain ⟨v, hv, hmap⟩ := List.mem_flatMap.mp hd
        obtain ⟨k, hk, hkd⟩ := List.mem_map.mp hmap
        have hke : k ≤ e := Nat.le_of_lt_succ (List.mem_range.mp hk)
        refine Nat.dvd_mul.mpr ⟨p ^ k, v, ?_, (ih hrest).mp hv, hkd⟩
        exact (Nat.dvd_prime_pow hp).mpr ⟨k, hke, rfl⟩
      · intro hd
        obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hd
        obtain ⟨k, hke, rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
        refine List.mem_flatMap.mpr ⟨v, (ih hrest).mpr hv, ?_⟩
        exact List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hke), huv⟩

end MO181683
namespace DefectFinite

/-- The explicit finite search at a given defect. -/
def safe (h : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → 2 * d < 11 * h ^ 2 →
    3 * d + h ∣ Int.natAbs ((h : ℤ) ^ 4 - 81) →
    2 * d + h ∣ Int.natAbs ((h : ℤ) ^ 4 - 16) →
    ¬ (4 * (3 * d + h) ^ 2 * (2 * d + h) ∣ d ^ 4 - 1)

private def primeFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | pe :: tail => pe.1.Prime ∧ primeFactors tail

private theorem prime_of_certificate (fs : List (ℕ × ℕ)) :
    primeFactors fs → ∀ pe ∈ fs, pe.1.Prime := by
  induction fs with
  | nil => simp
  | cons head tail ih =>
    intro hs pe hp
    have hh : head.1.Prime ∧ primeFactors tail := hs
    rcases List.mem_cons.mp hp with rfl | ht
    · exact hh.1
    · exact ih hh.2 pe ht

private def rejectsDivisor (h r : ℕ) : Bool :=
  let d := (r - h) / 3
  !(decide (r = 3 * d + h ∧ 2 ≤ d ∧ 2 * d < 11 * h ^ 2 ∧
    (2 * d + h) ∣ Int.natAbs ((h : ℤ) ^ 4 - 16) ∧
    4 * (3 * d + h) ^ 2 * (2 * d + h) ∣ d ^ 4 - 1))

private def checkRow (h : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (MO181683.factorProduct fs = Int.natAbs ((h : ℤ) ^ 4 - 81)) &&
    (MO181683.divisorList fs).all (rejectsDivisor h)

private theorem safe_of_check (h : ℕ) (fs : List (ℕ × ℕ)) (hp : primeFactors fs)
    (hc : checkRow h fs = true) : safe h := by
  rw [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hfactor, hall⟩ := hc
  intro d hd hbound hr hs hbad
  have hrDvd : 3 * d + h ∣ MO181683.factorProduct fs := by
    rw [hfactor]
    exact hr
  have hrMem : 3 * d + h ∈ MO181683.divisorList fs :=
    (MO181683.mem_divisorList_iff (prime_of_certificate fs hp)).mpr hrDvd
  have hreject := (List.all_eq_true.mp hall) (3 * d + h) hrMem
  simp [rejectsDivisor, hd, hbound, hs, hbad] at hreject

end DefectFinite

namespace DefectFinite

/-- For defect three, the quadratic bound leaves a short interval of gaps. -/
private theorem exceptional (d : ℤ) (hd : 2 ≤ d) (hbound : 2 * d < 11 * (3 : ℤ) ^ 2) :
    ¬ (4 * (3 * d + 3) ^ 2 * (2 * d + 3) ∣ d ^ 4 - 1) := by
  norm_num at hbound
  have hlarge : d ≤ 49 := by omega
  interval_cases d <;> decide +kernel

/-- Convert the nonexceptional natural-number certificate to the exact integer target. -/
theorem integerBridge
    (hNat : ∀ h d : ℕ, 1 ≤ h → h ≤ 2048 → h ≠ 3 → 2 ≤ d →
      2 * d < 11 * h ^ 2 →
      3 * d + h ∣ Int.natAbs ((h : ℤ) ^ 4 - 81) →
      2 * d + h ∣ Int.natAbs ((h : ℤ) ^ 4 - 16) →
      ¬ (4 * (3 * d + h) ^ 2 * (2 * d + h) ∣ d ^ 4 - 1)) :
    OMA.R_mo_181683_R2.H1 := by
  intro h d hlo hhi hd hbound hr hs hquartic
  lift h to ℕ using (by omega : 0 ≤ h)
  lift d to ℕ using (by omega : 0 ≤ d)
  by_cases h3 : h = 3
  · subst h
    exact exceptional d hd hbound hquartic
  have hloNat : 1 ≤ h := by exact_mod_cast hlo
  have hhiNat : h ≤ 2048 := by exact_mod_cast hhi
  have hdNat : 2 ≤ d := by exact_mod_cast hd
  have hboundNat : 2 * d < 11 * h ^ 2 := by exact_mod_cast hbound
  have hrNat : 3 * d + h ∣ Int.natAbs ((h : ℤ) ^ 4 - 81) := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using (Int.dvd_natAbs.mpr hr)
  have hsNat : 2 * d + h ∣ Int.natAbs ((h : ℤ) ^ 4 - 16) := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using (Int.dvd_natAbs.mpr hs)
  have hpow : 1 ≤ d ^ 4 := Nat.succ_le_of_lt (pow_pos (by omega : 0 < d) 4)
  have hquarticNat : 4 * (3 * d + h) ^ 2 * (2 * d + h) ∣ d ^ 4 - 1 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_sub hpow]
    push_cast
    exact hquartic
  exact hNat h d hloNat hhiNat h3 hdNat hboundNat hrNat hsNat hquarticNat

end DefectFinite
namespace DefectFinite

set_option maxRecDepth 10000 in
private theorem prime_2 : Nat.Prime 2 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3 : Nat.Prime 3 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5 : Nat.Prime 5 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7 : Nat.Prime 7 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11 : Nat.Prime 11 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13 : Nat.Prime 13 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17 : Nat.Prime 17 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19 : Nat.Prime 19 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_23 : Nat.Prime 23 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_29 : Nat.Prime 29 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_31 : Nat.Prime 31 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_37 : Nat.Prime 37 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_41 : Nat.Prime 41 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_43 : Nat.Prime 43 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_47 : Nat.Prime 47 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_53 : Nat.Prime 53 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_59 : Nat.Prime 59 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_61 : Nat.Prime 61 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_67 : Nat.Prime 67 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_71 : Nat.Prime 71 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_73 : Nat.Prime 73 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_79 : Nat.Prime 79 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_83 : Nat.Prime 83 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_89 : Nat.Prime 89 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_97 : Nat.Prime 97 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_101 : Nat.Prime 101 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_103 : Nat.Prime 103 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_107 : Nat.Prime 107 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_109 : Nat.Prime 109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_113 : Nat.Prime 113 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_127 : Nat.Prime 127 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_131 : Nat.Prime 131 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_137 : Nat.Prime 137 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_139 : Nat.Prime 139 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_149 : Nat.Prime 149 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_151 : Nat.Prime 151 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_157 : Nat.Prime 157 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_163 : Nat.Prime 163 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_167 : Nat.Prime 167 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_173 : Nat.Prime 173 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_179 : Nat.Prime 179 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_181 : Nat.Prime 181 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_191 : Nat.Prime 191 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_193 : Nat.Prime 193 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_197 : Nat.Prime 197 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_199 : Nat.Prime 199 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_211 : Nat.Prime 211 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_223 : Nat.Prime 223 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_227 : Nat.Prime 227 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_229 : Nat.Prime 229 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_233 : Nat.Prime 233 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_239 : Nat.Prime 239 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_241 : Nat.Prime 241 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_251 : Nat.Prime 251 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_257 : Nat.Prime 257 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_263 : Nat.Prime 263 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_269 : Nat.Prime 269 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_271 : Nat.Prime 271 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_277 : Nat.Prime 277 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_281 : Nat.Prime 281 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_283 : Nat.Prime 283 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_293 : Nat.Prime 293 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_307 : Nat.Prime 307 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_311 : Nat.Prime 311 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_313 : Nat.Prime 313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_317 : Nat.Prime 317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_331 : Nat.Prime 331 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_337 : Nat.Prime 337 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_347 : Nat.Prime 347 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_349 : Nat.Prime 349 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_353 : Nat.Prime 353 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_359 : Nat.Prime 359 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_367 : Nat.Prime 367 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_373 : Nat.Prime 373 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_379 : Nat.Prime 379 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_383 : Nat.Prime 383 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_389 : Nat.Prime 389 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_397 : Nat.Prime 397 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_401 : Nat.Prime 401 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_409 : Nat.Prime 409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_419 : Nat.Prime 419 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_421 : Nat.Prime 421 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_431 : Nat.Prime 431 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_433 : Nat.Prime 433 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_439 : Nat.Prime 439 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_443 : Nat.Prime 443 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_449 : Nat.Prime 449 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_457 : Nat.Prime 457 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_461 : Nat.Prime 461 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_463 : Nat.Prime 463 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_467 : Nat.Prime 467 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_479 : Nat.Prime 479 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_487 : Nat.Prime 487 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_491 : Nat.Prime 491 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_499 : Nat.Prime 499 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_503 : Nat.Prime 503 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_509 : Nat.Prime 509 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_521 : Nat.Prime 521 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_523 : Nat.Prime 523 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_541 : Nat.Prime 541 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_547 : Nat.Prime 547 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_557 : Nat.Prime 557 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_563 : Nat.Prime 563 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_569 : Nat.Prime 569 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_571 : Nat.Prime 571 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_577 : Nat.Prime 577 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_587 : Nat.Prime 587 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_593 : Nat.Prime 593 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_599 : Nat.Prime 599 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_601 : Nat.Prime 601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_607 : Nat.Prime 607 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_613 : Nat.Prime 613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_617 : Nat.Prime 617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_619 : Nat.Prime 619 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_631 : Nat.Prime 631 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_641 : Nat.Prime 641 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_643 : Nat.Prime 643 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_647 : Nat.Prime 647 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_653 : Nat.Prime 653 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_659 : Nat.Prime 659 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_661 : Nat.Prime 661 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_673 : Nat.Prime 673 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_677 : Nat.Prime 677 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_683 : Nat.Prime 683 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_691 : Nat.Prime 691 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_701 : Nat.Prime 701 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_709 : Nat.Prime 709 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_719 : Nat.Prime 719 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_727 : Nat.Prime 727 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_733 : Nat.Prime 733 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_739 : Nat.Prime 739 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_743 : Nat.Prime 743 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_751 : Nat.Prime 751 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_757 : Nat.Prime 757 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_761 : Nat.Prime 761 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_769 : Nat.Prime 769 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_773 : Nat.Prime 773 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_787 : Nat.Prime 787 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_797 : Nat.Prime 797 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_809 : Nat.Prime 809 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_811 : Nat.Prime 811 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_821 : Nat.Prime 821 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_823 : Nat.Prime 823 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_827 : Nat.Prime 827 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_829 : Nat.Prime 829 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_839 : Nat.Prime 839 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_853 : Nat.Prime 853 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_857 : Nat.Prime 857 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_859 : Nat.Prime 859 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_863 : Nat.Prime 863 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_877 : Nat.Prime 877 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_881 : Nat.Prime 881 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_883 : Nat.Prime 883 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_887 : Nat.Prime 887 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_907 : Nat.Prime 907 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_911 : Nat.Prime 911 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_919 : Nat.Prime 919 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_929 : Nat.Prime 929 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_937 : Nat.Prime 937 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_941 : Nat.Prime 941 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_947 : Nat.Prime 947 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_953 : Nat.Prime 953 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_967 : Nat.Prime 967 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_971 : Nat.Prime 971 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_977 : Nat.Prime 977 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_983 : Nat.Prime 983 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_991 : Nat.Prime 991 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_997 : Nat.Prime 997 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1009 : Nat.Prime 1009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1013 : Nat.Prime 1013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1019 : Nat.Prime 1019 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1021 : Nat.Prime 1021 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1031 : Nat.Prime 1031 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1033 : Nat.Prime 1033 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1039 : Nat.Prime 1039 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1049 : Nat.Prime 1049 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1051 : Nat.Prime 1051 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1061 : Nat.Prime 1061 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1063 : Nat.Prime 1063 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1069 : Nat.Prime 1069 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1087 : Nat.Prime 1087 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1091 : Nat.Prime 1091 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1093 : Nat.Prime 1093 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1097 : Nat.Prime 1097 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1103 : Nat.Prime 1103 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1109 : Nat.Prime 1109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1117 : Nat.Prime 1117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1123 : Nat.Prime 1123 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1129 : Nat.Prime 1129 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1151 : Nat.Prime 1151 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1153 : Nat.Prime 1153 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1163 : Nat.Prime 1163 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1171 : Nat.Prime 1171 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1181 : Nat.Prime 1181 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1187 : Nat.Prime 1187 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1193 : Nat.Prime 1193 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1201 : Nat.Prime 1201 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1213 : Nat.Prime 1213 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1217 : Nat.Prime 1217 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1223 : Nat.Prime 1223 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1229 : Nat.Prime 1229 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1231 : Nat.Prime 1231 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1237 : Nat.Prime 1237 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1249 : Nat.Prime 1249 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1259 : Nat.Prime 1259 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1277 : Nat.Prime 1277 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1279 : Nat.Prime 1279 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1283 : Nat.Prime 1283 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1289 : Nat.Prime 1289 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1291 : Nat.Prime 1291 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1297 : Nat.Prime 1297 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1301 : Nat.Prime 1301 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1303 : Nat.Prime 1303 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1307 : Nat.Prime 1307 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1319 : Nat.Prime 1319 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1321 : Nat.Prime 1321 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1327 : Nat.Prime 1327 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1361 : Nat.Prime 1361 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1367 : Nat.Prime 1367 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1373 : Nat.Prime 1373 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1381 : Nat.Prime 1381 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1399 : Nat.Prime 1399 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1409 : Nat.Prime 1409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1423 : Nat.Prime 1423 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1427 : Nat.Prime 1427 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1429 : Nat.Prime 1429 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1433 : Nat.Prime 1433 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1439 : Nat.Prime 1439 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1447 : Nat.Prime 1447 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1451 : Nat.Prime 1451 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1453 : Nat.Prime 1453 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1459 : Nat.Prime 1459 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1471 : Nat.Prime 1471 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1481 : Nat.Prime 1481 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1483 : Nat.Prime 1483 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1487 : Nat.Prime 1487 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1489 : Nat.Prime 1489 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1493 : Nat.Prime 1493 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1499 : Nat.Prime 1499 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1511 : Nat.Prime 1511 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1523 : Nat.Prime 1523 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1531 : Nat.Prime 1531 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1543 : Nat.Prime 1543 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1549 : Nat.Prime 1549 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1553 : Nat.Prime 1553 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1559 : Nat.Prime 1559 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1567 : Nat.Prime 1567 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1571 : Nat.Prime 1571 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1579 : Nat.Prime 1579 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1583 : Nat.Prime 1583 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1597 : Nat.Prime 1597 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1601 : Nat.Prime 1601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1607 : Nat.Prime 1607 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1609 : Nat.Prime 1609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1613 : Nat.Prime 1613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1619 : Nat.Prime 1619 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1621 : Nat.Prime 1621 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1627 : Nat.Prime 1627 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1637 : Nat.Prime 1637 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1657 : Nat.Prime 1657 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1663 : Nat.Prime 1663 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1667 : Nat.Prime 1667 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1669 : Nat.Prime 1669 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1693 : Nat.Prime 1693 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1697 : Nat.Prime 1697 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1699 : Nat.Prime 1699 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1709 : Nat.Prime 1709 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1721 : Nat.Prime 1721 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1723 : Nat.Prime 1723 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1733 : Nat.Prime 1733 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1741 : Nat.Prime 1741 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1747 : Nat.Prime 1747 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1753 : Nat.Prime 1753 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1759 : Nat.Prime 1759 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1777 : Nat.Prime 1777 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1783 : Nat.Prime 1783 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1787 : Nat.Prime 1787 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1789 : Nat.Prime 1789 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1801 : Nat.Prime 1801 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1811 : Nat.Prime 1811 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1823 : Nat.Prime 1823 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1831 : Nat.Prime 1831 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1847 : Nat.Prime 1847 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1861 : Nat.Prime 1861 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1867 : Nat.Prime 1867 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1871 : Nat.Prime 1871 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1873 : Nat.Prime 1873 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1877 : Nat.Prime 1877 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1879 : Nat.Prime 1879 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1889 : Nat.Prime 1889 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1901 : Nat.Prime 1901 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1907 : Nat.Prime 1907 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1913 : Nat.Prime 1913 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1931 : Nat.Prime 1931 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1933 : Nat.Prime 1933 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1949 : Nat.Prime 1949 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1951 : Nat.Prime 1951 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1973 : Nat.Prime 1973 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1979 : Nat.Prime 1979 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1987 : Nat.Prime 1987 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1993 : Nat.Prime 1993 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1997 : Nat.Prime 1997 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1999 : Nat.Prime 1999 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2003 : Nat.Prime 2003 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2011 : Nat.Prime 2011 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2017 : Nat.Prime 2017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2027 : Nat.Prime 2027 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2029 : Nat.Prime 2029 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2039 : Nat.Prime 2039 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2053 : Nat.Prime 2053 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2069 : Nat.Prime 2069 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2081 : Nat.Prime 2081 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2089 : Nat.Prime 2089 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2113 : Nat.Prime 2113 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2129 : Nat.Prime 2129 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2137 : Nat.Prime 2137 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2141 : Nat.Prime 2141 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2153 : Nat.Prime 2153 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2161 : Nat.Prime 2161 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2213 : Nat.Prime 2213 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2221 : Nat.Prime 2221 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2237 : Nat.Prime 2237 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2269 : Nat.Prime 2269 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2273 : Nat.Prime 2273 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2281 : Nat.Prime 2281 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2293 : Nat.Prime 2293 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2297 : Nat.Prime 2297 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2309 : Nat.Prime 2309 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2333 : Nat.Prime 2333 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2341 : Nat.Prime 2341 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2357 : Nat.Prime 2357 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2377 : Nat.Prime 2377 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2381 : Nat.Prime 2381 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2389 : Nat.Prime 2389 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2393 : Nat.Prime 2393 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2417 : Nat.Prime 2417 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2437 : Nat.Prime 2437 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2441 : Nat.Prime 2441 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2473 : Nat.Prime 2473 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2477 : Nat.Prime 2477 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2521 : Nat.Prime 2521 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2549 : Nat.Prime 2549 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2557 : Nat.Prime 2557 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2593 : Nat.Prime 2593 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2609 : Nat.Prime 2609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2617 : Nat.Prime 2617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2621 : Nat.Prime 2621 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2633 : Nat.Prime 2633 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2657 : Nat.Prime 2657 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2677 : Nat.Prime 2677 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2689 : Nat.Prime 2689 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2693 : Nat.Prime 2693 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2713 : Nat.Prime 2713 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2729 : Nat.Prime 2729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2741 : Nat.Prime 2741 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2749 : Nat.Prime 2749 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2753 : Nat.Prime 2753 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2777 : Nat.Prime 2777 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2789 : Nat.Prime 2789 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2797 : Nat.Prime 2797 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2801 : Nat.Prime 2801 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2833 : Nat.Prime 2833 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2837 : Nat.Prime 2837 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2857 : Nat.Prime 2857 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2861 : Nat.Prime 2861 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2897 : Nat.Prime 2897 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2909 : Nat.Prime 2909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2917 : Nat.Prime 2917 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2953 : Nat.Prime 2953 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2957 : Nat.Prime 2957 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2969 : Nat.Prime 2969 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3001 : Nat.Prime 3001 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3037 : Nat.Prime 3037 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3041 : Nat.Prime 3041 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3049 : Nat.Prime 3049 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3061 : Nat.Prime 3061 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3089 : Nat.Prime 3089 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3109 : Nat.Prime 3109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3121 : Nat.Prime 3121 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3137 : Nat.Prime 3137 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3169 : Nat.Prime 3169 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3181 : Nat.Prime 3181 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3209 : Nat.Prime 3209 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3217 : Nat.Prime 3217 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3221 : Nat.Prime 3221 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3229 : Nat.Prime 3229 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3253 : Nat.Prime 3253 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3257 : Nat.Prime 3257 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3301 : Nat.Prime 3301 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3313 : Nat.Prime 3313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3329 : Nat.Prime 3329 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3361 : Nat.Prime 3361 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3373 : Nat.Prime 3373 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3389 : Nat.Prime 3389 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3413 : Nat.Prime 3413 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3433 : Nat.Prime 3433 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3449 : Nat.Prime 3449 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3457 : Nat.Prime 3457 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3461 : Nat.Prime 3461 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3469 : Nat.Prime 3469 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3517 : Nat.Prime 3517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3529 : Nat.Prime 3529 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3533 : Nat.Prime 3533 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3541 : Nat.Prime 3541 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3557 : Nat.Prime 3557 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3581 : Nat.Prime 3581 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3593 : Nat.Prime 3593 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3613 : Nat.Prime 3613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3617 : Nat.Prime 3617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3637 : Nat.Prime 3637 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3673 : Nat.Prime 3673 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3677 : Nat.Prime 3677 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3697 : Nat.Prime 3697 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3701 : Nat.Prime 3701 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3709 : Nat.Prime 3709 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3733 : Nat.Prime 3733 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3761 : Nat.Prime 3761 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3769 : Nat.Prime 3769 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3793 : Nat.Prime 3793 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3797 : Nat.Prime 3797 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3821 : Nat.Prime 3821 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3833 : Nat.Prime 3833 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3853 : Nat.Prime 3853 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3877 : Nat.Prime 3877 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3881 : Nat.Prime 3881 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3889 : Nat.Prime 3889 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3917 : Nat.Prime 3917 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3929 : Nat.Prime 3929 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3989 : Nat.Prime 3989 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4001 : Nat.Prime 4001 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4013 : Nat.Prime 4013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4021 : Nat.Prime 4021 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4049 : Nat.Prime 4049 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4057 : Nat.Prime 4057 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4073 : Nat.Prime 4073 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4093 : Nat.Prime 4093 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4129 : Nat.Prime 4129 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4133 : Nat.Prime 4133 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4153 : Nat.Prime 4153 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4157 : Nat.Prime 4157 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4177 : Nat.Prime 4177 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4201 : Nat.Prime 4201 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4217 : Nat.Prime 4217 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4229 : Nat.Prime 4229 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4241 : Nat.Prime 4241 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4253 : Nat.Prime 4253 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4273 : Nat.Prime 4273 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4289 : Nat.Prime 4289 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4297 : Nat.Prime 4297 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4337 : Nat.Prime 4337 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4349 : Nat.Prime 4349 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4357 : Nat.Prime 4357 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4373 : Nat.Prime 4373 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4397 : Nat.Prime 4397 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4409 : Nat.Prime 4409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4421 : Nat.Prime 4421 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4441 : Nat.Prime 4441 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4457 : Nat.Prime 4457 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4481 : Nat.Prime 4481 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4513 : Nat.Prime 4513 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4517 : Nat.Prime 4517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4549 : Nat.Prime 4549 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4597 : Nat.Prime 4597 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4621 : Nat.Prime 4621 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4637 : Nat.Prime 4637 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4649 : Nat.Prime 4649 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4657 : Nat.Prime 4657 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4673 : Nat.Prime 4673 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4721 : Nat.Prime 4721 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4729 : Nat.Prime 4729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4733 : Nat.Prime 4733 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4789 : Nat.Prime 4789 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4793 : Nat.Prime 4793 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4801 : Nat.Prime 4801 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4813 : Nat.Prime 4813 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4817 : Nat.Prime 4817 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4861 : Nat.Prime 4861 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4909 : Nat.Prime 4909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4933 : Nat.Prime 4933 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4957 : Nat.Prime 4957 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4969 : Nat.Prime 4969 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4973 : Nat.Prime 4973 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4993 : Nat.Prime 4993 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5009 : Nat.Prime 5009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5021 : Nat.Prime 5021 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5101 : Nat.Prime 5101 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5113 : Nat.Prime 5113 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5153 : Nat.Prime 5153 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5197 : Nat.Prime 5197 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5209 : Nat.Prime 5209 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5233 : Nat.Prime 5233 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5237 : Nat.Prime 5237 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5281 : Nat.Prime 5281 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5297 : Nat.Prime 5297 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5309 : Nat.Prime 5309 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5381 : Nat.Prime 5381 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5393 : Nat.Prime 5393 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5413 : Nat.Prime 5413 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5417 : Nat.Prime 5417 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5437 : Nat.Prime 5437 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5441 : Nat.Prime 5441 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5449 : Nat.Prime 5449 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5477 : Nat.Prime 5477 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5557 : Nat.Prime 5557 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5573 : Nat.Prime 5573 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5581 : Nat.Prime 5581 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5641 : Nat.Prime 5641 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5653 : Nat.Prime 5653 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5657 : Nat.Prime 5657 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5689 : Nat.Prime 5689 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5701 : Nat.Prime 5701 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5717 : Nat.Prime 5717 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5741 : Nat.Prime 5741 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5857 : Nat.Prime 5857 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5897 : Nat.Prime 5897 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5953 : Nat.Prime 5953 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_5981 : Nat.Prime 5981 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6029 : Nat.Prime 6029 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6037 : Nat.Prime 6037 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6073 : Nat.Prime 6073 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6089 : Nat.Prime 6089 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6101 : Nat.Prime 6101 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6121 : Nat.Prime 6121 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6173 : Nat.Prime 6173 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6197 : Nat.Prime 6197 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6217 : Nat.Prime 6217 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6229 : Nat.Prime 6229 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6257 : Nat.Prime 6257 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6269 : Nat.Prime 6269 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6301 : Nat.Prime 6301 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6317 : Nat.Prime 6317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6329 : Nat.Prime 6329 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6337 : Nat.Prime 6337 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6361 : Nat.Prime 6361 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6373 : Nat.Prime 6373 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6389 : Nat.Prime 6389 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6449 : Nat.Prime 6449 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6473 : Nat.Prime 6473 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6521 : Nat.Prime 6521 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6529 : Nat.Prime 6529 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6577 : Nat.Prime 6577 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6581 : Nat.Prime 6581 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6637 : Nat.Prime 6637 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6661 : Nat.Prime 6661 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6673 : Nat.Prime 6673 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6689 : Nat.Prime 6689 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6701 : Nat.Prime 6701 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6709 : Nat.Prime 6709 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6733 : Nat.Prime 6733 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6737 : Nat.Prime 6737 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6761 : Nat.Prime 6761 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6829 : Nat.Prime 6829 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6841 : Nat.Prime 6841 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6917 : Nat.Prime 6917 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6961 : Nat.Prime 6961 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6977 : Nat.Prime 6977 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_6997 : Nat.Prime 6997 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7013 : Nat.Prime 7013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7057 : Nat.Prime 7057 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7069 : Nat.Prime 7069 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7109 : Nat.Prime 7109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7129 : Nat.Prime 7129 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7177 : Nat.Prime 7177 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7213 : Nat.Prime 7213 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7237 : Nat.Prime 7237 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7253 : Nat.Prime 7253 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7309 : Nat.Prime 7309 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7321 : Nat.Prime 7321 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7333 : Nat.Prime 7333 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7349 : Nat.Prime 7349 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7369 : Nat.Prime 7369 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7393 : Nat.Prime 7393 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7417 : Nat.Prime 7417 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7529 : Nat.Prime 7529 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7541 : Nat.Prime 7541 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7549 : Nat.Prime 7549 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7561 : Nat.Prime 7561 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7621 : Nat.Prime 7621 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7649 : Nat.Prime 7649 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7669 : Nat.Prime 7669 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7673 : Nat.Prime 7673 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7717 : Nat.Prime 7717 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7741 : Nat.Prime 7741 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7753 : Nat.Prime 7753 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7793 : Nat.Prime 7793 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7817 : Nat.Prime 7817 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7829 : Nat.Prime 7829 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7841 : Nat.Prime 7841 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7877 : Nat.Prime 7877 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7933 : Nat.Prime 7933 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7949 : Nat.Prime 7949 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_7993 : Nat.Prime 7993 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8009 : Nat.Prime 8009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8053 : Nat.Prime 8053 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8069 : Nat.Prime 8069 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8089 : Nat.Prime 8089 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8093 : Nat.Prime 8093 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8101 : Nat.Prime 8101 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8161 : Nat.Prime 8161 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8237 : Nat.Prime 8237 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8269 : Nat.Prime 8269 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8273 : Nat.Prime 8273 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8293 : Nat.Prime 8293 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8297 : Nat.Prime 8297 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8353 : Nat.Prime 8353 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8369 : Nat.Prime 8369 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8377 : Nat.Prime 8377 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8389 : Nat.Prime 8389 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8429 : Nat.Prime 8429 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8521 : Nat.Prime 8521 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8573 : Nat.Prime 8573 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8581 : Nat.Prime 8581 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8597 : Nat.Prime 8597 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8713 : Nat.Prime 8713 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8741 : Nat.Prime 8741 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8753 : Nat.Prime 8753 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8761 : Nat.Prime 8761 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8821 : Nat.Prime 8821 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8837 : Nat.Prime 8837 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8849 : Nat.Prime 8849 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8893 : Nat.Prime 8893 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8929 : Nat.Prime 8929 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8941 : Nat.Prime 8941 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_8969 : Nat.Prime 8969 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9161 : Nat.Prime 9161 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9173 : Nat.Prime 9173 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9181 : Nat.Prime 9181 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9209 : Nat.Prime 9209 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9221 : Nat.Prime 9221 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9281 : Nat.Prime 9281 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9293 : Nat.Prime 9293 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9337 : Nat.Prime 9337 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9341 : Nat.Prime 9341 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9349 : Nat.Prime 9349 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9377 : Nat.Prime 9377 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9497 : Nat.Prime 9497 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9601 : Nat.Prime 9601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9613 : Nat.Prime 9613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9629 : Nat.Prime 9629 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9661 : Nat.Prime 9661 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9733 : Nat.Prime 9733 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9749 : Nat.Prime 9749 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9833 : Nat.Prime 9833 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9857 : Nat.Prime 9857 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9941 : Nat.Prime 9941 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_9973 : Nat.Prime 9973 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10009 : Nat.Prime 10009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10037 : Nat.Prime 10037 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10177 : Nat.Prime 10177 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10273 : Nat.Prime 10273 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10321 : Nat.Prime 10321 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10333 : Nat.Prime 10333 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10433 : Nat.Prime 10433 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10453 : Nat.Prime 10453 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10513 : Nat.Prime 10513 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10601 : Nat.Prime 10601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10709 : Nat.Prime 10709 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10729 : Nat.Prime 10729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10733 : Nat.Prime 10733 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10837 : Nat.Prime 10837 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10949 : Nat.Prime 10949 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_10957 : Nat.Prime 10957 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11057 : Nat.Prime 11057 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11117 : Nat.Prime 11117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11161 : Nat.Prime 11161 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11173 : Nat.Prime 11173 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11197 : Nat.Prime 11197 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11257 : Nat.Prime 11257 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11273 : Nat.Prime 11273 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11321 : Nat.Prime 11321 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11329 : Nat.Prime 11329 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11353 : Nat.Prime 11353 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11437 : Nat.Prime 11437 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11489 : Nat.Prime 11489 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11549 : Nat.Prime 11549 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11597 : Nat.Prime 11597 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11633 : Nat.Prime 11633 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11677 : Nat.Prime 11677 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11681 : Nat.Prime 11681 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11701 : Nat.Prime 11701 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11789 : Nat.Prime 11789 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11821 : Nat.Prime 11821 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11909 : Nat.Prime 11909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_11933 : Nat.Prime 11933 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12037 : Nat.Prime 12037 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12041 : Nat.Prime 12041 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12101 : Nat.Prime 12101 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12109 : Nat.Prime 12109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12113 : Nat.Prime 12113 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12197 : Nat.Prime 12197 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12277 : Nat.Prime 12277 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12301 : Nat.Prime 12301 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12329 : Nat.Prime 12329 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12377 : Nat.Prime 12377 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12413 : Nat.Prime 12413 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12497 : Nat.Prime 12497 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12553 : Nat.Prime 12553 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12641 : Nat.Prime 12641 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12713 : Nat.Prime 12713 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12781 : Nat.Prime 12781 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12841 : Nat.Prime 12841 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12889 : Nat.Prime 12889 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12893 : Nat.Prime 12893 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_12917 : Nat.Prime 12917 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13033 : Nat.Prime 13033 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13109 : Nat.Prime 13109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13177 : Nat.Prime 13177 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13313 : Nat.Prime 13313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13381 : Nat.Prime 13381 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13421 : Nat.Prime 13421 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13441 : Nat.Prime 13441 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13457 : Nat.Prime 13457 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13469 : Nat.Prime 13469 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13513 : Nat.Prime 13513 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13553 : Nat.Prime 13553 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13613 : Nat.Prime 13613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13729 : Nat.Prime 13729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13789 : Nat.Prime 13789 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13829 : Nat.Prime 13829 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13913 : Nat.Prime 13913 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_13933 : Nat.Prime 13933 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14009 : Nat.Prime 14009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14153 : Nat.Prime 14153 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14281 : Nat.Prime 14281 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14389 : Nat.Prime 14389 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14401 : Nat.Prime 14401 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14437 : Nat.Prime 14437 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14489 : Nat.Prime 14489 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14533 : Nat.Prime 14533 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14593 : Nat.Prime 14593 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14621 : Nat.Prime 14621 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14653 : Nat.Prime 14653 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14669 : Nat.Prime 14669 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14737 : Nat.Prime 14737 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14797 : Nat.Prime 14797 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14957 : Nat.Prime 14957 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_14969 : Nat.Prime 14969 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15017 : Nat.Prime 15017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15061 : Nat.Prime 15061 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15073 : Nat.Prime 15073 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15161 : Nat.Prime 15161 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15173 : Nat.Prime 15173 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15193 : Nat.Prime 15193 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15217 : Nat.Prime 15217 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15277 : Nat.Prime 15277 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15289 : Nat.Prime 15289 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15313 : Nat.Prime 15313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15329 : Nat.Prime 15329 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15377 : Nat.Prime 15377 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15461 : Nat.Prime 15461 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15497 : Nat.Prime 15497 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15541 : Nat.Prime 15541 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15581 : Nat.Prime 15581 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15761 : Nat.Prime 15761 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15877 : Nat.Prime 15877 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15881 : Nat.Prime 15881 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15937 : Nat.Prime 15937 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_15973 : Nat.Prime 15973 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_16001 : Nat.Prime 16001 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_16229 : Nat.Prime 16229 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_16361 : Nat.Prime 16361 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_16381 : Nat.Prime 16381 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_16649 : Nat.Prime 16649 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_16693 : Nat.Prime 16693 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_16729 : Nat.Prime 16729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_16901 : Nat.Prime 16901 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_16993 : Nat.Prime 16993 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17053 : Nat.Prime 17053 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17117 : Nat.Prime 17117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17209 : Nat.Prime 17209 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17317 : Nat.Prime 17317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17389 : Nat.Prime 17389 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17417 : Nat.Prime 17417 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17489 : Nat.Prime 17489 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17657 : Nat.Prime 17657 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17749 : Nat.Prime 17749 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17761 : Nat.Prime 17761 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17789 : Nat.Prime 17789 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17837 : Nat.Prime 17837 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_17957 : Nat.Prime 17957 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18061 : Nat.Prime 18061 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18169 : Nat.Prime 18169 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18217 : Nat.Prime 18217 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18233 : Nat.Prime 18233 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18313 : Nat.Prime 18313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18341 : Nat.Prime 18341 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18413 : Nat.Prime 18413 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18433 : Nat.Prime 18433 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18457 : Nat.Prime 18457 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18541 : Nat.Prime 18541 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18749 : Nat.Prime 18749 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18869 : Nat.Prime 18869 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_18973 : Nat.Prime 18973 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19013 : Nat.Prime 19013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19121 : Nat.Prime 19121 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19273 : Nat.Prime 19273 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19381 : Nat.Prime 19381 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19469 : Nat.Prime 19469 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19553 : Nat.Prime 19553 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19609 : Nat.Prime 19609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19717 : Nat.Prime 19717 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19753 : Nat.Prime 19753 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19801 : Nat.Prime 19801 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19937 : Nat.Prime 19937 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_19973 : Nat.Prime 19973 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_20161 : Nat.Prime 20161 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_20173 : Nat.Prime 20173 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_20201 : Nat.Prime 20201 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_20341 : Nat.Prime 20341 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_20357 : Nat.Prime 20357 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_20477 : Nat.Prime 20477 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_20521 : Nat.Prime 20521 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_20549 : Nat.Prime 20549 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_20641 : Nat.Prime 20641 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_20849 : Nat.Prime 20849 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_21001 : Nat.Prime 21001 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_21013 : Nat.Prime 21013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_21017 : Nat.Prime 21017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_21317 : Nat.Prime 21317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_21517 : Nat.Prime 21517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_21521 : Nat.Prime 21521 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_21841 : Nat.Prime 21841 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_21997 : Nat.Prime 21997 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_22037 : Nat.Prime 22037 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_22433 : Nat.Prime 22433 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_22501 : Nat.Prime 22501 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_22613 : Nat.Prime 22613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_22741 : Nat.Prime 22741 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_22921 : Nat.Prime 22921 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_23117 : Nat.Prime 23117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_23173 : Nat.Prime 23173 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_23197 : Nat.Prime 23197 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_23293 : Nat.Prime 23293 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_23297 : Nat.Prime 23297 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_23549 : Nat.Prime 23549 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_23609 : Nat.Prime 23609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_23669 : Nat.Prime 23669 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_23789 : Nat.Prime 23789 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_23981 : Nat.Prime 23981 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_24109 : Nat.Prime 24109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_24337 : Nat.Prime 24337 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_24421 : Nat.Prime 24421 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_24469 : Nat.Prime 24469 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_24517 : Nat.Prime 24517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_24781 : Nat.Prime 24781 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_24953 : Nat.Prime 24953 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25057 : Nat.Prime 25057 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25301 : Nat.Prime 25301 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25349 : Nat.Prime 25349 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25469 : Nat.Prime 25469 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25561 : Nat.Prime 25561 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25601 : Nat.Prime 25601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25609 : Nat.Prime 25609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25633 : Nat.Prime 25633 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25673 : Nat.Prime 25673 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25849 : Nat.Prime 25849 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25873 : Nat.Prime 25873 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_25997 : Nat.Prime 25997 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26113 : Nat.Prime 26113 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26209 : Nat.Prime 26209 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26249 : Nat.Prime 26249 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26317 : Nat.Prime 26317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26393 : Nat.Prime 26393 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26501 : Nat.Prime 26501 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26641 : Nat.Prime 26641 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26681 : Nat.Prime 26681 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26729 : Nat.Prime 26729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26777 : Nat.Prime 26777 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26881 : Nat.Prime 26881 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_26993 : Nat.Prime 26993 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_27437 : Nat.Prime 27437 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_27617 : Nat.Prime 27617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_27773 : Nat.Prime 27773 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_28277 : Nat.Prime 28277 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_28409 : Nat.Prime 28409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_28837 : Nat.Prime 28837 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_28901 : Nat.Prime 28901 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_28909 : Nat.Prime 28909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_28921 : Nat.Prime 28921 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_29129 : Nat.Prime 29129 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_29173 : Nat.Prime 29173 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_29221 : Nat.Prime 29221 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_29269 : Nat.Prime 29269 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_29389 : Nat.Prime 29389 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_29581 : Nat.Prime 29581 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_29761 : Nat.Prime 29761 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_29921 : Nat.Prime 29921 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_30013 : Nat.Prime 30013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_30109 : Nat.Prime 30109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_30493 : Nat.Prime 30493 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_30509 : Nat.Prime 30509 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_30637 : Nat.Prime 30637 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_30809 : Nat.Prime 30809 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_30977 : Nat.Prime 30977 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_31121 : Nat.Prime 31121 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_31249 : Nat.Prime 31249 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_31729 : Nat.Prime 31729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_31981 : Nat.Prime 31981 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_32009 : Nat.Prime 32009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_32297 : Nat.Prime 32297 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_32309 : Nat.Prime 32309 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_32321 : Nat.Prime 32321 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_32377 : Nat.Prime 32377 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_32401 : Nat.Prime 32401 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_32717 : Nat.Prime 32717 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_32833 : Nat.Prime 32833 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_32909 : Nat.Prime 32909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_32933 : Nat.Prime 32933 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_32969 : Nat.Prime 32969 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_33029 : Nat.Prime 33029 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_33073 : Nat.Prime 33073 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_33757 : Nat.Prime 33757 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_33857 : Nat.Prime 33857 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_33889 : Nat.Prime 33889 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_34061 : Nat.Prime 34061 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_34457 : Nat.Prime 34457 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_34589 : Nat.Prime 34589 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_34613 : Nat.Prime 34613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_34693 : Nat.Prime 34693 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_34877 : Nat.Prime 34877 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_34981 : Nat.Prime 34981 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_35117 : Nat.Prime 35117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_35353 : Nat.Prime 35353 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_35617 : Nat.Prime 35617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_35677 : Nat.Prime 35677 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_35797 : Nat.Prime 35797 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_36017 : Nat.Prime 36017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_36109 : Nat.Prime 36109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_36277 : Nat.Prime 36277 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_36493 : Nat.Prime 36493 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_36637 : Nat.Prime 36637 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_36697 : Nat.Prime 36697 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_36713 : Nat.Prime 36713 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_36721 : Nat.Prime 36721 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_37357 : Nat.Prime 37357 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_37693 : Nat.Prime 37693 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_37813 : Nat.Prime 37813 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_38069 : Nat.Prime 38069 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_38317 : Nat.Prime 38317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_38693 : Nat.Prime 38693 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_38713 : Nat.Prime 38713 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_38921 : Nat.Prime 38921 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_39209 : Nat.Prime 39209 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_39313 : Nat.Prime 39313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_40009 : Nat.Prime 40009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_40577 : Nat.Prime 40577 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_40813 : Nat.Prime 40813 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_40841 : Nat.Prime 40841 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_40993 : Nat.Prime 40993 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_41177 : Nat.Prime 41177 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_41189 : Nat.Prime 41189 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_41617 : Nat.Prime 41617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_41761 : Nat.Prime 41761 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_41953 : Nat.Prime 41953 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_42433 : Nat.Prime 42433 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_42437 : Nat.Prime 42437 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_42641 : Nat.Prime 42641 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_42689 : Nat.Prime 42689 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_42701 : Nat.Prime 42701 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_42929 : Nat.Prime 42929 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_43189 : Nat.Prime 43189 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_43517 : Nat.Prime 43517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_43541 : Nat.Prime 43541 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_44101 : Nat.Prime 44101 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_44657 : Nat.Prime 44657 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_44701 : Nat.Prime 44701 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_44729 : Nat.Prime 44729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_44953 : Nat.Prime 44953 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_45197 : Nat.Prime 45197 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_45293 : Nat.Prime 45293 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_45317 : Nat.Prime 45317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_45697 : Nat.Prime 45697 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_45833 : Nat.Prime 45833 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_46309 : Nat.Prime 46309 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_46757 : Nat.Prime 46757 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_46853 : Nat.Prime 46853 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_47041 : Nat.Prime 47041 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_47129 : Nat.Prime 47129 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_47533 : Nat.Prime 47533 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_47629 : Nat.Prime 47629 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_47741 : Nat.Prime 47741 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_47981 : Nat.Prime 47981 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_48049 : Nat.Prime 48049 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_48353 : Nat.Prime 48353 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_48409 : Nat.Prime 48409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_48413 : Nat.Prime 48413 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_48809 : Nat.Prime 48809 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_48989 : Nat.Prime 48989 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_49477 : Nat.Prime 49477 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_49613 : Nat.Prime 49613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_50177 : Nat.Prime 50177 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_50221 : Nat.Prime 50221 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_51521 : Nat.Prime 51521 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_51613 : Nat.Prime 51613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_51977 : Nat.Prime 51977 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_52069 : Nat.Prime 52069 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_52313 : Nat.Prime 52313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_52553 : Nat.Prime 52553 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_52813 : Nat.Prime 52813 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_52817 : Nat.Prime 52817 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_52901 : Nat.Prime 52901 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_53233 : Nat.Prime 53233 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_53269 : Nat.Prime 53269 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_53437 : Nat.Prime 53437 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_54001 : Nat.Prime 54001 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_54121 : Nat.Prime 54121 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_54497 : Nat.Prime 54497 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_54917 : Nat.Prime 54917 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_55337 : Nat.Prime 55337 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_55697 : Nat.Prime 55697 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_56101 : Nat.Prime 56101 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_56113 : Nat.Prime 56113 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_56401 : Nat.Prime 56401 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_56893 : Nat.Prime 56893 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_57601 : Nat.Prime 57601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_58573 : Nat.Prime 58573 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_59357 : Nat.Prime 59357 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_59513 : Nat.Prime 59513 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_59557 : Nat.Prime 59557 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_60209 : Nat.Prime 60209 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_60397 : Nat.Prime 60397 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_60649 : Nat.Prime 60649 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_60901 : Nat.Prime 60901 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_62273 : Nat.Prime 62273 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_62501 : Nat.Prime 62501 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_62701 : Nat.Prime 62701 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_63149 : Nat.Prime 63149 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_63421 : Nat.Prime 63421 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_63841 : Nat.Prime 63841 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_65437 : Nat.Prime 65437 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_65449 : Nat.Prime 65449 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_65537 : Nat.Prime 65537 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_66509 : Nat.Prime 66509 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_66617 : Nat.Prime 66617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_67349 : Nat.Prime 67349 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_67601 : Nat.Prime 67601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_68213 : Nat.Prime 68213 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_68821 : Nat.Prime 68821 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_69149 : Nat.Prime 69149 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_69697 : Nat.Prime 69697 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_70313 : Nat.Prime 70313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_70393 : Nat.Prime 70393 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_70729 : Nat.Prime 70729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_71069 : Nat.Prime 71069 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_71153 : Nat.Prime 71153 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_71453 : Nat.Prime 71453 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_71821 : Nat.Prime 71821 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_72421 : Nat.Prime 72421 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_72469 : Nat.Prime 72469 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_72481 : Nat.Prime 72481 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_72901 : Nat.Prime 72901 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_74717 : Nat.Prime 74717 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_75401 : Nat.Prime 75401 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_75577 : Nat.Prime 75577 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_76441 : Nat.Prime 76441 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_77377 : Nat.Prime 77377 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_77617 : Nat.Prime 77617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_78017 : Nat.Prime 78017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_78401 : Nat.Prime 78401 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_78781 : Nat.Prime 78781 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_78809 : Nat.Prime 78809 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_78877 : Nat.Prime 78877 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_79601 : Nat.Prime 79601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_80309 : Nat.Prime 80309 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_80657 : Nat.Prime 80657 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_81181 : Nat.Prime 81181 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_81409 : Nat.Prime 81409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_81629 : Nat.Prime 81629 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_81689 : Nat.Prime 81689 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_82013 : Nat.Prime 82013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_83641 : Nat.Prime 83641 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_84457 : Nat.Prime 84457 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_85021 : Nat.Prime 85021 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_85733 : Nat.Prime 85733 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_86069 : Nat.Prime 86069 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_86113 : Nat.Prime 86113 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_86117 : Nat.Prime 86117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_86677 : Nat.Prime 86677 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_87649 : Nat.Prime 87649 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_88813 : Nat.Prime 88813 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_89213 : Nat.Prime 89213 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_89521 : Nat.Prime 89521 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_90001 : Nat.Prime 90001 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_90313 : Nat.Prime 90313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_90481 : Nat.Prime 90481 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_90709 : Nat.Prime 90709 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_91393 : Nat.Prime 91393 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_91397 : Nat.Prime 91397 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_91969 : Nat.Prime 91969 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_92353 : Nat.Prime 92353 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_93637 : Nat.Prime 93637 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_94121 : Nat.Prime 94121 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_94309 : Nat.Prime 94309 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_94613 : Nat.Prime 94613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_94873 : Nat.Prime 94873 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_95021 : Nat.Prime 95021 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_95813 : Nat.Prime 95813 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_96329 : Nat.Prime 96329 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_96377 : Nat.Prime 96377 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_96493 : Nat.Prime 96493 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_97241 : Nat.Prime 97241 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_97813 : Nat.Prime 97813 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_98129 : Nat.Prime 98129 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_98597 : Nat.Prime 98597 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_99013 : Nat.Prime 99013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_99017 : Nat.Prime 99017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_99689 : Nat.Prime 99689 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_100801 : Nat.Prime 100801 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_101701 : Nat.Prime 101701 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_101929 : Nat.Prime 101929 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_102301 : Nat.Prime 102301 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_102409 : Nat.Prime 102409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_102533 : Nat.Prime 102533 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_102913 : Nat.Prime 102913 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_103837 : Nat.Prime 103837 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_105341 : Nat.Prime 105341 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_106261 : Nat.Prime 106261 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_106277 : Nat.Prime 106277 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_106297 : Nat.Prime 106297 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_107057 : Nat.Prime 107057 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_109049 : Nat.Prime 109049 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_109897 : Nat.Prime 109897 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_110233 : Nat.Prime 110233 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_110729 : Nat.Prime 110729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_110921 : Nat.Prime 110921 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_111869 : Nat.Prime 111869 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_112349 : Nat.Prime 112349 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_112573 : Nat.Prime 112573 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_113797 : Nat.Prime 113797 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_114221 : Nat.Prime 114221 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_114277 : Nat.Prime 114277 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_114493 : Nat.Prime 114493 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_114713 : Nat.Prime 114713 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_115057 : Nat.Prime 115057 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_115601 : Nat.Prime 115601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_116741 : Nat.Prime 116741 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_117353 : Nat.Prime 117353 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_117617 : Nat.Prime 117617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_118589 : Nat.Prime 118589 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_120193 : Nat.Prime 120193 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_122273 : Nat.Prime 122273 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_122501 : Nat.Prime 122501 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_122509 : Nat.Prime 122509 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_123001 : Nat.Prime 123001 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_123433 : Nat.Prime 123433 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_123677 : Nat.Prime 123677 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_128173 : Nat.Prime 128173 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_129509 : Nat.Prime 129509 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_129733 : Nat.Prime 129733 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_133649 : Nat.Prime 133649 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_133769 : Nat.Prime 133769 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_134681 : Nat.Prime 134681 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_135433 : Nat.Prime 135433 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_135661 : Nat.Prime 135661 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_135721 : Nat.Prime 135721 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_136309 : Nat.Prime 136309 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_136373 : Nat.Prime 136373 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_136657 : Nat.Prime 136657 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_136769 : Nat.Prime 136769 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_138869 : Nat.Prime 138869 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_139921 : Nat.Prime 139921 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_141689 : Nat.Prime 141689 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_142049 : Nat.Prime 142049 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_142469 : Nat.Prime 142469 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_143113 : Nat.Prime 143113 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_144241 : Nat.Prime 144241 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_144409 : Nat.Prime 144409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_145009 : Nat.Prime 145009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_145933 : Nat.Prime 145933 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_147457 : Nat.Prime 147457 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_148513 : Nat.Prime 148513 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_148517 : Nat.Prime 148517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_148997 : Nat.Prime 148997 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_149993 : Nat.Prime 149993 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_151201 : Nat.Prime 151201 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_151477 : Nat.Prime 151477 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_151537 : Nat.Prime 151537 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_152777 : Nat.Prime 152777 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_152909 : Nat.Prime 152909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_156241 : Nat.Prime 156241 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_156817 : Nat.Prime 156817 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_158489 : Nat.Prime 158489 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_159013 : Nat.Prime 159013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_159361 : Nat.Prime 159361 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_159617 : Nat.Prime 159617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_160001 : Nat.Prime 160001 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_160009 : Nat.Prime 160009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_161881 : Nat.Prime 161881 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_163021 : Nat.Prime 163021 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_164837 : Nat.Prime 164837 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_165313 : Nat.Prime 165313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_165317 : Nat.Prime 165317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_166669 : Nat.Prime 166669 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_167081 : Nat.Prime 167081 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_167621 : Nat.Prime 167621 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_168109 : Nat.Prime 168109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_168781 : Nat.Prime 168781 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_169753 : Nat.Prime 169753 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_173977 : Nat.Prime 173977 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_175393 : Nat.Prime 175393 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_175829 : Nat.Prime 175829 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_176401 : Nat.Prime 176401 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_177013 : Nat.Prime 177013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_178093 : Nat.Prime 178093 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_180541 : Nat.Prime 180541 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_181981 : Nat.Prime 181981 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_182789 : Nat.Prime 182789 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_184901 : Nat.Prime 184901 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_185233 : Nat.Prime 185233 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_185441 : Nat.Prime 185441 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_186377 : Nat.Prime 186377 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_187417 : Nat.Prime 187417 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_190097 : Nat.Prime 190097 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_190717 : Nat.Prime 190717 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_193601 : Nat.Prime 193601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_194069 : Nat.Prime 194069 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_197137 : Nat.Prime 197137 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_197609 : Nat.Prime 197609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_198529 : Nat.Prime 198529 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_199081 : Nat.Prime 199081 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_200713 : Nat.Prime 200713 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_202409 : Nat.Prime 202409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_202889 : Nat.Prime 202889 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_204161 : Nat.Prime 204161 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_205441 : Nat.Prime 205441 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_207073 : Nat.Prime 207073 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_209717 : Nat.Prime 209717 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_210601 : Nat.Prime 210601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_212869 : Nat.Prime 212869 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_213209 : Nat.Prime 213209 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_213833 : Nat.Prime 213833 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_214517 : Nat.Prime 214517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_215297 : Nat.Prime 215297 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_215797 : Nat.Prime 215797 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_217157 : Nat.Prime 217157 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_218461 : Nat.Prime 218461 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_220901 : Nat.Prime 220901 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_221713 : Nat.Prime 221713 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_222793 : Nat.Prime 222793 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_223781 : Nat.Prime 223781 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_224677 : Nat.Prime 224677 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_225977 : Nat.Prime 225977 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_232333 : Nat.Prime 232333 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_235013 : Nat.Prime 235013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_240101 : Nat.Prime 240101 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_240109 : Nat.Prime 240109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_241517 : Nat.Prime 241517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_243673 : Nat.Prime 243673 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_246017 : Nat.Prime 246017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_248201 : Nat.Prime 248201 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_252013 : Nat.Prime 252013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_255361 : Nat.Prime 255361 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_255617 : Nat.Prime 255617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_258101 : Nat.Prime 258101 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_262153 : Nat.Prime 262153 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_264269 : Nat.Prime 264269 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_268993 : Nat.Prime 268993 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_272581 : Nat.Prime 272581 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_275657 : Nat.Prime 275657 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_278557 : Nat.Prime 278557 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_280373 : Nat.Prime 280373 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_280909 : Nat.Prime 280909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_281321 : Nat.Prime 281321 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_282577 : Nat.Prime 282577 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_284161 : Nat.Prime 284161 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_285949 : Nat.Prime 285949 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_287297 : Nat.Prime 287297 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_288661 : Nat.Prime 288661 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_289453 : Nat.Prime 289453 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_291089 : Nat.Prime 291089 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_291901 : Nat.Prime 291901 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_292069 : Nat.Prime 292069 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_292753 : Nat.Prime 292753 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_293773 : Nat.Prime 293773 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_294149 : Nat.Prime 294149 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_294761 : Nat.Prime 294761 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_295937 : Nat.Prime 295937 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_300317 : Nat.Prime 300317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_300961 : Nat.Prime 300961 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_304553 : Nat.Prime 304553 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_307693 : Nat.Prime 307693 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_308117 : Nat.Prime 308117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_309137 : Nat.Prime 309137 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_312937 : Nat.Prime 312937 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_317197 : Nat.Prime 317197 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_317609 : Nat.Prime 317609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_319541 : Nat.Prime 319541 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_320053 : Nat.Prime 320053 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_322409 : Nat.Prime 322409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_322633 : Nat.Prime 322633 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_323641 : Nat.Prime 323641 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_324361 : Nat.Prime 324361 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_324617 : Nat.Prime 324617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_324901 : Nat.Prime 324901 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_327193 : Nat.Prime 327193 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_330877 : Nat.Prime 330877 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_331777 : Nat.Prime 331777 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_332117 : Nat.Prime 332117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_334093 : Nat.Prime 334093 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_334889 : Nat.Prime 334889 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_338669 : Nat.Prime 338669 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_341057 : Nat.Prime 341057 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_346373 : Nat.Prime 346373 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_348617 : Nat.Prime 348617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_352837 : Nat.Prime 352837 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_355913 : Nat.Prime 355913 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_356981 : Nat.Prime 356981 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_357613 : Nat.Prime 357613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_363809 : Nat.Prime 363809 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_367229 : Nat.Prime 367229 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_369673 : Nat.Prime 369673 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_372877 : Nat.Prime 372877 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_373193 : Nat.Prime 373193 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_374117 : Nat.Prime 374117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_380641 : Nat.Prime 380641 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_389849 : Nat.Prime 389849 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_392437 : Nat.Prime 392437 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_394393 : Nat.Prime 394393 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_398729 : Nat.Prime 398729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_399433 : Nat.Prime 399433 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_399601 : Nat.Prime 399601 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_401957 : Nat.Prime 401957 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_404497 : Nat.Prime 404497 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_406697 : Nat.Prime 406697 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_409517 : Nat.Prime 409517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_409609 : Nat.Prime 409609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_414737 : Nat.Prime 414737 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_417317 : Nat.Prime 417317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_423989 : Nat.Prime 423989 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_427717 : Nat.Prime 427717 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_438253 : Nat.Prime 438253 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_438989 : Nat.Prime 438989 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_454109 : Nat.Prime 454109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_454277 : Nat.Prime 454277 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_462401 : Nat.Prime 462401 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_462409 : Nat.Prime 462409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_465133 : Nat.Prime 465133 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_467549 : Nat.Prime 467549 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_473353 : Nat.Prime 473353 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_484229 : Nat.Prime 484229 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_487213 : Nat.Prime 487213 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_495017 : Nat.Prime 495017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_507029 : Nat.Prime 507029 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_533549 : Nat.Prime 533549 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_533993 : Nat.Prime 533993 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_543929 : Nat.Prime 543929 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_546017 : Nat.Prime 546017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_547609 : Nat.Prime 547609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_558629 : Nat.Prime 558629 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_559513 : Nat.Prime 559513 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_561797 : Nat.Prime 561797 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_564989 : Nat.Prime 564989 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_569249 : Nat.Prime 569249 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_573929 : Nat.Prime 573929 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_575669 : Nat.Prime 575669 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_577817 : Nat.Prime 577817 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_595817 : Nat.Prime 595817 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_621617 : Nat.Prime 621617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_629417 : Nat.Prime 629417 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_636533 : Nat.Prime 636533 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_640009 : Nat.Prime 640009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_643213 : Nat.Prime 643213 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_644117 : Nat.Prime 644117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_655517 : Nat.Prime 655517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_657809 : Nat.Prime 657809 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_659353 : Nat.Prime 659353 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_666857 : Nat.Prime 666857 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_669133 : Nat.Prime 669133 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_669329 : Nat.Prime 669329 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_676289 : Nat.Prime 676289 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_694901 : Nat.Prime 694901 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_711629 : Nat.Prime 711629 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_717449 : Nat.Prime 717449 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_722509 : Nat.Prime 722509 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_735689 : Nat.Prime 735689 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_740549 : Nat.Prime 740549 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_747869 : Nat.Prime 747869 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_771461 : Nat.Prime 771461 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_780917 : Nat.Prime 780917 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_787517 : Nat.Prime 787517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_792109 : Nat.Prime 792109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_800117 : Nat.Prime 800117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_802649 : Nat.Prime 802649 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_810269 : Nat.Prime 810269 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_811241 : Nat.Prime 811241 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_813613 : Nat.Prime 813613 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_819317 : Nat.Prime 819317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_828109 : Nat.Prime 828109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_838517 : Nat.Prime 838517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_848909 : Nat.Prime 848909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_850093 : Nat.Prime 850093 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_854129 : Nat.Prime 854129 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_877817 : Nat.Prime 877817 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_904517 : Nat.Prime 904517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_906313 : Nat.Prime 906313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_917773 : Nat.Prime 917773 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_920729 : Nat.Prime 920729 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_937033 : Nat.Prime 937033 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_942569 : Nat.Prime 942569 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_964333 : Nat.Prime 964333 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1020109 : Nat.Prime 1020109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1029617 : Nat.Prime 1029617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1055609 : Nat.Prime 1055609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1056793 : Nat.Prime 1056793 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1070189 : Nat.Prime 1070189 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1073117 : Nat.Prime 1073117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1087817 : Nat.Prime 1087817 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1090769 : Nat.Prime 1090769 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1098313 : Nat.Prime 1098313 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1099649 : Nat.Prime 1099649 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1105589 : Nat.Prime 1105589 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1144589 : Nat.Prime 1144589 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1149193 : Nat.Prime 1149193 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1150649 : Nat.Prime 1150649 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1162093 : Nat.Prime 1162093 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1183753 : Nat.Prime 1183753 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1190429 : Nat.Prime 1190429 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1196609 : Nat.Prime 1196609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1209017 : Nat.Prime 1209017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1214413 : Nat.Prime 1214413 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1236553 : Nat.Prime 1236553 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1281433 : Nat.Prime 1281433 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1291229 : Nat.Prime 1291229 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1369517 : Nat.Prime 1369517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1372829 : Nat.Prime 1372829 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1399469 : Nat.Prime 1399469 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1416109 : Nat.Prime 1416109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1419617 : Nat.Prime 1419617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1433129 : Nat.Prime 1433129 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1439909 : Nat.Prime 1439909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1450109 : Nat.Prime 1450109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1474049 : Nat.Prime 1474049 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1484369 : Nat.Prime 1484369 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1493293 : Nat.Prime 1493293 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1505117 : Nat.Prime 1505117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1507993 : Nat.Prime 1507993 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1522517 : Nat.Prime 1522517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1567513 : Nat.Prime 1567513 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1582573 : Nat.Prime 1582573 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1592653 : Nat.Prime 1592653 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1607833 : Nat.Prime 1607833 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1661669 : Nat.Prime 1661669 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1665317 : Nat.Prime 1665317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1687289 : Nat.Prime 1687289 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1690009 : Nat.Prime 1690009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1716109 : Nat.Prime 1716109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1720517 : Nat.Prime 1720517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1776617 : Nat.Prime 1776617 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1795517 : Nat.Prime 1795517 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1799309 : Nat.Prime 1799309 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1800973 : Nat.Prime 1800973 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1810709 : Nat.Prime 1810709 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1849609 : Nat.Prime 1849609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1852817 : Nat.Prime 1852817 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1875989 : Nat.Prime 1875989 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1898893 : Nat.Prime 1898893 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1911017 : Nat.Prime 1911017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1932109 : Nat.Prime 1932109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1946369 : Nat.Prime 1946369 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1950317 : Nat.Prime 1950317 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1960009 : Nat.Prime 1960009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_1986029 : Nat.Prime 1986029 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2006009 : Nat.Prime 2006009 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2010017 : Nat.Prime 2010017 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2010733 : Nat.Prime 2010733 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2016409 : Nat.Prime 2016409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2030117 : Nat.Prime 2030117 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2044909 : Nat.Prime 2044909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2054369 : Nat.Prime 2054369 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2066549 : Nat.Prime 2066549 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2067853 : Nat.Prime 2067853 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2095109 : Nat.Prime 2095109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2096713 : Nat.Prime 2096713 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2131609 : Nat.Prime 2131609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2256013 : Nat.Prime 2256013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2316493 : Nat.Prime 2316493 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2334793 : Nat.Prime 2334793 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2371609 : Nat.Prime 2371609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2402509 : Nat.Prime 2402509 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2458633 : Nat.Prime 2458633 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2464909 : Nat.Prime 2464909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2496409 : Nat.Prime 2496409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2502733 : Nat.Prime 2502733 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2598553 : Nat.Prime 2598553 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2656909 : Nat.Prime 2656909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2715913 : Nat.Prime 2715913 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2729113 : Nat.Prime 2729113 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2748973 : Nat.Prime 2748973 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2795593 : Nat.Prime 2795593 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2829133 : Nat.Prime 2829133 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2896813 : Nat.Prime 2896813 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2992909 : Nat.Prime 2992909 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_2999833 : Nat.Prime 2999833 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3020653 : Nat.Prime 3020653 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3034573 : Nat.Prime 3034573 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3055513 : Nat.Prime 3055513 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3062509 : Nat.Prime 3062509 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3125833 : Nat.Prime 3125833 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3139993 : Nat.Prime 3139993 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3161293 : Nat.Prime 3161293 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3232813 : Nat.Prime 3232813 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3276109 : Nat.Prime 3276109 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3378253 : Nat.Prime 3378253 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3385609 : Nat.Prime 3385609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3422509 : Nat.Prime 3422509 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3467053 : Nat.Prime 3467053 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3564553 : Nat.Prime 3564553 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3655753 : Nat.Prime 3655753 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_3763609 : Nat.Prime 3763609 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4008013 : Nat.Prime 4008013 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4080409 : Nat.Prime 4080409 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4129033 : Nat.Prime 4129033 := by norm_num1
set_option maxRecDepth 10000 in
private theorem prime_4153453 : Nat.Prime 4153453 := by norm_num1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block00 (h : ℕ) (hlo : 1 ≤ h) (hhi : h ≤ 32) (h3 : h ≠ 3) : safe h := by
  interval_cases h
  · exact safe_of_check 1 [(2, 4), (5, 1)] ⟨prime_2, prime_5, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2 [(5, 1), (13, 1)] ⟨prime_5, prime_13, trivial⟩ (by decide +kernel)
  · exact False.elim (h3 rfl)
  · exact safe_of_check 4 [(5, 2), (7, 1)] ⟨prime_5, prime_7, trivial⟩ (by decide +kernel)
  · exact safe_of_check 5 [(2, 5), (17, 1)] ⟨prime_2, prime_17, trivial⟩ (by decide +kernel)
  · exact safe_of_check 6 [(3, 5), (5, 1)] ⟨prime_3, prime_5, trivial⟩ (by decide +kernel)
  · exact safe_of_check 7 [(2, 4), (5, 1), (29, 1)] ⟨prime_2, prime_5, prime_29, trivial⟩ (by decide +kernel)
  · exact safe_of_check 8 [(5, 1), (11, 1), (73, 1)] ⟨prime_5, prime_11, prime_73, trivial⟩ (by decide +kernel)
  · exact safe_of_check 9 [(2, 4), (3, 4), (5, 1)] ⟨prime_2, prime_3, prime_5, trivial⟩ (by decide +kernel)
  · exact safe_of_check 10 [(7, 1), (13, 1), (109, 1)] ⟨prime_7, prime_13, prime_109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 11 [(2, 5), (5, 1), (7, 1), (13, 1)] ⟨prime_2, prime_5, prime_7, prime_13, trivial⟩ (by decide +kernel)
  · exact safe_of_check 12 [(3, 5), (5, 1), (17, 1)] ⟨prime_3, prime_5, prime_17, trivial⟩ (by decide +kernel)
  · exact safe_of_check 13 [(2, 6), (5, 1), (89, 1)] ⟨prime_2, prime_5, prime_89, trivial⟩ (by decide +kernel)
  · exact safe_of_check 14 [(5, 1), (11, 1), (17, 1), (41, 1)] ⟨prime_5, prime_11, prime_17, prime_41, trivial⟩ (by decide +kernel)
  · exact safe_of_check 15 [(2, 4), (3, 5), (13, 1)] ⟨prime_2, prime_3, prime_13, trivial⟩ (by decide +kernel)
  · exact safe_of_check 16 [(5, 1), (13, 1), (19, 1), (53, 1)] ⟨prime_5, prime_13, prime_19, prime_53, trivial⟩ (by decide +kernel)
  · exact safe_of_check 17 [(2, 4), (5, 1), (7, 1), (149, 1)] ⟨prime_2, prime_5, prime_7, prime_149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 18 [(3, 4), (5, 1), (7, 1), (37, 1)] ⟨prime_3, prime_5, prime_7, prime_37, trivial⟩ (by decide +kernel)
  · exact safe_of_check 19 [(2, 6), (5, 1), (11, 1), (37, 1)] ⟨prime_2, prime_5, prime_11, prime_37, trivial⟩ (by decide +kernel)
  · exact safe_of_check 20 [(17, 1), (23, 1), (409, 1)] ⟨prime_17, prime_23, prime_409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 21 [(2, 5), (3, 5), (5, 2)] ⟨prime_2, prime_3, prime_5, trivial⟩ (by decide +kernel)
  · exact safe_of_check 22 [(5, 2), (17, 1), (19, 1), (29, 1)] ⟨prime_5, prime_17, prime_19, prime_29, trivial⟩ (by decide +kernel)
  · exact safe_of_check 23 [(2, 4), (5, 1), (13, 1), (269, 1)] ⟨prime_2, prime_5, prime_13, prime_269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 24 [(3, 6), (5, 1), (7, 1), (13, 1)] ⟨prime_3, prime_5, prime_7, prime_13, trivial⟩ (by decide +kernel)
  · exact safe_of_check 25 [(2, 4), (7, 1), (11, 1), (317, 1)] ⟨prime_2, prime_7, prime_11, prime_317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 26 [(5, 1), (23, 1), (29, 1), (137, 1)] ⟨prime_5, prime_23, prime_29, prime_137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 27 [(2, 5), (3, 4), (5, 1), (41, 1)] ⟨prime_2, prime_3, prime_5, prime_41, trivial⟩ (by decide +kernel)
  · exact safe_of_check 28 [(5, 2), (13, 1), (31, 1), (61, 1)] ⟨prime_5, prime_13, prime_31, prime_61, trivial⟩ (by decide +kernel)
  · exact safe_of_check 29 [(2, 7), (5, 2), (13, 1), (17, 1)] ⟨prime_2, prime_5, prime_13, prime_17, trivial⟩ (by decide +kernel)
  · exact safe_of_check 30 [(3, 6), (11, 1), (101, 1)] ⟨prime_3, prime_11, prime_101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 31 [(2, 4), (5, 1), (7, 1), (17, 1), (97, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_97, trivial⟩ (by decide +kernel)
  · exact safe_of_check 32 [(5, 1), (7, 1), (29, 1), (1033, 1)] ⟨prime_5, prime_7, prime_29, prime_1033, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block01 (h : ℕ) (hlo : 33 ≤ h) (hhi : h ≤ 64) : safe h := by
  interval_cases h
  · exact safe_of_check 33 [(2, 4), (3, 5), (5, 1), (61, 1)] ⟨prime_2, prime_3, prime_5, prime_61, trivial⟩ (by decide +kernel)
  · exact safe_of_check 34 [(5, 1), (31, 1), (37, 1), (233, 1)] ⟨prime_5, prime_31, prime_37, prime_233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 35 [(2, 7), (19, 1), (617, 1)] ⟨prime_2, prime_19, prime_617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 36 [(3, 4), (5, 1), (11, 1), (13, 1), (29, 1)] ⟨prime_3, prime_5, prime_11, prime_13, prime_29, trivial⟩ (by decide +kernel)
  · exact safe_of_check 37 [(2, 5), (5, 1), (13, 1), (17, 1), (53, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_53, trivial⟩ (by decide +kernel)
  · exact safe_of_check 38 [(5, 1), (7, 1), (41, 1), (1453, 1)] ⟨prime_5, prime_7, prime_41, prime_1453, trivial⟩ (by decide +kernel)
  · exact safe_of_check 39 [(2, 4), (3, 5), (5, 1), (7, 1), (17, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_17, trivial⟩ (by decide +kernel)
  · exact safe_of_check 40 [(37, 1), (43, 1), (1609, 1)] ⟨prime_37, prime_43, prime_1609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 41 [(2, 4), (5, 1), (11, 1), (13, 2), (19, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_19, trivial⟩ (by decide +kernel)
  · exact safe_of_check 42 [(3, 5), (5, 1), (13, 1), (197, 1)] ⟨prime_3, prime_5, prime_13, prime_197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 43 [(2, 5), (5, 1), (23, 1), (929, 1)] ⟨prime_2, prime_5, prime_23, prime_929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 44 [(5, 1), (41, 1), (47, 1), (389, 1)] ⟨prime_5, prime_41, prime_47, prime_389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 45 [(2, 6), (3, 4), (7, 1), (113, 1)] ⟨prime_2, prime_3, prime_7, prime_113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 46 [(5, 3), (7, 2), (17, 1), (43, 1)] ⟨prime_5, prime_7, prime_17, prime_43, trivial⟩ (by decide +kernel)
  · exact safe_of_check 47 [(2, 4), (5, 2), (11, 1), (1109, 1)] ⟨prime_2, prime_5, prime_11, prime_1109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 48 [(3, 5), (5, 1), (17, 1), (257, 1)] ⟨prime_3, prime_5, prime_17, prime_257, trivial⟩ (by decide +kernel)
  · exact safe_of_check 49 [(2, 4), (5, 1), (13, 1), (23, 1), (241, 1)] ⟨prime_2, prime_5, prime_13, prime_23, prime_241, trivial⟩ (by decide +kernel)
  · exact safe_of_check 50 [(13, 1), (47, 1), (53, 1), (193, 1)] ⟨prime_13, prime_47, prime_53, prime_193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 51 [(2, 6), (3, 6), (5, 1), (29, 1)] ⟨prime_2, prime_3, prime_5, prime_29, trivial⟩ (by decide +kernel)
  · exact safe_of_check 52 [(5, 1), (7, 2), (11, 1), (2713, 1)] ⟨prime_5, prime_7, prime_11, prime_2713, trivial⟩ (by decide +kernel)
  · exact safe_of_check 53 [(2, 5), (5, 2), (7, 1), (1409, 1)] ⟨prime_2, prime_5, prime_7, prime_1409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 54 [(3, 4), (5, 2), (13, 1), (17, 1), (19, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_19, trivial⟩ (by decide +kernel)
  · exact safe_of_check 55 [(2, 4), (13, 1), (29, 1), (37, 1), (41, 1)] ⟨prime_2, prime_13, prime_29, prime_37, prime_41, trivial⟩ (by decide +kernel)
  · exact safe_of_check 56 [(5, 1), (17, 1), (37, 1), (53, 1), (59, 1)] ⟨prime_5, prime_17, prime_37, prime_53, prime_59, trivial⟩ (by decide +kernel)
  · exact safe_of_check 57 [(2, 4), (3, 6), (5, 1), (181, 1)] ⟨prime_2, prime_3, prime_5, prime_181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 58 [(5, 1), (11, 1), (61, 1), (3373, 1)] ⟨prime_5, prime_11, prime_61, prime_3373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 59 [(2, 5), (5, 1), (7, 1), (31, 1), (349, 1)] ⟨prime_2, prime_5, prime_7, prime_31, prime_349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 60 [(3, 5), (7, 1), (19, 1), (401, 1)] ⟨prime_3, prime_7, prime_19, prime_401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 61 [(2, 8), (5, 1), (29, 1), (373, 1)] ⟨prime_2, prime_5, prime_29, prime_373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 62 [(5, 1), (13, 1), (59, 1), (3853, 1)] ⟨prime_5, prime_13, prime_59, prime_3853, trivial⟩ (by decide +kernel)
  · exact safe_of_check 63 [(2, 4), (3, 4), (5, 1), (11, 1), (13, 1), (17, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_13, prime_17, trivial⟩ (by decide +kernel)
  · exact safe_of_check 64 [(5, 1), (61, 1), (67, 1), (821, 1)] ⟨prime_5, prime_61, prime_67, prime_821, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block02 (h : ℕ) (hlo : 65 ≤ h) (hhi : h ≤ 96) : safe h := by
  interval_cases h
  · exact safe_of_check 65 [(2, 4), (17, 1), (29, 1), (31, 1), (73, 1)] ⟨prime_2, prime_17, prime_29, prime_31, prime_73, trivial⟩ (by decide +kernel)
  · exact safe_of_check 66 [(3, 5), (5, 1), (7, 1), (23, 1), (97, 1)] ⟨prime_3, prime_5, prime_7, prime_23, prime_97, trivial⟩ (by decide +kernel)
  · exact safe_of_check 67 [(2, 8), (5, 1), (7, 1), (13, 1), (173, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 68 [(5, 1), (13, 1), (41, 1), (71, 1), (113, 1)] ⟨prime_5, prime_13, prime_41, prime_71, prime_113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 69 [(2, 5), (3, 5), (5, 1), (11, 1), (53, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_53, trivial⟩ (by decide +kernel)
  · exact safe_of_check 70 [(67, 1), (73, 1), (4909, 1)] ⟨prime_67, prime_73, prime_4909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 71 [(2, 4), (5, 2), (17, 1), (37, 1), (101, 1)] ⟨prime_2, prime_5, prime_17, prime_37, prime_101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 72 [(3, 4), (5, 2), (23, 1), (577, 1)] ⟨prime_3, prime_5, prime_23, prime_577, trivial⟩ (by decide +kernel)
  · exact safe_of_check 73 [(2, 4), (5, 1), (7, 1), (17, 1), (19, 1), (157, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_19, prime_157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 74 [(5, 1), (7, 1), (11, 1), (71, 1), (1097, 1)] ⟨prime_5, prime_7, prime_11, prime_71, prime_1097, trivial⟩ (by decide +kernel)
  · exact safe_of_check 75 [(2, 5), (3, 5), (13, 1), (313, 1)] ⟨prime_2, prime_3, prime_13, prime_313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 76 [(5, 1), (13, 1), (73, 1), (79, 1), (89, 1)] ⟨prime_5, prime_13, prime_73, prime_79, prime_89, trivial⟩ (by decide +kernel)
  · exact safe_of_check 77 [(2, 6), (5, 1), (37, 1), (2969, 1)] ⟨prime_2, prime_5, prime_37, prime_2969, trivial⟩ (by decide +kernel)
  · exact safe_of_check 78 [(3, 7), (5, 2), (677, 1)] ⟨prime_3, prime_5, prime_677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 79 [(2, 4), (5, 5), (19, 1), (41, 1)] ⟨prime_2, prime_5, prime_19, prime_41, trivial⟩ (by decide +kernel)
  · exact safe_of_check 80 [(7, 1), (11, 1), (13, 1), (17, 1), (29, 1), (83, 1)] ⟨prime_7, prime_11, prime_13, prime_17, prime_29, prime_83, trivial⟩ (by decide +kernel)
  · exact safe_of_check 81 [(2, 4), (3, 4), (5, 1), (7, 1), (13, 1), (73, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_73, trivial⟩ (by decide +kernel)
  · exact safe_of_check 82 [(5, 1), (17, 1), (79, 1), (6733, 1)] ⟨prime_5, prime_17, prime_79, prime_6733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 83 [(2, 6), (5, 1), (43, 1), (3449, 1)] ⟨prime_2, prime_5, prime_43, prime_3449, trivial⟩ (by decide +kernel)
  · exact safe_of_check 84 [(3, 7), (5, 1), (29, 1), (157, 1)] ⟨prime_3, prime_5, prime_29, prime_157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 85 [(2, 5), (11, 1), (41, 1), (3617, 1)] ⟨prime_2, prime_11, prime_41, prime_3617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 86 [(5, 1), (83, 1), (89, 1), (1481, 1)] ⟨prime_5, prime_83, prime_89, prime_1481, trivial⟩ (by decide +kernel)
  · exact safe_of_check 87 [(2, 4), (3, 5), (5, 1), (7, 1), (421, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_421, trivial⟩ (by decide +kernel)
  · exact safe_of_check 88 [(5, 1), (7, 1), (13, 1), (17, 1), (7753, 1)] ⟨prime_5, prime_7, prime_13, prime_17, prime_7753, trivial⟩ (by decide +kernel)
  · exact safe_of_check 89 [(2, 4), (5, 1), (13, 1), (23, 1), (43, 1), (61, 1)] ⟨prime_2, prime_5, prime_13, prime_23, prime_43, prime_61, trivial⟩ (by decide +kernel)
  · exact safe_of_check 90 [(3, 4), (17, 1), (29, 1), (31, 1), (53, 1)] ⟨prime_3, prime_17, prime_29, prime_31, prime_53, trivial⟩ (by decide +kernel)
  · exact safe_of_check 91 [(2, 5), (5, 1), (11, 1), (47, 1), (829, 1)] ⟨prime_2, prime_5, prime_11, prime_47, prime_829, trivial⟩ (by decide +kernel)
  · exact safe_of_check 92 [(5, 1), (19, 1), (37, 1), (89, 1), (229, 1)] ⟨prime_5, prime_19, prime_37, prime_89, prime_229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 93 [(2, 7), (3, 5), (5, 1), (13, 1), (37, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_37, trivial⟩ (by decide +kernel)
  · exact safe_of_check 94 [(5, 1), (7, 1), (13, 1), (29, 1), (61, 1), (97, 1)] ⟨prime_5, prime_7, prime_13, prime_29, prime_61, prime_97, trivial⟩ (by decide +kernel)
  · exact safe_of_check 95 [(2, 4), (7, 2), (23, 1), (4517, 1)] ⟨prime_2, prime_7, prime_23, prime_4517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 96 [(3, 5), (5, 2), (11, 1), (31, 1), (41, 1)] ⟨prime_3, prime_5, prime_11, prime_31, prime_41, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block03 (h : ℕ) (hlo : 97 ≤ h) (hhi : h ≤ 128) : safe h := by
  interval_cases h
  · exact safe_of_check 97 [(2, 4), (5, 2), (17, 1), (47, 1), (277, 1)] ⟨prime_2, prime_5, prime_17, prime_47, prime_277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 98 [(5, 1), (19, 1), (101, 1), (9613, 1)] ⟨prime_5, prime_19, prime_101, prime_9613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 99 [(2, 7), (3, 4), (5, 1), (17, 1), (109, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 100 [(97, 1), (103, 1), (10009, 1)] ⟨prime_97, prime_103, prime_10009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 101 [(2, 5), (5, 1), (7, 2), (13, 1), (1021, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_1021, trivial⟩ (by decide +kernel)
  · exact safe_of_check 102 [(3, 5), (5, 1), (7, 1), (11, 1), (13, 1), (89, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_13, prime_89, trivial⟩ (by decide +kernel)
  · exact safe_of_check 103 [(2, 4), (5, 2), (53, 1), (5309, 1)] ⟨prime_2, prime_5, prime_53, prime_5309, trivial⟩ (by decide +kernel)
  · exact safe_of_check 104 [(5, 2), (101, 1), (107, 1), (433, 1)] ⟨prime_5, prime_101, prime_107, prime_433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 105 [(2, 4), (3, 6), (17, 1), (613, 1)] ⟨prime_2, prime_3, prime_17, prime_613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 106 [(5, 1), (13, 1), (103, 1), (109, 1), (173, 1)] ⟨prime_5, prime_13, prime_103, prime_109, prime_173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 107 [(2, 5), (5, 1), (11, 1), (13, 1), (17, 1), (337, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_17, prime_337, trivial⟩ (by decide +kernel)
  · exact safe_of_check 108 [(3, 4), (5, 1), (7, 1), (37, 1), (1297, 1)] ⟨prime_3, prime_5, prime_7, prime_37, prime_1297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 109 [(2, 6), (5, 1), (7, 1), (29, 1), (41, 1), (53, 1)] ⟨prime_2, prime_5, prime_7, prime_29, prime_41, prime_53, trivial⟩ (by decide +kernel)
  · exact safe_of_check 110 [(107, 1), (113, 1), (12109, 1)] ⟨prime_107, prime_113, prime_12109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 111 [(2, 4), (3, 6), (5, 1), (19, 1), (137, 1)] ⟨prime_2, prime_3, prime_5, prime_19, prime_137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 112 [(5, 1), (23, 1), (109, 1), (12553, 1)] ⟨prime_5, prime_23, prime_109, prime_12553, trivial⟩ (by decide +kernel)
  · exact safe_of_check 113 [(2, 4), (5, 1), (11, 1), (29, 1), (6389, 1)] ⟨prime_2, prime_5, prime_11, prime_29, prime_6389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 114 [(3, 5), (5, 1), (13, 1), (17, 2), (37, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_37, trivial⟩ (by decide +kernel)
  · exact safe_of_check 115 [(2, 6), (7, 1), (13, 1), (59, 1), (509, 1)] ⟨prime_2, prime_7, prime_13, prime_59, prime_509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 116 [(5, 1), (7, 1), (17, 1), (113, 1), (2693, 1)] ⟨prime_5, prime_7, prime_17, prime_113, prime_2693, trivial⟩ (by decide +kernel)
  · exact safe_of_check 117 [(2, 5), (3, 4), (5, 1), (19, 1), (761, 1)] ⟨prime_2, prime_3, prime_5, prime_19, prime_761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 118 [(5, 1), (11, 2), (23, 1), (13933, 1)] ⟨prime_5, prime_11, prime_23, prime_13933, trivial⟩ (by decide +kernel)
  · exact safe_of_check 119 [(2, 4), (5, 1), (13, 1), (29, 1), (61, 1), (109, 1)] ⟨prime_2, prime_5, prime_13, prime_29, prime_61, prime_109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 120 [(3, 5), (13, 1), (41, 1), (1601, 1)] ⟨prime_3, prime_13, prime_41, prime_1601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 121 [(2, 4), (5, 2), (31, 1), (59, 1), (293, 1)] ⟨prime_2, prime_5, prime_31, prime_59, prime_293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 122 [(5, 3), (7, 1), (17, 1), (53, 1), (281, 1)] ⟨prime_5, prime_7, prime_17, prime_53, prime_281, trivial⟩ (by decide +kernel)
  · exact safe_of_check 123 [(2, 5), (3, 5), (5, 1), (7, 1), (29, 2)] ⟨prime_2, prime_3, prime_5, prime_7, prime_29, trivial⟩ (by decide +kernel)
  · exact safe_of_check 124 [(5, 1), (11, 2), (17, 1), (127, 1), (181, 1)] ⟨prime_5, prime_11, prime_17, prime_127, prime_181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 125 [(2, 9), (61, 1), (7817, 1)] ⟨prime_2, prime_61, prime_7817, trivial⟩ (by decide +kernel)
  · exact safe_of_check 126 [(3, 4), (5, 1), (41, 1), (43, 1), (353, 1)] ⟨prime_3, prime_5, prime_41, prime_43, prime_353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 127 [(2, 4), (5, 1), (13, 1), (31, 1), (8069, 1)] ⟨prime_2, prime_5, prime_13, prime_31, prime_8069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 128 [(5, 3), (13, 2), (97, 1), (131, 1)] ⟨prime_5, prime_13, prime_97, prime_131, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block04 (h : ℕ) (hlo : 129 ≤ h) (hhi : h ≤ 160) : safe h := by
  interval_cases h
  · exact safe_of_check 129 [(2, 4), (3, 5), (5, 2), (7, 1), (11, 1), (37, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_37, trivial⟩ (by decide +kernel)
  · exact safe_of_check 130 [(7, 1), (19, 1), (37, 1), (127, 1), (457, 1)] ⟨prime_7, prime_19, prime_37, prime_127, prime_457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 131 [(2, 9), (5, 1), (17, 1), (67, 1), (101, 1)] ⟨prime_2, prime_5, prime_17, prime_67, prime_101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 132 [(3, 6), (5, 1), (13, 1), (43, 1), (149, 1)] ⟨prime_3, prime_5, prime_13, prime_43, prime_149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 133 [(2, 5), (5, 1), (13, 1), (17, 1), (8849, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_8849, trivial⟩ (by decide +kernel)
  · exact safe_of_check 134 [(5, 1), (131, 1), (137, 1), (3593, 1)] ⟨prime_5, prime_131, prime_137, prime_3593, trivial⟩ (by decide +kernel)
  · exact safe_of_check 135 [(2, 4), (3, 4), (11, 1), (23, 1), (1013, 1)] ⟨prime_2, prime_3, prime_11, prime_23, prime_1013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 136 [(5, 1), (7, 1), (19, 1), (139, 1), (3701, 1)] ⟨prime_5, prime_7, prime_19, prime_139, prime_3701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 137 [(2, 4), (5, 1), (7, 1), (41, 1), (67, 1), (229, 1)] ⟨prime_2, prime_5, prime_7, prime_41, prime_67, prime_229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 138 [(3, 6), (5, 1), (29, 1), (47, 1), (73, 1)] ⟨prime_3, prime_5, prime_29, prime_47, prime_73, trivial⟩ (by decide +kernel)
  · exact safe_of_check 139 [(2, 5), (5, 1), (17, 1), (71, 1), (1933, 1)] ⟨prime_2, prime_5, prime_17, prime_71, prime_1933, trivial⟩ (by decide +kernel)
  · exact safe_of_check 140 [(11, 1), (13, 1), (137, 1), (19609, 1)] ⟨prime_11, prime_13, prime_137, prime_19609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 141 [(2, 6), (3, 5), (5, 1), (13, 1), (17, 1), (23, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_17, prime_23, trivial⟩ (by decide +kernel)
  · exact safe_of_check 142 [(5, 1), (29, 1), (139, 1), (20173, 1)] ⟨prime_5, prime_29, prime_139, prime_20173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 143 [(2, 4), (5, 1), (7, 1), (53, 1), (73, 1), (193, 1)] ⟨prime_2, prime_5, prime_7, prime_53, prime_73, prime_193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 144 [(3, 4), (5, 1), (7, 2), (47, 1), (461, 1)] ⟨prime_3, prime_5, prime_7, prime_47, prime_461, trivial⟩ (by decide +kernel)
  · exact safe_of_check 145 [(2, 4), (13, 1), (37, 1), (71, 1), (809, 1)] ⟨prime_2, prime_13, prime_37, prime_71, prime_809, trivial⟩ (by decide +kernel)
  · exact safe_of_check 146 [(5, 2), (11, 1), (13, 1), (149, 1), (853, 1)] ⟨prime_5, prime_11, prime_13, prime_149, prime_853, trivial⟩ (by decide +kernel)
  · exact safe_of_check 147 [(2, 6), (3, 5), (5, 2), (1201, 1)] ⟨prime_2, prime_3, prime_5, prime_1201, trivial⟩ (by decide +kernel)
  · exact safe_of_check 148 [(5, 1), (17, 1), (29, 1), (151, 1), (1289, 1)] ⟨prime_5, prime_17, prime_29, prime_151, prime_1289, trivial⟩ (by decide +kernel)
  · exact safe_of_check 149 [(2, 5), (5, 1), (19, 1), (73, 1), (2221, 1)] ⟨prime_2, prime_5, prime_19, prime_73, prime_2221, trivial⟩ (by decide +kernel)
  · exact safe_of_check 150 [(3, 5), (7, 2), (17, 1), (41, 1), (61, 1)] ⟨prime_3, prime_7, prime_17, prime_41, prime_61, trivial⟩ (by decide +kernel)
  · exact safe_of_check 151 [(2, 4), (5, 1), (7, 1), (11, 1), (37, 1), (2281, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_37, prime_2281, trivial⟩ (by decide +kernel)
  · exact safe_of_check 152 [(5, 1), (29, 1), (31, 1), (149, 1), (797, 1)] ⟨prime_5, prime_29, prime_31, prime_149, prime_797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 153 [(2, 4), (3, 4), (5, 2), (13, 1), (1301, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_1301, trivial⟩ (by decide +kernel)
  · exact safe_of_check 154 [(5, 2), (13, 1), (73, 1), (151, 1), (157, 1)] ⟨prime_5, prime_13, prime_73, prime_151, prime_157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 155 [(2, 5), (19, 1), (61, 1), (79, 1), (197, 1)] ⟨prime_2, prime_19, prime_61, prime_79, prime_197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 156 [(3, 5), (5, 1), (17, 1), (53, 1), (541, 1)] ⟨prime_3, prime_5, prime_17, prime_53, prime_541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 157 [(2, 7), (5, 1), (7, 1), (11, 1), (12329, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_12329, trivial⟩ (by decide +kernel)
  · exact safe_of_check 158 [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (31, 1), (113, 1)] ⟨prime_5, prime_7, prime_13, prime_17, prime_23, prime_31, prime_113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 159 [(2, 4), (3, 7), (5, 1), (13, 1), (281, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_281, trivial⟩ (by decide +kernel)
  · exact safe_of_check 160 [(157, 1), (163, 1), (25609, 1)] ⟨prime_157, prime_163, prime_25609, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block05 (h : ℕ) (hlo : 161 ≤ h) (hhi : h ≤ 192) : safe h := by
  interval_cases h
  · exact safe_of_check 161 [(2, 4), (5, 1), (41, 1), (79, 1), (2593, 1)] ⟨prime_2, prime_5, prime_41, prime_79, prime_2593, trivial⟩ (by decide +kernel)
  · exact safe_of_check 162 [(3, 4), (5, 1), (11, 1), (53, 1), (2917, 1)] ⟨prime_3, prime_5, prime_11, prime_53, prime_2917, trivial⟩ (by decide +kernel)
  · exact safe_of_check 163 [(2, 7), (5, 1), (83, 1), (97, 1), (137, 1)] ⟨prime_2, prime_5, prime_83, prime_97, prime_137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 164 [(5, 1), (7, 1), (23, 1), (167, 1), (5381, 1)] ⟨prime_5, prime_7, prime_23, prime_167, prime_5381, trivial⟩ (by decide +kernel)
  · exact safe_of_check 165 [(2, 5), (3, 7), (7, 1), (17, 1), (89, 1)] ⟨prime_2, prime_3, prime_7, prime_17, prime_89, trivial⟩ (by decide +kernel)
  · exact safe_of_check 166 [(5, 1), (13, 2), (37, 1), (149, 1), (163, 1)] ⟨prime_5, prime_13, prime_37, prime_149, prime_163, trivial⟩ (by decide +kernel)
  · exact safe_of_check 167 [(2, 4), (5, 1), (13, 1), (17, 1), (29, 1), (37, 1), (41, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_29, prime_37, prime_41, trivial⟩ (by decide +kernel)
  · exact safe_of_check 168 [(3, 5), (5, 1), (11, 1), (19, 1), (3137, 1)] ⟨prime_3, prime_5, prime_11, prime_19, prime_3137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 169 [(2, 4), (5, 1), (43, 1), (83, 1), (2857, 1)] ⟨prime_2, prime_5, prime_43, prime_83, prime_2857, trivial⟩ (by decide +kernel)
  · exact safe_of_check 170 [(167, 1), (173, 1), (28909, 1)] ⟨prime_167, prime_173, prime_28909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 171 [(2, 5), (3, 4), (5, 3), (7, 1), (13, 1), (29, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_29, trivial⟩ (by decide +kernel)
  · exact safe_of_check 172 [(5, 2), (7, 1), (13, 2), (101, 1), (293, 1)] ⟨prime_5, prime_7, prime_13, prime_101, prime_293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 173 [(2, 6), (5, 1), (11, 1), (17, 1), (14969, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_14969, trivial⟩ (by decide +kernel)
  · exact safe_of_check 174 [(3, 5), (5, 1), (19, 1), (59, 1), (673, 1)] ⟨prime_3, prime_5, prime_19, prime_59, prime_673, trivial⟩ (by decide +kernel)
  · exact safe_of_check 175 [(2, 4), (17, 2), (43, 1), (53, 1), (89, 1)] ⟨prime_2, prime_17, prime_43, prime_53, prime_89, trivial⟩ (by decide +kernel)
  · exact safe_of_check 176 [(5, 1), (173, 1), (179, 1), (6197, 1)] ⟨prime_5, prime_173, prime_179, prime_6197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 177 [(2, 4), (3, 5), (5, 1), (29, 1), (1741, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_1741, trivial⟩ (by decide +kernel)
  · exact safe_of_check 178 [(5, 2), (7, 1), (41, 1), (181, 1), (773, 1)] ⟨prime_5, prime_7, prime_41, prime_181, prime_773, trivial⟩ (by decide +kernel)
  · exact safe_of_check 179 [(2, 6), (5, 2), (7, 1), (11, 1), (13, 1), (641, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_13, prime_641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 180 [(3, 4), (13, 1), (59, 1), (61, 1), (277, 1)] ⟨prime_3, prime_13, prime_59, prime_61, prime_277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 181 [(2, 5), (5, 1), (23, 1), (29, 1), (89, 1), (113, 1)] ⟨prime_2, prime_5, prime_23, prime_29, prime_89, prime_113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 182 [(5, 1), (17, 1), (37, 1), (179, 1), (1949, 1)] ⟨prime_5, prime_17, prime_37, prime_179, prime_1949, trivial⟩ (by decide +kernel)
  · exact safe_of_check 183 [(2, 4), (3, 5), (5, 1), (31, 1), (1861, 1)] ⟨prime_2, prime_3, prime_5, prime_31, prime_1861, trivial⟩ (by decide +kernel)
  · exact safe_of_check 184 [(5, 1), (11, 1), (13, 1), (17, 1), (181, 1), (521, 1)] ⟨prime_5, prime_11, prime_13, prime_17, prime_181, prime_521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 185 [(2, 4), (7, 1), (13, 1), (47, 1), (17117, 1)] ⟨prime_2, prime_7, prime_13, prime_47, prime_17117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 186 [(3, 6), (5, 1), (7, 1), (61, 1), (769, 1)] ⟨prime_3, prime_5, prime_7, prime_61, prime_769, trivial⟩ (by decide +kernel)
  · exact safe_of_check 187 [(2, 5), (5, 1), (19, 1), (23, 1), (17489, 1)] ⟨prime_2, prime_5, prime_19, prime_23, prime_17489, trivial⟩ (by decide +kernel)
  · exact safe_of_check 188 [(5, 1), (37, 1), (191, 1), (35353, 1)] ⟨prime_5, prime_37, prime_191, prime_35353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 189 [(2, 8), (3, 4), (5, 1), (31, 1), (397, 1)] ⟨prime_2, prime_3, prime_5, prime_31, prime_397, trivial⟩ (by decide +kernel)
  · exact safe_of_check 190 [(11, 1), (17, 1), (193, 1), (36109, 1)] ⟨prime_11, prime_17, prime_193, prime_36109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 191 [(2, 4), (5, 1), (41, 1), (47, 1), (89, 1), (97, 1)] ⟨prime_2, prime_5, prime_41, prime_47, prime_89, prime_97, trivial⟩ (by decide +kernel)
  · exact safe_of_check 192 [(3, 6), (5, 1), (7, 1), (13, 1), (17, 1), (241, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_17, prime_241, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block06 (h : ℕ) (hlo : 193 ≤ h) (hhi : h ≤ 224) : safe h := by
  interval_cases h
  · exact safe_of_check 193 [(2, 4), (5, 1), (7, 2), (13, 1), (19, 1), (1433, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_19, prime_1433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 194 [(5, 1), (191, 1), (197, 1), (7529, 1)] ⟨prime_5, prime_191, prime_197, prime_7529, trivial⟩ (by decide +kernel)
  · exact safe_of_check 195 [(2, 8), (3, 5), (11, 1), (2113, 1)] ⟨prime_2, prime_3, prime_11, prime_2113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 196 [(5, 2), (29, 1), (53, 1), (193, 1), (199, 1)] ⟨prime_5, prime_29, prime_53, prime_193, prime_199, trivial⟩ (by decide +kernel)
  · exact safe_of_check 197 [(2, 5), (5, 2), (13, 1), (97, 1), (1493, 1)] ⟨prime_2, prime_5, prime_13, prime_97, prime_1493, trivial⟩ (by decide +kernel)
  · exact safe_of_check 198 [(3, 4), (5, 1), (13, 1), (67, 1), (4357, 1)] ⟨prime_3, prime_5, prime_13, prime_67, prime_4357, trivial⟩ (by decide +kernel)
  · exact safe_of_check 199 [(2, 4), (5, 1), (7, 2), (17, 1), (101, 1), (233, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_101, prime_233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 200 [(7, 1), (29, 1), (197, 1), (40009, 1)] ⟨prime_7, prime_29, prime_197, prime_40009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 201 [(2, 4), (3, 5), (5, 1), (11, 1), (17, 1), (449, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_17, prime_449, trivial⟩ (by decide +kernel)
  · exact safe_of_check 202 [(5, 1), (41, 1), (199, 1), (40813, 1)] ⟨prime_5, prime_41, prime_199, prime_40813, trivial⟩ (by decide +kernel)
  · exact safe_of_check 203 [(2, 5), (5, 2), (37, 1), (103, 1), (557, 1)] ⟨prime_2, prime_5, prime_37, prime_103, prime_557, trivial⟩ (by decide +kernel)
  · exact safe_of_check 204 [(3, 5), (5, 3), (23, 1), (37, 1), (67, 1)] ⟨prime_3, prime_5, prime_23, prime_37, prime_67, trivial⟩ (by decide +kernel)
  · exact safe_of_check 205 [(2, 6), (13, 1), (101, 1), (21017, 1)] ⟨prime_2, prime_13, prime_101, prime_21017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 206 [(5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (29, 1), (653, 1)] ⟨prime_5, prime_7, prime_11, prime_13, prime_19, prime_29, prime_653, trivial⟩ (by decide +kernel)
  · exact safe_of_check 207 [(2, 4), (3, 4), (5, 1), (7, 1), (17, 1), (2381, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_17, prime_2381, trivial⟩ (by decide +kernel)
  · exact safe_of_check 208 [(5, 1), (41, 1), (109, 1), (211, 1), (397, 1)] ⟨prime_5, prime_41, prime_109, prime_211, prime_397, trivial⟩ (by decide +kernel)
  · exact safe_of_check 209 [(2, 4), (5, 1), (17, 1), (53, 1), (103, 1), (257, 1)] ⟨prime_2, prime_5, prime_17, prime_53, prime_103, prime_257, trivial⟩ (by decide +kernel)
  · exact safe_of_check 210 [(3, 5), (13, 2), (23, 1), (29, 1), (71, 1)] ⟨prime_3, prime_13, prime_23, prime_29, prime_71, trivial⟩ (by decide +kernel)
  · exact safe_of_check 211 [(2, 6), (5, 1), (13, 1), (61, 1), (73, 1), (107, 1)] ⟨prime_2, prime_5, prime_13, prime_61, prime_73, prime_107, trivial⟩ (by decide +kernel)
  · exact safe_of_check 212 [(5, 1), (11, 1), (19, 1), (43, 1), (44953, 1)] ⟨prime_5, prime_11, prime_19, prime_43, prime_44953, trivial⟩ (by decide +kernel)
  · exact safe_of_check 213 [(2, 5), (3, 6), (5, 1), (7, 1), (2521, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_2521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 214 [(5, 1), (7, 1), (31, 1), (211, 1), (9161, 1)] ⟨prime_5, prime_7, prime_31, prime_211, prime_9161, trivial⟩ (by decide +kernel)
  · exact safe_of_check 215 [(2, 4), (53, 1), (109, 1), (23117, 1)] ⟨prime_2, prime_53, prime_109, prime_23117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 216 [(3, 4), (5, 1), (17, 1), (61, 1), (71, 1), (73, 1)] ⟨prime_3, prime_5, prime_17, prime_61, prime_71, prime_73, trivial⟩ (by decide +kernel)
  · exact safe_of_check 217 [(2, 4), (5, 1), (11, 1), (107, 1), (23549, 1)] ⟨prime_2, prime_5, prime_11, prime_107, prime_23549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 218 [(5, 1), (13, 1), (17, 1), (43, 1), (47533, 1)] ⟨prime_5, prime_13, prime_17, prime_43, prime_47533, trivial⟩ (by decide +kernel)
  · exact safe_of_check 219 [(2, 5), (3, 6), (5, 1), (13, 1), (37, 1), (41, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_37, prime_41, trivial⟩ (by decide +kernel)
  · exact safe_of_check 220 [(7, 1), (31, 1), (223, 1), (48409, 1)] ⟨prime_7, prime_31, prime_223, prime_48409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 221 [(2, 7), (5, 2), (7, 1), (109, 1), (977, 1)] ⟨prime_2, prime_5, prime_7, prime_109, prime_977, trivial⟩ (by decide +kernel)
  · exact safe_of_check 222 [(3, 5), (5, 2), (73, 1), (5477, 1)] ⟨prime_3, prime_5, prime_73, prime_5477, trivial⟩ (by decide +kernel)
  · exact safe_of_check 223 [(2, 4), (5, 1), (11, 1), (13, 1), (113, 1), (1913, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_113, prime_1913, trivial⟩ (by decide +kernel)
  · exact safe_of_check 224 [(5, 1), (13, 1), (17, 1), (227, 1), (10037, 1)] ⟨prime_5, prime_13, prime_17, prime_227, prime_10037, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block07 (h : ℕ) (hlo : 225 ≤ h) (hhi : h ≤ 256) : safe h := by
  interval_cases h
  · exact safe_of_check 225 [(2, 4), (3, 4), (19, 1), (29, 1), (37, 1), (97, 1)] ⟨prime_2, prime_3, prime_19, prime_29, prime_37, prime_97, trivial⟩ (by decide +kernel)
  · exact safe_of_check 226 [(5, 1), (17, 1), (223, 1), (229, 1), (601, 1)] ⟨prime_5, prime_17, prime_223, prime_229, prime_601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 227 [(2, 7), (5, 1), (7, 1), (23, 1), (73, 1), (353, 1)] ⟨prime_2, prime_5, prime_7, prime_23, prime_73, prime_353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 228 [(3, 5), (5, 2), (7, 1), (11, 1), (53, 1), (109, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_53, prime_109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 229 [(2, 5), (5, 2), (29, 1), (113, 1), (1049, 1)] ⟨prime_2, prime_5, prime_29, prime_113, prime_1049, trivial⟩ (by decide +kernel)
  · exact safe_of_check 230 [(157, 1), (227, 1), (233, 1), (337, 1)] ⟨prime_157, prime_227, prime_233, prime_337, trivial⟩ (by decide +kernel)
  · exact safe_of_check 231 [(2, 4), (3, 5), (5, 1), (13, 1), (19, 1), (593, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_19, prime_593, trivial⟩ (by decide +kernel)
  · exact safe_of_check 232 [(5, 1), (13, 1), (41, 1), (47, 1), (101, 1), (229, 1)] ⟨prime_5, prime_13, prime_41, prime_47, prime_101, prime_229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 233 [(2, 4), (5, 1), (17, 1), (23, 1), (59, 1), (1597, 1)] ⟨prime_2, prime_5, prime_17, prime_23, prime_59, prime_1597, trivial⟩ (by decide +kernel)
  · exact safe_of_check 234 [(3, 4), (5, 1), (7, 1), (11, 1), (79, 1), (1217, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_79, prime_1217, trivial⟩ (by decide +kernel)
  · exact safe_of_check 235 [(2, 5), (7, 1), (17, 1), (29, 1), (27617, 1)] ⟨prime_2, prime_7, prime_17, prime_29, prime_27617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 236 [(5, 1), (13, 1), (233, 1), (239, 1), (857, 1)] ⟨prime_5, prime_13, prime_233, prime_239, prime_857, trivial⟩ (by decide +kernel)
  · exact safe_of_check 237 [(2, 6), (3, 5), (5, 1), (13, 1), (3121, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_3121, trivial⟩ (by decide +kernel)
  · exact safe_of_check 238 [(5, 1), (47, 1), (181, 1), (241, 1), (313, 1)] ⟨prime_5, prime_47, prime_181, prime_241, prime_313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 239 [(2, 4), (5, 1), (11, 2), (29, 1), (59, 1), (197, 1)] ⟨prime_2, prime_5, prime_11, prime_29, prime_59, prime_197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 240 [(3, 8), (37, 1), (79, 1), (173, 1)] ⟨prime_3, prime_37, prime_79, prime_173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 241 [(2, 4), (5, 1), (7, 1), (17, 1), (37, 1), (61, 1), (157, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_37, prime_61, prime_157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 242 [(5, 1), (7, 2), (239, 1), (58573, 1)] ⟨prime_5, prime_7, prime_239, prime_58573, trivial⟩ (by decide +kernel)
  · exact safe_of_check 243 [(2, 6), (3, 4), (5, 1), (17, 1), (41, 1), (193, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_41, prime_193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 244 [(5, 1), (13, 1), (19, 1), (241, 1), (11909, 1)] ⟨prime_5, prime_13, prime_19, prime_241, prime_11909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 245 [(2, 5), (11, 2), (13, 1), (31, 1), (2309, 1)] ⟨prime_2, prime_11, prime_13, prime_31, prime_2309, trivial⟩ (by decide +kernel)
  · exact safe_of_check 246 [(3, 8), (5, 2), (83, 1), (269, 1)] ⟨prime_3, prime_5, prime_83, prime_269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 247 [(2, 4), (5, 3), (61, 1), (30509, 1)] ⟨prime_2, prime_5, prime_61, prime_30509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 248 [(5, 1), (7, 2), (137, 1), (251, 1), (449, 1)] ⟨prime_5, prime_7, prime_137, prime_251, prime_449, trivial⟩ (by decide +kernel)
  · exact safe_of_check 249 [(2, 4), (3, 5), (5, 1), (7, 1), (13, 1), (41, 1), (53, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_41, prime_53, trivial⟩ (by decide +kernel)
  · exact safe_of_check 250 [(11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (3677, 1)] ⟨prime_11, prime_13, prime_17, prime_19, prime_23, prime_3677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 251 [(2, 5), (5, 1), (31, 1), (127, 1), (6301, 1)] ⟨prime_2, prime_5, prime_31, prime_127, prime_6301, trivial⟩ (by decide +kernel)
  · exact safe_of_check 252 [(3, 4), (5, 1), (17, 1), (83, 1), (7057, 1)] ⟨prime_3, prime_5, prime_17, prime_83, prime_7057, trivial⟩ (by decide +kernel)
  · exact safe_of_check 253 [(2, 10), (5, 3), (32009, 1)] ⟨prime_2, prime_5, prime_32009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 254 [(5, 2), (29, 1), (89, 1), (251, 1), (257, 1)] ⟨prime_5, prime_29, prime_89, prime_251, prime_257, trivial⟩ (by decide +kernel)
  · exact safe_of_check 255 [(2, 4), (3, 5), (7, 1), (43, 1), (3613, 1)] ⟨prime_2, prime_3, prime_7, prime_43, prime_3613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 256 [(5, 1), (7, 1), (11, 1), (23, 1), (37, 1), (13109, 1)] ⟨prime_5, prime_7, prime_11, prime_23, prime_37, prime_13109, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block08 (h : ℕ) (hlo : 257 ≤ h) (hhi : h ≤ 288) : safe h := by
  interval_cases h
  · exact safe_of_check 257 [(2, 4), (5, 1), (13, 1), (127, 1), (33029, 1)] ⟨prime_2, prime_5, prime_13, prime_127, prime_33029, trivial⟩ (by decide +kernel)
  · exact safe_of_check 258 [(3, 5), (5, 1), (13, 1), (17, 1), (29, 1), (569, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_29, prime_569, trivial⟩ (by decide +kernel)
  · exact safe_of_check 259 [(2, 10), (5, 1), (131, 1), (6709, 1)] ⟨prime_2, prime_5, prime_131, prime_6709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 260 [(17, 1), (41, 1), (97, 1), (257, 1), (263, 1)] ⟨prime_17, prime_41, prime_97, prime_257, prime_263, trivial⟩ (by decide +kernel)
  · exact safe_of_check 261 [(2, 5), (3, 4), (5, 1), (11, 1), (43, 1), (757, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_43, prime_757, trivial⟩ (by decide +kernel)
  · exact safe_of_check 262 [(5, 1), (7, 1), (13, 1), (37, 1), (53, 1), (5281, 1)] ⟨prime_5, prime_7, prime_13, prime_37, prime_53, prime_5281, trivial⟩ (by decide +kernel)
  · exact safe_of_check 263 [(2, 4), (5, 1), (7, 1), (13, 1), (19, 1), (34589, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_19, prime_34589, trivial⟩ (by decide +kernel)
  · exact safe_of_check 264 [(3, 5), (5, 1), (29, 1), (89, 1), (1549, 1)] ⟨prime_3, prime_5, prime_29, prime_89, prime_1549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 265 [(2, 4), (67, 1), (131, 1), (35117, 1)] ⟨prime_2, prime_67, prime_131, prime_35117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 266 [(5, 1), (263, 1), (269, 1), (14153, 1)] ⟨prime_5, prime_263, prime_269, prime_14153, trivial⟩ (by decide +kernel)
  · exact safe_of_check 267 [(2, 5), (3, 6), (5, 1), (11, 1), (17, 1), (233, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_17, prime_233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 268 [(5, 1), (29, 1), (53, 1), (271, 1), (2477, 1)] ⟨prime_5, prime_29, prime_53, prime_271, prime_2477, trivial⟩ (by decide +kernel)
  · exact safe_of_check 269 [(2, 6), (5, 1), (7, 1), (17, 1), (19, 1), (7237, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_19, prime_7237, trivial⟩ (by decide +kernel)
  · exact safe_of_check 270 [(3, 4), (7, 1), (13, 1), (89, 1), (8101, 1)] ⟨prime_3, prime_7, prime_13, prime_89, prime_8101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 271 [(2, 4), (5, 2), (13, 1), (67, 1), (113, 1), (137, 1)] ⟨prime_2, prime_5, prime_13, prime_67, prime_113, prime_137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 272 [(5, 2), (11, 1), (61, 1), (269, 1), (1213, 1)] ⟨prime_5, prime_11, prime_61, prime_269, prime_1213, trivial⟩ (by decide +kernel)
  · exact safe_of_check 273 [(2, 4), (3, 6), (5, 1), (23, 1), (41, 1), (101, 1)] ⟨prime_2, prime_3, prime_5, prime_23, prime_41, prime_101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 274 [(5, 1), (271, 1), (277, 1), (15017, 1)] ⟨prime_5, prime_271, prime_277, prime_15017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 275 [(2, 6), (13, 1), (17, 1), (139, 1), (2909, 1)] ⟨prime_2, prime_13, prime_17, prime_139, prime_2909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 276 [(3, 5), (5, 1), (7, 1), (13, 1), (31, 1), (1693, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_31, prime_1693, trivial⟩ (by decide +kernel)
  · exact safe_of_check 277 [(2, 5), (5, 1), (7, 1), (17, 1), (37, 1), (61, 1), (137, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_37, prime_61, prime_137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 278 [(5, 2), (11, 1), (37, 1), (281, 1), (2089, 1)] ⟨prime_5, prime_11, prime_37, prime_281, prime_2089, trivial⟩ (by decide +kernel)
  · exact safe_of_check 279 [(2, 4), (3, 4), (5, 2), (23, 1), (47, 1), (173, 1)] ⟨prime_2, prime_3, prime_5, prime_23, prime_47, prime_173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 280 [(89, 1), (277, 1), (283, 1), (881, 1)] ⟨prime_89, prime_277, prime_283, prime_881, trivial⟩ (by decide +kernel)
  · exact safe_of_check 281 [(2, 4), (5, 1), (53, 1), (71, 1), (139, 1), (149, 1)] ⟨prime_2, prime_5, prime_53, prime_71, prime_139, prime_149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 282 [(3, 5), (5, 1), (19, 1), (31, 1), (8837, 1)] ⟨prime_3, prime_5, prime_19, prime_31, prime_8837, trivial⟩ (by decide +kernel)
  · exact safe_of_check 283 [(2, 5), (5, 1), (7, 1), (11, 1), (13, 1), (29, 1), (1381, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_13, prime_29, prime_1381, trivial⟩ (by decide +kernel)
  · exact safe_of_check 284 [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (73, 1), (281, 1)] ⟨prime_5, prime_7, prime_13, prime_17, prime_41, prime_73, prime_281, trivial⟩ (by decide +kernel)
  · exact safe_of_check 285 [(2, 7), (3, 5), (47, 1), (4513, 1)] ⟨prime_2, prime_3, prime_47, prime_4513, trivial⟩ (by decide +kernel)
  · exact safe_of_check 286 [(5, 1), (17, 2), (283, 1), (16361, 1)] ⟨prime_5, prime_17, prime_283, prime_16361, trivial⟩ (by decide +kernel)
  · exact safe_of_check 287 [(2, 4), (5, 1), (29, 1), (71, 1), (41189, 1)] ⟨prime_2, prime_5, prime_29, prime_71, prime_41189, trivial⟩ (by decide +kernel)
  · exact safe_of_check 288 [(3, 4), (5, 1), (13, 1), (19, 1), (97, 1), (709, 1)] ⟨prime_3, prime_5, prime_13, prime_19, prime_97, prime_709, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block09 (h : ℕ) (hlo : 289 ≤ h) (hhi : h ≤ 320) : safe h := by
  interval_cases h
  · exact safe_of_check 289 [(2, 4), (5, 1), (11, 1), (13, 1), (73, 1), (8353, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_73, prime_8353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 290 [(7, 1), (41, 1), (241, 1), (293, 1), (349, 1)] ⟨prime_7, prime_41, prime_241, prime_293, prime_349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 291 [(2, 7), (3, 5), (5, 1), (7, 2), (941, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_941, trivial⟩ (by decide +kernel)
  · exact safe_of_check 292 [(5, 1), (17, 2), (59, 1), (269, 1), (317, 1)] ⟨prime_5, prime_17, prime_59, prime_269, prime_317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 293 [(2, 5), (5, 1), (29, 1), (37, 1), (42929, 1)] ⟨prime_2, prime_5, prime_29, prime_37, prime_42929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 294 [(3, 6), (5, 1), (11, 1), (17, 1), (97, 1), (113, 1)] ⟨prime_3, prime_5, prime_11, prime_17, prime_97, prime_113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 295 [(2, 4), (73, 1), (149, 1), (43517, 1)] ⟨prime_2, prime_73, prime_149, prime_43517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 296 [(5, 3), (13, 1), (23, 1), (293, 1), (701, 1)] ⟨prime_5, prime_13, prime_23, prime_293, prime_701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 297 [(2, 4), (3, 4), (5, 2), (7, 2), (13, 2), (29, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_29, trivial⟩ (by decide +kernel)
  · exact safe_of_check 298 [(5, 1), (7, 1), (43, 1), (59, 1), (88813, 1)] ⟨prime_5, prime_7, prime_43, prime_59, prime_88813, trivial⟩ (by decide +kernel)
  · exact safe_of_check 299 [(2, 5), (5, 1), (37, 1), (151, 1), (8941, 1)] ⟨prime_2, prime_5, prime_37, prime_151, prime_8941, trivial⟩ (by decide +kernel)
  · exact safe_of_check 300 [(3, 6), (11, 1), (73, 1), (101, 1), (137, 1)] ⟨prime_3, prime_11, prime_73, prime_101, prime_137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 301 [(2, 6), (5, 1), (13, 1), (17, 1), (19, 1), (41, 1), (149, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_19, prime_41, prime_149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 302 [(5, 1), (13, 1), (23, 1), (53, 1), (61, 1), (1721, 1)] ⟨prime_5, prime_13, prime_23, prime_53, prime_61, prime_1721, trivial⟩ (by decide +kernel)
  · exact safe_of_check 303 [(2, 4), (3, 5), (5, 2), (17, 1), (5101, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_5101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 304 [(5, 2), (7, 1), (43, 1), (307, 1), (3697, 1)] ⟨prime_5, prime_7, prime_43, prime_307, prime_3697, trivial⟩ (by decide +kernel)
  · exact safe_of_check 305 [(2, 4), (7, 1), (11, 1), (151, 1), (181, 1), (257, 1)] ⟨prime_2, prime_7, prime_11, prime_151, prime_181, prime_257, trivial⟩ (by decide +kernel)
  · exact safe_of_check 306 [(3, 4), (5, 1), (101, 1), (103, 1), (2081, 1)] ⟨prime_3, prime_5, prime_101, prime_103, prime_2081, trivial⟩ (by decide +kernel)
  · exact safe_of_check 307 [(2, 6), (5, 1), (19, 1), (31, 1), (47129, 1)] ⟨prime_2, prime_5, prime_19, prime_31, prime_47129, trivial⟩ (by decide +kernel)
  · exact safe_of_check 308 [(5, 1), (61, 1), (311, 1), (94873, 1)] ⟨prime_5, prime_61, prime_311, prime_94873, trivial⟩ (by decide +kernel)
  · exact safe_of_check 309 [(2, 5), (3, 5), (5, 1), (13, 1), (17, 1), (1061, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_17, prime_1061, trivial⟩ (by decide +kernel)
  · exact safe_of_check 310 [(13, 1), (307, 1), (313, 1), (7393, 1)] ⟨prime_13, prime_307, prime_313, prime_7393, trivial⟩ (by decide +kernel)
  · exact safe_of_check 311 [(2, 4), (5, 1), (7, 1), (11, 1), (17, 1), (157, 1), (569, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_17, prime_157, prime_569, trivial⟩ (by decide +kernel)
  · exact safe_of_check 312 [(3, 5), (5, 1), (7, 1), (29, 1), (103, 1), (373, 1)] ⟨prime_3, prime_5, prime_7, prime_29, prime_103, prime_373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 313 [(2, 4), (5, 1), (31, 1), (79, 1), (48989, 1)] ⟨prime_2, prime_5, prime_31, prime_79, prime_48989, trivial⟩ (by decide +kernel)
  · exact safe_of_check 314 [(5, 1), (13, 1), (37, 1), (41, 1), (311, 1), (317, 1)] ⟨prime_5, prime_13, prime_37, prime_41, prime_311, prime_317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 315 [(2, 5), (3, 4), (13, 1), (37, 1), (53, 1), (149, 1)] ⟨prime_2, prime_3, prime_13, prime_37, prime_53, prime_149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 316 [(5, 1), (11, 1), (29, 1), (313, 1), (19973, 1)] ⟨prime_5, prime_11, prime_29, prime_313, prime_19973, trivial⟩ (by decide +kernel)
  · exact safe_of_check 317 [(2, 8), (5, 1), (109, 1), (157, 1), (461, 1)] ⟨prime_2, prime_5, prime_109, prime_157, prime_461, trivial⟩ (by decide +kernel)
  · exact safe_of_check 318 [(3, 5), (5, 1), (7, 1), (17, 1), (107, 1), (661, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_107, prime_661, trivial⟩ (by decide +kernel)
  · exact safe_of_check 319 [(2, 4), (5, 1), (7, 1), (23, 1), (79, 1), (10177, 1)] ⟨prime_2, prime_5, prime_7, prime_23, prime_79, prime_10177, trivial⟩ (by decide +kernel)
  · exact safe_of_check 320 [(17, 1), (19, 1), (317, 1), (102409, 1)] ⟨prime_17, prime_19, prime_317, prime_102409, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block10 (h : ℕ) (hlo : 321 ≤ h) (hhi : h ≤ 352) : safe h := by
  interval_cases h
  · exact safe_of_check 321 [(2, 4), (3, 7), (5, 2), (53, 1), (229, 1)] ⟨prime_2, prime_3, prime_5, prime_53, prime_229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 322 [(5, 2), (11, 1), (13, 1), (29, 1), (97, 1), (1069, 1)] ⟨prime_5, prime_11, prime_13, prime_29, prime_97, prime_1069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 323 [(2, 8), (5, 1), (13, 1), (163, 1), (4013, 1)] ⟨prime_2, prime_5, prime_13, prime_163, prime_4013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 324 [(3, 4), (5, 1), (107, 1), (109, 1), (2333, 1)] ⟨prime_3, prime_5, prime_107, prime_109, prime_2333, trivial⟩ (by decide +kernel)
  · exact safe_of_check 325 [(2, 5), (7, 1), (23, 1), (41, 1), (52817, 1)] ⟨prime_2, prime_7, prime_23, prime_41, prime_52817, trivial⟩ (by decide +kernel)
  · exact safe_of_check 326 [(5, 1), (7, 1), (17, 1), (19, 1), (29, 1), (47, 1), (733, 1)] ⟨prime_5, prime_7, prime_17, prime_19, prime_29, prime_47, prime_733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 327 [(2, 4), (3, 7), (5, 1), (11, 1), (13, 1), (457, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_13, prime_457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 328 [(5, 2), (13, 1), (17, 1), (331, 1), (6329, 1)] ⟨prime_5, prime_13, prime_17, prime_331, prime_6329, trivial⟩ (by decide +kernel)
  · exact safe_of_check 329 [(2, 4), (5, 3), (83, 1), (163, 1), (433, 1)] ⟨prime_2, prime_5, prime_83, prime_163, prime_433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 330 [(3, 5), (37, 1), (109, 1), (12101, 1)] ⟨prime_3, prime_37, prime_109, prime_12101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 331 [(2, 5), (5, 1), (41, 1), (167, 1), (10957, 1)] ⟨prime_2, prime_5, prime_41, prime_167, prime_10957, trivial⟩ (by decide +kernel)
  · exact safe_of_check 332 [(5, 1), (7, 1), (47, 1), (67, 1), (110233, 1)] ⟨prime_5, prime_7, prime_47, prime_67, prime_110233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 333 [(2, 6), (3, 4), (5, 1), (7, 1), (11, 1), (61, 1), (101, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_61, prime_101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 334 [(5, 1), (53, 1), (331, 1), (337, 1), (421, 1)] ⟨prime_5, prime_53, prime_331, prime_337, prime_421, trivial⟩ (by decide +kernel)
  · exact safe_of_check 335 [(2, 4), (13, 2), (17, 1), (83, 1), (3301, 1)] ⟨prime_2, prime_13, prime_17, prime_83, prime_3301, trivial⟩ (by decide +kernel)
  · exact safe_of_check 336 [(3, 5), (5, 1), (13, 1), (37, 1), (113, 1), (193, 1)] ⟨prime_3, prime_5, prime_13, prime_37, prime_113, prime_193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 337 [(2, 4), (5, 1), (17, 1), (109, 1), (167, 1), (521, 1)] ⟨prime_2, prime_5, prime_17, prime_109, prime_167, prime_521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 338 [(5, 1), (11, 1), (31, 1), (61, 1), (67, 1), (1873, 1)] ⟨prime_5, prime_11, prime_31, prime_61, prime_67, prime_1873, trivial⟩ (by decide +kernel)
  · exact safe_of_check 339 [(2, 6), (3, 5), (5, 1), (7, 1), (19, 1), (1277, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_19, prime_1277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 340 [(7, 3), (13, 1), (337, 1), (8893, 1)] ⟨prime_7, prime_13, prime_337, prime_8893, trivial⟩ (by decide +kernel)
  · exact safe_of_check 341 [(2, 5), (5, 1), (13, 2), (29, 1), (43, 1), (401, 1)] ⟨prime_2, prime_5, prime_13, prime_29, prime_43, prime_401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 342 [(3, 4), (5, 1), (23, 1), (41, 1), (113, 1), (317, 1)] ⟨prime_3, prime_5, prime_23, prime_41, prime_113, prime_317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 343 [(2, 4), (5, 1), (17, 1), (89, 1), (173, 1), (661, 1)] ⟨prime_2, prime_5, prime_17, prime_89, prime_173, prime_661, trivial⟩ (by decide +kernel)
  · exact safe_of_check 344 [(5, 1), (11, 1), (31, 1), (347, 1), (23669, 1)] ⟨prime_5, prime_11, prime_31, prime_347, prime_23669, trivial⟩ (by decide +kernel)
  · exact safe_of_check 345 [(2, 4), (3, 5), (17, 1), (19, 1), (29, 1), (389, 1)] ⟨prime_2, prime_3, prime_17, prime_19, prime_29, prime_389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 346 [(5, 2), (7, 3), (349, 1), (4789, 1)] ⟨prime_5, prime_7, prime_349, prime_4789, trivial⟩ (by decide +kernel)
  · exact safe_of_check 347 [(2, 5), (5, 2), (7, 1), (43, 1), (60209, 1)] ⟨prime_2, prime_5, prime_7, prime_43, prime_60209, trivial⟩ (by decide +kernel)
  · exact safe_of_check 348 [(3, 6), (5, 1), (13, 1), (23, 1), (13457, 1)] ⟨prime_3, prime_5, prime_13, prime_23, prime_13457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 349 [(2, 7), (5, 1), (11, 1), (13, 1), (173, 1), (937, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_173, prime_937, trivial⟩ (by decide +kernel)
  · exact safe_of_check 350 [(347, 1), (353, 1), (122509, 1)] ⟨prime_347, prime_353, prime_122509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 351 [(2, 4), (3, 4), (5, 1), (29, 1), (37, 2), (59, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_37, prime_59, trivial⟩ (by decide +kernel)
  · exact safe_of_check 352 [(5, 1), (17, 1), (37, 1), (71, 1), (197, 1), (349, 1)] ⟨prime_5, prime_17, prime_37, prime_71, prime_197, prime_349, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block11 (h : ℕ) (hlo : 353 ≤ h) (hhi : h ≤ 384) : safe h := by
  interval_cases h
  · exact safe_of_check 353 [(2, 4), (5, 2), (7, 1), (13, 1), (89, 1), (4793, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_89, prime_4793, trivial⟩ (by decide +kernel)
  · exact safe_of_check 354 [(3, 6), (5, 2), (7, 1), (13, 1), (17, 1), (557, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_17, prime_557, trivial⟩ (by decide +kernel)
  · exact safe_of_check 355 [(2, 7), (11, 1), (29, 1), (41, 1), (53, 1), (179, 1)] ⟨prime_2, prime_11, prime_29, prime_41, prime_53, prime_179, trivial⟩ (by decide +kernel)
  · exact safe_of_check 356 [(5, 1), (353, 1), (359, 1), (25349, 1)] ⟨prime_5, prime_353, prime_359, prime_25349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 357 [(2, 5), (3, 5), (5, 1), (59, 1), (73, 1), (97, 1)] ⟨prime_2, prime_3, prime_5, prime_59, prime_73, prime_97, trivial⟩ (by decide +kernel)
  · exact safe_of_check 358 [(5, 1), (19, 2), (71, 1), (128173, 1)] ⟨prime_5, prime_19, prime_71, prime_128173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 359 [(2, 4), (5, 1), (89, 1), (181, 1), (12889, 1)] ⟨prime_2, prime_5, prime_89, prime_181, prime_12889, trivial⟩ (by decide +kernel)
  · exact safe_of_check 360 [(3, 4), (7, 1), (11, 2), (17, 1), (14401, 1)] ⟨prime_3, prime_7, prime_11, prime_17, prime_14401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 361 [(2, 4), (5, 1), (7, 1), (13, 1), (179, 1), (13033, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_179, prime_13033, trivial⟩ (by decide +kernel)
  · exact safe_of_check 362 [(5, 1), (13, 1), (17, 1), (73, 1), (359, 1), (593, 1)] ⟨prime_5, prime_13, prime_17, prime_73, prime_359, prime_593, trivial⟩ (by decide +kernel)
  · exact safe_of_check 363 [(2, 5), (3, 5), (5, 1), (61, 1), (7321, 1)] ⟨prime_2, prime_3, prime_5, prime_61, prime_7321, trivial⟩ (by decide +kernel)
  · exact safe_of_check 364 [(5, 1), (19, 2), (367, 1), (26501, 1)] ⟨prime_5, prime_19, prime_367, prime_26501, trivial⟩ (by decide +kernel)
  · exact safe_of_check 365 [(2, 6), (23, 1), (181, 1), (66617, 1)] ⟨prime_2, prime_23, prime_181, prime_66617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 366 [(3, 5), (5, 1), (11, 2), (13, 1), (41, 1), (229, 1)] ⟨prime_3, prime_5, prime_11, prime_13, prime_41, prime_229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 367 [(2, 4), (5, 1), (7, 1), (13, 1), (37, 1), (67349, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_37, prime_67349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 368 [(5, 1), (7, 1), (53, 1), (73, 1), (135433, 1)] ⟨prime_5, prime_7, prime_53, prime_73, prime_135433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 369 [(2, 4), (3, 4), (5, 1), (17, 1), (31, 1), (61, 1), (89, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_31, prime_61, prime_89, trivial⟩ (by decide +kernel)
  · exact safe_of_check 370 [(29, 1), (367, 1), (373, 1), (4721, 1)] ⟨prime_29, prime_367, prime_373, prime_4721, trivial⟩ (by decide +kernel)
  · exact safe_of_check 371 [(2, 6), (5, 2), (11, 1), (17, 1), (23, 1), (2753, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_23, prime_2753, trivial⟩ (by decide +kernel)
  · exact safe_of_check 372 [(3, 5), (5, 3), (41, 1), (15377, 1)] ⟨prime_3, prime_5, prime_41, prime_15377, trivial⟩ (by decide +kernel)
  · exact safe_of_check 373 [(2, 5), (5, 1), (37, 1), (47, 1), (73, 1), (953, 1)] ⟨prime_2, prime_5, prime_37, prime_47, prime_73, prime_953, trivial⟩ (by decide +kernel)
  · exact safe_of_check 374 [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (101, 1), (277, 1)] ⟨prime_5, prime_7, prime_13, prime_29, prime_53, prime_101, prime_277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 375 [(2, 4), (3, 6), (7, 1), (13, 1), (31, 1), (601, 1)] ⟨prime_2, prime_3, prime_7, prime_13, prime_31, prime_601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 376 [(5, 1), (373, 1), (379, 1), (28277, 1)] ⟨prime_5, prime_373, prime_379, prime_28277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 377 [(2, 4), (5, 1), (11, 1), (17, 1), (19, 1), (71069, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_19, prime_71069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 378 [(3, 4), (5, 3), (127, 1), (15877, 1)] ⟨prime_3, prime_5, prime_127, prime_15877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 379 [(2, 5), (5, 2), (13, 2), (17, 1), (47, 1), (191, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_47, prime_191, trivial⟩ (by decide +kernel)
  · exact safe_of_check 380 [(13, 1), (29, 1), (383, 1), (144409, 1)] ⟨prime_13, prime_29, prime_383, prime_144409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 381 [(2, 9), (3, 6), (5, 1), (7, 1), (1613, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_1613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 382 [(5, 1), (7, 1), (11, 1), (379, 1), (145933, 1)] ⟨prime_5, prime_7, prime_11, prime_379, prime_145933, trivial⟩ (by decide +kernel)
  · exact safe_of_check 383 [(2, 4), (5, 1), (19, 1), (41, 1), (193, 1), (1789, 1)] ⟨prime_2, prime_5, prime_19, prime_41, prime_193, prime_1789, trivial⟩ (by decide +kernel)
  · exact safe_of_check 384 [(3, 5), (5, 1), (29, 1), (43, 1), (113, 1), (127, 1)] ⟨prime_3, prime_5, prime_29, prime_43, prime_113, prime_127, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block12 (h : ℕ) (hlo : 385 ≤ h) (hhi : h ≤ 416) : safe h := by
  interval_cases h
  · exact safe_of_check 385 [(2, 4), (97, 1), (137, 1), (191, 1), (541, 1)] ⟨prime_2, prime_97, prime_137, prime_191, prime_541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 386 [(5, 1), (17, 1), (383, 1), (389, 1), (1753, 1)] ⟨prime_5, prime_17, prime_383, prime_389, prime_1753, trivial⟩ (by decide +kernel)
  · exact safe_of_check 387 [(2, 9), (3, 4), (5, 1), (13, 1), (53, 1), (157, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_53, prime_157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 388 [(5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1), (37, 1), (313, 1)] ⟨prime_5, prime_7, prime_11, prime_13, prime_17, prime_23, prime_37, prime_313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 389 [(2, 5), (5, 1), (7, 2), (37, 1), (193, 1), (409, 1)] ⟨prime_2, prime_5, prime_7, prime_37, prime_193, prime_409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 390 [(3, 5), (43, 1), (131, 1), (16901, 1)] ⟨prime_3, prime_43, prime_131, prime_16901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 391 [(2, 4), (5, 1), (97, 1), (197, 1), (15289, 1)] ⟨prime_2, prime_5, prime_97, prime_197, prime_15289, trivial⟩ (by decide +kernel)
  · exact safe_of_check 392 [(5, 1), (13, 1), (79, 1), (389, 1), (11821, 1)] ⟨prime_5, prime_13, prime_79, prime_389, prime_11821, trivial⟩ (by decide +kernel)
  · exact safe_of_check 393 [(2, 4), (3, 5), (5, 1), (11, 1), (13, 1), (8581, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_13, prime_8581, trivial⟩ (by decide +kernel)
  · exact safe_of_check 394 [(5, 1), (17, 1), (23, 1), (61, 1), (397, 1), (509, 1)] ⟨prime_5, prime_17, prime_23, prime_61, prime_397, prime_509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 395 [(2, 5), (7, 2), (199, 1), (78017, 1)] ⟨prime_2, prime_7, prime_199, prime_78017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 396 [(3, 4), (5, 2), (7, 1), (17, 1), (19, 1), (41, 1), (131, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_19, prime_41, prime_131, trivial⟩ (by decide +kernel)
  · exact safe_of_check 397 [(2, 6), (5, 2), (197, 1), (78809, 1)] ⟨prime_2, prime_5, prime_197, prime_78809, trivial⟩ (by decide +kernel)
  · exact safe_of_check 398 [(5, 1), (79, 1), (157, 1), (401, 1), (1009, 1)] ⟨prime_5, prime_79, prime_157, prime_401, prime_1009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 399 [(2, 4), (3, 5), (5, 1), (11, 1), (29, 1), (61, 1), (67, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_29, prime_61, prime_67, trivial⟩ (by decide +kernel)
  · exact safe_of_check 400 [(13, 1), (31, 1), (397, 1), (160009, 1)] ⟨prime_13, prime_31, prime_397, prime_160009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 401 [(2, 4), (5, 1), (13, 1), (101, 1), (199, 1), (1237, 1)] ⟨prime_2, prime_5, prime_13, prime_101, prime_199, prime_1237, trivial⟩ (by decide +kernel)
  · exact safe_of_check 402 [(3, 7), (5, 1), (7, 1), (19, 1), (17957, 1)] ⟨prime_3, prime_5, prime_7, prime_19, prime_17957, trivial⟩ (by decide +kernel)
  · exact safe_of_check 403 [(2, 6), (5, 2), (7, 1), (17, 2), (29, 1), (281, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_29, prime_281, trivial⟩ (by decide +kernel)
  · exact safe_of_check 404 [(5, 2), (11, 1), (37, 1), (401, 1), (6529, 1)] ⟨prime_5, prime_11, prime_37, prime_401, prime_6529, trivial⟩ (by decide +kernel)
  · exact safe_of_check 405 [(2, 5), (3, 4), (13, 1), (17, 1), (67, 1), (701, 1)] ⟨prime_2, prime_3, prime_13, prime_17, prime_67, prime_701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 406 [(5, 1), (13, 1), (31, 1), (409, 1), (32969, 1)] ⟨prime_5, prime_13, prime_31, prime_409, prime_32969, trivial⟩ (by decide +kernel)
  · exact safe_of_check 407 [(2, 4), (5, 1), (41, 1), (101, 1), (113, 1), (733, 1)] ⟨prime_2, prime_5, prime_41, prime_101, prime_113, prime_733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 408 [(3, 7), (5, 1), (53, 1), (137, 1), (349, 1)] ⟨prime_3, prime_5, prime_53, prime_137, prime_349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 409 [(2, 4), (5, 1), (7, 1), (29, 1), (103, 1), (16729, 1)] ⟨prime_2, prime_5, prime_7, prime_29, prime_103, prime_16729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 410 [(7, 1), (11, 1), (37, 1), (59, 1), (168109, 1)] ⟨prime_7, prime_11, prime_37, prime_59, prime_168109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 411 [(2, 5), (3, 5), (5, 1), (17, 1), (23, 1), (1877, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_23, prime_1877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 412 [(5, 1), (83, 1), (409, 1), (169753, 1)] ⟨prime_5, prime_83, prime_409, prime_169753, trivial⟩ (by decide +kernel)
  · exact safe_of_check 413 [(2, 7), (5, 1), (13, 1), (17, 1), (29, 1), (41, 1), (173, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_29, prime_41, prime_173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 414 [(3, 4), (5, 1), (13, 1), (137, 1), (139, 1), (293, 1)] ⟨prime_3, prime_5, prime_13, prime_137, prime_139, prime_293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 415 [(2, 4), (11, 1), (19, 1), (103, 1), (86117, 1)] ⟨prime_2, prime_11, prime_19, prime_103, prime_86117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 416 [(5, 1), (7, 1), (59, 1), (419, 1), (34613, 1)] ⟨prime_5, prime_7, prime_59, prime_419, prime_34613, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block13 (h : ℕ) (hlo : 417 ≤ h) (hhi : h ≤ 448) : safe h := by
  interval_cases h
  · exact safe_of_check 417 [(2, 4), (3, 5), (5, 1), (7, 1), (23, 1), (9661, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_23, prime_9661, trivial⟩ (by decide +kernel)
  · exact safe_of_check 418 [(5, 1), (13, 1), (83, 1), (421, 1), (13441, 1)] ⟨prime_5, prime_13, prime_83, prime_421, prime_13441, trivial⟩ (by decide +kernel)
  · exact safe_of_check 419 [(2, 7), (5, 1), (13, 1), (97, 1), (181, 1), (211, 1)] ⟨prime_2, prime_5, prime_13, prime_97, prime_181, prime_211, trivial⟩ (by decide +kernel)
  · exact safe_of_check 420 [(3, 5), (17, 1), (47, 1), (139, 1), (1153, 1)] ⟨prime_3, prime_17, prime_47, prime_139, prime_1153, trivial⟩ (by decide +kernel)
  · exact safe_of_check 421 [(2, 5), (5, 3), (11, 1), (19, 1), (53, 1), (709, 1)] ⟨prime_2, prime_5, prime_11, prime_19, prime_53, prime_709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 422 [(5, 2), (17, 1), (419, 1), (178093, 1)] ⟨prime_5, prime_17, prime_419, prime_178093, trivial⟩ (by decide +kernel)
  · exact safe_of_check 423 [(2, 4), (3, 4), (5, 1), (7, 1), (71, 1), (9941, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_71, prime_9941, trivial⟩ (by decide +kernel)
  · exact safe_of_check 424 [(5, 1), (7, 1), (41, 1), (61, 1), (421, 1), (877, 1)] ⟨prime_5, prime_7, prime_41, prime_61, prime_421, prime_877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 425 [(2, 4), (37, 1), (107, 1), (211, 1), (2441, 1)] ⟨prime_2, prime_37, prime_107, prime_211, prime_2441, trivial⟩ (by decide +kernel)
  · exact safe_of_check 426 [(3, 5), (5, 1), (11, 1), (13, 1), (37, 1), (47, 1), (109, 1)] ⟨prime_3, prime_5, prime_11, prime_13, prime_37, prime_47, prime_109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 427 [(2, 5), (5, 1), (13, 1), (43, 1), (53, 1), (7013, 1)] ⟨prime_2, prime_5, prime_13, prime_43, prime_53, prime_7013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 428 [(5, 2), (17, 1), (29, 1), (431, 1), (6317, 1)] ⟨prime_5, prime_17, prime_29, prime_431, prime_6317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 429 [(2, 6), (3, 6), (5, 2), (71, 1), (409, 1)] ⟨prime_2, prime_3, prime_5, prime_71, prime_409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 430 [(7, 1), (17, 1), (61, 1), (73, 1), (149, 1), (433, 1)] ⟨prime_7, prime_17, prime_61, prime_73, prime_149, prime_433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 431 [(2, 4), (5, 1), (7, 1), (13, 1), (31, 1), (107, 1), (1429, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_31, prime_107, prime_1429, trivial⟩ (by decide +kernel)
  · exact safe_of_check 432 [(3, 4), (5, 1), (11, 1), (13, 1), (29, 1), (89, 1), (233, 1)] ⟨prime_3, prime_5, prime_11, prime_13, prime_29, prime_89, prime_233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 433 [(2, 4), (5, 1), (43, 1), (109, 1), (241, 1), (389, 1)] ⟨prime_2, prime_5, prime_43, prime_109, prime_241, prime_389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 434 [(5, 1), (19, 1), (23, 1), (101, 1), (373, 1), (431, 1)] ⟨prime_5, prime_19, prime_23, prime_101, prime_373, prime_431, trivial⟩ (by decide +kernel)
  · exact safe_of_check 435 [(2, 6), (3, 6), (73, 1), (10513, 1)] ⟨prime_2, prime_3, prime_73, prime_10513, trivial⟩ (by decide +kernel)
  · exact safe_of_check 436 [(5, 1), (193, 1), (197, 1), (433, 1), (439, 1)] ⟨prime_5, prime_193, prime_197, prime_433, prime_439, trivial⟩ (by decide +kernel)
  · exact safe_of_check 437 [(2, 5), (5, 1), (7, 1), (11, 1), (17, 1), (31, 1), (41, 1), (137, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_17, prime_31, prime_41, prime_137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 438 [(3, 5), (5, 1), (7, 2), (29, 1), (21317, 1)] ⟨prime_3, prime_5, prime_7, prime_29, prime_21317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 439 [(2, 4), (5, 1), (13, 1), (17, 1), (109, 1), (19273, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_109, prime_19273, trivial⟩ (by decide +kernel)
  · exact safe_of_check 440 [(13, 1), (19, 1), (23, 1), (53, 1), (281, 1), (443, 1)] ⟨prime_13, prime_19, prime_23, prime_53, prime_281, prime_443, trivial⟩ (by decide +kernel)
  · exact safe_of_check 441 [(2, 4), (3, 4), (5, 1), (37, 1), (73, 1), (2161, 1)] ⟨prime_2, prime_3, prime_5, prime_37, prime_73, prime_2161, trivial⟩ (by decide +kernel)
  · exact safe_of_check 442 [(5, 1), (29, 1), (89, 1), (439, 1), (6737, 1)] ⟨prime_5, prime_29, prime_89, prime_439, prime_6737, trivial⟩ (by decide +kernel)
  · exact safe_of_check 443 [(2, 5), (5, 1), (11, 1), (223, 1), (98129, 1)] ⟨prime_2, prime_5, prime_11, prime_223, prime_98129, trivial⟩ (by decide +kernel)
  · exact safe_of_check 444 [(3, 5), (5, 1), (7, 2), (13, 1), (149, 1), (337, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_149, prime_337, trivial⟩ (by decide +kernel)
  · exact safe_of_check 445 [(2, 8), (7, 1), (13, 1), (17, 1), (99017, 1)] ⟨prime_2, prime_7, prime_13, prime_17, prime_99017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 446 [(5, 2), (73, 1), (109, 1), (443, 1), (449, 1)] ⟨prime_5, prime_73, prime_109, prime_443, prime_449, trivial⟩ (by decide +kernel)
  · exact safe_of_check 447 [(2, 4), (3, 5), (5, 2), (17, 1), (37, 1), (653, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_37, prime_653, trivial⟩ (by decide +kernel)
  · exact safe_of_check 448 [(5, 1), (11, 1), (41, 1), (89, 1), (200713, 1)] ⟨prime_5, prime_11, prime_41, prime_89, prime_200713, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block14 (h : ℕ) (hlo : 449 ≤ h) (hhi : h ≤ 480) : safe h := by
  interval_cases h
  · exact safe_of_check 449 [(2, 4), (5, 1), (113, 1), (223, 1), (20161, 1)] ⟨prime_2, prime_5, prime_113, prime_223, prime_20161, trivial⟩ (by decide +kernel)
  · exact safe_of_check 450 [(3, 4), (149, 1), (151, 1), (22501, 1)] ⟨prime_3, prime_149, prime_151, prime_22501, trivial⟩ (by decide +kernel)
  · exact safe_of_check 451 [(2, 8), (5, 1), (7, 1), (227, 1), (20341, 1)] ⟨prime_2, prime_5, prime_7, prime_227, prime_20341, trivial⟩ (by decide +kernel)
  · exact safe_of_check 452 [(5, 1), (7, 1), (13, 1), (173, 1), (449, 1), (1181, 1)] ⟨prime_5, prime_7, prime_13, prime_173, prime_449, prime_1181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 453 [(2, 5), (3, 5), (5, 2), (13, 1), (19, 1), (877, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_19, prime_877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 454 [(5, 3), (11, 1), (17, 1), (41, 1), (97, 1), (457, 1)] ⟨prime_5, prime_11, prime_17, prime_41, prime_97, prime_457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 455 [(2, 4), (61, 1), (113, 1), (229, 1), (1697, 1)] ⟨prime_2, prime_61, prime_113, prime_229, prime_1697, trivial⟩ (by decide +kernel)
  · exact safe_of_check 456 [(3, 6), (5, 1), (17, 1), (151, 1), (4621, 1)] ⟨prime_3, prime_5, prime_17, prime_151, prime_4621, trivial⟩ (by decide +kernel)
  · exact safe_of_check 457 [(2, 4), (5, 1), (13, 1), (23, 1), (29, 1), (227, 1), (277, 1)] ⟨prime_2, prime_5, prime_13, prime_23, prime_29, prime_227, prime_277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 458 [(5, 1), (7, 1), (13, 1), (89, 1), (461, 1), (2357, 1)] ⟨prime_5, prime_7, prime_13, prime_89, prime_461, prime_2357, trivial⟩ (by decide +kernel)
  · exact safe_of_check 459 [(2, 5), (3, 4), (5, 1), (7, 1), (11, 1), (19, 1), (2341, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_19, prime_2341, trivial⟩ (by decide +kernel)
  · exact safe_of_check 460 [(61, 1), (457, 1), (463, 1), (3469, 1)] ⟨prime_61, prime_457, prime_463, prime_3469, trivial⟩ (by decide +kernel)
  · exact safe_of_check 461 [(2, 6), (5, 1), (29, 1), (53, 1), (229, 1), (401, 1)] ⟨prime_2, prime_5, prime_29, prime_53, prime_229, prime_401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 462 [(3, 6), (5, 1), (17, 1), (31, 1), (37, 1), (641, 1)] ⟨prime_3, prime_5, prime_17, prime_31, prime_37, prime_641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 463 [(2, 4), (5, 1), (23, 1), (37, 1), (233, 1), (2897, 1)] ⟨prime_2, prime_5, prime_23, prime_37, prime_233, prime_2897, trivial⟩ (by decide +kernel)
  · exact safe_of_check 464 [(5, 1), (17, 2), (149, 1), (461, 1), (467, 1)] ⟨prime_5, prime_17, prime_149, prime_461, prime_467, trivial⟩ (by decide +kernel)
  · exact safe_of_check 465 [(2, 4), (3, 5), (7, 1), (11, 1), (13, 1), (41, 1), (293, 1)] ⟨prime_2, prime_3, prime_7, prime_11, prime_13, prime_41, prime_293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 466 [(5, 1), (7, 1), (13, 2), (67, 1), (257, 1), (463, 1)] ⟨prime_5, prime_7, prime_13, prime_67, prime_257, prime_463, trivial⟩ (by decide +kernel)
  · exact safe_of_check 467 [(2, 6), (5, 1), (29, 1), (47, 1), (109049, 1)] ⟨prime_2, prime_5, prime_29, prime_47, prime_109049, trivial⟩ (by decide +kernel)
  · exact safe_of_check 468 [(3, 4), (5, 1), (31, 1), (157, 1), (24337, 1)] ⟨prime_3, prime_5, prime_31, prime_157, prime_24337, trivial⟩ (by decide +kernel)
  · exact safe_of_check 469 [(2, 5), (5, 1), (59, 1), (233, 1), (21997, 1)] ⟨prime_2, prime_5, prime_59, prime_233, prime_21997, trivial⟩ (by decide +kernel)
  · exact safe_of_check 470 [(11, 1), (13, 1), (43, 1), (467, 1), (16993, 1)] ⟨prime_11, prime_13, prime_43, prime_467, prime_16993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 471 [(2, 4), (3, 5), (5, 2), (13, 1), (17, 1), (29, 1), (79, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_17, prime_29, prime_79, trivial⟩ (by decide +kernel)
  · exact safe_of_check 472 [(5, 2), (7, 1), (19, 1), (67, 1), (222793, 1)] ⟨prime_5, prime_7, prime_19, prime_67, prime_222793, trivial⟩ (by decide +kernel)
  · exact safe_of_check 473 [(2, 4), (5, 1), (7, 1), (17, 1), (47, 1), (111869, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_47, prime_111869, trivial⟩ (by decide +kernel)
  · exact safe_of_check 474 [(3, 5), (5, 1), (53, 1), (157, 1), (4993, 1)] ⟨prime_3, prime_5, prime_53, prime_157, prime_4993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 475 [(2, 5), (59, 1), (101, 1), (239, 1), (1117, 1)] ⟨prime_2, prime_59, prime_101, prime_239, prime_1117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 476 [(5, 1), (11, 1), (43, 1), (479, 1), (45317, 1)] ⟨prime_5, prime_11, prime_43, prime_479, prime_45317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 477 [(2, 7), (3, 4), (5, 1), (79, 1), (12641, 1)] ⟨prime_2, prime_3, prime_5, prime_79, prime_12641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 478 [(5, 2), (13, 1), (19, 1), (37, 1), (41, 1), (5573, 1)] ⟨prime_5, prime_13, prime_19, prime_37, prime_41, prime_5573, trivial⟩ (by decide +kernel)
  · exact safe_of_check 479 [(2, 4), (5, 2), (7, 1), (13, 1), (17, 1), (241, 1), (353, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_17, prime_241, prime_353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 480 [(3, 5), (7, 1), (23, 1), (53, 1), (25601, 1)] ⟨prime_3, prime_7, prime_23, prime_53, prime_25601, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block15 (h : ℕ) (hlo : 481 ≤ h) (hhi : h ≤ 512) : safe h := by
  interval_cases h
  · exact safe_of_check 481 [(2, 4), (5, 1), (11, 2), (17, 1), (239, 1), (1361, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_239, prime_1361, trivial⟩ (by decide +kernel)
  · exact safe_of_check 482 [(5, 1), (97, 1), (479, 1), (232333, 1)] ⟨prime_5, prime_97, prime_479, prime_232333, trivial⟩ (by decide +kernel)
  · exact safe_of_check 483 [(2, 7), (3, 8), (5, 1), (13, 1), (997, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_997, trivial⟩ (by decide +kernel)
  · exact safe_of_check 484 [(5, 1), (13, 1), (37, 1), (487, 1), (46853, 1)] ⟨prime_5, prime_13, prime_37, prime_487, prime_46853, trivial⟩ (by decide +kernel)
  · exact safe_of_check 485 [(2, 5), (61, 1), (241, 1), (117617, 1)] ⟨prime_2, prime_61, prime_241, prime_117617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 486 [(3, 4), (5, 1), (7, 1), (23, 1), (29, 1), (163, 1), (181, 1)] ⟨prime_3, prime_5, prime_7, prime_23, prime_29, prime_163, prime_181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 487 [(2, 4), (5, 1), (7, 2), (11, 2), (118589, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_118589, trivial⟩ (by decide +kernel)
  · exact safe_of_check 488 [(5, 1), (17, 1), (97, 1), (491, 1), (14009, 1)] ⟨prime_5, prime_17, prime_97, prime_491, prime_14009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 489 [(2, 4), (3, 8), (5, 1), (41, 1), (2657, 1)] ⟨prime_2, prime_3, prime_5, prime_41, prime_2657, trivial⟩ (by decide +kernel)
  · exact safe_of_check 490 [(17, 1), (29, 1), (487, 1), (240109, 1)] ⟨prime_17, prime_29, prime_487, prime_240109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 491 [(2, 5), (5, 1), (13, 1), (19, 1), (61, 1), (24109, 1)] ⟨prime_2, prime_5, prime_13, prime_19, prime_61, prime_24109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 492 [(3, 5), (5, 1), (11, 1), (13, 1), (163, 1), (2069, 1)] ⟨prime_3, prime_5, prime_11, prime_13, prime_163, prime_2069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 493 [(2, 6), (5, 1), (7, 2), (31, 1), (53, 1), (2293, 1)] ⟨prime_2, prime_5, prime_7, prime_31, prime_53, prime_2293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 494 [(5, 1), (7, 1), (71, 1), (491, 1), (48809, 1)] ⟨prime_5, prime_7, prime_71, prime_491, prime_48809, trivial⟩ (by decide +kernel)
  · exact safe_of_check 495 [(2, 4), (3, 4), (41, 1), (83, 1), (13613, 1)] ⟨prime_2, prime_3, prime_41, prime_83, prime_13613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 496 [(5, 2), (13, 1), (17, 1), (29, 1), (499, 1), (757, 1)] ⟨prime_5, prime_13, prime_17, prime_29, prime_499, prime_757, trivial⟩ (by decide +kernel)
  · exact safe_of_check 497 [(2, 4), (5, 3), (13, 1), (19, 1), (113, 1), (1093, 1)] ⟨prime_2, prime_5, prime_13, prime_19, prime_113, prime_1093, trivial⟩ (by decide +kernel)
  · exact safe_of_check 498 [(3, 5), (5, 1), (11, 1), (17, 1), (167, 1), (1621, 1)] ⟨prime_3, prime_5, prime_11, prime_17, prime_167, prime_1621, trivial⟩ (by decide +kernel)
  · exact safe_of_check 499 [(2, 6), (5, 1), (31, 1), (37, 1), (251, 1), (673, 1)] ⟨prime_2, prime_5, prime_31, prime_37, prime_251, prime_673, trivial⟩ (by decide +kernel)
  · exact safe_of_check 500 [(7, 1), (29, 1), (37, 1), (71, 1), (233, 1), (503, 1)] ⟨prime_7, prime_29, prime_37, prime_71, prime_233, prime_503, trivial⟩ (by decide +kernel)
  · exact safe_of_check 501 [(2, 5), (3, 5), (5, 1), (7, 1), (83, 1), (2789, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_83, prime_2789, trivial⟩ (by decide +kernel)
  · exact safe_of_check 502 [(5, 1), (101, 1), (499, 1), (252013, 1)] ⟨prime_5, prime_101, prime_499, prime_252013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 503 [(2, 4), (5, 3), (11, 1), (23, 1), (73, 1), (1733, 1)] ⟨prime_2, prime_5, prime_11, prime_23, prime_73, prime_1733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 504 [(3, 4), (5, 2), (13, 2), (167, 1), (1129, 1)] ⟨prime_3, prime_5, prime_13, prime_167, prime_1129, trivial⟩ (by decide +kernel)
  · exact safe_of_check 505 [(2, 4), (13, 1), (17, 1), (127, 1), (251, 1), (577, 1)] ⟨prime_2, prime_13, prime_17, prime_127, prime_251, prime_577, trivial⟩ (by decide +kernel)
  · exact safe_of_check 506 [(5, 1), (41, 1), (503, 1), (509, 1), (1249, 1)] ⟨prime_5, prime_41, prime_503, prime_509, prime_1249, trivial⟩ (by decide +kernel)
  · exact safe_of_check 507 [(2, 5), (3, 5), (5, 1), (7, 1), (17, 1), (14281, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_17, prime_14281, trivial⟩ (by decide +kernel)
  · exact safe_of_check 508 [(5, 1), (7, 1), (73, 1), (101, 1), (421, 1), (613, 1)] ⟨prime_5, prime_7, prime_73, prime_101, prime_421, prime_613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 509 [(2, 11), (5, 1), (11, 1), (13, 1), (23, 1), (1993, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_23, prime_1993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 510 [(3, 6), (13, 2), (19, 1), (28901, 1)] ⟨prime_3, prime_13, prime_19, prime_28901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 511 [(2, 4), (5, 1), (127, 1), (257, 1), (26113, 1)] ⟨prime_2, prime_5, prime_127, prime_257, prime_26113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 512 [(5, 1), (103, 1), (509, 1), (262153, 1)] ⟨prime_5, prime_103, prime_509, prime_262153, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block16 (h : ℕ) (hlo : 513 ≤ h) (hhi : h ≤ 544) : safe h := by
  interval_cases h
  · exact safe_of_check 513 [(2, 4), (3, 4), (5, 1), (17, 1), (43, 1), (14621, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_43, prime_14621, trivial⟩ (by decide +kernel)
  · exact safe_of_check 514 [(5, 1), (7, 1), (11, 1), (47, 1), (53, 1), (73, 1), (997, 1)] ⟨prime_5, prime_7, prime_11, prime_47, prime_53, prime_73, prime_997, trivial⟩ (by decide +kernel)
  · exact safe_of_check 515 [(2, 11), (7, 1), (17, 1), (29, 1), (37, 1), (269, 1)] ⟨prime_2, prime_7, prime_17, prime_29, prime_37, prime_269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 516 [(3, 6), (5, 1), (19, 1), (61, 1), (97, 1), (173, 1)] ⟨prime_3, prime_5, prime_19, prime_61, prime_97, prime_173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 517 [(2, 5), (5, 1), (13, 1), (257, 1), (133649, 1)] ⟨prime_2, prime_5, prime_13, prime_257, prime_133649, trivial⟩ (by decide +kernel)
  · exact safe_of_check 518 [(5, 1), (13, 1), (103, 1), (521, 1), (20641, 1)] ⟨prime_5, prime_13, prime_103, prime_521, prime_20641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 519 [(2, 4), (3, 5), (5, 1), (29, 1), (41, 1), (43, 1), (73, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_41, prime_43, prime_73, trivial⟩ (by decide +kernel)
  · exact safe_of_check 520 [(11, 1), (47, 1), (113, 1), (523, 1), (2393, 1)] ⟨prime_11, prime_47, prime_113, prime_523, prime_2393, trivial⟩ (by decide +kernel)
  · exact safe_of_check 521 [(2, 4), (5, 2), (7, 1), (37, 1), (61, 1), (89, 1), (131, 1)] ⟨prime_2, prime_5, prime_7, prime_37, prime_61, prime_89, prime_131, trivial⟩ (by decide +kernel)
  · exact safe_of_check 522 [(3, 4), (5, 2), (7, 1), (13, 1), (17, 1), (137, 1), (173, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_17, prime_137, prime_173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 523 [(2, 5), (5, 1), (13, 1), (263, 1), (136769, 1)] ⟨prime_2, prime_5, prime_13, prime_263, prime_136769, trivial⟩ (by decide +kernel)
  · exact safe_of_check 524 [(5, 1), (17, 1), (31, 1), (521, 1), (54917, 1)] ⟨prime_5, prime_17, prime_31, prime_521, prime_54917, trivial⟩ (by decide +kernel)
  · exact safe_of_check 525 [(2, 6), (3, 5), (11, 1), (29, 1), (15313, 1)] ⟨prime_2, prime_3, prime_11, prime_29, prime_15313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 526 [(5, 1), (23, 2), (523, 1), (55337, 1)] ⟨prime_5, prime_23, prime_523, prime_55337, trivial⟩ (by decide +kernel)
  · exact safe_of_check 527 [(2, 4), (5, 1), (53, 1), (131, 1), (138869, 1)] ⟨prime_2, prime_5, prime_53, prime_131, prime_138869, trivial⟩ (by decide +kernel)
  · exact safe_of_check 528 [(3, 5), (5, 2), (7, 1), (59, 1), (30977, 1)] ⟨prime_3, prime_5, prime_7, prime_59, prime_30977, trivial⟩ (by decide +kernel)
  · exact safe_of_check 529 [(2, 4), (5, 2), (7, 1), (19, 1), (29, 1), (193, 1), (263, 1)] ⟨prime_2, prime_5, prime_7, prime_19, prime_29, prime_193, prime_263, trivial⟩ (by decide +kernel)
  · exact safe_of_check 530 [(13, 1), (17, 1), (31, 1), (41, 1), (280909, 1)] ⟨prime_13, prime_17, prime_31, prime_41, prime_280909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 531 [(2, 6), (3, 4), (5, 1), (11, 1), (13, 1), (89, 1), (241, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_13, prime_89, prime_241, trivial⟩ (by decide +kernel)
  · exact safe_of_check 532 [(5, 1), (17, 1), (23, 2), (107, 1), (16649, 1)] ⟨prime_5, prime_17, prime_23, prime_107, prime_16649, trivial⟩ (by decide +kernel)
  · exact safe_of_check 533 [(2, 5), (5, 1), (53, 1), (67, 1), (142049, 1)] ⟨prime_2, prime_5, prime_53, prime_67, prime_142049, trivial⟩ (by decide +kernel)
  · exact safe_of_check 534 [(3, 5), (5, 1), (59, 1), (179, 1), (6337, 1)] ⟨prime_3, prime_5, prime_59, prime_179, prime_6337, trivial⟩ (by decide +kernel)
  · exact safe_of_check 535 [(2, 4), (7, 1), (13, 1), (19, 1), (101, 1), (109, 1), (269, 1)] ⟨prime_2, prime_7, prime_13, prime_19, prime_101, prime_109, prime_269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 536 [(5, 1), (7, 2), (11, 1), (13, 1), (37, 1), (41, 1), (1553, 1)] ⟨prime_5, prime_7, prime_11, prime_13, prime_37, prime_41, prime_1553, trivial⟩ (by decide +kernel)
  · exact safe_of_check 537 [(2, 4), (3, 6), (5, 1), (37, 1), (89, 1), (433, 1)] ⟨prime_2, prime_3, prime_5, prime_37, prime_89, prime_433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 538 [(5, 1), (107, 1), (541, 1), (289453, 1)] ⟨prime_5, prime_107, prime_541, prime_289453, trivial⟩ (by decide +kernel)
  · exact safe_of_check 539 [(2, 5), (5, 1), (17, 1), (67, 1), (271, 1), (1709, 1)] ⟨prime_2, prime_5, prime_17, prime_67, prime_271, prime_1709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 540 [(3, 4), (179, 1), (181, 1), (32401, 1)] ⟨prime_3, prime_179, prime_181, prime_32401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 541 [(2, 7), (5, 1), (17, 1), (269, 1), (29269, 1)] ⟨prime_2, prime_5, prime_17, prime_269, prime_29269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 542 [(5, 1), (7, 2), (11, 1), (109, 1), (293773, 1)] ⟨prime_5, prime_7, prime_11, prime_109, prime_293773, trivial⟩ (by decide +kernel)
  · exact safe_of_check 543 [(2, 4), (3, 6), (5, 1), (7, 1), (13, 1), (16381, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_16381, trivial⟩ (by decide +kernel)
  · exact safe_of_check 544 [(5, 1), (13, 1), (29, 1), (157, 1), (541, 1), (547, 1)] ⟨prime_5, prime_13, prime_29, prime_157, prime_541, prime_547, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block17 (h : ℕ) (hlo : 545 ≤ h) (hhi : h ≤ 576) : safe h := by
  interval_cases h
  · exact safe_of_check 545 [(2, 4), (137, 1), (271, 1), (148517, 1)] ⟨prime_2, prime_137, prime_271, prime_148517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 546 [(3, 5), (5, 4), (53, 1), (61, 1), (181, 1)] ⟨prime_3, prime_5, prime_53, prime_61, prime_181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 547 [(2, 7), (5, 2), (11, 1), (17, 1), (41, 2), (89, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_41, prime_89, trivial⟩ (by decide +kernel)
  · exact safe_of_check 548 [(5, 1), (13, 2), (19, 1), (29, 1), (109, 1), (1777, 1)] ⟨prime_5, prime_13, prime_19, prime_29, prime_109, prime_1777, trivial⟩ (by decide +kernel)
  · exact safe_of_check 549 [(2, 5), (3, 4), (5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (197, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_17, prime_23, prime_197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 550 [(7, 1), (79, 1), (229, 1), (547, 1), (1321, 1)] ⟨prime_7, prime_79, prime_229, prime_547, prime_1321, trivial⟩ (by decide +kernel)
  · exact safe_of_check 551 [(2, 4), (5, 1), (97, 1), (137, 1), (277, 1), (313, 1)] ⟨prime_2, prime_5, prime_97, prime_137, prime_277, prime_313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 552 [(3, 5), (5, 1), (37, 1), (61, 1), (33857, 1)] ⟨prime_3, prime_5, prime_37, prime_61, prime_33857, trivial⟩ (by decide +kernel)
  · exact safe_of_check 553 [(2, 4), (5, 2), (11, 1), (139, 1), (152909, 1)] ⟨prime_2, prime_5, prime_11, prime_139, prime_152909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 554 [(5, 2), (19, 1), (29, 1), (557, 1), (12277, 1)] ⟨prime_5, prime_19, prime_29, prime_557, prime_12277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 555 [(2, 5), (3, 5), (23, 1), (31, 1), (109, 1), (157, 1)] ⟨prime_2, prime_3, prime_23, prime_31, prime_109, prime_157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 556 [(5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (79, 1), (3637, 1)] ⟨prime_5, prime_7, prime_13, prime_17, prime_43, prime_79, prime_3637, trivial⟩ (by decide +kernel)
  · exact safe_of_check 557 [(2, 6), (5, 1), (7, 1), (13, 1), (277, 1), (11933, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_277, prime_11933, trivial⟩ (by decide +kernel)
  · exact safe_of_check 558 [(3, 4), (5, 1), (11, 1), (17, 1), (29, 1), (37, 1), (1193, 1)] ⟨prime_3, prime_5, prime_11, prime_17, prime_29, prime_37, prime_1193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 559 [(2, 4), (5, 1), (139, 1), (281, 1), (31249, 1)] ⟨prime_2, prime_5, prime_139, prime_281, prime_31249, trivial⟩ (by decide +kernel)
  · exact safe_of_check 560 [(41, 1), (557, 1), (563, 1), (7649, 1)] ⟨prime_41, prime_557, prime_563, prime_7649, trivial⟩ (by decide +kernel)
  · exact safe_of_check 561 [(2, 4), (3, 5), (5, 1), (13, 1), (31, 1), (47, 1), (269, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_31, prime_47, prime_269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 562 [(5, 1), (13, 1), (43, 1), (113, 1), (257, 1), (1229, 1)] ⟨prime_5, prime_13, prime_43, prime_113, prime_257, prime_1229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 563 [(2, 6), (5, 1), (7, 1), (283, 1), (158489, 1)] ⟨prime_2, prime_5, prime_7, prime_283, prime_158489, trivial⟩ (by decide +kernel)
  · exact safe_of_check 564 [(3, 7), (5, 1), (7, 1), (11, 1), (17, 1), (7069, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_17, prime_7069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 565 [(2, 5), (71, 1), (281, 1), (159617, 1)] ⟨prime_2, prime_71, prime_281, prime_159617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 566 [(5, 1), (17, 1), (563, 1), (569, 1), (3769, 1)] ⟨prime_5, prime_17, prime_563, prime_569, prime_3769, trivial⟩ (by decide +kernel)
  · exact safe_of_check 567 [(2, 4), (3, 4), (5, 1), (19, 1), (47, 1), (53, 1), (337, 1)] ⟨prime_2, prime_3, prime_5, prime_19, prime_47, prime_53, prime_337, trivial⟩ (by decide +kernel)
  · exact safe_of_check 568 [(5, 1), (113, 1), (571, 1), (322633, 1)] ⟨prime_5, prime_113, prime_571, prime_322633, trivial⟩ (by decide +kernel)
  · exact safe_of_check 569 [(2, 4), (5, 1), (11, 1), (13, 1), (283, 1), (32377, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_283, prime_32377, trivial⟩ (by decide +kernel)
  · exact safe_of_check 570 [(3, 7), (7, 1), (13, 1), (191, 1), (2777, 1)] ⟨prime_3, prime_7, prime_13, prime_191, prime_2777, trivial⟩ (by decide +kernel)
  · exact safe_of_check 571 [(2, 5), (5, 2), (7, 1), (41, 1), (71, 1), (6521, 1)] ⟨prime_2, prime_5, prime_7, prime_41, prime_71, prime_6521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 572 [(5, 2), (23, 1), (569, 1), (327193, 1)] ⟨prime_5, prime_23, prime_569, prime_327193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 573 [(2, 8), (3, 5), (5, 1), (17, 1), (19, 1), (29, 1), (37, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_19, prime_29, prime_37, trivial⟩ (by decide +kernel)
  · exact safe_of_check 574 [(5, 1), (13, 1), (37, 1), (137, 1), (571, 1), (577, 1)] ⟨prime_5, prime_13, prime_37, prime_137, prime_571, prime_577, trivial⟩ (by decide +kernel)
  · exact safe_of_check 575 [(2, 4), (11, 1), (13, 1), (17, 2), (165317, 1)] ⟨prime_2, prime_11, prime_13, prime_17, prime_165317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 576 [(3, 4), (5, 1), (73, 1), (101, 1), (191, 1), (193, 1)] ⟨prime_3, prime_5, prime_73, prime_101, prime_191, prime_193, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block18 (h : ℕ) (hlo : 577 ≤ h) (hhi : h ≤ 608) : safe h := by
  interval_cases h
  · exact safe_of_check 577 [(2, 4), (5, 1), (7, 1), (29, 1), (41, 1), (61, 1), (2729, 1)] ⟨prime_2, prime_5, prime_7, prime_29, prime_41, prime_61, prime_2729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 578 [(5, 2), (7, 1), (23, 1), (83, 1), (334093, 1)] ⟨prime_5, prime_7, prime_23, prime_83, prime_334093, trivial⟩ (by decide +kernel)
  · exact safe_of_check 579 [(2, 8), (3, 5), (5, 3), (97, 1), (149, 1)] ⟨prime_2, prime_3, prime_5, prime_97, prime_149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 580 [(11, 1), (53, 1), (353, 1), (577, 1), (953, 1)] ⟨prime_11, prime_53, prime_353, prime_577, prime_953, trivial⟩ (by decide +kernel)
  · exact safe_of_check 581 [(2, 5), (5, 1), (17, 2), (73, 1), (33757, 1)] ⟨prime_2, prime_5, prime_17, prime_73, prime_33757, trivial⟩ (by decide +kernel)
  · exact safe_of_check 582 [(3, 5), (5, 1), (13, 1), (61, 1), (193, 1), (617, 1)] ⟨prime_3, prime_5, prime_13, prime_61, prime_193, prime_617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 583 [(2, 4), (5, 1), (13, 1), (17, 1), (29, 1), (293, 1), (769, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_29, prime_293, prime_769, trivial⟩ (by decide +kernel)
  · exact safe_of_check 584 [(5, 1), (7, 1), (83, 1), (587, 1), (68213, 1)] ⟨prime_5, prime_7, prime_83, prime_587, prime_68213, trivial⟩ (by decide +kernel)
  · exact safe_of_check 585 [(2, 4), (3, 4), (7, 2), (97, 1), (19013, 1)] ⟨prime_2, prime_3, prime_7, prime_97, prime_19013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 586 [(5, 1), (11, 1), (19, 1), (31, 1), (53, 1), (173, 1), (397, 1)] ⟨prime_5, prime_11, prime_19, prime_31, prime_53, prime_173, prime_397, trivial⟩ (by decide +kernel)
  · exact safe_of_check 587 [(2, 5), (5, 1), (13, 1), (29, 1), (59, 1), (73, 1), (457, 1)] ⟨prime_2, prime_5, prime_13, prime_29, prime_59, prime_73, prime_457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 588 [(3, 5), (5, 1), (13, 1), (41, 1), (197, 1), (937, 1)] ⟨prime_3, prime_5, prime_13, prime_41, prime_197, prime_937, trivial⟩ (by decide +kernel)
  · exact safe_of_check 589 [(2, 6), (5, 1), (37, 1), (293, 1), (34693, 1)] ⟨prime_2, prime_5, prime_37, prime_293, prime_34693, trivial⟩ (by decide +kernel)
  · exact safe_of_check 590 [(17, 1), (587, 1), (593, 1), (20477, 1)] ⟨prime_17, prime_587, prime_593, prime_20477, trivial⟩ (by decide +kernel)
  · exact safe_of_check 591 [(2, 4), (3, 6), (5, 1), (7, 2), (11, 1), (3881, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_3881, trivial⟩ (by decide +kernel)
  · exact safe_of_check 592 [(5, 1), (7, 1), (17, 1), (19, 1), (31, 1), (73, 1), (4801, 1)] ⟨prime_5, prime_7, prime_17, prime_19, prime_31, prime_73, prime_4801, trivial⟩ (by decide +kernel)
  · exact safe_of_check 593 [(2, 4), (5, 1), (59, 1), (149, 1), (175829, 1)] ⟨prime_2, prime_5, prime_59, prime_149, prime_175829, trivial⟩ (by decide +kernel)
  · exact safe_of_check 594 [(3, 4), (5, 1), (197, 1), (199, 1), (7841, 1)] ⟨prime_3, prime_5, prime_197, prime_199, prime_7841, trivial⟩ (by decide +kernel)
  · exact safe_of_check 595 [(2, 6), (13, 1), (23, 1), (37, 1), (229, 1), (773, 1)] ⟨prime_2, prime_13, prime_23, prime_37, prime_229, prime_773, trivial⟩ (by decide +kernel)
  · exact safe_of_check 596 [(5, 2), (13, 1), (593, 1), (599, 1), (1093, 1)] ⟨prime_5, prime_13, prime_593, prime_599, prime_1093, trivial⟩ (by decide +kernel)
  · exact safe_of_check 597 [(2, 5), (3, 6), (5, 2), (11, 1), (19801, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_19801, trivial⟩ (by decide +kernel)
  · exact safe_of_check 598 [(5, 1), (7, 1), (17, 1), (601, 1), (357613, 1)] ⟨prime_5, prime_7, prime_17, prime_601, prime_357613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 599 [(2, 4), (5, 1), (7, 1), (43, 1), (53, 1), (149, 1), (677, 1)] ⟨prime_2, prime_5, prime_7, prime_43, prime_53, prime_149, prime_677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 600 [(3, 5), (13, 1), (17, 1), (67, 1), (181, 1), (199, 1)] ⟨prime_3, prime_13, prime_17, prime_67, prime_181, prime_199, trivial⟩ (by decide +kernel)
  · exact safe_of_check 601 [(2, 4), (5, 1), (13, 1), (23, 1), (41, 1), (151, 1), (881, 1)] ⟨prime_2, prime_5, prime_13, prime_23, prime_41, prime_151, prime_881, trivial⟩ (by decide +kernel)
  · exact safe_of_check 602 [(5, 1), (11, 2), (29, 1), (599, 1), (12497, 1)] ⟨prime_5, prime_11, prime_29, prime_599, prime_12497, trivial⟩ (by decide +kernel)
  · exact safe_of_check 603 [(2, 5), (3, 4), (5, 2), (101, 1), (20201, 1)] ⟨prime_2, prime_3, prime_5, prime_101, prime_20201, trivial⟩ (by decide +kernel)
  · exact safe_of_check 604 [(5, 2), (601, 1), (607, 1), (14593, 1)] ⟨prime_5, prime_601, prime_607, prime_14593, trivial⟩ (by decide +kernel)
  · exact safe_of_check 605 [(2, 7), (7, 1), (19, 1), (43, 1), (397, 1), (461, 1)] ⟨prime_2, prime_7, prime_19, prime_43, prime_397, prime_461, trivial⟩ (by decide +kernel)
  · exact safe_of_check 606 [(3, 5), (5, 1), (7, 1), (29, 1), (67, 1), (8161, 1)] ⟨prime_3, prime_5, prime_7, prime_29, prime_67, prime_8161, trivial⟩ (by decide +kernel)
  · exact safe_of_check 607 [(2, 4), (5, 1), (17, 1), (61, 1), (151, 1), (10837, 1)] ⟨prime_2, prime_5, prime_17, prime_61, prime_151, prime_10837, trivial⟩ (by decide +kernel)
  · exact safe_of_check 608 [(5, 1), (11, 2), (13, 1), (47, 1), (369673, 1)] ⟨prime_5, prime_11, prime_13, prime_47, prime_369673, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block19 (h : ℕ) (hlo : 609 ≤ h) (hhi : h ≤ 640) : safe h := by
  interval_cases h
  · exact safe_of_check 609 [(2, 4), (3, 5), (5, 1), (13, 1), (17, 1), (101, 1), (317, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_17, prime_101, prime_317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 610 [(37, 1), (89, 1), (113, 1), (607, 1), (613, 1)] ⟨prime_37, prime_89, prime_113, prime_607, prime_613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 611 [(2, 7), (5, 1), (19, 1), (37, 1), (307, 1), (1009, 1)] ⟨prime_2, prime_5, prime_19, prime_37, prime_307, prime_1009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 612 [(3, 4), (5, 1), (7, 1), (29, 1), (41, 1), (41617, 1)] ⟨prime_3, prime_5, prime_7, prime_29, prime_41, prime_41617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 613 [(2, 5), (5, 1), (7, 1), (11, 1), (13, 1), (61, 1), (97, 1), (149, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_13, prime_61, prime_97, prime_149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 614 [(5, 1), (13, 1), (47, 1), (617, 1), (75401, 1)] ⟨prime_5, prime_13, prime_47, prime_617, prime_75401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 615 [(2, 4), (3, 5), (17, 1), (103, 1), (21013, 1)] ⟨prime_2, prime_3, prime_17, prime_103, prime_21013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 616 [(5, 1), (29, 1), (613, 1), (619, 1), (2617, 1)] ⟨prime_5, prime_29, prime_613, prime_619, prime_2617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 617 [(2, 4), (5, 1), (17, 1), (31, 1), (307, 1), (11197, 1)] ⟨prime_2, prime_5, prime_17, prime_31, prime_307, prime_11197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 618 [(3, 6), (5, 1), (23, 1), (41, 1), (42437, 1)] ⟨prime_3, prime_5, prime_23, prime_41, prime_42437, trivial⟩ (by decide +kernel)
  · exact safe_of_check 619 [(2, 5), (5, 1), (7, 1), (11, 1), (311, 1), (38317, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_311, prime_38317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 620 [(7, 1), (53, 1), (89, 1), (617, 1), (7253, 1)] ⟨prime_7, prime_53, prime_89, prime_617, prime_7253, trivial⟩ (by decide +kernel)
  · exact safe_of_check 621 [(2, 6), (3, 4), (5, 2), (13, 1), (103, 1), (857, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_103, prime_857, trivial⟩ (by decide +kernel)
  · exact safe_of_check 622 [(5, 4), (13, 1), (619, 1), (29761, 1)] ⟨prime_5, prime_13, prime_619, prime_29761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 623 [(2, 4), (5, 1), (31, 1), (313, 1), (194069, 1)] ⟨prime_2, prime_5, prime_31, prime_313, prime_194069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 624 [(3, 6), (5, 1), (11, 1), (17, 1), (19, 1), (23, 1), (509, 1)] ⟨prime_3, prime_5, prime_11, prime_17, prime_19, prime_23, prime_509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 625 [(2, 4), (157, 1), (173, 1), (311, 1), (1129, 1)] ⟨prime_2, prime_157, prime_173, prime_311, prime_1129, trivial⟩ (by decide +kernel)
  · exact safe_of_check 626 [(5, 1), (7, 1), (13, 1), (17, 1), (37, 1), (89, 1), (6029, 1)] ⟨prime_5, prime_7, prime_13, prime_17, prime_37, prime_89, prime_6029, trivial⟩ (by decide +kernel)
  · exact safe_of_check 627 [(2, 6), (3, 5), (5, 1), (7, 1), (13, 1), (21841, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_21841, trivial⟩ (by decide +kernel)
  · exact safe_of_check 628 [(5, 4), (631, 1), (394393, 1)] ⟨prime_5, prime_631, prime_394393, trivial⟩ (by decide +kernel)
  · exact safe_of_check 629 [(2, 5), (5, 2), (41, 1), (79, 1), (193, 1), (313, 1)] ⟨prime_2, prime_5, prime_41, prime_79, prime_193, prime_313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 630 [(3, 4), (11, 1), (19, 1), (211, 1), (44101, 1)] ⟨prime_3, prime_11, prime_19, prime_211, prime_44101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 631 [(2, 4), (5, 1), (29, 1), (157, 1), (317, 1), (1373, 1)] ⟨prime_2, prime_5, prime_29, prime_157, prime_317, prime_1373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 632 [(5, 1), (17, 1), (37, 1), (127, 1), (399433, 1)] ⟨prime_5, prime_17, prime_37, prime_127, prime_399433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 633 [(2, 4), (3, 5), (5, 1), (7, 1), (53, 1), (113, 1), (197, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_53, prime_113, prime_197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 634 [(5, 1), (7, 2), (13, 1), (17, 1), (631, 1), (4729, 1)] ⟨prime_5, prime_7, prime_13, prime_17, prime_631, prime_4729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 635 [(2, 5), (11, 1), (13, 2), (29, 1), (79, 1), (1193, 1)] ⟨prime_2, prime_11, prime_13, prime_29, prime_79, prime_1193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 636 [(3, 5), (5, 1), (71, 1), (89, 1), (101, 1), (211, 1)] ⟨prime_3, prime_5, prime_71, prime_89, prime_101, prime_211, trivial⟩ (by decide +kernel)
  · exact safe_of_check 637 [(2, 9), (5, 1), (317, 1), (202889, 1)] ⟨prime_2, prime_5, prime_317, prime_202889, trivial⟩ (by decide +kernel)
  · exact safe_of_check 638 [(5, 1), (61, 1), (127, 1), (641, 1), (6673, 1)] ⟨prime_5, prime_61, prime_127, prime_641, prime_6673, trivial⟩ (by decide +kernel)
  · exact safe_of_check 639 [(2, 4), (3, 4), (5, 1), (13, 1), (53, 1), (107, 1), (349, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_53, prime_107, prime_349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 640 [(7, 2), (13, 1), (643, 1), (409609, 1)] ⟨prime_7, prime_13, prime_643, prime_409609, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block20 (h : ℕ) (hlo : 641 ≤ h) (hhi : h ≤ 672) : safe h := by
  interval_cases h
  · exact safe_of_check 641 [(2, 4), (5, 1), (7, 1), (11, 1), (17, 1), (23, 1), (29, 1), (2417, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_17, prime_23, prime_29, prime_2417, trivial⟩ (by decide +kernel)
  · exact safe_of_check 642 [(3, 5), (5, 1), (41, 1), (43, 1), (71, 1), (1117, 1)] ⟨prime_3, prime_5, prime_41, prime_43, prime_71, prime_1117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 643 [(2, 9), (5, 1), (17, 1), (19, 1), (61, 1), (3389, 1)] ⟨prime_2, prime_5, prime_17, prime_19, prime_61, prime_3389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 644 [(5, 1), (109, 1), (641, 1), (647, 1), (761, 1)] ⟨prime_5, prime_109, prime_641, prime_647, prime_761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 645 [(2, 5), (3, 7), (29, 1), (107, 1), (797, 1)] ⟨prime_2, prime_3, prime_29, prime_107, prime_797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 646 [(5, 2), (11, 1), (59, 1), (643, 1), (16693, 1)] ⟨prime_5, prime_11, prime_59, prime_643, prime_16693, trivial⟩ (by decide +kernel)
  · exact safe_of_check 647 [(2, 4), (5, 2), (7, 1), (13, 1), (23, 1), (37, 1), (5657, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_23, prime_37, prime_5657, trivial⟩ (by decide +kernel)
  · exact safe_of_check 648 [(3, 4), (5, 1), (7, 1), (13, 1), (31, 1), (37, 1), (43, 1), (97, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_31, prime_37, prime_43, prime_97, trivial⟩ (by decide +kernel)
  · exact safe_of_check 649 [(2, 4), (5, 1), (17, 1), (19, 1), (73, 1), (163, 1), (577, 1)] ⟨prime_2, prime_5, prime_17, prime_19, prime_73, prime_163, prime_577, trivial⟩ (by decide +kernel)
  · exact safe_of_check 650 [(449, 1), (647, 1), (653, 1), (941, 1)] ⟨prime_449, prime_647, prime_653, prime_941, trivial⟩ (by decide +kernel)
  · exact safe_of_check 651 [(2, 5), (3, 7), (5, 1), (17, 1), (109, 1), (277, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_109, prime_277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 652 [(5, 1), (11, 1), (13, 1), (53, 1), (59, 1), (131, 1), (617, 1)] ⟨prime_5, prime_11, prime_13, prime_53, prime_59, prime_131, prime_617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 653 [(2, 6), (5, 2), (13, 1), (41, 1), (213209, 1)] ⟨prime_2, prime_5, prime_13, prime_41, prime_213209, trivial⟩ (by decide +kernel)
  · exact safe_of_check 654 [(3, 5), (5, 2), (7, 1), (31, 1), (73, 1), (1901, 1)] ⟨prime_3, prime_5, prime_7, prime_31, prime_73, prime_1901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 655 [(2, 4), (7, 1), (47, 1), (163, 1), (214517, 1)] ⟨prime_2, prime_7, prime_47, prime_163, prime_214517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 656 [(5, 1), (653, 1), (659, 1), (86069, 1)] ⟨prime_5, prime_653, prime_659, prime_86069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 657 [(2, 4), (3, 4), (5, 1), (11, 1), (109, 1), (23981, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_109, prime_23981, trivial⟩ (by decide +kernel)
  · exact safe_of_check 658 [(5, 1), (17, 1), (131, 1), (661, 1), (25469, 1)] ⟨prime_5, prime_17, prime_131, prime_661, prime_25469, trivial⟩ (by decide +kernel)
  · exact safe_of_check 659 [(2, 6), (5, 1), (41, 1), (137, 1), (317, 1), (331, 1)] ⟨prime_2, prime_5, prime_41, prime_137, prime_317, prime_331, trivial⟩ (by decide +kernel)
  · exact safe_of_check 660 [(3, 5), (13, 1), (17, 1), (29, 1), (73, 1), (1669, 1)] ⟨prime_3, prime_13, prime_17, prime_29, prime_73, prime_1669, trivial⟩ (by decide +kernel)
  · exact safe_of_check 661 [(2, 5), (5, 1), (7, 1), (13, 1), (47, 1), (83, 1), (3361, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_47, prime_83, prime_3361, trivial⟩ (by decide +kernel)
  · exact safe_of_check 662 [(5, 1), (7, 1), (19, 1), (659, 1), (438253, 1)] ⟨prime_5, prime_7, prime_19, prime_659, prime_438253, trivial⟩ (by decide +kernel)
  · exact safe_of_check 663 [(2, 4), (3, 5), (5, 1), (11, 1), (37, 1), (24421, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_37, prime_24421, trivial⟩ (by decide +kernel)
  · exact safe_of_check 664 [(5, 1), (23, 1), (29, 1), (109, 1), (661, 1), (809, 1)] ⟨prime_5, prime_23, prime_29, prime_109, prime_661, prime_809, trivial⟩ (by decide +kernel)
  · exact safe_of_check 665 [(2, 4), (13, 1), (73, 1), (167, 1), (233, 1), (331, 1)] ⟨prime_2, prime_13, prime_73, prime_167, prime_233, prime_331, trivial⟩ (by decide +kernel)
  · exact safe_of_check 666 [(3, 4), (5, 1), (13, 1), (17, 1), (223, 1), (9857, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_223, prime_9857, trivial⟩ (by decide +kernel)
  · exact safe_of_check 667 [(2, 5), (5, 1), (67, 1), (83, 1), (181, 1), (1229, 1)] ⟨prime_2, prime_5, prime_67, prime_83, prime_181, prime_1229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 668 [(5, 1), (7, 1), (11, 1), (17, 1), (19, 1), (61, 1), (26249, 1)] ⟨prime_5, prime_7, prime_11, prime_17, prime_19, prime_61, prime_26249, trivial⟩ (by decide +kernel)
  · exact safe_of_check 669 [(2, 7), (3, 5), (5, 1), (7, 1), (37, 1), (4973, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_37, prime_4973, trivial⟩ (by decide +kernel)
  · exact safe_of_check 670 [(23, 1), (29, 1), (41, 1), (673, 1), (10949, 1)] ⟨prime_23, prime_29, prime_41, prime_673, prime_10949, trivial⟩ (by decide +kernel)
  · exact safe_of_check 671 [(2, 4), (5, 3), (167, 1), (337, 1), (1801, 1)] ⟨prime_2, prime_5, prime_167, prime_337, prime_1801, trivial⟩ (by decide +kernel)
  · exact safe_of_check 672 [(3, 6), (5, 2), (223, 1), (50177, 1)] ⟨prime_3, prime_5, prime_223, prime_50177, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block21 (h : ℕ) (hlo : 673 ≤ h) (hhi : h ≤ 704) : safe h := by
  interval_cases h
  · exact safe_of_check 673 [(2, 4), (5, 1), (13, 2), (53, 1), (67, 1), (4273, 1)] ⟨prime_2, prime_5, prime_13, prime_53, prime_67, prime_4273, trivial⟩ (by decide +kernel)
  · exact safe_of_check 674 [(5, 1), (11, 1), (13, 1), (29, 1), (61, 1), (241, 1), (677, 1)] ⟨prime_5, prime_11, prime_13, prime_29, prime_61, prime_241, prime_677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 675 [(2, 7), (3, 4), (7, 1), (17, 1), (113, 1), (1489, 1)] ⟨prime_2, prime_3, prime_7, prime_17, prime_113, prime_1489, trivial⟩ (by decide +kernel)
  · exact safe_of_check 676 [(5, 1), (7, 1), (97, 1), (673, 1), (91397, 1)] ⟨prime_5, prime_7, prime_97, prime_673, prime_91397, trivial⟩ (by decide +kernel)
  · exact safe_of_check 677 [(2, 5), (5, 1), (17, 1), (101, 1), (337, 1), (2269, 1)] ⟨prime_2, prime_5, prime_17, prime_101, prime_337, prime_2269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 678 [(3, 6), (5, 2), (13, 1), (227, 1), (3929, 1)] ⟨prime_3, prime_5, prime_13, prime_227, prime_3929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 679 [(2, 4), (5, 2), (11, 1), (13, 2), (31, 1), (9221, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_31, prime_9221, trivial⟩ (by decide +kernel)
  · exact safe_of_check 680 [(677, 1), (683, 1), (462409, 1)] ⟨prime_677, prime_683, prime_462409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 681 [(2, 4), (3, 5), (5, 1), (19, 1), (113, 1), (5153, 1)] ⟨prime_2, prime_3, prime_5, prime_19, prime_113, prime_5153, trivial⟩ (by decide +kernel)
  · exact safe_of_check 682 [(5, 1), (7, 1), (97, 1), (137, 1), (465133, 1)] ⟨prime_5, prime_7, prime_97, prime_137, prime_465133, trivial⟩ (by decide +kernel)
  · exact safe_of_check 683 [(2, 5), (5, 1), (7, 3), (17, 1), (41, 1), (5689, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_41, prime_5689, trivial⟩ (by decide +kernel)
  · exact safe_of_check 684 [(3, 4), (5, 1), (37, 1), (227, 1), (229, 1), (281, 1)] ⟨prime_3, prime_5, prime_37, prime_227, prime_229, prime_281, trivial⟩ (by decide +kernel)
  · exact safe_of_check 685 [(2, 6), (11, 1), (17, 1), (31, 1), (37, 1), (43, 1), (373, 1)] ⟨prime_2, prime_11, prime_17, prime_31, prime_37, prime_43, prime_373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 686 [(5, 1), (13, 1), (53, 1), (683, 1), (94121, 1)] ⟨prime_5, prime_13, prime_53, prime_683, prime_94121, trivial⟩ (by decide +kernel)
  · exact safe_of_check 687 [(2, 4), (3, 5), (5, 1), (13, 1), (19, 1), (23, 1), (2017, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_19, prime_23, prime_2017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 688 [(5, 1), (137, 1), (691, 1), (473353, 1)] ⟨prime_5, prime_137, prime_691, prime_473353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 689 [(2, 4), (5, 1), (7, 3), (29, 1), (173, 1), (1637, 1)] ⟨prime_2, prime_5, prime_7, prime_29, prime_173, prime_1637, trivial⟩ (by decide +kernel)
  · exact safe_of_check 690 [(3, 5), (7, 1), (11, 1), (229, 1), (52901, 1)] ⟨prime_3, prime_7, prime_11, prime_229, prime_52901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 691 [(2, 6), (5, 1), (13, 1), (43, 1), (347, 1), (3673, 1)] ⟨prime_2, prime_5, prime_13, prime_43, prime_347, prime_3673, trivial⟩ (by decide +kernel)
  · exact safe_of_check 692 [(5, 1), (13, 1), (17, 2), (53, 1), (139, 1), (1657, 1)] ⟨prime_5, prime_13, prime_17, prime_53, prime_139, prime_1657, trivial⟩ (by decide +kernel)
  · exact safe_of_check 693 [(2, 5), (3, 4), (5, 1), (23, 1), (29, 1), (26681, 1)] ⟨prime_2, prime_3, prime_5, prime_23, prime_29, prime_26681, trivial⟩ (by decide +kernel)
  · exact safe_of_check 694 [(5, 1), (17, 1), (41, 1), (691, 1), (96329, 1)] ⟨prime_5, prime_17, prime_41, prime_691, prime_96329, trivial⟩ (by decide +kernel)
  · exact safe_of_check 695 [(2, 4), (173, 1), (349, 1), (241517, 1)] ⟨prime_2, prime_173, prime_349, prime_241517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 696 [(3, 5), (5, 2), (7, 1), (11, 1), (233, 1), (2153, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_233, prime_2153, trivial⟩ (by decide +kernel)
  · exact safe_of_check 697 [(2, 4), (5, 2), (7, 1), (347, 1), (449, 1), (541, 1)] ⟨prime_2, prime_5, prime_7, prime_347, prime_449, prime_541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 698 [(5, 1), (139, 1), (701, 1), (487213, 1)] ⟨prime_5, prime_139, prime_701, prime_487213, trivial⟩ (by decide +kernel)
  · exact safe_of_check 699 [(2, 5), (3, 6), (5, 1), (13, 1), (29, 1), (61, 1), (89, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_29, prime_61, prime_89, trivial⟩ (by decide +kernel)
  · exact safe_of_check 700 [(13, 1), (17, 1), (19, 1), (37, 1), (41, 1), (37693, 1)] ⟨prime_13, prime_17, prime_19, prime_37, prime_41, prime_37693, trivial⟩ (by decide +kernel)
  · exact safe_of_check 701 [(2, 8), (5, 1), (11, 1), (157, 1), (313, 1), (349, 1)] ⟨prime_2, prime_5, prime_11, prime_157, prime_313, prime_349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 702 [(3, 4), (5, 1), (17, 1), (47, 1), (233, 1), (3221, 1)] ⟨prime_3, prime_5, prime_17, prime_47, prime_233, prime_3221, trivial⟩ (by decide +kernel)
  · exact safe_of_check 703 [(2, 4), (5, 2), (7, 1), (29, 1), (353, 1), (8521, 1)] ⟨prime_2, prime_5, prime_7, prime_29, prime_353, prime_8521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 704 [(5, 4), (7, 1), (13, 1), (61, 1), (101, 1), (701, 1)] ⟨prime_5, prime_7, prime_13, prime_61, prime_101, prime_701, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block22 (h : ℕ) (hlo : 705 ≤ h) (hhi : h ≤ 736) : safe h := by
  interval_cases h
  · exact safe_of_check 705 [(2, 4), (3, 6), (13, 1), (53, 1), (59, 1), (521, 1)] ⟨prime_2, prime_3, prime_13, prime_53, prime_59, prime_521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 706 [(5, 1), (19, 1), (37, 1), (709, 1), (99689, 1)] ⟨prime_5, prime_19, prime_37, prime_709, prime_99689, trivial⟩ (by decide +kernel)
  · exact safe_of_check 707 [(2, 8), (5, 1), (11, 1), (71, 1), (293, 1), (853, 1)] ⟨prime_2, prime_5, prime_11, prime_71, prime_293, prime_853, trivial⟩ (by decide +kernel)
  · exact safe_of_check 708 [(3, 5), (5, 1), (47, 1), (79, 1), (55697, 1)] ⟨prime_3, prime_5, prime_47, prime_79, prime_55697, trivial⟩ (by decide +kernel)
  · exact safe_of_check 709 [(2, 5), (5, 1), (17, 1), (89, 1), (353, 1), (2957, 1)] ⟨prime_2, prime_5, prime_17, prime_89, prime_353, prime_2957, trivial⟩ (by decide +kernel)
  · exact safe_of_check 710 [(7, 1), (23, 1), (31, 1), (97, 1), (101, 1), (5197, 1)] ⟨prime_7, prime_23, prime_31, prime_97, prime_101, prime_5197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 711 [(2, 4), (3, 4), (5, 1), (7, 1), (17, 1), (41, 1), (59, 1), (137, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_17, prime_41, prime_59, prime_137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 712 [(5, 1), (11, 1), (13, 1), (157, 1), (709, 1), (3229, 1)] ⟨prime_5, prime_11, prime_13, prime_157, prime_709, prime_3229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 713 [(2, 4), (5, 1), (13, 1), (71, 1), (179, 1), (19553, 1)] ⟨prime_2, prime_5, prime_13, prime_71, prime_179, prime_19553, trivial⟩ (by decide +kernel)
  · exact safe_of_check 714 [(3, 5), (5, 1), (79, 1), (239, 1), (11329, 1)] ⟨prime_3, prime_5, prime_79, prime_239, prime_11329, trivial⟩ (by decide +kernel)
  · exact safe_of_check 715 [(2, 5), (89, 1), (359, 1), (255617, 1)] ⟨prime_2, prime_89, prime_359, prime_255617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 716 [(5, 1), (23, 1), (31, 1), (719, 1), (102533, 1)] ⟨prime_5, prime_23, prime_31, prime_719, prime_102533, trivial⟩ (by decide +kernel)
  · exact safe_of_check 717 [(2, 6), (3, 5), (5, 1), (7, 1), (13, 4), (17, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_17, trivial⟩ (by decide +kernel)
  · exact safe_of_check 718 [(5, 1), (7, 1), (11, 1), (13, 1), (29, 2), (103, 1), (613, 1)] ⟨prime_5, prime_7, prime_11, prime_13, prime_29, prime_103, prime_613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 719 [(2, 4), (5, 1), (17, 1), (19, 2), (179, 1), (3041, 1)] ⟨prime_2, prime_5, prime_17, prime_19, prime_179, prime_3041, trivial⟩ (by decide +kernel)
  · exact safe_of_check 720 [(3, 4), (239, 1), (241, 1), (57601, 1)] ⟨prime_3, prime_239, prime_241, prime_57601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 721 [(2, 4), (5, 2), (37, 1), (181, 1), (281, 1), (359, 1)] ⟨prime_2, prime_5, prime_37, prime_181, prime_281, prime_359, trivial⟩ (by decide +kernel)
  · exact safe_of_check 722 [(5, 2), (29, 1), (37, 1), (73, 1), (193, 1), (719, 1)] ⟨prime_5, prime_29, prime_37, prime_73, prime_193, prime_719, trivial⟩ (by decide +kernel)
  · exact safe_of_check 723 [(2, 6), (3, 5), (5, 1), (11, 2), (113, 1), (257, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_113, prime_257, trivial⟩ (by decide +kernel)
  · exact safe_of_check 724 [(5, 1), (7, 1), (41, 1), (103, 1), (727, 1), (2557, 1)] ⟨prime_5, prime_7, prime_41, prime_103, prime_727, prime_2557, trivial⟩ (by decide +kernel)
  · exact safe_of_check 725 [(2, 5), (7, 1), (13, 1), (19, 2), (89, 1), (2953, 1)] ⟨prime_2, prime_7, prime_13, prime_19, prime_89, prime_2953, trivial⟩ (by decide +kernel)
  · exact safe_of_check 726 [(3, 9), (5, 1), (13, 1), (17, 1), (53, 1), (241, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_53, prime_241, trivial⟩ (by decide +kernel)
  · exact safe_of_check 727 [(2, 4), (5, 1), (73, 1), (181, 1), (264269, 1)] ⟨prime_2, prime_5, prime_73, prime_181, prime_264269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 728 [(5, 2), (17, 1), (29, 1), (43, 1), (149, 1), (3557, 1)] ⟨prime_5, prime_17, prime_29, prime_43, prime_149, prime_3557, trivial⟩ (by decide +kernel)
  · exact safe_of_check 729 [(2, 4), (3, 4), (5, 2), (11, 2), (61, 1), (1181, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_61, prime_1181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 730 [(13, 1), (727, 1), (733, 1), (40993, 1)] ⟨prime_13, prime_727, prime_733, prime_40993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 731 [(2, 5), (5, 1), (7, 1), (13, 1), (367, 1), (53437, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_367, prime_53437, trivial⟩ (by decide +kernel)
  · exact safe_of_check 732 [(3, 9), (5, 1), (7, 2), (29, 1), (2053, 1)] ⟨prime_3, prime_5, prime_7, prime_29, prime_2053, trivial⟩ (by decide +kernel)
  · exact safe_of_check 733 [(2, 7), (5, 1), (23, 1), (73, 1), (233, 1), (1153, 1)] ⟨prime_2, prime_5, prime_23, prime_73, prime_233, prime_1153, trivial⟩ (by decide +kernel)
  · exact safe_of_check 734 [(5, 1), (11, 1), (17, 1), (43, 1), (67, 1), (277, 1), (389, 1)] ⟨prime_5, prime_11, prime_17, prime_43, prime_67, prime_277, prime_389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 735 [(2, 4), (3, 5), (41, 1), (61, 1), (30013, 1)] ⟨prime_2, prime_3, prime_41, prime_61, prime_30013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 736 [(5, 1), (17, 1), (733, 1), (739, 1), (6373, 1)] ⟨prime_5, prime_17, prime_733, prime_739, prime_6373, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block23 (h : ℕ) (hlo : 737 ≤ h) (hhi : h ≤ 768) : safe h := by
  interval_cases h
  · exact safe_of_check 737 [(2, 4), (5, 1), (37, 1), (101, 1), (367, 1), (2689, 1)] ⟨prime_2, prime_5, prime_37, prime_101, prime_367, prime_2689, trivial⟩ (by decide +kernel)
  · exact safe_of_check 738 [(3, 4), (5, 1), (7, 2), (13, 1), (19, 1), (73, 1), (829, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_19, prime_73, prime_829, trivial⟩ (by decide +kernel)
  · exact safe_of_check 739 [(2, 7), (5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (4201, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_23, prime_53, prime_4201, trivial⟩ (by decide +kernel)
  · exact safe_of_check 740 [(11, 1), (67, 1), (743, 1), (547609, 1)] ⟨prime_11, prime_67, prime_743, prime_547609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 741 [(2, 5), (3, 5), (5, 1), (31, 1), (41, 1), (6101, 1)] ⟨prime_2, prime_3, prime_5, prime_31, prime_41, prime_6101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 742 [(5, 1), (149, 1), (401, 1), (739, 1), (1373, 1)] ⟨prime_5, prime_149, prime_401, prime_739, prime_1373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 743 [(2, 4), (5, 1), (13, 1), (17, 1), (37, 1), (373, 1), (1249, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_37, prime_373, prime_1249, trivial⟩ (by decide +kernel)
  · exact safe_of_check 744 [(3, 5), (5, 1), (13, 1), (19, 1), (83, 1), (12301, 1)] ⟨prime_3, prime_5, prime_13, prime_19, prime_83, prime_12301, trivial⟩ (by decide +kernel)
  · exact safe_of_check 745 [(2, 4), (7, 1), (11, 1), (17, 1), (53, 1), (97, 1), (2861, 1)] ⟨prime_2, prime_7, prime_11, prime_17, prime_53, prime_97, prime_2861, trivial⟩ (by decide +kernel)
  · exact safe_of_check 746 [(5, 2), (7, 1), (107, 1), (113, 1), (197, 1), (743, 1)] ⟨prime_5, prime_7, prime_107, prime_113, prime_197, prime_743, trivial⟩ (by decide +kernel)
  · exact safe_of_check 747 [(2, 5), (3, 4), (5, 3), (29, 1), (31, 1), (1069, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_31, prime_1069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 748 [(5, 1), (149, 1), (751, 1), (559513, 1)] ⟨prime_5, prime_149, prime_751, prime_559513, trivial⟩ (by decide +kernel)
  · exact safe_of_check 749 [(2, 6), (5, 1), (47, 1), (373, 1), (56101, 1)] ⟨prime_2, prime_5, prime_47, prime_373, prime_56101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 750 [(3, 5), (83, 1), (251, 1), (62501, 1)] ⟨prime_3, prime_83, prime_251, prime_62501, trivial⟩ (by decide +kernel)
  · exact safe_of_check 751 [(2, 4), (5, 1), (11, 1), (13, 1), (17, 1), (29, 1), (56401, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_17, prime_29, prime_56401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 752 [(5, 1), (7, 1), (13, 1), (41, 1), (107, 1), (151, 1), (1061, 1)] ⟨prime_5, prime_7, prime_13, prime_41, prime_107, prime_151, prime_1061, trivial⟩ (by decide +kernel)
  · exact safe_of_check 753 [(2, 4), (3, 6), (5, 3), (7, 1), (17, 2), (109, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_17, prime_109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 754 [(5, 2), (751, 1), (757, 1), (22741, 1)] ⟨prime_5, prime_751, prime_757, prime_22741, trivial⟩ (by decide +kernel)
  · exact safe_of_check 755 [(2, 6), (47, 1), (379, 1), (421, 1), (677, 1)] ⟨prime_2, prime_47, prime_379, prime_421, prime_677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 756 [(3, 4), (5, 1), (11, 1), (13, 1), (23, 1), (251, 1), (977, 1)] ⟨prime_3, prime_5, prime_11, prime_13, prime_23, prime_251, prime_977, trivial⟩ (by decide +kernel)
  · exact safe_of_check 757 [(2, 5), (5, 1), (13, 1), (19, 1), (29, 1), (349, 1), (821, 1)] ⟨prime_2, prime_5, prime_13, prime_19, prime_29, prime_349, prime_821, trivial⟩ (by decide +kernel)
  · exact safe_of_check 758 [(5, 1), (37, 1), (53, 1), (151, 1), (293, 1), (761, 1)] ⟨prime_5, prime_37, prime_53, prime_151, prime_293, prime_761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 759 [(2, 4), (3, 6), (5, 1), (7, 1), (37, 1), (127, 1), (173, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_37, prime_127, prime_173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 760 [(7, 1), (17, 1), (61, 1), (109, 1), (557, 1), (757, 1)] ⟨prime_7, prime_17, prime_61, prime_109, prime_557, prime_757, trivial⟩ (by decide +kernel)
  · exact safe_of_check 761 [(2, 4), (5, 1), (29, 1), (191, 1), (379, 1), (1997, 1)] ⟨prime_2, prime_5, prime_29, prime_191, prime_379, prime_1997, trivial⟩ (by decide +kernel)
  · exact safe_of_check 762 [(3, 5), (5, 1), (11, 1), (17, 1), (23, 1), (149, 1), (433, 1)] ⟨prime_3, prime_5, prime_11, prime_17, prime_23, prime_149, prime_433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 763 [(2, 5), (5, 1), (19, 1), (383, 1), (291089, 1)] ⟨prime_2, prime_5, prime_19, prime_383, prime_291089, trivial⟩ (by decide +kernel)
  · exact safe_of_check 764 [(5, 1), (13, 1), (59, 1), (761, 1), (116741, 1)] ⟨prime_5, prime_13, prime_59, prime_761, prime_116741, trivial⟩ (by decide +kernel)
  · exact safe_of_check 765 [(2, 10), (3, 4), (13, 1), (41, 1), (61, 1), (127, 1)] ⟨prime_2, prime_3, prime_13, prime_41, prime_61, prime_127, trivial⟩ (by decide +kernel)
  · exact safe_of_check 766 [(5, 1), (7, 1), (109, 1), (769, 1), (117353, 1)] ⟨prime_5, prime_7, prime_109, prime_769, prime_117353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 767 [(2, 4), (5, 1), (7, 1), (11, 1), (191, 1), (294149, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_191, prime_294149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 768 [(3, 5), (5, 1), (17, 1), (257, 1), (65537, 1)] ⟨prime_3, prime_5, prime_17, prime_257, prime_65537, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block24 (h : ℕ) (hlo : 769 ≤ h) (hhi : h ≤ 800) : safe h := by
  interval_cases h
  · exact safe_of_check 769 [(2, 4), (5, 1), (13, 1), (193, 1), (383, 1), (4549, 1)] ⟨prime_2, prime_5, prime_13, prime_193, prime_383, prime_4549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 770 [(13, 1), (17, 1), (59, 1), (773, 1), (34877, 1)] ⟨prime_13, prime_17, prime_59, prime_773, prime_34877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 771 [(2, 10), (3, 5), (5, 2), (43, 1), (1321, 1)] ⟨prime_2, prime_3, prime_5, prime_43, prime_1321, trivial⟩ (by decide +kernel)
  · exact safe_of_check 772 [(5, 2), (31, 1), (241, 1), (769, 1), (2473, 1)] ⟨prime_5, prime_31, prime_241, prime_769, prime_2473, trivial⟩ (by decide +kernel)
  · exact safe_of_check 773 [(2, 5), (5, 1), (7, 1), (11, 1), (97, 1), (109, 1), (2741, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_97, prime_109, prime_2741, trivial⟩ (by decide +kernel)
  · exact safe_of_check 774 [(3, 4), (5, 1), (7, 1), (37, 1), (257, 1), (13313, 1)] ⟨prime_3, prime_5, prime_7, prime_37, prime_257, prime_13313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 775 [(2, 4), (193, 1), (389, 1), (300317, 1)] ⟨prime_2, prime_193, prime_389, prime_300317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 776 [(5, 1), (19, 1), (29, 1), (41, 1), (773, 1), (4153, 1)] ⟨prime_5, prime_19, prime_29, prime_41, prime_773, prime_4153, trivial⟩ (by decide +kernel)
  · exact safe_of_check 777 [(2, 4), (3, 5), (5, 1), (13, 1), (17, 1), (43, 1), (1973, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_17, prime_43, prime_1973, trivial⟩ (by decide +kernel)
  · exact safe_of_check 778 [(5, 2), (11, 1), (13, 1), (31, 1), (71, 1), (101, 1), (461, 1)] ⟨prime_5, prime_11, prime_13, prime_31, prime_71, prime_101, prime_461, trivial⟩ (by decide +kernel)
  · exact safe_of_check 779 [(2, 5), (5, 2), (17, 1), (23, 1), (53, 1), (97, 1), (229, 1)] ⟨prime_2, prime_5, prime_17, prime_23, prime_53, prime_97, prime_229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 780 [(3, 6), (7, 1), (29, 1), (37, 1), (67601, 1)] ⟨prime_3, prime_7, prime_29, prime_37, prime_67601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 781 [(2, 6), (5, 1), (7, 2), (181, 1), (337, 1), (389, 1)] ⟨prime_2, prime_5, prime_7, prime_181, prime_337, prime_389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 782 [(5, 1), (13, 1), (19, 1), (41, 1), (157, 1), (47041, 1)] ⟨prime_5, prime_13, prime_19, prime_41, prime_157, prime_47041, trivial⟩ (by decide +kernel)
  · exact safe_of_check 783 [(2, 4), (3, 4), (5, 1), (13, 1), (131, 1), (34061, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_131, prime_34061, trivial⟩ (by decide +kernel)
  · exact safe_of_check 784 [(5, 1), (11, 1), (71, 1), (269, 1), (457, 1), (787, 1)] ⟨prime_5, prime_11, prime_71, prime_269, prime_457, prime_787, trivial⟩ (by decide +kernel)
  · exact safe_of_check 785 [(2, 4), (17, 1), (23, 1), (197, 1), (308117, 1)] ⟨prime_2, prime_17, prime_23, prime_197, prime_308117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 786 [(3, 6), (5, 1), (29, 1), (263, 1), (13729, 1)] ⟨prime_3, prime_5, prime_29, prime_263, prime_13729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 787 [(2, 6), (5, 1), (7, 2), (17, 1), (79, 1), (18217, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_79, prime_18217, trivial⟩ (by decide +kernel)
  · exact safe_of_check 788 [(5, 1), (7, 1), (89, 1), (113, 1), (157, 1), (6977, 1)] ⟨prime_5, prime_7, prime_89, prime_113, prime_157, prime_6977, trivial⟩ (by decide +kernel)
  · exact safe_of_check 789 [(2, 5), (3, 5), (5, 1), (11, 1), (131, 1), (6917, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_131, prime_6917, trivial⟩ (by decide +kernel)
  · exact safe_of_check 790 [(13, 1), (29, 1), (61, 1), (787, 1), (21521, 1)] ⟨prime_13, prime_29, prime_61, prime_787, prime_21521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 791 [(2, 4), (5, 1), (13, 1), (197, 1), (397, 1), (4813, 1)] ⟨prime_2, prime_5, prime_13, prime_197, prime_397, prime_4813, trivial⟩ (by decide +kernel)
  · exact safe_of_check 792 [(3, 4), (5, 1), (53, 1), (263, 1), (69697, 1)] ⟨prime_3, prime_5, prime_53, prime_263, prime_69697, trivial⟩ (by decide +kernel)
  · exact safe_of_check 793 [(2, 4), (5, 1), (41, 1), (79, 1), (199, 1), (7669, 1)] ⟨prime_2, prime_5, prime_41, prime_79, prime_199, prime_7669, trivial⟩ (by decide +kernel)
  · exact safe_of_check 794 [(5, 1), (7, 1), (17, 1), (113, 1), (797, 1), (7417, 1)] ⟨prime_5, prime_7, prime_17, prime_113, prime_797, prime_7417, trivial⟩ (by decide +kernel)
  · exact safe_of_check 795 [(2, 5), (3, 5), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (73, 1)] ⟨prime_2, prime_3, prime_7, prime_11, prime_13, prime_19, prime_37, prime_73, trivial⟩ (by decide +kernel)
  · exact safe_of_check 796 [(5, 3), (13, 1), (17, 1), (37, 1), (47, 1), (61, 1), (137, 1)] ⟨prime_5, prime_13, prime_17, prime_37, prime_47, prime_61, prime_137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 797 [(2, 7), (5, 2), (397, 1), (317609, 1)] ⟨prime_2, prime_5, prime_397, prime_317609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 798 [(3, 5), (5, 1), (53, 1), (89, 1), (173, 1), (409, 1)] ⟨prime_3, prime_5, prime_53, prime_89, prime_173, prime_409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 799 [(2, 4), (5, 1), (199, 1), (401, 1), (63841, 1)] ⟨prime_2, prime_5, prime_199, prime_401, prime_63841, trivial⟩ (by decide +kernel)
  · exact safe_of_check 800 [(11, 1), (73, 1), (797, 1), (640009, 1)] ⟨prime_11, prime_73, prime_797, prime_640009, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25 (h : ℕ) (hlo : 801 ≤ h) (hhi : h ≤ 832) : safe h := by
  interval_cases h
  · exact safe_of_check 801 [(2, 4), (3, 4), (5, 1), (7, 1), (19, 1), (67, 1), (7129, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_19, prime_67, prime_7129, trivial⟩ (by decide +kernel)
  · exact safe_of_check 802 [(5, 1), (7, 1), (17, 1), (23, 1), (47, 1), (643213, 1)] ⟨prime_5, prime_7, prime_17, prime_23, prime_47, prime_643213, trivial⟩ (by decide +kernel)
  · exact safe_of_check 803 [(2, 7), (5, 2), (13, 1), (31, 1), (322409, 1)] ⟨prime_2, prime_5, prime_13, prime_31, prime_322409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 804 [(3, 5), (5, 2), (13, 2), (17, 1), (89, 1), (269, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_89, prime_269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 805 [(2, 5), (29, 1), (101, 1), (401, 1), (11173, 1)] ⟨prime_2, prime_29, prime_101, prime_401, prime_11173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 806 [(5, 1), (11, 1), (41, 1), (73, 1), (809, 1), (3169, 1)] ⟨prime_5, prime_11, prime_41, prime_73, prime_809, prime_3169, trivial⟩ (by decide +kernel)
  · exact safe_of_check 807 [(2, 4), (3, 7), (5, 1), (67, 1), (97, 1), (373, 1)] ⟨prime_2, prime_3, prime_5, prime_67, prime_97, prime_373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 808 [(5, 1), (7, 1), (13, 1), (23, 1), (811, 1), (50221, 1)] ⟨prime_5, prime_7, prime_13, prime_23, prime_811, prime_50221, trivial⟩ (by decide +kernel)
  · exact safe_of_check 809 [(2, 4), (5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (65449, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_29, prime_31, prime_65449, trivial⟩ (by decide +kernel)
  · exact safe_of_check 810 [(3, 4), (269, 1), (271, 1), (72901, 1)] ⟨prime_3, prime_269, prime_271, prime_72901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 811 [(2, 5), (5, 1), (11, 1), (17, 1), (37, 1), (53, 1), (73, 1), (101, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_37, prime_53, prime_73, prime_101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 812 [(5, 1), (163, 1), (809, 1), (659353, 1)] ⟨prime_5, prime_163, prime_809, prime_659353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 813 [(2, 6), (3, 7), (5, 1), (17, 1), (36721, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_36721, trivial⟩ (by decide +kernel)
  · exact safe_of_check 814 [(5, 1), (19, 1), (43, 1), (89, 1), (811, 1), (1489, 1)] ⟨prime_5, prime_19, prime_43, prime_89, prime_811, prime_1489, trivial⟩ (by decide +kernel)
  · exact safe_of_check 815 [(2, 4), (7, 1), (29, 1), (409, 1), (332117, 1)] ⟨prime_2, prime_7, prime_29, prime_409, prime_332117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 816 [(3, 5), (5, 1), (7, 1), (13, 1), (271, 1), (14797, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_271, prime_14797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 817 [(2, 4), (5, 1), (11, 1), (13, 1), (37, 1), (41, 1), (25673, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_37, prime_41, prime_25673, trivial⟩ (by decide +kernel)
  · exact safe_of_check 818 [(5, 1), (163, 1), (821, 1), (669133, 1)] ⟨prime_5, prime_163, prime_821, prime_669133, trivial⟩ (by decide +kernel)
  · exact safe_of_check 819 [(2, 6), (3, 4), (5, 1), (17, 1), (29, 1), (137, 1), (257, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_29, prime_137, prime_257, trivial⟩ (by decide +kernel)
  · exact safe_of_check 820 [(19, 1), (43, 1), (641, 1), (823, 1), (1049, 1)] ⟨prime_19, prime_43, prime_641, prime_823, prime_1049, trivial⟩ (by decide +kernel)
  · exact safe_of_check 821 [(2, 5), (5, 2), (13, 1), (17, 1), (61, 1), (103, 1), (409, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_61, prime_103, prime_409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 822 [(3, 5), (5, 2), (7, 1), (11, 1), (13, 1), (193, 1), (389, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_13, prime_193, prime_389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 823 [(2, 4), (5, 1), (7, 1), (41, 1), (59, 1), (338669, 1)] ⟨prime_2, prime_5, prime_7, prime_41, prime_59, prime_338669, trivial⟩ (by decide +kernel)
  · exact safe_of_check 824 [(5, 1), (229, 1), (593, 1), (821, 1), (827, 1)] ⟨prime_5, prime_229, prime_593, prime_821, prime_827, trivial⟩ (by decide +kernel)
  · exact safe_of_check 825 [(2, 4), (3, 5), (23, 1), (137, 1), (37813, 1)] ⟨prime_2, prime_3, prime_23, prime_137, prime_37813, trivial⟩ (by decide +kernel)
  · exact safe_of_check 826 [(5, 1), (61, 1), (823, 1), (829, 1), (2237, 1)] ⟨prime_5, prime_61, prime_823, prime_829, prime_2237, trivial⟩ (by decide +kernel)
  · exact safe_of_check 827 [(2, 5), (5, 1), (83, 1), (103, 1), (569, 1), (601, 1)] ⟨prime_2, prime_5, prime_83, prime_103, prime_569, prime_601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 828 [(3, 4), (5, 2), (11, 1), (17, 1), (277, 1), (4481, 1)] ⟨prime_3, prime_5, prime_11, prime_17, prime_277, prime_4481, trivial⟩ (by decide +kernel)
  · exact safe_of_check 829 [(2, 8), (5, 3), (7, 1), (13, 1), (59, 1), (2749, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_59, prime_2749, trivial⟩ (by decide +kernel)
  · exact safe_of_check 830 [(7, 2), (13, 1), (17, 1), (197, 1), (269, 1), (827, 1)] ⟨prime_7, prime_13, prime_17, prime_197, prime_269, prime_827, trivial⟩ (by decide +kernel)
  · exact safe_of_check 831 [(2, 4), (3, 5), (5, 1), (23, 1), (139, 1), (7673, 1)] ⟨prime_2, prime_3, prime_5, prime_23, prime_139, prime_7673, trivial⟩ (by decide +kernel)
  · exact safe_of_check 832 [(5, 1), (37, 1), (53, 1), (167, 1), (353, 1), (829, 1)] ⟨prime_5, prime_37, prime_53, prime_167, prime_353, prime_829, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block26 (h : ℕ) (hlo : 833 ≤ h) (hhi : h ≤ 864) : safe h := by
  interval_cases h
  · exact safe_of_check 833 [(2, 4), (5, 1), (11, 1), (19, 1), (37, 1), (83, 1), (9377, 1)] ⟨prime_2, prime_5, prime_11, prime_19, prime_37, prime_83, prime_9377, trivial⟩ (by decide +kernel)
  · exact safe_of_check 834 [(3, 6), (5, 1), (13, 1), (29, 1), (31, 1), (41, 1), (277, 1)] ⟨prime_3, prime_5, prime_13, prime_29, prime_31, prime_41, prime_277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 835 [(2, 8), (13, 1), (419, 1), (348617, 1)] ⟨prime_2, prime_13, prime_419, prime_348617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 836 [(5, 1), (7, 2), (17, 1), (113, 1), (839, 1), (1237, 1)] ⟨prime_5, prime_7, prime_17, prime_113, prime_839, prime_1237, trivial⟩ (by decide +kernel)
  · exact safe_of_check 837 [(2, 5), (3, 4), (5, 1), (7, 1), (139, 1), (38921, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_139, prime_38921, trivial⟩ (by decide +kernel)
  · exact safe_of_check 838 [(5, 1), (17, 1), (29, 2), (101, 1), (167, 1), (409, 1)] ⟨prime_5, prime_17, prime_29, prime_101, prime_167, prime_409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 839 [(2, 4), (5, 1), (11, 1), (19, 1), (421, 1), (70393, 1)] ⟨prime_2, prime_5, prime_11, prime_19, prime_421, prime_70393, trivial⟩ (by decide +kernel)
  · exact safe_of_check 840 [(3, 6), (31, 1), (281, 1), (78401, 1)] ⟨prime_3, prime_31, prime_281, prime_78401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 841 [(2, 4), (5, 1), (211, 1), (419, 1), (70729, 1)] ⟨prime_2, prime_5, prime_211, prime_419, prime_70729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 842 [(5, 1), (13, 2), (97, 1), (839, 1), (7309, 1)] ⟨prime_5, prime_13, prime_97, prime_839, prime_7309, trivial⟩ (by decide +kernel)
  · exact safe_of_check 843 [(2, 5), (3, 5), (5, 1), (7, 1), (13, 1), (47, 1), (3037, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_47, prime_3037, trivial⟩ (by decide +kernel)
  · exact safe_of_check 844 [(5, 1), (7, 1), (11, 2), (29, 2), (142469, 1)] ⟨prime_5, prime_7, prime_11, prime_29, prime_142469, trivial⟩ (by decide +kernel)
  · exact safe_of_check 845 [(2, 6), (17, 1), (53, 1), (421, 1), (21001, 1)] ⟨prime_2, prime_17, prime_53, prime_421, prime_21001, trivial⟩ (by decide +kernel)
  · exact safe_of_check 846 [(3, 4), (5, 2), (281, 1), (283, 1), (3181, 1)] ⟨prime_3, prime_5, prime_281, prime_283, prime_3181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 847 [(2, 4), (5, 2), (13, 1), (17, 1), (41, 1), (211, 1), (673, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_41, prime_211, prime_673, trivial⟩ (by decide +kernel)
  · exact safe_of_check 848 [(5, 1), (13, 2), (23, 1), (29, 1), (37, 1), (137, 1), (181, 1)] ⟨prime_5, prime_13, prime_23, prime_29, prime_37, prime_137, prime_181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 849 [(2, 4), (3, 5), (5, 1), (47, 1), (71, 1), (8009, 1)] ⟨prime_2, prime_3, prime_5, prime_47, prime_71, prime_8009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 850 [(7, 1), (11, 2), (853, 1), (722509, 1)] ⟨prime_7, prime_11, prime_853, prime_722509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 851 [(2, 6), (5, 1), (7, 1), (53, 1), (61, 1), (72421, 1)] ⟨prime_2, prime_5, prime_7, prime_53, prime_61, prime_72421, trivial⟩ (by decide +kernel)
  · exact safe_of_check 852 [(3, 5), (5, 1), (19, 1), (283, 1), (80657, 1)] ⟨prime_3, prime_5, prime_19, prime_283, prime_80657, trivial⟩ (by decide +kernel)
  · exact safe_of_check 853 [(2, 5), (5, 2), (17, 1), (107, 1), (363809, 1)] ⟨prime_2, prime_5, prime_17, prime_107, prime_363809, trivial⟩ (by decide +kernel)
  · exact safe_of_check 854 [(5, 2), (23, 1), (37, 1), (857, 1), (29173, 1)] ⟨prime_5, prime_23, prime_37, prime_857, prime_29173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 855 [(2, 4), (3, 4), (11, 1), (13, 1), (17, 1), (71, 1), (2389, 1)] ⟨prime_2, prime_3, prime_11, prime_13, prime_17, prime_71, prime_2389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 856 [(5, 1), (13, 1), (853, 1), (859, 1), (11273, 1)] ⟨prime_5, prime_13, prime_853, prime_859, prime_11273, trivial⟩ (by decide +kernel)
  · exact safe_of_check 857 [(2, 4), (5, 1), (7, 1), (43, 1), (61, 1), (367229, 1)] ⟨prime_2, prime_5, prime_7, prime_43, prime_61, prime_367229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 858 [(3, 5), (5, 1), (7, 1), (19, 1), (41, 1), (157, 1), (521, 1)] ⟨prime_3, prime_5, prime_7, prime_19, prime_41, prime_157, prime_521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 859 [(2, 5), (5, 1), (107, 1), (113, 1), (431, 1), (653, 1)] ⟨prime_2, prime_5, prime_107, prime_113, prime_431, prime_653, trivial⟩ (by decide +kernel)
  · exact safe_of_check 860 [(13, 1), (857, 1), (863, 1), (56893, 1)] ⟨prime_13, prime_857, prime_863, prime_56893, trivial⟩ (by decide +kernel)
  · exact safe_of_check 861 [(2, 7), (3, 6), (5, 1), (11, 1), (13, 1), (8237, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_13, prime_8237, trivial⟩ (by decide +kernel)
  · exact safe_of_check 862 [(5, 1), (17, 1), (109, 1), (173, 1), (401, 1), (859, 1)] ⟨prime_5, prime_17, prime_109, prime_173, prime_401, prime_859, trivial⟩ (by decide +kernel)
  · exact safe_of_check 863 [(2, 4), (5, 1), (29, 1), (43, 1), (433, 1), (12841, 1)] ⟨prime_2, prime_5, prime_29, prime_43, prime_433, prime_12841, trivial⟩ (by decide +kernel)
  · exact safe_of_check 864 [(3, 4), (5, 1), (7, 1), (17, 2), (41, 1), (53, 1), (313, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_41, prime_53, prime_313, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block27 (h : ℕ) (hlo : 865 ≤ h) (hhi : h ≤ 896) : safe h := by
  interval_cases h
  · exact safe_of_check 865 [(2, 4), (7, 1), (31, 1), (431, 1), (374117, 1)] ⟨prime_2, prime_7, prime_31, prime_431, prime_374117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 866 [(5, 1), (11, 1), (79, 1), (863, 1), (149993, 1)] ⟨prime_5, prime_11, prime_79, prime_863, prime_149993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 867 [(2, 7), (3, 6), (5, 1), (29, 1), (41761, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_41761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 868 [(5, 1), (13, 1), (67, 1), (73, 1), (173, 1), (10321, 1)] ⟨prime_5, prime_13, prime_67, prime_73, prime_173, prime_10321, trivial⟩ (by decide +kernel)
  · exact safe_of_check 869 [(2, 5), (5, 1), (13, 1), (37, 1), (109, 1), (157, 1), (433, 1)] ⟨prime_2, prime_5, prime_13, prime_37, prime_109, prime_157, prime_433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 870 [(3, 5), (17, 2), (37, 1), (97, 1), (2273, 1)] ⟨prime_3, prime_17, prime_37, prime_97, prime_2273, trivial⟩ (by decide +kernel)
  · exact safe_of_check 871 [(2, 4), (5, 2), (7, 1), (19, 1), (23, 1), (31, 1), (15173, 1)] ⟨prime_2, prime_5, prime_7, prime_19, prime_23, prime_31, prime_15173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 872 [(5, 3), (7, 1), (11, 1), (17, 1), (79, 1), (44729, 1)] ⟨prime_5, prime_7, prime_11, prime_17, prime_79, prime_44729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 873 [(2, 4), (3, 4), (5, 1), (13, 1), (29, 1), (73, 1), (3257, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_29, prime_73, prime_3257, trivial⟩ (by decide +kernel)
  · exact safe_of_check 874 [(5, 1), (13, 1), (67, 1), (877, 1), (152777, 1)] ⟨prime_5, prime_13, prime_67, prime_877, prime_152777, trivial⟩ (by decide +kernel)
  · exact safe_of_check 875 [(2, 5), (41, 1), (109, 1), (439, 1), (9337, 1)] ⟨prime_2, prime_41, prime_109, prime_439, prime_9337, trivial⟩ (by decide +kernel)
  · exact safe_of_check 876 [(3, 5), (5, 1), (97, 1), (293, 1), (17053, 1)] ⟨prime_3, prime_5, prime_97, prime_293, prime_17053, trivial⟩ (by decide +kernel)
  · exact safe_of_check 877 [(2, 6), (5, 1), (11, 1), (19, 1), (23, 1), (29, 1), (89, 1), (149, 1)] ⟨prime_2, prime_5, prime_11, prime_19, prime_23, prime_29, prime_89, prime_149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 878 [(5, 3), (7, 1), (761, 1), (881, 1), (1013, 1)] ⟨prime_5, prime_7, prime_761, prime_881, prime_1013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 879 [(2, 4), (3, 5), (5, 2), (7, 2), (17, 1), (73, 1), (101, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_17, prime_73, prime_101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 880 [(569, 1), (877, 1), (883, 1), (1361, 1)] ⟨prime_569, prime_877, prime_883, prime_1361, trivial⟩ (by decide +kernel)
  · exact safe_of_check 881 [(2, 4), (5, 1), (13, 1), (17, 1), (439, 1), (77617, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_439, prime_77617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 882 [(3, 4), (5, 1), (13, 1), (59, 1), (61, 1), (109, 1), (293, 1)] ⟨prime_3, prime_5, prime_13, prime_59, prime_61, prime_109, prime_293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 883 [(2, 6), (5, 1), (11, 1), (443, 1), (389849, 1)] ⟨prime_2, prime_5, prime_11, prime_443, prime_389849, trivial⟩ (by decide +kernel)
  · exact safe_of_check 884 [(5, 1), (73, 1), (881, 1), (887, 1), (2141, 1)] ⟨prime_5, prime_73, prime_881, prime_887, prime_2141, trivial⟩ (by decide +kernel)
  · exact safe_of_check 885 [(2, 5), (3, 5), (7, 2), (37, 1), (53, 1), (821, 1)] ⟨prime_2, prime_3, prime_7, prime_37, prime_53, prime_821, trivial⟩ (by decide +kernel)
  · exact safe_of_check 886 [(5, 1), (7, 1), (13, 2), (127, 1), (883, 1), (929, 1)] ⟨prime_5, prime_7, prime_13, prime_127, prime_883, prime_929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 887 [(2, 4), (5, 1), (13, 1), (17, 1), (61, 1), (89, 1), (6449, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_61, prime_89, prime_6449, trivial⟩ (by decide +kernel)
  · exact safe_of_check 888 [(3, 7), (5, 1), (11, 1), (41, 1), (59, 1), (2137, 1)] ⟨prime_3, prime_5, prime_11, prime_41, prime_59, prime_2137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 889 [(2, 4), (5, 1), (17, 1), (223, 1), (443, 1), (4649, 1)] ⟨prime_2, prime_5, prime_17, prime_223, prime_443, prime_4649, trivial⟩ (by decide +kernel)
  · exact safe_of_check 890 [(19, 1), (47, 1), (887, 1), (792109, 1)] ⟨prime_19, prime_47, prime_887, prime_792109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 891 [(2, 5), (3, 4), (5, 1), (37, 1), (149, 1), (8821, 1)] ⟨prime_2, prime_3, prime_5, prime_37, prime_149, prime_8821, trivial⟩ (by decide +kernel)
  · exact safe_of_check 892 [(5, 1), (7, 1), (29, 1), (127, 1), (179, 1), (27437, 1)] ⟨prime_5, prime_7, prime_29, prime_127, prime_179, prime_27437, trivial⟩ (by decide +kernel)
  · exact safe_of_check 893 [(2, 9), (5, 1), (7, 1), (89, 1), (398729, 1)] ⟨prime_2, prime_5, prime_7, prime_89, prime_398729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 894 [(3, 7), (5, 1), (11, 1), (13, 1), (23, 1), (17761, 1)] ⟨prime_3, prime_5, prime_11, prime_13, prime_23, prime_17761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 895 [(2, 4), (13, 1), (223, 1), (449, 1), (30809, 1)] ⟨prime_2, prime_13, prime_223, prime_449, prime_30809, trivial⟩ (by decide +kernel)
  · exact safe_of_check 896 [(5, 2), (17, 1), (19, 1), (29, 1), (31, 1), (47, 1), (1889, 1)] ⟨prime_5, prime_17, prime_19, prime_29, prime_31, prime_47, prime_1889, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block28 (h : ℕ) (hlo : 897 ≤ h) (hhi : h ≤ 928) : safe h := by
  interval_cases h
  · exact safe_of_check 897 [(2, 4), (3, 5), (5, 2), (149, 1), (44701, 1)] ⟨prime_2, prime_3, prime_5, prime_149, prime_44701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 898 [(5, 1), (17, 1), (53, 1), (179, 1), (233, 1), (3461, 1)] ⟨prime_5, prime_17, prime_53, prime_179, prime_233, prime_3461, trivial⟩ (by decide +kernel)
  · exact safe_of_check 899 [(2, 9), (5, 1), (7, 1), (11, 1), (13, 1), (41, 1), (6217, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_13, prime_41, prime_6217, trivial⟩ (by decide +kernel)
  · exact safe_of_check 900 [(3, 4), (7, 1), (13, 1), (23, 1), (43, 1), (90001, 1)] ⟨prime_3, prime_7, prime_13, prime_23, prime_43, prime_90001, trivial⟩ (by decide +kernel)
  · exact safe_of_check 901 [(2, 5), (5, 1), (113, 1), (449, 1), (81181, 1)] ⟨prime_2, prime_5, prime_113, prime_449, prime_81181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 902 [(5, 1), (29, 1), (31, 1), (181, 1), (813613, 1)] ⟨prime_5, prime_29, prime_31, prime_181, prime_813613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 903 [(2, 4), (3, 5), (5, 2), (89, 1), (151, 1), (509, 1)] ⟨prime_2, prime_3, prime_5, prime_89, prime_151, prime_509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 904 [(5, 2), (17, 1), (53, 1), (97, 1), (337, 1), (907, 1)] ⟨prime_5, prime_17, prime_53, prime_97, prime_337, prime_907, trivial⟩ (by decide +kernel)
  · exact safe_of_check 905 [(2, 4), (11, 1), (41, 1), (227, 1), (409517, 1)] ⟨prime_2, prime_11, prime_41, prime_227, prime_409517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 906 [(3, 5), (5, 1), (7, 1), (17, 1), (29, 1), (37, 1), (43, 1), (101, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_29, prime_37, prime_43, prime_101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 907 [(2, 5), (5, 1), (7, 1), (13, 1), (37, 1), (113, 1), (11117, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_37, prime_113, prime_11117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 908 [(5, 1), (13, 1), (181, 1), (911, 1), (63421, 1)] ⟨prime_5, prime_13, prime_181, prime_911, prime_63421, trivial⟩ (by decide +kernel)
  · exact safe_of_check 909 [(2, 6), (3, 4), (5, 1), (19, 1), (151, 1), (9181, 1)] ⟨prime_2, prime_3, prime_5, prime_19, prime_151, prime_9181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 910 [(11, 1), (83, 1), (907, 1), (828109, 1)] ⟨prime_11, prime_83, prime_907, prime_828109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 911 [(2, 4), (5, 1), (149, 1), (227, 1), (457, 1), (557, 1)] ⟨prime_2, prime_5, prime_149, prime_227, prime_457, prime_557, trivial⟩ (by decide +kernel)
  · exact safe_of_check 912 [(3, 5), (5, 1), (13, 1), (61, 1), (101, 1), (7109, 1)] ⟨prime_3, prime_5, prime_13, prime_61, prime_101, prime_7109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 913 [(2, 4), (5, 1), (7, 1), (13, 1), (17, 1), (229, 1), (24517, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_17, prime_229, prime_24517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 914 [(5, 1), (7, 1), (131, 1), (911, 1), (167081, 1)] ⟨prime_5, prime_7, prime_131, prime_911, prime_167081, trivial⟩ (by decide +kernel)
  · exact safe_of_check 915 [(2, 6), (3, 6), (17, 1), (19, 1), (193, 1), (241, 1)] ⟨prime_2, prime_3, prime_17, prime_19, prime_193, prime_241, trivial⟩ (by decide +kernel)
  · exact safe_of_check 916 [(5, 1), (11, 1), (41, 1), (83, 1), (919, 1), (4093, 1)] ⟨prime_5, prime_11, prime_41, prime_83, prime_919, prime_4093, trivial⟩ (by decide +kernel)
  · exact safe_of_check 917 [(2, 5), (5, 1), (23, 1), (53, 1), (457, 1), (7933, 1)] ⟨prime_2, prime_5, prime_23, prime_53, prime_457, prime_7933, trivial⟩ (by decide +kernel)
  · exact safe_of_check 918 [(3, 4), (5, 1), (61, 1), (307, 1), (93637, 1)] ⟨prime_3, prime_5, prime_61, prime_307, prime_93637, trivial⟩ (by decide +kernel)
  · exact safe_of_check 919 [(2, 4), (5, 1), (229, 1), (461, 1), (84457, 1)] ⟨prime_2, prime_5, prime_229, prime_461, prime_84457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 920 [(7, 1), (13, 1), (71, 1), (131, 1), (829, 1), (1021, 1)] ⟨prime_7, prime_13, prime_71, prime_131, prime_829, prime_1021, trivial⟩ (by decide +kernel)
  · exact safe_of_check 921 [(2, 4), (3, 6), (5, 3), (7, 1), (11, 1), (13, 1), (17, 1), (29, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_13, prime_17, prime_29, trivial⟩ (by decide +kernel)
  · exact safe_of_check 922 [(5, 2), (37, 1), (919, 1), (850093, 1)] ⟨prime_5, prime_37, prime_919, prime_850093, trivial⟩ (by decide +kernel)
  · exact safe_of_check 923 [(2, 5), (5, 1), (17, 1), (23, 1), (463, 1), (25057, 1)] ⟨prime_2, prime_5, prime_17, prime_23, prime_463, prime_25057, trivial⟩ (by decide +kernel)
  · exact safe_of_check 924 [(3, 5), (5, 1), (103, 1), (307, 1), (18973, 1)] ⟨prime_3, prime_5, prime_103, prime_307, prime_18973, trivial⟩ (by decide +kernel)
  · exact safe_of_check 925 [(2, 7), (13, 1), (29, 1), (461, 1), (32909, 1)] ⟨prime_2, prime_13, prime_29, prime_461, prime_32909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 926 [(5, 1), (13, 1), (71, 1), (317, 1), (541, 1), (929, 1)] ⟨prime_5, prime_13, prime_71, prime_317, prime_541, prime_929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 927 [(2, 4), (3, 4), (5, 1), (7, 1), (11, 1), (31, 1), (47741, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_31, prime_47741, trivial⟩ (by decide +kernel)
  · exact safe_of_check 928 [(5, 2), (7, 2), (19, 1), (37, 1), (277, 1), (3109, 1)] ⟨prime_5, prime_7, prime_19, prime_37, prime_277, prime_3109, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block29 (h : ℕ) (hlo : 929 ≤ h) (hhi : h ≤ 960) : safe h := by
  interval_cases h
  · exact safe_of_check 929 [(2, 4), (5, 2), (41, 1), (233, 1), (421, 1), (463, 1)] ⟨prime_2, prime_5, prime_41, prime_233, prime_421, prime_463, trivial⟩ (by decide +kernel)
  · exact safe_of_check 930 [(3, 5), (17, 1), (103, 1), (311, 1), (5653, 1)] ⟨prime_3, prime_17, prime_103, prime_311, prime_5653, trivial⟩ (by decide +kernel)
  · exact safe_of_check 931 [(2, 7), (5, 1), (29, 1), (467, 1), (86677, 1)] ⟨prime_2, prime_5, prime_29, prime_467, prime_86677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 932 [(5, 1), (11, 1), (17, 1), (173, 1), (929, 1), (5021, 1)] ⟨prime_5, prime_11, prime_17, prime_173, prime_929, prime_5021, trivial⟩ (by decide +kernel)
  · exact safe_of_check 933 [(2, 5), (3, 5), (5, 1), (13, 1), (31, 1), (137, 1), (353, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_31, prime_137, prime_353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 934 [(5, 1), (7, 2), (13, 1), (19, 1), (937, 1), (13421, 1)] ⟨prime_5, prime_7, prime_13, prime_19, prime_937, prime_13421, trivial⟩ (by decide +kernel)
  · exact safe_of_check 935 [(2, 4), (7, 1), (29, 1), (67, 1), (233, 1), (15073, 1)] ⟨prime_2, prime_7, prime_29, prime_67, prime_233, prime_15073, trivial⟩ (by decide +kernel)
  · exact safe_of_check 936 [(3, 4), (5, 1), (311, 1), (313, 1), (19469, 1)] ⟨prime_3, prime_5, prime_311, prime_313, prime_19469, trivial⟩ (by decide +kernel)
  · exact safe_of_check 937 [(2, 4), (5, 1), (47, 1), (467, 1), (438989, 1)] ⟨prime_2, prime_5, prime_47, prime_467, prime_438989, trivial⟩ (by decide +kernel)
  · exact safe_of_check 938 [(5, 1), (11, 1), (13, 1), (17, 1), (53, 1), (941, 1), (1277, 1)] ⟨prime_5, prime_11, prime_13, prime_17, prime_53, prime_941, prime_1277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 939 [(2, 5), (3, 5), (5, 1), (13, 1), (97, 1), (101, 1), (157, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_97, prime_101, prime_157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 940 [(17, 1), (23, 1), (41, 1), (937, 1), (51977, 1)] ⟨prime_17, prime_23, prime_41, prime_937, prime_51977, trivial⟩ (by decide +kernel)
  · exact safe_of_check 941 [(2, 6), (5, 1), (7, 1), (59, 1), (67, 1), (73, 1), (1213, 1)] ⟨prime_2, prime_5, prime_7, prime_59, prime_67, prime_73, prime_1213, trivial⟩ (by decide +kernel)
  · exact safe_of_check 942 [(3, 6), (5, 1), (7, 1), (313, 1), (98597, 1)] ⟨prime_3, prime_5, prime_7, prime_313, prime_98597, trivial⟩ (by decide +kernel)
  · exact safe_of_check 943 [(2, 4), (5, 1), (11, 1), (37, 1), (43, 1), (47, 1), (61, 1), (197, 1)] ⟨prime_2, prime_5, prime_11, prime_37, prime_43, prime_47, prime_61, prime_197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 944 [(5, 1), (37, 1), (941, 1), (947, 1), (4817, 1)] ⟨prime_5, prime_37, prime_941, prime_947, prime_4817, trivial⟩ (by decide +kernel)
  · exact safe_of_check 945 [(2, 4), (3, 4), (79, 1), (157, 1), (49613, 1)] ⟨prime_2, prime_3, prime_79, prime_157, prime_49613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 946 [(5, 2), (13, 1), (23, 1), (41, 1), (73, 1), (35797, 1)] ⟨prime_5, prime_13, prime_23, prime_41, prime_73, prime_35797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 947 [(2, 6), (5, 2), (13, 1), (17, 1), (19, 1), (59, 1), (2029, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_19, prime_59, prime_2029, trivial⟩ (by decide +kernel)
  · exact safe_of_check 948 [(3, 6), (5, 1), (7, 1), (61, 1), (317, 1), (1637, 1)] ⟨prime_3, prime_5, prime_7, prime_61, prime_317, prime_1637, trivial⟩ (by decide +kernel)
  · exact safe_of_check 949 [(2, 5), (5, 1), (7, 1), (11, 1), (17, 1), (43, 1), (113, 1), (797, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_17, prime_43, prime_113, prime_797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 950 [(29, 1), (947, 1), (953, 1), (31121, 1)] ⟨prime_29, prime_947, prime_953, prime_31121, trivial⟩ (by decide +kernel)
  · exact safe_of_check 951 [(2, 4), (3, 5), (5, 1), (13, 1), (53, 1), (79, 1), (773, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_53, prime_79, prime_773, trivial⟩ (by decide +kernel)
  · exact safe_of_check 952 [(5, 1), (13, 1), (73, 1), (191, 1), (906313, 1)] ⟨prime_5, prime_13, prime_73, prime_191, prime_906313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 953 [(2, 4), (5, 2), (19, 1), (239, 1), (454109, 1)] ⟨prime_2, prime_5, prime_19, prime_239, prime_454109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 954 [(3, 4), (5, 3), (11, 1), (29, 1), (317, 1), (809, 1)] ⟨prime_3, prime_5, prime_11, prime_29, prime_317, prime_809, trivial⟩ (by decide +kernel)
  · exact safe_of_check 955 [(2, 5), (7, 1), (17, 1), (479, 1), (593, 1), (769, 1)] ⟨prime_2, prime_7, prime_17, prime_479, prime_593, prime_769, trivial⟩ (by decide +kernel)
  · exact safe_of_check 956 [(5, 1), (7, 1), (137, 1), (953, 1), (182789, 1)] ⟨prime_5, prime_7, prime_137, prime_953, prime_182789, trivial⟩ (by decide +kernel)
  · exact safe_of_check 957 [(2, 8), (3, 5), (5, 1), (17, 1), (41, 1), (53, 1), (73, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_41, prime_53, prime_73, trivial⟩ (by decide +kernel)
  · exact safe_of_check 958 [(5, 1), (31, 2), (191, 1), (917773, 1)] ⟨prime_5, prime_31, prime_191, prime_917773, trivial⟩ (by decide +kernel)
  · exact safe_of_check 959 [(2, 4), (5, 1), (13, 1), (37, 1), (239, 1), (91969, 1)] ⟨prime_2, prime_5, prime_13, prime_37, prime_239, prime_91969, trivial⟩ (by decide +kernel)
  · exact safe_of_check 960 [(3, 5), (11, 1), (13, 1), (29, 1), (107, 1), (7877, 1)] ⟨prime_3, prime_11, prime_13, prime_29, prime_107, prime_7877, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block30 (h : ℕ) (hlo : 961 ≤ h) (hhi : h ≤ 992) : safe h := by
  interval_cases h
  · exact safe_of_check 961 [(2, 4), (5, 1), (241, 1), (479, 1), (92353, 1)] ⟨prime_2, prime_5, prime_241, prime_479, prime_92353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 962 [(5, 1), (7, 1), (137, 1), (181, 1), (193, 1), (5113, 1)] ⟨prime_5, prime_7, prime_137, prime_181, prime_193, prime_5113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 963 [(2, 8), (3, 4), (5, 1), (7, 1), (23, 1), (51521, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_23, prime_51521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 964 [(5, 1), (13, 1), (17, 1), (29, 2), (31, 2), (967, 1)] ⟨prime_5, prime_13, prime_17, prime_29, prime_31, prime_967, trivial⟩ (by decide +kernel)
  · exact safe_of_check 965 [(2, 5), (11, 2), (13, 1), (37, 1), (281, 1), (1657, 1)] ⟨prime_2, prime_11, prime_13, prime_37, prime_281, prime_1657, trivial⟩ (by decide +kernel)
  · exact safe_of_check 966 [(3, 5), (5, 1), (17, 1), (19, 1), (89, 1), (107, 1), (233, 1)] ⟨prime_3, prime_5, prime_17, prime_19, prime_89, prime_107, prime_233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 967 [(2, 4), (5, 1), (97, 1), (241, 1), (467549, 1)] ⟨prime_2, prime_5, prime_97, prime_241, prime_467549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 968 [(5, 1), (193, 1), (971, 1), (937033, 1)] ⟨prime_5, prime_193, prime_971, prime_937033, trivial⟩ (by decide +kernel)
  · exact safe_of_check 969 [(2, 4), (3, 8), (5, 1), (7, 1), (23, 1), (10433, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_23, prime_10433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 970 [(7, 1), (41, 1), (53, 1), (139, 1), (433, 1), (967, 1)] ⟨prime_7, prime_41, prime_53, prime_139, prime_433, prime_967, trivial⟩ (by decide +kernel)
  · exact safe_of_check 971 [(2, 5), (5, 2), (11, 2), (109, 1), (173, 1), (487, 1)] ⟨prime_2, prime_5, prime_11, prime_109, prime_173, prime_487, trivial⟩ (by decide +kernel)
  · exact safe_of_check 972 [(3, 4), (5, 2), (13, 1), (17, 1), (19, 1), (113, 1), (929, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_19, prime_113, prime_929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 973 [(2, 6), (5, 1), (13, 2), (61, 1), (97, 1), (2801, 1)] ⟨prime_2, prime_5, prime_13, prime_61, prime_97, prime_2801, trivial⟩ (by decide +kernel)
  · exact safe_of_check 974 [(5, 1), (17, 1), (971, 1), (977, 1), (11161, 1)] ⟨prime_5, prime_17, prime_971, prime_977, prime_11161, trivial⟩ (by decide +kernel)
  · exact safe_of_check 975 [(2, 4), (3, 8), (163, 1), (52813, 1)] ⟨prime_2, prime_3, prime_163, prime_52813, trivial⟩ (by decide +kernel)
  · exact safe_of_check 976 [(5, 1), (7, 1), (11, 1), (89, 1), (139, 1), (317, 1), (601, 1)] ⟨prime_5, prime_7, prime_11, prime_89, prime_139, prime_317, prime_601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 977 [(2, 4), (5, 1), (7, 2), (13, 1), (487, 1), (36713, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_487, prime_36713, trivial⟩ (by decide +kernel)
  · exact safe_of_check 978 [(3, 5), (5, 2), (13, 1), (109, 1), (106277, 1)] ⟨prime_3, prime_5, prime_13, prime_109, prime_106277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 979 [(2, 6), (5, 2), (29, 1), (61, 1), (491, 1), (661, 1)] ⟨prime_2, prime_5, prime_29, prime_61, prime_491, prime_661, trivial⟩ (by decide +kernel)
  · exact safe_of_check 980 [(37, 1), (101, 1), (257, 1), (977, 1), (983, 1)] ⟨prime_37, prime_101, prime_257, prime_977, prime_983, trivial⟩ (by decide +kernel)
  · exact safe_of_check 981 [(2, 5), (3, 4), (5, 1), (17, 2), (37, 1), (41, 1), (163, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_37, prime_41, prime_163, trivial⟩ (by decide +kernel)
  · exact safe_of_check 982 [(5, 1), (11, 1), (89, 1), (197, 1), (964333, 1)] ⟨prime_5, prime_11, prime_89, prime_197, prime_964333, trivial⟩ (by decide +kernel)
  · exact safe_of_check 983 [(2, 4), (5, 1), (7, 2), (17, 1), (29, 1), (397, 1), (1217, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_29, prime_397, prime_1217, trivial⟩ (by decide +kernel)
  · exact safe_of_check 984 [(3, 5), (5, 1), (7, 1), (47, 1), (109, 1), (21517, 1)] ⟨prime_3, prime_5, prime_7, prime_47, prime_109, prime_21517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 985 [(2, 4), (13, 1), (19, 1), (137, 1), (491, 1), (3541, 1)] ⟨prime_2, prime_13, prime_19, prime_137, prime_491, prime_3541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 986 [(5, 1), (13, 1), (23, 1), (43, 1), (983, 1), (14957, 1)] ⟨prime_5, prime_13, prime_23, prime_43, prime_983, prime_14957, trivial⟩ (by decide +kernel)
  · exact safe_of_check 987 [(2, 5), (3, 5), (5, 1), (11, 1), (41, 1), (54121, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_41, prime_54121, trivial⟩ (by decide +kernel)
  · exact safe_of_check 988 [(5, 1), (197, 1), (349, 1), (991, 1), (2797, 1)] ⟨prime_5, prime_197, prime_349, prime_991, prime_2797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 989 [(2, 7), (5, 1), (17, 1), (29, 1), (31, 1), (97813, 1)] ⟨prime_2, prime_5, prime_17, prime_29, prime_31, prime_97813, trivial⟩ (by decide +kernel)
  · exact safe_of_check 990 [(3, 4), (7, 1), (13, 1), (47, 1), (331, 1), (8377, 1)] ⟨prime_3, prime_7, prime_13, prime_47, prime_331, prime_8377, trivial⟩ (by decide +kernel)
  · exact safe_of_check 991 [(2, 4), (5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (71, 1), (109, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_17, prime_19, prime_53, prime_71, prime_109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 992 [(5, 1), (23, 1), (43, 1), (89, 1), (199, 1), (11057, 1)] ⟨prime_5, prime_23, prime_43, prime_89, prime_199, prime_11057, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block31 (h : ℕ) (hlo : 993 ≤ h) (hhi : h ≤ 1024) : safe h := by
  interval_cases h
  · exact safe_of_check 993 [(2, 4), (3, 5), (5, 1), (11, 1), (29, 1), (83, 1), (1889, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_29, prime_83, prime_1889, trivial⟩ (by decide +kernel)
  · exact safe_of_check 994 [(5, 1), (991, 1), (997, 1), (197609, 1)] ⟨prime_5, prime_991, prime_997, prime_197609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 995 [(2, 7), (31, 1), (499, 1), (495017, 1)] ⟨prime_2, prime_31, prime_499, prime_495017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 996 [(3, 6), (5, 2), (37, 1), (331, 1), (4409, 1)] ⟨prime_3, prime_5, prime_37, prime_331, prime_4409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 997 [(2, 5), (5, 3), (7, 1), (71, 1), (701, 1), (709, 1)] ⟨prime_2, prime_5, prime_7, prime_71, prime_701, prime_709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 998 [(5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (41, 1), (199, 1), (1429, 1)] ⟨prime_5, prime_7, prime_11, prime_13, prime_17, prime_41, prime_199, prime_1429, trivial⟩ (by decide +kernel)
  · exact safe_of_check 999 [(2, 4), (3, 4), (5, 1), (13, 1), (83, 1), (167, 1), (853, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_83, prime_167, prime_853, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1000 [(17, 1), (59, 1), (293, 1), (997, 1), (3413, 1)] ⟨prime_17, prime_59, prime_293, prime_997, prime_3413, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1001 [(2, 4), (5, 1), (97, 1), (251, 1), (499, 1), (1033, 1)] ⟨prime_2, prime_5, prime_97, prime_251, prime_499, prime_1033, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1002 [(3, 6), (5, 1), (37, 1), (67, 1), (281, 1), (397, 1)] ⟨prime_3, prime_5, prime_37, prime_67, prime_281, prime_397, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1003 [(2, 5), (5, 3), (13, 1), (503, 1), (38693, 1)] ⟨prime_2, prime_5, prime_13, prime_503, prime_38693, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1004 [(5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (53, 1), (61, 1), (661, 1)] ⟨prime_5, prime_7, prime_11, prime_13, prime_19, prime_53, prime_61, prime_661, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1005 [(2, 6), (3, 5), (7, 1), (167, 1), (56113, 1)] ⟨prime_2, prime_3, prime_7, prime_167, prime_56113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1006 [(5, 1), (17, 1), (59, 1), (1009, 1), (202409, 1)] ⟨prime_5, prime_17, prime_59, prime_1009, prime_202409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1007 [(2, 4), (5, 1), (101, 1), (251, 1), (507029, 1)] ⟨prime_2, prime_5, prime_101, prime_251, prime_507029, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1008 [(3, 4), (5, 1), (17, 1), (29, 1), (67, 1), (229, 1), (337, 1)] ⟨prime_3, prime_5, prime_17, prime_29, prime_67, prime_229, prime_337, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1009 [(2, 4), (5, 1), (11, 1), (23, 1), (61, 1), (503, 1), (1669, 1)] ⟨prime_2, prime_5, prime_11, prime_23, prime_61, prime_503, prime_1669, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1010 [(19, 1), (53, 1), (1013, 1), (1020109, 1)] ⟨prime_19, prime_53, prime_1013, prime_1020109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1011 [(2, 6), (3, 5), (5, 1), (7, 1), (13, 2), (41, 1), (277, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_41, prime_277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1012 [(5, 1), (7, 1), (13, 1), (29, 1), (1009, 1), (78781, 1)] ⟨prime_5, prime_7, prime_13, prime_29, prime_1009, prime_78781, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1013 [(2, 5), (5, 1), (101, 1), (127, 1), (241, 1), (2129, 1)] ⟨prime_2, prime_5, prime_101, prime_127, prime_241, prime_2129, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1014 [(3, 5), (5, 1), (73, 1), (113, 1), (313, 1), (337, 1)] ⟨prime_3, prime_5, prime_73, prime_113, prime_313, prime_337, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1015 [(2, 4), (11, 1), (17, 1), (23, 1), (157, 1), (193, 1), (509, 1)] ⟨prime_2, prime_11, prime_17, prime_23, prime_157, prime_193, prime_509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1016 [(5, 1), (13, 1), (1013, 1), (1019, 1), (15881, 1)] ⟨prime_5, prime_13, prime_1013, prime_1019, prime_15881, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1017 [(2, 4), (3, 4), (5, 1), (13, 2), (17, 1), (37, 1), (1553, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_17, prime_37, prime_1553, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1018 [(5, 1), (7, 1), (29, 1), (37, 2), (757, 1), (1021, 1)] ⟨prime_5, prime_7, prime_29, prime_37, prime_757, prime_1021, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1019 [(2, 5), (5, 1), (7, 1), (73, 1), (127, 1), (103837, 1)] ⟨prime_2, prime_5, prime_7, prime_73, prime_127, prime_103837, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1020 [(3, 5), (11, 1), (31, 1), (113, 1), (115601, 1)] ⟨prime_3, prime_11, prime_31, prime_113, prime_115601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1021 [(2, 12), (5, 2), (509, 1), (20849, 1)] ⟨prime_2, prime_5, prime_509, prime_20849, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1022 [(5, 2), (29, 1), (41, 1), (1019, 1), (36017, 1)] ⟨prime_5, prime_29, prime_41, prime_1019, prime_36017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1023 [(2, 4), (3, 6), (5, 1), (17, 1), (19, 1), (53, 1), (1097, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_19, prime_53, prime_1097, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1024 [(5, 1), (13, 1), (79, 1), (1021, 1), (209717, 1)] ⟨prime_5, prime_13, prime_79, prime_1021, prime_209717, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block32 (h : ℕ) (hlo : 1025 ≤ h) (hhi : h ≤ 1056) : safe h := by
  interval_cases h
  · exact safe_of_check 1025 [(2, 4), (7, 1), (13, 1), (17, 1), (73, 1), (257, 1), (2377, 1)] ⟨prime_2, prime_7, prime_13, prime_17, prime_73, prime_257, prime_2377, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1026 [(3, 4), (5, 1), (7, 3), (11, 1), (31, 1), (149, 1), (157, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_31, prime_149, prime_157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1027 [(2, 12), (5, 1), (103, 1), (197, 1), (2677, 1)] ⟨prime_2, prime_5, prime_103, prime_197, prime_2677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1028 [(5, 2), (41, 1), (1031, 1), (1056793, 1)] ⟨prime_5, prime_41, prime_1031, prime_1056793, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1029 [(2, 5), (3, 6), (5, 2), (13, 1), (19, 1), (43, 1), (181, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_19, prime_43, prime_181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1030 [(13, 1), (73, 1), (79, 1), (1033, 1), (14533, 1)] ⟨prime_13, prime_73, prime_79, prime_1033, prime_14533, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1031 [(2, 4), (5, 1), (11, 1), (47, 1), (257, 1), (106297, 1)] ⟨prime_2, prime_5, prime_11, prime_47, prime_257, prime_106297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1032 [(3, 5), (5, 1), (7, 3), (17, 1), (23, 1), (6961, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_23, prime_6961, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1033 [(2, 4), (5, 1), (7, 1), (37, 1), (103, 1), (533549, 1)] ⟨prime_2, prime_5, prime_7, prime_37, prime_103, prime_533549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1034 [(5, 1), (17, 1), (61, 1), (1031, 1), (213833, 1)] ⟨prime_5, prime_17, prime_61, prime_1031, prime_213833, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1035 [(2, 5), (3, 4), (43, 1), (173, 1), (59513, 1)] ⟨prime_2, prime_3, prime_43, prime_173, prime_59513, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1036 [(5, 1), (97, 1), (1033, 1), (1039, 1), (2213, 1)] ⟨prime_5, prime_97, prime_1033, prime_1039, prime_2213, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1037 [(2, 6), (5, 1), (11, 1), (13, 1), (29, 1), (47, 1), (18541, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_29, prime_47, prime_18541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1038 [(3, 5), (5, 1), (13, 1), (23, 1), (347, 1), (9209, 1)] ⟨prime_3, prime_5, prime_13, prime_23, prime_347, prime_9209, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1039 [(2, 4), (5, 1), (7, 1), (37, 1), (41, 1), (521, 1), (2633, 1)] ⟨prime_2, prime_5, prime_7, prime_37, prime_41, prime_521, prime_2633, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1040 [(7, 1), (17, 1), (61, 1), (101, 1), (149, 1), (10709, 1)] ⟨prime_7, prime_17, prime_61, prime_101, prime_149, prime_10709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1041 [(2, 4), (3, 5), (5, 1), (29, 1), (173, 1), (12041, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_173, prime_12041, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1042 [(5, 1), (11, 1), (13, 1), (17, 4), (19, 1), (1039, 1)] ⟨prime_5, prime_11, prime_13, prime_17, prime_19, prime_1039, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1043 [(2, 6), (5, 1), (13, 1), (523, 1), (543929, 1)] ⟨prime_2, prime_5, prime_13, prime_523, prime_543929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1044 [(3, 4), (5, 1), (53, 1), (347, 1), (349, 1), (457, 1)] ⟨prime_3, prime_5, prime_53, prime_347, prime_349, prime_457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1045 [(2, 5), (131, 1), (521, 1), (546017, 1)] ⟨prime_2, prime_131, prime_521, prime_546017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1046 [(5, 3), (7, 1), (149, 1), (1049, 1), (8753, 1)] ⟨prime_5, prime_7, prime_149, prime_1049, prime_8753, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1047 [(2, 4), (3, 5), (5, 2), (7, 1), (29, 1), (60901, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_29, prime_60901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1048 [(5, 1), (11, 1), (19, 1), (1051, 1), (1098313, 1)] ⟨prime_5, prime_11, prime_19, prime_1051, prime_1098313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1049 [(2, 4), (5, 1), (17, 1), (263, 1), (523, 1), (6473, 1)] ⟨prime_2, prime_5, prime_17, prime_263, prime_523, prime_6473, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1050 [(3, 7), (13, 1), (349, 1), (122501, 1)] ⟨prime_3, prime_13, prime_349, prime_122501, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1051 [(2, 5), (5, 1), (13, 1), (17, 1), (29, 1), (31, 1), (131, 1), (293, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_29, prime_31, prime_131, prime_293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1052 [(5, 1), (41, 1), (211, 1), (1049, 1), (26993, 1)] ⟨prime_5, prime_41, prime_211, prime_1049, prime_26993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1053 [(2, 7), (3, 4), (5, 2), (7, 1), (11, 1), (229, 1), (269, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_229, prime_269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1054 [(5, 2), (7, 1), (37, 1), (151, 1), (1051, 1), (1201, 1)] ⟨prime_5, prime_7, prime_37, prime_151, prime_1051, prime_1201, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1055 [(2, 4), (13, 2), (23, 2), (37, 1), (89, 1), (263, 1)] ⟨prime_2, prime_13, prime_23, prime_37, prime_89, prime_263, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1056 [(3, 7), (5, 1), (13, 1), (353, 1), (24781, 1)] ⟨prime_3, prime_5, prime_13, prime_353, prime_24781, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block33 (h : ℕ) (hlo : 1057 ≤ h) (hhi : h ≤ 1088) : safe h := by
  interval_cases h
  · exact safe_of_check 1057 [(2, 4), (5, 1), (17, 1), (31, 1), (53, 1), (558629, 1)] ⟨prime_2, prime_5, prime_17, prime_31, prime_53, prime_558629, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1058 [(5, 1), (211, 1), (373, 1), (1061, 1), (3001, 1)] ⟨prime_5, prime_211, prime_373, prime_1061, prime_3001, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1059 [(2, 7), (3, 5), (5, 1), (11, 1), (17, 1), (59, 1), (733, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_17, prime_59, prime_733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1060 [(7, 1), (149, 1), (151, 1), (1063, 1), (7541, 1)] ⟨prime_7, prime_149, prime_151, prime_1063, prime_7541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1061 [(2, 5), (5, 1), (7, 1), (19, 1), (23, 2), (112573, 1)] ⟨prime_2, prime_5, prime_7, prime_19, prime_23, prime_112573, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1062 [(3, 4), (5, 1), (71, 1), (113, 1), (353, 1), (1109, 1)] ⟨prime_3, prime_5, prime_71, prime_113, prime_353, prime_1109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1063 [(2, 4), (5, 1), (13, 1), (41, 1), (53, 1), (564989, 1)] ⟨prime_2, prime_5, prime_13, prime_41, prime_53, prime_564989, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1064 [(5, 1), (11, 1), (13, 1), (97, 1), (1061, 1), (17417, 1)] ⟨prime_5, prime_11, prime_13, prime_97, prime_1061, prime_17417, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1065 [(2, 4), (3, 5), (59, 1), (61, 1), (89, 1), (1033, 1)] ⟨prime_2, prime_3, prime_59, prime_61, prime_89, prime_1033, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1066 [(5, 1), (17, 1), (29, 1), (461, 1), (1063, 1), (1069, 1)] ⟨prime_5, prime_17, prime_29, prime_461, prime_1063, prime_1069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1067 [(2, 5), (5, 1), (7, 1), (19, 1), (107, 1), (569249, 1)] ⟨prime_2, prime_5, prime_7, prime_19, prime_107, prime_569249, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1068 [(3, 5), (5, 1), (7, 1), (13, 1), (17, 1), (71, 1), (9749, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_17, prime_71, prime_9749, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1069 [(2, 6), (5, 1), (13, 1), (41, 1), (67, 1), (114277, 1)] ⟨prime_2, prime_5, prime_13, prime_41, prime_67, prime_114277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1070 [(11, 1), (29, 1), (37, 1), (61, 1), (97, 1), (137, 2)] ⟨prime_11, prime_29, prime_37, prime_61, prime_97, prime_137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1071 [(2, 4), (3, 4), (5, 2), (89, 1), (179, 1), (2549, 1)] ⟨prime_2, prime_3, prime_5, prime_89, prime_179, prime_2549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1072 [(5, 2), (43, 1), (1069, 1), (1149193, 1)] ⟨prime_5, prime_43, prime_1069, prime_1149193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1073 [(2, 4), (5, 1), (107, 1), (269, 1), (575669, 1)] ⟨prime_2, prime_5, prime_107, prime_269, prime_575669, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1074 [(3, 5), (5, 1), (7, 1), (17, 1), (359, 1), (25633, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_359, prime_25633, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1075 [(2, 6), (7, 2), (11, 1), (67, 1), (577817, 1)] ⟨prime_2, prime_7, prime_11, prime_67, prime_577817, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1076 [(5, 1), (13, 1), (17, 1), (29, 1), (37, 1), (53, 1), (83, 1), (257, 1)] ⟨prime_5, prime_13, prime_17, prime_29, prime_37, prime_53, prime_83, prime_257, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1077 [(2, 5), (3, 6), (5, 1), (13, 1), (179, 1), (4957, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_179, prime_4957, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1078 [(5, 2), (23, 1), (43, 1), (47, 1), (1162093, 1)] ⟨prime_5, prime_23, prime_43, prime_47, prime_1162093, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1079 [(2, 4), (5, 3), (269, 1), (541, 1), (4657, 1)] ⟨prime_2, prime_5, prime_269, prime_541, prime_4657, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1080 [(3, 4), (19, 2), (29, 1), (41, 1), (109, 1), (359, 1)] ⟨prime_3, prime_19, prime_29, prime_41, prime_109, prime_359, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1081 [(2, 4), (5, 1), (7, 2), (11, 1), (13, 1), (89, 1), (101, 1), (271, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_13, prime_89, prime_101, prime_271, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1082 [(5, 1), (7, 1), (13, 1), (31, 1), (83, 1), (577, 1), (2029, 1)] ⟨prime_5, prime_7, prime_13, prime_31, prime_83, prime_577, prime_2029, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1083 [(2, 5), (3, 6), (5, 1), (17, 1), (181, 1), (3833, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_181, prime_3833, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1084 [(5, 1), (23, 1), (47, 1), (1087, 1), (235013, 1)] ⟨prime_5, prime_23, prime_47, prime_1087, prime_235013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1085 [(2, 8), (17, 1), (113, 1), (541, 1), (5209, 1)] ⟨prime_2, prime_17, prime_113, prime_541, prime_5209, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1086 [(3, 5), (5, 1), (11, 2), (19, 2), (26209, 1)] ⟨prime_3, prime_5, prime_11, prime_19, prime_26209, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1087 [(2, 4), (5, 1), (73, 1), (109, 1), (271, 1), (8093, 1)] ⟨prime_2, prime_5, prime_73, prime_109, prime_271, prime_8093, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1088 [(5, 1), (7, 1), (31, 1), (1091, 1), (1183753, 1)] ⟨prime_5, prime_7, prime_31, prime_1091, prime_1183753, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block34 (h : ℕ) (hlo : 1089 ≤ h) (hhi : h ≤ 1120) : safe h := by
  interval_cases h
  · exact safe_of_check 1089 [(2, 4), (3, 4), (5, 1), (7, 1), (13, 1), (181, 1), (13177, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_181, prime_13177, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1090 [(13, 1), (1087, 1), (1093, 1), (91393, 1)] ⟨prime_13, prime_1087, prime_1093, prime_91393, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1091 [(2, 8), (5, 1), (17, 1), (37, 1), (547, 1), (3217, 1)] ⟨prime_2, prime_5, prime_17, prime_37, prime_547, prime_3217, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1092 [(3, 5), (5, 1), (11, 2), (37, 1), (73, 1), (3581, 1)] ⟨prime_3, prime_5, prime_11, prime_37, prime_73, prime_3581, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1093 [(2, 5), (5, 1), (17, 1), (41, 1), (109, 1), (137, 1), (857, 1)] ⟨prime_2, prime_5, prime_17, prime_41, prime_109, prime_137, prime_857, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1094 [(5, 1), (13, 1), (1091, 1), (1097, 1), (18413, 1)] ⟨prime_5, prime_13, prime_1091, prime_1097, prime_18413, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1095 [(2, 4), (3, 5), (7, 1), (13, 1), (29, 1), (61, 1), (2297, 1)] ⟨prime_2, prime_3, prime_7, prime_13, prime_29, prime_61, prime_2297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1096 [(5, 2), (7, 1), (157, 1), (1093, 1), (48049, 1)] ⟨prime_5, prime_7, prime_157, prime_1093, prime_48049, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1097 [(2, 4), (5, 2), (11, 1), (53, 1), (547, 1), (11353, 1)] ⟨prime_2, prime_5, prime_11, prime_53, prime_547, prime_11353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1098 [(3, 4), (5, 1), (73, 1), (97, 1), (367, 1), (1381, 1)] ⟨prime_3, prime_5, prime_73, prime_97, prime_367, prime_1381, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1099 [(2, 5), (5, 1), (19, 1), (29, 1), (137, 1), (269, 1), (449, 1)] ⟨prime_2, prime_5, prime_19, prime_29, prime_137, prime_269, prime_449, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1100 [(17, 1), (109, 1), (653, 1), (1097, 1), (1103, 1)] ⟨prime_17, prime_109, prime_653, prime_1097, prime_1103, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1101 [(2, 6), (3, 5), (5, 1), (23, 1), (61, 1), (13469, 1)] ⟨prime_2, prime_3, prime_5, prime_23, prime_61, prime_13469, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1102 [(5, 1), (7, 1), (13, 1), (17, 1), (157, 1), (1214413, 1)] ⟨prime_5, prime_7, prime_13, prime_17, prime_157, prime_1214413, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1103 [(2, 4), (5, 2), (7, 1), (11, 1), (13, 1), (73, 1), (79, 1), (641, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_13, prime_73, prime_79, prime_641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1104 [(3, 6), (5, 2), (41, 1), (367, 1), (5417, 1)] ⟨prime_3, prime_5, prime_41, prime_367, prime_5417, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1105 [(2, 4), (19, 1), (29, 1), (173, 1), (277, 1), (3529, 1)] ⟨prime_2, prime_19, prime_29, prime_173, prime_277, prime_3529, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1106 [(5, 1), (349, 1), (701, 1), (1103, 1), (1109, 1)] ⟨prime_5, prime_349, prime_701, prime_1103, prime_1109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1107 [(2, 6), (3, 4), (5, 1), (13, 1), (23, 1), (37, 1), (5237, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_23, prime_37, prime_5237, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1108 [(5, 1), (11, 1), (13, 1), (17, 1), (101, 1), (193, 1), (6361, 1)] ⟨prime_5, prime_11, prime_13, prime_17, prime_101, prime_193, prime_6361, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1109 [(2, 5), (5, 1), (7, 1), (29, 1), (79, 1), (139, 1), (4241, 1)] ⟨prime_2, prime_5, prime_7, prime_29, prime_79, prime_139, prime_4241, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1110 [(3, 6), (7, 1), (17, 1), (41, 1), (53, 1), (8053, 1)] ⟨prime_3, prime_7, prime_17, prime_41, prime_53, prime_8053, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1111 [(2, 4), (5, 1), (277, 1), (557, 1), (123433, 1)] ⟨prime_2, prime_5, prime_277, prime_557, prime_123433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1112 [(5, 1), (223, 1), (1109, 1), (1236553, 1)] ⟨prime_5, prime_223, prime_1109, prime_1236553, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1113 [(2, 4), (3, 5), (5, 1), (31, 1), (37, 1), (68821, 1)] ⟨prime_2, prime_3, prime_5, prime_31, prime_37, prime_68821, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1114 [(5, 1), (11, 1), (101, 1), (1117, 1), (248201, 1)] ⟨prime_5, prime_11, prime_101, prime_1117, prime_248201, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1115 [(2, 5), (13, 1), (43, 1), (139, 1), (621617, 1)] ⟨prime_2, prime_13, prime_43, prime_139, prime_621617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1116 [(3, 4), (5, 1), (7, 1), (13, 1), (53, 1), (373, 1), (2129, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_53, prime_373, prime_2129, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1117 [(2, 7), (5, 1), (7, 1), (17, 1), (557, 1), (36697, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_557, prime_36697, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1118 [(5, 1), (19, 1), (59, 1), (223, 1), (337, 1), (3709, 1)] ⟨prime_5, prime_19, prime_59, prime_223, prime_337, prime_3709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1119 [(2, 4), (3, 5), (5, 1), (11, 1), (17, 1), (31, 1), (13913, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_17, prime_31, prime_13913, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1120 [(13, 1), (1117, 1), (1123, 1), (96493, 1)] ⟨prime_13, prime_1117, prime_1123, prime_96493, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35 (h : ℕ) (hlo : 1121 ≤ h) (hhi : h ≤ 1152) : safe h := by
  interval_cases h
  · exact safe_of_check 1121 [(2, 4), (5, 2), (13, 1), (41, 1), (43, 1), (281, 1), (613, 1)] ⟨prime_2, prime_5, prime_13, prime_41, prime_43, prime_281, prime_613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1122 [(3, 5), (5, 3), (137, 1), (373, 1), (1021, 1)] ⟨prime_3, prime_5, prime_137, prime_373, prime_1021, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1123 [(2, 7), (5, 1), (7, 1), (389, 1), (563, 1), (1621, 1)] ⟨prime_2, prime_5, prime_7, prime_389, prime_563, prime_1621, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1124 [(5, 1), (7, 2), (19, 1), (23, 1), (29, 1), (59, 1), (8713, 1)] ⟨prime_5, prime_7, prime_19, prime_23, prime_29, prime_59, prime_8713, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1125 [(2, 5), (3, 4), (11, 1), (17, 1), (47, 1), (70313, 1)] ⟨prime_2, prime_3, prime_11, prime_17, prime_47, prime_70313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1126 [(5, 1), (61, 1), (1123, 1), (1129, 1), (4157, 1)] ⟨prime_5, prime_61, prime_1123, prime_1129, prime_4157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1127 [(2, 4), (5, 1), (17, 1), (113, 1), (281, 1), (37357, 1)] ⟨prime_2, prime_5, prime_17, prime_113, prime_281, prime_37357, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1128 [(3, 5), (5, 3), (13, 1), (29, 1), (37, 1), (3821, 1)] ⟨prime_3, prime_5, prime_13, prime_29, prime_37, prime_3821, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1129 [(2, 4), (5, 2), (13, 1), (37, 1), (53, 1), (283, 1), (563, 1)] ⟨prime_2, prime_5, prime_13, prime_37, prime_53, prime_283, prime_563, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1130 [(7, 2), (11, 1), (23, 1), (103, 1), (709, 1), (1801, 1)] ⟨prime_7, prime_11, prime_23, prime_103, prime_709, prime_1801, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1131 [(2, 5), (3, 7), (5, 1), (7, 1), (47, 1), (61, 1), (233, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_47, prime_61, prime_233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1132 [(5, 1), (227, 1), (1129, 1), (1281433, 1)] ⟨prime_5, prime_227, prime_1129, prime_1281433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1133 [(2, 6), (5, 1), (13, 1), (71, 1), (97, 1), (113, 1), (509, 1)] ⟨prime_2, prime_5, prime_13, prime_71, prime_97, prime_113, prime_509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1134 [(3, 4), (5, 1), (13, 1), (17, 1), (29, 1), (41, 2), (379, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_29, prime_41, prime_379, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1135 [(2, 4), (283, 1), (569, 1), (644117, 1)] ⟨prime_2, prime_283, prime_569, prime_644117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1136 [(5, 1), (11, 1), (17, 1), (67, 1), (103, 1), (258101, 1)] ⟨prime_5, prime_11, prime_17, prime_67, prime_103, prime_258101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1137 [(2, 4), (3, 7), (5, 1), (7, 1), (19, 1), (71821, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_19, prime_71821, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1138 [(5, 1), (7, 1), (29, 1), (163, 1), (227, 1), (44657, 1)] ⟨prime_5, prime_7, prime_29, prime_163, prime_227, prime_44657, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1139 [(2, 6), (5, 1), (71, 1), (571, 1), (129733, 1)] ⟨prime_2, prime_5, prime_71, prime_571, prime_129733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1140 [(3, 5), (127, 1), (197, 1), (379, 1), (733, 1)] ⟨prime_3, prime_127, prime_197, prime_379, prime_733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1141 [(2, 5), (5, 1), (11, 1), (13, 1), (101, 1), (569, 1), (1289, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_101, prime_569, prime_1289, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1142 [(5, 1), (13, 2), (17, 1), (67, 1), (229, 1), (7717, 1)] ⟨prime_5, prime_13, prime_17, prime_67, prime_229, prime_7717, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1143 [(2, 4), (3, 4), (5, 1), (19, 1), (181, 1), (191, 1), (401, 1)] ⟨prime_2, prime_3, prime_5, prime_19, prime_181, prime_191, prime_401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1144 [(5, 1), (7, 1), (17, 1), (31, 1), (37, 1), (89, 1), (163, 1), (173, 1)] ⟨prime_5, prime_7, prime_17, prime_31, prime_37, prime_89, prime_163, prime_173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1145 [(2, 4), (7, 1), (41, 1), (571, 1), (655517, 1)] ⟨prime_2, prime_7, prime_41, prime_571, prime_655517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1146 [(3, 5), (5, 2), (13, 1), (127, 1), (383, 1), (449, 1)] ⟨prime_3, prime_5, prime_13, prime_127, prime_383, prime_449, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1147 [(2, 5), (5, 2), (11, 1), (13, 1), (23, 1), (657809, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_23, prime_657809, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1148 [(5, 1), (229, 1), (1013, 1), (1151, 1), (1301, 1)] ⟨prime_5, prime_229, prime_1013, prime_1151, prime_1301, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1149 [(2, 9), (3, 5), (5, 1), (191, 1), (14669, 1)] ⟨prime_2, prime_3, prime_5, prime_191, prime_14669, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1150 [(31, 1), (37, 1), (53, 1), (1153, 1), (24953, 1)] ⟨prime_31, prime_37, prime_53, prime_1153, prime_24953, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1151 [(2, 4), (5, 1), (7, 1), (17, 1), (41, 1), (577, 1), (7793, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_41, prime_577, prime_7793, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1152 [(3, 4), (5, 1), (7, 1), (11, 1), (383, 1), (147457, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_383, prime_147457, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36 (h : ℕ) (hlo : 1153 ≤ h) (hhi : h ≤ 1184) : safe h := by
  interval_cases h
  · exact safe_of_check 1153 [(2, 4), (5, 2), (17, 2), (23, 1), (29, 1), (22921, 1)] ⟨prime_2, prime_5, prime_17, prime_23, prime_29, prime_22921, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1154 [(5, 2), (13, 1), (89, 1), (1151, 1), (53269, 1)] ⟨prime_5, prime_13, prime_89, prime_1151, prime_53269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1155 [(2, 9), (3, 5), (13, 1), (193, 1), (5701, 1)] ⟨prime_2, prime_3, prime_13, prime_193, prime_5701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1156 [(5, 1), (19, 1), (61, 1), (241, 1), (1109, 1), (1153, 1)] ⟨prime_5, prime_19, prime_61, prime_241, prime_1109, prime_1153, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1157 [(2, 5), (5, 1), (29, 1), (577, 1), (669329, 1)] ⟨prime_2, prime_5, prime_29, prime_577, prime_669329, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1158 [(3, 6), (5, 1), (7, 1), (11, 1), (43, 1), (148997, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_43, prime_148997, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1159 [(2, 4), (5, 1), (7, 1), (13, 1), (17, 2), (83, 1), (10333, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_17, prime_83, prime_10333, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1160 [(13, 1), (73, 1), (89, 1), (1163, 1), (18433, 1)] ⟨prime_13, prime_73, prime_89, prime_1163, prime_18433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1161 [(2, 4), (3, 4), (5, 1), (17, 1), (97, 1), (193, 1), (881, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_97, prime_193, prime_881, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1162 [(5, 1), (19, 1), (41, 1), (61, 1), (233, 1), (32933, 1)] ⟨prime_5, prime_19, prime_41, prime_61, prime_233, prime_32933, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1163 [(2, 5), (5, 1), (11, 1), (29, 1), (53, 1), (676289, 1)] ⟨prime_2, prime_5, prime_11, prime_29, prime_53, prime_676289, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1164 [(3, 6), (5, 1), (43, 1), (389, 1), (30109, 1)] ⟨prime_3, prime_5, prime_43, prime_389, prime_30109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1165 [(2, 6), (7, 1), (37, 1), (73, 1), (83, 1), (18341, 1)] ⟨prime_2, prime_7, prime_37, prime_73, prime_83, prime_18341, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1166 [(5, 1), (7, 1), (37, 1), (167, 1), (1163, 1), (7349, 1)] ⟨prime_5, prime_7, prime_37, prime_167, prime_1163, prime_7349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1167 [(2, 4), (3, 5), (5, 1), (13, 1), (29, 1), (97, 1), (2609, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_29, prime_97, prime_2609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1168 [(5, 1), (13, 1), (17, 1), (233, 1), (1171, 1), (6173, 1)] ⟨prime_5, prime_13, prime_17, prime_233, prime_1171, prime_6173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1169 [(2, 4), (5, 1), (11, 1), (53, 1), (293, 1), (136657, 1)] ⟨prime_2, prime_5, prime_11, prime_53, prime_293, prime_136657, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1170 [(3, 4), (17, 1), (23, 1), (89, 1), (389, 1), (1709, 1)] ⟨prime_3, prime_17, prime_23, prime_89, prime_389, prime_1709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1171 [(2, 6), (5, 4), (73, 1), (587, 1), (1097, 1)] ⟨prime_2, prime_5, prime_73, prime_587, prime_1097, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1172 [(5, 2), (7, 1), (13, 1), (47, 1), (157, 1), (167, 1), (673, 1)] ⟨prime_5, prime_7, prime_13, prime_47, prime_157, prime_167, prime_673, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1173 [(2, 5), (3, 5), (5, 1), (7, 2), (13, 1), (76441, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_76441, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1174 [(5, 1), (11, 1), (107, 1), (1171, 1), (275657, 1)] ⟨prime_5, prime_11, prime_107, prime_1171, prime_275657, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1175 [(2, 4), (19, 1), (31, 1), (41, 1), (113, 1), (149, 1), (293, 1)] ⟨prime_2, prime_19, prime_31, prime_41, prime_113, prime_149, prime_293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1176 [(3, 5), (5, 1), (17, 1), (23, 1), (73, 1), (131, 1), (421, 1)] ⟨prime_3, prime_5, prime_17, prime_23, prime_73, prime_131, prime_421, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1177 [(2, 4), (5, 1), (59, 1), (313, 1), (587, 1), (2213, 1)] ⟨prime_2, prime_5, prime_59, prime_313, prime_587, prime_2213, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1178 [(5, 2), (17, 1), (47, 1), (1181, 1), (81629, 1)] ⟨prime_5, prime_17, prime_47, prime_1181, prime_81629, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1179 [(2, 5), (3, 4), (5, 2), (7, 2), (197, 1), (3089, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_197, prime_3089, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1180 [(7, 1), (11, 1), (13, 2), (107, 1), (373, 1), (3733, 1)] ⟨prime_7, prime_11, prime_13, prime_107, prime_373, prime_3733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1181 [(2, 7), (5, 1), (13, 1), (19, 1), (31, 1), (37, 1), (10729, 1)] ⟨prime_2, prime_5, prime_13, prime_19, prime_31, prime_37, prime_10729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1182 [(3, 5), (5, 1), (29, 1), (53, 1), (79, 1), (101, 1), (131, 1)] ⟨prime_3, prime_5, prime_29, prime_53, prime_79, prime_101, prime_131, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1183 [(2, 4), (5, 1), (59, 1), (157, 1), (593, 1), (4457, 1)] ⟨prime_2, prime_5, prime_59, prime_157, prime_593, prime_4457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1184 [(5, 1), (1181, 1), (1187, 1), (280373, 1)] ⟨prime_5, prime_1181, prime_1187, prime_280373, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37 (h : ℕ) (hlo : 1185 ≤ h) (hhi : h ≤ 1216) : safe h := by
  interval_cases h
  · exact safe_of_check 1185 [(2, 4), (3, 6), (11, 1), (13, 1), (17, 1), (197, 1), (353, 1)] ⟨prime_2, prime_3, prime_11, prime_13, prime_17, prime_197, prime_353, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1186 [(5, 1), (7, 1), (13, 2), (29, 1), (41, 1), (281321, 1)] ⟨prime_5, prime_7, prime_13, prime_29, prime_41, prime_281321, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1187 [(2, 7), (5, 1), (7, 1), (17, 1), (37, 1), (61, 1), (11549, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_37, prime_61, prime_11549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1188 [(3, 4), (5, 1), (79, 1), (397, 1), (156817, 1)] ⟨prime_3, prime_5, prime_79, prime_397, prime_156817, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1189 [(2, 5), (5, 1), (109, 1), (149, 1), (593, 1), (1297, 1)] ⟨prime_2, prime_5, prime_109, prime_149, prime_593, prime_1297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1190 [(1187, 1), (1193, 1), (1416109, 1)] ⟨prime_1187, prime_1193, prime_1416109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1191 [(2, 4), (3, 6), (5, 1), (11, 1), (199, 1), (15761, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_199, prime_15761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1192 [(5, 1), (29, 1), (41, 1), (61, 1), (239, 1), (23293, 1)] ⟨prime_5, prime_29, prime_41, prime_61, prime_239, prime_23293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1193 [(2, 4), (5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (711629, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_17, prime_23, prime_711629, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1194 [(3, 5), (5, 1), (7, 1), (13, 1), (19, 1), (397, 1), (2437, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_19, prime_397, prime_2437, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1195 [(2, 5), (17, 1), (97, 1), (149, 1), (433, 1), (599, 1)] ⟨prime_2, prime_17, prime_97, prime_149, prime_433, prime_599, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1196 [(5, 2), (11, 1), (29, 1), (109, 1), (1193, 1), (1973, 1)] ⟨prime_5, prime_11, prime_29, prime_109, prime_1193, prime_1973, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1197 [(2, 6), (3, 4), (5, 2), (199, 1), (79601, 1)] ⟨prime_2, prime_3, prime_5, prime_199, prime_79601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1198 [(5, 1), (13, 1), (113, 1), (239, 1), (977, 1), (1201, 1)] ⟨prime_5, prime_13, prime_113, prime_239, prime_977, prime_1201, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1199 [(2, 4), (5, 1), (13, 1), (23, 1), (233, 1), (601, 1), (617, 1)] ⟨prime_2, prime_5, prime_13, prime_23, prime_233, prime_601, prime_617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1200 [(3, 5), (7, 1), (19, 1), (401, 1), (160001, 1)] ⟨prime_3, prime_7, prime_19, prime_401, prime_160001, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1201 [(2, 4), (5, 1), (7, 1), (43, 1), (599, 1), (144241, 1)] ⟨prime_2, prime_5, prime_7, prime_43, prime_599, prime_144241, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1202 [(5, 1), (11, 1), (17, 1), (37, 1), (109, 1), (241, 1), (2297, 1)] ⟨prime_5, prime_11, prime_17, prime_37, prime_109, prime_241, prime_2297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1203 [(2, 6), (3, 5), (5, 2), (37, 1), (41, 1), (53, 1), (67, 1)] ⟨prime_2, prime_3, prime_5, prime_37, prime_41, prime_53, prime_67, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1204 [(5, 3), (17, 1), (71, 1), (1201, 1), (11597, 1)] ⟨prime_5, prime_17, prime_71, prime_1201, prime_11597, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1205 [(2, 5), (151, 1), (277, 1), (601, 1), (2621, 1)] ⟨prime_2, prime_151, prime_277, prime_601, prime_2621, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1206 [(3, 4), (5, 1), (13, 1), (31, 1), (401, 1), (32321, 1)] ⟨prime_3, prime_5, prime_13, prime_31, prime_401, prime_32321, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1207 [(2, 4), (5, 1), (7, 1), (11, 2), (13, 1), (43, 1), (137, 1), (409, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_13, prime_43, prime_137, prime_409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1208 [(5, 1), (7, 1), (173, 1), (193, 1), (241, 1), (7561, 1)] ⟨prime_5, prime_7, prime_173, prime_193, prime_241, prime_7561, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1209 [(2, 4), (3, 5), (5, 1), (67, 1), (101, 1), (109, 1), (149, 1)] ⟨prime_2, prime_3, prime_5, prime_67, prime_101, prime_109, prime_149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1210 [(17, 1), (71, 1), (181, 1), (1213, 1), (8089, 1)] ⟨prime_17, prime_71, prime_181, prime_1213, prime_8089, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1211 [(2, 5), (5, 1), (13, 1), (29, 1), (151, 1), (389, 1), (607, 1)] ⟨prime_2, prime_5, prime_13, prime_29, prime_151, prime_389, prime_607, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1212 [(3, 8), (5, 1), (13, 1), (17, 1), (31, 1), (9601, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_31, prime_9601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1213 [(2, 8), (5, 1), (11, 2), (19, 1), (735689, 1)] ⟨prime_2, prime_5, prime_11, prime_19, prime_735689, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1214 [(5, 1), (7, 1), (173, 1), (1217, 1), (294761, 1)] ⟨prime_5, prime_7, prime_173, prime_1217, prime_294761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1215 [(2, 4), (3, 4), (7, 1), (29, 1), (101, 1), (82013, 1)] ⟨prime_2, prime_3, prime_7, prime_29, prime_101, prime_82013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1216 [(5, 1), (23, 1), (41, 1), (53, 1), (1213, 1), (7213, 1)] ⟨prime_5, prime_23, prime_41, prime_53, prime_1213, prime_7213, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38 (h : ℕ) (hlo : 1217 ≤ h) (hhi : h ≤ 1248) : safe h := by
  interval_cases h
  · exact safe_of_check 1217 [(2, 4), (5, 1), (61, 1), (607, 1), (740549, 1)] ⟨prime_2, prime_5, prime_61, prime_607, prime_740549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1218 [(3, 8), (5, 1), (11, 1), (37, 1), (164837, 1)] ⟨prime_3, prime_5, prime_11, prime_37, prime_164837, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1219 [(2, 8), (5, 1), (13, 1), (17, 1), (19, 1), (47, 1), (8741, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_19, prime_47, prime_8741, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1220 [(13, 1), (1217, 1), (1223, 1), (114493, 1)] ⟨prime_13, prime_1217, prime_1223, prime_114493, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1221 [(2, 5), (3, 5), (5, 2), (7, 1), (17, 1), (29, 1), (3313, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_17, prime_29, prime_3313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1222 [(5, 2), (7, 2), (23, 1), (53, 1), (1493293, 1)] ⟨prime_5, prime_7, prime_23, prime_53, prime_1493293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1223 [(2, 4), (5, 1), (61, 1), (613, 1), (747869, 1)] ⟨prime_2, prime_5, prime_61, prime_613, prime_747869, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1224 [(3, 4), (5, 1), (11, 1), (13, 2), (37, 1), (197, 1), (409, 1)] ⟨prime_3, prime_5, prime_11, prime_13, prime_37, prime_197, prime_409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1225 [(2, 4), (13, 1), (29, 1), (47, 1), (307, 1), (25873, 1)] ⟨prime_2, prime_13, prime_29, prime_47, prime_307, prime_25873, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1226 [(5, 1), (521, 1), (577, 1), (1223, 1), (1229, 1)] ⟨prime_5, prime_521, prime_577, prime_1223, prime_1229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1227 [(2, 5), (3, 5), (5, 1), (17, 1), (41, 1), (83641, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_41, prime_83641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1228 [(5, 2), (7, 2), (1231, 1), (1507993, 1)] ⟨prime_5, prime_7, prime_1231, prime_1507993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1229 [(2, 6), (5, 2), (7, 1), (11, 1), (17, 1), (613, 1), (1777, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_17, prime_613, prime_1777, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1230 [(3, 5), (97, 1), (137, 1), (409, 1), (1733, 1)] ⟨prime_3, prime_97, prime_137, prime_409, prime_1733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1231 [(2, 4), (5, 1), (307, 1), (617, 1), (151537, 1)] ⟨prime_2, prime_5, prime_307, prime_617, prime_151537, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1232 [(5, 1), (13, 1), (19, 1), (941, 1), (1229, 1), (1613, 1)] ⟨prime_5, prime_13, prime_19, prime_941, prime_1229, prime_1613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1233 [(2, 4), (3, 4), (5, 1), (13, 1), (41, 1), (73, 1), (89, 1), (103, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_41, prime_73, prime_89, prime_103, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1234 [(5, 1), (1231, 1), (1237, 1), (304553, 1)] ⟨prime_5, prime_1231, prime_1237, prime_304553, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1235 [(2, 6), (7, 1), (11, 1), (53, 1), (619, 1), (14389, 1)] ⟨prime_2, prime_7, prime_11, prime_53, prime_619, prime_14389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1236 [(3, 5), (5, 1), (7, 1), (17, 1), (59, 1), (137, 1), (1997, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_59, prime_137, prime_1997, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1237 [(2, 5), (5, 1), (13, 1), (31, 1), (229, 1), (257, 1), (617, 1)] ⟨prime_2, prime_5, prime_13, prime_31, prime_229, prime_257, prime_617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1238 [(5, 1), (13, 1), (17, 1), (19, 1), (73, 1), (541, 1), (2833, 1)] ⟨prime_5, prime_13, prime_17, prime_19, prime_73, prime_541, prime_2833, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1239 [(2, 4), (3, 6), (5, 1), (23, 1), (37, 1), (103, 1), (461, 1)] ⟨prime_2, prime_3, prime_5, prime_23, prime_37, prime_103, prime_461, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1240 [(11, 1), (29, 1), (37, 1), (113, 1), (1237, 1), (1433, 1)] ⟨prime_11, prime_29, prime_37, prime_113, prime_1237, prime_1433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1241 [(2, 4), (5, 1), (311, 1), (337, 1), (457, 1), (619, 1)] ⟨prime_2, prime_5, prime_311, prime_337, prime_457, prime_619, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1242 [(3, 4), (5, 1), (7, 1), (59, 1), (83, 1), (101, 1), (1697, 1)] ⟨prime_3, prime_5, prime_7, prime_59, prime_83, prime_101, prime_1697, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1243 [(2, 5), (5, 1), (7, 1), (31, 1), (89, 1), (317, 1), (2437, 1)] ⟨prime_2, prime_5, prime_7, prime_31, prime_89, prime_317, prime_2437, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1244 [(5, 1), (17, 1), (29, 1), (41, 1), (43, 1), (73, 1), (7549, 1)] ⟨prime_5, prime_17, prime_29, prime_41, prime_43, prime_73, prime_7549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1245 [(2, 7), (3, 6), (13, 1), (23, 1), (86113, 1)] ⟨prime_2, prime_3, prime_13, prime_23, prime_86113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1246 [(5, 2), (11, 1), (13, 1), (17, 1), (113, 1), (281, 1), (1249, 1)] ⟨prime_5, prime_11, prime_13, prime_17, prime_113, prime_281, prime_1249, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1247 [(2, 4), (5, 4), (311, 1), (409, 1), (1901, 1)] ⟨prime_2, prime_5, prime_311, prime_409, prime_1901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1248 [(3, 5), (5, 1), (61, 1), (83, 1), (139, 1), (2837, 1)] ⟨prime_3, prime_5, prime_61, prime_83, prime_139, prime_2837, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block39 (h : ℕ) (hlo : 1249 ≤ h) (hhi : h ≤ 1280) : safe h := by
  interval_cases h
  · exact safe_of_check 1249 [(2, 4), (5, 1), (7, 1), (73, 1), (89, 1), (313, 1), (2137, 1)] ⟨prime_2, prime_5, prime_7, prime_73, prime_89, prime_313, prime_2137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1250 [(7, 1), (13, 1), (29, 1), (43, 1), (179, 1), (120193, 1)] ⟨prime_7, prime_13, prime_29, prime_43, prime_179, prime_120193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1251 [(2, 7), (3, 4), (5, 1), (11, 1), (13, 1), (19, 1), (17389, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_13, prime_19, prime_17389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1252 [(5, 1), (251, 1), (1249, 1), (1567513, 1)] ⟨prime_5, prime_251, prime_1249, prime_1567513, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1253 [(2, 5), (5, 4), (17, 1), (61, 1), (157, 1), (757, 1)] ⟨prime_2, prime_5, prime_17, prime_61, prime_157, prime_757, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1254 [(3, 5), (5, 2), (29, 1), (139, 1), (241, 1), (419, 1)] ⟨prime_3, prime_5, prime_29, prime_139, prime_241, prime_419, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1255 [(2, 4), (17, 1), (37, 1), (313, 1), (787517, 1)] ⟨prime_2, prime_17, prime_37, prime_313, prime_787517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1256 [(5, 1), (7, 1), (53, 1), (179, 1), (1259, 1), (5953, 1)] ⟨prime_5, prime_7, prime_53, prime_179, prime_1259, prime_5953, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1257 [(2, 4), (3, 5), (5, 1), (7, 1), (11, 1), (19, 1), (41, 1), (2141, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_19, prime_41, prime_2141, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1258 [(5, 1), (13, 1), (97, 1), (251, 1), (1582573, 1)] ⟨prime_5, prime_13, prime_97, prime_251, prime_1582573, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1259 [(2, 5), (5, 1), (13, 1), (89, 1), (137, 1), (157, 1), (631, 1)] ⟨prime_2, prime_5, prime_13, prime_89, prime_137, prime_157, prime_631, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1260 [(3, 4), (419, 1), (421, 1), (176401, 1)] ⟨prime_3, prime_419, prime_421, prime_176401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1261 [(2, 6), (5, 1), (17, 1), (37, 1), (79, 1), (159013, 1)] ⟨prime_2, prime_5, prime_17, prime_37, prime_79, prime_159013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1262 [(5, 1), (11, 1), (23, 1), (1259, 1), (1592653, 1)] ⟨prime_5, prime_11, prime_23, prime_1259, prime_1592653, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1263 [(2, 4), (3, 5), (5, 1), (7, 1), (13, 1), (17, 1), (211, 1), (401, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_17, prime_211, prime_401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1264 [(5, 1), (7, 1), (13, 1), (97, 1), (181, 1), (319541, 1)] ⟨prime_5, prime_7, prime_13, prime_97, prime_181, prime_319541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1265 [(2, 4), (317, 1), (631, 1), (800117, 1)] ⟨prime_2, prime_317, prime_631, prime_800117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1266 [(3, 6), (5, 1), (47, 1), (421, 1), (35617, 1)] ⟨prime_3, prime_5, prime_47, prime_421, prime_35617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1267 [(2, 6), (5, 1), (79, 1), (127, 1), (802649, 1)] ⟨prime_2, prime_5, prime_79, prime_127, prime_802649, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1268 [(5, 1), (11, 1), (23, 1), (31, 1), (41, 1), (1607833, 1)] ⟨prime_5, prime_11, prime_23, prime_31, prime_41, prime_1607833, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1269 [(2, 5), (3, 4), (5, 1), (29, 1), (53, 1), (211, 1), (617, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_53, prime_211, prime_617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1270 [(7, 1), (17, 2), (19, 1), (67, 1), (181, 1), (5581, 1)] ⟨prime_7, prime_17, prime_19, prime_67, prime_181, prime_5581, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1271 [(2, 4), (5, 2), (7, 2), (13, 1), (317, 1), (32309, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_317, prime_32309, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1272 [(3, 6), (5, 2), (13, 1), (17, 1), (47, 1), (13829, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_47, prime_13829, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1273 [(2, 4), (5, 1), (11, 1), (29, 1), (127, 1), (810269, 1)] ⟨prime_2, prime_5, prime_11, prime_29, prime_127, prime_810269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1274 [(5, 1), (31, 1), (41, 1), (1277, 1), (324617, 1)] ⟨prime_5, prime_31, prime_41, prime_1277, prime_324617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1275 [(2, 5), (3, 5), (53, 1), (71, 1), (90313, 1)] ⟨prime_2, prime_3, prime_53, prime_71, prime_90313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1276 [(5, 1), (13, 1), (19, 1), (37, 1), (67, 1), (677, 1), (1279, 1)] ⟨prime_5, prime_13, prime_19, prime_37, prime_67, prime_677, prime_1279, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1277 [(2, 10), (5, 1), (7, 2), (13, 1), (37, 1), (22037, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_37, prime_22037, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1278 [(3, 4), (5, 2), (7, 1), (17, 1), (61, 1), (173, 1), (1049, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_61, prime_173, prime_1049, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1279 [(2, 4), (5, 2), (11, 1), (29, 1), (641, 1), (32717, 1)] ⟨prime_2, prime_5, prime_11, prime_29, prime_641, prime_32717, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1280 [(17, 1), (1277, 1), (1283, 1), (96377, 1)] ⟨prime_17, prime_1277, prime_1283, prime_96377, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block40 (h : ℕ) (hlo : 1281 ≤ h) (hhi : h ≤ 1312) : safe h := by
  interval_cases h
  · exact safe_of_check 1281 [(2, 4), (3, 5), (5, 1), (71, 1), (107, 1), (18233, 1)] ⟨prime_2, prime_3, prime_5, prime_71, prime_107, prime_18233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1282 [(5, 1), (229, 1), (257, 1), (1279, 1), (7177, 1)] ⟨prime_5, prime_229, prime_257, prime_1279, prime_7177, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1283 [(2, 10), (5, 1), (29, 1), (101, 1), (281, 1), (643, 1)] ⟨prime_2, prime_5, prime_29, prime_101, prime_281, prime_643, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1284 [(3, 5), (5, 1), (7, 1), (11, 1), (13, 1), (61, 1), (36637, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_13, prime_61, prime_36637, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1285 [(2, 5), (7, 1), (13, 1), (23, 1), (41, 1), (641, 1), (1549, 1)] ⟨prime_2, prime_7, prime_13, prime_23, prime_41, prime_641, prime_1549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1286 [(5, 1), (353, 1), (937, 1), (1283, 1), (1289, 1)] ⟨prime_5, prime_353, prime_937, prime_1283, prime_1289, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1287 [(2, 4), (3, 4), (5, 1), (17, 1), (43, 1), (107, 1), (5413, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_43, prime_107, prime_5413, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1288 [(5, 1), (53, 1), (113, 1), (257, 1), (277, 1), (1291, 1)] ⟨prime_5, prime_53, prime_113, prime_257, prime_277, prime_1291, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1289 [(2, 4), (5, 1), (13, 1), (17, 1), (19, 1), (643, 1), (12781, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_19, prime_643, prime_12781, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1290 [(3, 5), (11, 1), (13, 1), (431, 1), (184901, 1)] ⟨prime_3, prime_11, prime_13, prime_431, prime_184901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1291 [(2, 5), (5, 1), (7, 1), (23, 1), (647, 1), (166669, 1)] ⟨prime_2, prime_5, prime_7, prime_23, prime_647, prime_166669, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1292 [(5, 1), (7, 1), (37, 1), (97, 1), (1289, 1), (17209, 1)] ⟨prime_5, prime_7, prime_37, prime_97, prime_1289, prime_17209, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1293 [(2, 6), (3, 7), (5, 1), (43, 1), (293, 1), (317, 1)] ⟨prime_2, prime_3, prime_5, prime_43, prime_293, prime_317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1294 [(5, 1), (1291, 1), (1297, 1), (334889, 1)] ⟨prime_5, prime_1291, prime_1297, prime_334889, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1295 [(2, 4), (11, 1), (17, 1), (19, 1), (59, 1), (838517, 1)] ⟨prime_2, prime_11, prime_17, prime_19, prime_59, prime_838517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1296 [(3, 4), (5, 3), (431, 1), (433, 1), (1493, 1)] ⟨prime_3, prime_5, prime_431, prime_433, prime_1493, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1297 [(2, 4), (5, 2), (13, 1), (17, 1), (647, 1), (49477, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_647, prime_49477, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1298 [(5, 1), (7, 1), (13, 1), (29, 1), (37, 1), (41, 1), (109, 1), (1301, 1)] ⟨prime_5, prime_7, prime_13, prime_29, prime_37, prime_41, prime_109, prime_1301, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1299 [(2, 6), (3, 7), (5, 1), (7, 1), (31, 1), (18749, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_31, prime_18749, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1300 [(1297, 1), (1303, 1), (1690009, 1)] ⟨prime_1297, prime_1303, prime_1690009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1301 [(2, 5), (5, 1), (11, 1), (59, 1), (163, 1), (193, 1), (877, 1)] ⟨prime_2, prime_5, prime_11, prime_59, prime_163, prime_193, prime_877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1302 [(3, 5), (5, 1), (13, 1), (29, 1), (433, 1), (14489, 1)] ⟨prime_3, prime_5, prime_13, prime_29, prime_433, prime_14489, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1303 [(2, 4), (5, 2), (13, 1), (653, 1), (848909, 1)] ⟨prime_2, prime_5, prime_13, prime_653, prime_848909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1304 [(5, 2), (17, 1), (1301, 1), (1307, 1), (4001, 1)] ⟨prime_5, prime_17, prime_1301, prime_1307, prime_4001, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1305 [(2, 4), (3, 4), (7, 1), (31, 1), (109, 1), (94613, 1)] ⟨prime_2, prime_3, prime_7, prime_31, prime_109, prime_94613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1306 [(5, 1), (7, 1), (11, 1), (17, 1), (73, 1), (1303, 1), (4673, 1)] ⟨prime_5, prime_7, prime_11, prime_17, prime_73, prime_1303, prime_4673, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1307 [(2, 5), (5, 1), (131, 1), (163, 1), (854129, 1)] ⟨prime_2, prime_5, prime_131, prime_163, prime_854129, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1308 [(3, 5), (5, 1), (19, 1), (23, 1), (29, 1), (190097, 1)] ⟨prime_3, prime_5, prime_19, prime_23, prime_29, prime_190097, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1309 [(2, 7), (5, 1), (41, 1), (53, 2), (61, 1), (653, 1)] ⟨prime_2, prime_5, prime_41, prime_53, prime_61, prime_653, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1310 [(13, 1), (101, 1), (1307, 1), (1716109, 1)] ⟨prime_13, prime_101, prime_1307, prime_1716109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1311 [(2, 4), (3, 5), (5, 1), (13, 2), (73, 1), (109, 1), (113, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_73, prime_109, prime_113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1312 [(5, 1), (7, 1), (11, 1), (17, 1), (29, 1), (263, 1), (59357, 1)] ⟨prime_5, prime_7, prime_11, prime_17, prime_29, prime_263, prime_59357, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block41 (h : ℕ) (hlo : 1313 ≤ h) (hhi : h ≤ 1344) : safe h := by
  interval_cases h
  · exact safe_of_check 1313 [(2, 4), (5, 1), (7, 1), (37, 1), (47, 1), (131, 1), (23297, 1)] ⟨prime_2, prime_5, prime_7, prime_37, prime_47, prime_131, prime_23297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1314 [(3, 4), (5, 1), (17, 1), (19, 1), (23, 1), (37, 1), (61, 1), (439, 1)] ⟨prime_3, prime_5, prime_17, prime_19, prime_23, prime_37, prime_61, prime_439, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1315 [(2, 7), (13, 1), (41, 1), (659, 1), (66509, 1)] ⟨prime_2, prime_13, prime_41, prime_659, prime_66509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1316 [(5, 1), (13, 1), (101, 1), (1319, 1), (346373, 1)] ⟨prime_5, prime_13, prime_101, prime_1319, prime_346373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1317 [(2, 5), (3, 5), (5, 1), (11, 1), (73, 1), (173, 1), (557, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_73, prime_173, prime_557, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1318 [(5, 1), (109, 1), (263, 1), (1321, 1), (15937, 1)] ⟨prime_5, prime_109, prime_263, prime_1321, prime_15937, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1319 [(2, 4), (5, 1), (7, 1), (47, 1), (661, 1), (173977, 1)] ⟨prime_2, prime_5, prime_7, prime_47, prime_661, prime_173977, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1320 [(3, 6), (7, 2), (439, 1), (193601, 1)] ⟨prime_3, prime_7, prime_439, prime_193601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1321 [(2, 4), (5, 2), (17, 1), (331, 1), (659, 1), (2053, 1)] ⟨prime_2, prime_5, prime_17, prime_331, prime_659, prime_2053, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1322 [(5, 2), (53, 1), (73, 1), (89, 1), (269, 1), (1319, 1)] ⟨prime_5, prime_53, prime_73, prime_89, prime_269, prime_1319, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1323 [(2, 5), (3, 4), (5, 1), (11, 1), (13, 1), (17, 1), (97241, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_13, prime_17, prime_97241, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1324 [(5, 1), (13, 1), (149, 1), (181, 1), (1321, 1), (1327, 1)] ⟨prime_5, prime_13, prime_149, prime_181, prime_1321, prime_1327, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1325 [(2, 6), (83, 1), (661, 1), (877817, 1)] ⟨prime_2, prime_83, prime_661, prime_877817, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1326 [(3, 6), (5, 1), (7, 2), (41, 1), (443, 1), (953, 1)] ⟨prime_3, prime_5, prime_7, prime_41, prime_443, prime_953, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1327 [(2, 4), (5, 1), (7, 1), (19, 1), (29, 1), (97, 1), (313, 1), (331, 1)] ⟨prime_2, prime_5, prime_7, prime_19, prime_29, prime_97, prime_313, prime_331, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1328 [(5, 2), (11, 3), (13, 1), (53, 1), (135661, 1)] ⟨prime_5, prime_11, prime_13, prime_53, prime_135661, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1329 [(2, 4), (3, 5), (5, 4), (13, 1), (17, 1), (37, 1), (157, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_17, prime_37, prime_157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1330 [(31, 1), (43, 1), (877, 1), (1327, 1), (2017, 1)] ⟨prime_31, prime_43, prime_877, prime_1327, prime_2017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1331 [(2, 6), (5, 1), (17, 2), (23, 1), (29, 1), (83, 1), (613, 1)] ⟨prime_2, prime_5, prime_17, prime_23, prime_29, prime_83, prime_613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1332 [(3, 4), (5, 1), (89, 1), (443, 1), (197137, 1)] ⟨prime_3, prime_5, prime_89, prime_443, prime_197137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1333 [(2, 5), (5, 1), (7, 1), (19, 1), (167, 1), (257, 1), (3457, 1)] ⟨prime_2, prime_5, prime_7, prime_19, prime_167, prime_257, prime_3457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1334 [(5, 1), (7, 1), (11, 3), (191, 1), (355913, 1)] ⟨prime_5, prime_7, prime_11, prime_191, prime_355913, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1335 [(2, 4), (3, 5), (37, 1), (223, 1), (99013, 1)] ⟨prime_2, prime_3, prime_37, prime_223, prime_99013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1336 [(5, 1), (13, 1), (31, 1), (43, 1), (103, 1), (356981, 1)] ⟨prime_5, prime_13, prime_31, prime_43, prime_103, prime_356981, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1337 [(2, 4), (5, 1), (13, 1), (23, 1), (29, 1), (67, 1), (197, 1), (349, 1)] ⟨prime_2, prime_5, prime_13, prime_23, prime_29, prime_67, prime_197, prime_349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1338 [(3, 5), (5, 1), (17, 1), (89, 1), (149, 1), (11701, 1)] ⟨prime_3, prime_5, prime_17, prime_89, prime_149, prime_11701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1339 [(2, 5), (5, 1), (11, 1), (41, 1), (61, 1), (167, 1), (4373, 1)] ⟨prime_2, prime_5, prime_11, prime_41, prime_61, prime_167, prime_4373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1340 [(7, 1), (17, 1), (79, 1), (157, 1), (191, 1), (11437, 1)] ⟨prime_7, prime_17, prime_79, prime_157, prime_191, prime_11437, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1341 [(2, 8), (3, 4), (5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (223, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_29, prime_53, prime_223, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1342 [(5, 1), (13, 1), (103, 1), (269, 1), (1800973, 1)] ⟨prime_5, prime_13, prime_103, prime_269, prime_1800973, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1343 [(2, 4), (5, 1), (67, 1), (101, 1), (673, 1), (8929, 1)] ⟨prime_2, prime_5, prime_67, prime_101, prime_673, prime_8929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1344 [(3, 5), (5, 1), (137, 1), (149, 1), (293, 1), (449, 1)] ⟨prime_3, prime_5, prime_137, prime_149, prime_293, prime_449, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block42 (h : ℕ) (hlo : 1345 ≤ h) (hhi : h ≤ 1376) : safe h := by
  interval_cases h
  · exact safe_of_check 1345 [(2, 4), (11, 1), (61, 1), (337, 1), (904517, 1)] ⟨prime_2, prime_11, prime_61, prime_337, prime_904517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1346 [(5, 2), (17, 1), (19, 1), (71, 1), (79, 1), (72469, 1)] ⟨prime_5, prime_17, prime_19, prime_71, prime_79, prime_72469, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1347 [(2, 8), (3, 6), (5, 2), (7, 1), (100801, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_100801, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1348 [(5, 1), (7, 1), (17, 1), (89, 1), (193, 1), (269, 1), (1201, 1)] ⟨prime_5, prime_7, prime_17, prime_89, prime_193, prime_269, prime_1201, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1349 [(2, 5), (5, 1), (13, 2), (673, 1), (181981, 1)] ⟨prime_2, prime_5, prime_13, prime_673, prime_181981, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1350 [(3, 4), (11, 1), (13, 1), (37, 1), (41, 1), (421, 1), (449, 1)] ⟨prime_3, prime_11, prime_13, prime_37, prime_41, prime_421, prime_449, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1351 [(2, 4), (5, 1), (37, 1), (337, 1), (677, 1), (4933, 1)] ⟨prime_2, prime_5, prime_37, prime_337, prime_677, prime_4933, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1352 [(5, 1), (19, 1), (71, 1), (271, 1), (769, 1), (2377, 1)] ⟨prime_5, prime_19, prime_71, prime_271, prime_769, prime_2377, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1353 [(2, 4), (3, 6), (5, 2), (113, 1), (101701, 1)] ⟨prime_2, prime_3, prime_5, prime_113, prime_101701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1354 [(5, 2), (7, 1), (13, 1), (23, 1), (59, 1), (193, 1), (5641, 1)] ⟨prime_5, prime_7, prime_13, prime_23, prime_59, prime_193, prime_5641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1355 [(2, 5), (7, 1), (13, 2), (17, 1), (97, 1), (54001, 1)] ⟨prime_2, prime_7, prime_13, prime_17, prime_97, prime_54001, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1356 [(3, 5), (5, 1), (11, 1), (29, 1), (41, 1), (151, 1), (1409, 1)] ⟨prime_3, prime_5, prime_11, prime_29, prime_41, prime_151, prime_1409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1357 [(2, 6), (5, 1), (17, 1), (677, 1), (920729, 1)] ⟨prime_2, prime_5, prime_17, prime_677, prime_920729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1358 [(5, 1), (149, 1), (271, 1), (1361, 1), (12377, 1)] ⟨prime_5, prime_149, prime_271, prime_1361, prime_12377, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1359 [(2, 4), (3, 4), (5, 1), (113, 1), (227, 1), (20521, 1)] ⟨prime_2, prime_3, prime_5, prime_113, prime_227, prime_20521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1360 [(23, 1), (29, 1), (47, 1), (59, 1), (1849609, 1)] ⟨prime_23, prime_29, prime_47, prime_59, prime_1849609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1361 [(2, 4), (5, 1), (7, 1), (11, 1), (31, 1), (97, 1), (185233, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_31, prime_97, prime_185233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1362 [(3, 5), (5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (3889, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_53, prime_151, prime_3889, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1363 [(2, 6), (5, 1), (13, 1), (17, 1), (683, 1), (71453, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_683, prime_71453, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1364 [(5, 1), (233, 1), (1361, 1), (1367, 1), (1597, 1)] ⟨prime_5, prime_233, prime_1361, prime_1367, prime_1597, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1365 [(2, 5), (3, 5), (17, 1), (19, 1), (227, 1), (6089, 1)] ⟨prime_2, prime_3, prime_17, prime_19, prime_227, prime_6089, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1366 [(5, 1), (29, 1), (37, 2), (47, 1), (373193, 1)] ⟨prime_5, prime_29, prime_37, prime_47, prime_373193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1367 [(2, 4), (5, 1), (11, 1), (13, 1), (31, 1), (41, 1), (137, 1), (1753, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_31, prime_41, prime_137, prime_1753, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1368 [(3, 4), (5, 1), (7, 1), (13, 1), (269, 1), (457, 1), (773, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_269, prime_457, prime_773, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1369 [(2, 4), (5, 1), (7, 3), (683, 1), (187417, 1)] ⟨prime_2, prime_5, prime_7, prime_683, prime_187417, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1370 [(29, 1), (61, 1), (1061, 1), (1367, 1), (1373, 1)] ⟨prime_29, prime_61, prime_1061, prime_1367, prime_1373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1371 [(2, 5), (3, 5), (5, 2), (19, 1), (229, 1), (4177, 1)] ⟨prime_2, prime_3, prime_5, prime_19, prime_229, prime_4177, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1372 [(5, 3), (11, 1), (17, 1), (37, 2), (110729, 1)] ⟨prime_5, prime_11, prime_17, prime_37, prime_110729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1373 [(2, 7), (5, 1), (43, 1), (137, 1), (942569, 1)] ⟨prime_2, prime_5, prime_43, prime_137, prime_942569, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1374 [(3, 7), (5, 1), (17, 1), (457, 1), (41953, 1)] ⟨prime_3, prime_5, prime_17, prime_457, prime_41953, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1375 [(2, 4), (7, 3), (13, 1), (53, 1), (61, 1), (15497, 1)] ⟨prime_2, prime_7, prime_13, prime_53, prime_61, prime_15497, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1376 [(5, 1), (7, 1), (13, 1), (197, 1), (1373, 1), (29129, 1)] ⟨prime_5, prime_7, prime_13, prime_197, prime_1373, prime_29129, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block43 (h : ℕ) (hlo : 1377 ≤ h) (hhi : h ≤ 1408) : safe h := by
  interval_cases h
  · exact safe_of_check 1377 [(2, 4), (3, 4), (5, 1), (23, 1), (229, 1), (105341, 1)] ⟨prime_2, prime_3, prime_5, prime_23, prime_229, prime_105341, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1378 [(5, 3), (11, 1), (1381, 1), (1898893, 1)] ⟨prime_5, prime_11, prime_1381, prime_1898893, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1379 [(2, 7), (5, 2), (43, 1), (73, 1), (521, 1), (691, 1)] ⟨prime_2, prime_5, prime_43, prime_73, prime_521, prime_691, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1380 [(3, 7), (13, 1), (17, 1), (41, 1), (397, 1), (461, 1)] ⟨prime_3, prime_13, prime_17, prime_41, prime_397, prime_461, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1381 [(2, 5), (5, 1), (13, 1), (53, 1), (173, 1), (190717, 1)] ⟨prime_2, prime_5, prime_13, prime_53, prime_173, prime_190717, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1382 [(5, 1), (7, 1), (17, 1), (197, 1), (277, 1), (112349, 1)] ⟨prime_5, prime_7, prime_17, prime_197, prime_277, prime_112349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1383 [(2, 4), (3, 5), (5, 1), (7, 1), (11, 1), (23, 1), (106261, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_23, prime_106261, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1384 [(5, 1), (19, 1), (73, 1), (101, 1), (1381, 1), (3793, 1)] ⟨prime_5, prime_19, prime_73, prime_101, prime_1381, prime_3793, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1385 [(2, 4), (29, 1), (347, 1), (691, 1), (33073, 1)] ⟨prime_2, prime_29, prime_347, prime_691, prime_33073, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1386 [(3, 4), (5, 1), (461, 1), (463, 1), (42689, 1)] ⟨prime_3, prime_5, prime_461, prime_463, prime_42689, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1387 [(2, 5), (5, 1), (37, 1), (139, 1), (173, 1), (25997, 1)] ⟨prime_2, prime_5, prime_37, prime_139, prime_173, prime_25997, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1388 [(5, 1), (13, 1), (37, 1), (107, 1), (277, 1), (52069, 1)] ⟨prime_5, prime_13, prime_37, prime_107, prime_277, prime_52069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1389 [(2, 6), (3, 5), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (29, 1), (97, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_13, prime_17, prime_29, prime_97, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1390 [(7, 1), (19, 1), (73, 1), (199, 1), (1932109, 1)] ⟨prime_7, prime_19, prime_73, prime_199, prime_1932109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1391 [(2, 4), (5, 1), (17, 1), (41, 1), (181, 1), (347, 1), (1069, 1)] ⟨prime_2, prime_5, prime_17, prime_41, prime_181, prime_347, prime_1069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1392 [(3, 5), (5, 1), (31, 1), (463, 1), (215297, 1)] ⟨prime_3, prime_5, prime_31, prime_463, prime_215297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1393 [(2, 4), (5, 1), (13, 2), (139, 1), (349, 1), (5741, 1)] ⟨prime_2, prime_5, prime_13, prime_139, prime_349, prime_5741, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1394 [(5, 1), (11, 1), (13, 1), (53, 1), (107, 1), (127, 1), (7333, 1)] ⟨prime_5, prime_11, prime_13, prime_53, prime_107, prime_127, prime_7333, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1395 [(2, 6), (3, 4), (29, 1), (73, 1), (233, 1), (1481, 1)] ⟨prime_2, prime_3, prime_29, prime_73, prime_233, prime_1481, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1396 [(5, 2), (7, 1), (137, 1), (199, 1), (569, 1), (1399, 1)] ⟨prime_5, prime_7, prime_137, prime_199, prime_569, prime_1399, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1397 [(2, 5), (5, 2), (7, 1), (17, 1), (41, 1), (241, 1), (4049, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_41, prime_241, prime_4049, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1398 [(3, 5), (5, 1), (31, 1), (467, 1), (217157, 1)] ⟨prime_3, prime_5, prime_31, prime_467, prime_217157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1399 [(2, 4), (5, 1), (17, 1), (29, 1), (349, 1), (397, 1), (701, 1)] ⟨prime_2, prime_5, prime_17, prime_29, prime_349, prime_397, prime_701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1400 [(11, 1), (23, 1), (61, 1), (127, 1), (1960009, 1)] ⟨prime_11, prime_23, prime_61, prime_127, prime_1960009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1401 [(2, 4), (3, 6), (5, 1), (13, 1), (113, 1), (193, 1), (233, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_113, prime_193, prime_233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1402 [(5, 1), (13, 1), (281, 1), (1399, 1), (151201, 1)] ⟨prime_5, prime_13, prime_281, prime_1399, prime_151201, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1403 [(2, 5), (5, 2), (7, 1), (19, 1), (37, 1), (433, 1), (2273, 1)] ⟨prime_2, prime_5, prime_7, prime_19, prime_37, prime_433, prime_2273, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1404 [(3, 4), (5, 2), (7, 1), (67, 1), (467, 1), (8761, 1)] ⟨prime_3, prime_5, prime_7, prime_67, prime_467, prime_8761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1405 [(2, 9), (11, 1), (701, 1), (761, 1), (1297, 1)] ⟨prime_2, prime_11, prime_701, prime_761, prime_1297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1406 [(5, 1), (13, 1), (17, 1), (23, 1), (61, 1), (1409, 1), (1789, 1)] ⟨prime_5, prime_13, prime_17, prime_23, prime_61, prime_1409, prime_1789, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1407 [(2, 4), (3, 6), (5, 1), (13, 1), (47, 1), (109, 1), (1009, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_47, prime_109, prime_1009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1408 [(5, 1), (17, 1), (41, 1), (83, 1), (281, 1), (48353, 1)] ⟨prime_5, prime_17, prime_41, prime_83, prime_281, prime_48353, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block44 (h : ℕ) (hlo : 1409 ≤ h) (hhi : h ≤ 1440) : safe h := by
  interval_cases h
  · exact safe_of_check 1409 [(2, 4), (5, 1), (19, 1), (37, 1), (353, 1), (198529, 1)] ⟨prime_2, prime_5, prime_19, prime_37, prime_353, prime_198529, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1410 [(3, 5), (7, 1), (67, 1), (157, 1), (220901, 1)] ⟨prime_3, prime_7, prime_67, prime_157, prime_220901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1411 [(2, 9), (5, 1), (7, 1), (11, 1), (89, 1), (101, 1), (2237, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_89, prime_101, prime_2237, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1412 [(5, 1), (283, 1), (509, 1), (1409, 1), (3917, 1)] ⟨prime_5, prime_283, prime_509, prime_1409, prime_3917, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1413 [(2, 5), (3, 4), (5, 1), (47, 1), (59, 1), (110921, 1)] ⟨prime_2, prime_3, prime_5, prime_47, prime_59, prime_110921, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1414 [(5, 1), (13, 1), (17, 1), (29, 1), (83, 1), (109, 1), (13789, 1)] ⟨prime_5, prime_13, prime_17, prime_29, prime_83, prime_109, prime_13789, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1415 [(2, 4), (13, 1), (53, 1), (353, 1), (709, 1), (1453, 1)] ⟨prime_2, prime_13, prime_53, prime_353, prime_709, prime_1453, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1416 [(3, 5), (5, 1), (11, 1), (17, 1), (43, 1), (157, 1), (2621, 1)] ⟨prime_3, prime_5, prime_11, prime_17, prime_43, prime_157, prime_2621, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1417 [(2, 4), (5, 1), (7, 1), (71, 1), (101, 1), (593, 1), (1693, 1)] ⟨prime_2, prime_5, prime_7, prime_71, prime_101, prime_593, prime_1693, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1418 [(5, 1), (7, 2), (29, 1), (283, 1), (2010733, 1)] ⟨prime_5, prime_7, prime_29, prime_283, prime_2010733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1419 [(2, 5), (3, 5), (5, 1), (13, 1), (59, 1), (79, 1), (1721, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_59, prime_79, prime_1721, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1420 [(13, 1), (109, 1), (1423, 1), (2016409, 1)] ⟨prime_13, prime_109, prime_1423, prime_2016409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1421 [(2, 6), (5, 3), (41, 1), (89, 1), (197, 1), (709, 1)] ⟨prime_2, prime_5, prime_41, prime_89, prime_197, prime_709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1422 [(3, 4), (5, 2), (11, 1), (19, 1), (43, 1), (224677, 1)] ⟨prime_3, prime_5, prime_11, prime_19, prime_43, prime_224677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1423 [(2, 4), (5, 1), (17, 1), (23, 1), (31, 1), (71, 1), (59557, 1)] ⟨prime_2, prime_5, prime_17, prime_23, prime_31, prime_71, prime_59557, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1424 [(5, 1), (7, 2), (29, 1), (37, 1), (97, 1), (113, 1), (1427, 1)] ⟨prime_5, prime_7, prime_29, prime_37, prime_97, prime_113, prime_1427, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1425 [(2, 4), (3, 5), (7, 1), (17, 1), (37, 1), (79, 1), (3049, 1)] ⟨prime_2, prime_3, prime_7, prime_17, prime_37, prime_79, prime_3049, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1426 [(5, 1), (1423, 1), (1429, 1), (406697, 1)] ⟨prime_5, prime_1423, prime_1429, prime_406697, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1427 [(2, 6), (5, 1), (11, 1), (13, 1), (89, 1), (109, 1), (9341, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_89, prime_109, prime_9341, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1428 [(3, 6), (5, 2), (13, 1), (19, 1), (29, 1), (53, 1), (601, 1)] ⟨prime_3, prime_5, prime_13, prime_19, prime_29, prime_53, prime_601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1429 [(2, 5), (5, 2), (23, 1), (31, 1), (179, 1), (40841, 1)] ⟨prime_2, prime_5, prime_23, prime_31, prime_179, prime_40841, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1430 [(1427, 1), (1433, 1), (2044909, 1)] ⟨prime_1427, prime_1433, prime_2044909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1431 [(2, 4), (3, 4), (5, 1), (7, 1), (17, 1), (61, 1), (239, 1), (373, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_17, prime_61, prime_239, prime_373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1432 [(5, 1), (7, 1), (13, 1), (41, 1), (233, 1), (677, 1), (1429, 1)] ⟨prime_5, prime_7, prime_13, prime_41, prime_233, prime_677, prime_1429, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1433 [(2, 4), (5, 1), (11, 1), (13, 1), (17, 1), (359, 1), (60397, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_17, prime_359, prime_60397, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1434 [(3, 6), (5, 1), (53, 1), (479, 1), (45697, 1)] ⟨prime_3, prime_5, prime_53, prime_479, prime_45697, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1435 [(2, 5), (179, 1), (719, 1), (1029617, 1)] ⟨prime_2, prime_179, prime_719, prime_1029617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1436 [(5, 1), (61, 1), (1433, 1), (1439, 1), (6761, 1)] ⟨prime_5, prime_61, prime_1433, prime_1439, prime_6761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1437 [(2, 7), (3, 5), (5, 1), (89, 1), (239, 1), (1289, 1)] ⟨prime_2, prime_3, prime_5, prime_89, prime_239, prime_1289, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1438 [(5, 1), (7, 1), (11, 1), (41, 1), (131, 1), (2067853, 1)] ⟨prime_5, prime_7, prime_11, prime_41, prime_131, prime_2067853, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1439 [(2, 4), (5, 1), (7, 1), (103, 1), (359, 1), (207073, 1)] ⟨prime_2, prime_5, prime_7, prime_103, prime_359, prime_207073, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1440 [(3, 4), (13, 1), (17, 1), (37, 1), (479, 1), (13553, 1)] ⟨prime_3, prime_13, prime_17, prime_37, prime_479, prime_13553, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block45 (h : ℕ) (hlo : 1441 ≤ h) (hhi : h ≤ 1472) : safe h := by
  interval_cases h
  · exact safe_of_check 1441 [(2, 4), (5, 1), (13, 1), (19, 2), (719, 1), (15973, 1)] ⟨prime_2, prime_5, prime_13, prime_19, prime_719, prime_15973, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1442 [(5, 1), (17, 2), (797, 1), (1439, 1), (2609, 1)] ⟨prime_5, prime_17, prime_797, prime_1439, prime_2609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1443 [(2, 7), (3, 5), (5, 1), (29, 1), (241, 1), (3989, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_241, prime_3989, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1444 [(5, 1), (11, 1), (101, 1), (131, 1), (1447, 1), (4129, 1)] ⟨prime_5, prime_11, prime_101, prime_131, prime_1447, prime_4129, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1445 [(2, 5), (7, 1), (13, 1), (103, 1), (181, 1), (80309, 1)] ⟨prime_2, prime_7, prime_13, prime_103, prime_181, prime_80309, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1446 [(3, 5), (5, 2), (7, 1), (13, 1), (23, 1), (37, 1), (9293, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_23, prime_37, prime_9293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1447 [(2, 4), (5, 2), (19, 2), (29, 1), (53, 1), (19753, 1)] ⟨prime_2, prime_5, prime_19, prime_29, prime_53, prime_19753, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1448 [(5, 1), (17, 2), (1451, 1), (2096713, 1)] ⟨prime_5, prime_17, prime_1451, prime_2096713, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1449 [(2, 4), (3, 4), (5, 1), (11, 2), (41, 1), (241, 1), (569, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_41, prime_241, prime_569, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1450 [(17, 1), (1447, 1), (1453, 1), (123677, 1)] ⟨prime_17, prime_1447, prime_1453, prime_123677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1451 [(2, 5), (5, 1), (173, 1), (181, 1), (727, 1), (1217, 1)] ⟨prime_2, prime_5, prime_173, prime_181, prime_727, prime_1217, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1452 [(3, 5), (5, 1), (7, 1), (23, 1), (73, 1), (97, 1), (3209, 1)] ⟨prime_3, prime_5, prime_7, prime_23, prime_73, prime_97, prime_3209, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1453 [(2, 6), (5, 2), (7, 1), (13, 1), (29, 1), (1055609, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_29, prime_1055609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1454 [(5, 3), (13, 1), (31, 1), (47, 1), (1301, 1), (1451, 1)] ⟨prime_5, prime_13, prime_31, prime_47, prime_1301, prime_1451, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1455 [(2, 4), (3, 9), (11, 2), (337, 1), (349, 1)] ⟨prime_2, prime_3, prime_11, prime_337, prime_349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1456 [(5, 1), (1453, 1), (1459, 1), (423989, 1)] ⟨prime_5, prime_1453, prime_1459, prime_423989, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1457 [(2, 4), (5, 1), (17, 1), (29, 1), (73, 1), (727, 1), (2153, 1)] ⟨prime_2, prime_5, prime_17, prime_29, prime_73, prime_727, prime_2153, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1458 [(3, 4), (5, 1), (13, 1), (97, 1), (487, 1), (18169, 1)] ⟨prime_3, prime_5, prime_13, prime_97, prime_487, prime_18169, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1459 [(2, 6), (5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (212869, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_17, prime_43, prime_212869, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1460 [(7, 1), (11, 1), (19, 1), (31, 1), (47, 1), (2131609, 1)] ⟨prime_7, prime_11, prime_19, prime_31, prime_47, prime_2131609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1461 [(2, 5), (3, 9), (5, 1), (37, 1), (61, 1), (641, 1)] ⟨prime_2, prime_3, prime_5, prime_37, prime_61, prime_641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1462 [(5, 1), (37, 1), (41, 1), (293, 1), (1409, 1), (1459, 1)] ⟨prime_5, prime_37, prime_41, prime_293, prime_1409, prime_1459, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1463 [(2, 4), (5, 1), (73, 1), (733, 1), (1070189, 1)] ⟨prime_2, prime_5, prime_73, prime_733, prime_1070189, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1464 [(3, 5), (5, 1), (163, 1), (487, 1), (47629, 1)] ⟨prime_3, prime_5, prime_163, prime_487, prime_47629, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1465 [(2, 4), (17, 1), (43, 1), (367, 1), (1073117, 1)] ⟨prime_2, prime_17, prime_43, prime_367, prime_1073117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1466 [(5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (113, 1), (229, 1), (1877, 1)] ⟨prime_5, prime_7, prime_11, prime_13, prime_19, prime_113, prime_229, prime_1877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1467 [(2, 5), (3, 4), (5, 1), (7, 2), (13, 1), (17, 1), (61, 1), (541, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_17, prime_61, prime_541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1468 [(5, 1), (53, 1), (73, 1), (293, 1), (557, 1), (1471, 1)] ⟨prime_5, prime_53, prime_73, prime_293, prime_557, prime_1471, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1469 [(2, 8), (5, 1), (23, 1), (733, 1), (215797, 1)] ⟨prime_2, prime_5, prime_23, prime_733, prime_215797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1470 [(3, 5), (163, 1), (491, 1), (240101, 1)] ⟨prime_3, prime_163, prime_491, prime_240101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1471 [(2, 4), (5, 2), (11, 1), (13, 1), (67, 1), (367, 1), (3329, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_67, prime_367, prime_3329, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1472 [(5, 2), (13, 1), (29, 1), (59, 1), (113, 1), (74717, 1)] ⟨prime_5, prime_13, prime_29, prime_59, prime_113, prime_74717, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block46 (h : ℕ) (hlo : 1473 ≤ h) (hhi : h ≤ 1504) : safe h := by
  interval_cases h
  · exact safe_of_check 1473 [(2, 4), (3, 5), (5, 1), (7, 2), (41, 1), (149, 1), (809, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_41, prime_149, prime_809, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1474 [(5, 1), (7, 1), (17, 1), (211, 1), (1471, 1), (25561, 1)] ⟨prime_5, prime_7, prime_17, prime_211, prime_1471, prime_25561, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1475 [(2, 8), (23, 1), (739, 1), (1087817, 1)] ⟨prime_2, prime_23, prime_739, prime_1087817, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1476 [(3, 4), (5, 1), (17, 1), (29, 1), (491, 1), (48413, 1)] ⟨prime_3, prime_5, prime_17, prime_29, prime_491, prime_48413, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1477 [(2, 5), (5, 1), (11, 1), (37, 1), (67, 1), (1090769, 1)] ⟨prime_2, prime_5, prime_11, prime_37, prime_67, prime_1090769, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1478 [(5, 2), (59, 1), (857, 1), (1481, 1), (2549, 1)] ⟨prime_5, prime_59, prime_857, prime_1481, prime_2549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1479 [(2, 4), (3, 5), (5, 2), (13, 1), (19, 1), (41, 1), (4861, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_19, prime_41, prime_4861, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1480 [(7, 1), (13, 3), (211, 1), (997, 1), (1483, 1)] ⟨prime_7, prime_13, prime_211, prime_997, prime_1483, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1481 [(2, 4), (5, 1), (7, 1), (53, 1), (137, 1), (739, 1), (1601, 1)] ⟨prime_2, prime_5, prime_7, prime_53, prime_137, prime_739, prime_1601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1482 [(3, 6), (5, 1), (11, 1), (17, 1), (29, 1), (277, 1), (881, 1)] ⟨prime_3, prime_5, prime_11, prime_17, prime_29, prime_277, prime_881, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1483 [(2, 5), (5, 1), (37, 1), (743, 1), (1099649, 1)] ⟨prime_2, prime_5, prime_37, prime_743, prime_1099649, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1484 [(5, 1), (13, 1), (17, 1), (1481, 1), (1487, 1), (1993, 1)] ⟨prime_5, prime_13, prime_17, prime_1481, prime_1487, prime_1993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1485 [(2, 6), (3, 4), (13, 1), (19, 1), (31, 1), (101, 1), (1213, 1)] ⟨prime_2, prime_3, prime_13, prime_19, prime_31, prime_101, prime_1213, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1486 [(5, 1), (29, 1), (97, 1), (157, 1), (1483, 1), (1489, 1)] ⟨prime_5, prime_29, prime_97, prime_157, prime_1483, prime_1489, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1487 [(2, 4), (5, 1), (7, 1), (53, 1), (149, 1), (1105589, 1)] ⟨prime_2, prime_5, prime_7, prime_53, prime_149, prime_1105589, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1488 [(3, 6), (5, 1), (7, 1), (11, 1), (71, 1), (246017, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_71, prime_246017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1489 [(2, 4), (5, 1), (373, 1), (743, 1), (221713, 1)] ⟨prime_2, prime_5, prime_373, prime_743, prime_221713, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1490 [(41, 1), (173, 1), (313, 1), (1487, 1), (1493, 1)] ⟨prime_41, prime_173, prime_313, prime_1487, prime_1493, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1491 [(2, 6), (3, 5), (5, 1), (17, 1), (31, 1), (83, 1), (1453, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_31, prime_83, prime_1453, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1492 [(5, 1), (13, 1), (23, 1), (61, 1), (1489, 1), (36493, 1)] ⟨prime_5, prime_13, prime_23, prime_61, prime_1489, prime_36493, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1493 [(2, 5), (5, 1), (11, 1), (13, 1), (17, 1), (149, 1), (85733, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_17, prime_149, prime_85733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1494 [(3, 4), (5, 1), (7, 1), (71, 1), (193, 1), (257, 1), (499, 1)] ⟨prime_3, prime_5, prime_7, prime_71, prime_193, prime_257, prime_499, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1495 [(2, 4), (7, 1), (107, 1), (241, 1), (373, 1), (4637, 1)] ⟨prime_2, prime_7, prime_107, prime_241, prime_373, prime_4637, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1496 [(5, 2), (1493, 1), (1499, 1), (89521, 1)] ⟨prime_5, prime_1493, prime_1499, prime_89521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1497 [(2, 4), (3, 5), (5, 3), (13, 1), (61, 1), (83, 1), (157, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_61, prime_83, prime_157, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1498 [(5, 1), (13, 1), (19, 1), (23, 1), (37, 1), (79, 1), (60649, 1)] ⟨prime_5, prime_13, prime_19, prime_23, prime_37, prime_79, prime_60649, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1499 [(2, 5), (5, 1), (11, 1), (17, 1), (37, 1), (751, 1), (6073, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_37, prime_751, prime_6073, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1500 [(3, 5), (53, 2), (89, 1), (167, 1), (499, 1)] ⟨prime_3, prime_53, prime_89, prime_167, prime_499, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1501 [(2, 7), (5, 1), (7, 1), (17, 1), (29, 1), (47, 1), (107, 1), (457, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_29, prime_47, prime_107, prime_457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1502 [(5, 1), (7, 1), (43, 1), (1499, 1), (2256013, 1)] ⟨prime_5, prime_7, prime_43, prime_1499, prime_2256013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1503 [(2, 4), (3, 4), (5, 3), (41, 1), (251, 1), (3061, 1)] ⟨prime_2, prime_3, prime_5, prime_41, prime_251, prime_3061, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1504 [(5, 2), (11, 1), (19, 1), (79, 1), (137, 1), (90481, 1)] ⟨prime_5, prime_11, prime_19, prime_79, prime_137, prime_90481, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block47 (h : ℕ) (hlo : 1505 ≤ h) (hhi : h ≤ 1536) : safe h := by
  interval_cases h
  · exact safe_of_check 1505 [(2, 4), (13, 1), (29, 1), (181, 1), (751, 1), (6257, 1)] ⟨prime_2, prime_13, prime_29, prime_181, prime_751, prime_6257, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1506 [(3, 5), (5, 1), (13, 1), (167, 1), (503, 1), (3877, 1)] ⟨prime_3, prime_5, prime_13, prime_167, prime_503, prime_3877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1507 [(2, 7), (5, 1), (47, 1), (149, 1), (151, 1), (7621, 1)] ⟨prime_2, prime_5, prime_47, prime_149, prime_151, prime_7621, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1508 [(5, 1), (7, 1), (17, 1), (43, 1), (1511, 1), (133769, 1)] ⟨prime_5, prime_7, prime_17, prime_43, prime_1511, prime_133769, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1509 [(2, 5), (3, 6), (5, 1), (7, 1), (251, 1), (25301, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_251, prime_25301, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1510 [(11, 1), (13, 1), (17, 1), (89, 1), (137, 1), (175393, 1)] ⟨prime_11, prime_13, prime_17, prime_89, prime_137, prime_175393, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1511 [(2, 4), (5, 1), (13, 1), (29, 1), (229, 1), (757, 1), (997, 1)] ⟨prime_2, prime_5, prime_13, prime_29, prime_229, prime_757, prime_997, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1512 [(3, 4), (5, 1), (101, 1), (389, 1), (503, 1), (653, 1)] ⟨prime_3, prime_5, prime_101, prime_389, prime_503, prime_653, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1513 [(2, 4), (5, 1), (151, 1), (379, 1), (1144589, 1)] ⟨prime_2, prime_5, prime_151, prime_379, prime_1144589, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1514 [(5, 1), (37, 1), (41, 1), (113, 1), (1511, 1), (4057, 1)] ⟨prime_5, prime_37, prime_41, prime_113, prime_1511, prime_4057, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1515 [(2, 5), (3, 6), (7, 1), (11, 1), (23, 1), (29, 1), (4397, 1)] ⟨prime_2, prime_3, prime_7, prime_11, prime_23, prime_29, prime_4397, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1516 [(5, 1), (7, 2), (17, 1), (31, 1), (89, 1), (109, 1), (4217, 1)] ⟨prime_5, prime_7, prime_17, prime_31, prime_89, prime_109, prime_4217, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1517 [(2, 6), (5, 1), (19, 1), (757, 1), (1150649, 1)] ⟨prime_2, prime_5, prime_19, prime_757, prime_1150649, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1518 [(3, 5), (5, 1), (13, 2), (17, 1), (101, 1), (15061, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_101, prime_15061, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1519 [(2, 4), (5, 1), (13, 1), (379, 1), (761, 1), (17749, 1)] ⟨prime_2, prime_5, prime_13, prime_379, prime_761, prime_17749, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1520 [(37, 1), (41, 1), (673, 1), (1523, 1), (3433, 1)] ⟨prime_37, prime_41, prime_673, prime_1523, prime_3433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1521 [(2, 4), (3, 4), (5, 2), (11, 1), (23, 1), (53, 1), (97, 1), (127, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_23, prime_53, prime_97, prime_127, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1522 [(5, 2), (7, 2), (31, 1), (61, 1), (2316493, 1)] ⟨prime_5, prime_7, prime_31, prime_61, prime_2316493, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1523 [(2, 6), (5, 1), (7, 1), (13, 1), (19, 1), (109, 1), (89213, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_19, prime_109, prime_89213, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1524 [(3, 5), (5, 1), (13, 2), (509, 1), (51613, 1)] ⟨prime_3, prime_5, prime_13, prime_509, prime_51613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1525 [(2, 5), (17, 1), (73, 1), (191, 1), (761, 1), (937, 1)] ⟨prime_2, prime_17, prime_73, prime_191, prime_761, prime_937, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1526 [(5, 1), (11, 1), (89, 1), (139, 1), (1523, 1), (5233, 1)] ⟨prime_5, prime_11, prime_89, prime_139, prime_1523, prime_5233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1527 [(2, 4), (3, 5), (5, 1), (17, 1), (127, 1), (281, 1), (461, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_127, prime_281, prime_461, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1528 [(5, 2), (61, 1), (1531, 1), (2334793, 1)] ⟨prime_5, prime_61, prime_1531, prime_2334793, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1529 [(2, 4), (5, 2), (7, 1), (109, 1), (383, 1), (46757, 1)] ⟨prime_2, prime_5, prime_7, prime_109, prime_383, prime_46757, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1530 [(3, 4), (7, 1), (29, 1), (73, 1), (509, 1), (8969, 1)] ⟨prime_3, prime_7, prime_29, prime_73, prime_509, prime_8969, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1531 [(2, 5), (5, 1), (13, 1), (41, 1), (59, 1), (191, 1), (5717, 1)] ⟨prime_2, prime_5, prime_13, prime_41, prime_59, prime_191, prime_5717, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1532 [(5, 1), (11, 1), (13, 1), (139, 1), (307, 1), (180541, 1)] ⟨prime_5, prime_11, prime_13, prime_139, prime_307, prime_180541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1533 [(2, 11), (3, 5), (5, 1), (17, 1), (137, 1), (953, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_137, prime_953, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1534 [(5, 1), (29, 1), (53, 1), (197, 1), (1531, 1), (2389, 1)] ⟨prime_5, prime_29, prime_53, prime_197, prime_1531, prime_2389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1535 [(2, 4), (17, 1), (37, 1), (383, 1), (769, 1), (1873, 1)] ⟨prime_2, prime_17, prime_37, prime_383, prime_769, prime_1873, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1536 [(3, 7), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_19, prime_37, prime_73, prime_109, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block48 (h : ℕ) (hlo : 1537 ≤ h) (hhi : h ≤ 1568) : safe h := by
  interval_cases h
  · exact safe_of_check 1537 [(2, 4), (5, 1), (7, 1), (11, 1), (13, 1), (59, 1), (113, 1), (10453, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_13, prime_59, prime_113, prime_10453, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1538 [(5, 1), (23, 1), (67, 1), (307, 1), (353, 1), (6701, 1)] ⟨prime_5, prime_23, prime_67, prime_307, prime_353, prime_6701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1539 [(2, 11), (3, 4), (5, 1), (257, 1), (26317, 1)] ⟨prime_2, prime_3, prime_5, prime_257, prime_26317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1540 [(29, 1), (53, 1), (1543, 1), (2371609, 1)] ⟨prime_29, prime_53, prime_1543, prime_2371609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1541 [(2, 5), (5, 1), (73, 1), (193, 1), (769, 1), (3253, 1)] ⟨prime_2, prime_5, prime_73, prime_193, prime_769, prime_3253, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1542 [(3, 7), (5, 1), (17, 1), (19, 1), (103, 1), (15541, 1)] ⟨prime_3, prime_5, prime_17, prime_19, prime_103, prime_15541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1543 [(2, 4), (5, 1), (7, 1), (11, 1), (773, 1), (1190429, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_773, prime_1190429, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1544 [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (29, 1), (41, 1), (67, 1), (401, 1)] ⟨prime_5, prime_7, prime_13, prime_17, prime_23, prime_29, prime_41, prime_67, prime_401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1545 [(2, 4), (3, 5), (13, 1), (43, 1), (101, 2), (257, 1)] ⟨prime_2, prime_3, prime_13, prime_43, prime_101, prime_257, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1546 [(5, 3), (1543, 1), (1549, 1), (19121, 1)] ⟨prime_5, prime_1543, prime_1549, prime_19121, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1547 [(2, 5), (5, 2), (31, 1), (193, 1), (1196609, 1)] ⟨prime_2, prime_5, prime_31, prime_193, prime_1196609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1548 [(3, 4), (5, 1), (11, 1), (47, 1), (103, 1), (449, 1), (593, 1)] ⟨prime_3, prime_5, prime_11, prime_47, prime_103, prime_449, prime_593, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1549 [(2, 6), (5, 1), (13, 1), (97, 1), (773, 1), (18457, 1)] ⟨prime_2, prime_5, prime_13, prime_97, prime_773, prime_18457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1550 [(7, 1), (13, 1), (17, 1), (1553, 1), (2402509, 1)] ⟨prime_7, prime_13, prime_17, prime_1553, prime_2402509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1551 [(2, 4), (3, 5), (5, 1), (7, 1), (37, 1), (43, 1), (26729, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_37, prime_43, prime_26729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1552 [(5, 1), (17, 1), (311, 1), (1549, 1), (141689, 1)] ⟨prime_5, prime_17, prime_311, prime_1549, prime_141689, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1553 [(2, 4), (5, 2), (31, 1), (53, 1), (61, 1), (373, 1), (389, 1)] ⟨prime_2, prime_5, prime_31, prime_53, prime_61, prime_373, prime_389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1554 [(3, 5), (5, 2), (11, 1), (47, 1), (173, 1), (10733, 1)] ⟨prime_3, prime_5, prime_11, prime_47, prime_173, prime_10733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1555 [(2, 6), (19, 1), (41, 1), (97, 1), (1209017, 1)] ⟨prime_2, prime_19, prime_41, prime_97, prime_1209017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1556 [(5, 1), (1553, 1), (1559, 1), (484229, 1)] ⟨prime_5, prime_1553, prime_1559, prime_484229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1557 [(2, 5), (3, 4), (5, 1), (7, 1), (13, 1), (37, 1), (134681, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_37, prime_134681, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1558 [(5, 1), (7, 1), (13, 1), (61, 1), (223, 1), (311, 1), (3061, 1)] ⟨prime_5, prime_7, prime_13, prime_61, prime_223, prime_311, prime_3061, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1559 [(2, 4), (5, 1), (11, 1), (17, 2), (29, 2), (71, 1), (389, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_29, prime_71, prime_389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1560 [(3, 5), (173, 1), (317, 1), (521, 1), (853, 1)] ⟨prime_3, prime_173, prime_317, prime_521, prime_853, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1561 [(2, 4), (5, 1), (17, 1), (19, 1), (23, 1), (41, 1), (243673, 1)] ⟨prime_2, prime_5, prime_17, prime_19, prime_23, prime_41, prime_243673, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1562 [(5, 1), (13, 2), (313, 1), (1559, 1), (14437, 1)] ⟨prime_5, prime_13, prime_313, prime_1559, prime_14437, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1563 [(2, 5), (3, 6), (5, 1), (13, 1), (29, 1), (135721, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_29, prime_135721, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1564 [(5, 1), (7, 1), (223, 1), (281, 1), (1567, 1), (1741, 1)] ⟨prime_5, prime_7, prime_223, prime_281, prime_1567, prime_1741, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1565 [(2, 7), (7, 2), (11, 1), (71, 1), (277, 1), (4421, 1)] ⟨prime_2, prime_7, prime_11, prime_71, prime_277, prime_4421, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1566 [(3, 4), (5, 1), (521, 1), (523, 1), (54497, 1)] ⟨prime_3, prime_5, prime_521, prime_523, prime_54497, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1567 [(2, 4), (5, 1), (17, 1), (23, 1), (157, 1), (829, 1), (1481, 1)] ⟨prime_2, prime_5, prime_17, prime_23, prime_157, prime_829, prime_1481, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1568 [(5, 1), (313, 1), (1571, 1), (2458633, 1)] ⟨prime_5, prime_313, prime_1571, prime_2458633, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49 (h : ℕ) (hlo : 1569 ≤ h) (hhi : h ≤ 1600) : safe h := by
  interval_cases h
  · exact safe_of_check 1569 [(2, 4), (3, 6), (5, 1), (17, 1), (29, 1), (131, 1), (1609, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_29, prime_131, prime_1609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1570 [(11, 2), (13, 1), (1567, 1), (2464909, 1)] ⟨prime_11, prime_13, prime_1567, prime_2464909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1571 [(2, 7), (5, 2), (7, 2), (13, 1), (787, 1), (3797, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_787, prime_3797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1572 [(3, 5), (5, 2), (7, 1), (37, 1), (41, 1), (181, 1), (523, 1)] ⟨prime_3, prime_5, prime_7, prime_37, prime_41, prime_181, prime_523, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1573 [(2, 5), (5, 1), (29, 1), (37, 1), (157, 1), (197, 1), (1153, 1)] ⟨prime_2, prime_5, prime_29, prime_37, prime_157, prime_197, prime_1153, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1574 [(5, 1), (19, 1), (53, 1), (83, 1), (1571, 1), (9349, 1)] ⟨prime_5, prime_19, prime_53, prime_83, prime_1571, prime_9349, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1575 [(2, 4), (3, 4), (13, 1), (131, 1), (263, 1), (10601, 1)] ⟨prime_2, prime_3, prime_13, prime_131, prime_263, prime_10601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1576 [(5, 1), (11, 2), (13, 1), (17, 1), (1579, 1), (29221, 1)] ⟨prime_5, prime_11, prime_13, prime_17, prime_1579, prime_29221, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1577 [(2, 4), (5, 1), (79, 1), (601, 1), (787, 1), (2069, 1)] ⟨prime_2, prime_5, prime_79, prime_601, prime_787, prime_2069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1578 [(3, 5), (5, 2), (7, 1), (17, 1), (31, 1), (337, 1), (821, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_31, prime_337, prime_821, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1579 [(2, 5), (5, 3), (7, 1), (113, 1), (197, 1), (9973, 1)] ⟨prime_2, prime_5, prime_7, prime_113, prime_197, prime_9973, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1580 [(19, 1), (83, 1), (1583, 1), (2496409, 1)] ⟨prime_19, prime_83, prime_1583, prime_2496409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1581 [(2, 6), (3, 5), (5, 1), (11, 1), (263, 1), (27773, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_263, prime_27773, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1582 [(5, 1), (317, 1), (1579, 1), (2502733, 1)] ⟨prime_5, prime_317, prime_1579, prime_2502733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1583 [(2, 4), (5, 1), (13, 1), (61, 1), (79, 1), (97, 1), (12917, 1)] ⟨prime_2, prime_5, prime_13, prime_61, prime_79, prime_97, prime_12917, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1584 [(3, 4), (5, 1), (13, 1), (17, 1), (23, 2), (31, 1), (4289, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_23, prime_31, prime_4289, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1585 [(2, 4), (7, 1), (41, 1), (113, 1), (397, 1), (30637, 1)] ⟨prime_2, prime_7, prime_41, prime_113, prime_397, prime_30637, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1586 [(5, 1), (7, 1), (17, 1), (101, 1), (227, 1), (293, 1), (1583, 1)] ⟨prime_5, prime_7, prime_17, prime_101, prime_227, prime_293, prime_1583, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1587 [(2, 6), (3, 5), (5, 1), (11, 1), (53, 1), (139921, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_53, prime_139921, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1588 [(5, 1), (13, 1), (29, 1), (37, 1), (43, 1), (317, 1), (6689, 1)] ⟨prime_5, prime_13, prime_29, prime_37, prime_43, prime_317, prime_6689, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1589 [(2, 5), (5, 1), (13, 1), (61, 1), (89, 1), (199, 1), (2837, 1)] ⟨prime_2, prime_5, prime_13, prime_61, prime_89, prime_199, prime_2837, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1590 [(3, 6), (23, 2), (59, 1), (257, 1), (1093, 1)] ⟨prime_3, prime_23, prime_59, prime_257, prime_1093, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1591 [(2, 4), (5, 1), (269, 1), (397, 1), (797, 1), (941, 1)] ⟨prime_2, prime_5, prime_269, prime_397, prime_797, prime_941, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1592 [(5, 1), (7, 1), (11, 1), (29, 1), (227, 1), (1117, 1), (2269, 1)] ⟨prime_5, prime_7, prime_11, prime_29, prime_227, prime_1117, prime_2269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1593 [(2, 4), (3, 4), (5, 1), (7, 1), (17, 1), (19, 1), (53, 1), (8293, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_17, prime_19, prime_53, prime_8293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1594 [(5, 1), (37, 1), (43, 1), (193, 1), (1597, 1), (2633, 1)] ⟨prime_5, prime_37, prime_43, prime_193, prime_1597, prime_2633, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1595 [(2, 5), (17, 1), (47, 1), (199, 1), (449, 1), (2833, 1)] ⟨prime_2, prime_17, prime_47, prime_199, prime_449, prime_2833, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1596 [(3, 6), (5, 2), (13, 1), (41, 1), (59, 1), (11321, 1)] ⟨prime_3, prime_5, prime_13, prime_41, prime_59, prime_11321, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1597 [(2, 8), (5, 2), (13, 1), (233, 1), (421, 1), (797, 1)] ⟨prime_2, prime_5, prime_13, prime_233, prime_421, prime_797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1598 [(5, 1), (11, 1), (29, 1), (73, 1), (1601, 1), (34981, 1)] ⟨prime_5, prime_11, prime_29, prime_73, prime_1601, prime_34981, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1599 [(2, 4), (3, 5), (5, 1), (7, 1), (19, 1), (89, 1), (28409, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_19, prime_89, prime_28409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1600 [(7, 1), (229, 1), (389, 1), (1597, 1), (6581, 1)] ⟨prime_7, prime_229, prime_389, prime_1597, prime_6581, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block50 (h : ℕ) (hlo : 1601 ≤ h) (hhi : h ≤ 1632) : safe h := by
  interval_cases h
  · exact safe_of_check 1601 [(2, 4), (5, 1), (13, 1), (17, 1), (47, 1), (401, 1), (19717, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_47, prime_401, prime_19717, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1602 [(3, 4), (5, 1), (13, 1), (29, 1), (41, 1), (107, 1), (9833, 1)] ⟨prime_3, prime_5, prime_13, prime_29, prime_41, prime_107, prime_9833, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1603 [(2, 8), (5, 2), (11, 1), (17, 1), (73, 1), (75577, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_73, prime_75577, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1604 [(5, 2), (1601, 1), (1607, 1), (102913, 1)] ⟨prime_5, prime_1601, prime_1607, prime_102913, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1605 [(2, 5), (3, 5), (67, 1), (89, 1), (143113, 1)] ⟨prime_2, prime_3, prime_67, prime_89, prime_143113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1606 [(5, 1), (7, 1), (53, 1), (229, 1), (1609, 1), (9733, 1)] ⟨prime_5, prime_7, prime_53, prime_229, prime_1609, prime_9733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1607 [(2, 4), (5, 1), (7, 1), (23, 1), (401, 1), (1291229, 1)] ⟨prime_2, prime_5, prime_7, prime_23, prime_401, prime_1291229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1608 [(3, 5), (5, 1), (107, 1), (179, 1), (287297, 1)] ⟨prime_3, prime_5, prime_107, prime_179, prime_287297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1609 [(2, 4), (5, 1), (11, 1), (13, 1), (31, 1), (37, 1), (73, 1), (6997, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_31, prime_37, prime_73, prime_6997, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1610 [(13, 1), (17, 1), (37, 1), (317, 1), (1607, 1), (1613, 1)] ⟨prime_13, prime_17, prime_37, prime_317, prime_1607, prime_1613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1611 [(2, 5), (3, 4), (5, 1), (67, 1), (269, 1), (28837, 1)] ⟨prime_2, prime_3, prime_5, prime_67, prime_269, prime_28837, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1612 [(5, 1), (17, 1), (19, 1), (1609, 1), (2598553, 1)] ⟨prime_5, prime_17, prime_19, prime_1609, prime_2598553, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1613 [(2, 6), (5, 1), (7, 1), (23, 1), (41, 1), (101, 1), (31729, 1)] ⟨prime_2, prime_5, prime_7, prime_23, prime_41, prime_101, prime_31729, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1614 [(3, 5), (5, 1), (7, 2), (11, 1), (13, 1), (61, 1), (73, 1), (179, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_13, prime_61, prime_73, prime_179, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1615 [(2, 4), (13, 1), (31, 1), (89, 1), (809, 1), (14653, 1)] ⟨prime_2, prime_13, prime_31, prime_89, prime_809, prime_14653, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1616 [(5, 1), (409, 1), (1277, 1), (1613, 1), (1619, 1)] ⟨prime_5, prime_409, prime_1277, prime_1613, prime_1619, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1617 [(2, 4), (3, 7), (5, 1), (29, 1), (269, 1), (5009, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_269, prime_5009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1618 [(5, 1), (17, 1), (19, 1), (97, 1), (137, 1), (197, 1), (1621, 1)] ⟨prime_5, prime_17, prime_19, prime_97, prime_137, prime_197, prime_1621, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1619 [(2, 6), (5, 1), (61, 1), (101, 1), (811, 1), (4297, 1)] ⟨prime_2, prime_5, prime_61, prime_101, prime_811, prime_4297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1620 [(3, 4), (7, 2), (11, 1), (17, 2), (541, 1), (1009, 1)] ⟨prime_3, prime_7, prime_11, prime_17, prime_541, prime_1009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1621 [(2, 5), (5, 2), (7, 1), (29, 1), (809, 1), (52553, 1)] ⟨prime_2, prime_5, prime_7, prime_29, prime_809, prime_52553, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1622 [(5, 3), (13, 1), (149, 1), (1619, 1), (17657, 1)] ⟨prime_5, prime_13, prime_149, prime_1619, prime_17657, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1623 [(2, 4), (3, 7), (5, 1), (13, 1), (271, 1), (11257, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_271, prime_11257, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1624 [(5, 1), (173, 1), (1621, 1), (1627, 1), (3049, 1)] ⟨prime_5, prime_173, prime_1621, prime_1627, prime_3049, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1625 [(2, 4), (11, 1), (37, 1), (109, 1), (811, 1), (12113, 1)] ⟨prime_2, prime_11, prime_37, prime_109, prime_811, prime_12113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1626 [(3, 5), (5, 1), (41, 1), (181, 1), (541, 1), (1433, 1)] ⟨prime_3, prime_5, prime_41, prime_181, prime_541, prime_1433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1627 [(2, 5), (5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (113, 1), (163, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_17, prime_29, prime_53, prime_113, prime_163, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1628 [(5, 3), (7, 1), (13, 1), (233, 1), (433, 1), (6121, 1)] ⟨prime_5, prime_7, prime_13, prime_233, prime_433, prime_6121, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1629 [(2, 7), (3, 4), (5, 2), (17, 1), (271, 1), (5897, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_271, prime_5897, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1630 [(23, 1), (71, 1), (1627, 1), (2656909, 1)] ⟨prime_23, prime_71, prime_1627, prime_2656909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1631 [(2, 4), (5, 1), (11, 1), (19, 1), (29, 1), (37, 1), (43, 1), (9173, 1)] ⟨prime_2, prime_5, prime_11, prime_19, prime_29, prime_37, prime_43, prime_9173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1632 [(3, 5), (5, 1), (109, 1), (181, 1), (295937, 1)] ⟨prime_3, prime_5, prime_109, prime_181, prime_295937, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block51 (h : ℕ) (hlo : 1633 ≤ h) (hhi : h ≤ 1664) : safe h := by
  interval_cases h
  · exact safe_of_check 1633 [(2, 4), (5, 1), (163, 1), (409, 1), (1129, 1), (1181, 1)] ⟨prime_2, prime_5, prime_163, prime_409, prime_1129, prime_1181, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1634 [(5, 1), (7, 1), (233, 1), (1637, 1), (533993, 1)] ⟨prime_5, prime_7, prime_233, prime_1637, prime_533993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1635 [(2, 7), (3, 5), (7, 1), (13, 1), (17, 1), (148513, 1)] ⟨prime_2, prime_3, prime_7, prime_13, prime_17, prime_148513, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1636 [(5, 1), (11, 1), (13, 1), (23, 1), (71, 1), (149, 1), (41177, 1)] ⟨prime_5, prime_11, prime_13, prime_23, prime_71, prime_149, prime_41177, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1637 [(2, 5), (5, 1), (17, 1), (19, 1), (41, 1), (43, 1), (269, 1), (293, 1)] ⟨prime_2, prime_5, prime_17, prime_19, prime_41, prime_43, prime_269, prime_293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1638 [(3, 4), (5, 1), (109, 1), (241, 1), (547, 1), (1237, 1)] ⟨prime_3, prime_5, prime_109, prime_241, prime_547, prime_1237, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1639 [(2, 4), (5, 1), (353, 1), (409, 1), (761, 1), (821, 1)] ⟨prime_2, prime_5, prime_353, prime_409, prime_761, prime_821, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1640 [(13, 1), (31, 1), (53, 1), (313, 1), (661, 1), (1637, 1)] ⟨prime_13, prime_31, prime_53, prime_313, prime_661, prime_1637, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1641 [(2, 4), (3, 5), (5, 1), (7, 1), (13, 1), (137, 1), (29921, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_137, prime_29921, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1642 [(5, 1), (7, 1), (11, 1), (47, 1), (149, 1), (509, 1), (5297, 1)] ⟨prime_5, prime_7, prime_11, prime_47, prime_149, prime_509, prime_5297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1643 [(2, 5), (5, 1), (41, 1), (157, 1), (823, 1), (8597, 1)] ⟨prime_2, prime_5, prime_41, prime_157, prime_823, prime_8597, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1644 [(3, 6), (5, 1), (17, 1), (61, 1), (547, 1), (3533, 1)] ⟨prime_3, prime_5, prime_17, prime_61, prime_547, prime_3533, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1645 [(2, 6), (103, 1), (109, 1), (821, 1), (12413, 1)] ⟨prime_2, prime_103, prime_109, prime_821, prime_12413, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1646 [(5, 2), (17, 1), (29, 1), (31, 1), (37, 1), (53, 1), (97, 1), (101, 1)] ⟨prime_5, prime_17, prime_29, prime_31, prime_37, prime_53, prime_97, prime_101, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1647 [(2, 4), (3, 4), (5, 2), (11, 1), (37, 1), (137, 1), (4073, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_37, prime_137, prime_4073, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1648 [(5, 1), (7, 1), (13, 1), (47, 1), (127, 1), (2715913, 1)] ⟨prime_5, prime_7, prime_13, prime_47, prime_127, prime_2715913, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1649 [(2, 4), (5, 1), (7, 1), (13, 2), (59, 1), (823, 1), (1609, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_59, prime_823, prime_1609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1650 [(3, 6), (19, 1), (29, 1), (61, 1), (113, 1), (2677, 1)] ⟨prime_3, prime_19, prime_29, prime_61, prime_113, prime_2677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1651 [(2, 6), (5, 1), (103, 1), (827, 1), (272581, 1)] ⟨prime_2, prime_5, prime_103, prime_827, prime_272581, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1652 [(5, 1), (17, 1), (97, 1), (331, 1), (2729113, 1)] ⟨prime_5, prime_17, prime_97, prime_331, prime_2729113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1653 [(2, 5), (3, 5), (5, 2), (11, 1), (13, 1), (23, 1), (11677, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_13, prime_23, prime_11677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1654 [(5, 2), (13, 1), (17, 1), (41, 1), (127, 1), (157, 1), (1657, 1)] ⟨prime_5, prime_13, prime_17, prime_41, prime_127, prime_157, prime_1657, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1655 [(2, 4), (7, 1), (59, 1), (829, 1), (1369517, 1)] ⟨prime_2, prime_7, prime_59, prime_829, prime_1369517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1656 [(3, 4), (5, 1), (7, 1), (19, 1), (29, 1), (79, 1), (149, 1), (409, 1)] ⟨prime_3, prime_5, prime_7, prime_19, prime_29, prime_79, prime_149, prime_409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1657 [(2, 4), (5, 1), (83, 1), (827, 1), (1372829, 1)] ⟨prime_2, prime_5, prime_83, prime_827, prime_1372829, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1658 [(5, 1), (11, 1), (151, 1), (331, 1), (2748973, 1)] ⟨prime_5, prime_11, prime_151, prime_331, prime_2748973, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1659 [(2, 5), (3, 5), (5, 1), (23, 1), (53, 1), (277, 1), (577, 1)] ⟨prime_2, prime_3, prime_5, prime_23, prime_53, prime_277, prime_577, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1660 [(29, 1), (1657, 1), (1663, 1), (95021, 1)] ⟨prime_29, prime_1657, prime_1663, prime_95021, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1661 [(2, 9), (5, 1), (13, 1), (17, 1), (829, 1), (16229, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_829, prime_16229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1662 [(3, 5), (5, 1), (7, 1), (13, 1), (37, 1), (79, 1), (23609, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_37, prime_79, prime_23609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1663 [(2, 4), (5, 1), (7, 2), (17, 1), (83, 1), (173, 1), (7993, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_83, prime_173, prime_7993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1664 [(5, 1), (11, 1), (151, 1), (401, 1), (1381, 1), (1667, 1)] ⟨prime_5, prime_11, prime_151, prime_401, prime_1381, prime_1667, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block52 (h : ℕ) (hlo : 1665 ≤ h) (hhi : h ≤ 1696) : safe h := by
  interval_cases h
  · exact safe_of_check 1665 [(2, 4), (3, 4), (139, 1), (233, 1), (277, 1), (661, 1)] ⟨prime_2, prime_3, prime_139, prime_233, prime_277, prime_661, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1666 [(5, 1), (13, 1), (1663, 1), (1669, 1), (42701, 1)] ⟨prime_5, prime_13, prime_1663, prime_1669, prime_42701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1667 [(2, 9), (5, 1), (13, 1), (41, 1), (167, 1), (33889, 1)] ⟨prime_2, prime_5, prime_13, prime_41, prime_167, prime_33889, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1668 [(3, 5), (5, 1), (37, 1), (557, 1), (309137, 1)] ⟨prime_3, prime_5, prime_37, prime_557, prime_309137, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1669 [(2, 5), (5, 1), (7, 2), (11, 1), (17, 1), (19, 1), (278557, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_17, prime_19, prime_278557, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1670 [(7, 1), (137, 1), (239, 1), (1667, 1), (20357, 1)] ⟨prime_7, prime_137, prime_239, prime_1667, prime_20357, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1671 [(2, 4), (3, 6), (5, 3), (17, 1), (31, 1), (73, 1), (139, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_31, prime_73, prime_139, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1672 [(5, 2), (67, 1), (1669, 1), (2795593, 1)] ⟨prime_5, prime_67, prime_1669, prime_2795593, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1673 [(2, 4), (5, 1), (167, 1), (419, 1), (1399469, 1)] ⟨prime_2, prime_5, prime_167, prime_419, prime_1399469, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1674 [(3, 4), (5, 1), (13, 1), (43, 1), (557, 1), (62273, 1)] ⟨prime_3, prime_5, prime_13, prime_43, prime_557, prime_62273, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1675 [(2, 5), (11, 1), (13, 1), (19, 1), (29, 1), (61, 2), (839, 1)] ⟨prime_2, prime_11, prime_13, prime_19, prime_29, prime_61, prime_839, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1676 [(5, 1), (7, 1), (23, 1), (73, 1), (239, 1), (561797, 1)] ⟨prime_5, prime_7, prime_23, prime_73, prime_239, prime_561797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1677 [(2, 6), (3, 6), (5, 1), (7, 1), (31, 1), (156241, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_31, prime_156241, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1678 [(5, 2), (17, 1), (41, 2), (67, 1), (89, 1), (1861, 1)] ⟨prime_5, prime_17, prime_41, prime_67, prime_89, prime_1861, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1679 [(2, 4), (5, 2), (13, 1), (29, 2), (419, 1), (4337, 1)] ⟨prime_2, prime_5, prime_13, prime_29, prime_419, prime_4337, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1680 [(3, 5), (11, 1), (13, 1), (17, 1), (43, 1), (53, 1), (61, 1), (97, 1)] ⟨prime_3, prime_11, prime_13, prime_17, prime_43, prime_53, prime_61, prime_97, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1681 [(2, 4), (5, 1), (421, 1), (839, 1), (282577, 1)] ⟨prime_2, prime_5, prime_421, prime_839, prime_282577, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1682 [(5, 1), (23, 1), (73, 1), (337, 1), (2829133, 1)] ⟨prime_5, prime_23, prime_73, prime_337, prime_2829133, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1683 [(2, 6), (3, 4), (5, 1), (7, 1), (37, 1), (281, 1), (4253, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_37, prime_281, prime_4253, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1684 [(5, 1), (7, 1), (37, 1), (41, 2), (241, 1), (15329, 1)] ⟨prime_5, prime_7, prime_37, prime_41, prime_241, prime_15329, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1685 [(2, 5), (29, 2), (211, 1), (1419617, 1)] ⟨prime_2, prime_29, prime_211, prime_1419617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1686 [(3, 5), (5, 1), (11, 1), (17, 1), (181, 1), (349, 1), (563, 1)] ⟨prime_3, prime_5, prime_11, prime_17, prime_181, prime_349, prime_563, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1687 [(2, 4), (5, 1), (13, 2), (73, 1), (101, 1), (193, 1), (421, 1)] ⟨prime_2, prime_5, prime_13, prime_73, prime_101, prime_193, prime_421, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1688 [(5, 1), (13, 1), (17, 1), (19, 1), (89, 1), (337, 1), (12893, 1)] ⟨prime_5, prime_13, prime_17, prime_19, prime_89, prime_337, prime_12893, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1689 [(2, 4), (3, 5), (5, 1), (29, 1), (47, 1), (281, 1), (1093, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_47, prime_281, prime_1093, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1690 [(7, 1), (241, 1), (1493, 1), (1693, 1), (1913, 1)] ⟨prime_7, prime_241, prime_1493, prime_1693, prime_1913, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1691 [(2, 5), (5, 1), (7, 1), (11, 2), (211, 1), (285949, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_211, prime_285949, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1692 [(3, 4), (5, 1), (13, 1), (113, 1), (563, 1), (24469, 1)] ⟨prime_3, prime_5, prime_13, prime_113, prime_563, prime_24469, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1693 [(2, 7), (5, 1), (13, 2), (53, 1), (1433129, 1)] ⟨prime_2, prime_5, prime_13, prime_53, prime_1433129, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1694 [(5, 1), (19, 1), (89, 1), (1697, 1), (573929, 1)] ⟨prime_5, prime_19, prime_89, prime_1697, prime_573929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1695 [(2, 4), (3, 5), (17, 1), (41, 1), (47, 1), (229, 1), (283, 1)] ⟨prime_2, prime_3, prime_17, prime_41, prime_47, prime_229, prime_283, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1696 [(5, 2), (1693, 1), (1699, 1), (115057, 1)] ⟨prime_5, prime_1693, prime_1699, prime_115057, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block53 (h : ℕ) (hlo : 1697 ≤ h) (hhi : h ≤ 1728) : safe h := by
  interval_cases h
  · exact safe_of_check 1697 [(2, 4), (5, 2), (7, 1), (11, 2), (17, 1), (1439909, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_17, prime_1439909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1698 [(3, 8), (5, 1), (7, 1), (113, 1), (457, 1), (701, 1)] ⟨prime_3, prime_5, prime_7, prime_113, prime_457, prime_701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1699 [(2, 7), (5, 1), (23, 1), (37, 1), (53, 1), (288661, 1)] ⟨prime_2, prime_5, prime_23, prime_37, prime_53, prime_288661, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1700 [(13, 1), (131, 1), (461, 1), (1697, 1), (6269, 1)] ⟨prime_13, prime_131, prime_461, prime_1697, prime_6269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1701 [(2, 5), (3, 4), (5, 1), (13, 1), (71, 1), (283, 1), (2473, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_71, prime_283, prime_2473, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1702 [(5, 1), (11, 1), (31, 1), (1699, 1), (2896813, 1)] ⟨prime_5, prime_11, prime_31, prime_1699, prime_2896813, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1703 [(2, 4), (5, 2), (17, 1), (853, 1), (1450109, 1)] ⟨prime_2, prime_5, prime_17, prime_853, prime_1450109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1704 [(3, 8), (5, 3), (7, 1), (29, 1), (89, 1), (569, 1)] ⟨prime_3, prime_5, prime_7, prime_29, prime_89, prime_569, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1705 [(2, 4), (7, 1), (13, 1), (17, 1), (23, 1), (37, 1), (61, 1), (6577, 1)] ⟨prime_2, prime_7, prime_13, prime_17, prime_23, prime_37, prime_61, prime_6577, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1706 [(5, 1), (13, 1), (131, 1), (709, 1), (821, 1), (1709, 1)] ⟨prime_5, prime_13, prime_131, prime_709, prime_821, prime_1709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1707 [(2, 5), (3, 5), (5, 1), (19, 1), (71, 1), (161881, 1)] ⟨prime_2, prime_3, prime_5, prime_19, prime_71, prime_161881, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1708 [(5, 1), (11, 1), (29, 1), (31, 1), (41, 1), (59, 1), (71153, 1)] ⟨prime_5, prime_11, prime_29, prime_31, prime_41, prime_59, prime_71153, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1709 [(2, 6), (5, 1), (107, 1), (853, 1), (292069, 1)] ⟨prime_2, prime_5, prime_107, prime_853, prime_292069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1710 [(3, 4), (569, 1), (571, 1), (324901, 1)] ⟨prime_3, prime_569, prime_571, prime_324901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1711 [(2, 4), (5, 1), (7, 1), (61, 1), (857, 1), (292753, 1)] ⟨prime_2, prime_5, prime_7, prime_61, prime_857, prime_292753, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1712 [(5, 1), (7, 3), (17, 1), (53, 1), (1709, 1), (3253, 1)] ⟨prime_5, prime_7, prime_17, prime_53, prime_1709, prime_3253, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1713 [(2, 4), (3, 5), (5, 1), (11, 1), (13, 1), (19, 1), (163021, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_13, prime_19, prime_163021, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1714 [(5, 1), (13, 1), (17, 1), (29, 1), (59, 1), (101, 1), (45197, 1)] ⟨prime_5, prime_13, prime_17, prime_29, prime_59, prime_101, prime_45197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1715 [(2, 6), (97, 1), (107, 1), (859, 1), (15161, 1)] ⟨prime_2, prime_97, prime_107, prime_859, prime_15161, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1716 [(3, 5), (5, 1), (191, 1), (571, 1), (65437, 1)] ⟨prime_3, prime_5, prime_191, prime_571, prime_65437, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1717 [(2, 5), (5, 1), (43, 1), (857, 1), (1474049, 1)] ⟨prime_2, prime_5, prime_43, prime_857, prime_1474049, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1718 [(5, 1), (7, 3), (13, 1), (29, 1), (1721, 1), (7829, 1)] ⟨prime_5, prime_7, prime_13, prime_29, prime_1721, prime_7829, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1719 [(2, 4), (3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (41, 1), (32833, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_13, prime_41, prime_32833, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1720 [(17, 1), (37, 2), (101, 1), (1723, 1), (2161, 1)] ⟨prime_17, prime_37, prime_101, prime_1723, prime_2161, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1721 [(2, 4), (5, 2), (37, 1), (431, 1), (859, 1), (1601, 1)] ⟨prime_2, prime_5, prime_37, prime_431, prime_859, prime_1601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1722 [(3, 5), (5, 2), (17, 1), (23, 1), (191, 1), (19381, 1)] ⟨prime_3, prime_5, prime_17, prime_23, prime_191, prime_19381, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1723 [(2, 5), (5, 1), (43, 1), (863, 1), (1484369, 1)] ⟨prime_2, prime_5, prime_43, prime_863, prime_1484369, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1724 [(5, 1), (11, 1), (157, 1), (769, 1), (773, 1), (1721, 1)] ⟨prime_5, prime_11, prime_157, prime_769, prime_773, prime_1721, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1725 [(2, 8), (3, 6), (7, 1), (41, 1), (165313, 1)] ⟨prime_2, prime_3, prime_7, prime_41, prime_165313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1726 [(5, 1), (7, 1), (13, 1), (19, 1), (1723, 1), (595817, 1)] ⟨prime_5, prime_7, prime_13, prime_19, prime_1723, prime_595817, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1727 [(2, 4), (5, 1), (13, 1), (173, 1), (431, 1), (114713, 1)] ⟨prime_2, prime_5, prime_13, prime_173, prime_431, prime_114713, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1728 [(3, 4), (5, 2), (23, 1), (577, 1), (331777, 1)] ⟨prime_3, prime_5, prime_23, prime_577, prime_331777, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block54 (h : ℕ) (hlo : 1729 ≤ h) (hhi : h ≤ 1760) : safe h := by
  interval_cases h
  · exact safe_of_check 1729 [(2, 4), (5, 2), (17, 1), (433, 1), (863, 1), (3517, 1)] ⟨prime_2, prime_5, prime_17, prime_433, prime_863, prime_3517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1730 [(11, 1), (157, 1), (1733, 1), (2992909, 1)] ⟨prime_11, prime_157, prime_1733, prime_2992909, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1731 [(2, 8), (3, 6), (5, 1), (13, 2), (17, 2), (197, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_17, prime_197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1732 [(5, 1), (7, 1), (13, 1), (19, 1), (347, 1), (2999833, 1)] ⟨prime_5, prime_7, prime_13, prime_19, prime_347, prime_2999833, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1733 [(2, 5), (5, 1), (7, 1), (29, 1), (31, 1), (53, 1), (173, 1), (977, 1)] ⟨prime_2, prime_5, prime_7, prime_29, prime_31, prime_53, prime_173, prime_977, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1734 [(3, 5), (5, 1), (109, 1), (193, 1), (577, 1), (613, 1)] ⟨prime_3, prime_5, prime_109, prime_193, prime_577, prime_613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1735 [(2, 4), (11, 1), (79, 1), (433, 1), (1505117, 1)] ⟨prime_2, prime_11, prime_79, prime_433, prime_1505117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1736 [(5, 1), (37, 1), (41, 1), (47, 1), (61, 1), (241, 1), (1733, 1)] ⟨prime_5, prime_37, prime_41, prime_47, prime_61, prime_241, prime_1733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1737 [(2, 4), (3, 4), (5, 1), (17, 2), (29, 1), (167621, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_29, prime_167621, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1738 [(5, 1), (347, 1), (1741, 1), (3020653, 1)] ⟨prime_5, prime_347, prime_1741, prime_3020653, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1739 [(2, 5), (5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (67, 1), (17789, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_17, prime_31, prime_67, prime_17789, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1740 [(3, 5), (7, 1), (13, 1), (83, 1), (113, 1), (193, 1), (229, 1)] ⟨prime_3, prime_7, prime_13, prime_83, prime_113, prime_193, prime_229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1741 [(2, 6), (5, 1), (11, 1), (61, 1), (79, 1), (109, 1), (4969, 1)] ⟨prime_2, prime_5, prime_11, prime_61, prime_79, prime_109, prime_4969, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1742 [(5, 1), (37, 1), (47, 1), (349, 1), (3034573, 1)] ⟨prime_5, prime_37, prime_47, prime_349, prime_3034573, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1743 [(2, 4), (3, 5), (5, 1), (29, 1), (97, 1), (168781, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_97, prime_168781, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1744 [(5, 1), (13, 1), (73, 1), (641, 1), (1741, 1), (1747, 1)] ⟨prime_5, prime_13, prime_73, prime_641, prime_1741, prime_1747, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1745 [(2, 4), (13, 1), (19, 1), (23, 1), (67, 1), (1522517, 1)] ⟨prime_2, prime_13, prime_19, prime_23, prime_67, prime_1522517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1746 [(3, 4), (5, 2), (7, 1), (11, 1), (17, 1), (53, 1), (83, 1), (797, 1)] ⟨prime_3, prime_5, prime_7, prime_11, prime_17, prime_53, prime_83, prime_797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1747 [(2, 6), (5, 3), (7, 1), (29, 1), (101, 1), (109, 1), (521, 1)] ⟨prime_2, prime_5, prime_7, prime_29, prime_101, prime_109, prime_521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1748 [(5, 1), (17, 1), (103, 1), (349, 1), (3055513, 1)] ⟨prime_5, prime_17, prime_103, prime_349, prime_3055513, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1749 [(2, 5), (3, 5), (5, 1), (41, 1), (73, 1), (97, 1), (829, 1)] ⟨prime_2, prime_3, prime_5, prime_41, prime_73, prime_97, prime_829, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1750 [(1747, 1), (1753, 1), (3062509, 1)] ⟨prime_1747, prime_1753, prime_3062509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1751 [(2, 4), (5, 1), (19, 1), (23, 1), (257, 1), (877, 1), (1193, 1)] ⟨prime_2, prime_5, prime_19, prime_23, prime_257, prime_877, prime_1193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1752 [(3, 6), (5, 1), (11, 1), (13, 1), (53, 1), (341057, 1)] ⟨prime_3, prime_5, prime_11, prime_13, prime_53, prime_341057, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1753 [(2, 4), (5, 3), (7, 1), (13, 1), (181, 1), (439, 1), (653, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_181, prime_439, prime_653, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1754 [(5, 2), (7, 1), (17, 1), (103, 1), (109, 1), (251, 1), (1129, 1)] ⟨prime_5, prime_7, prime_17, prime_103, prime_109, prime_251, prime_1129, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1755 [(2, 5), (3, 4), (73, 1), (137, 1), (293, 1), (1249, 1)] ⟨prime_2, prime_3, prime_73, prime_137, prime_293, prime_1249, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1756 [(5, 1), (17, 1), (1753, 1), (1759, 1), (36277, 1)] ⟨prime_5, prime_17, prime_1753, prime_1759, prime_36277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1757 [(2, 7), (5, 1), (11, 1), (13, 1), (37, 1), (877, 1), (3209, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_37, prime_877, prime_3209, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1758 [(3, 6), (5, 1), (13, 1), (37, 1), (587, 1), (9281, 1)] ⟨prime_3, prime_5, prime_13, prime_37, prime_587, prime_9281, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1759 [(2, 4), (5, 1), (277, 1), (439, 1), (881, 1), (1117, 1)] ⟨prime_2, prime_5, prime_277, prime_439, prime_881, prime_1117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1760 [(7, 1), (41, 1), (43, 1), (73, 1), (251, 1), (42433, 1)] ⟨prime_7, prime_41, prime_43, prime_73, prime_251, prime_42433, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55 (h : ℕ) (hlo : 1761 ≤ h) (hhi : h ≤ 1792) : safe h := by
  interval_cases h
  · exact safe_of_check 1761 [(2, 4), (3, 5), (5, 1), (7, 2), (293, 1), (34457, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_293, prime_34457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1762 [(5, 1), (29, 1), (353, 1), (1759, 1), (107057, 1)] ⟨prime_5, prime_29, prime_353, prime_1759, prime_107057, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1763 [(2, 7), (5, 1), (11, 1), (17, 1), (113, 1), (809, 1), (883, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_113, prime_809, prime_883, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1764 [(3, 4), (5, 1), (19, 1), (31, 1), (587, 1), (69149, 1)] ⟨prime_3, prime_5, prime_19, prime_31, prime_587, prime_69149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1765 [(2, 5), (13, 1), (17, 1), (53, 1), (881, 1), (29389, 1)] ⟨prime_2, prime_13, prime_17, prime_53, prime_881, prime_29389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1766 [(5, 1), (13, 1), (29, 1), (41, 1), (43, 1), (61, 1), (47981, 1)] ⟨prime_5, prime_13, prime_29, prime_41, prime_43, prime_61, prime_47981, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1767 [(2, 4), (3, 5), (5, 1), (7, 2), (59, 1), (89, 1), (1949, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_59, prime_89, prime_1949, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1768 [(5, 1), (7, 1), (11, 1), (23, 1), (353, 1), (3125833, 1)] ⟨prime_5, prime_7, prime_11, prime_23, prime_353, prime_3125833, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1769 [(2, 4), (5, 1), (443, 1), (883, 1), (312937, 1)] ⟨prime_2, prime_5, prime_443, prime_883, prime_312937, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1770 [(3, 5), (13, 1), (19, 1), (31, 1), (197, 1), (26777, 1)] ⟨prime_3, prime_13, prime_19, prime_31, prime_197, prime_26777, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1771 [(2, 5), (5, 2), (13, 1), (17, 1), (149, 1), (421, 1), (887, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_149, prime_421, prime_887, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1772 [(5, 2), (29, 1), (61, 1), (71, 1), (3139993, 1)] ⟨prime_5, prime_29, prime_61, prime_71, prime_3139993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1773 [(2, 6), (3, 4), (5, 1), (17, 1), (37, 1), (59, 1), (10273, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_37, prime_59, prime_10273, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1774 [(5, 1), (7, 1), (11, 1), (23, 1), (1777, 1), (629417, 1)] ⟨prime_5, prime_7, prime_11, prime_23, prime_1777, prime_629417, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1775 [(2, 4), (7, 1), (127, 1), (443, 1), (757, 1), (2081, 1)] ⟨prime_2, prime_7, prime_127, prime_443, prime_757, prime_2081, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1776 [(3, 5), (5, 1), (29, 1), (197, 1), (593, 1), (2417, 1)] ⟨prime_3, prime_5, prime_29, prime_197, prime_593, prime_2417, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1777 [(2, 4), (5, 1), (41, 1), (89, 1), (97, 1), (397, 1), (887, 1)] ⟨prime_2, prime_5, prime_41, prime_89, prime_97, prime_397, prime_887, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1778 [(5, 2), (13, 1), (71, 1), (137, 1), (3161293, 1)] ⟨prime_5, prime_13, prime_71, prime_137, prime_3161293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1779 [(2, 6), (3, 7), (5, 2), (11, 1), (13, 1), (37, 1), (541, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_13, prime_37, prime_541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1780 [(17, 1), (1777, 1), (1783, 1), (186377, 1)] ⟨prime_17, prime_1777, prime_1783, prime_186377, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1781 [(2, 5), (5, 1), (7, 1), (127, 1), (223, 1), (317197, 1)] ⟨prime_2, prime_5, prime_7, prime_127, prime_223, prime_317197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1782 [(3, 4), (5, 1), (7, 1), (17, 1), (593, 1), (352837, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_593, prime_352837, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1783 [(2, 4), (5, 1), (13, 1), (19, 1), (47, 1), (89, 1), (122273, 1)] ⟨prime_2, prime_5, prime_13, prime_19, prime_47, prime_89, prime_122273, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1784 [(5, 1), (13, 1), (137, 1), (1787, 1), (636533, 1)] ⟨prime_5, prime_13, prime_137, prime_1787, prime_636533, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1785 [(2, 4), (3, 7), (11, 1), (149, 1), (177013, 1)] ⟨prime_2, prime_3, prime_11, prime_149, prime_177013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1786 [(5, 1), (53, 1), (1783, 1), (1789, 1), (12037, 1)] ⟨prime_5, prime_53, prime_1783, prime_1789, prime_12037, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1787 [(2, 5), (5, 1), (179, 1), (193, 1), (223, 1), (8273, 1)] ⟨prime_2, prime_5, prime_179, prime_193, prime_223, prime_8273, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1788 [(3, 5), (5, 1), (7, 1), (17, 1), (101, 1), (199, 1), (3517, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_101, prime_199, prime_3517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1789 [(2, 10), (5, 1), (7, 1), (19, 1), (47, 1), (320053, 1)] ⟨prime_2, prime_5, prime_7, prime_19, prime_47, prime_320053, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1790 [(11, 1), (17, 1), (41, 1), (163, 1), (1787, 1), (4597, 1)] ⟨prime_11, prime_17, prime_41, prime_163, prime_1787, prime_4597, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1791 [(2, 4), (3, 4), (5, 1), (13, 1), (23, 1), (29, 1), (149, 1), (1229, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_23, prime_29, prime_149, prime_1229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1792 [(5, 1), (13, 1), (337, 1), (359, 1), (733, 1), (1789, 1)] ⟨prime_5, prime_13, prime_337, prime_359, prime_733, prime_1789, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block56 (h : ℕ) (hlo : 1793 ≤ h) (hhi : h ≤ 1824) : safe h := by
  interval_cases h
  · exact safe_of_check 1793 [(2, 4), (5, 1), (89, 1), (179, 1), (449, 1), (18061, 1)] ⟨prime_2, prime_5, prime_89, prime_179, prime_449, prime_18061, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1794 [(3, 5), (5, 1), (37, 1), (199, 1), (599, 1), (1933, 1)] ⟨prime_3, prime_5, prime_37, prime_199, prime_599, prime_1933, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1795 [(2, 10), (7, 1), (29, 1), (31, 1), (37, 1), (43541, 1)] ⟨prime_2, prime_7, prime_29, prime_31, prime_37, prime_43541, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1796 [(5, 4), (7, 1), (11, 1), (13, 1), (163, 1), (257, 1), (397, 1)] ⟨prime_5, prime_7, prime_11, prime_13, prime_163, prime_257, prime_397, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1797 [(2, 5), (3, 5), (5, 2), (13, 1), (17, 1), (23, 1), (61, 1), (173, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_17, prime_23, prime_61, prime_173, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1798 [(5, 1), (359, 1), (1801, 1), (3232813, 1)] ⟨prime_5, prime_359, prime_1801, prime_3232813, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1799 [(2, 4), (5, 1), (17, 1), (53, 1), (449, 1), (323641, 1)] ⟨prime_2, prime_5, prime_17, prime_53, prime_449, prime_323641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1800 [(3, 4), (157, 1), (599, 1), (601, 1), (2293, 1)] ⟨prime_3, prime_157, prime_599, prime_601, prime_2293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1801 [(2, 4), (5, 1), (11, 1), (29, 1), (31, 1), (41, 1), (324361, 1)] ⟨prime_2, prime_5, prime_11, prime_29, prime_31, prime_41, prime_324361, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1802 [(5, 1), (7, 1), (19, 2), (61, 1), (257, 1), (53233, 1)] ⟨prime_5, prime_7, prime_19, prime_61, prime_257, prime_53233, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1803 [(2, 5), (3, 5), (5, 2), (7, 1), (43, 1), (313, 1), (577, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_43, prime_313, prime_577, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1804 [(5, 2), (13, 1), (139, 1), (349, 1), (373, 1), (1801, 1)] ⟨prime_5, prime_13, prime_139, prime_349, prime_373, prime_1801, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1805 [(2, 6), (13, 1), (17, 1), (29, 2), (53, 1), (113, 1), (149, 1)] ⟨prime_2, prime_13, prime_17, prime_29, prime_53, prime_113, prime_149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1806 [(3, 6), (5, 1), (67, 1), (601, 1), (72481, 1)] ⟨prime_3, prime_5, prime_67, prime_601, prime_72481, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1807 [(2, 4), (5, 1), (11, 1), (17, 1), (41, 1), (137, 1), (181, 1), (701, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_41, prime_137, prime_181, prime_701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1808 [(5, 1), (19, 2), (281, 1), (1811, 1), (11633, 1)] ⟨prime_5, prime_19, prime_281, prime_1811, prime_11633, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1809 [(2, 4), (3, 4), (5, 1), (7, 1), (13, 1), (43, 1), (151, 1), (2797, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_43, prime_151, prime_2797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1810 [(7, 2), (13, 1), (37, 1), (139, 1), (3276109, 1)] ⟨prime_7, prime_13, prime_37, prime_139, prime_3276109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1811 [(2, 6), (5, 1), (113, 1), (157, 1), (907, 1), (2089, 1)] ⟨prime_2, prime_5, prime_113, prime_157, prime_907, prime_2089, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1812 [(3, 6), (5, 1), (11, 2), (67, 1), (97, 1), (3761, 1)] ⟨prime_3, prime_5, prime_11, prime_67, prime_97, prime_3761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1813 [(2, 5), (5, 1), (181, 1), (227, 1), (1061, 1), (1549, 1)] ⟨prime_2, prime_5, prime_181, prime_227, prime_1061, prime_1549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1814 [(5, 1), (17, 1), (23, 1), (79, 1), (1811, 1), (38713, 1)] ⟨prime_5, prime_17, prime_23, prime_79, prime_1811, prime_38713, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1815 [(2, 4), (3, 5), (101, 1), (151, 1), (197, 1), (929, 1)] ⟨prime_2, prime_3, prime_101, prime_151, prime_197, prime_929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1816 [(5, 1), (7, 2), (17, 1), (37, 1), (107, 1), (617, 1), (1069, 1)] ⟨prime_5, prime_7, prime_17, prime_37, prime_107, prime_617, prime_1069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1817 [(2, 4), (5, 1), (7, 1), (13, 1), (73, 1), (907, 1), (22613, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_73, prime_907, prime_22613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1818 [(3, 4), (5, 1), (11, 2), (13, 2), (41, 1), (53, 1), (607, 1)] ⟨prime_3, prime_5, prime_11, prime_13, prime_41, prime_53, prime_607, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1819 [(2, 5), (5, 1), (227, 1), (911, 1), (330877, 1)] ⟨prime_2, prime_5, prime_227, prime_911, prime_330877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1820 [(23, 1), (29, 1), (79, 1), (1823, 1), (114221, 1)] ⟨prime_23, prime_29, prime_79, prime_1823, prime_114221, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1821 [(2, 7), (3, 5), (5, 2), (19, 1), (101, 1), (7369, 1)] ⟨prime_2, prime_3, prime_5, prime_19, prime_101, prime_7369, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1822 [(5, 2), (13, 1), (17, 1), (73, 1), (107, 1), (255361, 1)] ⟨prime_5, prime_13, prime_17, prime_73, prime_107, prime_255361, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1823 [(2, 4), (5, 1), (7, 1), (11, 1), (13, 1), (83, 1), (1661669, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_13, prime_83, prime_1661669, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1824 [(3, 5), (5, 1), (7, 1), (17, 1), (29, 1), (607, 1), (4349, 1)] ⟨prime_3, prime_5, prime_7, prime_17, prime_29, prime_607, prime_4349, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block57 (h : ℕ) (hlo : 1825 ≤ h) (hhi : h ≤ 1856) : safe h := by
  interval_cases h
  · exact safe_of_check 1825 [(2, 4), (457, 1), (911, 1), (1665317, 1)] ⟨prime_2, prime_457, prime_911, prime_1665317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1826 [(5, 1), (31, 1), (59, 1), (1823, 1), (666857, 1)] ⟨prime_5, prime_31, prime_59, prime_1823, prime_666857, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1827 [(2, 7), (3, 4), (5, 1), (19, 1), (61, 1), (185441, 1)] ⟨prime_2, prime_3, prime_5, prime_19, prime_61, prime_185441, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1828 [(5, 2), (73, 1), (1193, 1), (1831, 1), (2801, 1)] ⟨prime_5, prime_73, prime_1193, prime_1831, prime_2801, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1829 [(2, 5), (5, 3), (11, 1), (83, 1), (229, 1), (13381, 1)] ⟨prime_2, prime_5, prime_11, prime_83, prime_229, prime_13381, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1830 [(3, 5), (7, 1), (13, 1), (29, 1), (47, 1), (233, 1), (1597, 1)] ⟨prime_3, prime_7, prime_13, prime_29, prime_47, prime_233, prime_1597, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1831 [(2, 4), (5, 1), (7, 1), (13, 1), (17, 1), (37, 1), (41, 1), (131, 1), (457, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_17, prime_37, prime_41, prime_131, prime_457, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1832 [(5, 1), (31, 1), (37, 1), (59, 1), (367, 1), (90709, 1)] ⟨prime_5, prime_31, prime_37, prime_59, prime_367, prime_90709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1833 [(2, 4), (3, 6), (5, 1), (17, 1), (61, 1), (73, 1), (2557, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_61, prime_73, prime_2557, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1834 [(5, 1), (11, 1), (29, 1), (167, 1), (1831, 1), (23197, 1)] ⟨prime_5, prime_11, prime_29, prime_167, prime_1831, prime_23197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1835 [(2, 5), (13, 1), (229, 1), (919, 1), (129509, 1)] ⟨prime_2, prime_13, prime_229, prime_919, prime_129509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1836 [(3, 4), (5, 1), (13, 1), (47, 1), (173, 1), (433, 1), (613, 1)] ⟨prime_3, prime_5, prime_13, prime_47, prime_173, prime_433, prime_613, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1837 [(2, 6), (5, 1), (7, 1), (23, 1), (131, 1), (1687289, 1)] ⟨prime_2, prime_5, prime_7, prime_23, prime_131, prime_1687289, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1838 [(5, 1), (7, 1), (263, 1), (367, 1), (3378253, 1)] ⟨prime_5, prime_7, prime_263, prime_367, prime_3378253, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1839 [(2, 4), (3, 6), (5, 1), (17, 1), (53, 1), (307, 1), (709, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_53, prime_307, prime_709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1840 [(11, 1), (19, 1), (97, 1), (167, 1), (3385609, 1)] ⟨prime_11, prime_19, prime_97, prime_167, prime_3385609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1841 [(2, 4), (5, 1), (17, 1), (461, 1), (919, 1), (19937, 1)] ⟨prime_2, prime_5, prime_17, prime_461, prime_919, prime_19937, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1842 [(3, 5), (5, 1), (41, 1), (277, 1), (613, 1), (1361, 1)] ⟨prime_3, prime_5, prime_41, prime_277, prime_613, prime_1361, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1843 [(2, 6), (5, 1), (13, 1), (23, 1), (71, 1), (109, 1), (15581, 1)] ⟨prime_2, prime_5, prime_13, prime_23, prime_71, prime_109, prime_15581, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1844 [(5, 1), (7, 1), (13, 1), (263, 1), (1847, 1), (52313, 1)] ⟨prime_5, prime_7, prime_13, prime_263, prime_1847, prime_52313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1845 [(2, 5), (3, 4), (7, 1), (11, 1), (281, 1), (307, 1), (673, 1)] ⟨prime_2, prime_3, prime_7, prime_11, prime_281, prime_307, prime_673, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1846 [(5, 2), (19, 1), (43, 2), (97, 1), (136309, 1)] ⟨prime_5, prime_19, prime_43, prime_97, prime_136309, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1847 [(2, 4), (5, 2), (37, 1), (257, 1), (461, 1), (6637, 1)] ⟨prime_2, prime_5, prime_37, prime_257, prime_461, prime_6637, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1848 [(3, 5), (5, 1), (13, 1), (17, 2), (41, 1), (101, 1), (617, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_41, prime_101, prime_617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1849 [(2, 4), (5, 1), (13, 1), (29, 1), (71, 1), (463, 1), (11789, 1)] ⟨prime_2, prime_5, prime_13, prime_29, prime_71, prime_463, prime_11789, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1850 [(17, 1), (109, 1), (1847, 1), (3422509, 1)] ⟨prime_17, prime_109, prime_1847, prime_3422509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1851 [(2, 5), (3, 5), (5, 1), (7, 1), (11, 1), (103, 1), (38069, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_103, prime_38069, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1852 [(5, 1), (7, 1), (43, 2), (53, 1), (853, 1), (4021, 1)] ⟨prime_5, prime_7, prime_43, prime_53, prime_853, prime_4021, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1853 [(2, 8), (5, 2), (29, 1), (37, 1), (113, 1), (15193, 1)] ⟨prime_2, prime_5, prime_29, prime_37, prime_113, prime_15193, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1854 [(3, 4), (5, 2), (617, 1), (619, 1), (15277, 1)] ⟨prime_3, prime_5, prime_617, prime_619, prime_15277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1855 [(2, 4), (463, 1), (929, 1), (1720517, 1)] ⟨prime_2, prime_463, prime_929, prime_1720517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1856 [(5, 1), (11, 1), (13, 2), (17, 1), (89, 1), (109, 1), (7741, 1)] ⟨prime_5, prime_11, prime_13, prime_17, prime_89, prime_109, prime_7741, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58 (h : ℕ) (hlo : 1857 ≤ h) (hhi : h ≤ 1888) : safe h := by
  interval_cases h
  · exact safe_of_check 1857 [(2, 4), (3, 5), (5, 1), (13, 1), (31, 1), (103, 1), (14737, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_31, prime_103, prime_14737, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1858 [(5, 1), (7, 1), (17, 1), (53, 1), (61, 1), (1861, 1), (3329, 1)] ⟨prime_5, prime_7, prime_17, prime_53, prime_61, prime_1861, prime_3329, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1859 [(2, 8), (5, 1), (7, 2), (19, 1), (29, 1), (41, 1), (8429, 1)] ⟨prime_2, prime_5, prime_7, prime_19, prime_29, prime_41, prime_8429, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1860 [(3, 7), (23, 1), (269, 1), (619, 1), (1429, 1)] ⟨prime_3, prime_23, prime_269, prime_619, prime_1429, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1861 [(2, 5), (5, 1), (13, 1), (233, 1), (929, 1), (26641, 1)] ⟨prime_2, prime_5, prime_13, prime_233, prime_929, prime_26641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1862 [(5, 1), (11, 1), (13, 2), (373, 1), (3467053, 1)] ⟨prime_5, prime_11, prime_13, prime_373, prime_3467053, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1863 [(2, 4), (3, 4), (5, 1), (29, 1), (31, 1), (61, 1), (109, 1), (311, 1)] ⟨prime_2, prime_3, prime_5, prime_29, prime_31, prime_61, prime_109, prime_311, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1864 [(5, 1), (1861, 1), (1867, 1), (694901, 1)] ⟨prime_5, prime_1861, prime_1867, prime_694901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1865 [(2, 4), (7, 2), (17, 1), (19, 1), (467, 1), (102301, 1)] ⟨prime_2, prime_7, prime_17, prime_19, prime_467, prime_102301, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1866 [(3, 7), (5, 1), (7, 1), (23, 1), (89, 1), (77377, 1)] ⟨prime_3, prime_5, prime_7, prime_23, prime_89, prime_77377, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1867 [(2, 5), (5, 1), (11, 1), (17, 1), (181, 1), (233, 1), (9629, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_181, prime_233, prime_9629, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1868 [(5, 1), (37, 1), (373, 1), (1871, 1), (94309, 1)] ⟨prime_5, prime_37, prime_373, prime_1871, prime_94309, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1869 [(2, 6), (3, 5), (5, 1), (13, 1), (37, 1), (311, 1), (1049, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_37, prime_311, prime_1049, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1870 [(13, 1), (1867, 1), (1873, 1), (268993, 1)] ⟨prime_13, prime_1867, prime_1873, prime_268993, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1871 [(2, 4), (5, 2), (53, 1), (467, 1), (937, 1), (1321, 1)] ⟨prime_2, prime_5, prime_53, prime_467, prime_937, prime_1321, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1872 [(3, 4), (5, 4), (7, 1), (41, 1), (89, 1), (9497, 1)] ⟨prime_3, prime_5, prime_7, prime_41, prime_89, prime_9497, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1873 [(2, 4), (5, 1), (7, 1), (11, 1), (17, 1), (67, 1), (733, 1), (2393, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_17, prime_67, prime_733, prime_2393, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1874 [(5, 1), (13, 1), (97, 1), (557, 1), (1871, 1), (1877, 1)] ⟨prime_5, prime_13, prime_97, prime_557, prime_1871, prime_1877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1875 [(2, 6), (3, 5), (13, 1), (17, 1), (313, 1), (11489, 1)] ⟨prime_2, prime_3, prime_13, prime_17, prime_313, prime_11489, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1876 [(5, 1), (113, 1), (1873, 1), (1879, 1), (6229, 1)] ⟨prime_5, prime_113, prime_1873, prime_1879, prime_6229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1877 [(2, 5), (5, 1), (47, 1), (317, 1), (937, 1), (5557, 1)] ⟨prime_2, prime_5, prime_47, prime_317, prime_937, prime_5557, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1878 [(3, 5), (5, 4), (11, 1), (19, 1), (29, 1), (13513, 1)] ⟨prime_3, prime_5, prime_11, prime_19, prime_29, prime_13513, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1879 [(2, 4), (5, 2), (7, 1), (67, 1), (241, 1), (293, 1), (941, 1)] ⟨prime_2, prime_5, prime_7, prime_67, prime_241, prime_293, prime_941, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1880 [(7, 1), (193, 1), (269, 1), (1877, 1), (18313, 1)] ⟨prime_7, prime_193, prime_269, prime_1877, prime_18313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1881 [(2, 4), (3, 4), (5, 1), (157, 1), (313, 1), (39313, 1)] ⟨prime_2, prime_3, prime_5, prime_157, prime_313, prime_39313, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1882 [(5, 1), (13, 1), (17, 1), (29, 1), (89, 1), (1879, 1), (2341, 1)] ⟨prime_5, prime_13, prime_17, prime_29, prime_89, prime_1879, prime_2341, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1883 [(2, 5), (5, 1), (13, 1), (23, 1), (41, 1), (47, 1), (136373, 1)] ⟨prime_2, prime_5, prime_13, prime_23, prime_41, prime_47, prime_136373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1884 [(3, 5), (5, 1), (11, 1), (17, 1), (19, 1), (37, 1), (78877, 1)] ⟨prime_3, prime_5, prime_11, prime_17, prime_19, prime_37, prime_78877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1885 [(2, 7), (59, 1), (941, 1), (1776617, 1)] ⟨prime_2, prime_59, prime_941, prime_1776617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1886 [(5, 1), (7, 1), (269, 1), (617, 1), (1153, 1), (1889, 1)] ⟨prime_5, prime_7, prime_269, prime_617, prime_1153, prime_1889, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1887 [(2, 4), (3, 6), (5, 1), (7, 1), (13, 1), (157, 1), (15217, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_157, prime_15217, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1888 [(5, 1), (13, 1), (29, 1), (31, 1), (61, 1), (3564553, 1)] ⟨prime_5, prime_13, prime_29, prime_31, prime_61, prime_3564553, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block59 (h : ℕ) (hlo : 1889 ≤ h) (hhi : h ≤ 1920) : safe h := by
  interval_cases h
  · exact safe_of_check 1889 [(2, 4), (5, 1), (11, 1), (23, 1), (41, 1), (43, 1), (101, 1), (3533, 1)] ⟨prime_2, prime_5, prime_11, prime_23, prime_41, prime_43, prime_101, prime_3533, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1890 [(3, 4), (17, 1), (37, 1), (73, 1), (631, 1), (5437, 1)] ⟨prime_3, prime_17, prime_37, prime_73, prime_631, prime_5437, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1891 [(2, 7), (5, 1), (59, 1), (353, 1), (947, 1), (1013, 1)] ⟨prime_2, prime_5, prime_59, prime_353, prime_947, prime_1013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1892 [(5, 1), (17, 1), (29, 1), (53, 1), (137, 1), (379, 1), (1889, 1)] ⟨prime_5, prime_17, prime_29, prime_53, prime_137, prime_379, prime_1889, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1893 [(2, 5), (3, 6), (5, 1), (7, 1), (79, 1), (199081, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_79, prime_199081, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1894 [(5, 1), (7, 1), (31, 1), (61, 1), (271, 1), (717449, 1)] ⟨prime_5, prime_7, prime_31, prime_61, prime_271, prime_717449, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1895 [(2, 4), (11, 1), (13, 1), (43, 1), (73, 1), (1795517, 1)] ⟨prime_2, prime_11, prime_13, prime_43, prime_73, prime_1795517, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1896 [(3, 5), (5, 2), (13, 1), (211, 1), (631, 1), (1229, 1)] ⟨prime_3, prime_5, prime_13, prime_211, prime_631, prime_1229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1897 [(2, 4), (5, 2), (19, 1), (947, 1), (1799309, 1)] ⟨prime_2, prime_5, prime_19, prime_947, prime_1799309, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1898 [(5, 1), (233, 1), (379, 1), (1901, 1), (15461, 1)] ⟨prime_5, prime_233, prime_379, prime_1901, prime_15461, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1899 [(2, 5), (3, 4), (5, 1), (17, 1), (79, 1), (317, 1), (2357, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_79, prime_317, prime_2357, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1900 [(7, 1), (11, 1), (13, 2), (41, 1), (173, 1), (271, 1), (521, 1)] ⟨prime_7, prime_11, prime_13, prime_41, prime_173, prime_271, prime_521, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1901 [(2, 6), (5, 1), (7, 1), (13, 1), (17, 1), (73, 1), (389, 1), (929, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_17, prime_73, prime_389, prime_929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1902 [(3, 5), (5, 1), (127, 1), (211, 1), (401957, 1)] ⟨prime_3, prime_5, prime_127, prime_211, prime_401957, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1903 [(2, 4), (5, 2), (19, 1), (953, 1), (1810709, 1)] ⟨prime_2, prime_5, prime_19, prime_953, prime_1810709, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1904 [(5, 2), (1901, 1), (1907, 1), (145009, 1)] ⟨prime_5, prime_1901, prime_1907, prime_145009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1905 [(2, 4), (3, 5), (37, 1), (53, 1), (317, 1), (5449, 1)] ⟨prime_2, prime_3, prime_37, prime_53, prime_317, prime_5449, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1906 [(5, 1), (11, 1), (23, 1), (37, 1), (73, 1), (83, 1), (173, 1), (269, 1)] ⟨prime_5, prime_11, prime_23, prime_37, prime_73, prime_83, prime_173, prime_269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1907 [(2, 6), (5, 1), (7, 1), (17, 1), (29, 1), (191, 1), (62701, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_29, prime_191, prime_62701, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1908 [(3, 4), (5, 1), (7, 2), (13, 1), (127, 1), (404497, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_127, prime_404497, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1909 [(2, 5), (5, 1), (13, 1), (17, 2), (97, 1), (239, 1), (953, 1)] ⟨prime_2, prime_5, prime_13, prime_17, prime_97, prime_239, prime_953, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1910 [(1181, 1), (1907, 1), (1913, 1), (3089, 1)] ⟨prime_1181, prime_1907, prime_1913, prime_3089, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1911 [(2, 4), (3, 5), (5, 1), (11, 1), (29, 1), (53, 1), (40577, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_29, prime_53, prime_40577, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1912 [(5, 1), (23, 1), (83, 1), (383, 1), (3655753, 1)] ⟨prime_5, prime_23, prime_83, prime_383, prime_3655753, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1913 [(2, 4), (5, 1), (13, 1), (41, 1), (191, 1), (479, 1), (3433, 1)] ⟨prime_2, prime_5, prime_13, prime_41, prime_191, prime_479, prime_3433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1914 [(3, 6), (5, 1), (7, 2), (13, 1), (71, 1), (81409, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_71, prime_81409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1915 [(2, 5), (7, 1), (137, 1), (239, 1), (337, 1), (5441, 1)] ⟨prime_2, prime_7, prime_137, prime_239, prime_337, prime_5441, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1916 [(5, 1), (17, 1), (19, 1), (101, 1), (1913, 1), (43189, 1)] ⟨prime_5, prime_17, prime_19, prime_101, prime_1913, prime_43189, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1917 [(2, 9), (3, 4), (5, 1), (11, 1), (29, 1), (204161, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_29, prime_204161, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1918 [(5, 1), (17, 1), (113, 1), (383, 1), (1741, 1), (2113, 1)] ⟨prime_5, prime_17, prime_113, prime_383, prime_1741, prime_2113, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1919 [(2, 4), (5, 1), (31, 2), (61, 1), (479, 1), (6037, 1)] ⟨prime_2, prime_5, prime_31, prime_61, prime_479, prime_6037, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1920 [(3, 6), (71, 1), (149, 1), (641, 1), (2749, 1)] ⟨prime_3, prime_71, prime_149, prime_641, prime_2749, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block60 (h : ℕ) (hlo : 1921 ≤ h) (hhi : h ≤ 1952) : safe h := by
  interval_cases h
  · exact safe_of_check 1921 [(2, 4), (5, 3), (7, 1), (13, 1), (29, 1), (37, 1), (137, 1), (509, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_29, prime_37, prime_137, prime_509, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1922 [(5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (101, 1), (284161, 1)] ⟨prime_5, prime_7, prime_11, prime_13, prime_19, prime_101, prime_284161, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1923 [(2, 9), (3, 5), (5, 1), (107, 1), (205441, 1)] ⟨prime_2, prime_3, prime_5, prime_107, prime_205441, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1924 [(5, 1), (17, 1), (41, 1), (47, 1), (53, 1), (61, 1), (113, 1), (229, 1)] ⟨prime_5, prime_17, prime_41, prime_47, prime_53, prime_61, prime_113, prime_229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1925 [(2, 5), (31, 2), (241, 1), (1852817, 1)] ⟨prime_2, prime_31, prime_241, prime_1852817, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1926 [(3, 4), (5, 1), (13, 1), (17, 1), (373, 1), (641, 1), (643, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_373, prime_641, prime_643, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1927 [(2, 4), (5, 1), (13, 1), (37, 1), (193, 1), (317, 1), (5857, 1)] ⟨prime_2, prime_5, prime_13, prime_37, prime_193, prime_317, prime_5857, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1928 [(5, 2), (7, 1), (11, 1), (197, 1), (1931, 1), (18869, 1)] ⟨prime_5, prime_7, prime_11, prime_197, prime_1931, prime_18869, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1929 [(2, 4), (3, 5), (5, 2), (7, 1), (23, 1), (107, 1), (8269, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_23, prime_107, prime_8269, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1930 [(41, 1), (47, 1), (293, 1), (1933, 1), (12713, 1)] ⟨prime_41, prime_47, prime_293, prime_1933, prime_12713, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1931 [(2, 5), (5, 1), (241, 1), (967, 1), (372877, 1)] ⟨prime_2, prime_5, prime_241, prime_967, prime_372877, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1932 [(3, 5), (5, 1), (43, 1), (643, 1), (414737, 1)] ⟨prime_3, prime_5, prime_43, prime_643, prime_414737, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1933 [(2, 6), (5, 1), (11, 2), (17, 1), (193, 1), (109897, 1)] ⟨prime_2, prime_5, prime_11, prime_17, prime_193, prime_109897, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1934 [(5, 1), (13, 1), (149, 1), (181, 1), (1931, 1), (4133, 1)] ⟨prime_5, prime_13, prime_149, prime_181, prime_1931, prime_4133, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1935 [(2, 4), (3, 4), (7, 1), (13, 1), (17, 1), (19, 1), (23, 1), (16001, 1)] ⟨prime_2, prime_3, prime_7, prime_13, prime_17, prime_19, prime_23, prime_16001, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1936 [(5, 1), (7, 1), (29, 1), (277, 1), (1933, 1), (25849, 1)] ⟨prime_5, prime_7, prime_29, prime_277, prime_1933, prime_25849, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1937 [(2, 4), (5, 1), (97, 1), (967, 1), (1875989, 1)] ⟨prime_2, prime_5, prime_97, prime_967, prime_1875989, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1938 [(3, 5), (5, 1), (43, 1), (647, 1), (417317, 1)] ⟨prime_3, prime_5, prime_43, prime_647, prime_417317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1939 [(2, 6), (5, 1), (11, 2), (13, 1), (971, 1), (28921, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_971, prime_28921, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1940 [(13, 1), (29, 1), (67, 1), (149, 1), (3763609, 1)] ⟨prime_13, prime_29, prime_67, prime_149, prime_3763609, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1941 [(2, 5), (3, 8), (5, 1), (17, 1), (19, 1), (41, 1), (1021, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_19, prime_41, prime_1021, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1942 [(5, 1), (7, 1), (37, 1), (277, 1), (389, 1), (101929, 1)] ⟨prime_5, prime_7, prime_37, prime_277, prime_389, prime_101929, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1943 [(2, 4), (5, 1), (7, 1), (17, 1), (37, 1), (97, 1), (139, 1), (3001, 1)] ⟨prime_2, prime_5, prime_7, prime_17, prime_37, prime_97, prime_139, prime_3001, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1944 [(3, 4), (5, 1), (11, 1), (59, 1), (137, 1), (613, 1), (647, 1)] ⟨prime_3, prime_5, prime_11, prime_59, prime_137, prime_613, prime_647, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1945 [(2, 4), (53, 1), (89, 1), (401, 1), (487, 1), (971, 1)] ⟨prime_2, prime_53, prime_89, prime_401, prime_487, prime_971, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1946 [(5, 2), (29, 1), (67, 1), (1949, 1), (151477, 1)] ⟨prime_5, prime_29, prime_67, prime_1949, prime_151477, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1947 [(2, 5), (3, 8), (5, 2), (13, 1), (210601, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_210601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1948 [(5, 1), (13, 1), (389, 1), (1951, 1), (291901, 1)] ⟨prime_5, prime_13, prime_389, prime_1951, prime_291901, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1949 [(2, 7), (5, 1), (7, 1), (61, 1), (101, 1), (139, 1), (3761, 1)] ⟨prime_2, prime_5, prime_7, prime_61, prime_101, prime_139, prime_3761, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1950 [(3, 5), (7, 1), (11, 1), (17, 1), (29, 1), (31, 1), (59, 1), (857, 1)] ⟨prime_3, prime_7, prime_11, prime_17, prime_29, prime_31, prime_59, prime_857, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1951 [(2, 4), (5, 1), (487, 1), (977, 1), (380641, 1)] ⟨prime_2, prime_5, prime_487, prime_977, prime_380641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1952 [(5, 1), (13, 1), (17, 1), (23, 1), (109, 1), (1949, 1), (2689, 1)] ⟨prime_5, prime_13, prime_17, prime_23, prime_109, prime_1949, prime_2689, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block61 (h : ℕ) (hlo : 1953 ≤ h) (hhi : h ≤ 1984) : safe h := by
  interval_cases h
  · exact safe_of_check 1953 [(2, 4), (3, 4), (5, 2), (13, 1), (163, 1), (313, 1), (677, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_163, prime_313, prime_677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1954 [(5, 4), (19, 1), (41, 1), (103, 1), (149, 1), (1951, 1)] ⟨prime_5, prime_19, prime_41, prime_103, prime_149, prime_1951, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1955 [(2, 7), (11, 1), (61, 1), (89, 1), (1911017, 1)] ⟨prime_2, prime_11, prime_61, prime_89, prime_1911017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1956 [(3, 5), (5, 1), (7, 1), (31, 1), (653, 1), (85021, 1)] ⟨prime_3, prime_5, prime_7, prime_31, prime_653, prime_85021, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1957 [(2, 5), (5, 1), (7, 2), (157, 1), (977, 1), (12197, 1)] ⟨prime_2, prime_5, prime_7, prime_157, prime_977, prime_12197, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1958 [(5, 1), (17, 1), (23, 1), (37, 1), (53, 1), (457, 1), (8389, 1)] ⟨prime_5, prime_17, prime_23, prime_37, prime_53, prime_457, prime_8389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1959 [(2, 4), (3, 5), (5, 1), (109, 1), (163, 1), (42641, 1)] ⟨prime_2, prime_3, prime_5, prime_109, prime_163, prime_42641, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1960 [(13, 1), (17, 1), (19, 1), (103, 1), (151, 1), (225977, 1)] ⟨prime_13, prime_17, prime_19, prime_103, prime_151, prime_225977, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1961 [(2, 4), (5, 1), (11, 1), (13, 1), (89, 1), (491, 1), (29581, 1)] ⟨prime_2, prime_5, prime_11, prime_13, prime_89, prime_491, prime_29581, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1962 [(3, 4), (5, 1), (131, 1), (653, 1), (427717, 1)] ⟨prime_3, prime_5, prime_131, prime_653, prime_427717, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1963 [(2, 5), (5, 1), (7, 2), (73, 1), (983, 1), (26393, 1)] ⟨prime_2, prime_5, prime_7, prime_73, prime_983, prime_26393, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1964 [(5, 1), (7, 1), (37, 1), (53, 1), (281, 1), (771461, 1)] ⟨prime_5, prime_7, prime_37, prime_53, prime_281, prime_771461, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1965 [(2, 6), (3, 5), (13, 1), (29, 1), (41, 1), (109, 1), (569, 1)] ⟨prime_2, prime_3, prime_13, prime_29, prime_41, prime_109, prime_569, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1966 [(5, 1), (11, 1), (13, 1), (113, 1), (151, 1), (179, 1), (6841, 1)] ⟨prime_5, prime_11, prime_13, prime_113, prime_151, prime_179, prime_6841, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1967 [(2, 4), (5, 1), (17, 1), (197, 1), (491, 1), (113797, 1)] ⟨prime_2, prime_5, prime_17, prime_197, prime_491, prime_113797, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1968 [(3, 6), (5, 1), (73, 1), (131, 1), (157, 1), (2741, 1)] ⟨prime_3, prime_5, prime_73, prime_131, prime_157, prime_2741, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1969 [(2, 4), (5, 1), (17, 1), (29, 1), (229, 1), (983, 1), (1693, 1)] ⟨prime_2, prime_5, prime_17, prime_29, prime_229, prime_983, prime_1693, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1970 [(7, 1), (173, 1), (281, 1), (1973, 1), (22433, 1)] ⟨prime_7, prime_173, prime_281, prime_1973, prime_22433, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1971 [(2, 6), (3, 4), (5, 2), (7, 1), (41, 1), (47, 1), (89, 1), (97, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_41, prime_47, prime_89, prime_97, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1972 [(5, 2), (11, 1), (79, 1), (109, 1), (179, 1), (35677, 1)] ⟨prime_5, prime_11, prime_79, prime_109, prime_179, prime_35677, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1973 [(2, 5), (5, 1), (13, 1), (19, 1), (197, 1), (1946369, 1)] ⟨prime_2, prime_5, prime_13, prime_19, prime_197, prime_1946369, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1974 [(3, 6), (5, 1), (13, 1), (73, 1), (659, 1), (6661, 1)] ⟨prime_3, prime_5, prime_13, prime_73, prime_659, prime_6661, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1975 [(2, 4), (17, 1), (23, 1), (29, 1), (43, 1), (1950317, 1)] ⟨prime_2, prime_17, prime_23, prime_29, prime_43, prime_1950317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1976 [(5, 1), (1973, 1), (1979, 1), (780917, 1)] ⟨prime_5, prime_1973, prime_1979, prime_780917, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1977 [(2, 4), (3, 5), (5, 1), (7, 1), (11, 1), (17, 1), (47, 1), (53, 1), (241, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_11, prime_17, prime_47, prime_53, prime_241, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1978 [(5, 2), (7, 1), (13, 1), (79, 1), (283, 1), (300961, 1)] ⟨prime_5, prime_7, prime_13, prime_79, prime_283, prime_300961, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1979 [(2, 5), (5, 2), (13, 1), (19, 1), (29, 1), (37, 1), (73, 1), (991, 1)] ⟨prime_2, prime_5, prime_13, prime_19, prime_29, prime_37, prime_73, prime_991, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1980 [(3, 4), (37, 1), (61, 1), (193, 1), (659, 1), (661, 1)] ⟨prime_3, prime_37, prime_61, prime_193, prime_659, prime_661, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1981 [(2, 8), (5, 1), (23, 1), (31, 1), (43, 1), (392437, 1)] ⟨prime_2, prime_5, prime_23, prime_31, prime_43, prime_392437, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1982 [(5, 1), (41, 1), (397, 1), (1979, 1), (95813, 1)] ⟨prime_5, prime_41, prime_397, prime_1979, prime_95813, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1983 [(2, 4), (3, 5), (5, 1), (11, 1), (331, 1), (218461, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_331, prime_218461, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1984 [(5, 1), (7, 1), (17, 1), (283, 1), (1987, 1), (46309, 1)] ⟨prime_5, prime_7, prime_17, prime_283, prime_1987, prime_46309, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block62 (h : ℕ) (hlo : 1985 ≤ h) (hhi : h ≤ 2016) : safe h := by
  interval_cases h
  · exact safe_of_check 1985 [(2, 4), (7, 1), (61, 1), (71, 1), (991, 1), (32297, 1)] ⟨prime_2, prime_7, prime_61, prime_71, prime_991, prime_32297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1986 [(3, 5), (5, 1), (13, 1), (17, 1), (661, 1), (87649, 1)] ⟨prime_3, prime_5, prime_13, prime_17, prime_661, prime_87649, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1987 [(2, 8), (5, 1), (13, 2), (31, 1), (199, 1), (11681, 1)] ⟨prime_2, prime_5, prime_13, prime_31, prime_199, prime_11681, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1988 [(5, 1), (11, 1), (181, 1), (397, 1), (461, 1), (8573, 1)] ⟨prime_5, prime_11, prime_181, prime_397, prime_461, prime_8573, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1989 [(2, 5), (3, 4), (5, 1), (83, 1), (113, 1), (331, 1), (389, 1)] ⟨prime_2, prime_3, prime_5, prime_83, prime_113, prime_331, prime_389, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1990 [(101, 1), (1987, 1), (1993, 1), (39209, 1)] ⟨prime_101, prime_1987, prime_1993, prime_39209, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1991 [(2, 4), (5, 1), (7, 1), (13, 1), (71, 1), (997, 1), (30493, 1)] ⟨prime_2, prime_5, prime_7, prime_13, prime_71, prime_997, prime_30493, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1992 [(3, 5), (5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (353, 1), (1249, 1)] ⟨prime_3, prime_5, prime_7, prime_13, prime_17, prime_19, prime_353, prime_1249, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1993 [(2, 4), (5, 1), (199, 1), (499, 1), (1986029, 1)] ⟨prime_2, prime_5, prime_199, prime_499, prime_1986029, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1994 [(5, 1), (11, 1), (17, 1), (29, 1), (181, 1), (1613, 1), (1997, 1)] ⟨prime_5, prime_11, prime_17, prime_29, prime_181, prime_1613, prime_1997, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1995 [(2, 5), (3, 6), (37, 1), (41, 1), (83, 1), (5393, 1)] ⟨prime_2, prime_3, prime_37, prime_41, prime_83, prime_5393, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1996 [(5, 2), (1993, 1), (1999, 1), (159361, 1)] ⟨prime_5, prime_1993, prime_1999, prime_159361, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1997 [(2, 6), (5, 3), (449, 1), (997, 1), (4441, 1)] ⟨prime_2, prime_5, prime_449, prime_997, prime_4441, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1998 [(3, 4), (5, 1), (7, 1), (19, 1), (23, 1), (29, 1), (53, 1), (8369, 1)] ⟨prime_3, prime_5, prime_7, prime_19, prime_23, prime_29, prime_53, prime_8369, trivial⟩ (by decide +kernel)
  · exact safe_of_check 1999 [(2, 4), (5, 1), (7, 1), (11, 1), (13, 1), (499, 1), (399601, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_13, prime_499, prime_399601, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2000 [(13, 1), (1997, 1), (2003, 1), (307693, 1)] ⟨prime_13, prime_1997, prime_2003, prime_307693, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2001 [(2, 4), (3, 6), (5, 1), (17, 1), (37, 1), (167, 1), (2617, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_37, prime_167, prime_2617, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2002 [(5, 1), (401, 1), (1999, 1), (4008013, 1)] ⟨prime_5, prime_401, prime_1999, prime_4008013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2003 [(2, 6), (5, 3), (17, 1), (59, 1), (2006009, 1)] ⟨prime_2, prime_5, prime_17, prime_59, prime_2006009, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2004 [(3, 5), (5, 2), (13, 1), (23, 1), (29, 1), (223, 1), (1373, 1)] ⟨prime_3, prime_5, prime_13, prime_23, prime_29, prime_223, prime_1373, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2005 [(2, 5), (7, 1), (11, 1), (13, 1), (251, 1), (2010017, 1)] ⟨prime_2, prime_7, prime_11, prime_13, prime_251, prime_2010017, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2006 [(5, 1), (7, 2), (41, 1), (97, 1), (2003, 1), (8297, 1)] ⟨prime_5, prime_7, prime_41, prime_97, prime_2003, prime_8297, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2007 [(2, 4), (3, 4), (5, 1), (67, 1), (167, 1), (223781, 1)] ⟨prime_2, prime_3, prime_5, prime_67, prime_167, prime_223781, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2008 [(5, 1), (29, 1), (257, 1), (401, 1), (541, 1), (2011, 1)] ⟨prime_5, prime_29, prime_257, prime_401, prime_541, prime_2011, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2009 [(2, 4), (5, 1), (17, 1), (59, 1), (173, 1), (503, 1), (2333, 1)] ⟨prime_2, prime_5, prime_17, prime_59, prime_173, prime_503, prime_2333, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2010 [(3, 5), (11, 1), (61, 1), (223, 1), (593, 1), (757, 1)] ⟨prime_3, prime_11, prime_61, prime_223, prime_593, prime_757, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2011 [(2, 5), (5, 1), (17, 1), (19, 1), (53, 1), (251, 1), (23789, 1)] ⟨prime_2, prime_5, prime_17, prime_19, prime_53, prime_251, prime_23789, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2012 [(5, 1), (7, 2), (13, 1), (31, 1), (41, 1), (197, 1), (20549, 1)] ⟨prime_5, prime_7, prime_13, prime_31, prime_41, prime_197, prime_20549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2013 [(2, 7), (3, 5), (5, 1), (7, 1), (13, 1), (67, 1), (17317, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_13, prime_67, prime_17317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2014 [(5, 1), (2011, 1), (2017, 1), (811241, 1)] ⟨prime_5, prime_2011, prime_2017, prime_811241, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2015 [(2, 4), (503, 1), (1009, 1), (2030117, 1)] ⟨prime_2, prime_503, prime_1009, prime_2030117, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2016 [(3, 4), (5, 1), (11, 1), (37, 1), (61, 1), (673, 1), (2441, 1)] ⟨prime_3, prime_5, prime_11, prime_37, prime_61, prime_673, prime_2441, trivial⟩ (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block63 (h : ℕ) (hlo : 2017 ≤ h) (hhi : h ≤ 2048) : safe h := by
  interval_cases h
  · exact safe_of_check 2017 [(2, 4), (5, 1), (13, 1), (19, 1), (37, 1), (53, 1), (101, 1), (4229, 1)] ⟨prime_2, prime_5, prime_13, prime_19, prime_37, prime_53, prime_101, prime_4229, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2018 [(5, 1), (13, 1), (17, 1), (31, 1), (43, 1), (47, 1), (421, 1), (569, 1)] ⟨prime_5, prime_13, prime_17, prime_31, prime_43, prime_47, prime_421, prime_569, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2019 [(2, 7), (3, 5), (5, 1), (7, 1), (337, 1), (45293, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_337, prime_45293, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2020 [(7, 1), (17, 2), (2017, 1), (4080409, 1)] ⟨prime_7, prime_17, prime_2017, prime_4080409, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2021 [(2, 5), (5, 2), (11, 1), (23, 1), (1009, 1), (81689, 1)] ⟨prime_2, prime_5, prime_11, prime_23, prime_1009, prime_81689, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2022 [(3, 7), (5, 2), (673, 1), (454277, 1)] ⟨prime_3, prime_5, prime_673, prime_454277, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2023 [(2, 4), (5, 1), (29, 1), (41, 1), (101, 1), (1013, 1), (1721, 1)] ⟨prime_2, prime_5, prime_29, prime_41, prime_101, prime_1013, prime_1721, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2024 [(5, 1), (43, 1), (47, 1), (2027, 1), (819317, 1)] ⟨prime_5, prime_43, prime_47, prime_2027, prime_819317, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2025 [(2, 4), (3, 4), (13, 2), (337, 1), (409, 1), (557, 1)] ⟨prime_2, prime_3, prime_13, prime_337, prime_409, prime_557, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2026 [(5, 1), (7, 1), (13, 1), (17, 2), (2029, 1), (63149, 1)] ⟨prime_5, prime_7, prime_13, prime_17, prime_2029, prime_63149, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2027 [(2, 5), (5, 1), (7, 1), (11, 1), (23, 1), (29, 1), (2054369, 1)] ⟨prime_2, prime_5, prime_7, prime_11, prime_23, prime_29, prime_2054369, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2028 [(3, 7), (5, 2), (17, 1), (677, 1), (26881, 1)] ⟨prime_3, prime_5, prime_17, prime_677, prime_26881, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2029 [(2, 6), (5, 2), (127, 1), (137, 1), (601, 1), (1013, 1)] ⟨prime_2, prime_5, prime_127, prime_137, prime_601, prime_1013, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2030 [(13, 1), (19, 1), (53, 1), (107, 1), (2027, 1), (5981, 1)] ⟨prime_13, prime_19, prime_53, prime_107, prime_2027, prime_5981, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2031 [(2, 4), (3, 5), (5, 1), (13, 2), (113, 1), (45833, 1)] ⟨prime_2, prime_3, prime_5, prime_13, prime_113, prime_45833, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2032 [(5, 1), (11, 1), (37, 1), (2029, 1), (4129033, 1)] ⟨prime_5, prime_11, prime_37, prime_2029, prime_4129033, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2033 [(2, 4), (5, 1), (7, 1), (29, 1), (509, 1), (2066549, 1)] ⟨prime_2, prime_5, prime_7, prime_29, prime_509, prime_2066549, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2034 [(3, 4), (5, 1), (7, 1), (89, 1), (97, 1), (677, 1), (1033, 1)] ⟨prime_3, prime_5, prime_7, prime_89, prime_97, prime_677, prime_1033, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2035 [(2, 6), (17, 1), (127, 1), (349, 2), (1019, 1)] ⟨prime_2, prime_17, prime_127, prime_349, prime_1019, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2036 [(5, 1), (19, 1), (41, 1), (73, 1), (107, 1), (277, 1), (2039, 1)] ⟨prime_5, prime_19, prime_41, prime_73, prime_107, prime_277, prime_2039, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2037 [(2, 5), (3, 5), (5, 1), (17, 1), (29, 1), (113, 1), (7949, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_29, prime_113, prime_7949, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2038 [(5, 1), (11, 1), (13, 1), (37, 1), (157, 1), (4153453, 1)] ⟨prime_5, prime_11, prime_13, prime_37, prime_157, prime_4153453, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2039 [(2, 4), (5, 1), (13, 1), (509, 1), (1021, 1), (31981, 1)] ⟨prime_2, prime_5, prime_13, prime_509, prime_1021, prime_31981, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2040 [(3, 5), (7, 1), (97, 1), (227, 1), (462401, 1)] ⟨prime_3, prime_7, prime_97, prime_227, prime_462401, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2041 [(2, 4), (5, 1), (7, 1), (61, 1), (73, 1), (1019, 1), (6829, 1)] ⟨prime_2, prime_5, prime_7, prime_61, prime_73, prime_1019, prime_6829, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2042 [(5, 1), (409, 1), (881, 1), (2039, 1), (4733, 1)] ⟨prime_5, prime_409, prime_881, prime_2039, prime_4733, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2043 [(2, 5), (3, 4), (5, 1), (11, 1), (13, 1), (17, 1), (31, 1), (17837, 1)] ⟨prime_2, prime_3, prime_5, prime_11, prime_13, prime_17, prime_31, prime_17837, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2044 [(5, 1), (13, 1), (23, 1), (89, 1), (157, 1), (449, 1), (1861, 1)] ⟨prime_5, prime_13, prime_23, prime_89, prime_157, prime_449, prime_1861, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2045 [(2, 13), (17, 1), (1021, 1), (123001, 1)] ⟨prime_2, prime_17, prime_1021, prime_123001, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2046 [(3, 5), (5, 3), (61, 2), (227, 1), (683, 1)] ⟨prime_3, prime_5, prime_61, prime_227, prime_683, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2047 [(2, 4), (5, 2), (7, 1), (41, 1), (73, 1), (2095109, 1)] ⟨prime_2, prime_5, prime_7, prime_41, prime_73, prime_2095109, trivial⟩ (by decide +kernel)
  · exact safe_of_check 2048 [(5, 1), (7, 1), (181, 1), (293, 1), (409, 1), (23173, 1)] ⟨prime_5, prime_7, prime_181, prime_293, prime_409, prime_23173, trivial⟩ (by decide +kernel)

theorem natCertificate (h : ℕ) (hlo : 1 ≤ h) (hhi : h ≤ 2048) (h3 : h ≠ 3) : safe h := by
  generalize hb : (h - 1) / 32 = b
  have hub : b ≤ 63 := by omega
  interval_cases b
  · exact block00 h (by omega) (by omega) h3
  · exact block01 h (by omega) (by omega)
  · exact block02 h (by omega) (by omega)
  · exact block03 h (by omega) (by omega)
  · exact block04 h (by omega) (by omega)
  · exact block05 h (by omega) (by omega)
  · exact block06 h (by omega) (by omega)
  · exact block07 h (by omega) (by omega)
  · exact block08 h (by omega) (by omega)
  · exact block09 h (by omega) (by omega)
  · exact block10 h (by omega) (by omega)
  · exact block11 h (by omega) (by omega)
  · exact block12 h (by omega) (by omega)
  · exact block13 h (by omega) (by omega)
  · exact block14 h (by omega) (by omega)
  · exact block15 h (by omega) (by omega)
  · exact block16 h (by omega) (by omega)
  · exact block17 h (by omega) (by omega)
  · exact block18 h (by omega) (by omega)
  · exact block19 h (by omega) (by omega)
  · exact block20 h (by omega) (by omega)
  · exact block21 h (by omega) (by omega)
  · exact block22 h (by omega) (by omega)
  · exact block23 h (by omega) (by omega)
  · exact block24 h (by omega) (by omega)
  · exact block25 h (by omega) (by omega)
  · exact block26 h (by omega) (by omega)
  · exact block27 h (by omega) (by omega)
  · exact block28 h (by omega) (by omega)
  · exact block29 h (by omega) (by omega)
  · exact block30 h (by omega) (by omega)
  · exact block31 h (by omega) (by omega)
  · exact block32 h (by omega) (by omega)
  · exact block33 h (by omega) (by omega)
  · exact block34 h (by omega) (by omega)
  · exact block35 h (by omega) (by omega)
  · exact block36 h (by omega) (by omega)
  · exact block37 h (by omega) (by omega)
  · exact block38 h (by omega) (by omega)
  · exact block39 h (by omega) (by omega)
  · exact block40 h (by omega) (by omega)
  · exact block41 h (by omega) (by omega)
  · exact block42 h (by omega) (by omega)
  · exact block43 h (by omega) (by omega)
  · exact block44 h (by omega) (by omega)
  · exact block45 h (by omega) (by omega)
  · exact block46 h (by omega) (by omega)
  · exact block47 h (by omega) (by omega)
  · exact block48 h (by omega) (by omega)
  · exact block49 h (by omega) (by omega)
  · exact block50 h (by omega) (by omega)
  · exact block51 h (by omega) (by omega)
  · exact block52 h (by omega) (by omega)
  · exact block53 h (by omega) (by omega)
  · exact block54 h (by omega) (by omega)
  · exact block55 h (by omega) (by omega)
  · exact block56 h (by omega) (by omega)
  · exact block57 h (by omega) (by omega)
  · exact block58 h (by omega) (by omega)
  · exact block59 h (by omega) (by omega)
  · exact block60 h (by omega) (by omega)
  · exact block61 h (by omega) (by omega)
  · exact block62 h (by omega) (by omega)
  · exact block63 h (by omega) (by omega)

end DefectFinite

theorem OMA.solution : OMA.R_mo_181683_R2.H1 := by
  apply DefectFinite.integerBridge
  intro h d hlo hhi h3
  exact DefectFinite.natCertificate h hlo hhi h3 d
