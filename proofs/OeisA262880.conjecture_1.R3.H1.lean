import OMAReductions.R_OeisA262880_conjecture_1_R3
import Mathlib

/-!
# Local solubility for the weighted cubes

Over odd prime fields, the square coordinate is kept nonzero. The two
small odd primes use their bijective cube map. At larger primes two
applications of Cauchy–Davenport give all residues, and a correction in
the square coordinate lifts each solution. Powers of two use an odd
square root of 8n + 1 and take the cube coordinates to be zero.
-/

-- Credit: @Ho2ru.

namespace A262880

theorem natural_solution_of_field {q b c n : ℕ} (hq : q.Prime)
    {u x y z : ZMod q} (hu : u ≠ 0)
    (h : u ^ 2 + 8 * (x ^ 3 + (b : ZMod q) * y ^ 3 + (c : ZMod q) * z ^ 3) =
      ((8 * n + 1 : ℕ) : ZMod q)) :
    ∃ U X Y Z : ℕ, U.Coprime q ∧
      Nat.ModEq q (U ^ 2 + 8 * (X ^ 3 + b * Y ^ 3 + c * Z ^ 3)) (8 * n + 1) := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  refine ⟨u.val, x.val, y.val, z.val, ?_, ?_⟩
  · apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have hu0 := (ZMod.natCast_eq_zero_iff u.val q).mpr hd
    rw [ZMod.natCast_zmod_val] at hu0
    exact hu hu0
  · apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    push_cast at h ⊢
    simpa only [ZMod.natCast_zmod_val] using h

private theorem cube_surjective_three : ∀ t : ZMod 3, ∃ x : ZMod 3, x ^ 3 = t := by
  decide +kernel

private theorem cube_surjective_five : ∀ t : ZMod 5, ∃ x : ZMod 5, x ^ 3 = t := by
  decide +kernel

theorem small_odd_base {q b c n : ℕ} (hq : q.Prime) (hsmall : q = 3 ∨ q = 5) :
    ∃ U X Y Z : ℕ, U.Coprime q ∧
      Nat.ModEq q (U ^ 2 + 8 * (X ^ 3 + b * Y ^ 3 + c * Z ^ 3)) (8 * n + 1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hcubes : Function.Surjective (fun t : ZMod q => t ^ 3) := by
    rcases hsmall with rfl | rfl
    · exact cube_surjective_three
    · exact cube_surjective_five
  obtain ⟨x, hx⟩ := hcubes (n : ZMod q)
  change x ^ 3 = (n : ZMod q) at hx
  apply natural_solution_of_field hq (u := 1) (x := x) (y := 0) (z := 0) one_ne_zero
  push_cast
  rw [hx]
  simp
  ring

end A262880

namespace A262880

private theorem two_adic_step (n d u : ℕ) (hu : u.Coprime 2)
    (h : Nat.ModEq (8 * d) (u ^ 2) (8 * n + 1)) :
    ∃ v : ℕ, v.Coprime 2 ∧ Nat.ModEq (16 * d) (v ^ 2) (8 * n + 1) := by
  obtain ⟨w, hw⟩ := Nat.modEq_iff_dvd.mp h
  push_cast at hw
  obtain ⟨s, hs | hs⟩ := Int.even_or_odd' w
  · refine ⟨u, hu, Nat.modEq_iff_dvd.mpr ⟨s, ?_⟩⟩
    push_cast
    rw [hs] at hw
    linear_combination hw
  · obtain ⟨e, he⟩ := Nat.coprime_two_right.mp hu
    refine ⟨u + 4 * d, Nat.coprime_two_right.mpr ?_,
      Nat.modEq_iff_dvd.mpr ⟨s - (e : ℤ) - (d : ℤ), ?_⟩⟩
    · exact ⟨e + 2 * d, by omega⟩
    · have heInt : (u : ℤ) = 2 * (e : ℤ) + 1 := by exact_mod_cast he
      push_cast
      rw [hs, heInt] at hw
      rw [heInt]
      linear_combination hw

/-- Every number congruent to one modulo eight has an odd square root modulo any power of two. -/
theorem two_adic_square (n k : ℕ) :
    ∃ u : ℕ, u.Coprime 2 ∧ Nat.ModEq (2 ^ k) (u ^ 2) (8 * n + 1) := by
  have hbase : Nat.ModEq 8 (1 ^ 2) (8 * n + 1) := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨(n : ℤ), ?_⟩
    push_cast <;> ring
  by_cases hk : k ≤ 3
  · have hdiv : (2 : ℕ) ^ k ∣ 8 := pow_dvd_pow 2 hk
    exact ⟨1, by decide, Nat.ModEq.of_dvd hdiv hbase⟩
  have lift : ∀ j : ℕ, ∃ u : ℕ, u.Coprime 2 ∧
      Nat.ModEq (8 * 2 ^ j) (u ^ 2) (8 * n + 1) := by
    intro j
    induction j with
    | zero =>
      exact ⟨1, by decide, by simpa only [pow_zero, mul_one] using hbase⟩
    | succ j ih =>
      obtain ⟨u, hu, hm⟩ := ih
      have hnext : (8 : ℕ) * 2 ^ (j + 1) = 16 * 2 ^ j := by
        rw [pow_succ]
        ring
      rw [hnext]
      exact two_adic_step n (2 ^ j) u hu hm
  have hmod : (8 : ℕ) * 2 ^ (k - 3) = 2 ^ k := by
    calc
      _ = (2 : ℕ) ^ 3 * 2 ^ (k - 3) := by norm_num
      _ = 2 ^ (3 + (k - 3)) := (pow_add _ _ _).symm
      _ = _ := by rw [show 3 + (k - 3) = k by omega]
  obtain ⟨u, hu, hm⟩ := lift (k - 3)
  rw [hmod] at hm
  exact ⟨u, hu, hm⟩

end A262880

namespace A262880

/-- Correct a unit solution modulo `m` by adding a multiple of `m`. -/
private theorem lift_odd_step {q m v A B : ℕ} (hq : q.Prime) (hqTwo : q ≠ 2)
    (hm : q ∣ m) (hv : v.Coprime q) (h : Nat.ModEq m (v ^ 2 + A) B) :
    ∃ w : ℕ, w.Coprime q ∧ Nat.ModEq (m * q) (w ^ 2 + A) B := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr⟩ := Nat.modEq_iff_dvd.mp h
  have hvNonzero : (v : ZMod q) ≠ 0 := by
    intro hvZero
    exact (hq.coprime_iff_not_dvd.mp hv.symm) ((ZMod.natCast_eq_zero_iff v q).mp hvZero)
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hzero
    have hdvd : q ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using hzero)
    exact hqTwo ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd)
  let coefficient : ZMod q := 2 * (v : ZMod q)
  have hc : coefficient ≠ 0 := mul_ne_zero htwo hvNonzero
  let t : ℕ := ((r : ZMod q) / coefficient).val
  have ht : (t : ZMod q) = (r : ZMod q) / coefficient := ZMod.natCast_zmod_val _
  have hsolve : (2 : ZMod q) * (v : ZMod q) * (t : ZMod q) = (r : ZMod q) := by
    change coefficient * (t : ZMod q) = (r : ZMod q)
    rw [ht, mul_comm]
    exact div_mul_cancel₀ _ hc
  have hcast : ((2 * (v : ℤ) * (t : ℤ) : ℤ) : ZMod q) = (r : ZMod q) := by
    push_cast
    exact hsolve
  obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (2 * (v : ℤ) * (t : ℤ)) r q).mp hcast
  let w := v + m * t
  have hmZero : (m : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff m q).mpr hm
  have hw : (w : ZMod q) = (v : ZMod q) := by
    simp only [w, Nat.cast_add, Nat.cast_mul, hmZero, zero_mul, add_zero]
  have hwCoprime : w.Coprime q := by
    refine ((hq.coprime_iff_not_dvd).mpr ?_).symm
    intro hdvd
    have hzero := (ZMod.natCast_eq_zero_iff w q).mpr hdvd
    rw [hw] at hzero
    exact hvNonzero hzero
  refine ⟨w, hwCoprime, Nat.modEq_iff_dvd.mpr ?_⟩
  obtain ⟨j, hj⟩ := hm
  have hmInt : (m : ℤ) = (q : ℤ) * (j : ℤ) := by exact_mod_cast hj
  refine ⟨s - (j : ℤ) * (t : ℤ) ^ 2, ?_⟩
  dsimp only [w]
  push_cast at hr ⊢
  calc
    _ = ((B : ℤ) - ((v : ℤ) ^ 2 + (A : ℤ))) -
        (m : ℤ) * (2 * (v : ℤ) * (t : ℤ) + (m : ℤ) * (t : ℤ) ^ 2) := by ring
    _ = (m : ℤ) * (r - 2 * (v : ℤ) * (t : ℤ)) - (m : ℤ) * (m : ℤ) * (t : ℤ) ^ 2 := by
      rw [hr]
      ring
    _ = _ := by
      rw [hs, hmInt]
      ring

/-- A unit solution modulo an odd prime lifts to every power with the same offset `A`. -/
theorem lift_odd {q u A B : ℕ} (hq : q.Prime) (hqTwo : q ≠ 2) (hu : u.Coprime q)
    (h : Nat.ModEq q (u ^ 2 + A) B) (k : ℕ) :
    ∃ v : ℕ, v.Coprime q ∧ Nat.ModEq (q ^ k) (v ^ 2 + A) B := by
  induction k with
  | zero => exact ⟨u, hu, by simp only [pow_zero, Nat.ModEq, Nat.mod_one]⟩
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨u, hu, by simpa only [Nat.zero_add, pow_one] using h⟩
      · obtain ⟨v, hv, hmod⟩ := ih
        rw [pow_succ]
        exact lift_odd_step hq hqTwo (dvd_pow_self q hk.ne') hv hmod

end A262880

namespace A262880

open Finset
open scoped Pointwise Polynomial

private theorem power_image_card_bound {q : ℕ} [Fact q.Prime]
    (s : Finset (ZMod q)) (d : ℕ) (hd : 0 < d) :
    s.card ≤ d * (s.image (fun x => x ^ d)).card := by
  apply Finset.card_le_mul_card_image s d
  intro a _
  let P : (ZMod q)[X] := Polynomial.X ^ d
  have hP : 0 < P.degree := by
    simpa only [P, Polynomial.degree_X_pow, Nat.cast_pos] using hd
  calc
    (s.filter (fun x => x ^ d = a)).card ≤ (P - Polynomial.C a).roots.toFinset.card := by
      apply Finset.card_le_card
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots_sub_C hP]
      simpa [P] using (Finset.mem_filter.mp hx).2
    _ ≤ (P - Polynomial.C a).roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots_sub_C' hP
    _ = d := by simp [P]

private theorem scaled_cube_card {q : ℕ} [Fact q.Prime] [NeZero q]
    (c : ZMod q) (hc : c ≠ 0) :
    q + 2 ≤ 3 * ((Finset.univ : Finset (ZMod q)).image (fun x => c * x ^ 3)).card := by
  let nz : Finset (ZMod q) := Finset.univ.erase 0
  let cubes : Finset (ZMod q) := Finset.univ.image (fun x => x ^ 3)
  have hnz : nz.card = q - 1 := by
    simp [nz, Finset.card_erase_of_mem, ZMod.card]
  have hcubes : cubes = insert 0 (nz.image (fun x => x ^ 3)) := by
    have hfill : insert (0 : ZMod q) nz = Finset.univ :=
      Finset.insert_erase (Finset.mem_univ _)
    calc
      cubes = (insert 0 nz).image (fun x => x ^ 3) := by rw [hfill]
      _ = _ := by simp only [Finset.image_insert, zero_pow (by decide : (3 : ℕ) ≠ 0)]
  have hmissing : (0 : ZMod q) ∉ nz.image (fun x => x ^ 3) := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
    exact pow_ne_zero 3 (Finset.ne_of_mem_erase hx) hx0
  have hcard : q + 2 ≤ 3 * cubes.card := by
    have h := power_image_card_bound nz 3 (by decide)
    rw [hnz] at h
    rw [hcubes, Finset.card_insert_of_notMem hmissing]
    omega
  have hscale : ((Finset.univ : Finset (ZMod q)).image (fun x => c * x ^ 3)).card =
      cubes.card := by
    change ((Finset.univ : Finset (ZMod q)).image
      ((fun z : ZMod q => c * z) ∘ (fun x => x ^ 3))).card = cubes.card
    rw [← Finset.image_image]
    exact Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hc h)
  rwa [hscale]

/-- Over a prime field with at least seven elements, two cube terms and a nonzero
square represent every element when both cube coefficients are nonzero. -/
theorem field_cover {q b n : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) (hb : ¬q ∣ b) :
    ∃ u x y : ZMod q, u ≠ 0 ∧
      u ^ 2 + 8 * (x ^ 3 + (b : ZMod q) * y ^ 3) = ((8 * n + 1 : ℕ) : ZMod q) := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  let A : Finset (ZMod q) := (Finset.univ.erase 0).image (fun u => u ^ 2)
  let B : Finset (ZMod q) := Finset.univ.image (fun x => 8 * x ^ 3)
  let C : Finset (ZMod q) := Finset.univ.image (fun y => 8 * (b : ZMod q) * y ^ 3)
  have hb0 : (b : ZMod q) ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff b q).mp h)
  have h80 : (8 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 ^ 3 := (ZMod.natCast_eq_zero_iff 8 q).mp h
    have hq2 := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow hd)
    omega
  have hA : q - 1 ≤ 2 * A.card := by
    have h := power_image_card_bound (Finset.univ.erase (0 : ZMod q)) 2 (by decide)
    simpa [A, Finset.card_erase_of_mem, ZMod.card] using h
  have hB : q + 2 ≤ 3 * B.card := scaled_cube_card 8 h80
  have hC : q + 2 ≤ 3 * C.card := scaled_cube_card _ (mul_ne_zero h80 hb0)
  have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBn : B.Nonempty := Finset.card_pos.mp (by omega)
  have hCn : C.Nonempty := Finset.card_pos.mp (by omega)
  have hBC := ZMod.cauchy_davenport hq hBn hCn
  have hsize : q ≤ A.card + (B + C).card - 1 := by
    by_cases h : q ≤ B.card + C.card - 1
    · rw [min_eq_left h] at hBC
      have hpos := Finset.card_pos.mpr hAn
      omega
    · rw [min_eq_right (by omega)] at hBC
      omega
  have hABC := ZMod.cauchy_davenport hq hAn (hBn.add hCn)
  rw [min_eq_left hsize] at hABC
  have hupper : (A + (B + C)).card ≤ q := by
    simpa only [ZMod.card] using Finset.card_le_univ (A + (B + C))
  have huniv : A + (B + C) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card]
    exact hupper.antisymm hABC
  have hm : ((8 * n + 1 : ℕ) : ZMod q) ∈ A + (B + C) := by
    rw [huniv]
    exact Finset.mem_univ _
  obtain ⟨a, ha, v, hv, he⟩ := Finset.mem_add.mp hm
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.mem_add.mp hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hd
  refine ⟨u, x, y, Finset.ne_of_mem_erase hu, ?_⟩
  calc
    _ = u ^ 2 + (8 * x ^ 3 + 8 * (b : ZMod q) * y ^ 3) := by ring
    _ = _ := by
      rw [hcd]
      exact he

end A262880
namespace A262880

private theorem listed_gcd_bounds :
    ∀ bc ∈ OeisA262880.pairs1, 0 < bc.1.gcd bc.2 ∧ bc.1.gcd bc.2 ≤ 3 := by
  decide +kernel

private theorem listed_unit {bc : ℕ × ℕ} (hbc : bc ∈ OeisA262880.pairs1)
    {q : ℕ} (h7 : 7 ≤ q) : ¬ q ∣ bc.1 ∨ ¬ q ∣ bc.2 := by
  by_cases hb : q ∣ bc.1
  · right
    intro hc
    have hg := listed_gcd_bounds bc hbc
    have hq := Nat.le_of_dvd hg.1 (Nat.dvd_gcd hb hc)
    omega
  · exact Or.inl hb

private theorem odd_base {bc : ℕ × ℕ} (hbc : bc ∈ OeisA262880.pairs1)
    {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (n : ℕ) :
    ∃ u x y z : ℕ, u.Coprime q ∧
      Nat.ModEq q (u ^ 2 + 8 * (x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3)) (8 * n + 1) := by
  by_cases h7 : 7 ≤ q
  · rcases listed_unit hbc h7 with hb | hc
    · obtain ⟨u, x, y, hu, h⟩ := field_cover (n := n) hq h7 hb
      exact natural_solution_of_field hq (u := u) (x := x) (y := y) (z := 0) hu (by simpa using h)
    · obtain ⟨u, x, z, hu, h⟩ := field_cover (n := n) hq h7 hc
      exact natural_solution_of_field hq (u := u) (x := x) (y := 0) (z := z) hu (by simpa using h)
  · have hOdd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left h2
    have hLt : 2 ≤ q := hq.two_le
    have hSmall : q = 3 ∨ q = 5 := by omega
    exact small_odd_base hq hSmall

end A262880

theorem OMA.solution : OMA.R_OeisA262880_conjecture_1_R3.H1 := by
  intro bc hbc n q hq k
  by_cases h2 : q = 2
  · subst q
    obtain ⟨u, hu, h⟩ := A262880.two_adic_square n k
    exact ⟨u, 0, 0, 0, hu, by simpa using h⟩
  · obtain ⟨u, x, y, z, hu, h⟩ := A262880.odd_base hbc hq h2 n
    obtain ⟨v, hv, hLift⟩ := A262880.lift_odd hq h2 hu h k
    exact ⟨v, x, y, z, hv, hLift⟩
