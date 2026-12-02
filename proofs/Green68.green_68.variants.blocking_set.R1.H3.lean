import OMAReductions.R_Green68_green_68_variants_blocking_set_R1

import Mathlib

/-! Pencils of lines in a finite projective plane. -/


namespace GreenPencil

/-- The quotient by a projective point is a two-dimensional vector space. -/
theorem quotient_points_card (p : ℕ) [Fact p.Prime]
    (x : Projectivization (ZMod p) (Fin 3 → ZMod p)) :
    Nat.card (Projectivization (ZMod p) ((Fin 3 → ZMod p) ⧸ x.submodule)) = p + 1 := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hdim : Module.finrank (ZMod p) ((Fin 3 → ZMod p) ⧸ x.submodule) = 2 := by
    have hrank := x.submodule.finrank_quotient_add_finrank
    rw [x.finrank_submodule, Module.finrank_fin_fun] at hrank
    omega
  rw [Projectivization.card_of_finrank_two _ _ hdim, Nat.card_zmod]

end GreenPencil

namespace GreenPencil

theorem pencil_card_le (p : ℕ) [Fact p.Prime]
    (x : Projectivization (ZMod p) (Fin 3 → ZMod p)) :
    Set.ncard {W : Submodule (ZMod p) (Fin 3 → ZMod p) |
      Module.finrank (ZMod p) W = 2 ∧ x.submodule ≤ W} ≤ p + 1 := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : Finite ((Fin 3 → ZMod p) ⧸ x.submodule) :=
    Finite.of_surjective x.submodule.mkQ x.submodule.mkQ_surjective
  let pencil := {W : Submodule (ZMod p) (Fin 3 → ZMod p) |
    Module.finrank (ZMod p) W = 2 ∧ x.submodule ≤ W}
  have imageRank (W : pencil) :
      Module.finrank (ZMod p) (W.val.map x.submodule.mkQ) = 1 := by
    let f := x.submodule.mkQ.domRestrict W.val
    have hker : LinearMap.ker f = x.submodule.comap W.val.subtype := by
      simp only [f, LinearMap.ker_domRestrict, Submodule.ker_mkQ]
    have hkerRank : Module.finrank (ZMod p) (LinearMap.ker f) = 1 := by
      rw [← Submodule.finrank_map_subtype_eq W.val (LinearMap.ker f),
        hker, Submodule.map_comap_subtype, inf_eq_right.mpr W.property.2]
      exact x.finrank_submodule
    have hdim := (LinearMap.ker f).finrank_quotient_add_finrank
    rw [LinearEquiv.finrank_eq f.quotKerEquivRange, hkerRank, W.property.1] at hdim
    have hrange : LinearMap.range f = W.val.map x.submodule.mkQ :=
      LinearMap.range_domRestrict W.val x.submodule.mkQ
    rw [← hrange]
    omega
  let toPoint (W : pencil) :
      Projectivization (ZMod p) ((Fin 3 → ZMod p) ⧸ x.submodule) :=
    Projectivization.mk'' (W.val.map x.submodule.mkQ) (imageRank W)
  have hInjective : Function.Injective toPoint := by
    intro W U h
    have himages : W.val.map x.submodule.mkQ = U.val.map x.submodule.mkQ := by
      simpa only [toPoint, Projectivization.submodule_mk''] using
        congrArg Projectivization.submodule h
    apply Subtype.ext
    have hcomaps := congrArg (Submodule.comap x.submodule.mkQ) himages
    simpa only [Submodule.comap_map_mkQ, sup_eq_right.mpr W.property.2,
      sup_eq_right.mpr U.property.2] using hcomaps
  change Nat.card pencil ≤ p + 1
  exact (Nat.card_le_card_of_injective toPoint hInjective).trans_eq (quotient_points_card p x)

end GreenPencil

namespace GreenPencil
open scoped BigOperators

theorem covered_le (p : ℕ) [Fact p.Prime]
    (E : Set (Projectivization (ZMod p) (Fin 3 → ZMod p)))
    (L : Set (Submodule (ZMod p) (Fin 3 → ZMod p)))
    (hL : ∀ W ∈ L, Module.finrank (ZMod p) W = 2 ∧ ∃ x ∈ E, x.submodule ≤ W) :
    L.ncard ≤ E.ncard * (p + 1) := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let V := Fin 3 → ZMod p
  let : Finite (Submodule (ZMod p) V) :=
    Finite.of_injective (fun W : Submodule (ZMod p) V => (W : Set V))
      SetLike.coe_injective
  let pencil (x : Projectivization (ZMod p) V) : Set (Submodule (ZMod p) V) :=
    {W | Module.finrank (ZMod p) W = 2 ∧ x.submodule ≤ W}
  have hE : E.Finite := Set.toFinite E
  have hsubset : L ⊆ ⋃ x ∈ E, pencil x := by
    intro W hW
    obtain ⟨hDim, x, hx, hInc⟩ := hL W hW
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, ⟨hDim, hInc⟩⟩⟩
  have hcover := hE.ncard_biUnion_le pencil
  rw [finsum_mem_eq_finite_toFinset_sum _ hE] at hcover
  calc
    L.ncard ≤ (⋃ x ∈ E, pencil x).ncard := Set.ncard_le_ncard hsubset (Set.toFinite _)
    _ ≤ ∑ x ∈ hE.toFinset, (pencil x).ncard := hcover
    _ ≤ ∑ _x ∈ hE.toFinset, (p + 1) :=
      Finset.sum_le_sum fun x _ => by simpa [pencil] using pencil_card_le p x
    _ = E.ncard * (p + 1) := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Set.ncard_eq_toFinset_card E hE]

end GreenPencil

theorem OMA.solution : OMA.R_Green68_green_68_variants_blocking_set_R1.H3 :=
  GreenPencil.covered_le
