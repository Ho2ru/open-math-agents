import OMAStatements.S_mo_377307

/-!
# Odd intersections with congruent copies of an even planar set

A coloring of the plane meeting each copy oddly gives a system of translation
equations over the field of two elements. A valuation on the group algebra
would give a covering of the unit circle by finitely many complex multiples
of a proper rational subspace. We exclude such a covering by interpolation
along rotations. The equations then force periods of every direction at a
fixed positive length, hence a constant coloring.

The problem was posed by Dömötör Pálvölgyi on MathOverflow, question 377307.
-/

noncomputable section

/-! ## Preliminaries and the unit circle -/

section

namespace OddSteinhaus

abbrev scalarField : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)

abbrev Scalar := ↥scalarField

def scalarI : Scalar := ⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (by simp)⟩

@[simp] theorem coe_scalarI : (scalarI : ℂ) = Complex.I := rfl

def Cover {n : ℕ} (H : Submodule Scalar ℂ) (d : Fin n → ℂ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∃ j, d j * u ∈ H

end OddSteinhaus

end

section

namespace OddSteinhaus

theorem exists_scaled_sum_units (z : ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ z = (N:ℂ)*(a+b) := by
  by_cases hz : z = 0
  · exact ⟨1, by decide, 1, -1, by simp, by simp, by simp [hz]⟩
  obtain ⟨N, hn⟩ := exists_nat_gt ‖z‖
  have hn0 : (0:ℝ) < N := lt_of_le_of_lt (norm_nonneg z) hn
  let x : ℝ := ‖z‖ / (2*N)
  let y : ℝ := Real.sqrt (1-x^2)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 := by dsimp [x]; apply (div_le_iff₀ (by positivity)).2; linarith
  have hy : y^2 = 1-x^2 := Real.sq_sqrt (by nlinarith)
  have norm1 (s : ℝ) (hs : s^2 = y^2) : ‖(⟨x,s⟩ : ℂ)‖ = 1 := by
    have h := Complex.normSq_eq_norm_sq (⟨x,s⟩ : ℂ)
    simp only [Complex.normSq_apply] at h
    nlinarith [norm_nonneg (⟨x,s⟩ : ℂ)]
  have hsum : (N:ℂ)*((⟨x,y⟩ : ℂ)+(⟨x,-y⟩ : ℂ)) = (‖z‖:ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re, x]
      field_simp
      ring
    · simp [Complex.mul_im]
  let u := z/(‖z‖:ℂ)
  have hu : ‖u‖ = 1 := by simp [u, hz]
  refine ⟨N, by exact_mod_cast hn0, u*⟨x,y⟩, u*⟨x,-y⟩,
    by rw [norm_mul, hu, norm1 _ rfl, one_mul],
    by rw [norm_mul, hu, norm1 _ (by ring), one_mul], ?_⟩
  rw [← mul_add, mul_left_comm, hsum]
  simp [u, hz]
end OddSteinhaus

end

/-! ## Passage from rational subspaces to Gaussian-rational subspaces -/

section

namespace OddSteinhaus

private theorem gaussian_repr (a : Scalar) :
    ∃ p q : ℚ, (a:ℂ) = (p:ℂ)+(q:ℂ)*Complex.I := by
  have ha : (a:ℂ) ∈ Algebra.adjoin ℚ ({Complex.I} : Set ℂ) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic Complex.isIntegral_rat_I.isAlgebraic]
    exact a.property
  generalize hz : (a:ℂ) = z at ha ⊢
  clear hz
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    simp only [Set.mem_singleton_iff] at hz
    exact ⟨0,1, by simp [hz]⟩
  | algebraMap r => exact ⟨r,0,by simp⟩
  | add x y hx hy ix iy =>
    obtain ⟨p,q,rfl⟩ := ix
    obtain ⟨s,t,rfl⟩ := iy
    exact ⟨p+s,q+t,by push_cast; ring⟩
  | mul x y hx hy ix iy =>
    obtain ⟨p,q,rfl⟩ := ix
    obtain ⟨s,t,rfl⟩ := iy
    refine ⟨p*s-q*t,p*t+q*s,?_⟩
    push_cast
    linear_combination (norm := ring_nf) ((q:ℂ)*t) * Complex.I_sq

def gaussianPart (H : Submodule ℚ ℂ) : Submodule Scalar ℂ where
  carrier := {x | ∀ a : Scalar, (a:ℂ)*x ∈ H}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy a; rw [mul_add]; exact H.add_mem (hx a) (hy a)
  smul_mem' := by
    intro s x hx a
    simpa [Algebra.smul_def, mul_assoc] using hx (a*s)

private theorem both_mem_part {H : Submodule ℚ ℂ} {x : ℂ}
    (h₁ : x ∈ H) (h₂ : Complex.I*x ∈ H) : x ∈ gaussianPart H := by
  intro a
  obtain ⟨p,q,h⟩ := gaussian_repr a
  rw [h, add_mul, mul_assoc]
  exact H.add_mem (H.smul_mem p h₁) (H.smul_mem q h₂)

private def circlePoint (t : ℚ) : ℂ :=
  ((1-(t:ℂ)^2) + (2*(t:ℂ))*Complex.I) / (1+(t:ℂ)^2)

private theorem norm_circlePoint (t : ℚ) : ‖circlePoint t‖ = 1 := by
  let s : ℝ := t
  have hs : (0:ℝ) < 1+s^2 := by positivity
  have hn : ‖((1-(t:ℂ)^2) + (2*(t:ℂ))*Complex.I)‖ = 1+s^2 := by
    have he := Complex.normSq_eq_norm_sq ((1-(t:ℂ)^2) + (2*(t:ℂ))*Complex.I)
    have er : (((1-(t:ℂ)^2) + (2*(t:ℂ))*Complex.I)).re = 1-s^2 := by simp [s, pow_two]
    have ei : (((1-(t:ℂ)^2) + (2*(t:ℂ))*Complex.I)).im = 2*s := by simp [s, pow_two]
    rw [Complex.normSq_apply, er, ei] at he
    nlinarith [norm_nonneg ((1-(t:ℂ)^2) + (2*(t:ℂ))*Complex.I)]
  have hden : (1+(t:ℂ)^2) = ((1+s^2:ℝ):ℂ) := by simp [s]
  rw [circlePoint, norm_div, hn, hden, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_self hs.ne']

private theorem clear_circle {H : Submodule ℚ ℂ} {x : ℂ} (t : ℚ)
    (ht : circlePoint t*x ∈ H) :
    ((1-(t:ℂ)^2)*x + (2*(t:ℂ))*(Complex.I*x)) ∈ H := by
  have hn : (0:ℚ) < 1+t^2 := by positivity
  have hn' : (1+(t:ℂ)^2) ≠ 0 := by exact_mod_cast hn.ne'
  convert H.smul_mem (1+t^2) ht using 1
  change _ = ((↑(1+t^2 : ℚ) : ℂ)*(circlePoint t*x))
  push_cast
  unfold circlePoint
  field_simp

theorem gaussian_cover {n : ℕ} (d : Fin n → ℂ) (H : Submodule ℚ ℂ)
    (hc : ∀ u : ℂ, ‖u‖ = 1 → ∃ j, d j * u ∈ H) : Cover (gaussianPart H) d := by
  classical
  intro u hu
  have sel (m : ℕ) : ∃ j, circlePoint (m+1) * (d j*u) ∈ H := by
    obtain ⟨j,hj⟩ := hc (circlePoint (m+1)*u) (by simp [hu, norm_circlePoint])
    exact ⟨j,by convert hj using 1; ring⟩
  choose f hf using sel
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  let s : ℚ := i+1
  let t : ℚ := j+1
  let x := d (f i)*u
  have h₁ := clear_circle (H:=H) (x:=x) s (hf i)
  have h₂ := clear_circle (H:=H) (x:=x) t (by simpa only [t, x, heq] using hf j)
  have hst : s ≠ t := by dsimp [s,t]; exact_mod_cast (show i+1 ≠ j+1 by omega)
  have hp : (0:ℚ) < 1+s*t := by dsimp [s,t]; positivity
  let D : ℚ := (1-s^2)*(2*t) - (1-t^2)*(2*s)
  have hD : D ≠ 0 := by
    have hh : D = 2*(t-s)*(1+s*t) := by dsimp [D]; ring
    rw [hh]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hst.symm)) hp.ne'
  have hx : (D:ℂ)*x ∈ H := by
    convert H.sub_mem (H.smul_mem (2*t) h₁) (H.smul_mem (2*s) h₂) using 1
    change (D:ℂ)*x = (↑(2*t:ℚ):ℂ)*_ - (↑(2*s:ℚ):ℂ)*_
    dsimp [D]; push_cast; ring
  have hix : (D:ℂ)*(Complex.I*x) ∈ H := by
    convert H.sub_mem (H.smul_mem (1-s^2) h₂) (H.smul_mem (1-t^2) h₁) using 1
    change (D:ℂ)*(Complex.I*x) = (↑(1-s^2:ℚ):ℂ)*_ - (↑(1-t^2:ℚ):ℂ)*_
    dsimp [D]; push_cast; ring
  have cancel (v : ℂ) (hv : (D:ℂ)*v ∈ H) : v ∈ H := by
    have hm := H.smul_mem D⁻¹ hv
    change (↑(D⁻¹):ℂ)*((D:ℂ)*v) ∈ H at hm
    simpa [← mul_assoc, hD] using hm
  exact ⟨f i, both_mem_part (cancel _ hx) (cancel _ hix)⟩

end OddSteinhaus

end

/-! ## Stability of one of the two exponent tails -/

section

open Filter
namespace OddSteinhaus

def tail (H : Submodule Scalar ℂ) (z : ℂ) : Submodule Scalar ℂ where
  carrier := {x | ∀ᶠ m : ℤ in atTop, x * z ^ m ∈ H}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy] with m hm hn
    rw [add_mul]
    exact H.add_mem hm hn
  smul_mem' := by
    intro a x hx
    filter_upwards [hx] with m h
    rw [smul_mul_assoc]
    exact H.smul_mem a h

def Stable (H : Submodule Scalar ℂ) (w : ℂ) : Prop := ∀ x ∈ H, w * x ∈ H

theorem tail_preserves {H : Submodule Scalar ℂ} {z w : ℂ} (h : Stable H w) :
    Stable (tail H z) w := by
  intro x hx
  change ∀ᶠ m : ℤ in atTop, w * x * z ^ m ∈ H
  change ∀ᶠ m : ℤ in atTop, x * z ^ m ∈ H at hx
  filter_upwards [hx] with m hm
  simpa only [mul_assoc] using h _ hm

theorem tail_shift (H : Submodule Scalar ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    Stable (tail H z) (z ^ k) := by
  intro x hx
  change ∀ᶠ m : ℤ in atTop, z ^ k * x * z ^ m ∈ H
  change ∀ᶠ m : ℤ in atTop, x * z ^ m ∈ H at hx
  obtain ⟨b, hb⟩ := eventually_atTop.mp hx
  apply eventually_atTop.mpr
  refine ⟨b-k, fun m hm => ?_⟩
  have h := hb (k+m) (by omega)
  rw [zpow_add₀ hz] at h
  convert h using 1
  ring

private theorem finite_seq_difference_impossible {F V : Type*} [AddCommGroup V]
    (f : F → ℤ → V) (hf : ∀ x, {k | f x k ≠ 0}.Finite)
    (hd : ∀ x, ∃ y, ∀ k, f x k = f y (k+1) - f y k) : ∀ x k, f x k = 0 := by
  classical
  by_contra! hn
  obtain ⟨x, k, h⟩ := hn
  let E (n : ℕ) : Prop := ∃ (y : F) (b : ℤ), (∃ j, f y j ≠ 0) ∧
    ∀ j, f y j ≠ 0 → b ≤ j ∧ j ≤ b + n
  have hE : ∃ n, E n := by
    let s := (hf x).toFinset
    have hs : s.Nonempty := ⟨k, by simpa [s] using h⟩
    let a := s.min' hs
    let b := s.max' hs
    have hab : a ≤ b := s.min'_le _ (s.max'_mem hs)
    refine ⟨(b-a).toNat, x, a, ⟨k,h⟩, ?_⟩
    intro j hj
    have hj' : j ∈ s := by simpa [s] using hj
    have h₁ := s.min'_le _ hj'
    have h₂ := s.le_max' _ hj'
    change a ≤ j at h₁
    change j ≤ b at h₂
    omega
  let n := Nat.find hE
  obtain ⟨x₀,b, ⟨j,hj⟩, hb⟩ := Nat.find_spec hE
  obtain ⟨y,hy⟩ := hd x₀
  let s := (hf y).toFinset
  have hs : s.Nonempty := by
    by_contra! hs
    have h₁ : f y (j+1) = 0 := by
      simpa [s] using (show j+1 ∉ s by simp [hs])
    have h₂ : f y j = 0 := by
      simpa [s] using (show j ∉ s by simp [hs])
    simp [hy, h₁, h₂] at hj
  let lo := s.min' hs
  let hi := s.max' hs
  have hlo : f y lo ≠ 0 := by simpa [s] using s.min'_mem hs
  have hhi : f y hi ≠ 0 := by simpa [s] using s.max'_mem hs
  have hprev : f y (lo-1) = 0 := by
    by_contra h
    have hx : lo-1 ∈ s := by simpa [s] using h
    have : lo ≤ lo-1 := s.min'_le _ hx
    omega
  have hnext : f y (hi+1) = 0 := by
    by_contra h
    have hx : hi+1 ∈ s := by simpa [s] using h
    have : hi+1 ≤ hi := s.le_max' _ hx
    omega
  have hglo : f x₀ (lo-1) ≠ 0 := by simpa [hy, hprev] using hlo
  have hghi : f x₀ hi ≠ 0 := by simpa [hy, hnext] using hhi
  have hbl := (hb _ hglo).1
  have hbh := (hb _ hghi).2
  have hle : lo ≤ hi := s.min'_le _ (s.max'_mem hs)
  change hi ≤ b + n at hbh
  have hnpos : 0 < n := by omega
  have hsmall : E (n-1) := by
    refine ⟨y, b+1, ⟨lo,hlo⟩, ?_⟩
    intro i hi'
    have his : i ∈ s := by simpa [s] using hi'
    have h₁ : lo ≤ i := s.min'_le _ his
    have h₂ : i ≤ hi := s.le_max' _ his
    omega
  have := Nat.find_min' hE hsmall
  change n ≤ n-1 at this
  omega

theorem tail_or_inv_proper {H : Submodule Scalar ℂ} (hH : H ≠ ⊤) {z : ℂ} (hz : z ≠ 0) :
    tail H z ≠ ⊤ ∨ tail H z⁻¹ ≠ ⊤ := by
  classical
  by_cases hzone : z = 1
  · subst z
    left
    intro he
    apply hH
    apply top_unique
    intro x _
    have hm : x ∈ tail H 1 := by rw [he]; trivial
    change ∀ᶠ m : ℤ in atTop, x * (1:ℂ)^m ∈ H at hm
    obtain ⟨k,hk⟩ := hm.exists
    simpa using hk
  by_contra! both
  obtain ⟨h₁,h₂⟩ := both
  let f (x : ℂ) (k : ℤ) := H.mkQ (x*z^k)
  have hfinite (x : ℂ) : {k | f x k ≠ 0}.Finite := by
    have hp : x ∈ tail H z := by rw [h₁]; trivial
    have hn : x ∈ tail H z⁻¹ := by rw [h₂]; trivial
    obtain ⟨a,ha⟩ := eventually_atTop.mp hp
    obtain ⟨b,hb⟩ := eventually_atTop.mp hn
    refine (Set.finite_Icc (-b) a).subset ?_
    intro i hi
    have hi' : x*z^i ∉ H := by simpa [f] using hi
    constructor
    · by_contra! h
      have h' := hb (-i) (by omega)
      apply hi'
      simpa using h'
    · by_contra! h
      exact hi' (ha i (by omega))
  have hdiff (x : ℂ) : ∃ y, ∀ k, f x k = f y (k+1) - f y k := by
    refine ⟨x/(z-1), fun k => ?_⟩
    unfold f
    rw [← map_sub]
    congr 1
    rw [zpow_add₀ hz, zpow_one]
    field_simp [sub_ne_zero.mpr hzone]
  have hall := finite_seq_difference_impossible f hfinite hdiff
  apply hH
  apply top_unique
  intro x _
  simpa [f] using hall x 0

end OddSteinhaus

end

/-! ## Finite homogeneous collections of indices -/

section

open Filter
namespace OddSteinhaus

def UF : Ultrafilter ℕ := Ultrafilter.of atTop

theorem UF_above (b : ℕ) : ∀ᶠ i in UF, b < i :=
  (eventually_gt_atTop b).filter_mono (Ultrafilter.of_le _)

private def nested (p : Finset ℕ → Prop) : ℕ → Finset ℕ → Prop
  | 0, s => p s
  | k+1, s => ∀ᶠ i in UF, nested p k (insert i s)

private theorem nested_some {β : Type*} [Finite β] (c : Finset ℕ → β) (k : ℕ)
    (s : Finset ℕ) : ∃ j, nested (fun t => c t = j) k s := by
  induction k generalizing s with
  | zero => exact ⟨c s,rfl⟩
  | succ k ih =>
    exact (Ultrafilter.eventually_exists_iff (f := UF)).1 (Eventually.of_forall fun i => ih (insert i s))

private def ready (r : ℕ) (p : Finset ℕ → Prop) (s : Finset ℕ) : Prop :=
  ∀ t ⊆ s, t.card ≤ r → nested p (r-t.card) t

private theorem ready_empty {p : Finset ℕ → Prop} {r : ℕ} (hp : nested p r ∅) :
    ready r p ∅ := by
  intro t ht _
  have hz := Finset.subset_empty.mp ht
  simpa [hz] using hp

private theorem ready_step {r : ℕ} {p : Finset ℕ → Prop} {s : Finset ℕ}
    (hr : ready r p s) : ∀ᶠ i in UF, i ∉ s ∧ ready r p (insert i s) := by
  classical
  have hnew : ∀ᶠ i in UF, i ∉ s := by
    filter_upwards [UF_above (s.sup id)] with i hi hs
    have h := Finset.le_sup (f := id) hs
    simp only [id_eq] at h
    omega
  have hall : ∀ᶠ i in UF, ∀ t ∈ s.powerset, t.card < r →
      nested p (r-(t.card+1)) (insert i t) := by
    rw [eventually_all_finset]
    intro t ht
    by_cases h : t.card < r
    · have hh := hr t (Finset.mem_powerset.mp ht) (Nat.le_of_lt h)
      have he : r-t.card = (r-(t.card+1))+1 := by omega
      rw [he] at hh
      exact hh.mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ hp => False.elim (h hp)
  filter_upwards [hnew,hall] with i hi hstep
  refine ⟨hi, ?_⟩
  intro t hts hcard
  by_cases ht : i ∈ t
  · have hsub : t.erase i ⊆ s := by
      intro j hj
      have hmem := hts (Finset.mem_of_mem_erase hj)
      exact (Finset.mem_insert.mp hmem).resolve_left (Finset.ne_of_mem_erase hj)
    have hsize := Finset.card_erase_add_one ht
    have h' := hstep (t.erase i) (Finset.mem_powerset.mpr hsub) (by omega)
    rwa [hsize, Finset.insert_erase ht] at h'
  · apply hr t _ hcard
    intro j hj
    exact (Finset.mem_insert.mp (hts hj)).resolve_left (fun he => ht (he ▸ hj))

private theorem extend_ready {r : ℕ} {p : Finset ℕ → Prop} (s : Finset ℕ)
    (hs : ready r p s) (n : ℕ) :
    ∃ t : Finset ℕ, s ⊆ t ∧ t.card = s.card + n ∧ ready r p t := by
  induction n with
  | zero => exact ⟨s, Finset.Subset.rfl, by simp, hs⟩
  | succ n ih =>
    obtain ⟨t,hst,hc,ht⟩ := ih
    obtain ⟨i,hi,hready⟩ := (ready_step ht).exists
    refine ⟨insert i t, hst.trans (Finset.subset_insert _ _), ?_, hready⟩
    rw [Finset.card_insert_of_notMem hi, hc]
    omega

theorem uniform_cliques {β : Type*} [Finite β] (c : Finset ℕ → β) (r : ℕ) :
    ∃ j, ∀ᶠ i in UF, ∃ s : Finset ℕ, s.card = r+1 ∧ i ∈ s ∧
      ∀ t ⊆ s, t.card = r → c t = j := by
  classical
  obtain ⟨j,hj⟩ := nested_some c r ∅
  refine ⟨j, ?_⟩
  filter_upwards [ready_step (ready_empty hj)] with i hi
  have hri : ready r (fun t => c t = j) {i} := by simpa using hi.2
  obtain ⟨s,hs,hc,hready⟩ := extend_ready {i} hri r
  refine ⟨s, by simpa [Nat.add_comm] using hc, hs (by simp), ?_⟩
  intro t ht htcard
  have h := hready t ht (Nat.le_of_eq htcard)
  simpa [htcard, nested] using h

end OddSteinhaus

end

/-! ## Rational interpolation on collections of fixed cardinality -/

section

open scoped BigOperators Polynomial
open Polynomial Finset

namespace OddSteinhaus

private def rootMask {F : Type*} [Field F] (s : Finset ℕ) (a : ℕ → F) : F[X] :=
  ∏ i ∈ s, (X - C (a i))

private theorem mask_monic {F : Type*} [Field F] (s : Finset ℕ) (a : ℕ → F) :
    (rootMask s a).Monic := monic_prod_X_sub_C a s

private theorem mask_deg {F : Type*} [Field F] (s : Finset ℕ) (a : ℕ → F) :
    (rootMask s a).degree = (s.card : ℕ) := by
  rw [degree_eq_natDegree (mask_monic s a).ne_zero]
  simp [rootMask]

private theorem mask_top {F : Type*} [Field F] (s : Finset ℕ) (a : ℕ → F) :
    (rootMask s a).coeff s.card = 1 := by
  simpa [rootMask] using (mask_monic s a).coeff_natDegree

private theorem expand_low {F : Type*} [Field F] (s : Finset ℕ) (b : ℕ → F)
    (hb : Function.Injective b) (P : F[X]) (hP : P.degree < s.card) :
    ∃ k : ℕ → F, P = ∑ i ∈ s, C (k i) * rootMask (s.erase i) b := by
  classical
  let k (i : ℕ) := P.eval (b i) * ∏ j ∈ s.erase i, (b i-b j)⁻¹
  refine ⟨k, ?_⟩
  rw [Lagrange.eq_interpolate hb.injOn hP]
  change (∑ i ∈ s, C ((P.eval (b i))) * Lagrange.basis s b i) = _
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, k, rootMask,
    map_prod, map_mul, mul_assoc]

/-- Polynomial combination for the homogeneous r-subsets of any chosen r+1 indices. -/
private theorem mask_combination {F : Type*} [Field F] (s : Finset ℕ) (a : ℕ → F)
    (c : F) (hc : c ≠ 0) (ha : Function.Injective a) (r j : ℕ)
    (hs : s.card = r+1) (hj : j∈s) :
    ∃ w : ℕ → F,
      rootMask s a - C ((r:F)*c) * rootMask (s.erase j) a =
      ∑ i ∈ s, C (w i) * ((X-C (a i)) * rootMask (s.erase i) (fun n => a n+c)) := by
  classical
  let b (n:ℕ) := a n+c
  let P := rootMask s a - rootMask s b - C ((r:F)*c) * rootMask (s.erase j) a
  have hpos : 0 < s.card := by omega
  have her (i : ℕ) (hi : i∈s) : (s.erase i).card = r := by rw [Finset.card_erase_of_mem hi, hs]; omega
  have hlow : P.degree < (s.card:ℕ) := by
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · have h := degree_sub_lt_left ((mask_deg s a).trans (mask_deg s b).symm)
          (mask_monic s a).ne_zero ((mask_monic s a).trans (mask_monic s b).symm)
      simpa only [mask_deg] using h
    · by_cases hz : (r:F)*c = 0
      · simp [hz]
      · rw [degree_C_mul hz, mask_deg, her j hj, hs]
        exact_mod_cast Nat.lt_succ_self r
  have hb : Function.Injective b := fun i j h => ha (add_right_cancel h)
  obtain ⟨k,hk⟩ := expand_low s b hb P hlow
  have coeffP : P.coeff r = c := by
    have ht (v : ℕ → F) : (rootMask s v).coeff r = -∑ n ∈ s, v n := by
      have hh := prod_X_sub_C_coeff_card_pred s v hpos
      rwa [show s.card-1=r by omega] at hh
    have he := mask_top (s.erase j) a
    rw [her j hj] at he
    simp only [P, coeff_sub, coeff_C_mul, ht, he, mul_one, b, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, hs, Nat.cast_add, Nat.cast_one]
    ring
  have hsum : ∑ i ∈ s, k i = c := by
    rw [hk, finsetSum_coeff] at coeffP
    convert coeffP using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [coeff_C_mul, ← her i hi, mask_top, mul_one]
  let w (i:ℕ) := k i / c
  have hw : ∑ i ∈ s, w i = 1 := by simp [w, ← Finset.sum_div, hsum, hc]
  refine ⟨w, ?_⟩
  have hmask (i : ℕ) (hi : i∈s) :
      (X-C (a i)) * rootMask (s.erase i) b =
      rootMask s b + C c * rootMask (s.erase i) b := by
    have hprod := Finset.mul_prod_erase s (fun n => X-C (b n)) hi
    change (X-C (b i))*rootMask (s.erase i) b = rootMask s b at hprod
    rw [← hprod, ← add_mul]
    simp only [b, map_add]
    ring
  change _ = ∑ i ∈ s, C (w i)*((X-C (a i))*rootMask (s.erase i) b)
  rw [Finset.sum_congr rfl (fun i hi => congrArg (fun z => C (w i)*z) (hmask i hi))]
  simp_rw [mul_add, ← mul_assoc, ← map_mul]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, hw, map_one, one_mul,
    w, div_mul_cancel₀ _ hc, ← hk]
  dsimp [P]
  ring

/-- Fixed-cardinality homogeneous subsets determine each individual resolvent on their tail. -/
theorem fixed_cardinality_fin (H : Submodule Scalar ℂ) (t x : ℂ)
    (a : ℕ → Scalar) (c : Scalar) (hc : c ≠ 0)
    (ha : Function.Injective a) (ht : ∀ i, t ≠ (a i : ℂ))
    (r j : ℕ) (s : Finset ℕ) (hs : s.card = r+1) (hj : j∈s)
    (h : ∀ J ⊆ s, J.card=r →
        x * ∏ i ∈ J, (1-(c:ℂ)/(t-(a i:ℂ))) ∈ H) :
    x*(1-(r:ℂ)*(c:ℂ)/(t-(a j:ℂ))) ∈ H := by
  classical
  obtain ⟨w,hw⟩ := mask_combination s a c hc ha r j hs hj
  let D (T : Finset ℕ) := ∏ i ∈ T, (t-(a i:ℂ))
  let N (T : Finset ℕ) := ∏ i ∈ T, (t-((a i:ℂ)+c))
  have hn (T : Finset ℕ) : D T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ht i)
  have he (i : ℕ) (hi : i ∈ s) : (t-(a i:ℂ))*D (s.erase i)=D s :=
    Finset.mul_prod_erase s (fun k => t-(a k:ℂ)) hi
  have hprod (T : Finset ℕ) : (∏ i ∈ T, (1-(c:ℂ)/(t-(a i:ℂ)))) = N T / D T := by
    rw [show N T / D T = ∏ i ∈ T, ((t-((a i:ℂ)+c))/(t-(a i:ℂ))) by
      simp only [N, D, Finset.prod_div_distrib]]
    apply Finset.prod_congr rfl
    intro i hi
    field_simp [sub_ne_zero.mpr (ht i)]
    ring
  have hscalar (i : ℕ) (hi : i ∈ s) :
      ((w i : Scalar) : ℂ)*(((t-(a i:ℂ))*N (s.erase i))*(x / D s)) ∈ H := by
    have hcard : (s.erase i).card=r := by rw [Finset.card_erase_of_mem hi,hs]; omega
    have hh := h (s.erase i) (Finset.erase_subset i s) hcard
    rw [hprod] at hh
    change (w i) • (((t-(a i:ℂ))*N (s.erase i))*(x / D s)) ∈ H
    apply H.smul_mem
    convert hh using 1
    field_simp [hn]
    linear_combination (N (s.erase i)*x) * (he i hi)
  have hh := congrArg (fun p : Scalar[X] => aeval t p) hw
  simp only [rootMask, map_sub, map_mul, map_prod, map_sum, aeval_X, aeval_C,
    map_natCast, map_add, IntermediateField.algebraMap_apply] at hh
  change D s-(r:ℂ)*(c:ℂ)*D (s.erase j) =
    ∑ i ∈ s, (w i : ℂ)*((t-(a i:ℂ))*N (s.erase i)) at hh
  have hmem := H.sum_mem hscalar
  have finalEq : x*(1-(r:ℂ)*(c:ℂ)/(t-(a j:ℂ))) =
      ∑ i ∈ s, (w i:ℂ)*(((t-(a i:ℂ))*N (s.erase i))*(x / D s)) := by
    calc
      x*(1-(r:ℂ)*(c:ℂ)/(t-(a j:ℂ))) =
          (D s-(r:ℂ)*(c:ℂ)*D (s.erase j))*(x/D s) := by
        field_simp [hn, sub_ne_zero.mpr (ht j)]
        linear_combination (-(r:ℂ)*(c:ℂ)*x) * (he j hj).symm
      _ = ∑ i ∈ s, (w i:ℂ)*(((t-(a i:ℂ))*N (s.erase i))*(x / D s)) := by
        rw [hh, Finset.sum_mul]
        simp [mul_assoc]
  exact finalEq ▸ hmem

theorem fixed_cardinality (H : Submodule Scalar ℂ) (t x : ℂ)
    (a : ℕ → Scalar) (c : Scalar) (hc : c ≠ 0)
    (ha : Function.Injective a) (ht : ∀ i, t ≠ (a i : ℂ))
    (_hsep : ∀ i j, a i + c ≠ a j) (r : ℕ) (_hr : 0 < r)
    (h : ∀ s : Finset ℕ, s.card = r →
        x * ∏ i ∈ s, (1-(c:ℂ)/(t-(a i:ℂ))) ∈ H) (j : ℕ) :
    x*(1-(r:ℂ)*(c:ℂ)/(t-(a j:ℂ))) ∈ H := by
  apply fixed_cardinality_fin H t x a c hc ha ht r j (Finset.Ico j (j+r+1)) (by simp; omega) (by simp)
  exact fun s _ => h s

theorem two_card_elim (H : Submodule Scalar ℂ) (t x : ℂ) (a c : Scalar)
    (hc : c ≠ 0) (r s : ℕ) (hrs : r ≠ s)
    (hr : x*(1-(r:ℂ)*(c:ℂ)/(t-(a:ℂ))) ∈ H)
    (hs : x*(1-(s:ℂ)*(c:ℂ)/(t-(a:ℂ))) ∈ H) :
    x ∈ H ∧ x/(t-(a:ℂ)) ∈ H := by
  let y := x/(t-(a:ℂ))
  have hb (n : ℕ) : x*(1-(n:ℂ)*(c:ℂ)/(t-(a:ℂ))) = x-((n:Scalar)*c) • y := by
    change _ = x-((((n:Scalar)*c:Scalar):ℂ)*y)
    push_cast
    dsimp [y]
    ring
  rw [hb] at hr hs
  let k : Scalar := (s:Scalar)*c-(r:Scalar)*c
  have hk : k ≠ 0 := by
    dsimp [k]
    rw [← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hrs)) hc
  have hk' : k • y ∈ H := by
    have h := H.sub_mem hr hs
    convert h using 1
    rw [show k=(s:Scalar)*c-(r:Scalar)*c by rfl,sub_smul]
    abel
  have hy : y ∈ H := by simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul] using H.smul_mem k⁻¹ hk'
  exact ⟨by simpa using H.add_mem hr (H.smul_mem ((r:Scalar)*c) hy), hy⟩

end OddSteinhaus

end

section

open Filter
namespace OddSteinhaus

theorem local_gain {n : ℕ} {H : Submodule Scalar ℂ} {d : Fin n → ℂ}
    (hc : Cover H d) (u : ℂ) (hu : ‖u‖ = 1) (t : ℂ) (a : ℕ → Scalar) (c : Scalar)
    (hcn : c ≠ 0) (ha : Function.Injective a) (ht : ∀ i, t ≠ (a i : ℂ))
    (hw : ∀ i, ‖1 - (c:ℂ)/(t-(a i:ℂ))‖ = 1) :
    ∃ j, ∀ᶠ i in UF, d j*u ∈ H ∧ d j*u/(t-(a i:ℂ)) ∈ H := by
  classical
  let w (i : ℕ) := 1 - (c:ℂ)/(t-(a i:ℂ))
  have hnorm (s : Finset ℕ) : ‖u * ∏ i ∈ s, w i‖ = 1 := by
    rw [norm_mul, norm_prod]
    simp [hu,w,hw]
  choose color hcolor using fun s => hc _ (hnorm s)
  choose j hj using fun r : ℕ => uniform_cliques color r
  obtain ⟨r,s,hrs,heq⟩ := Finite.exists_ne_map_eq_of_infinite j
  refine ⟨j r, ?_⟩
  filter_upwards [hj r, hj s] with i hr hs
  obtain ⟨R,hR,hiR,hcolR⟩ := hr
  obtain ⟨S,hS,hiS,hcolS⟩ := hs
  apply two_card_elim H _ _ _ _ hcn _ _ hrs
  · apply fixed_cardinality_fin H _ _ a _ hcn ha ht _ _ R hR hiR
    intro T hT hcT
    have h := hcolor T
    rw [hcolR T hT hcT] at h
    simpa only [mul_assoc, w] using h
  · apply fixed_cardinality_fin H _ _ a _ hcn ha ht _ _ S hS hiS
    intro T hT hcT
    have h := hcolor T
    rw [hcolS T hT hcT, ← heq] at h
    simpa only [mul_assoc, w] using h

end OddSteinhaus

end

/-! ## From the Cayley parametrization to intervals of exponents -/

section

namespace OddSteinhaus

theorem cayley_parameters {z : ℂ} (hu : ‖z‖=1) (h1 : z≠1) :
    ∃ (t : ℂ) (a b : ℕ → Scalar) (c : Scalar), c≠0 ∧ Function.Injective a ∧ Function.Injective b ∧
    (∀ i,t ≠ (a i : ℂ)) ∧ (∀ i,z≠(b i:ℂ)) ∧ (∀ i, ‖1-(c:ℂ)/(t-(a i:ℂ))‖=1) ∧
    ∀ (H : Submodule Scalar ℂ) (x : ℂ) i, x∈H → x/(t-(a i:ℂ))∈H → x/(z-(b i:ℂ))∈H := by
  have hz : z.re*z.re+z.im*z.im=1 := by
    simpa [Complex.normSq_apply, hu] using Complex.normSq_eq_norm_sq z
  have hz' : 1-z.re ≠ 0 := by
    intro h
    apply h1
    have he : z.re=1 := by linarith
    have hi : z.im=0 := by nlinarith
    apply Complex.ext <;> simp [he,hi]
  let T := -z.im/(1-z.re)
  let t : ℂ := T
  have tr : t.re = T := rfl
  have ti : t.im = 0 := rfl
  have htwo : ((2 : Scalar) : ℂ) = 2 := rfl
  have htz : t*(1-z) = Complex.I*(1+z) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,tr,ti] <;> dsimp [T] <;> field_simp [hz']
    all_goals nlinarith
  let a (n : ℕ) : Scalar := n+scalarI
  let d (n : ℕ) : Scalar := n+2*scalarI
  let b (n : ℕ) : Scalar := n/d n
  let c : Scalar := -2*scalarI
  have d0 (n : ℕ) : (d n : ℂ) ≠ 0 := by
    intro h
    apply_fun Complex.im at h
    norm_num [d,htwo,Complex.add_im,Complex.mul_im] at h
  have D0 (n : ℕ) : d n ≠ 0 := fun h => d0 n (by simp [h])
  have b1 (n : ℕ) : (b n : ℂ) ≠ 1 := by
    intro h
    have h' : (n:ℂ) = d n := by
      change ((n:Scalar)/d n : Scalar).val=1 at h
      push_cast at h
      simpa using (div_eq_iff (d0 n)).mp h
    apply_fun Complex.im at h'
    norm_num [d,htwo,Complex.add_im,Complex.mul_im] at h'
  have ht (n) : t≠(a n:ℂ) := by
    intro h
    apply_fun Complex.im at h
    norm_num [t,a,Complex.add_im] at h
  have hid (n : ℕ) : (t-(a n:ℂ))*(1-z)=(d n:ℂ)*(z-(b n:ℂ)) := by
    have hdb : (d n:ℂ)*(b n:ℂ)=(n:ℂ) := by
      dsimp only [b]
      push_cast
      field_simp [d0]
    rw [sub_mul, htz, mul_sub (d n:ℂ) z (b n:ℂ), hdb]
    simp [a,d,htwo]
    ring
  have hb (n) : z≠(b n:ℂ) := by
    intro e
    have hh := hid n
    rw [e, sub_self, mul_zero] at hh
    exact mul_ne_zero (sub_ne_zero.mpr (ht n)) (sub_ne_zero.mpr (e ▸ Ne.symm h1)) hh
  refine ⟨t,a,b,c, ?_, ?_, ?_, ht, hb, ?_, ?_⟩
  · intro h
    have H : (c:ℂ)=0 := by simp [h]
    apply_fun Complex.im at H
    norm_num [c,htwo,Complex.mul_im] at H
  · intro i j h
    exact_mod_cast add_right_cancel h
  · intro i j h
    change (i:Scalar)/d i=(j:Scalar)/d j at h
    rw [div_eq_div_iff (D0 i) (D0 j)] at h
    have hi : (i:ℂ)*(d j:ℂ)=(j:ℂ)*(d i:ℂ) := by exact_mod_cast h
    apply_fun Complex.im at hi
    norm_num [d,htwo,Complex.add_im,Complex.mul_im] at hi
    exact hi
  · intro n
    have hconj : 1-(c:ℂ)/(t-(a n:ℂ)) = star (t-(a n:ℂ))/(t-(a n:ℂ)) := by
      apply (eq_div_iff (sub_ne_zero.mpr (ht n))).2
      field_simp [sub_ne_zero.mpr (ht n)]
      simp [c,t,a,htwo]
      ring
    rw [hconj,norm_div,norm_star,div_self]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ht n))
  · intro H x i hx hy
    have hmem := H.smul_mem (1-b i)⁻¹ (H.add_mem (H.smul_mem (d i) hy) hx)
    convert hmem using 1
    change x/(z-(b i:ℂ))=((1-b i:Scalar)⁻¹:Scalar).val * ((d i:ℂ)*(x/(t-(a i:ℂ)))+x)
    push_cast
    field_simp [sub_ne_zero.mpr (ht i),sub_ne_zero.mpr (hb i),sub_ne_zero.mpr (Ne.symm (b1 i))]
    linear_combination x * (hid i)

end OddSteinhaus

end

section

open Filter
namespace OddSteinhaus

set_option maxRecDepth 3000 in
private theorem poly_zero_of_UF {F : Type*} [Field F] (p : Polynomial F)
    (b : ℕ → F) (hb : Function.Injective b) (h : ∀ᶠ i in UF, p.IsRoot (b i)) : p = 0 := by
  by_contra hn
  have hfin := (Polynomial.finite_setOfPred_isRoot hn).preimage hb.injOn
  obtain ⟨N,hN⟩ := hfin.bddAbove
  obtain ⟨i,hi,hi'⟩ := (h.and (UF_above N)).exists
  exact hi'.not_ge (hN (show i ∈ b ⁻¹' {v | p.IsRoot v} from hi))

set_option maxRecDepth 3000 in
private theorem span_from_polynomial (H : Submodule Scalar ℂ)
    (b : ℕ → Scalar) (hb : Function.Injective b) (n : ℕ) (c : ℕ → ℂ)
    (h : ∀ᶠ i in UF, ∑ j ∈ Finset.range n, (b i)^j • c j ∈ H)
    (a : ℕ) (ha : a < n) : c a ∈ H := by
  classical
  by_contra hn
  obtain ⟨f,hfa,hH⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hz (w : ℂ) (hw : w ∈ H) : f w = 0 := by
    have hm : f w ∈ H.map f := ⟨w,hw,rfl⟩
    rw [hH] at hm
    simpa only [Submodule.mem_bot] using hm
  let p : Polynomial Scalar := ∑ j ∈ Finset.range n, Polynomial.monomial j (f (c j))
  have hp : p=0 := poly_zero_of_UF p b hb (by
    filter_upwards [h] with i hi
    have he := hz _ hi
    simpa [p,Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      mul_comm] using he)
  have hc := congrArg (fun q : Polynomial Scalar => q.coeff a) hp
  apply hfa
  simpa [p, Polynomial.finsetSum_coeff,Polynomial.coeff_monomial, Finset.mem_range.mpr ha] using hc

set_option maxRecDepth 3000 in
theorem fill_window (H : Submodule Scalar ℂ) (z x : ℂ) (hz : z ≠ 0)
    (b : ℕ → Scalar) (hb : Function.Injective b) (hbz : ∀ i, z ≠ (b i : ℂ))
    (m m' : ℤ) (hmm : m ≤ m')
    (h₁ : ∀ᶠ i in UF, x * z^m / (z - (b i : ℂ)) ∈ H)
    (h₂ : ∀ᶠ i in UF, x * z^m' / (z - (b i : ℂ)) ∈ H) :
    ∀ k, m ≤ k → k < m' → x * z^k ∈ H := by
  classical
  let n := (m'-m).toNat
  let y := x * z^m
  have he : y * z^n = x * z^m' := by
    have hn : m + (n : ℤ) = m' := by dsimp [n]; omega
    rw [← hn, zpow_add₀ hz, zpow_natCast]
    dsimp [y]
    ring
  let c (j : ℕ) := y * z^(n-1-j)
  have hpoly : ∀ᶠ i in UF, ∑ j ∈ Finset.range n, (b i)^j • c j ∈ H := by
    filter_upwards [h₁,h₂] with i h₁ h₂
    let t := b i
    have hg := (Commute.all (t:ℂ) z).geom_sum₂ (hbz i).symm n
    have heq : (∑ j ∈ Finset.range n, t^j • c j) =
        x * z^m'/(z-(t:ℂ)) - t^n • (x*z^m/(z-(t:ℂ))) := by
      calc
        _ = y * ∑ j ∈ Finset.range n, (t:ℂ)^j * z^(n-1-j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          change ((t^j : Scalar):ℂ) * (y * z^(n-1-j)) = _
          push_cast
          ring
        _ = _ := by
          rw [hg,←he]
          change y * (((t:ℂ)^n - z^n)/((t:ℂ)-z)) =
            y*z^n/(z-(t:ℂ)) - ((t^n:Scalar):ℂ)*(y/(z-(t:ℂ)))
          push_cast
          have hn : z-(t:ℂ) ≠ 0 := sub_ne_zero.mpr (hbz i)
          have hn' : (t:ℂ)-z ≠ 0 := sub_ne_zero.mpr (hbz i).symm
          field_simp [hn,hn']
          ring
    rw [show b i = t from rfl, heq]
    exact H.sub_mem h₂ (H.smul_mem _ h₁)
  intro k hmk hkm
  let a := n-1-(k-m).toNat
  have ha : a < n := by dsimp [a,n]; omega
  have hE : m + ((n-1-a : ℕ):ℤ) = k := by dsimp [a,n]; omega
  have hh := span_from_polynomial H b hb n c hpoly a ha
  change x*z^m*z^(n-1-a) ∈ H at hh
  rwa [←zpow_natCast, mul_assoc, ←zpow_add₀ hz, hE] at hh

end OddSteinhaus

end

/-! ## Closure under unit rotations and exclusion of a proper subspace cover -/

section

namespace OddSteinhaus

private theorem refined {n : ℕ} (d : Fin n → ℂ)
    (C : ∀ {H : Submodule Scalar ℂ}, Cover H d → ∀ {z : ℂ}, ‖z‖ = 1 → Cover (tail H z) d)
    {H : Submodule Scalar ℂ} (hC : Cover H d) (hH : H ≠ ⊤)
    (s : Finset ℂ) (hs : ∀ w ∈ s, ‖w‖ = 1) :
    ∃ G : Submodule Scalar ℂ, Cover G d ∧ G ≠ ⊤ ∧ ∀ w ∈ s, Stable G w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨H,hC,hH,by simp⟩
  | @insert z s hz ih =>
    have hu := hs z (Finset.mem_insert_self _ _)
    have hn : z ≠ 0 := by intro h; simp [h] at hu
    obtain ⟨G,hG,hp,hstable⟩ := ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))
    rcases tail_or_inv_proper hp hn with hp'|hp'
    · refine ⟨tail G z, C hG hu, hp', ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · simpa using tail_shift G hn 1
      · exact tail_preserves (hstable _ ha)
    · refine ⟨tail G z⁻¹, C hG (by simp [hu]), hp', ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · simpa using tail_shift G (inv_ne_zero hn) (-1)
      · exact tail_preserves (hstable _ ha)

private theorem stable_add {G : Submodule Scalar ℂ} {a b : ℂ}
    (ha : Stable G a) (hb : Stable G b) : Stable G (a+b) := by
  intro x hx
  rw [add_mul]
  exact G.add_mem (ha _ hx) (hb _ hx)

private theorem closed_nat_mul {G : Submodule Scalar ℂ} {x : ℂ} (hx : x ∈ G) (N : ℕ) :
    (N:ℂ)*x ∈ G := by
  simpa [nsmul_eq_mul] using G.nsmul_mem hx N

theorem top_of_tail_cover {n : ℕ} (d : Fin n → ℂ) (hd : ∀ j, d j ≠ 0)
    (C : ∀ {H : Submodule Scalar ℂ}, Cover H d → ∀ {z : ℂ}, ‖z‖ = 1 → Cover (tail H z) d)
    {H : Submodule Scalar ℂ} (hC : Cover H d) : H = ⊤ := by
  classical
  by_contra hp
  choose N hN a b ha hb hab using fun j => exists_scaled_sum_units (d j)⁻¹
  let A : Finset ℂ := Finset.univ.image a ∪ Finset.univ.image b
  have hnorm : ∀ w ∈ A, ‖w‖ = 1 := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw|hw
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
      exact ha j
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
      exact hb j
  obtain ⟨G,hG,hpG,hs⟩ := refined d C hC hp A hnorm
  have hdstable (j : Fin n) : Stable G (d j)⁻¹ := by
    have hs' := stable_add (hs (a j) (by simp [A])) (hs (b j) (by simp [A]))
    intro x hx
    rw [hab j, mul_assoc]
    exact closed_nat_mul (hs' x hx) _
  have hunit (u : ℂ) (hu : ‖u‖ = 1) : u ∈ G := by
    obtain ⟨j,hj⟩ := hG u hu
    simpa [← mul_assoc, hd j] using hdstable j _ hj
  apply hpG
  apply top_unique
  intro x _
  obtain ⟨m,_,u,v,hu,hv,hx⟩ := exists_scaled_sum_units x
  rw [hx]
  exact closed_nat_mul (G.add_mem (hunit _ hu) (hunit _ hv)) m

end OddSteinhaus

end

section

open Filter
namespace OddSteinhaus

theorem tail_cover {n : ℕ} {d : Fin n → ℂ} {H : Submodule Scalar ℂ} (hc : Cover H d)
    {z : ℂ} (hz : ‖z‖ = 1) : Cover (tail H z) d := by
  classical
  intro u hu
  by_cases hzone : z=1
  · obtain ⟨j,hj⟩ := hc u hu
    refine ⟨j, ?_⟩
    change ∀ᶠ m : ℤ in atTop, d j * u * z^m ∈ H
    exact Eventually.of_forall fun m => by simpa [hzone] using hj
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  obtain ⟨t,a,b,c,hcn,ha,hb,ht,hbz,hw,hconv⟩ := cayley_parameters hz hzone
  have hl (m : ℕ) : ∃ j, ∀ᶠ i in UF, (d j*u)*z^(m:ℤ)/(z-(b i:ℂ)) ∈ H := by
    have hu' : ‖u*z^(m:ℤ)‖ = 1 := by simp [hu, hz]
    obtain ⟨j,hj⟩ := local_gain hc _ hu' t a c hcn ha ht hw
    refine ⟨j, ?_⟩
    filter_upwards [hj] with i hi
    simpa [mul_assoc] using hconv H _ i hi.1 hi.2
  choose j hj using hl
  obtain ⟨J,hinf⟩ := Finite.exists_infinite_fiber j
  have hi : (j ⁻¹' {J}).Infinite := Set.infinite_coe_iff.mp hinf
  obtain ⟨s,hs⟩ := hi.nonempty
  change j s = J at hs
  refine ⟨J, ?_⟩
  change ∀ᶠ k : ℤ in atTop, d J*u*z^k ∈ H
  apply eventually_atTop.mpr
  refine ⟨(s:ℤ), fun k hk => ?_⟩
  obtain ⟨r,hr,hrgt⟩ := hi.exists_gt k.toNat
  change j r = J at hr
  exact fill_window H z (d J*u) hz0 b hb hbz s r (by omega)
    (hs ▸ hj s) (hr ▸ hj r) k hk (by omega)

theorem eq_top_of_cover {n : ℕ} (d : Fin n → ℂ) (hd : ∀j, d j ≠ 0)
    {H : Submodule Scalar ℂ} (hc : Cover H d) : H = ⊤ :=
  top_of_tail_cover d hd (fun {_} h {_} hz => tail_cover h hz) hc

end OddSteinhaus

end

/-! ## The group algebra of additive translations and a common period -/

section

open scoped Polynomial
namespace OddToric

abbrev k := ZMod 2
abbrev R := AddMonoidAlgebra k ℂ

def mon (z : ℂ) : R := AddMonoidAlgebra.single z 1
def mask (S : Finset ℂ) (u : ℂ) : R := ∑ z ∈ S, mon (u*z)
def maskIdeal (S : Finset ℂ) : Ideal R :=
  Ideal.span {a | ∃ u : ℂ, ‖u‖ = 1 ∧ a = (mask S u)^2}

theorem mon_isUnit (z : ℂ) : IsUnit (mon z) :=
  (Group.isUnit (Multiplicative.ofAdd z)).map (AddMonoidAlgebra.of k ℂ)

theorem mon_nsmul (n : ℕ) (z : ℂ) : mon (n • z) = mon z ^ n :=
  (AddMonoidAlgebra.of k ℂ).map_pow (Multiplicative.ofAdd z) n

def Avoids (S : Finset ℂ) : Prop := ∀ H : Submodule ℚ ℂ, H ≠ ⊤ →
  ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u*(a-b) ∉ H

end OddToric

end

section

namespace OddSteinhaus

theorem avoids_of_subspace_theorem
    (cover_top : ∀ {n : ℕ} (d : Fin n → ℂ), (∀ j, d j ≠ 0) →
      ∀ {H : Submodule Scalar ℂ}, Cover H d → H = ⊤) (S : Finset ℂ) : OddToric.Avoids S := by
  classical
  intro H hH
  by_contra! h
  let D := ((S ×ˢ S).image (fun p => p.1-p.2)).erase 0
  let e := D.equivFin.symm
  let d : Fin D.card → ℂ := fun i => (e i).1
  have hd (i) : d i ≠ 0 := (Finset.mem_erase.mp (e i).2).1
  have coverQ (u : ℂ) (hu : ‖u‖ = 1) : ∃ j, d j*u ∈ H := by
    obtain ⟨a,ha,b,hb,hab,hm⟩ := h u hu
    have hx : a-b ∈ D := by
      apply Finset.mem_erase.mpr
      refine ⟨sub_ne_zero.mpr hab, Finset.mem_image.mpr ⟨(a,b), ?_, rfl⟩⟩
      exact Finset.mem_product.mpr ⟨ha,hb⟩
    refine ⟨e.symm ⟨a-b,hx⟩, ?_⟩
    simpa [d, mul_comm] using hm
  have ht := cover_top d hd (gaussian_cover d H coverQ)
  apply hH
  apply top_unique
  intro x _
  have hx : x ∈ gaussianPart H := by rw [ht]; trivial
  simpa using hx (1 : Scalar)

end OddSteinhaus

end

section

namespace OddToric

theorem finite_order_of_algebraic {A : Type*} [CommRing A] [Algebra k A]
    {x : A} (hx : IsAlgebraic k x) (hu : IsUnit x) : ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
  classical
  let B := Algebra.adjoin k ({x} : Set A)
  let : Module.Finite k B := Algebra.finite_adjoin_simple_of_isIntegral hx.isIntegral
  let : Finite B := Module.finite_of_finite k
  let b : B := ⟨x, Algebra.subset_adjoin rfl⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => b^n)
  have eq : x^i = x^j := congrArg Subtype.val he
  wlog h : i < j generalizing i j
  · exact this j i hij.symm he.symm eq.symm (by omega)
  refine ⟨j-i, by omega, (hu.pow i).mul_right_cancel ?_⟩
  simpa using (pow_sub_mul_pow x h.le).trans eq.symm

theorem exists_prime_trans {A : Type*} [CommRing A] [Algebra k A]
    (I : Ideal A) (x : A) (ht : ¬IsAlgebraic k (Ideal.Quotient.mk I x)) :
    ∃ P : Ideal A, P.IsPrime ∧ I ≤ P ∧ ¬IsAlgebraic k (Ideal.Quotient.mk P x) := by
  classical
  let T := (nonZeroDivisors (Polynomial k)).map (Polynomial.aeval x : Polynomial k →ₐ[k] A).toMonoidHom
  have disj : Disjoint (I : Set A) (T : Set A) := by
    apply Set.disjoint_left.mpr
    rintro _ hi ⟨p,hp,rfl⟩
    apply ht
    refine ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk (R₁ := k), Polynomial.aeval_algHom_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hi
  obtain ⟨P,hP,hIP,hD⟩ := I.exists_le_prime_disjoint T disj
  refine ⟨P,hP,hIP,?_⟩
  rintro ⟨p,hp,he⟩
  have hmem : Polynomial.aeval x p ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← Ideal.Quotient.mkₐ_eq_mk (R₁ := k), ← Polynomial.aeval_algHom_apply]
    exact he
  exact Set.disjoint_left.mp hD hmem ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp, rfl⟩

theorem val_outside {K : Type*} [Field K] [Algebra k K] {x : K} (hx : ¬IsAlgebraic k x) :
    ∃ V : ValuationSubring K, V.valuation x ≠ 1 := by
  let B := (integralClosure k K).toSubring
  have hxB : x ∉ B := fun h => hx (IsIntegral.isAlgebraic (show IsIntegral k x from h))
  obtain ⟨V,_,hm⟩ := B.exists_le_valuationSubring_of_isIntegrallyClosedIn hxB
  exact ⟨V, fun he => hm ((V.valuation_le_one_iff _).mp he.le)⟩

def kerSpace {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (φ : Multiplicative ℂ →* Γ) : Submodule ℚ ℂ where
  carrier := {z | φ (Multiplicative.ofAdd z) = 1}
  zero_mem' := φ.map_one
  add_mem' {a b} ha hb := (φ.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)).trans
    (by simpa only [show φ (Multiplicative.ofAdd a) = 1 from ha,show φ (Multiplicative.ofAdd b) = 1 from hb] using one_mul (1:Γ))
  smul_mem' q z hz := by
    change φ (Multiplicative.ofAdd (q • z)) = 1
    have hden : q.den • (q • z) = q.num • z := by
      rw [nsmul_eq_mul, zsmul_eq_mul, Rat.smul_def]
      change (q.den : ℂ) * ((q : ℂ) * z) = (q.num : ℂ) * z
      rw [Rat.cast_def]
      have hn : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
      field_simp
    have hn : φ (Multiplicative.ofAdd (q.num • z)) = 1 := by
      cases h : q.num with
      | ofNat n =>
        change φ ((Multiplicative.ofAdd z)^n) = 1
        rw [map_pow, show φ (Multiplicative.ofAdd z) = 1 from hz, one_pow]
      | negSucc n =>
        have he := φ.map_mul (Multiplicative.ofAdd ((Int.negSucc n) • z))
          (Multiplicative.ofAdd ((n+1) • z))
        have hsum : (Int.negSucc n) • z + (n+1) • z = 0 := by simp; ring
        change φ (Multiplicative.ofAdd ((Int.negSucc n) • z + (n+1) • z)) = _ at he
        rw [hsum] at he
        rw [show φ (Multiplicative.ofAdd (0:ℂ)) = 1 from φ.map_one] at he
        have hpos : φ (Multiplicative.ofAdd ((n+1) • z)) = 1 := by
          change φ ((Multiplicative.ofAdd z)^(n+1)) = 1
          rw [map_pow, show φ (Multiplicative.ofAdd z) = 1 from hz, one_pow]
        rw [hpos, mul_one] at he
        exact he.symm
    rw [←hden] at hn
    change φ ((Multiplicative.ofAdd (q • z)) ^ q.den) = 1 at hn
    rw [map_pow] at hn
    exact (pow_eq_one_iff.mp hn).resolve_right q.den_ne_zero

theorem no_character {K : Type*} [Field K] [Algebra k K] (θ : R →ₐ[k] K)
    (V : ValuationSubring K) (hV : V.valuation (θ (mon 1)) ≠ 1)
    (S : Finset ℂ) (hs : S.Nonempty) (ha : Avoids S)
    (hm : ∀ u : ℂ, ‖u‖ = 1 → θ (mask S u) = 0) : False := by
  classical
  let χ := θ.toMonoidHom.comp (AddMonoidAlgebra.of k ℂ)
  let φ := V.valuation.toMonoidWithZeroHom.toMonoidHom.comp χ
  have hproper : kerSpace φ ≠ ⊤ := fun h => hV (show (1:ℂ) ∈ kerSpace φ by simp [h])
  obtain ⟨u,hu,havoid⟩ := ha _ hproper
  let F (a : ℂ) := θ (mon (u*a))
  have hsep {a b : ℂ} (ha' : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
      V.valuation (F a) ≠ V.valuation (F b) := by
    intro he
    apply havoid a ha' b hb hab
    change φ (Multiplicative.ofAdd (u*(a-b))) = 1
    have hadd : u*(a-b) + u*b = u*a := by ring
    have hmul := φ.map_mul (Multiplicative.ofAdd (u*(a-b))) (Multiplicative.ofAdd (u*b))
    change φ (Multiplicative.ofAdd (u*(a-b) + u*b)) = _ at hmul
    rw [hadd] at hmul
    change φ (Multiplicative.ofAdd (u*a)) = φ (Multiplicative.ofAdd (u*b)) at he
    rw [he] at hmul
    apply ((Group.isUnit (Multiplicative.ofAdd (u*b))).map φ).mul_right_cancel
    simpa using hmul.symm
  obtain ⟨a,ha',hmax⟩ := S.exists_max_image (fun a => V.valuation (F a)) hs
  have htop := V.valuation.map_sum_eq_of_lt (f := F) ha' (by
    intro b hb
    obtain ⟨hb,hba⟩ := Finset.mem_sdiff.mp hb
    exact lt_of_le_of_ne (hmax b hb) (hsep hb ha' (by simpa using hba)))
  have he : ∑ z ∈ S, F z = 0 := by simpa [mask,F] using hm u hu
  rw [he, map_zero] at htop
  exact ((mon_isUnit (u*a)).map θ).ne_zero ((V.valuation.zero_iff.mp htop.symm))

theorem period (S : Finset ℂ) (hs : S.Nonempty) (ha : Avoids S) :
    ∃ M : ℕ, 0 < M ∧ mon (M • (1:ℂ)) - 1 ∈ maskIdeal S := by
  classical
  let I := maskIdeal S
  let x := mon 1
  suffices ha' : IsAlgebraic k (Ideal.Quotient.mk I x) by
    obtain ⟨m,hm,he⟩ := finite_order_of_algebraic ha' ((mon_isUnit 1).map (Ideal.Quotient.mk I))
    exact ⟨m,hm,Ideal.Quotient.eq.mp (by rw [mon_nsmul, map_pow, map_one]; exact he)⟩
  by_contra hn
  obtain ⟨P,hP,hIP,hT⟩ := exists_prime_trans I x hn
  let : P.IsPrime := hP
  let B := R ⧸ P
  let K := FractionRing B
  let g : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  let θ : R →ₐ[k] K := g.comp (Ideal.Quotient.mkₐ k P)
  have ht : ¬IsAlgebraic k (θ x) := by
    rintro ⟨p,hp,h⟩
    apply hT
    refine ⟨p,hp,?_⟩
    apply IsFractionRing.injective B K
    change g (Polynomial.aeval (Ideal.Quotient.mk P x) p) = g 0
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact h
  obtain ⟨V,hV⟩ := val_outside ht
  apply no_character θ V hV S hs ha
  intro u hu
  have he : (mask S u)^2 ∈ P := hIP (Ideal.subset_span ⟨u,hu,rfl⟩)
  have hz : θ ((mask S u)^2) = 0 := by
    change g (Ideal.Quotient.mk P ((mask S u)^2)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr he, map_zero]
  simpa using hz

end OddToric

end

/-! ## Action on the coloring and transfer from the Euclidean plane -/

section

namespace OddToric

abbrev Functions := ℂ → k

def translateHom : Multiplicative ℂ →* Module.End k Functions where
  toFun a := { toFun := fun f x => f (x+a.toAdd)
               map_add' := by intros; rfl
               map_smul' := by intros; rfl }
  map_one' := by ext f x; change f (x+0) = _; simp
  map_mul' a b := by ext f x; change f (x+(a.toAdd+b.toAdd)) = f ((x+a.toAdd)+b.toAdd); rw [add_assoc]

def act : R →ₐ[k] Module.End k Functions :=
  AddMonoidAlgebra.lift k (Module.End k Functions) ℂ translateHom

@[simp] theorem act_mon (z : ℂ) (f : Functions) (x : ℂ) :
    act (mon z) f x = f (x+z) := by
  simp only [act, mon, AddMonoidAlgebra.lift_single, one_smul]
  rfl

def annihilates (f : Functions) : Ideal R where
  carrier := {p | act p f = 0}
  zero_mem' := by simp
  add_mem' := by intro p q hp hq; change act (p+q) f = 0; simp_all
  smul_mem' := by
    intro p q hq
    change act (p*q) f = 0
    rw [map_mul, Module.End.mul_apply]
    change act q f = 0 at hq
    rw [hq,map_zero]

def OddSums (S : Finset ℂ) (f : Functions) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ x, ∑ z ∈ S, f (x+u*z) = 1

theorem mask_apply (S : Finset ℂ) (u : ℂ) (f : Functions) (x : ℂ) :
    act (mask S u) f x = ∑ z ∈ S, f (x+u*z) := by
  simp [mask, LinearMap.sum_apply, Finset.sum_apply]

theorem masks_kill (S : Finset ℂ) (he : Even S.card) (f : Functions) (hf : OddSums S f) :
    maskIdeal S ≤ annihilates f := by
  apply Ideal.span_le.mpr
  rintro p ⟨u,hu,rfl⟩
  change act ((mask S u)^2) f = 0
  rw [pow_two, map_mul, Module.End.mul_apply]
  have hm : act (mask S u) f = fun _ => 1 := by funext x; rw [mask_apply, hf u hu]
  rw [hm]
  funext x
  rw [mask_apply]
  have hcard : (S.card : k) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr he.two_dvd
  simpa using hcard

theorem one_period {S : Finset ℂ} {M : ℕ} (he : Even S.card)
    (hm : mon (M • (1:ℂ)) - 1 ∈ maskIdeal S) (f : Functions) (hf : OddSums S f) :
    ∀ x : ℂ, f (x+M) = f x := by
  have h := masks_kill S he f hf hm
  change act (mon (M • (1:ℂ)) - 1) f = 0 at h
  intro x
  have := congrFun h x
  simpa [map_sub, sub_eq_zero, nsmul_eq_mul] using this

theorem constant_of_period {S : Finset ℂ} {M : ℕ} (he : Even S.card)
    (hM : 0 < M) (hm : mon (M • (1:ℂ)) - 1 ∈ maskIdeal S) (f : Functions)
    (hf : OddSums S f) : ∀ x : ℂ, f x = f 0 := by
  have per (u : ℂ) (hu : ‖u‖=1) (y : ℂ) : f (y+(M:ℂ)*u) = f y := by
    let g : Functions := fun x => f (y+u*x)
    have hg : OddSums S g := by
      intro v hv x
      simpa [g, mul_add, ← mul_assoc, ← add_assoc] using hf (u*v) (by simp [hu,hv]) (y+u*x)
    simpa [g, mul_comm] using one_period he hm g hg 0
  intro x
  obtain ⟨N,hN,a,b,ha,hb,hab⟩ := OddSteinhaus.exists_scaled_sum_units (x/(M:ℂ))
  have hMn : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hx : x = (N:ℂ) * ((M:ℂ)*a+(M:ℂ)*b) := by
    have h := (div_eq_iff hMn).mp hab
    rw [h]
    ring
  have step (n : ℕ) : f ((n:ℂ)*((M:ℂ)*a+(M:ℂ)*b)) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, per b hb, per a ha, ih]
  rw [hx, step]

theorem no_coloring_of_period {S : Finset ℂ} (he : Even S.card)
    (hp : ∃ M : ℕ, 0 < M ∧ mon (M • (1:ℂ)) - 1 ∈ maskIdeal S)
    (f : Functions) (hf : OddSums S f) : False := by
  obtain ⟨M,hM,hm⟩ := hp
  have hc := constant_of_period he hM hm f hf
  have h := hf 1 (by simp) 0
  simp_rw [hc] at h
  have hcard : (S.card : k) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr he.two_dvd
  simp [nsmul_eq_mul, hcard] at h

end OddToric

end

section

open OMA.S_mo_377307
namespace OddSteinhaus

def euclideanCoords : ℂ ≃ᵢ Plane :=
  Complex.orthonormalBasisOneI.repr.toIsometryEquiv

private def rotateTranslate (u : ℂ) (hu : ‖u‖ = 1) (x : ℂ) : ℂ ≃ᵢ ℂ where
  toFun z := x+u*z
  invFun z := (z-x)/u
  left_inv z := by
    have hn : u ≠ 0 := by intro h; simp [h] at hu
    simp [hn]
  right_inv z := by
    have hn : u ≠ 0 := by intro h; simp [h] at hu
    field_simp
    ring
  isometry_toFun := Isometry.of_dist_eq (by
    intro a b
    rw [dist_eq_norm, dist_eq_norm]
    simp only [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hu, one_mul])

@[simp] private theorem rotateTranslate_apply (u : ℂ) (hu : ‖u‖ = 1) (x z : ℂ) :
    rotateTranslate u hu x z = x+u*z := rfl

open Classical in
private theorem oddOn {X : Type*} (A : Set X) (T : Finset X) :
    Odd (A ∩ (T : Set X)).ncard ↔
      (∑ x ∈ T, (if x ∈ A then (1 : ZMod 2) else 0)) = 1 := by
  classical
  have he : A ∩ (T : Set X) = ((T.filter (· ∈ A) : Finset X) : Set X) := by
    ext x
    simp [and_comm]
  rw [he, Set.ncard_coe_finset, ← ZMod.natCast_eq_one_iff_odd]
  simp [Finset.sum_boole]

theorem coloring_of_statement (hyp : ∃ S : Finset Plane, Even S.card ∧
    ∃ A : Set Plane, ∀ e : Plane ≃ᵢ Plane, Odd (A ∩ e '' (S : Set Plane)).ncard) :
    ∃ T : Finset ℂ, Even T.card ∧ ∃ f : ℂ → ZMod 2,
      ∀ u : ℂ, ‖u‖ = 1 → ∀ x, ∑ z ∈ T, f (x+u*z) = 1 := by
  classical
  obtain ⟨S,he,A,ha⟩ := hyp
  let e := euclideanCoords
  let T := S.map e.symm.toEquiv.toEmbedding
  let f : ℂ → ZMod 2 := fun z => if e z ∈ A then 1 else 0
  refine ⟨T, by simpa [T] using he, f, ?_⟩
  intro u hu x
  let g := (e.symm.trans (rotateTranslate u hu x)).trans e
  have hodd : Odd (A ∩ (S.map g.toEquiv.toEmbedding : Set Plane)).ncard := by
    simpa using ha g
  have hs := (oddOn A _).mp hodd
  simp only [T, Finset.sum_map, f, g, IsometryEquiv.trans_apply,
    Equiv.toEmbedding_apply, IsometryEquiv.coe_toEquiv, rotateTranslate_apply] at hs ⊢
  refine Eq.trans ?_ hs
  apply Finset.sum_congr rfl
  intro z hz
  by_cases h : e (x + u * e.symm z) ∈ A <;> simp [h]

end OddSteinhaus

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377307.main) := by
  intro hyp
  obtain ⟨S, he, f, hf⟩ := OddSteinhaus.coloring_of_statement hyp
  by_cases hs : S.Nonempty
  · have ha := OddSteinhaus.avoids_of_subspace_theorem OddSteinhaus.eq_top_of_cover S
    exact OddToric.no_coloring_of_period he (OddToric.period S hs ha) f hf
  · have h := hf 1 (by simp) 0
    simp [Finset.not_nonempty_iff_eq_empty.mp hs] at h
