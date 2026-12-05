import OMAStatements.S_mo_93008
import Mathlib

/-!
# The least common area for three convex sets

Formal proof for Ilya Bogdanov’s MathOverflow question 93008.
-/

section ConvexFanSplitAssembly

namespace ConvexTriple
open Real

noncomputable def signedTurn (a x y : ℝ) : ℝ :=
  ((x^2+y^2)*cos a - 2*x*y) / sin a

theorem signedTurn_split {a b x y z : ℝ} (ha : sin a ≠ 0) (hb : sin b ≠ 0)
    (hab : sin (a+b) ≠ 0) :
    signedTurn a x y + signedTurn b y z - signedTurn (a+b) x z =
    (y*sin (a+b)-x*sin b-z*sin a)^2/(sin a*sin b*sin (a+b)) := by
  unfold signedTurn
  field_simp [ha,hb,hab]
  rw [sin_add,cos_add]
  linear_combination (norm := ring_nf)
    (x^2*sin b^2)*(sin_sq_add_cos_sq a) + (z^2*sin a^2)*(sin_sq_add_cos_sq b)

theorem signedTurn_triangle {a b g x y z : ℝ} (ha : sin a ≠ 0) (hb : sin b ≠ 0)
    (hg : sin g ≠ 0) (hsum : a+b+g=2*π) :
    -(signedTurn a x y + signedTurn b y z + signedTurn g z x)/2 =
      (y*sin g+x*sin b+z*sin a)^2/(2*sin a*sin b*sin g) := by
  have he : a+b=2*π-g := by linarith
  have hs : sin (a+b) = -sin g := by rw [he, sin_sub]; simp
  have hc : cos (a+b) = cos g := by rw [he, cos_sub]; simp
  have hm : signedTurn (a+b) x z = -signedTurn g z x := by
    unfold signedTurn
    rw [hs,hc]
    ring
  have hl := signedTurn_split (x:=x) (y:=y) (z:=z) ha hb (by rw [hs]; exact neg_ne_zero.mpr hg)
  rw [hm,hs] at hl
  field_simp [ha,hb,hg] at hl ⊢
  linarith only [hl]

end ConvexTriple

end ConvexFanSplitAssembly

section ConvexFanCycleAssembly

namespace ConvexTriple
open Real
open scoped BigOperators
noncomputable section
namespace SupportCycle

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
structure Node (E : Type*) [AddCommGroup E] [Module ℝ E] where
  gap : ℝ
  h : E →ₗ[ℝ] ℝ

def pair (x y : Node E) (v : E) := signedTurn x.gap (x.h v) (y.h v)

def chain (x : Node E) : List (Node E) → Node E → E → ℝ
  | [], z, v => pair x z v
  | y::ys, z, v => pair x y v + chain y ys z v

def area : List (Node E) → E → ℝ
  | [], _ => 0
  | x::xs, v => -chain x xs x v / 2

def good (l : List (Node E)) := (∀ x ∈ l, 0<x.gap ∧ x.gap<π) ∧ (l.map Node.gap).sum=2*π

def future (C : Set E) (l : List (Node E)) := ∀ x∈l,∀ v∈C,0≤x.h v

def represents (C : Set E) (l : List (Node E)) :=
  ∃ (T : E →ₗ[ℝ] ℝ) (L : List (E →ₗ[ℝ] ℝ)), (∀ v∈C,0≤T v) ∧
    ∀ v, area l v = (T v)^2 - (L.map (fun f => (f v)^2)).sum

theorem chain_append_one (x : Node E) (l : List (Node E)) (z e : Node E) (v : E) :
    chain x (l++[z]) e v = chain x l z v + pair z e v := by
  induction l generalizing x with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,chain,ih,add_assoc]

theorem area_rot (x : Node E) (xs : List (Node E)) (v : E) :
    area (xs++[x]) v = area (x::xs) v := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    simp only [List.cons_append,area,chain_append_one,chain]; ring

theorem good_rot {x : Node E} {l : List (Node E)} (h : good (x::l)) : good (l++[x]) := by
  obtain ⟨hb,hs⟩ := h
  constructor
  · intro y hy
    rw [List.mem_append,List.mem_singleton] at hy
    exact hb y (List.mem_cons.mpr hy.symm)
  · simpa [add_comm] using hs

theorem future_rot {C : Set E} {x : Node E} {l : List (Node E)} (h : future C (x::l)) :
    future C (l++[x]) := by
  intro y hy
  rw [List.mem_append,List.mem_singleton] at hy
  exact h y (List.mem_cons.mpr hy.symm)

theorem represents_unrot {C : Set E} {x : Node E} {l : List (Node E)}
    (h : represents C (l++[x])) : represents C (x::l) := by
  obtain ⟨t,L,ht,he⟩ := h
  exact ⟨t,L,ht,fun v => (area_rot x l v).symm.trans (he v)⟩

def merge (x y : Node E) : Node E := ⟨x.gap+y.gap,x.h⟩

theorem good_merge {x y : Node E} {l : List (Node E)}
    (h : good (x::y::l)) (hs : x.gap+y.gap<π) : good (merge x y::l) := by
  obtain ⟨hb,ht⟩ := h
  refine ⟨?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|h'
    · exact ⟨add_pos (hb x (by simp)).1 (hb y (by simp)).1,hs⟩
    · exact hb a (by simp [h'])
  · simpa [merge,add_assoc] using ht

theorem future_merge {C : Set E} {x y : Node E} {l : List (Node E)}
    (h : future C (x::y::l)) : future C (merge x y::l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|h'
  · exact h x (by simp)
  · exact h a (by simp [h'])

theorem chain_last_heq (x : Node E) (l : List (Node E)) (z e : Node E) (hh : z.h=e.h)
    (v : E) : chain x l z v=chain x l e v := by
  induction l generalizing x with
  | nil => simp only [chain,pair,hh]
  | cons a as ih => simp only [chain,ih]

theorem restore_merge {C : Set E} {x y z : Node E} {l : List (Node E)}
    (hg : good (x::y::z::l)) (hs : x.gap+y.gap<π)
    (hr : represents C (merge x y::z::l)) : represents C (x::y::z::l) := by
  have hx := hg.1 x (by simp)
  have hy := hg.1 y (by simp)
  have ha := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hb := sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hab := sin_pos_of_pos_of_lt_pi (add_pos hx.1 hy.1) hs
  let d := 2*sin x.gap*sin y.gap*sin (x.gap+y.gap)
  have hd : 0<d := by dsimp [d]; positivity
  let f : E →ₗ[ℝ] ℝ := (sqrt d)⁻¹ •
    (sin (x.gap+y.gap) • y.h - sin y.gap • x.h - sin x.gap • z.h)
  obtain ⟨T,L,hT,hL⟩ := hr
  refine ⟨T,f::L,hT,?_⟩
  intro v
  have hq := signedTurn_split (x:=x.h v) (y:=y.h v) (z:=z.h v) ha.ne' hb.ne' hab.ne'
  have hf : (f v)^2 = (y.h v*sin (x.gap+y.gap)-x.h v*sin y.gap-z.h v*sin x.gap)^2/d := by
    simp only [f,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt hd.le]
    ring
  have heq := hL v
  simp only [area,chain, pair, merge] at heq ⊢
  simp only [List.map_cons,List.sum_cons,hf]
  change -(signedTurn x.gap (x.h v) (y.h v) + (signedTurn y.gap (y.h v) (z.h v) + chain z l x v))/2 = _
  have hre : chain z l (merge x y) v=chain z l x v := chain_last_heq z l (merge x y) x rfl v
  change -(signedTurn (x.gap+y.gap) (x.h v) (z.h v) + chain z l (merge x y) v)/2 = _ at heq
  rw [hre] at heq
  dsimp [d]
  field_simp [ha.ne',hb.ne',hab.ne'] at hq ⊢
  linear_combination (norm := ring_nf)
    (sin x.gap*sin y.gap*sin (x.gap+y.gap)) * (2 * heq) - hq

end SupportCycle
end
end ConvexTriple

end ConvexFanCycleAssembly

section ConvexFanSignatureAssembly

namespace ConvexTriple.SupportCycle
open Real
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}

theorem triangle_rep (x y z : Node E) (hg : good [x,y,z]) (hf : future C [x,y,z]) :
    represents C [x,y,z] := by
  have ha := hg.1 x (by simp)
  have hb := hg.1 y (by simp)
  have hc := hg.1 z (by simp)
  have sa := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have sb := sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have sc := sin_pos_of_pos_of_lt_pi hc.1 hc.2
  let d := 2*sin x.gap*sin y.gap*sin z.gap
  have hd : 0<d := by unfold d; positivity
  let T : E →ₗ[ℝ] ℝ := (sqrt d)⁻¹ • (sin z.gap • y.h + sin y.gap • x.h + sin x.gap • z.h)
  have ht (v) (hv : v∈C) : 0≤T v := by
    have hx := hf x (by simp) v hv
    have hy := hf y (by simp) v hv
    have hz := hf z (by simp) v hv
    simp only [T,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
    positivity
  refine ⟨T,[],ht,?_⟩
  intro v
  have hsum : x.gap+y.gap+z.gap=2*π := by simpa [add_assoc] using hg.2
  have q := signedTurn_triangle (x:=x.h v) (y:=y.h v) (z:=z.h v) sa.ne' sb.ne' sc.ne' hsum
  simp only [area,chain,pair,List.map_nil,List.sum_nil,sub_zero,←add_assoc,q,T,
    LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt hd.le]
  dsimp [d]
  ring

theorem parallelogram_rep (x y z w : Node E) (hg : good [x,y,z,w]) (hf : future C [x,y,z,w])
    (ha : x.gap+y.gap=π) (hb : y.gap+z.gap=π) :
    represents C [x,y,z,w] := by
  have hx := hg.1 x (by simp)
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have sum : x.gap+(y.gap+(z.gap+w.gap))=2*π := by simpa using hg.2
  have hy : y.gap = π-x.gap := by linarith
  have hz : z.gap = x.gap := by linarith
  have hw : w.gap = π-x.gap := by linarith
  let U := x.h+z.h
  let V := y.h+w.h
  let d := 2*sqrt (sin x.gap)
  let T : E →ₗ[ℝ] ℝ := d⁻¹ • (U+V)
  let L : E →ₗ[ℝ] ℝ := d⁻¹ • (U-V)
  have hd : 0<d := by dsimp [d]; positivity
  have ht v (hv : v∈C) : 0≤T v := by
    have h1 := hf x (by simp) v hv
    have h2 := hf y (by simp) v hv
    have h3 := hf z (by simp) v hv
    have h4 := hf w (by simp) v hv
    simp only [T,U,V,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
    positivity
  refine ⟨T,[L],ht,?_⟩
  intro v
  have de : d^2 = 4*sin x.gap := by dsimp only [d]; rw [mul_pow,Real.sq_sqrt hs.le]; norm_num
  simp only [area,chain,pair,signedTurn,hy,hz,hw,cos_pi_sub,sin_pi_sub,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,T,L,U,V,
    LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,smul_eq_mul,mul_pow,inv_pow,de]
  field_simp [hs.ne']
  ring

theorem cycle_signature (l : List (Node E)) (hl : 3≤l.length) (hg : good l) (hf : future C l) :
    represents C l := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    have del (x y z w : Node E) (r : List (Node E))
        (size : (x::y::z::w::r).length≤l.length)
        (hh : good (x::y::z::w::r)) (ff : future C (x::y::z::w::r))
        (hs : x.gap+y.gap<π) : represents C (x::y::z::w::r) := by
      apply restore_merge hh hs
      apply ih (merge x y::z::w::r) _ _ (good_merge hh hs) (future_merge ff)
      · change (merge x y::z::w::r).length<l.length
        simp only [List.length_cons] at size ⊢
        omega
      · simp
    obtain _|⟨x,l⟩ := l
    · simp at hl
    obtain _|⟨y,l⟩ := l
    · simp at hl
    obtain _|⟨z,l⟩ := l
    · simp at hl
    obtain _|⟨w,r⟩ := l
    · exact triangle_rep x y z hg hf
    by_cases hxy : x.gap+y.gap<π
    · exact del x y z w r (by rfl) hg hf hxy
    have hg1 := good_rot hg
    have hf1 := future_rot hf
    have hg2 := good_rot hg1
    have hf2 := future_rot hf1
    by_cases hzw : z.gap+w.gap<π
    · apply represents_unrot
      apply represents_unrot
      cases r with
      | nil => exact del z w x y [] (by simp) hg2 hf2 hzw
      | cons j r =>
        cases r with
        | nil => exact del z w j x [y] (by simp) hg2 hf2 hzw
        | cons k r => exact del z w j k ((r++[x])++[y]) (by simp) hg2 hf2 hzw
    have total := hg.2
    simp only [List.map_cons,List.sum_cons] at total
    have hr : ((r.map Node.gap).sum : ℝ)≥0 := by
      apply List.sum_nonneg
      intro t ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
      exact (hg.1 j (by simp [hj])).1.le
    have hzero : (r.map Node.gap).sum=0 := by linarith
    cases r with
    | cons j r =>
      have hj := (hg.1 j (by simp)).1
      have ht : 0≤(r.map Node.gap).sum := by
        apply List.sum_nonneg
        intro t hm
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
        exact (hg.1 k (by simp [hk])).1.le
      simp only [List.map_cons,List.sum_cons] at hzero
      linarith
    | nil =>
      simp at total
      by_cases hyz : y.gap+z.gap<π
      · apply represents_unrot
        exact del y z w x [] (by simp) hg1 hf1 hyz
      by_cases hwx : w.gap+x.gap<π
      · apply represents_unrot
        apply represents_unrot
        apply represents_unrot
        exact del w x y z [] (by simp) (good_rot hg2) (future_rot hf2) hwx
      exact parallelogram_rep x y z w hg hf (by linarith) (by linarith)

end
end ConvexTriple.SupportCycle

end ConvexFanSignatureAssembly

section ConvexLorentzAssembly

namespace ConvexTriple
open Finset
open scoped BigOperators

/-- Reverse Cauchy inequality for two points of the same Lorentz cone. -/
theorem fan_lorentz_sqrt {ι : Type*} [Fintype ι] (s t : ℝ) (u v : ι → ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : ∑ i, u i^2 ≤ s^2) (hv : ∑ i,v i^2 ≤ t^2) :
    Real.sqrt (s^2-∑ i,u i^2) * Real.sqrt (t^2-∑ i,v i^2) ≤
      s*t-∑ i,u i*v i := by
  classical
  let U := ∑ i,u i^2
  let V := ∑ i,v i^2
  let r := Real.sqrt (s^2-U)
  let q := Real.sqrt (t^2-V)
  have hr : r^2 = s^2-U := Real.sq_sqrt (sub_nonneg.mpr hu)
  have hq : q^2 = t^2-V := Real.sq_sqrt (sub_nonneg.mpr hv)
  let U' : Option ι → ℝ := fun i => i.elim r u
  let V' : Option ι → ℝ := fun i => i.elim q v
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ)
    (Finset.univ : Finset (Option ι)) U' V'
  simp only [Fintype.sum_option, U', V', Option.elim] at hcs
  change (r*q + ∑ i, u i*v i)^2 ≤ (r^2+U)*(q^2+V) at hcs
  have hpair : (r*q + ∑ i,u i*v i)^2 ≤ (s*t)^2 := by
    calc
      _ ≤ (r^2+U)*(q^2+V) := hcs
      _ = (s*t)^2 := by rw [hr,hq]; ring
  have hle : r*q + ∑ i,u i*v i ≤ s*t := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < (r*q+∑ i,u i*v i)+s*t by
      linarith [mul_nonneg hs ht])]
  change r*q ≤ _
  linarith

end ConvexTriple

end ConvexLorentzAssembly

section ConvexFanConcavityAssembly

namespace ConvexTriple.SupportCycle
open Real Finset
open scoped BigOperators
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}

theorem lorentz_sqrt_concave {ι : Type*} [Fintype ι] (T : E →ₗ[ℝ] ℝ) (L : ι → E →ₗ[ℝ] ℝ)
    (A : E→ℝ) (hA : ∀ v,A v=(T v)^2-∑i,(L i v)^2)
    (hconv : Convex ℝ C) (hT : ∀ v∈C,0≤T v) (hpos : ∀ v∈C,0≤A v) :
    ConcaveOn ℝ C (fun v => sqrt (A v)) := by
  refine ⟨hconv,?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x+b • y
  have hz : z∈C := hconv hx hy ha hb hab
  have hn v (hv : v∈C) : ∑i,(L i v)^2≤(T v)^2 := by linarith [hA v,hpos v hv]
  have hcross := fan_lorentz_sqrt (T x) (T y) (fun i => L i x) (fun i => L i y)
    (hT x hx) (hT y hy) (hn x hx) (hn y hy)
  rw [←hA x,←hA y] at hcross
  have hex : A z=a^2*A x+b^2*A y+2*a*b*(T x*T y-∑i,L i x*L i y) := by
    have hsq i : (a*L i x+b*L i y)^2=a^2*(L i x)^2+b^2*(L i y)^2+(2*a*b)*(L i x*L i y) := by ring
    simp only [hA,z,map_add,map_smul,smul_eq_mul,hsq,Finset.sum_add_distrib,←Finset.mul_sum]
    ring
  have hs : (a*sqrt (A x)+b*sqrt (A y))^2 ≤ (sqrt (A z))^2 := by
    rw [Real.sq_sqrt (hpos z hz),hex]
    nlinarith only [mul_le_mul_of_nonneg_left hcross (show 0≤2*a*b by positivity),
      congrArg (fun r : ℝ => a^2*r) (Real.sq_sqrt (hpos x hx)),
      congrArg (fun r : ℝ => b^2*r) (Real.sq_sqrt (hpos y hy))]
  change a*sqrt (A x)+b*sqrt (A y) ≤ sqrt (A z)
  exact le_of_sq_le_sq hs (sqrt_nonneg _)

theorem cycle_sqrt_concave (l : List (Node E)) (hl : 3≤l.length) (hg : good l) (hf : future C l)
    (hconv : Convex ℝ C) (hpos : ∀ v∈C,0≤area l v) :
    ConcaveOn ℝ C (fun v => sqrt (area l v)) := by
  obtain ⟨T,L,hT,he⟩ := cycle_signature l hl hg hf
  apply lorentz_sqrt_concave T (fun i : Fin L.length => L[i.val]) (area l) _ hconv hT hpos
  intro v
  rw [he,←List.sum_ofFn, List.ofFn_getElem_eq_map L (fun f => (f v)^2)]

end
end ConvexTriple.SupportCycle

end ConvexFanConcavityAssembly

section ConvexCyclicAnglesAssembly

namespace ConvexTriple
open Real
open scoped BigOperators

theorem angles_can_sort {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : Function.Injective a) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, StrictMono (a ∘ e) := by
  classical
  let e := (Fintype.equivFin ι).symm
  let v := a ∘ e
  exact ⟨(Tuple.sort v).trans e, (Tuple.monotone_sort v).strictMono_of_injective
    ((ha.comp e.injective).comp (Tuple.sort v).injective)⟩

noncomputable def forwardGap {n : ℕ} (a : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  a (finRotate _ i) - a i + if i=Fin.last n then 2*π else 0

noncomputable def angleOffset {n : ℕ} (a : Fin (n+1) → ℝ) (i j : Fin (n+1)) : ℝ :=
  a j - a i + if j < i then 2*π else 0

private theorem next_val_nonlast {n : ℕ} {i : Fin (n+1)} (hi : i ≠ Fin.last n) :
    (finRotate _ i).val=i.val+1 := by
  rcases i with ⟨i,h⟩
  have hlt : i<n := by
    by_contra! hg
    apply hi
    apply Fin.ext
    change i = n
    omega
  rw [finRotate_of_lt hlt]

theorem gap_pos {n : ℕ} (a : Fin (n+1) → ℝ) (hm : StrictMono a)
    (hr : ∀ i, -π < a i ∧ a i ≤ π) (i : Fin (n+1)) : 0 < forwardGap a i := by
  by_cases hi : i=Fin.last n
  · subst i
    simp only [forwardGap,finRotate_last,ite_true]
    linarith [(hr 0).1,(hr (Fin.last n)).2]
  · have hj : i < finRotate _ i := Fin.lt_def.mpr (by rw [next_val_nonlast hi]; omega)
    simp only [forwardGap,if_neg hi,add_zero]
    exact sub_pos.mpr (hm hj)

theorem offset_gap_or_zero {n : ℕ} (a : Fin (n+1) → ℝ) (hm : StrictMono a)
    (hr : ∀ i, -π<a i ∧ a i≤π) (i j : Fin (n+1)) :
    (angleOffset a i j=0 ∨ forwardGap a i ≤ angleOffset a i j) ∧ angleOffset a i j<2*π := by
  by_cases hji : j < i
  · simp only [angleOffset,if_pos hji]
    have hlt := hm hji
    refine ⟨Or.inr ?_, by linarith⟩
    by_cases hi : i=Fin.last n
    · subst i
      simp only [forwardGap,finRotate_last,ite_true]
      linarith [hm.monotone (Fin.zero_le j)]
    · simp only [forwardGap,if_neg hi,add_zero]
      linarith [(hr j).1,(hr (finRotate _ i)).2]
  · simp only [angleOffset,if_neg hji,add_zero]
    refine ⟨?_,by linarith [(hr j).2,(hr i).1]⟩
    rcases lt_or_eq_of_le (le_of_not_gt hji) with hlt|rfl
    · right
      have hi : i ≠ Fin.last n := by intro eq; rw [eq] at hlt; exact (not_lt.mpr j.le_last) hlt
      have hnext : finRotate _ i ≤ j := Fin.le_def.mpr (by rw [next_val_nonlast hi]; exact hlt)
      simp only [forwardGap,if_neg hi,add_zero]
      linarith [hm.monotone hnext]
    · simp

theorem gap_sum {n : ℕ} (a : Fin (n+1) → ℝ) : ∑ i,forwardGap a i = 2*π := by
  simp only [forwardGap, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate (n+1)) a, sub_self, zero_add]
  simp

theorem offset_periodic {n : ℕ} (a : Fin (n+1) → ℝ) (i j : Fin (n+1)) :
    cos (a i+angleOffset a i j)=cos (a j) ∧ sin (a i+angleOffset a i j)=sin (a j) := by
  by_cases h : j < i
  · have he : a i+angleOffset a i j=a j+2*π := by simp [angleOffset,h]; ring
    rw [he,cos_add_two_pi,sin_add_two_pi]
    exact ⟨rfl,rfl⟩
  · have he : a i+angleOffset a i j=a j := by simp [angleOffset,h]
    rw [he]
    exact ⟨rfl,rfl⟩

end ConvexTriple

end ConvexCyclicAnglesAssembly

section ConvexFanIndexAssembly

namespace ConvexTriple.SupportCycle
open Real
open scoped BigOperators
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}

theorem chain_ofFn {n : ℕ} (p : Fin (n+1)→Node E) (e : Node E) (v : E) :
    chain (p 0) (List.ofFn (fun i : Fin n => p i.succ)) e v =
      (∑ i : Fin n,pair (p i.castSucc) (p i.succ) v)+pair (p (Fin.last n)) e v := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [List.ofFn_succ,chain,ih (fun i => p i.succ),Fin.sum_univ_succ]
    simp [add_assoc]

theorem area_ofFn {n : ℕ} (p : Fin (n+1)→Node E) (v : E) :
    area (List.ofFn p) v = -(∑ i,pair (p i) (p (finRotate _ i)) v)/2 := by
  rw [List.ofFn_succ,area,chain_ofFn,Fin.sum_univ_castSucc]
  simp only [finRotate_last]
  have hnext (i : Fin n) : finRotate _ i.castSucc=i.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last _)]
    rfl
  simp only [hnext]

theorem indexed_concave {n : ℕ} (hn : 2≤n) (gap : Fin (n+1)→ℝ) (h : Fin (n+1)→E →ₗ[ℝ] ℝ)
    (hg : ∀ i,0<gap i ∧ gap i<π) (ht : ∑ i,gap i=2*π)
    (hf : ∀ i v,v∈C→0≤h i v) (hc : Convex ℝ C) (A : E→ℝ)
    (hA : ∀ v,A v=-(∑ i,signedTurn (gap i) (h i v) (h (finRotate _ i) v))/2)
    (hp : ∀ v∈C,0≤A v) : ConcaveOn ℝ C (fun v => sqrt (A v)) := by
  let p : Fin (n+1)→Node E := fun i => ⟨gap i,h i⟩
  have he v : area (List.ofFn p) v=A v := (area_ofFn p v).trans (hA v).symm
  have ft : future C (List.ofFn p) := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact hf j
  have gg : good (List.ofFn p) := by
    constructor
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact hg i
    · rw [←List.ofFn_comp',List.sum_ofFn]; exact ht
  simpa only [he] using cycle_sqrt_concave (List.ofFn p) (by simp; omega) gg ft hc (by simpa only [he] using hp)

end
end ConvexTriple.SupportCycle

end ConvexFanIndexAssembly

section ConvexFanAreaAssembly

namespace ConvexTriple
open Real
open scoped BigOperators

noncomputable def leftTangent (a hfrom h : ℝ) : ℝ := (h*cos a - hfrom)/sin a
noncomputable def rightTangent (b h hto : ℝ) : ℝ := (hto-h*cos b)/sin b

theorem leftTangent_eq {a hfrom h t : ℝ} (ha : sin a ≠ 0)
    (he : h*cos a-t*sin a=hfrom) : t = leftTangent a hfrom h := by
  apply (eq_div_iff ha).2
  linarith

theorem rightTangent_eq {b h hto t : ℝ} (hb : sin b ≠ 0)
    (he : h*cos b+t*sin b=hto) : t = rightTangent b h hto := by
  apply (eq_div_iff hb).2
  linarith

noncomputable def fanLength {ι : Type*} (next : Equiv.Perm ι) (angle h : ι → ℝ) (i : ι) : ℝ :=
  rightTangent (angle i) (h i) (h (next i)) -
    leftTangent (angle (next.symm i)) (h (next.symm i)) (h i)

theorem fan_area_by_support {ι : Type*} [Fintype ι] (next : Equiv.Perm ι)
    (angle h : ι → ℝ) :
    (∑ i,h i*fanLength next angle h i)/2 =
      -(∑ i,signedTurn (angle i) (h i) (h (next i)))/2 := by
  classical
  let l := fun i => h i * leftTangent (angle (next.symm i)) (h (next.symm i)) (h i)
  let r := fun i => h i * rightTangent (angle i) (h i) (h (next i))
  have hmove : ∑ i,l i = ∑ i,l (next i) := (Equiv.sum_comp next l).symm
  have hloc i : r i - l (next i) = -signedTurn (angle i) (h i) (h (next i)) := by
    simp only [r,l,Equiv.symm_apply_apply,rightTangent,leftTangent,signedTurn]
    ring
  have hrewrite : (∑ i,h i*fanLength next angle h i) = ∑ i,r i - ∑ i,l i := by
    simp only [r,l,fanLength,mul_sub,Finset.sum_sub_distrib]
  rw [hrewrite,hmove,←Finset.sum_sub_distrib]
  simp only [hloc,Finset.sum_neg_distrib]

end ConvexTriple

end ConvexFanAreaAssembly

section ConvexTrianglesAssembly

noncomputable section
open MeasureTheory Set
namespace ConvexTriple

def triangle (p q r : ℝ) : Set (ℝ × ℝ) :=
  {z | p < z.1 ∧ q < z.2 ∧ z.1+z.2 < r}

theorem volume_triangle (p q r : ℝ) :
    volume (triangle p q r) = ENNReal.ofReal ((max (r-p-q) 0)^2/2) := by
  by_cases hh : p < r-q
  · have he : triangle p q r = regionBetween (fun _ => q) (fun x => r-x) (Ioo p (r-q)) := by
      ext z
      change (p < z.1 ∧ q < z.2 ∧ z.1+z.2 < r) ↔
        ((p < z.1 ∧ z.1 < r-q) ∧ q < z.2 ∧ z.2 < r-z.1)
      constructor
      · rintro ⟨hx,hy,h⟩; exact ⟨⟨hx,by linarith⟩,hy,by linarith⟩
      · rintro ⟨⟨hx,_⟩,hy,h⟩; exact ⟨hx,hy,by linarith⟩
    rw [he, MeasureTheory.Measure.volume_eq_prod]
    let f : ℝ → ℝ := fun _ => q
    let g : ℝ → ℝ := fun x => r-x
    have cf : Continuous f := continuous_const
    have cg : Continuous g := continuous_const.sub continuous_id
    have inf' : IntegrableOn f (Ioo p (r-q)) := (cf.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have ing : IntegrableOn g (Ioo p (r-q)) := (cg.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [volume_regionBetween_eq_integral inf' ing measurableSet_Ioo (fun x hx => by
      change q ≤ r-x; have := hx.2; linarith)]
    congr 1
    change (∫ x in Ioo p (r-q), (r-x)-q) = _
    rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub,
      intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id] <;>
      try exact Continuous.intervalIntegrable (by fun_prop : Continuous _) _ _
    rw [max_eq_left (by linarith)]
    simp only [smul_eq_mul]
    ring
  · have he : triangle p q r = ∅ := by
      ext z; simp only [triangle,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      rintro ⟨_,_,_⟩; linarith
    rw [he, max_eq_right (by linarith)]
    simp

end ConvexTriple
end

end ConvexTrianglesAssembly

section ConvexTriAreaAssembly

namespace ConvexTriple
open Set MeasureTheory
open scoped Matrix

private theorem positive_combo {a b u v : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1)
    (hu : 0<u) (hv : 0<v) : 0 < a*u+b*v := by
  rcases eq_or_lt_of_le ha with hz | hpos
  · rw [←hz, zero_add] at hab
    subst b
    simp [←hz,hv]
  · exact add_pos_of_pos_of_nonneg (mul_pos hpos hu) (mul_nonneg hb hv.le)

private theorem unit_open_convex : Convex ℝ (triangle 0 0 1) := by
  rintro x ⟨hx,hy,hs⟩ y ⟨hx',hy',hs'⟩ a b ha hb hab
  change 0<a*x.1+b*y.1 ∧ 0<a*x.2+b*y.2 ∧ a*x.1+b*y.1+(a*x.2+b*y.2)<1
  refine ⟨positive_combo ha hb hab hx hx', positive_combo ha hb hab hy hy', ?_⟩
  have h := positive_combo ha hb hab (sub_pos.mpr hs) (sub_pos.mpr hs')
  nlinarith only [h,hab]

private theorem unit_closure_of {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1) :
    (x,y) ∈ closure (triangle 0 0 1) := by
  let z : ℝ × ℝ := (1/4, 1/4)
  apply closure_mono (s := openSegment ℝ (x,y) z) _ (segment_subset_closure_openSegment
    (left_mem_segment ℝ (x,y) z))
  rintro w ⟨a,b,ha,hb,hab,rfl⟩
  change 0<a*x+b*(1/4) ∧ 0<a*y+b*(1/4) ∧ a*x+b*(1/4)+(a*y+b*(1/4))<1
  refine ⟨by positivity, by positivity, ?_⟩
  nlinarith only [hb,hab,mul_nonneg ha.le (sub_nonneg.mpr hxy)]

private def unit_corners : Set (ℝ×ℝ) := {(0,0), (1,0), (0,1)}

private theorem volume_unit_hull : volume (convexHull ℝ unit_corners) = ENNReal.ofReal (1/2) := by
  have hlow : triangle 0 0 1 ⊆ convexHull ℝ unit_corners := by
    rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
    let pts : Fin 3 → ℝ×ℝ := ![(0,0),(1,0),(0,1)]
    let wt : Fin 3 → ℝ := ![1-x-y,x,y]
    have hw (i : Fin 3) (_ : i∈Finset.univ) : 0≤wt i := by
      fin_cases i <;> simp [wt] <;> linarith
    have hs : ∑ i, wt i = 1 := by simp [wt,Fin.sum_univ_three]; ring
    have hp (i : Fin 3) (_ : i∈Finset.univ) : pts i ∈ convexHull ℝ unit_corners := by
      apply subset_convexHull
      fin_cases i <;> simp [unit_corners,pts]
    have hh := (convex_convexHull ℝ unit_corners).sum_mem hw hs hp
    simpa [Fin.sum_univ_three,wt,pts,Prod.smul_mk,smul_eq_mul] using hh
  have hup : convexHull ℝ unit_corners ⊆ closure (triangle 0 0 1) := by
    apply convexHull_min _ unit_open_convex.closure
    intro z hz
    rcases hz with rfl | rfl | hz
    · exact unit_closure_of (by norm_num) (by norm_num) (by norm_num)
    · exact unit_closure_of (by norm_num) (by norm_num) (by norm_num)
    · rw [Set.mem_singleton_iff] at hz
      subst z
      exact unit_closure_of (by norm_num) (by norm_num) (by norm_num)
  have hunit : volume (triangle 0 0 1) = ENNReal.ofReal (1/2) := by
    rw [volume_triangle]; norm_num
  exact le_antisymm ((measure_mono hup).trans_eq <|
    (measure_closure_of_null_frontier (unit_open_convex.addHaar_frontier volume)).trans hunit)
    (hunit ▸ measure_mono hlow)

noncomputable def earLinear (u v : ℝ×ℝ) : (ℝ×ℝ) →ₗ[ℝ] ℝ×ℝ :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![u.1,v.1;u.2,v.2]

theorem earLinear_apply (u v z : ℝ×ℝ) : earLinear u v z =
    (u.1*z.1+v.1*z.2, u.2*z.1+v.2*z.2) := Matrix.toLin_finTwoProd_apply .. 

theorem volume_affine_chart (p u v : ℝ×ℝ) (s : Set (ℝ×ℝ)) :
    volume ((fun z => p+earLinear u v z) '' s) =
    ENNReal.ofReal |u.1*v.2-u.2*v.1| * volume s := by
  rw [show (fun z => p+earLinear u v z) '' s =
      (fun z => p+z) '' ((earLinear u v) '' s) by rw [Set.image_image],
    Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap]
  simp [earLinear, LinearMap.det_toLin, Matrix.det_fin_two, mul_comm]

theorem volume_convexHull_three (p q r : ℝ×ℝ) :
    volume (convexHull ℝ {p,q,r}) =
      ENNReal.ofReal (|(q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)|/2) := by
  let f := earLinear (q-p) (r-p)
  let g := (AffineEquiv.constVAdd ℝ (ℝ×ℝ) p).toAffineMap
  have he : (fun z => p+f z) '' (convexHull ℝ unit_corners) = convexHull ℝ {p,q,r} := by
    calc
      _ = g '' (f '' (convexHull ℝ unit_corners)) := by rw [Set.image_image]; rfl
      _ = _ := by
        rw [LinearMap.image_convexHull, AffineMap.image_convexHull]
        congr 1
        have h0 : g (f (0,0)) = p := by
          ext <;> simp [g,f,earLinear_apply]
        have h1 : g (f (1,0)) = q := by
          ext <;> simp [g,f,earLinear_apply]
        have h2 : g (f (0,1)) = r := by
          ext <;> simp [g,f,earLinear_apply]
        simp only [unit_corners, Set.image_insert_eq, Set.image_singleton, h0,h1,h2]
  rw [←he, volume_affine_chart, volume_unit_hull, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  dsimp
  ring

end ConvexTriple

end ConvexTriAreaAssembly

section ConvexFanMeasureAssembly

namespace ConvexTriple
open Set MeasureTheory
open scoped BigOperators
abbrev Plane := ℝ × ℝ

def halfplaneBody {ι : Type*} (f : ι → Plane →ₗ[ℝ] ℝ) : Set Plane :=
  {x | ∀ i, f i x ≤ 1}

def dominantSector {ι : Type*} (f : ι → Plane →ₗ[ℝ] ℝ) (i : ι) : Set Plane :=
  {x | x ∈ halfplaneBody f ∧ ∀ j, f j x ≤ f i x}

theorem halfplaneBody_positive {ι : Type*} {f : ι → Plane →ₗ[ℝ] ℝ}
    (hb : Bornology.IsBounded (halfplaneBody f)) {x : Plane} (hx : x ≠ 0) :
    ∃ i, 0 < f i x := by
  by_contra! hall
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  let s := (|C|+1)/‖x‖
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : 0 ≤ s := div_nonneg (by positivity) hn.le
  have hm : s • x ∈ halfplaneBody f := by
    intro i
    rw [map_smul,smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos hs (hall i)]
  have hh := hC _ hm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs] at hh
  dsimp [s] at hh
  rw [div_mul_cancel₀ _ hn.ne'] at hh
  linarith [le_abs_self C]

theorem dominantSector_convex {ι : Type*} (f : ι → Plane →ₗ[ℝ] ℝ) (i : ι) :
    Convex ℝ (dominantSector f i) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro j
    simp only [map_add,map_smul,smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx.1 j) ha,mul_le_mul_of_nonneg_left (hy.1 j) hb]
  · intro j
    simp only [map_add,map_smul,smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) ha) (mul_le_mul_of_nonneg_left (hy.2 j) hb)

theorem sector_triangle {ι : Type*} (f : ι → Plane →ₗ[ℝ] ℝ)
    (hb : Bornology.IsBounded (halfplaneBody f)) (i : ι) (p q : Plane)
    (hface : {x ∈ halfplaneBody f | f i x = 1} = segment ℝ p q) :
    dominantSector f i = convexHull ℝ {0,p,q} := by
  have hzero : (0:Plane) ∈ dominantSector f i := by
    constructor <;> intro j <;> simp
  have hfaceSec (z : Plane) (hz : z ∈ segment ℝ p q) : z ∈ dominantSector f i := by
    rw [←hface] at hz
    exact ⟨hz.1,fun j => (hz.1 j).trans_eq hz.2.symm⟩
  apply Subset.antisymm
  · intro x hx
    by_cases hz : x = 0
    · subst x; exact subset_convexHull ℝ _ (by simp)
    obtain ⟨j,hj⟩ := halfplaneBody_positive hb hz
    have ht : 0 < f i x := hj.trans_le (hx.2 j)
    let t := f i x
    let y := t⁻¹ • x
    have hy : y ∈ segment ℝ p q := by
      rw [←hface]
      constructor
      · intro k
        change f k (t⁻¹ • x) ≤ 1
        rw [map_smul,smul_eq_mul,←div_eq_inv_mul]
        exact (div_le_one ht).2 (hx.2 k)
      · change f i (t⁻¹ • x) = 1
        rw [map_smul,smul_eq_mul]
        exact inv_mul_cancel₀ ht.ne'
    have hseg : segment ℝ p q ⊆ convexHull ℝ ({0,p,q} : Set Plane) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
    have hc := (convex_convexHull ℝ ({0,p,q} : Set Plane)).smul_mem_of_zero_mem
      (subset_convexHull ℝ _ (by simp)) (hseg hy) (show t ∈ Icc (0:ℝ) 1 from ⟨ht.le,hx.1 i⟩)
    simpa [y,smul_smul,ht.ne',t] using hc
  · apply convexHull_min _ (dominantSector_convex f i)
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with h|h|h
    · rw [h]; exact hzero
    · rw [h]; exact hfaceSec p (left_mem_segment ..)
    · rw [h]; exact hfaceSec q (right_mem_segment ..)

theorem halfplaneBody_volume {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Plane →ₗ[ℝ] ℝ)
    (hf : Function.Injective f) (hb : Bornology.IsBounded (halfplaneBody f))
    (p q : ι → Plane) (hfaces : ∀ i, {x ∈ halfplaneBody f | f i x = 1} = segment ℝ (p i) (q i)) :
    volume (halfplaneBody f) =
      ENNReal.ofReal (∑ i, |(p i).1*(q i).2 - (q i).1*(p i).2|/2) := by
  classical
  have hcover : halfplaneBody f = ⋃ i, dominantSector f i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => f k x) Finset.univ_nonempty
      exact mem_iUnion.mpr ⟨i,hx,fun j => hi j (Finset.mem_univ _)⟩
    · rintro ⟨_,⟨i,rfl⟩,hx⟩; exact hx.1
  have hd : Pairwise (Function.onFun (AEDisjoint volume) (dominantSector f)) := by
    intro i j hij
    change volume (dominantSector f i ∩ dominantSector f j) = 0
    apply measure_mono_null (t := ((f i-f j).ker : Set Plane))
    · intro x hx
      change f i x - f j x = 0
      linarith [hx.1.2 j,hx.2.2 i]
    · apply Measure.addHaar_submodule
      intro hker
      exact hf.ne hij (sub_eq_zero.mp (LinearMap.ker_eq_top.mp hker))
  rw [hcover, measure_iUnion₀ hd (fun i => (dominantSector_convex f i).nullMeasurableSet _),
    tsum_fintype,ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  apply Finset.sum_congr rfl
  intro i _
  rw [sector_triangle f hb i (p i) (q i) (hfaces i), volume_convexHull_three]
  simp [mul_comm]

end ConvexTriple

end ConvexFanMeasureAssembly

section ConvexNormalFrameAssembly

namespace ConvexTriple
open Set MeasureTheory Real
open scoped BigOperators

noncomputable def planeNormal (a : ℝ) : Plane →ₗ[ℝ] ℝ :=
  { toFun := fun x => x.1*cos a + x.2*sin a
    map_add' := by intro x y; change (x.1+y.1)*_+(x.2+y.2)*_=_; ring
    map_smul' := by intro t x; change (t*x.1)*_+(t*x.2)*_=t*_; ring }

noncomputable def tangentCoord (a : ℝ) (x : Plane) : ℝ := -x.1*sin a+x.2*cos a

noncomputable def inFrame (a h t : ℝ) : Plane := (h*cos a-t*sin a,h*sin a+t*cos a)

theorem frame_self (a h t : ℝ) : planeNormal a (inFrame a h t) = h := by
  change (h*cos a-t*sin a)*cos a+(h*sin a+t*cos a)*sin a=h
  linear_combination h * (sin_sq_add_cos_sq a)

theorem frame_reconstruct (a : ℝ) (x : Plane) :
    inFrame a (planeNormal a x) (tangentCoord a x) = x := by
  ext
  · change (x.1*cos a+x.2*sin a)*cos a-(-x.1*sin a+x.2*cos a)*sin a=x.1
    linear_combination x.1*(sin_sq_add_cos_sq a)
  · change (x.1*cos a+x.2*sin a)*sin a+(-x.1*sin a+x.2*cos a)*cos a=x.2
    linear_combination x.2*(sin_sq_add_cos_sq a)

theorem frame_offset (a b h t : ℝ) :
    planeNormal (a+b) (inFrame a h t)=h*cos b+t*sin b := by
  change (h*cos a-t*sin a)*cos (a+b)+(h*sin a+t*cos a)*sin (a+b)=_
  rw [cos_add,sin_add]
  linear_combination (h*cos b+t*sin b)*(sin_sq_add_cos_sq a)

theorem frame_det (a h s t : ℝ) :
    (inFrame a h s).1*(inFrame a h t).2-(inFrame a h t).1*(inFrame a h s).2=h*(t-s) := by
  unfold inFrame; dsimp
  linear_combination (h*(t-s))*(sin_sq_add_cos_sq a)

theorem mem_frame_segment {a h L R t : ℝ} (hl : L ≤ t) (hr : t ≤ R) :
    inFrame a h t ∈ segment ℝ (inFrame a h L) (inFrame a h R) := by
  by_cases he : L=R
  · have eqt : t=R := by linarith
    rw [eqt,he]
    exact left_mem_segment .. 
  have hp : 0<R-L := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) he)
  refine ⟨(R-t)/(R-L),(t-L)/(R-L),by positivity,by positivity,?_,?_⟩
  · field_simp; ring
  · ext <;> simp [inFrame] <;> field_simp <;> ring

theorem support_face_segment {a b d h hprev hnext : ℝ} {S : Set Plane} (hc : Convex ℝ S)
    (hb : 0<sin b) (hd : 0<sin d)
    (hs : ∀ x ∈ S, planeNormal (a-b) x ≤ hprev ∧ planeNormal (a+d) x ≤ hnext)
    (hl : inFrame a h (leftTangent b hprev h) ∈ S)
    (hr : inFrame a h (rightTangent d h hnext) ∈ S) :
    {x ∈ S | planeNormal a x=h} =
      segment ℝ (inFrame a h (leftTangent b hprev h)) (inFrame a h (rightTangent d h hnext)) := by
  ext x
  constructor
  · rintro ⟨hx,hface⟩
    let t := tangentCoord a x
    have he : inFrame a h t = x := by
      rw [←hface]; exact frame_reconstruct a x
    obtain ⟨hz1,hz2⟩ := hs x hx
    rw [←he, sub_eq_add_neg,frame_offset,Real.cos_neg,Real.sin_neg] at hz1
    rw [←he,frame_offset] at hz2
    rw [←he]
    apply mem_frame_segment
    · apply (div_le_iff₀ hb).mpr
      linarith
    · apply (le_div_iff₀ hd).mpr
      linarith
  · intro hx
    refine ⟨hc.segment_subset hl hr hx,?_⟩
    rcases hx with ⟨u,v,hu,hv,huv,rfl⟩
    simp only [map_add,map_smul,smul_eq_mul,frame_self]
    linear_combination h*huv

end ConvexTriple

end ConvexNormalFrameAssembly

section ConvexPolyVerticesAssembly

namespace ConvexTriple
open Set Filter MeasureTheory
open scoped Topology BigOperators

def planePoly {ι : Type*} (f : ι → Plane →ₗ[ℝ] ℝ) (h : ι → ℝ) : Set Plane :=
  {x | ∀ i, f i x ≤ h i}

theorem planePoly_convex {ι : Type*} (f : ι → Plane →ₗ[ℝ] ℝ) (h : ι → ℝ) :
    Convex ℝ (planePoly f h) := by
  intro x hx y hy a b ha hb hab j
  simp only [map_add,map_smul,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hx j) ha, mul_le_mul_of_nonneg_left (hy j) hb,
    congrArg (fun q : ℝ => q*h j) hab]

theorem planePoly_closed {ι : Type*} (f : ι → Plane →ₗ[ℝ] ℝ) (h : ι → ℝ) :
    IsClosed (planePoly f h) := by
  change IsClosed {x | ∀ i, f i x ≤ h i}
  simp only [ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_le (f i).continuous_of_finiteDimensional continuous_const)

theorem poly_extreme_tangent_zero {ι : Type*} [Finite ι] {f : ι → Plane →ₗ[ℝ] ℝ}
    {h : ι → ℝ} {x v : Plane} (hx : x ∈ (planePoly f h).extremePoints ℝ)
    (hv : ∀ i, f i x = h i → f i v = 0) : v = 0 := by
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, f i (x+s • v) ≤ h i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases ha : f i x = h i
    · exact Filter.Eventually.of_forall fun s => by simp [ha,hv i ha]
    · have hlo := lt_of_le_of_ne (hx.1 i) ha
      have hc : Continuous (fun s : ℝ => f i x+s*f i v) := by fun_prop
      have hh := hc.continuousAt (x:=0) |>.eventually_mem (Iio_mem_nhds (by simpa using hlo))
      exact hh.mono fun s hs => by simpa [map_add,map_smul] using hs.le
  obtain ⟨r,hr,hbound⟩ := Metric.eventually_nhds_iff.mp hsmall
  let s := r/2
  have hs : 0 < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hp : x+s • v ∈ planePoly f h := hbound (show dist s 0 < r by simpa [Real.dist_eq,abs_of_pos hs])
  have hm : x+(-s) • v ∈ planePoly f h := hbound (show dist (-s) 0 < r by simpa [Real.dist_eq,abs_of_pos hs])
  have hit := hx.2 hp hm (show x ∈ openSegment ℝ (x+s • v) (x+(-s) • v) by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    module)
  have : s • v = 0 := by simpa using add_left_cancel (show x+s • v=x+0 by simpa using hit)
  exact (smul_eq_zero.mp this).resolve_left hs.ne'

theorem plane_form_coords (f : Plane →ₗ[ℝ] ℝ) (x : Plane) :
    f x = f (1,0)*x.1 + f (0,1)*x.2 := by
  have he : x=x.1 • ((1,0):Plane)+x.2 • ((0,1):Plane) := by ext <;> simp
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

def formDet (f g : Plane →ₗ[ℝ] ℝ) := f (1,0)*g (0,1)-f (0,1)*g (1,0)

theorem extreme_two_supports {ι : Type*} [Finite ι] {f : ι → Plane →ₗ[ℝ] ℝ}
    {h : ι → ℝ} {x : Plane} (hx : x ∈ (planePoly f h).extremePoints ℝ) :
    ∃ i j, f i x = h i ∧ f j x = h j ∧ formDet (f i) (f j) ≠ 0 := by
  by_contra! hall
  have hex : ∃ i, f i x = h i ∧ (f i (1,0)≠0 ∨ f i (0,1)≠0) := by
    by_contra! hn
    have z := poly_extreme_tangent_zero (v:=((1,0):Plane)) hx (fun i hi => (hn i hi).1)
    have := congrArg Prod.fst z
    norm_num at this
  obtain ⟨i,hi,hnon⟩ := hex
  let v : Plane := (-(f i (0,1)),f i (1,0))
  have z := poly_extreme_tangent_zero (v:=v) hx (by
    intro j hj
    rw [plane_form_coords (f j)]
    change (f j (1,0))*(-(f i (0,1))) + (f j (0,1))*(f i (1,0))=0
    have he := hall i j hi hj
    unfold formDet at he
    linear_combination he)
  have hs := congrArg Prod.fst z
  have ht := congrArg Prod.snd z
  simp [v] at hs ht
  tauto

end ConvexTriple

namespace ConvexTriple
open Set

noncomputable def linesMeet (f g : Plane →ₗ[ℝ] ℝ) (h k : ℝ) : Plane :=
  ((h*g (0,1)-k*f (0,1))/formDet f g,(f (1,0)*k-g (1,0)*h)/formDet f g)

theorem linesMeet_eq_of {f g : Plane →ₗ[ℝ] ℝ} {x : Plane} {h k : ℝ}
    (hdet : formDet f g ≠ 0) (hf : f x = h) (hg : g x = k) : x = linesMeet f g h k := by
  rw [plane_form_coords f x] at hf
  rw [plane_form_coords g x] at hg
  ext
  · apply (eq_div_iff hdet).mpr
    unfold formDet
    linear_combination (g (0,1))*hf - (f (0,1))*hg
  · apply (eq_div_iff hdet).mpr
    unfold formDet
    linear_combination (f (1,0))*hg - (g (1,0))*hf

theorem poly_finite_extreme {ι : Type*} [Finite ι] (f : ι → Plane →ₗ[ℝ] ℝ) (h : ι → ℝ) :
    ((planePoly f h).extremePoints ℝ).Finite := by
  apply (finite_range (fun k : ι × ι => linesMeet (f k.1) (f k.2) (h k.1) (h k.2))).subset
  intro x hx
  obtain ⟨i,j,hi,hj,hd⟩ := extreme_two_supports hx
  exact ⟨(i,j),(linesMeet_eq_of hd hi hj).symm⟩

theorem bounded_poly_finite_hull {ι : Type*} [Finite ι] (f : ι → Plane →ₗ[ℝ] ℝ) (h : ι → ℝ)
    (hb : Bornology.IsBounded (planePoly f h)) :
    ∃ v : Finset Plane, convexHull ℝ (v : Set Plane) = planePoly f h := by
  classical
  let S := planePoly f h
  have hc : IsCompact S := Metric.isCompact_of_isClosed_isBounded (planePoly_closed f h) hb
  have hfin := poly_finite_extreme f h
  refine ⟨hfin.toFinset,?_⟩
  rw [Finite.coe_toFinset]
  have hh := closure_convexHull_extremePoints hc (planePoly_convex f h)
  rwa [(hfin.isCompact_convexHull ℝ).isClosed.closure_eq] at hh

end ConvexTriple

end ConvexPolyVerticesAssembly

section ConvexPolarPolygonAssembly

namespace ConvexTriple
open Set Metric

def coordinateForm (p : Plane) : Plane →ₗ[ℝ] ℝ :=
  { toFun := fun x => p.1*x.1+p.2*x.2
    map_add' := by intro a b; change _*(a.1+b.1)+_*(a.2+b.2)=_; ring
    map_smul' := by intro t a; change _*(t*a.1)+_*(t*a.2)=t*_; ring }

theorem coordinateForm_swap (p q : Plane) : coordinateForm p q = coordinateForm q p := by
  change p.1*q.1+p.2*q.2=_
  unfold coordinateForm; dsimp; ring

def planePolar (S : Set Plane) : Set Plane := {z | ∀ p ∈ S, coordinateForm p z ≤ 1}

theorem planePolar_hull (S : Set Plane) : planePolar (convexHull ℝ S)=planePolar S := by
  ext z
  constructor
  · intro hz p hp; exact hz p (subset_convexHull ℝ S hp)
  · intro hz p hp
    rw [coordinateForm_swap]
    apply (convexHull_min (t := {q | coordinateForm z q ≤ 1}) ?_
      (convex_halfSpace_le (coordinateForm z).isLinear 1)) hp
    intro q hq
    exact (coordinateForm_swap z q).le.trans (hz q hq)

theorem plane_bipolar {S : Set Plane} (hc : Convex ℝ S) (hs : IsClosed S) (hz : (0:Plane)∈S) :
    planePolar (planePolar S)=S := by
  ext x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨f,u,hfx,hrest⟩ := geometric_hahn_banach_point_closed hc hs hn
    have hu : u<0 := by simpa using hrest 0 hz
    let p : Plane := (f (1,0)/u,f (0,1)/u)
    have hf (q : Plane) : coordinateForm p q = f q/u := by
      rw [← f.coe_coe,plane_form_coords f.toLinearMap q]
      change (f (1,0)/u)*q.1+(f (0,1)/u)*q.2=(f (1,0)*q.1+f (0,1)*q.2)/u
      ring
    have hp : p ∈ planePolar S := by
      intro q hq
      rw [coordinateForm_swap,hf]
      apply (div_le_iff_of_neg hu).mpr
      linarith [hrest q hq]
    have hh := hx p hp
    rw [hf] at hh
    have := (div_le_iff_of_neg hu).mp hh
    linarith
  · intro hx z hz'
    exact (coordinateForm_swap z x).le.trans (hz' x hx)

theorem planePolar_bounded {S : Set Plane} (hc : (0:Plane) ∈ interior S) :
    Bornology.IsBounded (planePolar S) := by
  obtain ⟨ε,he,heS⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let r := ε/2
  have hr : 0<r := by dsimp [r]; linarith
  have hrε : r<ε := by dsimp [r]; linarith
  have inside (u v : ℝ) (hu : |u|≤r) (hv : |v|≤r) : (u,v) ∈ S := by
    apply heS
    change dist ((u,v):Plane) 0 < ε
    rw [dist_zero_right,Prod.norm_def]
    change max |u| |v| < ε
    exact (max_le hu hv).trans_lt hrε
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨1/r,?_⟩
  intro z hz
  have hrabs : |r|=r := abs_of_pos hr
  have hrabs' : |-r|=r := by simp [hrabs]
  have rpos : |(0:ℝ)|≤r := by simpa using hr.le
  have xp := hz (r,0) (inside _ _ hrabs.le rpos)
  have xm := hz (-r,0) (inside _ _ hrabs'.le rpos)
  have yp := hz (0,r) (inside _ _ rpos hrabs.le)
  have ym := hz (0,-r) (inside _ _ rpos hrabs'.le)
  simp [coordinateForm] at xp xm yp ym
  rw [Prod.norm_def]
  change max |z.1| |z.2| ≤ 1/r
  have hab (w : ℝ) (hw : r*w≤1) (hw' : -(r*w)≤1) : |w|≤1/r := by
    apply (le_div_iff₀ hr).2
    rw [←abs_of_pos hr,←abs_mul, abs_le]
    constructor <;> linarith [mul_comm w r]
  exact max_le (hab _ xp xm) (hab _ yp ym)

theorem hull_finite_halfplanes (v : Finset Plane) (hz : (0:Plane) ∈ interior (convexHull ℝ (v : Set Plane))) :
    ∃ normals : Finset Plane, convexHull ℝ (v:Set Plane) = planePolar (normals:Set Plane) := by
  classical
  let S := convexHull ℝ (v:Set Plane)
  have he : planePolar S = planePoly (fun i : v => coordinateForm i.val) (fun _ => 1) := by
    rw [show planePolar S=planePolar (v:Set Plane) from planePolar_hull _]
    ext z
    exact ⟨fun h i => h i i.property,fun h i hi => h ⟨i,hi⟩⟩
  have hb := planePolar_bounded hz
  rw [he] at hb
  obtain ⟨w,hw⟩ := bounded_poly_finite_hull _ _ hb
  refine ⟨w,?_⟩
  change S=planePolar (w:Set Plane)
  rw [←planePolar_hull (w:Set Plane),hw,←he,plane_bipolar (convex_convexHull ℝ _) (v.finite_toSet.isCompact_convexHull ℝ).isClosed (interior_subset hz)]

end ConvexTriple

end ConvexPolarPolygonAssembly

section ConvexPolarEdgeAssembly

namespace ConvexTriple
open Set
theorem polar_ray_extreme {S : Set Plane} (hc : Convex ℝ S) (ho : (0:Plane) ∈ S)
    {u v w : Plane} (hu : u ∈ S.extremePoints ℝ) (hv : v ∈ S) (hw : w ∈ S)
    (hune : u ≠ 0) {s t : ℝ} (ht : t ≤ 0) (hs : 1 < s+t) (he : w=s • u+t • v) :
    False := by
  have hs1 : 1<s := by linarith
  have hpos : 0<s := by linarith
  let k := -t/(s-1)
  have hk : k ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (neg_nonneg.mpr ht) (by linarith),?_⟩
    apply (div_le_one (by linarith : 0<s-1)).mpr
    linarith
  have hklt : k<1 := (div_lt_one (by linarith : 0<s-1)).mpr (by linarith)
  have hkv : k • v ∈ S := hc.smul_mem_of_zero_mem ho hv hk
  have hh : u ∈ openSegment ℝ (k • v) w := by
    refine ⟨(s-1)/s,1/s,div_pos (by linarith) hpos,by positivity,?_,?_⟩
    · field_simp; ring
    · rw [he, smul_add, smul_smul, smul_smul, smul_smul]
      have h1 : 1/s*s=1 := by field_simp
      have h2 : (s-1)/s*k=-(1/s*t) := by dsimp [k]; field_simp [sub_ne_zero.mpr hs1.ne', hpos.ne']
      rw [h1,h2,one_smul,neg_smul]; abel
  have heq : k • v=u := hu.2 hkv hw hh
  by_cases hk0 : k=0
  · exact hune (by simpa [hk0] using heq.symm)
  have hposk := lt_of_le_of_ne hk.1 (Ne.symm hk0)
  have hu' : u ∈ openSegment ℝ (0:Plane) v := by
    exact ⟨1-k,k,sub_pos.mpr hklt,hposk,by ring,by simpa using heq⟩
  exact hune (hu.2 ho hv hu').symm

theorem polar_edge_support {S : Set Plane} (hc : Convex ℝ S) (ho : (0:Plane) ∈ S)
    {u v : Plane} (hu : u ∈ S.extremePoints ℝ) (hv : v ∈ S.extremePoints ℝ)
    (hun : u≠0) (hvn : v≠0) {w : Plane} (hw : w ∈ S) {s t : ℝ}
    (he : w=s • u+t • v) (hgap : s ≤ 0 ∨ t ≤ 0) : s+t≤1 := by
  by_contra! hgt
  rcases hgap with h|h
  · exact polar_ray_extreme hc ho hv hu.1 hw hvn h (by linarith : 1<t+s)
      (by simpa [add_comm] using he)
  · exact polar_ray_extreme hc ho hu hv.1 hw hun h hgt he

end ConvexTriple

namespace ConvexTriple
open Set
private theorem exterior_line_misses_extreme {S : Set Plane} {u v w : Plane}
    (hu : u ∈ S.extremePoints ℝ) (hv : v ∈ S) (hw : w ∈ S) (wu : w≠u)
    {s t : ℝ} (ht : t≤0) (hs : s+t=1) (he : w=s • u+t • v) : False := by
  by_cases ht0 : t=0
  · have hs1 : s=1 := by linarith
    exact wu (by simpa [ht0,hs1] using he)
  have htn : t<0 := lt_of_le_of_ne ht ht0
  have hsp : 0<s := by linarith
  apply wu (hu.2 hw hv ?_)
  refine ⟨1/s,-t/s,by positivity,div_pos (neg_pos.mpr htn) hsp,?_,?_⟩
  · field_simp
    linarith
  · rw [he,smul_add, smul_smul, smul_smul]
    simp only [one_div,inv_mul_cancel₀ hsp.ne',one_smul]
    rw [show -t/s=-(s⁻¹*t) by ring,neg_smul]
    abel

theorem polar_edge_strict {S : Set Plane} (hc : Convex ℝ S) (ho : (0:Plane) ∈ S)
    {u v : Plane} (hu : u ∈ S.extremePoints ℝ) (hv : v ∈ S.extremePoints ℝ)
    (hun : u≠0) (hvn : v≠0) {w : Plane} (hw : w ∈ S) (hwu : w≠u) (hwv : w≠v)
    {s t : ℝ} (he : w=s • u+t • v) (hgap : s ≤ 0 ∨ t ≤ 0) : s+t<1 := by
  apply lt_of_le_of_ne (polar_edge_support hc ho hu hv hun hvn hw he hgap)
  intro eq
  rcases hgap with hs|ht
  · exact exterior_line_misses_extreme hv hu.1 hw hwv hs (by linarith : t+s=1)
      (by simpa [add_comm] using he)
  · exact exterior_line_misses_extreme hu hv.1 hw hwu ht eq he
end ConvexTriple

end ConvexPolarEdgeAssembly

section ConvexRadialPointsAssembly

namespace ConvexTriple
open Real Set

noncomputable def unitDir (a : ℝ) : Plane := (cos a,sin a)
noncomputable def pointAngle (p : Plane) : ℝ := (⟨p.1,p.2⟩ : ℂ).arg
noncomputable def pointMag (p : Plane) : ℝ := ‖(⟨p.1,p.2⟩ : ℂ)‖

theorem mag_pos {p : Plane} (hp : p ≠ 0) : 0 < pointMag p := by
  apply norm_pos_iff.mpr
  intro he
  apply hp
  exact Prod.ext (congrArg Complex.re he) (congrArg Complex.im he)

theorem pointAngle_range (p : Plane) : -π < pointAngle p ∧ pointAngle p ≤ π :=
  ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩

theorem radial_eq {p : Plane} (hp : p≠0) : p=pointMag p • unitDir (pointAngle p) := by
  let q : ℂ := ⟨p.1,p.2⟩
  have hq : q≠0 := norm_pos_iff.mp (mag_pos hp)
  ext
  · change q.re=‖q‖*cos q.arg
    rw [Complex.cos_arg hq]; field_simp
  · change q.im=‖q‖*sin q.arg
    rw [Complex.sin_arg]; field_simp

theorem distinct_extremes_angles {S : Set Plane} (hz : (0:Plane)∈S) {u v : Plane}
    (hu : u ∈ S.extremePoints ℝ) (hv : v ∈ S.extremePoints ℝ)
    (hnu : u≠0) (hnv : v≠0) (he : pointAngle u=pointAngle v) : u=v := by
  have small {p q : Plane} (hp : p ∈ S.extremePoints ℝ) (hq : q ∈ S) (hnp : p≠0)
      (hnq : q≠0) (ha : pointAngle p=pointAngle q) (le : pointMag p ≤ pointMag q) : p=q := by
    have heq : p=(pointMag p/pointMag q) • q := by
      conv_lhs => rw [radial_eq hnp,ha]
      conv_rhs => arg 2; rw [radial_eq hnq]
      rw [smul_smul,div_mul_cancel₀ _ (mag_pos hnq).ne']
    by_cases hm : pointMag p=pointMag q
    · simpa [hm,(mag_pos hnq).ne'] using heq
    let t := pointMag p/pointMag q
    have ht : 0<t := div_pos (mag_pos hnp) (mag_pos hnq)
    have hl : t<1 := (div_lt_one (mag_pos hnq)).mpr (lt_of_le_of_ne le hm)
    have hseg : p ∈ openSegment ℝ (0:Plane) q :=
      ⟨1-t,t,sub_pos.mpr hl,ht,by ring,by simpa [t] using heq.symm⟩
    exact (hnp (hp.2 hz hq hseg).symm).elim
  rcases le_total (pointMag u) (pointMag v) with hl|hl
  · exact small hu hv.1 hnu hnv he hl
  · exact (small hv hu.1 hnv hnu he.symm hl).symm

theorem coordinates_dir (a b : ℝ) (r : ℝ) :
    coordinateForm (r • unitDir a) (unitDir b)=r*cos (a-b) := by
  change r*cos a*cos b+r*sin a*sin b=_
  rw [cos_sub]; ring

end ConvexTriple

end ConvexRadialPointsAssembly

section ConvexAngularIncidenceAssembly

namespace ConvexTriple
open Real Set

theorem normal_eq_of_trig {a b : ℝ} (hc : cos a=cos b) (hs : sin a=sin b) :
    planeNormal a=planeNormal b := by
  apply LinearMap.ext
  intro x
  change _*cos a+_*sin a=_*cos b+_*sin b
  rw [hc,hs]

theorem gap_strictly_less_pi {n : ℕ} (a : Fin (n+1) → ℝ) (hm : StrictMono a)
    (hr : ∀ i,-π<a i ∧ a i≤π)
    (hfull : ∀ x : Plane, x≠0 → ∃ i, 0<planeNormal (a i) x) (i : Fin (n+1)) :
    forwardGap a i<π := by
  by_contra! large
  let x := inFrame (a i) 0 1
  have hn : x≠0 := by
    intro he
    have h := frame_offset (a i) (π/2) 0 1
    change planeNormal (a i+π/2) x=_ at h
    simp [he] at h
  obtain ⟨j,hj⟩ := hfull x hn
  obtain ⟨hc,hs⟩ := offset_periodic a i j
  change 0<planeNormal (a j) (inFrame (a i) 0 1) at hj
  rw [←normal_eq_of_trig hc hs,frame_offset,zero_mul,one_mul,zero_add] at hj
  obtain ⟨h,ht⟩ := offset_gap_or_zero a hm hr i j
  rcases h with h|h
  · simp [h] at hj
  · have hnp : sin (angleOffset a i j-2*π) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    rw [sin_sub_two_pi] at hnp
    exact hj.not_ge hnp

theorem angular_pair_expand (a d z r s t : ℝ) (hr : r≠0) (hs : s≠0) (hd : sin d≠0) :
    t • unitDir (a+z) =
      (t*sin (d-z)/(r*sin d)) • (r • unitDir a) +
      (t*sin z/(s*sin d)) • (s • unitDir (a+d)) := by
  ext <;> simp only [unitDir,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  · rw [cos_add,cos_add,sin_sub]; field_simp [hr,hs,hd]; ring
  · rw [sin_add,sin_add,sin_sub]; field_simp [hr,hs,hd]; ring

theorem exterior_coefficient {d z r s t : ℝ} (hd : 0<d) (hdπ : d<π) (hz : d≤z) (hzπ : z≤2*π)
    (hr : 0<r) (hs : 0<s) (ht : 0≤t) :
    t*sin (d-z)/(r*sin d) ≤ 0 ∨ t*sin z/(s*sin d) ≤ 0 := by
  have hsd := sin_pos_of_pos_of_lt_pi hd hdπ
  rcases le_total z π with hz'|hz'
  · left
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ht (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))
      (mul_pos hr hsd).le
  · right
    have h : sin (z-2*π)≤0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    rw [sin_sub_two_pi] at h
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht h) (mul_pos hs hsd).le

end ConvexTriple

end ConvexAngularIncidenceAssembly

section ConvexPrimalIncidenceAssembly

namespace ConvexTriple
open Set Real
private theorem dir_congr {a b : ℝ} (hc : cos a=cos b) (hs : sin a=sin b) : unitDir a=unitDir b :=
  Prod.ext hc hs

theorem direction_gap {n : ℕ} (a : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    cos (a i+forwardGap a i)=cos (a (finRotate _ i)) ∧
      sin (a i+forwardGap a i)=sin (a (finRotate _ i)) := by
  by_cases h : i=Fin.last n
  · have he : a i+forwardGap a i=a (finRotate _ i)+2*π := by simp [forwardGap,h]; ring
    rw [he,cos_add_two_pi,sin_add_two_pi]
    exact ⟨rfl,rfl⟩
  · have he : a i+forwardGap a i=a (finRotate _ i) := by simp [forwardGap,h]
    rw [he]
    exact ⟨rfl,rfl⟩

theorem offset_pos_of_ne {n : ℕ} (a : Fin (n+1) → ℝ) (hm : StrictMono a)
    (hr : ∀ i,-π<a i ∧ a i≤π) {i k : Fin (n+1)} (hk : k≠i) : 0<angleOffset a i k := by
  by_cases h : k < i
  · simp only [angleOffset,if_pos h]
    linarith [(hr k).1,(hr i).2]
  · have hlt : i < k := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hk)
    simpa [angleOffset,h] using sub_pos.mpr (hm hlt)

theorem remote_facet_strict {n : ℕ} {P : Set Plane} (hconv : Convex ℝ P) (hzero : (0:Plane)∈P)
    (p : Fin (n+1) → Plane) (hext : ∀ i,p i ∈ P.extremePoints ℝ) (hn : ∀ i,p i≠0)
    (hm : StrictMono (pointAngle ∘ p)) (i k : Fin (n+1)) (hk : k≠i) (hk' : k≠finRotate _ i)
    (hπ : forwardGap (pointAngle ∘ p) i<π) {z : Plane}
    (hz1 : coordinateForm (p i) z=1) (hz2 : coordinateForm (p (finRotate _ i)) z=1) :
    coordinateForm (p k) z < 1 := by
  let a := pointAngle ∘ p
  let d := forwardGap a i
  let w := angleOffset a i k
  let j := finRotate (n+1) i
  let r := pointMag (p i)
  let s := pointMag (p j)
  let t := pointMag (p k)
  have hnorm (u) : 0 < pointMag (p u) := mag_pos (hn u)
  have hrange (u) : -π<a u ∧ a u≤π := pointAngle_range _
  have hd : 0<d := gap_pos a hm hrange i
  have hsd := sin_pos_of_pos_of_lt_pi hd hπ
  obtain ⟨hc1,hs1⟩ := direction_gap a i
  obtain ⟨hc2,hs2⟩ := offset_periodic a i k
  have hj : s • unitDir (a i+d)=p j := by
    rw [dir_congr hc1 hs1]; exact (radial_eq (hn j)).symm
  have hw : t • unitDir (a i+w)=p k := by
    rw [dir_congr hc2 hs2]; exact (radial_eq (hn k)).symm
  have hu : r • unitDir (a i)=p i := (radial_eq (hn i)).symm
  have hlin := angular_pair_expand (a i) d w r s t (hnorm i).ne' (hnorm j).ne' hsd.ne'
  rw [hw,hj,hu] at hlin
  obtain ⟨hzoff,hzmax⟩ := offset_gap_or_zero a hm hrange i k
  have hge : d≤w := hzoff.resolve_left (offset_pos_of_ne a hm hrange hk).ne'
  have hneg := exterior_coefficient hd hπ hge hzmax.le (hnorm i) (hnorm j) (hnorm k).le
  have pinj : Function.Injective p := by
    intro u v he
    apply hm.injective
    exact congrArg pointAngle he
  have hslt := polar_edge_strict hconv hzero (hext i) (hext j) (hn i) (hn j) (hext k).1
    (pinj.ne hk) (pinj.ne hk') hlin hneg
  rw [coordinateForm_swap]
  have he := congrArg (coordinateForm z) hlin
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,coordinateForm_swap z (p i),
    coordinateForm_swap z (p j),hz1,hz2,mul_one,mul_one] at he
  rw [he]
  exact hslt

end ConvexTriple

end ConvexPrimalIncidenceAssembly

section ConvexPolarDirectionsAssembly

namespace ConvexTriple
open Set Filter
open scoped Topology

theorem zero_in_polar_interior (v : Finset Plane) :
    (0 : Plane) ∈ interior (planePolar (convexHull ℝ (v:Set Plane))) := by
  rw [planePolar_hull,mem_interior_iff_mem_nhds]
  have hall : ∀ᶠ x : Plane in 𝓝 0, ∀ i : v, coordinateForm i.val x < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    have hc := (coordinateForm i.val).continuous_of_finiteDimensional
    exact hc.continuousAt.eventually_mem (Iio_mem_nhds (by simp))
  exact hall.mono (fun x hx i hi => (hx ⟨i,hi⟩).le)

theorem enumerate_polar_extremes (v : Finset Plane) (hzero : (0:Plane)∈interior (convexHull ℝ (v:Set Plane))) :
    ∃ (n : ℕ) (p : Fin (n+1) → Plane),
      range p = (planePolar (convexHull ℝ (v:Set Plane))).extremePoints ℝ ∧
      StrictMono (pointAngle ∘ p) ∧
      convexHull ℝ (v:Set Plane) = planePolar (range p) ∧
      (∀ i,p i≠0) := by
  classical
  let K := convexHull ℝ (v:Set Plane)
  let S := planePolar K
  let E := S.extremePoints ℝ
  have hrep : S = planePoly (fun i : v => coordinateForm i.val) (fun _ => 1) := by
    dsimp only [S,K]; rw [planePolar_hull]
    ext z
    exact ⟨fun h i => h i i.property,fun h i hi => h ⟨i,hi⟩⟩
  have hfin : E.Finite := by dsimp only [E]; rw [hrep]; exact poly_finite_extreme _ _
  have hsC : Convex ℝ S := hrep ▸ planePoly_convex _ _
  have hclosed : IsClosed S := hrep ▸ planePoly_closed _ _
  have hcomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed (planePolar_bounded hzero)
  have hz : (0:Plane)∈interior S := zero_in_polar_interior v
  have hne : E.Nonempty := hcomp.extremePoints_nonempty ⟨0,interior_subset hz⟩
  have hnall (x : E) : (x:Plane) ≠ 0 := by
    intro he
    have h := x.property
    rw [he] at h
    exact (disjoint_left.mp (disjoint_interior_extremePoints S)) hz h
  have hh : convexHull ℝ E=S := by
    have q := closure_convexHull_extremePoints hcomp hsC
    rwa [(hfin.isCompact_convexHull ℝ).isClosed.closure_eq] at q
  let := hfin.fintype
  let : Nonempty E := hne.to_subtype
  have hpos := Fintype.card_pos (α:=E)
  obtain ⟨e,he⟩ := angles_can_sort (fun x : E => pointAngle x.val) (by
    intro x y hxy
    exact Subtype.ext (distinct_extremes_angles (interior_subset hz) x.2 y.2 (hnall x) (hnall y) hxy))
  cases hcard : Fintype.card E with
  | zero => omega
  | succ n =>
    let iso : Fin (n+1) ≃ E := (finCongr hcard.symm).trans e
    let p := fun i => (iso i).val
    have hr : range p=E := by
      ext x
      exact ⟨fun ⟨i,hi⟩ => hi ▸ (iso i).property,fun hx =>
        ⟨iso.symm ⟨x,hx⟩,by simp [p]⟩⟩
    refine ⟨n,p,hr,?_,?_,fun i => hnall (iso i)⟩
    · intro i j hij
      exact he (show finCongr hcard.symm i < finCongr hcard.symm j from hij)
    · rw [hr,←planePolar_hull E,hh]
      exact (plane_bipolar (convex_convexHull ℝ _) (v.finite_toSet.isCompact_convexHull ℝ).isClosed
        (interior_subset hzero)).symm

end ConvexTriple

end ConvexPolarDirectionsAssembly

section ConvexSupportedAreaAssembly

namespace ConvexTriple
open Set MeasureTheory Real
open scoped BigOperators

theorem supportedPolygon_volume {ι : Type*} [Fintype ι] [Nonempty ι] (next : Equiv.Perm ι)
    (a gap h : ι → ℝ) (hh : ∀ i,0<h i) (hg : ∀ i,0<sin (gap i))
    (hpos : ∀ i, planeNormal (a i+gap i) = planeNormal (a (next i)))
    (hneg : ∀ i, planeNormal (a i-gap (next.symm i)) = planeNormal (a (next.symm i)))
    (hinj : Function.Injective (fun i => (h i)⁻¹ • planeNormal (a i)))
    (hb : Bornology.IsBounded (planePoly (fun i => planeNormal (a i)) h))
    (hl : ∀ i, inFrame (a i) (h i)
      (leftTangent (gap (next.symm i)) (h (next.symm i)) (h i)) ∈ planePoly (fun i => planeNormal (a i)) h)
    (hr : ∀ i, inFrame (a i) (h i)
      (rightTangent (gap i) (h i) (h (next i))) ∈ planePoly (fun i => planeNormal (a i)) h) :
    volume.real (planePoly (fun i => planeNormal (a i)) h) =
      -(∑ i,signedTurn (gap i) (h i) (h (next i)))/2 := by
  let f := fun i => (h i)⁻¹ • planeNormal (a i)
  let L := fun i => leftTangent (gap (next.symm i)) (h (next.symm i)) (h i)
  let R := fun i => rightTangent (gap i) (h i) (h (next i))
  let S := planePoly (fun i => planeNormal (a i)) h
  have hset : halfplaneBody f = S := by
    ext x
    change (∀ i,(h i)⁻¹*(planeNormal (a i) x)≤1) ↔ (∀ i, planeNormal (a i) x ≤ h i)
    simp only [← div_eq_inv_mul, div_le_one (hh _)]
  have hface i : {x∈halfplaneBody f | f i x=1} =
      segment ℝ (inFrame (a i) (h i) (L i)) (inFrame (a i) (h i) (R i)) := by
    have he : {x∈halfplaneBody f | f i x=1} = {x∈S | planeNormal (a i) x=h i} := by
      rw [hset]
      ext x
      change (_ ∧ (h i)⁻¹*(planeNormal (a i) x)=1) ↔ _
      rw [←div_eq_inv_mul,div_eq_one_iff_eq (hh i).ne']
      rfl
    rw [he]
    apply support_face_segment (planePoly_convex _ _) (hg _) (hg _) _ (hl i) (hr i)
    intro x hx
    rw [hpos,hneg]
    exact ⟨hx _,hx _⟩
  have hLR i : L i ≤ R i := by
    have hleft := hl i (next i)
    change planeNormal (a (next i)) (inFrame (a i) (h i) (L i)) ≤ h (next i) at hleft
    rw [←hpos i,frame_offset] at hleft
    apply (le_div_iff₀ (hg i)).mpr
    linarith
  have hv := halfplaneBody_volume f hinj (hset.symm ▸ hb) _ _ hface
  rw [hset] at hv
  have heq i : |(inFrame (a i) (h i) (L i)).1*(inFrame (a i) (h i) (R i)).2
        -(inFrame (a i) (h i) (R i)).1*(inFrame (a i) (h i) (L i)).2| =
        h i*fanLength next gap h i := by
    rw [frame_det,abs_of_nonneg (mul_nonneg (hh i).le (sub_nonneg.mpr (hLR i)))]
    rfl
  simp only [heq] at hv
  have hp : 0 ≤ ∑ i,h i*fanLength next gap h i/2 := by
    apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (mul_nonneg (hh i).le (sub_nonneg.mpr (hLR i))) (by norm_num)
  change (volume S).toReal=_
  rw [hv,ENNReal.toReal_ofReal hp,←Finset.sum_div]
  exact fan_area_by_support next gap h

end ConvexTriple

end ConvexSupportedAreaAssembly

section ConvexOrderedPolygonAssembly

namespace ConvexTriple
open Real Set MeasureTheory
open scoped BigOperators

/-- Ordered vertices of the polar body give normalized supporting inequalities. -/
structure OrderedPolar (n : ℕ) where
  p : Fin (n+1) → Plane
  polar : Set Plane
  convex_polar : Convex ℝ polar
  origin_polar : (0:Plane)∈polar
  extreme : ∀ i,p i ∈ polar.extremePoints ℝ
  nonzero : ∀ i,p i≠0
  sorted : StrictMono (pointAngle ∘ p)
  bounded : Bornology.IsBounded (planePolar (range p))

theorem orderedPolar_of_hull (v : Finset Plane) (hc : (0:Plane)∈interior (convexHull ℝ (v:Set Plane))) :
    ∃ (n : ℕ) (D : OrderedPolar n), convexHull ℝ (v:Set Plane) = planePolar (range D.p) := by
  classical
  obtain ⟨n,p,hr,hs,hk,hn⟩ := enumerate_polar_extremes v hc
  let P := planePolar (convexHull ℝ (v:Set Plane))
  have hp : P = planePoly (fun i : v => coordinateForm i.val) (fun _ => 1) := by
    dsimp [P]; rw [planePolar_hull]
    ext x
    exact ⟨fun h i => h i i.property,fun h i hi => h ⟨i,hi⟩⟩
  let D : OrderedPolar n :=
    { p:=p, polar:=P, convex_polar:=hp ▸ planePoly_convex _ _
      origin_polar:=interior_subset (zero_in_polar_interior v)
      extreme:=fun i => hr ▸ (mem_range_self i : p i ∈ range p)
      nonzero:=hn, sorted:=hs
      bounded:= hk ▸ (v.finite_toSet.isCompact_convexHull ℝ).isBounded }
  exact ⟨n,D,hk⟩

namespace OrderedPolar
variable {n : ℕ} (D : OrderedPolar n)
abbrev next := finRotate (n+1)
noncomputable def angle (i : Fin (n+1)) := pointAngle (D.p i)
noncomputable def height (i : Fin (n+1)) := (pointMag (D.p i))⁻¹
noncomputable def gap (i : Fin (n+1)) := forwardGap D.angle i
noncomputable def vertex (i : Fin (n+1)) :=
  inFrame (D.angle i) (D.height i) (rightTangent (D.gap i) (D.height i) (D.height (next i)))
def body := planePolar (range D.p)

theorem angle_range i : -π<D.angle i ∧ D.angle i≤π := pointAngle_range _
theorem height_pos i : 0<D.height i := inv_pos.mpr (mag_pos (D.nonzero i))
theorem coord_normal i x : coordinateForm (D.p i) x = pointMag (D.p i)*planeNormal (D.angle i) x := by
  have he := radial_eq (D.nonzero i)
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change (D.p i).1=pointMag (D.p i)*cos (D.angle i) at hx
  change (D.p i).2=pointMag (D.p i)*sin (D.angle i) at hy
  change (D.p i).1*x.1+(D.p i).2*x.2=_*(x.1*cos (D.angle i)+x.2*sin (D.angle i))
  rw [hx,hy]; ring

theorem body_halfplane : D.body=halfplaneBody (fun i => coordinateForm (D.p i)) := by
  ext x
  exact ⟨fun h j => h _ (mem_range_self j),fun h j ⟨i,hi⟩ => hi ▸ h i⟩

theorem body_planePoly : D.body=planePoly (fun i => planeNormal (D.angle i)) D.height := by
  rw [D.body_halfplane]
  ext x
  change (∀ i,coordinateForm (D.p i) x ≤ 1) ↔ ∀ i, planeNormal (D.angle i) x ≤ D.height i
  simp only [D.coord_normal]
  constructor <;> intro h i <;> have hp := mag_pos (D.nonzero i)
  · change _≤(pointMag (D.p i))⁻¹
    rw [←one_div]; exact (le_div_iff₀ hp).mpr (by simpa [mul_comm] using h i)
  · have he := (le_div_iff₀ hp).mp (show planeNormal (D.angle i) x≤1/pointMag (D.p i) by
        simpa [height,one_div] using h i)
    simpa [mul_comm] using he

theorem gap_pos i : 0<D.gap i := ConvexTriple.gap_pos _ D.sorted D.angle_range i
theorem gap_lt_pi i : D.gap i<π := by
  apply gap_strictly_less_pi _ D.sorted D.angle_range _ i
  intro x hx
  obtain ⟨j,hj⟩ := halfplaneBody_positive (D.body_halfplane ▸ (show Bornology.IsBounded D.body from D.bounded)) hx
  rw [D.coord_normal] at hj
  exact ⟨j,pos_of_mul_pos_right hj (mag_pos (D.nonzero j)).le⟩

theorem normal_next i : planeNormal (D.angle i+D.gap i)=planeNormal (D.angle (next i)) :=
  normal_eq_of_trig (direction_gap D.angle i).1 (direction_gap D.angle i).2

theorem vertex_on_own i : planeNormal (D.angle i) (D.vertex i)=D.height i := frame_self ..
theorem vertex_on_next i : planeNormal (D.angle (next i)) (D.vertex i)=D.height (next i) := by
  rw [←D.normal_next i,vertex,frame_offset]
  unfold rightTangent
  field_simp [(sin_pos_of_pos_of_lt_pi (D.gap_pos i) (D.gap_lt_pi i)).ne']
  ring

theorem vertex_coord_own i : coordinateForm (D.p i) (D.vertex i)=1 := by
  rw [D.coord_normal,D.vertex_on_own,height,mul_inv_cancel₀ (mag_pos (D.nonzero _)).ne']

theorem vertex_coord_next i : coordinateForm (D.p (next i)) (D.vertex i)=1 := by
  rw [D.coord_normal,D.vertex_on_next,height,mul_inv_cancel₀ (mag_pos (D.nonzero _)).ne']

theorem vertex_strict {i k} (hk : k≠i) (hk' : k≠next i) :
    coordinateForm (D.p k) (D.vertex i)<1 :=
  remote_facet_strict D.convex_polar D.origin_polar D.p D.extreme D.nonzero D.sorted i k hk hk'
    (D.gap_lt_pi i) (D.vertex_coord_own i) (D.vertex_coord_next i)

theorem vertex_mem i : D.vertex i ∈ D.body := by
  rw [D.body_halfplane]
  intro k
  by_cases h : k=i
  · subst k; exact (D.vertex_coord_own i).le
  by_cases h' : k=next i
  · subst k; exact (D.vertex_coord_next i).le
  exact (D.vertex_strict h h').le

end OrderedPolar
end ConvexTriple

end ConvexOrderedPolygonAssembly

section ConvexOrderedAreaAssembly

namespace ConvexTriple.OrderedPolar
open Real Set MeasureTheory
open scoped BigOperators
variable {n : ℕ} (D : OrderedPolar n)

theorem sin_gap i : 0<sin (D.gap i) := sin_pos_of_pos_of_lt_pi (D.gap_pos i) (D.gap_lt_pi i)

theorem normal_previous (i : Fin (n+1)) :
    planeNormal (D.angle i-D.gap (next.symm i)) = planeNormal (D.angle (next.symm i)) := by
  let j := next.symm i
  have hj : next j = i := Equiv.apply_symm_apply _ _
  obtain ⟨hc,hs⟩ := direction_gap D.angle j
  change cos (D.angle j+D.gap j)=cos (D.angle (next j)) at hc
  change sin (D.angle j+D.gap j)=sin (D.angle (next j)) at hs
  rw [hj] at hc hs
  apply normal_eq_of_trig
  · change cos (D.angle i-D.gap j)=_
    rw [cos_sub,←hc,←hs,cos_add,sin_add]
    linear_combination cos (D.angle j)*(sin_sq_add_cos_sq (D.gap j))
  · change sin (D.angle i-D.gap j)=_
    rw [sin_sub,←hc,←hs,cos_add,sin_add]
    linear_combination sin (D.angle j)*(sin_sq_add_cos_sq (D.gap j))

theorem previous_frame (i : Fin (n+1)) :
    inFrame (D.angle i) (D.height i)
      (leftTangent (D.gap (next.symm i)) (D.height (next.symm i)) (D.height i)) =
        D.vertex (next.symm i) := by
  let j := next.symm i
  have hj : next j=i := Equiv.apply_symm_apply _ _
  have hon := D.vertex_on_next j
  rw [hj] at hon
  let t := tangentCoord (D.angle i) (D.vertex j)
  have hf : inFrame (D.angle i) (D.height i) t = D.vertex j := by
    rw [←hon]
    exact frame_reconstruct _ _
  have hprev := D.vertex_on_own j
  change planeNormal (D.angle (next.symm i)) (D.vertex j) = D.height j at hprev
  rw [← D.normal_previous i,←hf,sub_eq_add_neg,frame_offset,cos_neg,sin_neg] at hprev
  have ht : t = leftTangent (D.gap j) (D.height j) (D.height i) :=
    leftTangent_eq (D.sin_gap j).ne' (by linarith only [hprev])
  exact ht ▸ hf

theorem normalized_eq (i : Fin (n+1)) :
    (D.height i)⁻¹ • planeNormal (D.angle i) = coordinateForm (D.p i) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.smul_apply,smul_eq_mul,D.coord_normal,height,inv_inv]

theorem normalized_injective : Function.Injective (fun i => (D.height i)⁻¹ • planeNormal (D.angle i)) := by
  intro i j h
  dsimp only at h
  rw [D.normalized_eq,D.normalized_eq] at h
  have hx := DFunLike.congr_fun h ((1,0):Plane)
  have hy := DFunLike.congr_fun h ((0,1):Plane)
  change (D.p i).1*1+(D.p i).2*0=(D.p j).1*1+(D.p j).2*0 at hx
  change (D.p i).1*0+(D.p i).2*1=(D.p j).1*0+(D.p j).2*1 at hy
  simp only [mul_one,mul_zero,zero_add,add_zero] at hx hy
  exact D.sorted.injective (congrArg pointAngle (Prod.ext hx hy : D.p i=D.p j))

theorem volume_eq : volume.real D.body =
    -(∑ i,signedTurn (D.gap i) (D.height i) (D.height (next i)))/2 := by
  rw [D.body_planePoly]
  apply supportedPolygon_volume next D.angle D.gap D.height D.height_pos D.sin_gap
    D.normal_next D.normal_previous D.normalized_injective
  · rw [←D.body_planePoly]
    exact D.bounded
  · intro i
    rw [D.previous_frame,←D.body_planePoly]
    exact D.vertex_mem _
  · intro i
    rw [←D.body_planePoly]
    exact D.vertex_mem i

include D in
theorem at_least_three : 2≤n := by
  have he := gap_sum D.angle
  change ∑ i,D.gap i=2*π at he
  have h : ∑ i,D.gap i < ∑ _ : Fin (n+1), π := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => D.gap_lt_pi i)
  rw [he] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  by_contra! hn
  have hh : (n:ℝ)≤1 := by exact_mod_cast (show n≤1 by omega)
  nlinarith [Real.pi_pos]

end ConvexTriple.OrderedPolar

end ConvexOrderedAreaAssembly

section FacetAxesAssembly

noncomputable section
open scoped BigOperators
namespace ConvexFacet

private lemma diag_axes (a b : ℝ) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ u v k : ℝ, 0 < k ∧ 0 < u^2+v^2 ∧ u^2-v^2=k*a ∧ 2*u*v=k*b := by
  let d := Real.sqrt (a^2+b^2)
  have hs : d^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hdpos : 0 < d := by
    have : 0 < a^2+b^2 := by rcases hn with h|h <;> positivity
    nlinarith
  by_cases h : 0 < d+a
  · refine ⟨d+a,b,2*(d+a),by positivity,by positivity,?_,by ring⟩
    nlinarith
  · have hz : a = -d := by nlinarith [sq_nonneg b, sq_nonneg (d+a)]
    have hb : b=0 := by rw [hz] at hs; nlinarith [sq_nonneg b]
    refine ⟨0,d,d,hdpos,by positivity,?_,?_⟩ <;> simp only [hz,hb] <;> ring

private lemma opposite_of_angle {p q u v : ℝ}
    (h1 : q^2<p^2) (h2 : v^2<u^2) (h : p*u+q*v<0) : p*u<0 := by
  by_contra! hh
  have hsq : q^2*v^2<p^2*u^2 :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1.le h2 (sq_nonneg _) (by nlinarith [sq_nonneg q])
  have hz : 0 < -(p*u+q*v) := by linarith
  have hz' : 0 < p*u-q*v := by linarith
  nlinarith [mul_pos hz hz']

/-- Five negative consecutive inner products rule out a strictly separating
linear functional on the trace-free quadratic evaluations. -/
theorem no_separator (x y : Fin 5 → ℝ)
    (adj : ∀ i, x i*x (i+1)+y i*y (i+1)<0) (a b : ℝ) :
    ¬ ∀ i, 0 < a*((x i)^2-(y i)^2)+b*(2*x i*y i) := by
  intro sep
  have hn : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hh
    have := sep 0
    simp [hh.1,hh.2] at this
  obtain ⟨u,v,k,hk,huv,hu,hv⟩ := diag_axes a b hn
  let p (i : Fin 5) := u*x i+v*y i
  let q (i : Fin 5) := -v*x i+u*y i
  have sign (i : Fin 5) : (q i)^2<(p i)^2 := by
    have eq : (p i)^2-(q i)^2 = (u^2-v^2)*((x i)^2-(y i)^2)+(2*u*v)*(2*x i*y i) := by dsimp [p,q]; ring
    rw [hu,hv] at eq
    nlinarith [mul_pos hk (sep i)]
  have neg (i : Fin 5) : p i * p (i+1)<0 := by
    apply opposite_of_angle (sign i) (sign (i+1))
    have eq : p i*p (i+1)+q i*q (i+1) = (u^2+v^2)*(x i*x (i+1)+y i*y (i+1)) := by dsimp [p,q]; ring
    rw [eq]
    exact mul_neg_of_pos_of_neg huv (adj i)
  have h01 := neg 0
  have h12 := neg 1
  have h23 := neg 2
  have h34 := neg 3
  have h40 := neg 4
  change p 0*p 1<0 at h01
  change p 1*p 2<0 at h12
  change p 2*p 3<0 at h23
  change p 3*p 4<0 at h34
  change p 4*p 0<0 at h40
  simp only [mul_neg_iff] at h01 h12 h23 h34 h40
  grind

private def traceEnv (x y : Fin 5 → ℝ) (i : Fin 5) : ℝ × ℝ :=
  ((x i)^2-(y i)^2, 2*x i*y i)

theorem trace_zero_hull (x y : Fin 5 → ℝ)
    (adj : ∀ i, x i*x (i+1)+y i*y (i+1)<0) :
    (0 : ℝ × ℝ) ∈ convexHull ℝ (Set.range (traceEnv x y)) := by
  by_contra h
  obtain ⟨L,t,hz,hl⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) ((Set.finite_range _).isClosed_convexHull ℝ) h
  have ht : 0<t := by simpa using hz
  apply no_separator x y adj (L (1,0)) (L (0,1))
  intro i
  have hmem := subset_convexHull ℝ (Set.range (traceEnv x y)) (Set.mem_range_self i)
  have hp : t<L (traceEnv x y i) := by simpa using hl _ hmem
  have e : traceEnv x y i = (((x i)^2-(y i)^2) • ((1,0):ℝ×ℝ))+
      ((2*x i*y i) • ((0,1):ℝ×ℝ)) := by ext <;> simp [traceEnv]
  rw [e,map_add,map_smul,map_smul] at hp
  simp only [smul_eq_mul] at hp
  linarith

theorem axes_moments (x y : Fin 5 → ℝ)
    (adj : ∀ i, x i*x (i+1)+y i*y (i+1)<0) :
    ∃ a : Fin 5 → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i*(x i)^2) = 1 ∧
      (∑ i, a i*(y i)^2) = 1 ∧ (∑ i, a i*(x i*y i)) = 0 := by
  classical
  have hh := trace_zero_hull x y adj
  rw [convexHull_range_eq_exists_affineCombination] at hh
  obtain ⟨s,w,hw,hw1,hv⟩ := hh
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hv
  have h1 : ∑ i ∈ s, w i*((x i)^2-(y i)^2)=0 := by
    simpa [Prod.fst_sum,traceEnv] using congrArg Prod.fst hv
  have h2 : ∑ i ∈ s, w i*(2*x i*y i)=0 := by
    simpa [Prod.snd_sum,traceEnv] using congrArg Prod.snd hv
  let t (i : Fin 5) := if i ∈ s then w i else 0
  have ht (i : Fin 5) : 0 ≤ t i := by
    dsimp [t]; split <;> simp_all
  have mass : ∑ i, t i =1 := by simpa [t,Finset.sum_ite_mem] using hw1
  have restrict' (f : Fin 5 → ℝ) : (∑ i, t i*f i) = ∑ i ∈ s, w i*f i := by
    simp [t,ite_mul,Finset.sum_ite_mem]
  have equal : (∑ i, t i*(x i)^2) = ∑ i, t i*(y i)^2 := by
    rw [← restrict'] at h1
    simp_rw [mul_sub,Finset.sum_sub_distrib] at h1
    linarith
  have zero : (∑ i, t i*(x i*y i)) = 0 := by
    rw [← restrict'] at h2
    have hh (i : Fin 5) : t i*(2*x i*y i) = 2*(t i*(x i*y i)) := by ring
    simp_rw [hh, ← Finset.mul_sum] at h2
    linarith
  obtain ⟨v,vpos⟩ : ∃ v, 0<t v := by
    by_contra! hn
    have ht0 (i : Fin 5) : t i=0 := le_antisymm (hn i) (ht i)
    simp [ht0] at mass
  have nz (i : Fin 5) : 0<(x i)^2+(y i)^2 := by
    by_contra! hn
    have hx : x i=0 := by nlinarith [sq_nonneg (y i),sq_nonneg (x i)]
    have hy : y i=0 := by nlinarith [sq_nonneg (y i),sq_nonneg (x i)]
    simpa [hx,hy] using adj i
  let A := ∑ i, t i*(x i)^2
  have hA : 0<A := by
    have pos : 0 < ∑ i, t i*((x i)^2+(y i)^2) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (ht i) (nz i).le) ⟨v,Finset.mem_univ _,mul_pos vpos (nz v)⟩
    simp_rw [mul_add,Finset.sum_add_distrib, ← equal] at pos
    dsimp [A]
    linarith
  refine ⟨fun i => A⁻¹*t i, fun i => mul_nonneg (inv_nonneg.mpr hA.le) (ht i),?_,?_,?_⟩
  · simp_rw [mul_assoc,← Finset.mul_sum]
    exact inv_mul_cancel₀ hA.ne'
  · simp_rw [mul_assoc,← Finset.mul_sum, ← equal]
    exact inv_mul_cancel₀ hA.ne'
  · simp_rw [mul_assoc,← Finset.mul_sum,zero,mul_zero]

def circuitRow (x y : Fin 5 → ℝ) (k i : Fin 5) := x k*y i-y k*x i

theorem axes_gram (x y : Fin 5 → ℝ)
    (adj : ∀ i, x i*x (i+1)+y i*y (i+1)<0) :
    ∃ a : Fin 5 → ℝ, (∀ k, 0 ≤ a k) ∧ ∀ i j,
      ∑ k, a k*circuitRow x y k i*circuitRow x y k j = x i*x j+y i*y j := by
  obtain ⟨a,ha,hx,hy,hxy⟩ := axes_moments x y adj
  refine ⟨a,ha,?_⟩
  intro i j
  have he (k : Fin 5) : a k*circuitRow x y k i*circuitRow x y k j =
      (a k*(x k)^2)*(y i*y j)+(a k*(y k)^2)*(x i*x j)-
        (a k*(x k*y k))*(x i*y j+y i*x j) := by unfold circuitRow; ring
  simp_rw [he, Finset.sum_sub_distrib,Finset.sum_add_distrib, ← Finset.sum_mul,hx,hy,hxy]
  ring

end ConvexFacet
end

end FacetAxesAssembly

section FacetCircuitAssembly

noncomputable section
open scoped BigOperators
namespace ConvexFacet

variable {ι : Type*} [Fintype ι]

private lemma has_negative (c : ι → ℝ) (hc : ∑ i, c i=0) {p : ι} (hp : 0<c p) :
    ∃ k, c k<0 := by
  by_contra! h
  have hh : 0 < ∑ i, c i := Finset.sum_pos' (fun i _ => h i) ⟨p,Finset.mem_univ _,hp⟩
  linarith

private lemma two_neg (row w : ι → ℝ) (g : ι → ι → ℝ)
    (hw : ∀ i, 0<w i) (gz : ∀ i, g i i=0) (gp : ∀ i j, i≠j → 0<g i j)
    (wz : ∑ i, row i*w i=0) (gg : ∀ j, ∑ i, row i*g j i=0)
    {p : ι} (hp : 0<row p) : ∃ u v, u≠v ∧ row u<0 ∧ row v<0 := by
  obtain ⟨u,hu⟩ := has_negative _ wz (mul_pos hp (hw p))
  have hnu : row u < 0 := neg_of_mul_neg_left hu (hw u).le
  have hne : u≠p := by intro he; subst u; linarith
  obtain ⟨v,hv⟩ := has_negative _ (gg u) (mul_pos hp (gp _ _ hne))
  have hnu' : u≠v := by intro he; subst v; simpa [gz] using hv
  exact ⟨u,v,hnu',hnu,neg_of_mul_neg_left hv (gp _ _ hnu').le⟩

private theorem no_six {a b c z u v : Fin 5} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hau : a≠u) (hav : a≠v) (hbu : b≠u) (hbv : b≠v) (hcu : c≠u) (hcv : c≠v)
    (haz : a≠z) (hbz : b≠z) (hcz : c≠z) (hzu : z≠u) (hzv : z≠v) (huv : u≠v) : False := by
  let idx : Fin 6 → Fin 5 := ![a,b,c,z,u,v]
  have inj : Function.Injective idx := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [idx, *] <;> grind
  have h := Fintype.card_le_of_injective idx inj
  norm_num at h

private theorem no_three_positive (row w : Fin 5 → ℝ) (g : Fin 5 → Fin 5 → ℝ)
    (hw : ∀ i, 0<w i) (gz : ∀ i, g i i=0) (gp : ∀ i j, i≠j → 0<g i j)
    (wz : ∑ i, row i*w i=0) (gg : ∀ j, ∑ i, row i*g j i=0)
    (z : Fin 5) (rz : row z=0)
    {a b c : Fin 5} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (pa : 0<row a) (pb : 0<row b) (pc : 0<row c) : False := by
  obtain ⟨u,v,uv,nu,nv⟩ := two_neg row w g hw gz gp wz gg pa
  exact no_six (z := z) (u := u) (v := v) ab ac bc (by intro h; grind) (by intro h; grind) (by intro h; grind)
    (by intro h; grind) (by intro h; grind) (by intro h; grind) (by intro h; grind)
    (by intro h; grind) (by intro h; grind) (by intro h; grind) (by intro h; grind) uv

/-- The four nonvanishing positions of a pentagonal affine circuit have at most
one same-sign partner per position. The kernel vectors g j are the supporting
slacks at interior points of the polar-dual edges. -/
theorem circuit_matching5 (row w : Fin 5 → ℝ) (g : Fin 5 → Fin 5 → ℝ)
    (hw : ∀ i, 0<w i) (gz : ∀ i, g i i=0) (gp : ∀ i j, i≠j → 0<g i j)
    (wz : ∑ i, row i*w i=0) (gg : ∀ j, ∑ i, row i*g j i=0)
    (z : Fin 5) (rz : row z=0)
    (i j k : Fin 5) (ij : i≠j) (ik : i≠k)
    (h1 : 0<row i*row j) (h2 : 0<row i*row k) : j=k := by
  by_contra h
  rcases mul_pos_iff.mp h1 with ⟨pi,pj⟩|⟨ni,nj⟩
  · have pk := pos_of_mul_pos_right h2 pi.le
    exact no_three_positive row w g hw gz gp wz gg z rz ij ik h pi pj pk
  · have nk := neg_of_mul_pos_right h2 ni.le
    apply no_three_positive (fun l => -row l) w g hw gz gp
        (by simpa only [neg_mul,Finset.sum_neg_distrib,wz,neg_zero])
        (fun l => by simpa only [neg_mul,Finset.sum_neg_distrib,gg,neg_zero]) z
        (by simp [rz]) ij ik h <;> linarith

end ConvexFacet
end

end FacetCircuitAssembly

section FacetGramAssembly

noncomputable section
open scoped BigOperators
namespace ConvexFacet

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem one_neighbor (m : ι → ι → Prop) [DecidableRel m]
    (hm : ∀ i j k, m i j → m i k → j = k) (y : ι → ℝ) (i : ι) :
    (∑ j, if m i j then (y i)^2 else 0) ≤ (y i)^2 := by
  classical
  by_cases h : ∃ j, m i j
  · obtain ⟨j,hj⟩ := h
    have eqv (k : ι) : m i k ↔ k = j :=
      ⟨fun hk => hm _ _ _ hk hj, fun hk => hk ▸ hj⟩
    simp_rw [eqv]
    simp
  · push Not at h
    simp [h, sq_nonneg]

theorem matching_form (E : ι → ι → Prop) [DecidableRel E]
    (symm : ∀ i j, E i j → E j i) (y : ι → ℝ)
    (hm : ∀ i j k, E i j → E i k → 0 < y i * y j → 0 < y i * y k → j = k) :
    (∑ i, ∑ j, if E i j then y i * y j else 0) ≤ ∑ i, (y i)^2 := by
  classical
  let m (i j : ι) := E i j ∧ 0 < y i * y j
  let s (i j : ι) : ℝ := if m i j then (y i)^2 else 0
  have hs i j : m i j ↔ m j i := ⟨fun h => ⟨symm _ _ h.1, mul_comm (y i) (y j) ▸ h.2⟩,
    fun h => ⟨symm _ _ h.1, mul_comm (y j) (y i) ▸ h.2⟩⟩
  have bound (i j : ι) : 2*(if E i j then y i*y j else 0) ≤ s i j + s j i := by
    by_cases h : m i j
    · simp only [s,if_pos h, if_pos ((hs i j).mp h), if_pos h.1]
      nlinarith [sq_nonneg (y i-y j)]
    · simp only [s,if_neg h, if_neg (fun x => h ((hs i j).mpr x)),zero_add]
      by_cases he : E i j
      · have h' : y i*y j ≤ 0 := le_of_not_gt (fun hp => h ⟨he,hp⟩)
        rw [if_pos he]
        linarith
      · simp [he]
  have total : (∑ i, ∑ j, s j i) = ∑ i, ∑ j, s i j := Finset.sum_comm
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound i j))
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  rw [total] at h
  have single : (∑ i, ∑ j, s i j) ≤ ∑ i, (y i)^2 :=
    Finset.sum_le_sum (fun i _ => one_neighbor m (fun _ _ _ h1 h2 =>
      hm _ _ _ h1.1 h2.1 h1.2 h2.2) y i)
  linarith

theorem gram_matching_bound (E : ι → ι → Prop) [DecidableRel E]
    (symm : ∀ i j, E i j → E j i) (ρ : ι → ℝ) (hρ : ∀i, 0 ≤ ρ i)
    (a : κ → ℝ) (ha : ∀ k, 0 ≤ a k) (r : κ → ι → ℝ) (W : ι → ℝ)
    (diag : ∀i, ∑ k, a k * r k i * r k i = 1-W i)
    (off : ∀i j, E i j → ∑ k, a k * r k i * r k j = 1)
    (hm : ∀ k i j j', E i j → E i j' → 0 < r k i * r k j → 0 < r k i * r k j' → j = j') :
    (∑ i, ∑ j, if E i j then ρ i * ρ j else 0) ≤ ∑ i, (1-W i)*(ρ i)^2 := by
  classical
  let x (k : κ) (i : ι) := r k i*ρ i
  have lifting (k : κ) : (∑ i, ∑ j, if E i j then x k i * x k j else 0) ≤
      ∑ i, (x k i)^2 := by
    apply matching_form E symm
    intro i j j' e e' h h'
    have posj (l : ι) (hl : 0 < x k i*x k l) : 0 < r k i*r k l := by
      have eq : x k i*x k l = (r k i*r k l)*(ρ i*ρ l) := by dsimp [x]; ring
      rw [eq] at hl
      exact pos_of_mul_pos_left hl (mul_nonneg (hρ i) (hρ l))
    exact hm k i j j' e e' (posj j h) (posj j' h')
  have hL (i j : ι) : (if E i j then ρ i*ρ j else 0) =
      ∑ k, a k * (if E i j then x k i*x k j else 0) := by
    by_cases h : E i j
    · simp only [if_pos h]
      calc ρ i * ρ j = (∑ k, a k*r k i*r k j)*(ρ i*ρ j) := by rw [off i j h,one_mul]
           _ = _ := by
             rw [Finset.sum_mul]
             apply Finset.sum_congr rfl
             intro k _
             dsimp [x]
             ring
    · simp [h]
  have hR (i : ι) : (1-W i)*(ρ i)^2 = ∑ k, a k*(x k i)^2 := by
    rw [← diag,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [x]
    ring
  simp_rw [hL,hR]
  calc
    _ = ∑ k, a k * ∑ i, ∑ j, if E i j then x k i*x k j else 0 := by
      simp_rw [Finset.mul_sum]
      calc
        _ = ∑ i, ∑ k, ∑ j, a k * (if E i j then x k i*x k j else 0) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ ≤ ∑ k, a k * ∑ i, (x k i)^2 :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (lifting k) (ha k))
    _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm

end ConvexFacet
end

end FacetGramAssembly

section FacetFiveAssembly

noncomputable section
open scoped BigOperators
namespace ConvexFacet

def Nonadj {n : ℕ} [NeZero n] (i j : Fin n) : Prop := i≠j ∧ i+1≠j ∧ j+1≠i

instance {n : ℕ} [NeZero n] : DecidableRel (@Nonadj n _) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

lemma Nonadj.symm {n : ℕ} [NeZero n] {i j : Fin n} (h : Nonadj i j) : Nonadj j i :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

private lemma row_annihilates (x y u : Fin 5 → ℝ) (k : Fin 5)
    (hx : ∑ i, u i*x i=0) (hy : ∑ i, u i*y i=0) : ∑ i, circuitRow x y k i*u i=0 := by
  have e (i : Fin 5) : circuitRow x y k i*u i = x k*(u i*y i)-y k*(u i*x i) := by unfold circuitRow; ring
  simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum,hx,hy,mul_zero,sub_zero]

lemma five_cross (x y w W : Fin 5 → ℝ) (g : Fin 5 → Fin 5 → ℝ)
    (adj : ∀ i, x i*x (i+1)+y i*y (i+1)<0)
    (diag : ∀i, x i*x i+y i*y i=1-W i)
    (off : ∀i j, Nonadj i j → x i*x j+y i*y j=1)
    (hw : ∀i, 0<w i) (gz : ∀ i, g i i=0) (gp : ∀ i j, i≠j → 0<g i j)
    (wx : ∑i, w i*x i=0) (wy : ∑i, w i*y i=0)
    (gx : ∀j, ∑i, g j i*x i=0) (gy : ∀j, ∑i, g j i*y i=0)
    (ρ : Fin 5 → ℝ) (hρ : ∀i, 0≤ρ i) :
    (∑ i, ∑ j, if Nonadj i j then ρ i*ρ j else 0) ≤ ∑ i, (1-W i)*(ρ i)^2 := by
  obtain ⟨a,ha,hh⟩ := axes_gram x y adj
  apply gram_matching_bound Nonadj (fun _ _ => Nonadj.symm) ρ hρ a ha (circuitRow x y)
    W (fun i => (hh i i).trans (diag i)) (fun i j h => (hh i j).trans (off i j h))
  intro k i j j' h h' z z'
  exact circuit_matching5 (circuitRow x y k) w g hw gz gp
    (row_annihilates x y w k wx wy) (fun t => row_annihilates x y (g t) k (gx t) (gy t))
    k (by unfold circuitRow; ring) i j j' h.1 h'.1 z z'

lemma mass_le {n : ℕ} (ρ : Fin n → ℝ) (hρ : ∀i, 0≤ρ i) (hρ' : ∀i, ρ i≤1)
    (mass : ∑ i, ρ i=3) : 3 ≤ (∑ i, ρ i)^2-2*∑ i, (ρ i)^2 := by
  have hh : (∑ i, (ρ i)^2) ≤ ∑ i, ρ i :=
    Finset.sum_le_sum (fun i _ => by nlinarith [mul_nonneg (hρ i) (sub_nonneg.mpr (hρ' i))])
  rw [mass] at *
  linarith

lemma coefficient_monotone {n : ℕ} [NeZero n] (d ρ : Fin n→ℝ)
    (hd : ∀ i, 1≤d i) (hp : ∀ i, 0≤ρ i) :
    (∑ i, ρ i*ρ (i+1)) ≤ ∑ i, d i*(ρ i*ρ (i+1)) :=
  Finset.sum_le_sum (fun i _ => le_mul_of_one_le_left (mul_nonneg (hp i) (hp _)) (hd i))

theorem five_Q (x y w W d : Fin 5 → ℝ) (g : Fin 5 → Fin 5 → ℝ)
    (adj : ∀ i, x i*x (i+1)+y i*y (i+1)<0)
    (diag : ∀i, x i*x i+y i*y i=1-W i)
    (off : ∀i j, Nonadj i j → x i*x j+y i*y j=1)
    (hw : ∀i, 0<w i) (gz : ∀ i, g i i=0) (gp : ∀ i j, i≠j → 0<g i j)
    (wx : ∑i, w i*x i=0) (wy : ∑i, w i*y i=0)
    (gx : ∀j, ∑i, g j i*x i=0) (gy : ∀j, ∑i, g j i*y i=0)
    (ρ : Fin 5 → ℝ) (hρ : ∀i, 0≤ρ i) (hρ' : ∀i, ρ i≤1)
    (mass : ∑ i, ρ i=3) (hd : ∀i, 1≤d i) :
    3 ≤ 2*∑ i, d i*(ρ i*ρ (i+1)) - ∑ i, W i*(ρ i)^2 := by
  have cross := five_cross x y w W g adj diag off hw gz gp wx wy gx gy ρ hρ
  have expansion : (∑ i, ρ i)^2-2*∑ i, (ρ i)^2 ≤
      2*∑ i, ρ i*ρ (i+1) - ∑ i, W i*(ρ i)^2 := by
    have sum5 (f : Fin 5 → ℝ) : ∑ i, f i=f 0+(f 1+(f 2+(f 3+f 4))) := by
      simp [Fin.sum_univ_succ]
    simp only [sum5] at cross ⊢
    simp +decide [Nonadj] at cross
    simp only [show (0:Fin 5)+1=1 by decide, show (1:Fin 5)+1=2 by decide, show (2:Fin 5)+1=3 by decide, show (3:Fin 5)+1=4 by decide, show (4:Fin 5)+1=0 by decide]
    ring_nf at cross ⊢
    linarith only [cross]
  linarith only [mass_le ρ hρ hρ' mass,expansion,coefficient_monotone d ρ hd hρ]

end ConvexFacet
end

end FacetFiveAssembly

section FacetRankAssembly

noncomputable section
open scoped BigOperators Matrix
open Unitary
namespace ConvexFacet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rank_two_gram (A : Matrix ι ι ℝ) (psd : A.PosSemidef) (rk : A.rank≤2) :
    ∃ x y : ι → ℝ, ∀ i j, A i j=x i*x j+y i*y j := by
  classical
  let ev := psd.isHermitian.eigenvalues
  let U := (psd.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let z (k i : ι) := Real.sqrt (ev k)*U i k
  let s : Finset ι := Finset.univ.filter (fun k => ev k≠0)
  have small : s.card≤2 := by
    have hr := rk
    rw [psd.isHermitian.rank_eq_card_non_zero_eigs] at hr
    simpa [s,ev,Fintype.card_subtype] using hr
  have full (i j : ι) : A i j= ∑ k, z k i*z k j := by
    have hh := congrArg (fun B : Matrix ι ι ℝ => B i j) psd.isHermitian.spectral_theorem
    change A i j = _ at hh
    rw [conjStarAlgAut_apply] at hh
    rw [Matrix.mul_apply] at hh
    simp only [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, star_trivial] at hh
    rw [hh]
    apply Finset.sum_congr rfl
    intro k _
    change U i k*ev k*U j k = z k i*z k j
    dsimp only [z]
    calc U i k*ev k*U j k = U i k*(Real.sqrt (ev k))^2*U j k := by rw [Real.sq_sqrt (psd.eigenvalues_nonneg k)]
         _ = _ := by ring
  have restricted (i j : ι) : A i j=∑ k ∈ s, z k i*z k j := by
    rw [full, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : ev k=0 <;> simp [hk,z]
  rcases (by omega : s.card=0 ∨ s.card=1 ∨ s.card=2) with hs|hs|hs
  · have em : s=∅ := Finset.card_eq_zero.mp hs
    exact ⟨0,0,fun i j => by simpa [em] using restricted i j⟩
  · obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hs
    exact ⟨z k,0,fun i j => by simpa [hk] using restricted i j⟩
  · obtain ⟨k,l,hkl,hS⟩ := Finset.card_eq_two.mp hs
    exact ⟨z k,z l,fun i j => by simpa [hS,hkl] using restricted i j⟩

theorem gram_kernel {x y : ι → ℝ} (v : ι → ℝ)
    (h : ∀ i, ∑ j, (x i*x j+y i*y j)*v j=0) :
    (∑ i, v i*x i)=0 ∧ (∑ i, v i*y i)=0 := by
  let X := ∑ i, v i*x i
  let Y := ∑ i, v i*y i
  have hh (i : ι) : x i*X+y i*Y=0 := by
    dsimp [X,Y]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← h i]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ss : X*X+Y*Y=0 := by
    calc X*X+Y*Y = ∑ i, v i*(x i*X+y i*Y) := by
           conv_lhs => lhs; lhs; unfold X
           conv_lhs => rhs; lhs; unfold Y
           simp_rw [Finset.sum_mul,mul_add,Finset.sum_add_distrib,mul_assoc]
         _ = 0 := by simp [hh]
  constructor <;> nlinarith [sq_nonneg X, sq_nonneg Y]

end ConvexFacet
end

end FacetRankAssembly

section FacetCertificateAssembly

noncomputable section
open scoped BigOperators Matrix
namespace ConvexFacet

lemma slack_rank (A : Matrix (Fin 5) (Fin 5) ℝ) (g : Fin 5 → Fin 5 → ℝ)
    (gz : ∀ i, g i i=0) (gp : ∀ i j, i≠j → 0<g i j)
    (ker : ∀i, A *ᵥ g i=0) : A.rank≤2 := by
  let V := LinearMap.ker A.mulVecLin
  let ix : Fin 3 → Fin 5 := ![0,1,2]
  let v (i : Fin 3) : V := ⟨g (ix i),ker (ix i)⟩
  have indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf k
    have eq (j : Fin 5) : f 0*g 0 j + (f 1*g 1 j + f 2*g 2 j)=0 := by
      have h := congrArg (fun b : V => b.val j) hf
      simpa [v,ix,Fin.sum_univ_succ] using h
    have h0 := eq 0
    have h1 := eq 1
    have h2 := eq 2
    simp only [gz,mul_zero,zero_add,add_zero] at h0 h1 h2
    have pp (i j : Fin 5) (h : i≠j) := gp i j h
    have detpos : 0<g 0 1*g 1 2*g 2 0 + g 0 2*g 1 0*g 2 1 :=
      add_pos (mul_pos (mul_pos (pp _ _ (by decide)) (pp _ _ (by decide))) (pp _ _ (by decide)))
        (mul_pos (mul_pos (pp _ _ (by decide)) (pp _ _ (by decide))) (pp _ _ (by decide)))
    have h00 : (g 0 1*g 1 2*g 2 0+g 0 2*g 1 0*g 2 1)*f 0=0 := by
      linear_combination (g 1 2*g 2 0)*h1 + (g 1 0*g 2 1)*h2 - (g 1 2*g 2 1)*h0
    have f0 := (mul_eq_zero.mp h00).resolve_left detpos.ne'
    rw [f0,zero_mul,zero_add] at h1 h2
    have f1 := (mul_eq_zero.mp h2).resolve_right (pp 1 2 (by decide)).ne'
    have f2 := (mul_eq_zero.mp h1).resolve_right (pp 2 1 (by decide)).ne'
    fin_cases k <;> assumption
  have lk : 3 ≤ Module.finrank ℝ V := by simpa using indep.fintype_card_le_finrank
  have nt := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  change A.rank + Module.finrank ℝ V = _ at nt
  simp at nt
  omega

/-- Pentagon facet certificate with no supplied square-root factorization or
rank assumption. The nonnegative kernel slacks come from the five facet
midpoints. -/
theorem five_Q_of_matrix (W d ρ : Fin 5 → ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ)
    (psd : A.PosSemidef) (adj : ∀i, A i (i+1)<0) (diag : ∀i, A i i=1-W i)
    (off : ∀i j, Nonadj i j → A i j=1)
    (g : Fin 5 → Fin 5 → ℝ) (gz : ∀ i, g i i=0) (gp : ∀ i j, i≠j → 0<g i j)
    (ker : ∀i, A *ᵥ g i=0)
    (hρ : ∀i, 0≤ρ i) (hρ' : ∀i, ρ i≤1) (mass : ∑ i, ρ i=3) (hd : ∀i, 1≤d i) :
    3 ≤ 2*∑ i, d i*(ρ i*ρ (i+1)) - ∑ i, W i*(ρ i)^2 := by
  obtain ⟨x,y,hh⟩ := rank_two_gram A psd (slack_rank A g gz gp ker)
  have zero (k : Fin 5) := gram_kernel (x := x) (y := y) (g k) (fun j => by
    simp_rw [← hh]
    exact congrFun (ker k) j)
  let w (i : Fin 5) := g 0 i+g 1 i
  have hw (i : Fin 5) : 0<w i := by
    dsimp [w]
    by_cases h : i=0
    · subst i; simp [gz, gp 1 0 (by decide)]
    by_cases h' : i=1
    · subst i; simp [gz, gp 0 1 (by decide)]
    exact add_pos (gp _ _ (Ne.symm h)) (gp _ _ (Ne.symm h'))
  apply five_Q x y w W d g (fun i => hh i (i+1) ▸ adj i) (fun i => (hh i i).symm.trans (diag i))
    (fun i j h => (hh i j).symm.trans (off i j h)) hw gz gp
    _ _ (fun k => (zero k).1) (fun k => (zero k).2) ρ hρ hρ' mass hd
  · simp_rw [w,add_mul,Finset.sum_add_distrib,(zero 0).1,(zero 1).1,zero_add]
  · simp_rw [w,add_mul,Finset.sum_add_distrib,(zero 0).2,(zero 1).2,zero_add]

end ConvexFacet
end

end FacetCertificateAssembly

section FacetSmallAssembly

noncomputable section
open scoped BigOperators Matrix
namespace ConvexFacet

theorem four_Q (W d ρ : Fin 4 → ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (psd : G.PosSemidef) (diag : ∀ i, G i i=1-W i)
    (off : ∀i j, Nonadj i j → G i j=1)
    (hρ : ∀i, 0≤ρ i) (hρ' : ∀i, ρ i≤1)
    (mass : ∑ i, ρ i=3) (hd : ∀i, 1≤d i) :
    3 ≤ 2*∑ i, d i*(ρ i*ρ (i+1)) - ∑ i, W i*(ρ i)^2 := by
  have sum4 (f : Fin 4 → ℝ) : ∑ i, f i=f 0+(f 1+(f 2+f 3)) := by simp [Fin.sum_univ_succ]
  have pair (i j : Fin 4) (h : Nonadj i j) :
      2*ρ i*ρ j ≤ (1-W i)*(ρ i)^2+(1-W j)*(ρ j)^2 := by
    let v (k : Fin 4) := (if k=i then ρ i else 0)-(if k=j then ρ j else 0)
    have hp := psd.dotProduct_mulVec_nonneg v
    simp only [star_trivial, dotProduct, Matrix.mulVec] at hp
    have compute (l : Fin 4) : (∑k, G l k*v k)=G l i*ρ i-G l j*ρ j := by
      simp [v,mul_sub,mul_ite,Finset.sum_sub_distrib]
    simp_rw [compute] at hp
    dsimp [v] at hp
    simp_rw [sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib] at hp
    simp [h.1,diag,off i j h,off j i h.symm] at hp
    nlinarith
  have p02 := pair 0 2 (by decide)
  have p13 := pair 1 3 (by decide)
  have expansion : (∑ i, ρ i)^2-2*∑ i, (ρ i)^2 ≤
      2*∑ i, ρ i*ρ (i+1) - ∑ i, W i*(ρ i)^2 := by
    simp only [sum4]
    simp only [show (0:Fin 4)+1=1 by decide, show (1:Fin 4)+1=2 by decide, show (2:Fin 4)+1=3 by decide, show (3:Fin 4)+1=0 by decide]
    ring_nf at p02 p13 ⊢
    linarith only [p02,p13]
  linarith only [mass_le ρ hρ hρ' mass,expansion,coefficient_monotone d ρ hd hρ]

theorem three_Q (ρ : Fin 3 → ℝ) (hρ : ∀ i, 0≤ρ i) (hρ' : ∀ i, ρ i≤1)
    (mass : ∑ i, ρ i=3) :
    3 ≤ 2*∑ i, ρ i*ρ (i+1) - ∑ i, (ρ i)^2 := by
  have h := mass_le ρ hρ hρ' mass
  have sum3 (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + (f 1+f 2) := by simp [Fin.sum_univ_succ]
  simp only [sum3] at *
  simp only [show (0:Fin 3)+1=1 by decide, show (1:Fin 3)+1=2 by decide, show (2:Fin 3)+1=0 by decide]
  ring_nf at h ⊢
  linarith only [h]

end ConvexFacet
end

end FacetSmallAssembly

section FacetVerticesAssembly

noncomputable section
open scoped BigOperators Matrix
namespace ConvexFacet

abbrev Pt := ℝ × ℝ
def det2 (u v : Pt) : ℝ := u.1*v.2-u.2*v.1
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def side (e : Equiv.Perm ι) (P : ι → Pt) (i : ι) : Pt := P (e i)-P i
def sideValue (e : Equiv.Perm ι) (P : ι → Pt) (i : ι) (z : Pt) : ℝ :=
  det2 (side e P i) (z - P i)
def area2 (e : Equiv.Perm ι) (P : ι → Pt) : ℝ := ∑ i, det2 (P i) (P (e i))
def turn2 (e : Equiv.Perm ι) (P : ι → Pt) (i : ι) : ℝ :=
  det2 (side e P i) (side e P (e i))
def coefD (e : Equiv.Perm ι) (P : ι → Pt) (i : ι) : ℝ := area2 e P / turn2 e P i
def coefW (e : Equiv.Perm ι) (P : ι → Pt) (i : ι) : ℝ :=
  -(area2 e P)*det2 (side e P (e.symm i)) (side e P (e i))/
    (turn2 e P (e.symm i)*turn2 e P i)
def deficit (e : Equiv.Perm ι) (P : ι → Pt) : Matrix ι ι ℝ := fun i j =>
  1 - ((if j=i then coefW e P i else 0) + (if j=e i then coefD e P i else 0) +
        (if j=e.symm i then coefD e P (e.symm i) else 0))

private theorem det_line (p q z : Pt) :
    det2 (q-p) (z-p)=det2 p q+det2 q z-det2 p z := by
  unfold det2; simp; ring

lemma sum_sideValue (e : Equiv.Perm ι) (P : ι → Pt) (z : Pt) :
    (∑ i, sideValue e P i z) = area2 e P := by
  have h (i : ι) : sideValue e P i z=det2 (P i) (P (e i))+det2 (P (e i)) z-det2 (P i) z :=
    det_line _ _ _
  have hs : ∑ i, det2 (P (e i)) z = ∑ i, det2 (P i) z := Equiv.sum_comp e (fun i => det2 (P i) z)
  simp_rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,hs,add_sub_cancel_right]
  rfl

private lemma plucker (u v w z : Pt) :
    det2 u z*det2 v w+det2 w z*det2 u v=det2 u w*det2 v z := by
  unfold det2; ring

private lemma local_balance (c : ℝ) (u v w z : Pt) (hu : det2 u v≠0) (hv : det2 v w≠0) :
    (-c*det2 u w/(det2 u v*det2 v w))*det2 v z
    + (c/det2 v w)*(det2 w z+det2 v w)+(c/det2 u v)*det2 u z = c := by
  field_simp [hu,hv]
  linear_combination c*(plucker u v w z)

lemma deficit_slack_null (e : Equiv.Perm ι) (P : ι → Pt) (z : Pt)
    (ht : ∀ i, turn2 e P i≠0) : deficit e P *ᵥ (fun j => sideValue e P j z) = 0 := by
  funext i
  let u := side e P (e.symm i)
  let v := side e P i
  let w := side e P (e i)
  let t := z-P i
  have left : sideValue e P (e.symm i) z=det2 u t := by
    simp [sideValue,u,t,side,det2]; ring
  have right : sideValue e P (e i) z=det2 w t+det2 v w := by
    simp [sideValue,w,t,v,side,det2]; ring
  have ctr : sideValue e P i z=det2 v t := rfl
  have tl : turn2 e P (e.symm i)=det2 u v := by simp [turn2,u,v]
  have tr : turn2 e P i=det2 v w := rfl
  have hb := local_balance (area2 e P) u v w t (tl ▸ ht (e.symm i)) (ht i)
  change (∑ j, deficit e P i j*sideValue e P j z) = 0
  simp only [deficit,sub_mul,one_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,sum_sideValue]
  simp only [coefD,coefW,tl,tr,left,right,ctr]
  change _- ((-(area2 e P)*det2 u w/(det2 u v*det2 v w))*det2 v t +
      (area2 e P/det2 v w)*(det2 w t+det2 v w)+(area2 e P/det2 u v)*det2 u t)=0
  linarith

def next5 : Equiv.Perm (Fin 5) := Equiv.addRight 1

@[simp] lemma next5_apply (i : Fin 5) : next5 i=i+1 := rfl
@[simp] lemma next5_inv (i : Fin 5) : next5.symm i=i-1 := by fin_cases i <;> decide

def midpoint' (p q : Pt) : Pt := ((p.1+q.1)/2,(p.2+q.2)/2)

private lemma val_midpoint (e : Equiv.Perm ι) (P : ι → Pt) (i : ι) (p q : Pt) :
    sideValue e P i (midpoint' p q)=(sideValue e P i p+sideValue e P i q)/2 := by
  simp [sideValue,midpoint',det2]; ring

private lemma val_self (e : Equiv.Perm ι) (P : ι→Pt) (i : ι) : sideValue e P i (P i)=0 := by
  simp [sideValue,det2]

private lemma val_next (e : Equiv.Perm ι) (P : ι→Pt) (i : ι) : sideValue e P i (P (e i))=0 := by
  simp [sideValue,side,det2]; ring

private lemma turn_at_vertex (e : Equiv.Perm ι) (P : ι→Pt) (i : ι) :
    turn2 e P i=sideValue e P i (P (e (e i))) := by
  simp [turn2,sideValue,side,det2]; ring

def StrictSides (e : Equiv.Perm ι) (P : ι→Pt) : Prop :=
  ∀ i j, j≠i → j≠e i → 0<sideValue e P i (P j)

lemma sideValue_nonnegative (e : Equiv.Perm ι) (P : ι→Pt) (sp : StrictSides e P)
    (i j : ι) : 0≤ sideValue e P i (P j) := by
  by_cases h : j=i
  · subst j; simp only [val_self,le_refl]
  by_cases k : j=e i
  · subst j; simp only [val_next,le_refl]
  exact (sp i j h k).le

lemma turn_bounds (e : Equiv.Perm ι) (P : ι→Pt) (sp : StrictSides e P)
    (cyc : ∀ i, e i≠i ∧ e (e i)≠i ∧ e (e (e i))≠i) (i : ι) :
    0<turn2 e P i ∧ turn2 e P i<area2 e P := by
  let z := P (e (e i))
  let q := e (e (e i))
  have h := turn_at_vertex e P i
  have hp : 0 < sideValue e P i z := sp _ _ (cyc i).2.1 (cyc (e i)).1
  have hq : 0 < sideValue e P q z := sp _ _ (cyc (e (e i))).1.symm (cyc (e (e i))).2.1.symm
  have small := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun j => sideValue e P j z) (Finset.subset_univ ({i,q} : Finset ι))
    (fun j _ _ => sideValue_nonnegative e P sp j _)
  have hiq : i≠q := (cyc i).2.2.symm
  simp only [Finset.sum_insert (Finset.notMem_singleton.mpr hiq), Finset.sum_singleton,sum_sideValue] at small
  change turn2 e P i=sideValue e P i z at h
  constructor <;> linarith

def midpointSlack (e : Equiv.Perm ι) (P : ι→Pt) (j i : ι) : ℝ :=
  sideValue e P i (midpoint' (P j) (P (e j)))

lemma slack_zero (e : Equiv.Perm ι) (P : ι→Pt) (i : ι) : midpointSlack e P i i=0 := by
  simp [midpointSlack,val_midpoint,val_self,val_next]

lemma slack_positive (e : Equiv.Perm ι) (P : ι→Pt) (sp : StrictSides e P)
    (cyc : ∀ i, e i≠i ∧ e (e i)≠i) (j i : ι) (hji : j≠i) : 0< midpointSlack e P j i := by
  unfold midpointSlack
  rw [val_midpoint]
  by_cases h : j=e i
  · subst j
    have hp := sp i (e (e i)) (cyc i).2 (cyc (e i)).1
    rw [val_next]
    linarith
  · have hp := sp i j hji h
    have hq := sideValue_nonnegative e P sp i (e j)
    linarith

lemma deficit_diagonal (e : Equiv.Perm ι) (P : ι→Pt)
    (cyc : ∀i, e i≠i) (i : ι) : deficit e P i i=1-coefW e P i := by
  have inv : i≠e.symm i := by intro h; have h' := congrArg e h; simp at h'; exact cyc _ h'
  simp [deficit,(cyc i).symm,inv]

lemma deficit_neighbor (e : Equiv.Perm ι) (P : ι→Pt)
    (cyc : ∀i, e i≠i ∧ e (e i)≠i) (i : ι) : deficit e P i (e i)=1-coefD e P i := by
  have inv : e i≠e.symm i := by intro h; have h' := congrArg e h; simp at h'; exact (cyc _).2 h'
  simp [deficit,(cyc i).1,inv]

lemma deficit_far (e : Equiv.Perm ι) (P : ι→Pt) (i j : ι)
    (hi : i≠j) (hj : e i≠j) (hk : e j≠i) : deficit e P i j=1 := by
  have inv : j≠e.symm i := by intro h; have h' := congrArg e h; simp at h'; exact hk h'
  simp [deficit,hi.symm,hj.symm,inv]

theorem five_Q_of_vertices (P : Fin 5 → Pt) (sp : StrictSides next5 P)
    (psd : (deficit next5 P).PosSemidef)
    (ρ : Fin 5→ℝ) (hp : ∀i, 0≤ρ i) (hq : ∀i, ρ i≤1) (mass : ∑i, ρ i=3) :
    3 ≤ 2*∑ i, coefD next5 P i*(ρ i*ρ (i+1)) - ∑ i, coefW next5 P i*(ρ i)^2 := by
  have cyc (i : Fin 5) : next5 i≠i ∧ next5 (next5 i)≠i ∧ next5 (next5 (next5 i))≠i := by
    fin_cases i <;> decide
  have cyc2 (i : Fin 5) : next5 i≠i ∧ next5 (next5 i)≠i := And.intro (cyc i).1 (cyc i).2.1
  have tb := turn_bounds next5 P sp cyc
  have hd (i : Fin 5) : 1<coefD next5 P i := by
    exact (one_lt_div (tb i).1).mpr (tb i).2
  apply five_Q_of_matrix _ _ ρ (deficit next5 P) psd _ (deficit_diagonal next5 P (fun i => (cyc i).1)) _
    (midpointSlack next5 P) (slack_zero next5 P) (slack_positive next5 P sp cyc2) _ hp hq mass (fun i => (hd i).le)
  · intro i
    change deficit next5 P i (i+1)<0
    have hh := deficit_neighbor next5 P cyc2 i
    rw [next5_apply] at hh
    linarith [hd i]
  · intro i j h
    exact deficit_far next5 P i j h.1 h.2.1 h.2.2
  · intro i
    exact deficit_slack_null next5 P _ (fun j => (tb j).1.ne')

end ConvexFacet
end

end FacetVerticesAssembly

section ConvexGapEnergyAssembly

namespace ConvexTriple
open Real

noncomputable def turnEnergy (a x y : ℝ) : ℝ :=
  ((x^2+y^2) * cos a + 2*x*y) / sin a

theorem turnEnergy_merge {a b x y z : ℝ} (ha : 0 < sin a) (hb : 0 < sin b)
    (hab : 0 < sin (a+b)) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    turnEnergy (a+b) x z ≤ turnEnergy a x y + turnEnergy b y z := by
  have hEq :
      turnEnergy a x y + turnEnergy b y z - turnEnergy (a+b) x z =
        (x*sin b-z*sin a)^2 / (sin a*sin b*sin (a+b)) +
          y^2 * sin (a+b)/(sin a*sin b) + 2*x*y/sin a + 2*y*z/sin b := by
    unfold turnEnergy
    field_simp [ha.ne', hb.ne', hab.ne']
    rw [sin_add, cos_add]
    linear_combination (norm := ring_nf)
      (x^2 * sin b^2) * (sin_sq_add_cos_sq a) +
      (z^2 * sin a^2) * (sin_sq_add_cos_sq b)
  rw [← sub_nonneg, hEq]
  positivity

end ConvexTriple

end ConvexGapEnergyAssembly

section FacetEnergyAssembly

noncomputable section
open scoped BigOperators
open Real
namespace ConvexFacet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def direction (a : ℝ) : Pt := (cos a,sin a)

lemma direction_det (l m a b : ℝ) :
    det2 (l • direction a) (m • direction b)=l*m*sin (b-a) := by
  simp [det2,direction,sin_sub]
  ring

def pairQ (e : Equiv.Perm ι) (P : ι→Pt) (ρ : ι→ℝ) : ℝ :=
  2*∑i, coefD e P i*(ρ i*ρ (e i)) - ∑i, coefW e P i*(ρ i)^2

theorem Q_eq_energy (e : Equiv.Perm ι) (P : ι→Pt) (L θ a x : ι→ℝ)
    (len : ∀ i, 0<L i) (ang : ∀ i, 0<sin (a i))
    (edge : ∀i, side e P i=L i • direction (θ i))
    (hs : ∀i, sin (a i)=sin (θ (e i)-θ i)) (hc : ∀i, cos (a i)=cos (θ (e i)-θ i)) :
    pairQ e P (fun i => L i*x i)=
      area2 e P * ∑i, ConvexTriple.turnEnergy (a i) (x i) (x (e i)) := by
  let C := area2 e P
  have tr (i : ι) : turn2 e P i=L i*L (e i)*sin (a i) := by
    unfold turn2
    rw [edge,edge,direction_det,hs]
  have skip (i : ι) : det2 (side e P (e.symm i)) (side e P (e i)) =
      L (e.symm i)*L (e i)*sin (a (e.symm i)+a i) := by
    rw [edge,edge,direction_det,sin_add,hs,hc,hs,hc,← sin_add]
    congr 2
    simp
  have dw (i : ι) : coefD e P i*((L i*x i)*(L (e i)*x (e i))) =
      C*((x i*x (e i))/sin (a i)) := by
    dsimp [coefD,C]
    rw [tr]
    field_simp [(len i).ne',(len (e i)).ne',(ang i).ne']
  have ww (i : ι) : coefW e P i*(L i*x i)^2 =
      -C*((x i)^2*cos (a i)/sin (a i)+(x i)^2*cos (a (e.symm i))/sin (a (e.symm i))) := by
    dsimp [coefW,C]
    rw [tr,tr,skip,e.apply_symm_apply,sin_add]
    field_simp [(len i).ne',(len (e i)).ne',(len (e.symm i)).ne',(ang i).ne',(ang (e.symm i)).ne']
  let T (i : ι) := (x i)^2*cos (a i)/sin (a i)
  let R (i : ι) := (x (e i))^2*cos (a i)/sin (a i)
  let V (i : ι) := x i*x (e i)/sin (a i)
  have hturn (i : ι) : ConvexTriple.turnEnergy (a i) (x i) (x (e i)) = 2*V i+(T i+R i) := by
    unfold ConvexTriple.turnEnergy V T R
    ring
  have sr : (∑ i, (x i)^2*cos (a (e.symm i))/sin (a (e.symm i))) = ∑ i, R i := by
    have h (i : ι) : (x i)^2*cos (a (e.symm i))/sin (a (e.symm i)) = R (e.symm i) := by simp [R]
    simp_rw [h]
    exact Equiv.sum_comp e.symm R
  unfold pairQ
  simp only [dw,ww,hturn,Finset.sum_add_distrib, ← Finset.mul_sum,sr]
  change 2*(C*∑ i, V i)-(-C)*(∑ i, T i + ∑ i, R i) = C*(2*(∑ i, V i)+((∑ i, T i)+(∑ i, R i)))
  ring

end ConvexFacet
end

end FacetEnergyAssembly

section FacetPrefixAssembly

noncomputable section
open scoped BigOperators
open Real ConvexTriple Fin.NatCast
namespace ConvexFacet

lemma positive_prefix (s : ℕ→ℝ) {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (first : 0 < s 1) (last' : s n < 0) (closed : ∑ k ∈ Finset.range (n+1), s k=0)
    (ordered : ∀ k j, k ≤ j → j ≤ n → s k < 0 → s j ≤ 0) :
    0 < ∑k ∈ Finset.range m, s k := by
  by_cases good : ∀ k ∈ Finset.range m, 0 ≤ s k
  · exact Finset.sum_pos' good ⟨1,Finset.mem_range.mpr (by omega),first⟩
  · push Not at good
    obtain ⟨k,hmk,hk⟩ := good
    have hs : ∑ j ∈ Finset.Ico m (n+1), s j < 0 :=
      Finset.sum_neg' (fun j hj => ordered k j (le_trans (Finset.mem_range.mp hmk).le
        (Finset.mem_Ico.mp hj).1) (by have := (Finset.mem_Ico.mp hj).2; omega) hk)
        ⟨n,Finset.mem_Ico.mpr ⟨hmn,by omega⟩,last'⟩
    have splice := Finset.sum_range_add_sum_Ico s (show m ≤ n+1 by omega)
    rw [closed] at splice
    linarith

private lemma all_range {n : ℕ} {M : Type*} [AddCommMonoid M] (v : Fin (n+1)→M) :
    (∑ k ∈ Finset.range (n+1), v (k : Fin (n+1)))=∑ k, v k := by
  simpa using (Fin.sum_univ_eq_sum_range (fun k : ℕ => v (k : Fin (n+1))) (n+1)).symm

def prefixVertices {n : ℕ} (v : Fin (n+1)→Pt) (i : Fin (n+1)) : Pt :=
  ∑ k ∈ Finset.range i.val, v (k : Fin (n+1))

lemma prefix_edges {n : ℕ} (v : Fin (n+1)→Pt) (closed : ∑i, v i=0) (i : Fin (n+1)) :
    side (finRotate _) (prefixVertices v) i = v i := by
  rcases i with ⟨i,hi⟩
  by_cases h : i < n
  · rw [side,finRotate_of_lt h]
    simp only [prefixVertices,Finset.sum_range_succ]
    simp
    exact congrArg v (Fin.ext (Fin.val_cast_of_lt hi))
  · have he : i=n := by omega
    subst i
    rw [side,finRotate_last']
    have hh := (all_range v).trans closed
    rw [Finset.sum_range_succ] at hh
    simp only [prefixVertices,Fin.val_zero,Finset.range_zero,Finset.sum_empty,zero_sub]
    have e : (n : Fin (n+1))=⟨n,hi⟩ := by apply Fin.ext; simp [Nat.mod_eq_of_lt hi]
    rw [e] at hh
    exact (neg_eq_iff_add_eq_zero.mpr (by simpa [add_comm] using hh))

private def accum {n : ℕ} (a : Fin (n+1)→ℝ) (i : Fin (n+1)) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range k, forwardGap a (i+(r:Fin (n+1)))

private lemma accum_succ {n : ℕ} (a : Fin (n+1)→ℝ) (i : Fin (n+1)) (k : ℕ) :
    accum a i (k+1)=accum a i k+forwardGap a (i+(k:Fin (n+1))) := Finset.sum_range_succ _ _

private lemma accum_full {n : ℕ} (a : Fin (n+1)→ℝ) (i : Fin (n+1)) : accum a i (n+1)=2*π := by
  calc _ = ∑ j : Fin (n+1), forwardGap a (i+j) := all_range (fun j => forwardGap a (i+j))
       _ = ∑ j, forwardGap a j := Equiv.sum_comp (Equiv.addLeft i) (forwardGap a)
       _ = _ := gap_sum a

private lemma accum_trig {n : ℕ} (a : Fin (n+1)→ℝ) (i : Fin (n+1)) (k : ℕ) :
    cos (accum a i k) = cos (a (i+(k:Fin (n+1)))-a i) ∧
    sin (accum a i k) = sin (a (i+(k:Fin (n+1)))-a i) := by
  induction k with
  | zero => simp [accum]
  | succ k ih =>
    let j := i+(k:Fin (n+1))
    have htr : cos (forwardGap a j)=cos (a (finRotate _ j)-a j) ∧
        sin (forwardGap a j)=sin (a (finRotate _ j)-a j) := by
      by_cases hj : j=Fin.last n <;> simp [forwardGap,hj,cos_add_two_pi,sin_add_two_pi]
    rw [accum_succ,cos_add,sin_add,ih.1,ih.2]
    change cos (a j-a i)*cos (forwardGap a j)-sin (a j-a i)*sin (forwardGap a j)=_ ∧
      sin (a j-a i)*cos (forwardGap a j)+cos (a j-a i)*sin (forwardGap a j)=_
    rw [htr.1,htr.2,← cos_add,← sin_add]
    have next : finRotate _ j=i+((k+1:ℕ):Fin (n+1)) := by
      simp [j,finRotate_apply,Nat.cast_add,add_assoc]
    rw [next]
    have e : a j-a i+(a (i+((k+1:ℕ):Fin (n+1)))-a j)=a (i+((k+1:ℕ):Fin (n+1)))-a i := by ring
    rw [e]
    exact ⟨rfl,rfl⟩

private lemma side_from_prefix {n : ℕ} (P : Fin (n+1)→Pt) (i : Fin (n+1)) (m : ℕ) :
    sideValue (finRotate _) P i (P (i+(m:Fin (n+1)))) =
      ∑ k ∈ Finset.range m, det2 (side (finRotate _) P i) (side (finRotate _) P (i+(k:Fin (n+1)))) := by
  induction m with
  | zero => simp [sideValue,det2]
  | succ k ih =>
    rw [Finset.sum_range_succ,← ih]
    simp [sideValue,side,finRotate_apply,det2,add_assoc]
    ring

private lemma sine_nonpos_after {x : ℝ} (lo : π ≤ x) (hi : x ≤ 2*π) : sin x ≤ 0 := by
  have h := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ 2*π-x by linarith) (show 2*π-x ≤ π by linarith)
  rw [sin_two_pi_sub] at h
  linarith

private lemma sine_neg_after {x : ℝ} (lo : π < x) (hi : x < 2*π) : sin x < 0 := by
  have h := sin_pos_of_pos_of_lt_pi (show 0 < 2*π-x by linarith) (show 2*π-x < π by linarith)
  rw [sin_two_pi_sub] at h
  linarith

private def crossSeq {n : ℕ} (P : Fin (n+1)→Pt) (i : Fin (n+1)) (k : ℕ) :=
  det2 (side (finRotate _) P i) (side (finRotate _) P (i+(k:Fin (n+1))))

private lemma cross_closed {n : ℕ} (P : Fin (n+1)→Pt) (i : Fin (n+1)) :
    ∑ k ∈ Finset.range (n+1), crossSeq P i k=0 := by
  change ∑ k ∈ Finset.range (n+1), det2 _ (side _ P (i+(k:Fin (n+1))))=0
  rw [← side_from_prefix]
  simp [sideValue,det2]

private lemma cross_trig {n : ℕ} (P : Fin (n+1)→Pt) (a L : Fin (n+1)→ℝ) (offset : ℝ)
    (edge : ∀i, side (finRotate _) P i=L i • direction (a i+offset)) (i : Fin (n+1)) (k : ℕ) :
    crossSeq P i k=(L i*L (i+(k:Fin (n+1))))*sin (accum a i k) := by
  rw [crossSeq,edge,edge,direction_det,(accum_trig a i k).2]
  congr 2
  ring

private lemma accum_mono {n : ℕ} (a : Fin (n+1)→ℝ) (gp : ∀i, 0 < forwardGap a i) (i : Fin (n+1)) :
    StrictMono (accum a i) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [accum_succ]
  exact lt_add_of_pos_right _ (gp _)

private lemma accum_one {n : ℕ} (a : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    accum a i 1=forwardGap a i := by simp [accum]

/-- Closed, strictly positive lengths at at least three different cyclic
unit directions force every normal or edge turn to be less than π. -/
theorem gaps_lt_pi {n : ℕ} (size : 2 ≤ n) (P : Fin (n+1)→Pt) (a L : Fin (n+1)→ℝ)
    (offset : ℝ) (edge : ∀i, side (finRotate _) P i=L i • direction (a i+offset))
    (len : ∀i, 0 < L i) (gp : ∀i, 0 < forwardGap a i) (i : Fin (n+1)) : forwardGap a i < π := by
  by_contra! h
  have mono := accum_mono a gp i
  have pi1 : π ≤ accum a i 1 := (accum_one a i).symm ▸ h
  have a2 : π < accum a i 2 := lt_of_le_of_lt pi1 (mono (by decide : 1 < 2))
  have h2 : accum a i 2 < 2*π := (mono (show 2 < n+1 by omega)).trans_eq (accum_full a i)
  have first : crossSeq P i 2 < 0 := by
    rw [cross_trig P a L offset edge]
    exact mul_neg_of_pos_of_neg (mul_pos (len _) (len _)) (sine_neg_after a2 h2)
  have alln (k : ℕ) (hk : k < n+1) : crossSeq P i k ≤ 0 := by
    rw [cross_trig P a L offset edge]
    rcases k with _|k
    · simp [accum]
    · apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (len _).le (len _).le)
      apply sine_nonpos_after (pi1.trans (mono.monotone (by omega)))
      exact (mono.monotone hk.le).trans_eq (accum_full a i)
  have hneg := Finset.sum_neg' (s := Finset.range (n+1)) (fun k hk => alln k (Finset.mem_range.mp hk))
    ⟨2,Finset.mem_range.mpr (by omega),first⟩
  rw [cross_closed] at hneg
  linarith

theorem strictSides_of_closed_directions {n : ℕ} (size : 2 ≤ n) (P : Fin (n+1)→Pt)
    (a L : Fin (n+1)→ℝ) (offset : ℝ)
    (edge : ∀i, side (finRotate _) P i=L i • direction (a i+offset))
    (len : ∀i, 0 < L i) (gp : ∀i, 0 < forwardGap a i) : StrictSides (finRotate _) P := by
  have gu := gaps_lt_pi size P a L offset edge len gp
  intro i j hji hjn
  let m : ℕ := (j-i).val
  have mj : i+(m:Fin (n+1))=j := by simp [m,add_sub_cancel_left]
  have m0 : m≠0 := by intro h; rw [h] at mj; simp at mj; exact hji mj.symm
  have m1 : m≠1 := by intro h; rw [h] at mj; simp only [Nat.cast_one] at mj; exact hjn (mj.symm.trans (finRotate_apply i).symm)
  have mge : 2 ≤ m := by omega
  have ms : m < n+1 := (j-i).isLt
  have mono := accum_mono a gp i
  have c1 : 0 < crossSeq P i 1 := by
    rw [cross_trig P a L offset edge,accum_one]
    exact mul_pos (mul_pos (len _) (len _)) (sin_pos_of_pos_of_lt_pi (gp _) (gu _))
  have cl : crossSeq P i n < 0 := by
    rw [cross_trig P a L offset edge]
    have hh := accum_succ a i n
    rw [accum_full] at hh
    have e : accum a i n=2*π-forwardGap a (i+(n:Fin (n+1))) := by linarith
    rw [e,sin_two_pi_sub]
    exact mul_neg_of_pos_of_neg (mul_pos (len _) (len _)) (neg_lt_zero.mpr (sin_pos_of_pos_of_lt_pi (gp _) (gu _)))
  have ordered (k l : ℕ) (kl : k ≤ l) (ln : l ≤ n) (neg : crossSeq P i k < 0) : crossSeq P i l ≤ 0 := by
    rw [cross_trig P a L offset edge] at neg ⊢
    have sn : sin (accum a i k) < 0 := neg_of_mul_neg_right neg (mul_nonneg (len _).le (len _).le)
    have lo : π < accum a i k := by
      by_contra! hk
      have hk0 := mono.monotone (Nat.zero_le k)
      have hk0' : 0 ≤ accum a i k := by simpa [accum] using hk0
      linarith [sin_nonneg_of_nonneg_of_le_pi hk0' hk]
    have hi := (mono.monotone (show l ≤ n+1 by omega)).trans_eq (accum_full a i)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (len _).le (len _).le)
      (sine_nonpos_after (lo.le.trans (mono.monotone kl)) hi)
  have hp := positive_prefix (crossSeq P i) mge (by omega : m ≤ n) c1 cl (cross_closed P i) ordered
  change 0 < sideValue (finRotate _) P i (P j)
  rw [← mj,side_from_prefix]
  exact hp

theorem strictSides_prefix {n : ℕ} (size : 2 ≤ n) (a L : Fin (n+1)→ℝ) (offset : ℝ)
    (len : ∀i, 0 < L i) (gp : ∀i, 0 < forwardGap a i)
    (closed : (∑i, L i • direction (a i+offset))=0) :
    StrictSides (finRotate _) (prefixVertices (fun i => L i • direction (a i+offset))) :=
  strictSides_of_closed_directions size _ a L offset (prefix_edges _ closed) len gp

end ConvexFacet
end

end FacetPrefixAssembly

section ConvexClosedSupportAssembly

namespace ConvexTriple
open ConvexFacet Real
open scoped BigOperators
noncomputable section
variable {n : ℕ}
private abbrev σ_ConvexClosedSupport := finRotate (n+1)

def tangentDir (a : ℝ) : Plane := (-sin a,cos a)

theorem phase_tangent (a t : ℝ) : direction (a+t) = tangentDir (a+t-π/2) := by
  ext <;> simp [direction,tangentDir,cos_sub,sin_sub]

theorem earlier_direction (s t d : ℝ) (hc : cos (s+d)=cos t) (hs : sin (s+d)=sin t) :
    planeNormal (t-d)=planeNormal s := by
  apply normal_eq_of_trig
  · rw [cos_sub,←hc,←hs,cos_add,sin_add]
    linear_combination cos s*(sin_sq_add_cos_sq d)
  · rw [sin_sub,←hc,←hs,cos_add,sin_add]
    linear_combination sin s*(sin_sq_add_cos_sq d)

theorem translated_direction_gap (a : Fin (n+1)→ℝ) (o : ℝ) (i : Fin (n+1)) :
    cos ((a i+o)+forwardGap a i)=cos (a (σ_ConvexClosedSupport i)+o) ∧
    sin ((a i+o)+forwardGap a i)=sin (a (σ_ConvexClosedSupport i)+o) := by
  rw [add_right_comm (a i) o]
  obtain ⟨hc,hs⟩ := direction_gap a i
  simp only [cos_add _ o,sin_add _ o,hc,hs,σ_ConvexClosedSupport,and_self]

theorem closed_support_identities (P : Fin (n+1)→Plane) (a d : Fin (n+1)→ℝ) (offset : ℝ)
    (edge : ∀ i, side σ_ConvexClosedSupport P i=d i • direction (a i+offset))
    (gs : ∀i,0<sin (forwardGap a i)) :
    let ν := fun i => a i+offset-π/2
    let H := fun i => planeNormal (ν i) (P i)
    (∀ i,d i=fanLength σ_ConvexClosedSupport (forwardGap a) H i) ∧
    (∀ i,det2 (P i) (P (σ_ConvexClosedSupport i))=H i*d i) ∧
    (∀ i z,sideValue σ_ConvexClosedSupport P i z=d i*(H i-planeNormal (ν i) z)) := by
  let ν := fun i => a i+offset-π/2
  let H := fun i => planeNormal (ν i) (P i)
  change (∀ i,d i=fanLength σ_ConvexClosedSupport (forwardGap a) H i) ∧ _ ∧ _
  have step i : P (σ_ConvexClosedSupport i) = d i • tangentDir (ν i) + P i := by
    rw [← (phase_tangent (a i) offset)]
    exact sub_eq_iff_eq_add.mp (edge i)
  have coords i : planeNormal (ν i) (P (σ_ConvexClosedSupport i)) = H i ∧
      tangentCoord (ν i) (P (σ_ConvexClosedSupport i))=d i+tangentCoord (ν i) (P i) := by
    rw [step]
    constructor
    · change (d i * (-sin (ν i))+(P i).1)*cos (ν i) + (d i*cos (ν i)+(P i).2)*sin (ν i)=
        (P i).1*cos (ν i)+(P i).2*sin (ν i)
      ring
    · change -(d i*(-sin (ν i))+(P i).1)*sin (ν i)+(d i*cos (ν i)+(P i).2)*cos (ν i)=
        d i+(-(P i).1*sin (ν i)+(P i).2*cos (ν i))
      linear_combination d i*(sin_sq_add_cos_sq (ν i))
  have rightf i : inFrame (ν i) (H i) (tangentCoord (ν i) (P (σ_ConvexClosedSupport i)))=P (σ_ConvexClosedSupport i) := by
    rw [←(coords i).1]; exact frame_reconstruct _ _
  have leftf i : inFrame (ν i) (H i) (tangentCoord (ν i) (P i))=P i := frame_reconstruct _ _
  have angle i : cos (ν i+forwardGap a i)=cos (ν (σ_ConvexClosedSupport i)) ∧ sin (ν i+forwardGap a i)=sin (ν (σ_ConvexClosedSupport i)) := by
    simpa [ν,sub_eq_add_neg,add_assoc] using translated_direction_gap a (offset-π/2) i
  have rightt i : tangentCoord (ν i) (P (σ_ConvexClosedSupport i)) = rightTangent (forwardGap a i) (H i) (H (σ_ConvexClosedSupport i)) := by
    apply rightTangent_eq (gs i).ne'
    rw [←frame_offset,rightf,normal_eq_of_trig (angle i).1 (angle i).2]
  have leftt i : tangentCoord (ν i) (P i) = leftTangent (forwardGap a (σ_ConvexClosedSupport.symm i)) (H (σ_ConvexClosedSupport.symm i)) (H i) := by
    let j := σ_ConvexClosedSupport.symm i
    have hj : σ_ConvexClosedSupport j=i := Equiv.apply_symm_apply _ _
    obtain ⟨hc,hs⟩ := angle j
    rw [hj] at hc hs
    have he := earlier_direction (ν j) (ν i) (forwardGap a j) hc hs
    have hu := (coords j).1
    rw [hj] at hu
    rw [←he,←leftf i,sub_eq_add_neg,frame_offset,cos_neg,sin_neg] at hu
    exact leftTangent_eq (gs j).ne' (by linarith only [hu])
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold fanLength
    rw [←rightt,←leftt,(coords i).2]
    ring
  · intro i
    change det2 (P i) (P (σ_ConvexClosedSupport i))=H i*d i
    rw [step]
    change (P i).1*(d i*cos (ν i)+(P i).2)-(P i).2*(d i*(-sin (ν i))+(P i).1)=
      ((P i).1*cos (ν i)+(P i).2*sin (ν i))*d i
    ring
  · intro i z
    rw [sideValue,edge,phase_tangent]
    change (d i*(-sin (ν i)))*(z.2-(P i).2)-(d i*cos (ν i))*(z.1-(P i).1)=
      d i*(((P i).1*cos (ν i)+(P i).2*sin (ν i))-(z.1*cos (ν i)+z.2*sin (ν i)))
    ring

end
end ConvexTriple

end ConvexClosedSupportAssembly

section ConvexPrefixConcaveAssembly

namespace ConvexTriple
open Real Set ConvexFacet
open scoped BigOperators
open Fin.NatCast
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}
private abbrev σ_ConvexPrefixConcave := finRotate (n+1)

def prefixEdgeMap (L : Fin (n+1)→E →ₗ[ℝ] ℝ) (a : Fin (n+1)→ℝ) (offset : ℝ)
    (j : Fin (n+1)) : E →ₗ[ℝ] Plane :=
  (LinearMap.toSpanSingleton ℝ Plane (direction (a j+offset))).comp (L j)

def prefixPointMap (L : Fin (n+1)→E →ₗ[ℝ] ℝ) (a : Fin (n+1)→ℝ) (offset : ℝ)
    (i : Fin (n+1)) : E →ₗ[ℝ] Plane := ∑ k ∈ Finset.range i.val, prefixEdgeMap L a offset (k:Fin (n+1))

omit [FiniteDimensional ℝ E] in
theorem prefixPointMap_apply (L : Fin (n+1)→E →ₗ[ℝ] ℝ) (a : Fin (n+1)→ℝ) (offset : ℝ)
    (i : Fin (n+1)) (v : E) :
    prefixPointMap L a offset i v=prefixVertices (fun j => L j v • direction (a j+offset)) i := by
  simp only [prefixPointMap,LinearMap.sum_apply,prefixEdgeMap,LinearMap.comp_apply,LinearMap.toSpanSingleton_apply]
  rfl

theorem prefix_area_concave (hn : 2≤n) (a : Fin (n+1)→ℝ) (gp : ∀ i,0<forwardGap a i)
    (offset : ℝ) (L : Fin (n+1)→E →ₗ[ℝ] ℝ) {C : Set E} (hc : Convex ℝ C)
    (hnon : ∀ v∈C,∀ i,0≤L i v)
    (hclose : ∀ v∈C,(∑ i,L i v • direction (a i+offset))=0)
    {u : E} (hu : u∈C) (hu' : ∀ i,0<L i u) :
    ConcaveOn ℝ C (fun v => sqrt (area2 σ_ConvexPrefixConcave (prefixVertices (fun i => L i v • direction (a i+offset))))) := by
  let P := fun v => prefixVertices (fun i => L i v • direction (a i+offset))
  let N := fun i => a i+offset-π/2
  let H := fun i => (planeNormal (N i)).comp (prefixPointMap L a offset i)
  let A := fun v => -(∑ i,signedTurn (forwardGap a i) (H i v) (H (σ_ConvexPrefixConcave i) v))/2
  have heval i v : H i v=planeNormal (N i) (P v i) := by simp [H,P,prefixPointMap_apply]
  have edge v (hv : v∈C) i : side σ_ConvexPrefixConcave (P v) i = L i v • direction (a i+offset) :=
    prefix_edges _ (hclose v hv) i
  have hgap i := gaps_lt_pi hn (P u) a (fun i => L i u) offset (edge u hu) hu' gp i
  have gs i := sin_pos_of_pos_of_lt_pi (gp i) (hgap i)
  have identities v (hv : v∈C) := closed_support_identities (P v) a (fun i => L i v) offset (edge v hv) gs
  have Hnon (i) (v) (hv : v∈C) : 0≤H i v := by
    have hclosed : IsClosed {z | 0≤H i z} := isClosed_le continuous_const (H i).continuous_of_finiteDimensional
    apply (closure_minimal (t:={z | 0≤H i z}) _ hclosed) (segment_subset_closure_openSegment
      (right_mem_segment ℝ u v))
    rintro z ⟨s,t,hs,ht,hst,he⟩
    have hz : z∈C := he ▸ hc hu hv hs.le ht.le hst
    have hl j : 0<L j z := by
      rw [←he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos hs (hu' j)) (mul_nonneg ht.le (hnon v hv j))
    have ss := strictSides_prefix hn a (fun j => L j z) offset hl gp (hclose z hz)
    have hval := sideValue_nonnegative σ_ConvexPrefixConcave (P z) ss i 0
    have hid := (identities z hz).2.2 i (P z 0)
    have hP : P z 0=0 := by simp [P,prefixVertices]
    rw [hid,hP,map_zero,sub_zero] at hval
    change 0≤H i z
    rw [heval]
    exact nonneg_of_mul_nonneg_right hval (hl i)
  have areaeq v (hv : v∈C) : area2 σ_ConvexPrefixConcave (P v)/2=A v := by
    obtain ⟨hLen,hDet,_⟩ := identities v hv
    change (∑ i,det2 (P v i) (P v (σ_ConvexPrefixConcave i)))/2=_
    simp only [hDet,hLen]
    simpa only [A,heval] using fan_area_by_support σ_ConvexPrefixConcave (forwardGap a) (fun i => planeNormal (N i) (P v i))
  have area_non v (hv : v∈C) : 0≤area2 σ_ConvexPrefixConcave (P v) := by
    apply Finset.sum_nonneg
    intro i _
    rw [(identities v hv).2.1]
    exact mul_nonneg (by simpa only [heval] using Hnon i v hv) (hnon v hv i)
  have aa := SupportCycle.indexed_concave hn (forwardGap a) H (fun i => ⟨gp i,hgap i⟩)
    (gap_sum a) Hnon hc A (fun _ => rfl) (fun v hv => by rw [←areaeq v hv]; exact div_nonneg (area_non v hv) (by norm_num))
  apply (aa.smul (Real.sqrt_nonneg 2)).congr
  intro v hv
  change sqrt 2 * sqrt (A v)=sqrt (area2 σ_ConvexPrefixConcave (P v))
  rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤2),←areaeq v hv]
  congr 1
  ring

end
end ConvexTriple

end ConvexPrefixConcaveAssembly

section ConvexVertexMinAssembly

namespace ConvexTriple
open Set Filter
open scoped Topology BigOperators

theorem concave_has_extreme_min {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    (hne : S.Nonempty) {f : (Fin n → ℝ) → ℝ} (hc : Continuous f) (hf : ConcaveOn ℝ S f) :
    ∃ y ∈ S.extremePoints ℝ, ∀ x ∈ S, f y ≤ f x := by
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
  let M := S ∩ f ⁻¹' {f z}
  have hcompact : IsCompact M := hS.inter_right ((isClosed_singleton).preimage hc)
  have hzM : z ∈ M := ⟨hz,rfl⟩
  have hface : IsExtreme ℝ S M := by
    refine ⟨inter_subset_left, ?_⟩
    intro x hx y hy v hv hvseg
    rcases hvseg with ⟨a,b,ha,hb,hab,hvxy⟩
    have hxlow : f z ≤ f x := hmin hx
    have hylow : f z ≤ f y := hmin hy
    have hconc := hf.2 hx hy ha.le hb.le hab
    rw [hvxy] at hconc
    have hfv : f v = f z := hv.2
    rw [hfv] at hconc
    change a*f x + b*f y ≤ f z at hconc
    refine ⟨hx, le_antisymm ?_ hxlow⟩
    by_contra! hgt
    nlinarith [mul_pos ha (sub_pos.mpr hgt),mul_nonneg hb.le (sub_nonneg.mpr hylow),
      congrArg (fun q : ℝ => q * f z) hab]
  obtain ⟨y,hy⟩ := hcompact.extremePoints_nonempty ⟨z,hzM⟩
  refine ⟨y,hface.extremePoints_subset_extremePoints hy,?_⟩
  have heq : f y = f z := (extremePoints_subset hy : y ∈ M).2
  intro x hx
  rw [heq]
  exact hmin hx

end ConvexTriple

end ConvexVertexMinAssembly

section ConvexFreeWeightsAssembly

namespace ConvexTriple
open Set Filter
open scoped Topology

def weightSlice {n d : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (z : Fin d → ℝ) :
    Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ A w = z}

private theorem extreme_direction_zero {n d : ℕ} {A : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    {z : Fin d → ℝ} {w v : Fin n → ℝ} (hw : w ∈ (weightSlice A z).extremePoints ℝ)
    (hv : A v = 0) (hvanish : ∀ i, ¬ (0 < w i ∧ w i < 1) → v i = 0) : v = 0 := by
  have hbox := hw.1.1
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, 0 ≤ w i + s*v i ∧ w i + s*v i ≤ 1 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : 0 < w i ∧ w i < 1
    · have hcont : Continuous (fun s : ℝ => w i + s*v i) := by fun_prop
      have hop := hcont.continuousAt (x := 0) |>.eventually_mem
        (Ioo_mem_nhds (a := (0:ℝ)) (b := (1:ℝ))
          (by simpa using hi.1) (by simpa using hi.2))
      exact hop.mono fun _ hs => ⟨hs.1.le, hs.2.le⟩
    · exact Filter.Eventually.of_forall fun s => by simpa [hvanish i hi] using hbox i
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp hsmall
  let s : ℝ := r/2
  have hs : 0 < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hplus : w + s • v ∈ weightSlice A z := by
    refine ⟨hh (show dist s 0 < r by simpa [Real.dist_eq,abs_of_pos hs]), ?_⟩
    simp [hv,hw.1.2]
  have hminus : w + (-s) • v ∈ weightSlice A z := by
    refine ⟨hh (show dist (-s) 0 < r by simpa [Real.dist_eq,abs_of_pos hs]), ?_⟩
    simp [hv,hw.1.2]
  have he := hw.2 hplus hminus (show w ∈ openSegment ℝ (w+s • v) (w+(-s) • v) by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext i
    change (1/2 : ℝ)*(w i+s*v i)+(1/2 : ℝ)*(w i+-s*v i)=w i
    ring)
  ext i
  have hcoord := congrFun he i
  change w i+s*v i=w i at hcoord
  change v i=0
  rcases mul_eq_zero.mp (show s*v i=0 by linarith) with h|h
  · exact (hs.ne' h).elim
  · exact h

theorem extreme_fractional_card {n d : ℕ} {A : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    {z : Fin d → ℝ} {w : Fin n → ℝ} (hw : w ∈ (weightSlice A z).extremePoints ℝ) :
    Fintype.card {i : Fin n // 0 < w i ∧ w i < 1} ≤ d := by
  classical
  let F := {i : Fin n // 0 < w i ∧ w i < 1}
  let E : (F → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f i => if h : 0 < w i ∧ w i < 1 then f ⟨i,h⟩ else 0
      map_add' := by intro f g; ext i; by_cases hi : 0 < w i ∧ w i < 1 <;> simp [hi]
      map_smul' := by intro t f; ext i; by_cases hi : 0 < w i ∧ w i < 1 <;> simp [hi] }
  have hInj : Function.Injective (A.comp E) := by
    intro f g hfg
    have hh : A (E (f-g)) = 0 := by
      change A (E f) = A (E g) at hfg
      simp [map_sub,hfg]
    have he := extreme_direction_zero hw hh (by
      intro i hi
      simp [E,hi])
    ext i
    have hz := congrFun he i.1
    simpa [E,i.2,sub_eq_zero] using hz
  have hk := LinearMap.finrank_le_finrank_of_injective hInj
  simpa [Module.finrank_fin_fun,F] using hk

end ConvexTriple

namespace ConvexTriple
open Finset
theorem extreme_support_le_five {n : ℕ} {A : (Fin n → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    {z : Fin 3 → ℝ} {w : Fin n → ℝ} (hw : w ∈ (weightSlice A z).extremePoints ℝ)
    (hsum : ∑ i, w i = 3) : (univ.filter (fun i => 0 < w i)).card ≤ 5 := by
  classical
  let sat := univ.filter fun i => w i = 1
  let frac := univ.filter fun i => 0 < w i ∧ w i < 1
  let pos := univ.filter fun i => 0 < w i
  have hf : frac.card ≤ 3 := by
    simpa [frac,Fintype.card_subtype] using extreme_fractional_card hw
  have hsweight : ∑ i ∈ sat, w i = sat.card := by
    calc ∑ i ∈ sat, w i = ∑ _i ∈ sat, (1:ℝ) := by
           apply sum_congr rfl; intro i hi; exact (mem_filter.mp hi).2
         _ = _ := by simp
  have hsle : (sat.card:ℝ) ≤ 3 := by
    rw [← hsweight, ← hsum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hw.1.1 i).1)
  have hp : pos = sat ∪ frac := by
    ext i
    have := hw.1.1 i
    simp only [pos,sat,frac,mem_union,mem_filter,mem_univ,true_and]
    constructor
    · intro hi; by_cases h : w i = 1
      · exact Or.inl h
      · exact Or.inr ⟨hi,lt_of_le_of_ne this.2 h⟩
    · rintro (h|h)
      · rw [h]; norm_num
      · exact h.1
  by_cases hthree : 3 ≤ sat.card
  · have heq : (sat.card:ℝ)=3 := le_antisymm hsle (by exact_mod_cast hthree)
    have hsub : pos ⊆ sat := by
      intro i hi
      by_contra hni
      have hpw : (0:ℝ) < w i := (mem_filter.mp hi).2
      have hbound : ∑ j ∈ insert i sat, w j ≤ 3 := by
        rw [← hsum]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (hw.1.1 j).1)
      rw [sum_insert hni,hsweight,heq] at hbound
      linarith
    have hnat : sat.card=3 := by exact_mod_cast heq
    exact (card_le_card hsub).trans (by omega)
  · change pos.card ≤ 5
    rw [hp]
    have := card_union_le sat frac
    omega

end ConvexTriple

end ConvexFreeWeightsAssembly

section ConvexLengthReductionAssembly

namespace ConvexTriple
open Set Finset
open scoped Topology BigOperators

theorem weightSlice_compact {n d : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (z : Fin d → ℝ) :
    IsCompact (weightSlice A z) := by
  have he : weightSlice A z = Icc (0 : Fin n → ℝ) 1 ∩ A ⁻¹' {z} := by
    ext w
    change ((∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ A w = z) ↔ ((0 ≤ w ∧ w ≤ 1) ∧ A w = z)
    constructor
    · rintro ⟨hb,he⟩; exact ⟨⟨fun i => (hb i).1,fun i => (hb i).2⟩,he⟩
    · rintro ⟨⟨hl,hh⟩,he⟩; exact ⟨fun i => ⟨hl i, hh i⟩,he⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_singleton.preimage A.continuous_of_finiteDimensional)

theorem lower_area_with_five_edges {n : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    {z : Fin 3 → ℝ} {w : Fin n → ℝ} (hw : w ∈ weightSlice A z)
    (hmass : ∀ q ∈ weightSlice A z, ∑ i, q i = 3)
    {f : (Fin n → ℝ) → ℝ} (hc : Continuous f) (hconc : ConcaveOn ℝ (weightSlice A z) f) :
    ∃ q ∈ weightSlice A z, f q ≤ f w ∧ (univ.filter (fun i => 0 < q i)).card ≤ 5 := by
  obtain ⟨q,hq,hmin⟩ :=
    concave_has_extreme_min (weightSlice_compact A z) ⟨w,hw⟩ hc hconc
  exact ⟨q,hq.1,hmin w hw,extreme_support_le_five hq (hmass q hq.1)⟩

end ConvexTriple

end ConvexLengthReductionAssembly

section FacetWeightAssembly

noncomputable section
open scoped BigOperators Matrix
open Real ConvexTriple
namespace ConvexFacet

def weightConstraint {n : ℕ} (a x : Fin (n+1)→ℝ) (offset : ℝ) :
    (Fin (n+1)→ℝ) →ₗ[ℝ] (Fin 3→ℝ) :=
  Matrix.mulVecLin (fun (j : Fin 3) (i : Fin (n+1)) =>
    ![1,cos (a i+offset)/x i,sin (a i+offset)/x i] j)
def weightTarget : Fin 3→ℝ := ![3,0,0]
def weightedArea {n : ℕ} (a x : Fin (n+1)→ℝ) (offset : ℝ) (q : Fin (n+1)→ℝ) :=
  area2 (finRotate _) (prefixVertices (fun i => (q i/x i) • direction (a i+offset)))

theorem continuous_weightedArea {n : ℕ} (a x : Fin (n+1)→ℝ) (offset : ℝ) :
    Continuous (weightedArea a x offset) := by
  unfold weightedArea area2 prefixVertices det2
  fun_prop

theorem weightConstraint_spec {n : ℕ} (a x w : Fin (n+1)→ℝ) (offset : ℝ) :
    weightConstraint a x offset w=weightTarget ↔ (∑ i, w i=3) ∧
      (∑i, (w i/x i) • direction (a i+offset))=0 := by
  let v := ∑i, (w i/x i) • direction (a i+offset)
  have mass : weightConstraint a x offset w 0=∑i,w i := by
    change (∑ i, (1:ℝ)*w i) = ∑i, w i
    simp
  have coord1 : weightConstraint a x offset w 1=v.1 := by
    change (∑ i, (cos (a i+offset)/x i)*w i) = v.1
    simp [v,Prod.fst_sum,direction]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have coord2 : weightConstraint a x offset w 2=v.2 := by
    change (∑ i, (sin (a i+offset)/x i)*w i) = v.2
    simp [v,Prod.snd_sum,direction]
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · intro h
    rw [h] at mass coord1 coord2
    exact ⟨mass.symm,Prod.ext coord1.symm coord2.symm⟩
  · rintro ⟨hm,hv⟩
    change v=0 at hv
    rw [hm] at mass
    rw [hv] at coord1 coord2
    funext i
    fin_cases i <;> assumption

theorem weightSlice_spec {n : ℕ} (a x q : Fin (n+1)→ℝ) (offset : ℝ) :
    q∈weightSlice (weightConstraint a x offset) weightTarget ↔
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ (∑ i, q i=3) ∧ (∑i, (q i/x i) • direction (a i+offset))=0 := by
  change _ ∧ _ ↔ _
  rw [weightConstraint_spec]

end ConvexFacet
end

end FacetWeightAssembly

section ConvexWeightedConcaveAssembly

namespace ConvexTriple
open ConvexFacet Real Set
noncomputable section

theorem convex_weight_slice {N d : ℕ} (A : (Fin N→ℝ) →ₗ[ℝ] (Fin d→ℝ)) (z : Fin d→ℝ) :
    Convex ℝ (weightSlice A z) := by
  intro u hu v hv t s ht hs hts
  constructor
  · intro i
    change 0≤t*u i+s*v i ∧ t*u i+s*v i≤1
    refine ⟨add_nonneg (mul_nonneg ht (hu.1 i).1) (mul_nonneg hs (hv.1 i).1),?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left (hu.1 i).2 ht,
      mul_le_mul_of_nonneg_left (hv.1 i).2 hs,hts]
  · rw [map_add,map_smul,map_smul,hu.2,hv.2,←add_smul,hts,one_smul]

theorem weighted_sqrt_concave {n : ℕ} (hn : 2≤n) (a x : Fin (n+1)→ℝ) (offset : ℝ)
    (gp : ∀i,0<forwardGap a i) (hx : ∀i,0<x i) {q : Fin (n+1)→ℝ}
    (hq : q∈weightSlice (weightConstraint a x offset) weightTarget) (hp : ∀i,0<q i) :
    ConcaveOn ℝ (weightSlice (weightConstraint a x offset) weightTarget)
      (fun v => sqrt (weightedArea a x offset v)) := by
  let L := fun i => ((x i)⁻¹ • LinearMap.proj i : (Fin (n+1)→ℝ) →ₗ[ℝ] ℝ)
  have he i v : L i v=v i/x i := by simp [L,div_eq_mul_inv,mul_comm]
  have h := prefix_area_concave hn a gp offset L (convex_weight_slice _ _)
    (fun v hv i => he i v ▸ div_nonneg (hv.1 i).1 (hx i).le)
    (fun v hv => by simpa only [he] using ((weightSlice_spec a x v offset).mp hv).2.2)
    hq (fun i => he i q ▸ div_pos (hp i) (hx i))
  simpa only [he,weightedArea] using h

end
end ConvexTriple

end ConvexWeightedConcaveAssembly

section ConvexOrderedVerticesAssembly

namespace ConvexTriple.OrderedPolar
open Real Set MeasureTheory
open scoped BigOperators
variable {n : ℕ} (D : OrderedPolar n)
noncomputable def start (i : Fin (n+1)) := D.vertex (next.symm i)
noncomputable def len (i : Fin (n+1)) := fanLength next D.gap D.height i

@[simp] theorem start_next (i : Fin (n+1)) : D.start (next i)=D.vertex i := by simp [start]

include D in
theorem step_ne (i : Fin (n+1)) : next i≠i ∧ next (next i)≠i := by
  have hn := D.at_least_three
  have h1 : (1:Fin (n+1))≠0 := by
    intro h; have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1<n+1 by omega)] at this
  have h2 : (1:Fin (n+1))+1≠0 := by
    intro h
    have ht := congrArg Fin.val h
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1<n+1 by omega),
      Nat.mod_eq_of_lt (show 2<n+1 by omega)] at ht
  constructor
  · rw [next,finRotate_apply]; simpa using h1
  · change finRotate _ (finRotate _ i)≠i
    rw [finRotate_apply,finRotate_apply,add_assoc]; simpa using h2

theorem start_incident i : planeNormal (D.angle i) (D.start i)=D.height i := by
  simpa [start] using D.vertex_on_next (next.symm i)

theorem start_normal_lt {i j : Fin (n+1)} (h1 : j≠i) (h2 : j≠next i) :
    planeNormal (D.angle i) (D.start j)<D.height i := by
  have h3 : i≠next.symm j := by
    intro h
    exact h2 (by simp [h])
  have h4 : i≠next (next.symm j) := by simpa using Ne.symm h1
  have h := D.vertex_strict h3 h4
  rw [D.coord_normal] at h
  change _<(pointMag (D.p i))⁻¹
  rw [←one_div]
  exact (lt_div_iff₀ (mag_pos (D.nonzero i))).mpr (by simpa [start,mul_comm] using h)

theorem len_positive i : 0<D.len i := by
  have hr : i≠next i := (D.step_ne i).1.symm
  have hh := D.start_normal_lt (i:=next i) hr (D.step_ne i).2.symm
  change planeNormal (D.angle (next i)) (D.vertex (next.symm i)) < _ at hh
  rw [← D.previous_frame,←D.normal_next,frame_offset] at hh
  apply sub_pos.mpr
  apply (lt_div_iff₀ (D.sin_gap i)).mpr
  linarith

theorem side_vector (i : Fin (n+1)) :
    ConvexFacet.side next D.start i = (-(D.len i)*sin (D.angle i),D.len i*cos (D.angle i)) := by
  rw [ConvexFacet.side,D.start_next]
  change D.vertex i - D.vertex (next.symm i)=_
  rw [←D.previous_frame]
  ext <;> simp [vertex,inFrame,len,fanLength] <;> ring

theorem side_value (i : Fin (n+1)) (z : Plane) :
    ConvexFacet.sideValue next D.start i z = D.len i*(D.height i - planeNormal (D.angle i) z) := by
  rw [ConvexFacet.sideValue,D.side_vector]
  obtain hs := D.start_incident i
  change (D.start i).1*cos (D.angle i)+(D.start i).2*sin (D.angle i)=D.height i at hs
  change _*(z.2-(D.start i).2)-_*(z.1-(D.start i).1)=_*(_-(z.1*cos _+z.2*sin _))
  rw [←hs]; ring

theorem strict_sides : ConvexFacet.StrictSides next D.start := by
  intro i j hj hk
  rw [D.side_value]
  exact mul_pos (D.len_positive i) (sub_pos.mpr (D.start_normal_lt hj hk))

theorem body_by_edges : D.body = {z | ∀ i, 0≤ConvexFacet.sideValue next D.start i z} := by
  rw [D.body_planePoly]
  ext z
  change (∀ i,planeNormal (D.angle i) z≤D.height i) ↔ (∀ i,0≤ConvexFacet.sideValue next D.start i z)
  simp only [D.side_value,mul_nonneg_iff_of_pos_left (D.len_positive _),sub_nonneg]

theorem face_eq (i : Fin (n+1)) :
    {x ∈ D.body | planeNormal (D.angle i) x = D.height i} = segment ℝ (D.start i) (D.vertex i) := by
  change _=segment ℝ (D.vertex (next.symm i)) (D.vertex i)
  rw [←D.previous_frame]
  rw [D.body_planePoly]
  refine support_face_segment (planePoly_convex _ _) (D.sin_gap _) (D.sin_gap _) ?_ ?_ ?_
  · intro x hx
    rw [D.normal_next,D.normal_previous]
    exact ⟨hx _,hx _⟩
  · rw [D.previous_frame,←D.body_planePoly]; exact D.vertex_mem _
  · rw [←D.body_planePoly]; exact D.vertex_mem _

theorem hull_start : convexHull ℝ (range D.start)=D.body := by
  have hconv : Convex ℝ D.body := D.body_planePoly ▸ planePoly_convex _ _
  have hclosed : IsClosed D.body := D.body_planePoly ▸ planePoly_closed _ _
  have hcomp := Metric.isCompact_of_isClosed_isBounded hclosed D.bounded
  have hsubset : D.body.extremePoints ℝ ⊆ range D.start := by
    intro x hx
    have hx' := hx
    rw [D.body_planePoly] at hx'
    obtain ⟨i,j,hi,_,_⟩ := extreme_two_supports hx'
    have hmem : x ∈ segment ℝ (D.start i) (D.vertex i) := D.face_eq i ▸ ⟨hx.1,hi⟩
    obtain h|h := (mem_extremePoints_iff_forall_segment.mp hx).2 _ (D.vertex_mem _) _ (D.vertex_mem _) hmem
    · exact ⟨i,h⟩
    · exact ⟨next i,(D.start_next i).trans h⟩
  apply Subset.antisymm (convexHull_min (by rintro _ ⟨i,rfl⟩; exact D.vertex_mem _) hconv)
  rw [←closure_convexHull_extremePoints hcomp hconv]
  exact closure_minimal (convexHull_mono hsubset) ((finite_range D.start).isCompact_convexHull ℝ).isClosed

end ConvexTriple.OrderedPolar

end ConvexOrderedVerticesAssembly

section ConvexOrderedExtremesAssembly

namespace ConvexTriple.OrderedPolar
open Real Set
variable {n : ℕ} (D : OrderedPolar n)

theorem vertex_unique {i} {x : Plane} (h1 : planeNormal (D.angle i) x=D.height i)
    (h2 : planeNormal (D.angle (next i)) x=D.height (next i)) : x=D.vertex i := by
  let t := tangentCoord (D.angle i) x
  have hfr : inFrame (D.angle i) (D.height i) t = x := by rw [←h1]; exact frame_reconstruct _ _
  rw [←D.normal_next,←hfr,frame_offset] at h2
  have ht := rightTangent_eq (D.sin_gap i).ne' h2
  rw [←hfr,ht]
  rfl

private theorem mix_top {s t a b h:ℝ} (hs : 0<s) (ht : 0<t) (hadd : s+t=1)
    (ha : a≤h) (hb : b≤h) (heq : s*a+t*b=h) : a=h ∧ b=h := by
  have hsum : s*(h-a)+t*(h-b)=0 := by linear_combination h*hadd - heq
  have hparts := (add_eq_zero_iff_of_nonneg (mul_nonneg hs.le (sub_nonneg.mpr ha))
    (mul_nonneg ht.le (sub_nonneg.mpr hb))).mp hsum
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hparts.1).resolve_left hs.ne')).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp hparts.2).resolve_left ht.ne')).symm⟩

theorem vertex_extreme (i) : D.vertex i ∈ D.body.extremePoints ℝ := by
  refine ⟨D.vertex_mem i,?_⟩
  intro u hu v hv hz
  obtain ⟨s,t,hs,ht,hadd,he⟩ := hz
  rw [D.body_planePoly] at hu hv
  have top (j) (h : planeNormal (D.angle j) (D.vertex i)=D.height j) :
      planeNormal (D.angle j) u=D.height j ∧ planeNormal (D.angle j) v=D.height j := by
    rw [←he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    exact mix_top hs ht hadd (hu j) (hv j) h
  have a := top i (D.vertex_on_own i)
  have b := top (next i) (D.vertex_on_next i)
  exact D.vertex_unique a.1 b.1

theorem range_extremes : range D.start=D.body.extremePoints ℝ := by
  apply Subset.antisymm
  · rintro _ ⟨i,rfl⟩; exact D.vertex_extreme _
  · rw [←D.hull_start]
    exact extremePoints_convexHull_subset

theorem start_inj : Function.Injective D.start := by
  intro i j h
  by_contra hn
  by_cases hn1 : j=next i
  · subst j
    have ht := D.start_normal_lt (i:=next i) (j:=i) (D.step_ne i).1.symm (D.step_ne i).2.symm
    rw [h,D.start_incident] at ht
    exact lt_irrefl _ ht
  · have ht := D.start_normal_lt (i:=i) (j:=j) (Ne.symm hn) hn1
    rw [←h,D.start_incident] at ht
    exact lt_irrefl _ ht

end ConvexTriple.OrderedPolar

end ConvexOrderedExtremesAssembly

section ConvexPetalVisibilityAssembly

namespace ConvexTriple

/-- An isolated violated facet is the only violated facet. The line of the facet,
cut down by its two neighbors, is a central edge. Each other facet has a relative
interior point strictly on the good side of this facet. -/
theorem isolated_facet {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : Equiv.Perm ι) (F : ι → V →ᵃ[ℝ] ℝ)
    (hline : ∀ i q, F i q=0 → 0≤F (σ.symm i) q → 0≤F (σ i) q → ∀ j, 0≤F j q)
    (htouch : ∀ i j, i≠j → ∃ y, F j y=0 ∧ 0<F i y ∧ ∀ k, 0≤F k y)
    {i : ι} {z : V} (hz : F i z<0)
    (hp : 0≤F (σ.symm i) z) (hn : 0≤F (σ i) z) :
    ∀ j, j≠i → 0≤F j z := by
  intro j hj
  by_contra! hbad
  obtain ⟨y,hyj,hyi,hy⟩ := htouch i j hj.symm
  let t := -(F i z)/(F i y-F i z)
  have hd : 0<F i y-F i z := by linarith
  have ht : 0<t := div_pos (neg_pos.mpr hz) hd
  have ht' : t<1 := (div_lt_one hd).mpr (by linarith)
  let q := AffineMap.lineMap z y t
  have calcq (k : ι) : F k q = (1-t)*F k z + t*F k y := by
    rw [show q=AffineMap.lineMap z y t from rfl, (F k).apply_lineMap,
      AffineMap.lineMap_apply_module]
    rfl
  have he : F i q=0 := by rw [calcq]; dsimp [t]; field_simp [hd.ne']; ring
  have nonneg (k : ι) (hk : 0≤F k z) : 0≤F k q := by
    rw [calcq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) hk) (mul_nonneg ht.le (hy k))
  have hh := hline i q he (nonneg _ hp) (nonneg _ hn) j
  rw [calcq, hyj, mul_zero, add_zero] at hh
  exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg (sub_pos.mpr ht') hbad)

theorem monochrome_single_facet {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : Equiv.Perm ι) (F : ι → V →ᵃ[ℝ] ℝ) (owner : ι→Fin 3)
    (hcolor : ∀ i, owner i≠owner (σ i))
    (hline : ∀ i q, F i q=0 → 0≤F (σ.symm i) q → 0≤F (σ i) q → ∀ j, 0≤F j q)
    (htouch : ∀ i j, i≠j → ∃ y, F j y=0 ∧ 0<F i y ∧ ∀ k, 0≤F k y)
    {k : Fin 3} {i : ι} {z : V} (hz : F i z<0)
    (hmono : ∀ e, F e z<0 → owner e=k) : ∀ j, j≠i → 0≤F j z := by
  have hi := hmono i hz
  apply isolated_facet σ F hline htouch hz
  · by_contra! h
    have hh := hcolor (σ.symm i)
    rw [σ.apply_symm_apply] at hh
    exact hh ((hmono _ h).trans hi.symm)
  · by_contra! h
    exact hcolor i (hi.trans (hmono _ h).symm)

end ConvexTriple

end ConvexPetalVisibilityAssembly

section ConvexEdgeChartAssembly

namespace ConvexTriple
open MeasureTheory Set

def earDet (d e : ℝ×ℝ) : ℝ := d.1*e.2-d.2*e.1

noncomputable def earInnerArea (d e : ℝ×ℝ) : ℝ := earDet d e/2

noncomputable def earWidthSlope (d e f : ℝ×ℝ) : ℝ :=
  -earDet d f/(2*earInnerArea d e*earInnerArea e f)

/-- Depth is the first coordinate and distance along the central edge the second.
Here d is the preceding edge vector, and e is the given edge vector. -/
noncomputable def edgeChart (p d e z : ℝ×ℝ) : ℝ×ℝ :=
  p + earLinear ((1/earInnerArea d e) • d) e z

noncomputable def edgeCoordinates (p d e z : ℝ×ℝ) : ℝ×ℝ :=
  (earDet (z-p) e/2, earDet d (z-p)/(2*earInnerArea d e))

theorem edgeChart_inverse (p d e z : ℝ×ℝ) (h : 0 < earInnerArea d e) :
    edgeChart p d e (edgeCoordinates p d e z) = z := by
  have h' : earDet d e ≠ 0 := by dsimp [earInnerArea] at h; linarith
  ext <;> simp [edgeChart,edgeCoordinates,earLinear_apply,earInnerArea,earDet,
    smul_eq_mul] at * <;> field_simp <;> ring

theorem edgeCoordinates_inverse (p d e z : ℝ×ℝ) (h : 0 < earInnerArea d e) :
    edgeCoordinates p d e (edgeChart p d e z) = z := by
  have h' : earDet d e ≠ 0 := by dsimp [earInnerArea] at h; linarith
  ext <;> simp [edgeChart,edgeCoordinates,earLinear_apply,earInnerArea,earDet,
    smul_eq_mul] at * <;> field_simp <;> ring

theorem volume_edgeChart (p d e : ℝ×ℝ) (s : Set (ℝ×ℝ)) (h : 0<earInnerArea d e) :
    volume (edgeChart p d e '' s) = 2 * volume s := by
  change volume ((fun z => p+earLinear ((1/earInnerArea d e) • d) e z) '' s) = _
  rw [volume_affine_chart]
  have h' : earDet d e ≠ 0 := by dsimp [earInnerArea] at h; linarith
  have hdet : ((1/earInnerArea d e) • d).1*e.2 - ((1/earInnerArea d e) • d).2*e.1 = 2 := by
    simp [smul_eq_mul,earInnerArea,earDet] at *
    field_simp
  rw [hdet]
  norm_num

theorem edgeChart_normalization (p d e f : ℝ×ℝ) (hD : 0<earInnerArea d e)
    (hE : 0<earInnerArea e f) :
    edgeChart p d e (-earInnerArea d e,0) = p-d ∧
    edgeChart p d e (0,0) = p ∧
    edgeChart p d e (0,1) = p+e ∧
    edgeChart p d e (-earInnerArea e f, 1-earWidthSlope d e f*earInnerArea e f) = p+e+f := by
  have h' : earDet d e ≠ 0 := by dsimp [earInnerArea] at hD; linarith
  have h'' : earDet e f ≠ 0 := by dsimp [earInnerArea] at hE; linarith
  refine ⟨?_,?_,?_,?_⟩ <;> ext <;>
    simp [edgeChart,earLinear_apply,earWidthSlope,earInnerArea,earDet,
      smul_eq_mul] at * <;> field_simp <;> ring

end ConvexTriple

namespace ConvexTriple

theorem edgeChart_halfplanes (p d e f z : ℝ×ℝ) (hD : 0<earInnerArea d e)
    (hE : 0<earInnerArea e f) :
    earDet d (edgeChart p d e z - p) = 2*earInnerArea d e*z.2 ∧
    earDet e (edgeChart p d e z - p) = -2*z.1 ∧
    earDet f (edgeChart p d e z - (p+e)) =
      2*earInnerArea e f*(1+earWidthSlope d e f*z.1-z.2) := by
  have h' : earDet d e ≠ 0 := by dsimp [earInnerArea] at hD; linarith
  have h'' : earDet e f ≠ 0 := by dsimp [earInnerArea] at hE; linarith
  have cut : 2*earInnerArea e f*(1+earWidthSlope d e f*z.1-z.2) =
      2*earInnerArea e f*(1-z.2) - (earDet d f/earInnerArea d e)*z.1 := by
    unfold earWidthSlope
    field_simp [hD.ne',hE.ne']
    ring
  rw [cut]
  unfold edgeChart
  simp only [earLinear_apply]
  generalize HD : earInnerArea d e = D at hD ⊢
  refine ⟨?_,?_,?_⟩ <;>
    simp [earDet,earInnerArea,smul_eq_mul] <;>
    field_simp [hD.ne'] <;> rw [← HD] <;> simp [earInnerArea,earDet] <;> ring

end ConvexTriple

end ConvexEdgeChartAssembly

section ConvexPetalFanAssembly

namespace ConvexTriple.Petal
open ConvexTriple

noncomputable def edgeForm (p e : ℝ×ℝ) : (ℝ×ℝ) →ᵃ[ℝ] ℝ :=
  (e.1 • LinearMap.snd ℝ ℝ ℝ-e.2 • LinearMap.fst ℝ ℝ ℝ).toAffineMap +
    AffineMap.const ℝ (ℝ×ℝ) (-earDet e p)

theorem edgeForm_apply (p e z : ℝ×ℝ) : edgeForm p e z=earDet e (z-p) := by
  simp [edgeForm,earDet,smul_eq_mul]
  ring

variable {ι : Type*}

def side (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) := P (σ i)-P i

noncomputable def guard (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) :=
  edgeForm (P i) (side σ P i)

theorem guard_from_start (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) :
    guard σ P i (P i)=0 ∧ guard σ P i (P (σ i))=0 := by
  simp [guard,edgeForm_apply,side,earDet,mul_comm]

theorem guard_previous (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) (z : ℝ×ℝ) :
    guard σ P (σ.symm i) z = earDet (side σ P (σ.symm i)) (z-P i) := by
  simp [guard,edgeForm_apply,side,earDet]
  ring

theorem guard_touch (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ)
    (hcycle : ∀ i, σ (σ i)≠i)
    (hinside : ∀ e j, 0≤guard σ P e (P j))
    (hstrict : ∀ e j, j≠e → j≠σ e → 0<guard σ P e (P j)) :
    ∀ i j, i≠j → ∃ y, guard σ P j y=0 ∧ 0<guard σ P i y ∧ ∀ k, 0≤guard σ P k y := by
  intro i j hij
  by_cases he : j=σ i
  · subst j
    refine ⟨P (σ (σ i)),(guard_from_start σ P _).2,hstrict _ _ (hcycle i) ?_,fun k => hinside k _⟩
    exact fun h => hij (σ.injective h).symm
  · exact ⟨P j,(guard_from_start σ P _).1,hstrict _ _ hij.symm he,fun k => hinside k _⟩

theorem guard_slice (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ)
    (hD : ∀ i, 0<earInnerArea (side σ P (σ.symm i)) (side σ P i))
    (hinside : ∀ e j, 0≤guard σ P e (P j))
    (i : ι) (q : ℝ×ℝ) (hi : guard σ P i q=0)
    (hp : 0≤guard σ P (σ.symm i) q) (hn : 0≤guard σ P (σ i) q) :
    ∀ j, 0≤guard σ P j q := by
  let d := side σ P (σ.symm i)
  let e := side σ P i
  let f := side σ P (σ i)
  let z := edgeCoordinates (P i) d e q
  have hde : 0<earInnerArea d e := hD i
  have hef : 0<earInnerArea e f := by simpa [e,f] using hD (σ i)
  have hinv : edgeChart (P i) d e z = q := edgeChart_inverse _ _ _ _ hde
  obtain ⟨h₁,h₂,h₃⟩ := edgeChart_halfplanes (P i) d e f z hde hef
  rw [hinv] at h₁ h₂ h₃
  rw [guard_previous] at hp
  change 0≤earDet d (q-P i) at hp
  rw [guard,edgeForm_apply] at hi hn
  have hv : P i+e=P (σ i) := by dsimp [e,side]; abel
  rw [hv] at h₃
  have hz₀ : z.1=0 := by change earDet e (q-P i)=0 at hi; linarith
  have hz₁ : 0≤z.2 := nonneg_of_mul_nonneg_right (h₁ ▸ hp) (by positivity)
  have hz₂ : z.2≤1 := by
    rw [hz₀,mul_zero,add_zero] at h₃
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h₃ ▸ hn) (by positivity))
  have hpoint : q = AffineMap.lineMap (P i) (P (σ i)) z.2 := by
    rw [←hinv, AffineMap.lineMap_apply_module']
    ext <;> simp [edgeChart,earLinear_apply,hz₀,e,side,smul_eq_mul] <;> ring
  intro j
  rw [hpoint, (guard σ P j).apply_lineMap, AffineMap.lineMap_apply_module]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz₂) (hinside j i)) (mul_nonneg hz₁ (hinside j (σ i)))

theorem guard_mono_unique (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (owner : ι→Fin 3)
    (hcolor : ∀ i, owner i≠owner (σ i)) (hcycle : ∀ i,σ (σ i)≠i)
    (hD : ∀ i, 0<earInnerArea (side σ P (σ.symm i)) (side σ P i))
    (hinside : ∀ e j, 0≤guard σ P e (P j))
    (hstrict : ∀ e j, j≠e → j≠σ e → 0<guard σ P e (P j))
    {k : Fin 3} {i : ι} {z : ℝ×ℝ} (hz : guard σ P i z<0)
    (hmono : ∀ e, guard σ P e z<0 → owner e=k) : ∀ j, j≠i → 0≤guard σ P j z :=
  monochrome_single_facet σ _ owner hcolor (guard_slice σ P hD hinside)
    (guard_touch σ P hcycle hinside hstrict) hz hmono

end ConvexTriple.Petal

end ConvexPetalFanAssembly

section ConvexPetalEnvelopeAssembly

namespace ConvexTriple.Petal
open Set Metric

variable {ι : Type*}

def envelope (W : Set (ℝ×ℝ)) (H : ι→Set (ℝ×ℝ)) (i j : ι) : Set (ℝ×ℝ) :=
  W ∩ ⋂ k : {k : ι // k≠i ∧ k≠j}, H k

theorem mem_envelope {W : Set (ℝ×ℝ)} {H : ι→Set (ℝ×ℝ)} {i j : ι} {p : ℝ×ℝ} :
    p∈envelope W H i j ↔ p∈W ∧ ∀ k, k≠i → k≠j → p∈H k := by simp [envelope]

theorem envelope_compact {W : Set (ℝ×ℝ)} {H : ι→Set (ℝ×ℝ)} (i j : ι)
    (hW : IsCompact W) (hH : ∀ k, IsClosed (H k)) : IsCompact (envelope W H i j) :=
  hW.inter_right (isClosed_iInter fun k => hH k)

theorem envelope_convex {W : Set (ℝ×ℝ)} {H : ι→Set (ℝ×ℝ)} (i j : ι)
    (hW : Convex ℝ W) (hH : ∀ k, Convex ℝ (H k)) : Convex ℝ (envelope W H i j) :=
  hW.inter (convex_iInter fun k => hH k)

theorem envelope_interior [Finite ι] {W : Set (ℝ×ℝ)} {H : ι→Set (ℝ×ℝ)}
    (i j : ι) {p : ℝ×ℝ} (hp : p∈interior W) (h : ∀ k, k≠i → k≠j → p∈interior (H k)) :
    p∈interior (envelope W H i j) := by
  rw [envelope,interior_inter,interior_iInter_of_finite]
  exact ⟨hp,mem_iInter.mpr fun k => h k k.2.1 k.2.2⟩

theorem ray_maximum {K : Set (ℝ×ℝ)} (hK : IsCompact K) {p d : ℝ×ℝ}
    (hp : p∈interior K) (hd : d≠0) :
    ∃ t : ℝ, 0<t ∧ p+t • d∈K ∧ ∀ s : ℝ, p+s • d∈K → s≤t := by
  let f : ℝ→ℝ×ℝ := fun t => p+t • d
  have hcont : Continuous f := by dsimp [f]; fun_prop
  let A := f ⁻¹' K
  have hclosed : IsClosed A := hK.isClosed.preimage hcont
  have hnorm : 0<‖d‖ := norm_pos_iff.mpr hd
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall p
  have hrad (s : ℝ) : dist (f s) p=|s| * ‖d‖ := by simp [f,dist_eq_norm,norm_smul,Real.norm_eq_abs]
  have hb : Bornology.IsBounded A := by
    apply (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mpr
    refine ⟨R/‖d‖,fun s hs => ?_⟩
    have hh : dist (f s) p ≤ R := hR hs
    rw [hrad] at hh
    change dist s 0 ≤ _
    simpa [Real.dist_eq] using (le_div_iff₀ hnorm).mpr hh
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let u := ε/(2*‖d‖)
  have hu : 0<u := by dsimp [u]; positivity
  have he : u∈A := by
    apply hball
    change dist (f u) p<ε
    rw [hrad,abs_of_pos hu]
    dsimp [u]; field_simp; linarith
  obtain ⟨t,ht,hmax⟩ := (Metric.isCompact_of_isClosed_isBounded hclosed hb).exists_isMaxOn
    ⟨u,he⟩ (f:=id) continuous_id.continuousOn
  exact ⟨t,lt_of_lt_of_le hu (hmax he),ht,fun _ hs => hmax hs⟩

end ConvexTriple.Petal

namespace ConvexTriple.Petal
open Set
variable {ι : Type*}

def half (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) : Set (ℝ×ℝ) :=
  {z | 0≤guard σ P i z}

theorem guard_continuous (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) :
    Continuous (guard σ P i) := by
  change Continuous (fun z => guard σ P i z)
  simp only [guard,edgeForm_apply,earDet,Prod.fst_sub,Prod.snd_sub]
  fun_prop

theorem half_closed (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) : IsClosed (half σ P i) :=
  isClosed_le continuous_const (guard_continuous σ P i)

theorem half_convex (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) : Convex ℝ (half σ P i) :=
  (convex_Ici (0:ℝ)).affine_preimage (guard σ P i)

def cornerBody (W : Set (ℝ×ℝ)) (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (j : ι) : Set (ℝ×ℝ) :=
  envelope W (half σ P) (σ.symm j) j

theorem corner_interior [Finite ι] {W : Set (ℝ×ℝ)} (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ)
    (hp : ∀ i, P i∈interior W) (hstrict : ∀ e j, j≠e → j≠σ e → 0<guard σ P e (P j))
    (i : ι) : P i∈interior (cornerBody W σ P i) := by
  apply envelope_interior _ _ (hp i)
  intro k hkp hki
  have hgt : 0<guard σ P k (P i) := hstrict k i hki.symm (by
    intro he
    exact hkp (by rw [he,σ.symm_apply_apply]))
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpen_lt continuous_const (guard_continuous σ P k)).mem_nhds hgt)
    (fun x hh => (show 0<guard σ P k x from hh).le))

end ConvexTriple.Petal

end ConvexPetalEnvelopeAssembly

section ConvexEarWidthAssembly

namespace ConvexTriple
open Set MeasureTheory

theorem weighted_mem_triangle (p q r : ℝ×ℝ) {a b c : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (hint : a+b+c=1) : a • p+b • q+c • r ∈ convexHull ℝ {p,q,r} := by
  let pts := ![p,q,r]
  let wt := ![a,b,c]
  have hw (i : Fin 3) (_ : i∈Finset.univ) : 0≤wt i := by fin_cases i <;> simp_all [wt]
  have hsum : ∑ i, wt i = 1 := by simpa [wt,Fin.sum_univ_three,add_assoc] using hint
  have hf (i : Fin 3) (_ : i∈Finset.univ) : pts i ∈ convexHull ℝ {p,q,r} := by
    apply subset_convexHull
    fin_cases i <;> simp [pts]
  have hh := (convex_convexHull ℝ {p,q,r}).sum_mem hw hsum hf
  simpa [wt,pts, Fin.sum_univ_three, add_assoc] using hh

/-- Twice the coordinate area gives the physical area in an edge chart. -/
theorem ear_width_guard (T : Set (ℝ×ℝ)) (ω : ℝ)
    (hT : ∀ z∈T, z.1≤0 ∧ 0≤z.2 ∧ z.2≤1+ω*z.1) : (2*volume.real T)*ω ≤ 1 := by
  rcases le_or_gt ω 0 with hw | hw
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hw).trans (by norm_num)
  let A : ℝ×ℝ := (0,0)
  let B : ℝ×ℝ := (0,1)
  let C : ℝ×ℝ := (-1/ω,0)
  let U := convexHull ℝ {A,B,C}
  have hsub : T ⊆ U := by
    intro z hz
    rcases hT z hz with ⟨hz₀,hz₁,hz₂⟩
    have hm := weighted_mem_triangle A B C
      (show 0≤1+ω*z.1-z.2 by linarith)
      hz₁ (show 0≤-ω*z.1 by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hw.le hz₀])
      (show 1+ω*z.1-z.2+z.2+-ω*z.1=1 by ring)
    have hh : (1+ω*z.1-z.2) • A+z.2 • B+(-ω*z.1) • C = z := by
      ext <;> simp [A,B,C,smul_eq_mul]
      field_simp
    rwa [hh] at hm
  have hv : volume U = ENNReal.ofReal ((1/ω)/2) := by
    rw [volume_convexHull_three]
    simp [A,B,C,abs_div,abs_of_pos hw]
  have hm := measureReal_mono hsub (show volume U≠⊤ by rw [hv]; finiteness)
  have hr : volume.real U = (1/ω)/2 := by
    rw [measureReal_def,hv,ENNReal.toReal_ofReal (by positivity)]
  rw [hr] at hm
  have hz : 2*volume.real T≤1/ω := by linarith
  exact (le_div_iff₀ hw).mp hz

end ConvexTriple

end ConvexEarWidthAssembly

section ConvexCornerTriangleAssembly

namespace ConvexTriple.Petal
open Set MeasureTheory

noncomputable def gapTriangle (p d e : ℝ×ℝ) (a b : ℝ) : Set (ℝ×ℝ) :=
  (fun z => p+earLinear (a • d) (b • (-e)) z) '' triangle 0 0 1

theorem gapTriangle_area (p d e : ℝ×ℝ) {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hD : 0<earInnerArea d e) : volume.real (gapTriangle p d e a b)=earInnerArea d e*a*b := by
  rw [measureReal_def, gapTriangle,volume_affine_chart,volume_triangle, ENNReal.toReal_mul]
  have hj : (a • d).1*(b • (-e)).2 - (a • d).2*(b • (-e)).1 =
      -(2*earInnerArea d e*a*b) := by simp [earInnerArea,earDet,smul_eq_mul]; ring
  rw [hj,abs_neg,abs_of_pos (by positivity),ENNReal.toReal_ofReal (by positivity)]
  norm_num
  ring

private theorem gap_unit_convex : Convex ℝ (triangle 0 0 1) := by
  let X := LinearMap.fst ℝ ℝ ℝ
  let Y := LinearMap.snd ℝ ℝ ℝ
  exact (convex_halfSpace_gt X.isLinear 0).inter
    ((convex_halfSpace_gt Y.isLinear 0).inter (convex_halfSpace_lt (X+Y).isLinear 1))

theorem gapTriangle_convex (p d e : ℝ×ℝ) (a b : ℝ) : Convex ℝ (gapTriangle p d e a b) := by
  let f := earLinear (a • d) (b • (-e))
  let g := (AffineEquiv.constVAdd ℝ (ℝ×ℝ) p).toAffineMap
  have h := (gap_unit_convex.linear_image f).affine_image g
  have he : gapTriangle p d e a b = g '' (f '' (triangle 0 0 1)) := by rw [Set.image_image]; rfl
  rw [he]
  exact h

theorem gapTriangle_subset {K : Set (ℝ×ℝ)} (hK : Convex ℝ K) {p d e : ℝ×ℝ} {a b : ℝ}
    (hp : p∈K) (ha : p+a • d∈K) (hb : p+b • (-e)∈K) : gapTriangle p d e a b ⊆ K := by
  rintro z ⟨y,hy,rfl⟩
  rcases hy with ⟨hx,hy,hxy⟩
  have h := weighted_mem_triangle p (p+a • d) (p+b • (-e))
    (show 0≤1-y.1-y.2 by linarith) hx.le hy.le (by ring)
  have hsub : convexHull ℝ {p,p+a • d,p+b • (-e)}⊆K := by
    apply convexHull_min _ hK
    rintro z (rfl | rfl | hz)
    · exact hp
    · exact ha
    · exact (Set.mem_singleton_iff.mp hz) ▸ hb
  convert hsub h using 1
  ext <;> simp [earLinear_apply,smul_eq_mul] <;> ring

theorem gapTriangle_negative {p d e : ℝ×ℝ} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hD : 0<earInnerArea d e) {z : ℝ×ℝ} (hz : z∈gapTriangle p d e a b) :
    earDet d (z-p)<0 ∧ earDet e (z-p)<0 := by
  rcases hz with ⟨y,hy,rfl⟩
  rcases hy with ⟨hx,hy,_⟩
  have hrel : 0<earDet d e := by dsimp [earInnerArea] at hD; linarith
  have h₁ := mul_pos (mul_pos hrel hb) hy
  have h₂ := mul_pos (mul_pos hrel ha) hx
  constructor <;> simp [earDet,earLinear_apply,smul_eq_mul] at * <;> nlinarith only [h₁,h₂]

end ConvexTriple.Petal

end ConvexCornerTriangleAssembly

section ConvexPetalCellsAssembly

namespace ConvexTriple.Petal
open MeasureTheory Set
open scoped Function

variable {α ι : Type*} [DecidableEq ι]

def cell (W : Set α) (H : ι→Set α) (v : Finset ι) : Set α :=
  {z | z∈W ∧ ∀ i, i∈v ↔ z∉H i}

def body (W : Set α) (H : ι→Set α) (owner : ι→Fin 3) (k : Fin 3) : Set α :=
  {z | z∈W ∧ ∀ e, owner e=k → z∈H e}

def lens (W : Set α) (H : ι→Set α) (owner : ι→Fin 3) (k : Fin 3) : Set α :=
  {z | z∈W ∧ ∀ e, owner e≠k → z∈H e}

def sole (W : Set α) (H : ι→Set α) (owner : ι→Fin 3) (k : Fin 3) : Set α :=
  {z | z∈body W H owner k ∧ ∀ j, j≠k → z∉body W H owner j}

omit [DecidableEq ι] in
theorem lens_pair (W : Set α) (H : ι→Set α) (owner : ι→Fin 3)
    {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    lens W H owner k = body W H owner i ∩ body W H owner j := by
  ext z
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨⟨hz,fun e he => h e (he ▸ hik)⟩,⟨hz,fun e he => h e (he ▸ hjk)⟩⟩
  · rintro ⟨⟨hz,hi⟩,⟨_,hj⟩⟩
    refine ⟨hz,fun e he => ?_⟩
    have hh : owner e=i ∨ owner e=j := by omega
    exact hh.elim (hi e) (hj e)

omit [DecidableEq ι] in
theorem cell_disjoint (W : Set α) (H : ι→Set α) {v w : Finset ι} (h : v≠w) :
    Disjoint (cell W H v) (cell W H w) := by
  refine Set.disjoint_left.mpr fun z hz hz' => h ?_
  ext i
  exact (hz.2 i).trans (hz'.2 i).symm

theorem lens_decomposition [Fintype ι] (W : Set α) (H : ι→Set α) (owner : ι→Fin 3)
    (hsingle : ∀ z∈W, ∀ k, (∀ e, z∉H e → owner e=k) →
      ∀ e, z∉H e → ∀ j, j≠e → z∈H j) (k : Fin 3) :
    lens W H owner k = cell W H ∅ ∪
        ⋃ e ∈ Finset.univ.filter (fun i => owner i=k), cell W H {e} := by
  classical
  ext z
  constructor
  · rintro ⟨hz,hh⟩
    by_cases hall : ∀ e, z∈H e
    · exact Or.inl ⟨hz,fun e => by simp [hall]⟩
    · push Not at hall
      obtain ⟨e,he⟩ := hall
      have hmono (j : ι) (hj : z∉H j) : owner j=k := by by_contra hn; exact hj (hh j hn)
      refine Or.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨by simp [hmono e he],hz,?_⟩⟩)
      intro j
      by_cases hje : j=e
      · subst j; simp [he]
      · simp [hje,hsingle z hz k hmono e he j hje]
  · rintro (h|h)
    · exact ⟨h.1,fun e _ => by
        by_contra hn
        have hbad := (h.2 e).mpr hn
        simp at hbad⟩
    · rcases mem_iUnion.mp h with ⟨e,hh⟩
      rcases mem_iUnion.mp hh with ⟨he,hz⟩
      obtain ⟨_,he'⟩ := Finset.mem_filter.mp he
      exact ⟨hz.1,fun j hj => by
        by_contra hbad
        have hje := (hz.2 j).mpr hbad
        rw [Finset.mem_singleton] at hje
        exact hj (hje ▸ he')⟩

theorem cell_measurable [Fintype ι] [MeasurableSpace α] {W : Set α} {H : ι→Set α}
    (hW : MeasurableSet W) (hH : ∀ e, MeasurableSet (H e)) (v : Finset ι) :
    MeasurableSet (cell W H v) := by
  have he : cell W H v = W ∩ ⋂ e, (if e∈v then (H e)ᶜ else H e) := by
    ext z
    simp only [cell,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    apply and_congr_right
    intro _
    constructor
    · intro h e; by_cases he : e∈v
      · simpa [he] using (h e).mp he
      · simpa [he] using (not_congr (h e)).mp he
    · intro h e; by_cases he : e∈v <;> simpa [he] using h e
  rw [he]
  exact hW.inter (MeasurableSet.iInter fun e => by split <;> simp_all)

theorem lens_area [Fintype ι] [MeasurableSpace α] (μ : Measure α) {W : Set α} {H : ι→Set α}
    (owner : ι→Fin 3) (hW : MeasurableSet W) (hH : ∀ e, MeasurableSet (H e)) (hf : μ W≠⊤)
    (hsingle : ∀ z∈W, ∀ k, (∀ e, z∉H e → owner e=k) →
      ∀ e, z∉H e → ∀ j, j≠e → z∈H j) (k : Fin 3) :
    μ.real (lens W H owner k) = μ.real (cell W H ∅)+
        ∑ e ∈ Finset.univ.filter (fun i => owner i=k), μ.real (cell W H {e}) := by
  classical
  let J := Finset.univ.filter (fun i => owner i=k)
  have hfin (v : Finset ι) : μ (cell W H v)≠⊤ := measure_ne_top_of_subset (fun _ h => h.1) hf
  have hme (v : Finset ι) := cell_measurable hW hH v
  have hd : PairwiseDisjoint (↑J) (fun e => cell W H {e}) := by
    intro i _ j _ hij
    apply cell_disjoint
    simpa using hij
  have hun := measureReal_biUnion_finset (μ:=μ) hd (fun e _ => hme {e}) (fun e _ => hfin {e})
  have hd' : Disjoint (cell W H ∅) (⋃ e∈J, cell W H {e}) := by
    refine Set.disjoint_left.mpr fun z h hz => ?_
    obtain ⟨e,hz⟩ := mem_iUnion.mp hz
    obtain ⟨_,hz⟩ := mem_iUnion.mp hz
    exact Set.disjoint_left.mp (cell_disjoint W H (show (∅:Finset ι)≠{e} by simp)) h hz
  have hm' : MeasurableSet (⋃ e∈J, cell W H {e}) := MeasurableSet.iUnion fun e =>
    MeasurableSet.iUnion fun _ => hme {e}
  have hf' : μ (⋃ e∈J, cell W H {e})≠⊤ := measure_ne_top_of_subset (by
    exact iUnion_subset fun e => iUnion_subset fun _ _ h => h.1) hf
  rw [lens_decomposition W H owner hsingle, measureReal_union hd' hm' (hfin ∅) hf', hun]

end ConvexTriple.Petal

namespace ConvexTriple.Petal
open MeasureTheory Set
open scoped Function

variable {α ι : Type*} [DecidableEq ι]

private theorem third_color (a b : Fin 3) (h : a≠b) :
    ∃ c : Fin 3, c≠a ∧ c≠b ∧ ∀ k, k≠c → k=a ∨ k=b := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

theorem double_cell_sole (W : Set α) (H : ι→Set α) (owner : ι→Fin 3) {i j : ι}
    (hc : owner i≠owner j) : cell W H {i,j} ⊆ ⋃ k, sole W H owner k := by
  intro z hz
  obtain ⟨k,hki,hkj,hk⟩ := third_color _ _ hc
  apply mem_iUnion.mpr
  refine ⟨k,⟨hz.1,?_⟩,?_⟩
  · intro e he
    by_contra hn
    have hmem := (hz.2 e).mpr hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hki he.symm
    · exact hkj he.symm
  · intro m hm hbad
    rcases hk m hm with hmi | hmj
    · exact (hz.2 i).mp (by simp) (hbad.2 i hmi.symm)
    · exact (hz.2 j).mp (by simp) (hbad.2 j hmj.symm)

theorem adjacent_masks_injective (σ : Equiv.Perm ι) (hcycle : ∀ i, σ (σ i)≠i) :
    Function.Injective (fun i => ({i,σ i} : Finset ι)) := by
  intro i j he
  change ({i,σ i} : Finset ι) = {j,σ j} at he
  by_contra hneq
  have hi : i ∈ ({j,σ j} : Finset ι) := by rw [←he]; simp
  have hsi : σ i ∈ ({j,σ j} : Finset ι) := by rw [←he]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hsi
  have hi' := hi.resolve_left hneq
  rcases hsi with h | h
  · exact hcycle j (hi' ▸ h)
  · exact hneq (σ.injective h)

theorem gap_area_bound [Fintype ι] [MeasurableSpace α] (μ : Measure α) (W : Set α)
    (H : ι→Set α) (owner : ι→Fin 3) (σ : Equiv.Perm ι) (G : ι→Set α)
    (hcolor : ∀ i,owner i≠owner (σ i)) (hcycle : ∀ i, σ (σ i)≠i)
    (hg : ∀ i, G i ⊆ cell W H {i,σ i}) (hm : ∀ i, NullMeasurableSet (G i) μ)
    (hf : μ W≠⊤) : (∑ i, μ.real (G i)) ≤ ∑ k, μ.real (sole W H owner k) := by
  classical
  have hdis : Pairwise (Disjoint on G) := by
    intro i j hij
    exact (cell_disjoint W H (fun h => hij (adjacent_masks_injective σ hcycle h))).mono
      (hg i) (hg j)
  have hv : μ.real (⋃ i, G i) = ∑ i, μ.real (G i) := by
    simpa using measureReal_biUnion_finset₀ (μ:=μ) (s:=Finset.univ) (f:=G)
      (fun i _ j _ hij => (hdis hij).aedisjoint) (fun i _ => hm i)
      (fun i _ => measure_ne_top_of_subset (fun z hz => (hg i hz).1) hf)
  have sub : (⋃ i,G i) ⊆ ⋃ k,sole W H owner k :=
    iUnion_subset fun i => (hg i).trans (double_cell_sole W H owner (hcolor i))
  have subW : (⋃ k,sole W H owner k) ⊆ W := iUnion_subset fun k _ h => h.1.1
  rw [←hv]
  exact (measureReal_mono sub (measure_ne_top_of_subset subW hf)).trans
    (measureReal_iUnion_fintype_le _)

end ConvexTriple.Petal

namespace ConvexTriple.Petal
open MeasureTheory Set

theorem weight_selection {ι : Type*} [Fintype ι] (owner : ι→Fin 3) (p : ι→ℝ)
    (m : Fin 3→ℝ) (h : ℝ) (hp : ∀ i, 0≤p i) (hm : ∀ k, 0 < m k) (hh : ∀ k, h ≤ m k)
    (hs : ∀ k, ∑ e ∈ Finset.univ.filter (fun i => owner i=k), p e = m k) :
    ∃ ρ : ι→ℝ, (∀ i,0≤ρ i) ∧ (∀ i,ρ i≤1) ∧ (∑ i, ρ i)=3 ∧ ∀ i, h*ρ i≤p i := by
  classical
  let ρ := fun i => p i/m (owner i)
  refine ⟨ρ,fun i => div_nonneg (hp i) (hm _).le,?_,?_,?_⟩
  · intro i
    apply (div_le_one (hm _)).mpr
    rw [←hs (owner i)]
    exact Finset.single_le_sum (fun j _ => hp j) (by simp : i∈Finset.univ.filter (fun j => owner j=owner i))
  · have hone (k : Fin 3) :
        (∑ i, if owner i=k then p i/m k else 0) = 1 := by
      rw [←Finset.sum_filter,←Finset.sum_div,hs,div_self (hm k).ne']
    calc
      (∑ i, ρ i) = ∑ i, ∑ k : Fin 3, if owner i=k then p i/m k else 0 := by simp [ρ]
      _ = ∑ k : Fin 3, ∑ i, if owner i=k then p i/m k else 0 := Finset.sum_comm
      _ = 3 := by simp [hone]
  · intro i
    have hmul := mul_le_mul_of_nonneg_right (hh (owner i)) (div_nonneg (hp i) (hm (owner i)).le)
    exact hmul.trans_eq (by field_simp [(hm (owner i)).ne'])

end ConvexTriple.Petal

end ConvexPetalCellsAssembly

section ConvexEarChordAssembly

namespace ConvexTriple
open Set

/-- In a corner chart, zero-height and zero-width ray maxima determine a supporting
chord for every point outside the outer quadrant. -/
theorem ear_chord_support {K : Set (ℝ×ℝ)} (hc : Convex ℝ K) {a b : ℝ}
    (ha : 0<a) (hb : 0<b) (hx : (a,0)∈K) (hy : (0,b)∈K)
    (hmaxx : ∀ x : ℝ, (x,0)∈K → x≤a) (hmaxy : ∀ y : ℝ, (0,y)∈K → y≤b)
    {x y : ℝ} (hz : (x,y)∈K) (hout : x≤0 ∨ y≤0) : b*x+a*y≤a*b := by
  rcases hout with hx0 | hy0
  · have hden : 0<a-x := by linarith
    have hsum : a/(a-x)+(-x)/(a-x)=1 := by field_simp; ring
    have hmem := hc hz hx (div_nonneg ha.le hden.le) (div_nonneg (neg_nonneg.mpr hx0) hden.le) hsum
    have hpt : (a/(a-x)) • (x,y) + ((-x)/(a-x)) • (a,0) = (0, a/(a-x)*y) := by
      ext <;> simp [Prod.smul_mk,smul_eq_mul]
      field_simp
      ring
    rw [hpt] at hmem
    have hm := hmaxy _ hmem
    rw [div_mul_eq_mul_div, div_le_iff₀ hden] at hm
    linarith
  · have hden : 0<b-y := by linarith
    have hsum : b/(b-y)+(-y)/(b-y)=1 := by field_simp; ring
    have hmem := hc hz hy (div_nonneg hb.le hden.le) (div_nonneg (neg_nonneg.mpr hy0) hden.le) hsum
    have hpt : (b/(b-y)) • (x,y) + ((-y)/(b-y)) • (0,b) = (b/(b-y)*x, 0) := by
      ext <;> simp [Prod.smul_mk,smul_eq_mul]
      field_simp
      ring
    rw [hpt] at hmem
    have hm := hmaxx _ hmem
    rw [div_mul_eq_mul_div, div_le_iff₀ hden] at hm
    linarith

end ConvexTriple

namespace ConvexTriple
open Set

theorem ear_affine_chord {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K : Set V} (hK : Convex ℝ K) (f g : V →ᵃ[ℝ] ℝ)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) {X Y Z : V} (hX : X∈K) (hY : Y∈K) (hZ : Z∈K)
    (hfx : f X=a) (hgx : g X=0) (hfy : f Y=0) (hgy : g Y=b)
    (hmaxx : ∀ p∈K, g p=0 → f p≤a) (hmaxy : ∀ p∈K, f p=0 → g p≤b)
    (hout : f Z≤0 ∨ g Z≤0) : b*f Z+a*g Z ≤ a*b := by
  let F := f.prod g
  have mem (z : V) (hz : z∈K) : (f z,g z) ∈ F '' K := ⟨z,hz,rfl⟩
  apply ear_chord_support (hK.affine_image F) ha hb
    (by simpa [hfx,hgx] using mem X hX) (by simpa [hfy,hgy] using mem Y hY)
    _ _ (mem Z hZ) hout
  · rintro x ⟨p,hp,he⟩
    change (f p,g p) = (x,0) at he
    calc
      x = f p := (congrArg Prod.fst he).symm
      _ ≤ a := hmaxx p hp (congrArg Prod.snd he)
  · rintro y ⟨p,hp,he⟩
    change (f p,g p) = (0,y) at he
    calc
      y = g p := (congrArg Prod.snd he).symm
      _ ≤ b := hmaxy p hp (congrArg Prod.fst he)

end ConvexTriple

end ConvexEarChordAssembly

section ConvexCornerRaysAssembly

namespace ConvexTriple.Petal
open Set MeasureTheory
variable {ι : Type*}

structure Rays (W : Set (ℝ×ℝ)) (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) where
  a : ℝ
  b : ℝ
  apos : 0<a
  bpos : 0<b
  ain : P i+a • side σ P (σ.symm i) ∈ cornerBody W σ P i
  bin : P i+b • (-side σ P i) ∈ cornerBody W σ P i
  amax : ∀ t : ℝ, P i+t • side σ P (σ.symm i) ∈ cornerBody W σ P i → t≤a
  bmax : ∀ t : ℝ, P i+t • (-side σ P i) ∈ cornerBody W σ P i → t≤b

theorem rays_exist [Finite ι] {W : Set (ℝ×ℝ)} (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ)
    (hW : IsCompact W) (hp : ∀ i,P i∈interior W)
    (hstrict : ∀ e j, j≠e → j≠σ e → 0<guard σ P e (P j))
    (hD : ∀ i,0<earInnerArea (side σ P (σ.symm i)) (side σ P i))
    (i : ι) : Nonempty (Rays W σ P i) := by
  have hc := envelope_compact (σ.symm i) i hW (half_closed σ P)
  have hi := corner_interior σ P hp hstrict i
  have ha : side σ P (σ.symm i)≠0 := by
    intro he; have hh := hD i; simp [he,earInnerArea,earDet] at hh
  have hb : -side σ P i≠0 := by
    intro he; have hh := hD i; simp [neg_eq_zero.mp he,earInnerArea,earDet] at hh
  obtain ⟨a,hap,haIn,ham⟩ := ray_maximum hc hi ha
  obtain ⟨b,hbp,hbIn,hbm⟩ := ray_maximum hc hi hb
  exact ⟨a,b,hap,hbp,haIn,hbIn,ham,hbm⟩

theorem gap_subset_mask [DecidableEq ι] {W : Set (ℝ×ℝ)} (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ)
    (hcv : Convex ℝ W) (i : ι) (w : Rays W σ P i)
    (hD : 0<earInnerArea (side σ P (σ.symm i)) (side σ P i))
    (hp : P i∈cornerBody W σ P i) :
    gapTriangle (P i) (side σ P (σ.symm i)) (side σ P i) w.a w.b ⊆
      cell W (half σ P) {σ.symm i,i} := by
  intro z hz
  have hi := gapTriangle_subset (envelope_convex (σ.symm i) i hcv (half_convex σ P))
    hp w.ain w.bin hz
  obtain ⟨hW,hother⟩ := mem_envelope.mp hi
  obtain ⟨h₁,h₂⟩ := gapTriangle_negative w.apos w.bpos hD hz
  refine ⟨hW,fun j => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h|h)
    · subst j
      change ¬0≤guard σ P (σ.symm i) z
      rw [guard_previous]
      exact not_le.mpr h₁
    · subst j
      change ¬0≤guard σ P i z
      rw [guard,edgeForm_apply]
      exact not_le.mpr h₂
  · intro hn
    by_contra! h
    exact hn (hother j h.1 h.2)

noncomputable def cornerPlace (p d e : ℝ×ℝ) : (ℝ×ℝ) →ᵃ[ℝ] ℝ×ℝ :=
  (AffineEquiv.constVAdd ℝ (ℝ×ℝ) p).toAffineMap.comp (earLinear d (-e)).toAffineMap

theorem cornerPlace_apply (p d e : ℝ×ℝ) (z : ℝ×ℝ) :
    cornerPlace p d e z = p+z.1 • d+z.2 • (-e) := by
  change p+earLinear d (-e) z = _
  ext <;> simp [earLinear_apply,smul_eq_mul] <;> ring

theorem corner_support {W : Set (ℝ×ℝ)} (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ)
    (hcv : Convex ℝ W) (i : ι) (w : Rays W σ P i) {x y : ℝ}
    (hz : cornerPlace (P i) (side σ P (σ.symm i)) (side σ P i) (x,y) ∈ cornerBody W σ P i)
    (hout : x≤0 ∨ y≤0) : w.b*x+w.a*y≤w.a*w.b := by
  let f := cornerPlace (P i) (side σ P (σ.symm i)) (side σ P i)
  let C := cornerBody W σ P i
  have hconv : Convex ℝ C := envelope_convex (σ.symm i) i hcv (half_convex σ P)
  apply ear_chord_support (hconv.affine_preimage f) w.apos w.bpos _ _ _ _ hz hout
  · change f (w.a,0)∈C
    simpa [f,cornerPlace_apply] using w.ain
  · change f (0,w.b)∈C
    simpa [f,cornerPlace_apply] using w.bin
  · intro t ht
    apply w.amax
    simpa [f,cornerPlace_apply] using (show f (t,0)∈C from ht)
  · intro t ht
    apply w.bmax
    simpa [f,cornerPlace_apply] using (show f (0,t)∈C from ht)

end ConvexTriple.Petal

namespace ConvexTriple.Petal
open Set
variable {ι : Type*}

theorem cornerPlace_inverse (p d e q : ℝ×ℝ) (hD : 0<earInnerArea d e) :
    cornerPlace p d e (-earDet e (q-p)/(2*earInnerArea d e),
      -earDet d (q-p)/(2*earInnerArea d e)) = q := by
  have hh := edgeChart_inverse p d e q hD
  apply Eq.trans _ hh
  rw [cornerPlace_apply]
  simp only [edgeCoordinates,edgeChart,earLinear_apply]
  generalize HD : earInnerArea d e = D at hD ⊢
  ext <;> simp [earDet,smul_eq_mul] <;> field_simp [hD.ne'] <;> ring

theorem corner_guard_bound {W : Set (ℝ×ℝ)} (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ)
    (hcv : Convex ℝ W) (i : ι) (w : Rays W σ P i) {q : ℝ×ℝ}
    (hD : 0<earInnerArea (side σ P (σ.symm i)) (side σ P i))
    (hz : q∈cornerBody W σ P i) (ho : 0≤guard σ P i q ∨ 0≤guard σ P (σ.symm i) q) :
    w.b*(-guard σ P i q)+w.a*(-guard σ P (σ.symm i) q) ≤
        2*earInnerArea (side σ P (σ.symm i)) (side σ P i)*w.a*w.b := by
  let D := earInnerArea (side σ P (σ.symm i)) (side σ P i)
  have hDp : 0<D := hD
  have hd : 0<2*D := by positivity
  have hinv : cornerPlace (P i) (side σ P (σ.symm i)) (side σ P i)
      (-guard σ P i q/(2*D),-guard σ P (σ.symm i) q/(2*D)) = q := by
    rw [guard_previous,guard,edgeForm_apply]
    exact cornerPlace_inverse _ _ _ _ hD
  have hm := corner_support σ P hcv i w (show cornerPlace (P i) (side σ P (σ.symm i)) (side σ P i)
    (-guard σ P i q/(2*D),-guard σ P (σ.symm i) q/(2*D)) ∈ _ by rw [hinv]; exact hz) (ho.imp
    (fun hh => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) hd.le)
    (fun hh => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) hd.le))
  change _ ≤ 2*D*w.a*w.b
  field_simp [hd.ne'] at hm
  linarith

end ConvexTriple.Petal

end ConvexCornerRaysAssembly

section ConvexEarTentAssembly

namespace ConvexTriple
open MeasureTheory Set

/-- First coordinate is outward depth, second coordinate is parallel to the base. -/
def earTent (a b m n : ℝ) : Set (ℝ×ℝ) :=
  {z | 0<z.1 ∧ a+m*z.1<z.2 ∧ z.2<b+n*z.1}

theorem earTent_open (a b m n : ℝ) : IsOpen (earTent a b m n) := by
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop)))

theorem earTent_convex (a b m n : ℝ) : Convex ℝ (earTent a b m n) := by
  let X := LinearMap.fst ℝ ℝ ℝ
  let Y := LinearMap.snd ℝ ℝ ℝ
  have he : earTent a b m n = {z | 0 < X z} ∩
      ({z | a < (Y-m • X) z} ∩ {z | (Y-n • X) z < b}) := by
    ext z
    change (0 < z.1 ∧ a+m*z.1<z.2 ∧ z.2<b+n*z.1) ↔
      (0 < z.1 ∧ a < z.2-m*z.1 ∧ z.2-n*z.1 < b)
    constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₁, by linarith, by linarith⟩
  rw [he]
  exact (convex_halfSpace_gt X.isLinear 0).inter
    ((convex_halfSpace_gt (Y-m • X).isLinear a).inter (convex_halfSpace_lt (Y-n • X).isLinear b))

theorem volume_earTent {a b m n : ℝ} (hab : a < b) (hmn : n < m) :
    volume (earTent a b m n) = ENNReal.ofReal ((b-a)^2/(2*(m-n))) := by
  let H := (b-a)/(m-n)
  have hh : 0 < H := div_pos (sub_pos.mpr hab) (sub_pos.mpr hmn)
  have he : earTent a b m n = regionBetween (fun y => a+m*y) (fun y => b+n*y) (Ioo 0 H) := by
    ext z
    change (0<z.1 ∧ a+m*z.1<z.2 ∧ z.2<b+n*z.1) ↔
      ((0<z.1 ∧ z.1<H) ∧ a+m*z.1<z.2 ∧ z.2<b+n*z.1)
    constructor
    · rintro ⟨h0,hl,hr⟩
      exact ⟨⟨h0,(lt_div_iff₀ (sub_pos.mpr hmn)).mpr (by linarith)⟩,hl,hr⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [he, Measure.volume_eq_prod]
  have cf : Continuous (fun y : ℝ => a+m*y) := by fun_prop
  have cg : Continuous (fun y : ℝ => b+n*y) := by fun_prop
  rw [volume_regionBetween_eq_integral ((cf.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    ((cg.integrableOn_Icc).mono_set Ioo_subset_Icc_self) measurableSet_Ioo (fun y hy => by
      have hh' := (lt_div_iff₀ (sub_pos.mpr hmn)).mp hy.2
      linarith)]
  congr 1
  change (∫ y in Ioo 0 H, (b+n*y)-(a+m*y)) = _
  rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (cf.intervalIntegrable _ _),
    intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id]
    <;> try exact Continuous.intervalIntegrable (by fun_prop : Continuous _) _ _
  simp only [sub_zero, smul_eq_mul, zero_pow (by decide : 2≠0)]
  dsimp [H]
  field_simp [sub_ne_zero.mpr hmn.ne']
  ring

theorem ear_local_measure {a b m n : ℝ} {E G₁ G₂ : Set (ℝ×ℝ)}
    (hab : a < b) (hmn : n < m) (he : E ⊆ closure (earTent a b m n))
    (h₁ : G₁ ⊆ closure (earTent a b m n)) (h₂ : G₂ ⊆ closure (earTent a b m n))
    (hm₁ : MeasurableSet G₁) (hm₂ : MeasurableSet G₂)
    (dg : Disjoint G₁ G₂) (d₁ : Disjoint E G₁) (d₂ : Disjoint E G₂) :
    2*(volume.real E + volume.real G₁ + volume.real G₂)*(m-n) ≤ (b-a)^2 := by
  let D := closure (earTent a b m n)
  have hD : volume D = ENNReal.ofReal ((b-a)^2/(2*(m-n))) :=
    (measure_closure_of_null_frontier ((earTent_convex a b m n).addHaar_frontier volume)).trans (volume_earTent hab hmn)
  have hf : volume D ≠ ⊤ := by rw [hD]; finiteness
  have hg : G₁ ∪ G₂ ⊆ D := union_subset h₁ h₂
  have hEs : E ⊆ D \ (G₁ ∪ G₂) := fun z hz => ⟨he hz, fun h =>
    h.elim (fun hi => Set.disjoint_left.mp d₁ hz hi) (fun hi => Set.disjoint_left.mp d₂ hz hi)⟩
  have hdif := measureReal_mono hEs (measure_ne_top_of_subset sdiff_subset hf)
  rw [measureReal_sdiff hg (hm₁.union hm₂) hf] at hdif
  rw [measureReal_union dg hm₂ (measure_ne_top_of_subset h₁ hf) (measure_ne_top_of_subset h₂ hf)] at hdif
  have hd : volume.real D = (b-a)^2/(2*(m-n)) := by
    rw [measureReal_def,hD,ENNReal.toReal_ofReal (by positivity)]
  rw [hd] at hdif
  have v : volume.real E + volume.real G₁ + volume.real G₂ ≤ (b-a)^2/(2*(m-n)) := by linarith
  have z := (le_div_iff₀ (show 0<2*(m-n) by linarith)).mp v
  linarith

end ConvexTriple

namespace ConvexTriple
open MeasureTheory Set

private theorem ear_linear_nonneg {Y z c m : ℝ} (hz : 0≤z) (hz' : z≤Y)
    (hc : 0≤c) (he : 0≤c+m*Y) : 0≤c+m*z := by
  rcases le_total 0 m with hm | hm
  · exact add_nonneg hc (mul_nonneg hm hz)
  · nlinarith only [he, mul_nonpos_of_nonpos_of_nonneg hm (sub_nonneg.mpr hz')]

/-- The finite triangle outside a side contains its petal and two disjoint corner
triangles. Coordinates have unit base length. -/
theorem ear_two_corner_areas {E : Set (ℝ×ℝ)} {s u r v ω : ℝ}
    (hs : 0<s) (hu : 0<u) (hr : 0<r) (hv : 0<v)
    (he : E ⊆ closure (earTent (-s) (1+u) (s/r) (ω-u/v)))
    (hstrip : ∀ z∈E, 0≤z.2 ∧ z.2≤1+ω*z.1)
    (hleft : 0≤1+u+(ω-u/v)*r) (hright : -s+(s/r)*v≤1+ω*v)
    (hbase : 0≤1+ω*r) :
    (s/r+u/v-ω)*(2*volume.real E+s*r+u*v) ≤ (1+s+u)^2 := by
  let L := earTent (-s) 0 (s/r) 0
  let R := earTent 1 (1+u) ω (ω-u/v)
  have hsr : 0<s/r := by positivity
  have huv : 0<u/v := by positivity
  have hrr : s/r*r=s := by field_simp
  have hvv : u/v*v=u := by field_simp
  have ltip {z : ℝ×ℝ} (h : z∈L) : z.1<r := by
    rcases h with ⟨_,hl,ht⟩
    apply (mul_lt_mul_iff_right₀ hsr).mp
    rw [hrr]
    linarith
  have rtip {z : ℝ×ℝ} (h : z∈R) : z.1<v := by
    rcases h with ⟨_,hl,ht⟩
    apply (mul_lt_mul_iff_right₀ huv).mp
    rw [hvv]
    linarith
  have LF : 2*volume.real L = s*r := by
    rw [measureReal_def,volume_earTent (by linarith : -s<0) hsr, ENNReal.toReal_ofReal (by positivity)]
    simp only [sub_zero,zero_sub,neg_neg]
    field_simp
  have RF : 2*volume.real R = u*v := by
    have heq : ω-(ω-u/v) = u/v := by ring
    rw [measureReal_def,volume_earTent (by linarith : 1<1+u) (by linarith : ω-u/v<ω),
      heq, ENNReal.toReal_ofReal (by positivity)]
    field_simp
    ring
  rcases le_or_gt (s/r+u/v-ω) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans (sq_nonneg _)
  have lsub : L ⊆ earTent (-s) (1+u) (s/r) (ω-u/v) := by
    rintro z h
    have hy := ltip h
    rcases h with ⟨h0,h1,h2⟩
    have h3 := ear_linear_nonneg h0.le hy.le (show 0≤1+u by linarith) hleft
    exact ⟨h0,h1,by linarith⟩
  have rsub : R ⊆ earTent (-s) (1+u) (s/r) (ω-u/v) := by
    rintro z h
    have hy := rtip h
    rcases h with ⟨h0,h1,h2⟩
    have h3 := ear_linear_nonneg h0.le hy.le (show 0≤1+s by linarith)
      (show 0≤1+s+(ω-s/r)*v by linarith)
    exact ⟨h0,by linarith,h2⟩
  have dg : Disjoint L R := Set.disjoint_left.mpr fun z hl hr' => by
    have hy := ltip hl
    have h0 := ear_linear_nonneg hl.1.le hy.le (by norm_num : (0:ℝ)≤1) hbase
    have h1 := hl.2.2
    have h2 := hr'.2.1
    linarith
  have d₁ : Disjoint E L := Set.disjoint_left.mpr fun z h hf => by
    have := (hstrip z h).1
    have hh := hf.2.2
    linarith
  have d₂ : Disjoint E R := Set.disjoint_left.mpr fun z h hf => by
    exact not_lt_of_ge (hstrip z h).2 hf.2.1
  have hx := ear_local_measure (by linarith : -s<1+u) (by linarith : ω-u/v<s/r) he
    (lsub.trans subset_closure) (rsub.trans subset_closure)
    (earTent_open _ _ _ _).measurableSet (earTent_open _ _ _ _).measurableSet dg d₁ d₂
  have hident : 2*(volume.real E+volume.real L+volume.real R) =
      2*volume.real E+s*r+u*v := by linarith
  rw [hident] at hx
  linarith

end ConvexTriple

namespace ConvexTriple
open Set MeasureTheory

theorem mem_closure_earTent {a b m n : ℝ} (hab : a < b) (hmn : n < m) {z : ℝ×ℝ}
    (hz : 0≤z.1 ∧ a+m*z.1≤z.2 ∧ z.2≤b+n*z.1) : z ∈ closure (earTent a b m n) := by
  let Y := (b-a)/(2*(m-n))
  have hY : 0<Y := by dsimp [Y]; positivity
  have he : Y*(m-n)=(b-a)/2 := by dsimp [Y]; field_simp [sub_ne_zero.mpr hmn.ne']
  let center : ℝ×ℝ := (Y, (a+m*Y + (b+n*Y))/2)
  have hc : center∈earTent a b m n := by
    change 0<Y ∧ a+m*Y < (a+m*Y+(b+n*Y))/2 ∧ (a+m*Y+(b+n*Y))/2<b+n*Y
    exact ⟨hY,by nlinarith [he],by nlinarith [he]⟩
  apply closure_mono (s:=openSegment ℝ z center) _ (segment_subset_closure_openSegment
    (left_mem_segment ℝ z center))
  rintro w ⟨s,t,hs,ht,hst,rfl⟩
  change 0<s*z.1+t*center.1 ∧
    a+m*(s*z.1+t*center.1)<s*z.2+t*center.2 ∧
    s*z.2+t*center.2<b+n*(s*z.1+t*center.1)
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg hs.le hz.1) (mul_pos ht hc.1), ?_, ?_⟩
  · have h := add_pos_of_nonneg_of_pos (mul_nonneg hs.le (sub_nonneg.mpr hz.2.1))
      (mul_pos ht (sub_pos.mpr hc.2.1))
    linear_combination h - a * hst
  · have h := add_pos_of_nonneg_of_pos (mul_nonneg hs.le (sub_nonneg.mpr hz.2.2))
      (mul_pos ht (sub_pos.mpr hc.2.2))
    linear_combination h + b * hst

theorem ear_two_corner_closed {E : Set (ℝ×ℝ)} {s u r v ω : ℝ}
    (hs : 0<s) (hu : 0<u) (hr : 0<r) (hv : 0<v)
    (he : ∀ z∈E, 0≤z.1 ∧ -s+(s/r)*z.1≤z.2 ∧ z.2≤1+u+(ω-u/v)*z.1)
    (hstrip : ∀ z∈E, 0≤z.2 ∧ z.2≤1+ω*z.1)
    (hleft : 0≤1+u+(ω-u/v)*r) (hright : -s+(s/r)*v≤1+ω*v)
    (hbase : 0≤1+ω*r) :
    (s/r+u/v-ω)*(2*volume.real E+s*r+u*v) ≤ (1+s+u)^2 := by
  rcases le_or_gt (s/r+u/v-ω) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans (sq_nonneg _)
  · exact ear_two_corner_areas hs hu hr hv
      (fun z hz => mem_closure_earTent (by linarith) (by linarith) (he z hz))
      hstrip hleft hright hbase

end ConvexTriple

end ConvexEarTentAssembly

section ConvexPetalLocalAssembly

namespace ConvexTriple.Petal
open Set MeasureTheory
variable {ι : Type*}

noncomputable def innerArea (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) :=
  earInnerArea (side σ P (σ.symm i)) (side σ P i)

noncomputable def slopeAt (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) :=
  earWidthSlope (side σ P (σ.symm i)) (side σ P i) (side σ P (σ i))

noncomputable def chartAt (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) :=
  edgeChart (P i) (side σ P (σ.symm i)) (side σ P i)

theorem chart_guards (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (hD : ∀ i, 0 < innerArea σ P i)
    (i : ι) (z : ℝ×ℝ) :
    guard σ P (σ.symm i) (chartAt σ P i z) = 2*innerArea σ P i*z.2 ∧
    guard σ P i (chartAt σ P i z) = -2*z.1 ∧
    guard σ P (σ i) (chartAt σ P i z) = 2*innerArea σ P (σ i)*(1+slopeAt σ P i*z.1-z.2) := by
  have hd := hD i
  have he : 0<earInnerArea (side σ P i) (side σ P (σ i)) := by simpa [innerArea] using hD (σ i)
  obtain ⟨h₁,h₂,h₃⟩ := edgeChart_halfplanes (P i) _ _ _ z hd he
  have hp : P i+side σ P i=P (σ i) := by dsimp [side]; abel
  rw [hp] at h₃
  exact ⟨by rw [guard_previous]; exact h₁, by rw [guard,edgeForm_apply]; exact h₂,
    by simpa [guard,edgeForm_apply,chartAt,slopeAt,innerArea] using h₃⟩

def earSet (W : Set (ℝ×ℝ)) (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) : Set (ℝ×ℝ) :=
  cell W (half σ P) {i}

theorem earSet_body {W : Set (ℝ×ℝ)} (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) {z : ℝ×ℝ}
    (hz : z∈earSet W σ P i) :
    z∈cornerBody W σ P i ∧ z∈cornerBody W σ P (σ i) ∧ guard σ P i z<0 ∧
      ∀ j, j≠i → 0≤guard σ P j z := by
  have hit : z∉half σ P i := (hz.2 i).mp (by simp)
  have hother (j : ι) (hj : j≠i) : z∈half σ P j := by
    by_contra hn
    exact hj (Finset.mem_singleton.mp ((hz.2 j).mpr hn))
  refine ⟨mem_envelope.mpr ⟨hz.1,fun k _ hk => hother k hk⟩,
    mem_envelope.mpr ⟨hz.1,fun k hk _ => hother k (by simpa using hk)⟩,lt_of_not_ge hit,hother⟩

theorem earFace_bounds {W : Set (ℝ×ℝ)} (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ)
    (hcv : Convex ℝ W) (hD : ∀ i,0 < innerArea σ P i) (hfix : ∀ i,σ i≠i)
    (i : ι) (l : Rays W σ P i) (r : Rays W σ P (σ i)) {z : ℝ×ℝ}
    (hz : chartAt σ P i z ∈ earSet W σ P i) :
    (0≤z.1 ∧ -l.b+(l.b/(innerArea σ P i*l.a))*z.1≤z.2 ∧
      z.2≤1+r.a+(slopeAt σ P i-r.a/(innerArea σ P (σ i)*r.b))*z.1) ∧
      0≤z.2 ∧ z.2≤1+slopeAt σ P i*z.1 := by
  obtain ⟨hL,hR,hi,hgood⟩ := earSet_body σ P i hz
  obtain ⟨old,cur,new⟩ := chart_guards σ P hD i z
  have hprev : σ.symm i≠i := by
    intro hh
    apply hfix i
    exact (congrArg σ hh).symm.trans (σ.apply_symm_apply i)
  have hl := corner_guard_bound σ P hcv i l (hD i) hL (Or.inr (hgood _ hprev))
  have hr := corner_guard_bound σ P hcv (σ i) r (hD (σ i)) hR (Or.inl (hgood _ (hfix i)))
  rw [σ.symm_apply_apply] at hr
  rw [cur,old] at hl
  rw [new,cur] at hr
  have hdi := hD i
  have hdj := hD (σ i)
  change _ ≤ 2*innerArea σ P i*l.a*l.b at hl
  rw [show earInnerArea (side σ P i) (side σ P (σ i)) = innerArea σ P (σ i) by simp [innerArea]] at hr
  have hdenL : 0 < innerArea σ P i*l.a := mul_pos hdi l.apos
  have hdenR : 0 < innerArea σ P (σ i)*r.b := mul_pos hdj r.bpos
  have hpos : 0≤z.2 := nonneg_of_mul_nonneg_right (old ▸ hgood _ hprev) (by positivity)
  have hright := nonneg_of_mul_nonneg_right (new ▸ hgood _ (hfix i)) (show 0<2*innerArea σ P (σ i) by positivity)
  refine ⟨⟨by linarith only [hi,cur],?_,?_⟩,hpos,by linarith⟩
  · rw [div_mul_eq_mul_div]
    linarith only [(div_le_iff₀ hdenL).2 (show l.b*z.1≤(z.2+l.b)*(innerArea σ P i*l.a) by
      linarith only [hl])]
  · rw [sub_mul,div_mul_eq_mul_div]
    linarith only [(div_le_iff₀ hdenR).2 (show r.a*z.1≤
      (1+r.a+slopeAt σ P i*z.1-z.2)*(innerArea σ P (σ i)*r.b) by linarith only [hr])]

theorem ray_into_ear {W : Set (ℝ×ℝ)} (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ)
    (hD : ∀ i,0 < innerArea σ P i) (i : ι)
    (l : Rays W σ P i) (r : Rays W σ P (σ i)) :
    chartAt σ P i (innerArea σ P i*l.a,0) ∈ earSet W σ P i ∧
    chartAt σ P i (innerArea σ P (σ i)*r.b,1+slopeAt σ P i*(innerArea σ P (σ i)*r.b))
      ∈ earSet W σ P i := by
  set A := innerArea σ P i
  set B := innerArea σ P (σ i)
  have hA : 0<A := hD _
  have hB : 0<B := hD _
  have h₁ : chartAt σ P i (A*l.a,0) = P i+l.a • side σ P (σ.symm i) := by
    have hn : earInnerArea (side σ P (σ.symm i)) (side σ P i) ≠ 0 := hA.ne'
    ext <;> simp [A,innerArea,chartAt,edgeChart,earLinear_apply,smul_eq_mul] <;>
      field_simp [hn]
  have h₂ : chartAt σ P i (B*r.b,1+slopeAt σ P i*(B*r.b)) =
      P (σ i)+r.b • (-side σ P (σ i)) := by
    have hn : chartAt σ P i (-B,1-slopeAt σ P i*B) = P (σ i)+side σ P (σ i) := by
      have h := (edgeChart_normalization (P i) (side σ P (σ.symm i))
        (side σ P i) (side σ P (σ i)) (hD i)
        (by simpa [innerArea] using hD (σ i))).2.2.2
      have hp : P i+side σ P i=P (σ i) := by dsimp [side]; abel
      simpa [B,innerArea,chartAt,slopeAt,hp] using h
    have hzero : chartAt σ P i (0,1) = P (σ i) := by
      ext <;> simp [chartAt,edgeChart,earLinear_apply,side]
    calc
      _ = (1+r.b) • chartAt σ P i (0,1) - r.b • chartAt σ P i (-B,1-slopeAt σ P i*B) := by
        ext <;> simp [chartAt,edgeChart,earLinear_apply,smul_eq_mul] <;> ring
      _ = _ := by rw [hzero,hn]; module
  constructor
  · let z : ℝ×ℝ := (A*l.a,0)
    have hh := l.ain
    rw [←h₁] at hh
    obtain ⟨hw,hother⟩ := mem_envelope.mp hh
    obtain ⟨hp,hi,_⟩ := chart_guards σ P hD i z
    refine ⟨hw,fun j => ?_⟩
    by_cases hji : j=i
    · subst j
      simp only [Finset.mem_singleton,eq_self,true_iff]
      change ¬0≤guard σ P i _
      rw [hi]; dsimp [z]; nlinarith [mul_pos hA l.apos]
    · simp only [Finset.mem_singleton,hji,false_iff,not_not]
      by_cases hprev : j=σ.symm i
      · subst j
        change 0≤guard σ P (σ.symm i) _
        rw [hp]; simp [z]
      · exact hother j hprev hji
  · let z : ℝ×ℝ := (B*r.b,1+slopeAt σ P i*(B*r.b))
    have hh := r.bin
    rw [←h₂] at hh
    obtain ⟨hw,hother⟩ := mem_envelope.mp hh
    obtain ⟨_,hi,hn⟩ := chart_guards σ P hD i z
    refine ⟨hw,fun j => ?_⟩
    by_cases hji : j=i
    · subst j
      simp only [Finset.mem_singleton,eq_self,true_iff]
      change ¬0≤guard σ P i _
      rw [hi]; dsimp [z]; nlinarith [mul_pos hB r.bpos]
    · simp only [Finset.mem_singleton,hji,false_iff,not_not]
      by_cases hnext : j=σ i
      · subst j
        change 0≤guard σ P (σ i) _
        rw [hn]; simp [z]
      · exact hother j (by simpa using hji) hnext

theorem chart_measure (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (i : ι) (hd : 0 < innerArea σ P i)
    (S : Set (ℝ×ℝ)) : volume.real S = 2*volume.real (chartAt σ P i ⁻¹' S) := by
  have hsur : Function.Surjective (chartAt σ P i) := fun z =>
    ⟨edgeCoordinates (P i) _ _ z, edgeChart_inverse (P i) _ _ z hd⟩
  have him := Set.image_preimage_eq S hsur
  have hv := volume_edgeChart (P i) _ _ (chartAt σ P i ⁻¹' S) hd
  change volume (chartAt σ P i '' (chartAt σ P i ⁻¹' S)) = _ at hv
  rw [him] at hv
  simp [measureReal_def,hv,ENNReal.toReal_mul]

theorem local_area {W : Set (ℝ×ℝ)} (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ)
    (hcv : Convex ℝ W) (hD : ∀ i,0 < innerArea σ P i) (hfix : ∀ i,σ i≠i)
    (i : ι) (l : Rays W σ P i) (r : Rays W σ P (σ i)) :
    (l.b/(innerArea σ P i*l.a)+r.a/(innerArea σ P (σ i)*r.b)-slopeAt σ P i)*
    (volume.real (earSet W σ P i)+l.b*(innerArea σ P i*l.a)+r.a*(innerArea σ P (σ i)*r.b))
      ≤ (1+l.b+r.a)^2 := by
  obtain ⟨hl,hr⟩ := ray_into_ear σ P hD i l r
  have box := fun {z : ℝ×ℝ} (hz : chartAt σ P i z∈earSet W σ P i) =>
    earFace_bounds σ P hcv hD hfix i l r hz
  rw [chart_measure σ P i (hD i)]
  exact ear_two_corner_closed l.bpos r.apos (mul_pos (hD _) l.apos) (mul_pos (hD _) r.bpos)
    (fun _ hz => (box hz).1) (fun _ hz => (box hz).2)
    (box hl).1.2.2 (box hr).1.2.1 (box hl).2.2

end ConvexTriple.Petal

end ConvexPetalLocalAssembly

section ConvexFacetBridgeAssembly

namespace ConvexTriple.OrderedPolar
open ConvexFacet Real MeasureTheory
open scoped BigOperators
variable {n : ℕ} (D : OrderedPolar n)

theorem tangent_side i : ConvexFacet.side next D.start i = D.len i • direction (D.angle i+π/2) := by
  rw [D.side_vector]
  ext <;> simp [direction,cos_add,sin_add]

theorem double_area : area2 next D.start = 2*volume.real D.body := by
  have ht i : det2 (D.start i) (D.start (next i))=D.height i*D.len i := by
    rw [D.start_next]
    change det2 (D.vertex (next.symm i)) (D.vertex i)=_
    rw [←D.previous_frame]
    dsimp only [det2,vertex,len,fanLength]
    have h := frame_det (D.angle i) (D.height i)
      (leftTangent (D.gap (next.symm i)) (D.height (next.symm i)) (D.height i))
      (rightTangent (D.gap i) (D.height i) (D.height (next i)))
    linarith only [h]
  rw [D.volume_eq,area2]
  simp only [ht]
  have ha := fan_area_by_support next D.gap D.height
  change (∑ i,D.height i*D.len i)/2=_ at ha
  linarith

theorem guard_value i z : Petal.guard next D.start i z=ConvexFacet.sideValue next D.start i z := by
  rw [Petal.guard,Petal.edgeForm_apply]
  rfl

theorem guard_inside e j : 0≤Petal.guard next D.start e (D.start j) := by
  rw [D.guard_value]
  exact sideValue_nonnegative next D.start D.strict_sides e j

theorem guard_strict e j (hi : j≠e) (hn : j≠next e) : 0<Petal.guard next D.start e (D.start j) := by
  rw [D.guard_value]
  exact D.strict_sides e j hi hn

theorem inner_turn (i : Fin (n+1)) : Petal.innerArea next D.start (next i)=turn2 next D.start i/2 := by
  simp only [Petal.innerArea,Equiv.symm_apply_apply]
  rfl

theorem ear_pos i : 0<Petal.innerArea next D.start i := by
  let j := next.symm i
  have hj : next j=i := Equiv.apply_symm_apply _ _
  have ht : turn2 next D.start j=ConvexFacet.sideValue next D.start j (D.start (next (next j))) := by
    simp [turn2,ConvexFacet.sideValue,ConvexFacet.side,det2]; ring
  have h1 := (D.step_ne j).2
  have h2 := (D.step_ne (next j)).1
  rw [←hj,D.inner_turn,ht]
  exact half_pos (D.strict_sides j (next (next j)) h1 h2)

theorem coefD_eq i : coefD next D.start i=volume.real D.body/Petal.innerArea next D.start (next i) := by
  rw [coefD,D.double_area,D.inner_turn]
  ring

theorem coefW_eq i : coefW next D.start i=volume.real D.body*Petal.slopeAt next D.start i := by
  let j := next.symm i
  have hj : next j=i := Equiv.apply_symm_apply _ _
  have hprev := D.inner_turn j
  rw [hj] at hprev
  have hh := D.inner_turn i
  rw [coefW,D.double_area,Petal.slopeAt,earWidthSlope]
  change _=_*(-det2 (ConvexFacet.side next D.start j) (ConvexFacet.side next D.start (next i))/
      (2*Petal.innerArea next D.start i * earInnerArea (Petal.side next D.start i) (Petal.side next D.start (next i))))
  have hnext : earInnerArea (Petal.side next D.start i) (Petal.side next D.start (next i)) =
      turn2 next D.start i/2 := rfl
  rw [hprev,hnext]
  change -(2*volume.real D.body)*_/(turn2 next D.start j*turn2 next D.start i)=_
  ring

theorem score_eq (ρ : Fin (n+1)→ℝ) :
    volume.real D.body*(∑ i,(2*ρ i*ρ (next i)/Petal.innerArea next D.start (next i)
      -ρ i^2*Petal.slopeAt next D.start i))=pairQ next D.start ρ := by
  unfold pairQ
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.coefD_eq,D.coefW_eq]
  ring

end ConvexTriple.OrderedPolar

end ConvexFacetBridgeAssembly

section FacetSignsAssembly

open scoped BigOperators Matrix
open Unitary
noncomputable section
namespace ConvexFacet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma real_spectral (A : Matrix ι ι ℝ) (h : A.IsHermitian) (i j : ι) :
    A i j=∑ k, (h.eigenvectorUnitary : Matrix ι ι ℝ) i k*h.eigenvalues k*
      (h.eigenvectorUnitary : Matrix ι ι ℝ) j k := by
  have hh := congrArg (fun B : Matrix ι ι ℝ => B i j) h.spectral_theorem
  change A i j = _ at hh
  rw [conjStarAlgAut_apply,Matrix.mul_apply] at hh
  simpa only [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply,
    RCLike.ofReal_real_eq_id,id_eq,star_trivial] using hh

private lemma eig_with_both_signs (A : Matrix ι ι ℝ) (sym : A.IsHermitian)
    (hp : ∃ i, 0<A i i) (hn : ¬A.PosSemidef) :
    ∃ p n, 0<sym.eigenvalues p ∧ sym.eigenvalues n<0 := by
  obtain ⟨i,hi⟩ := hp
  have ep : ∃ p, 0<sym.eigenvalues p := by
    by_contra! h
    have hf := real_spectral A sym i i
    have le : (∑ k, (sym.eigenvectorUnitary : Matrix ι ι ℝ) i k*sym.eigenvalues k*
      (sym.eigenvectorUnitary : Matrix ι ι ℝ) i k) ≤ 0 := by
      apply Finset.sum_nonpos
      intro k _
      have hn := mul_nonpos_of_nonpos_of_nonneg (h k)
        (sq_nonneg ((sym.eigenvectorUnitary : Matrix ι ι ℝ) i k))
      linarith
    linarith
  have en : ∃ n, sym.eigenvalues n<0 := by
    by_contra! h
    exact hn (sym.posSemidef_iff_eigenvalues_nonneg.mpr h)
  obtain ⟨p,hp'⟩ := ep
  obtain ⟨n,hn'⟩ := en
  exact ⟨p,n,hp',hn'⟩

lemma rank_one_positive (A : Matrix ι ι ℝ) (sym : A.IsHermitian) (rk : A.rank≤1)
    (hp : ∃ i, 0<A i i) : A.PosSemidef := by
  classical
  by_contra h
  obtain ⟨p,n,hp',hn'⟩ := eig_with_both_signs A sym hp h
  let s : Finset ι := Finset.univ.filter (fun i => sym.eigenvalues i≠0)
  have hcard : s.card≤1 := by
    rw [sym.rank_eq_card_non_zero_eigs] at rk
    simpa [s,Fintype.card_subtype] using rk
  have eq := Finset.card_le_one.mp hcard p (by simp [s,hp'.ne']) n (by simp [s,hn'.ne])
  subst n
  linarith

lemma rank_two_odd_positive (A : Matrix (Fin 5) (Fin 5) ℝ) (sym : A.IsHermitian) (rk : A.rank≤2)
    (hp : ∀i, 0<A i i) (adj : ∀i, A i (i+1)<0) : A.PosSemidef := by
  classical
  by_contra h
  obtain ⟨p,n,hp',hn'⟩ := eig_with_both_signs A sym ⟨0,hp 0⟩ h
  have pn : p≠n := by intro e; subst n; linarith
  let s : Finset (Fin 5) := Finset.univ.filter (fun i => sym.eigenvalues i≠0)
  have hcard : s.card≤2 := by
    rw [sym.rank_eq_card_non_zero_eigs] at rk
    simpa [s,Fintype.card_subtype] using rk
  have ss : ({p,n} : Finset (Fin 5))⊆s := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|k
    · simp [s,hp'.ne']
    · have e := Finset.mem_singleton.mp k
      subst j
      simp [s,hn'.ne]
  have eq : ({p,n} : Finset (Fin 5))=s := Finset.eq_of_subset_of_card_le ss (by simpa [pn] using hcard)
  let U := (sym.eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℝ)
  let ev := sym.eigenvalues
  let x (i : Fin 5) := Real.sqrt (ev p)*U i p
  let y (i : Fin 5) := Real.sqrt (-ev n)*U i n
  have lor (i j : Fin 5) : A i j=x i*x j-y i*y j := by
    have sr := real_spectral A sym i j
    change A i j=∑ k, U i k*ev k*U j k at sr
    have cut : A i j=∑ k ∈ s, U i k*ev k*U j k := by
      rw [sr, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : ev k=0 <;> simp [ev] at hk ⊢ <;> simp [hk]
    rw [← eq,Finset.sum_insert (Finset.notMem_singleton.mpr pn),Finset.sum_singleton] at cut
    rw [cut]
    dsimp only [x,y]
    have hn'': 0 ≤ -ev n := (neg_nonneg.mpr hn'.le)
    calc U i p*ev p*U j p+U i n*ev n*U j n =
          U i p*(Real.sqrt (ev p))^2*U j p-U i n*(Real.sqrt (-ev n))^2*U j n := by
            rw [Real.sq_sqrt hp'.le,Real.sq_sqrt hn'']; ring
         _ = _ := by ring
  have timelike (i : Fin 5) : (y i)^2<(x i)^2 := by
    have hh := hp i
    rw [lor] at hh
    nlinarith
  have alternates (i : Fin 5) : x i*x (i+1)<0 := by
    by_contra! hh
    have hn := adj i
    rw [lor] at hn
    have hs : (y i)^2*(y (i+1))^2 < (x i)^2*(x (i+1))^2 :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (timelike i).le (timelike _) (sq_nonneg _) (by nlinarith [timelike i,sq_nonneg (y i)])
    have h1 : 0 < y i*y (i+1)-x i*x (i+1) := by linarith
    have h2 : 0 < y i*y (i+1)+x i*x (i+1) := by linarith
    nlinarith [mul_pos h1 h2]
  have h01 : x 0*x 1<0 := alternates 0
  have h12 : x 1*x 2<0 := alternates 1
  have h23 : x 2*x 3<0 := alternates 2
  have h34 : x 3*x 4<0 := alternates 3
  have h40 : x 4*x 0<0 := alternates 4
  simp only [mul_neg_iff] at h01 h12 h23 h34 h40
  grind

end ConvexFacet
end

end FacetSignsAssembly

section FacetDeficitAssembly

noncomputable section
open scoped BigOperators Matrix
namespace ConvexFacet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma deficit_hermitian (e : Equiv.Perm ι) (P : ι→Pt) : (deficit e P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  change deficit e P j i=deficit e P i j
  have third (i j : ι) : (if j=e.symm i then coefD e P (e.symm i) else 0) =
      (if i=e j then coefD e P j else 0) := by
    by_cases he : j=e.symm i
    · subst j; simp
    · have ne : i≠e j := by intro h; subst i; simp at he
      simp [he,ne]
  simp only [deficit,third]
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h]
    ring

lemma strict_diagonal (e : Equiv.Perm ι) (P : ι→Pt) (sp : StrictSides e P)
    (cyc : ∀ i, e i≠i ∧ e (e i)≠i ∧ e (e (e i))≠i)
    (i k : ι) (ki : k≠i) (kn : k≠e i) (knn : k≠e (e i))
    (far : ∀j, j≠i → j≠e i → j≠e.symm i → k=j ∨ k=e j) :
    0<deficit e P i i := by
  let v (j : ι) := sideValue e P j (P k)
  have nn (j : ι) : 0≤v j := sideValue_nonnegative e P sp j k
  have pi : 0<v i := sp i k ki kn
  have pn : 0<v (e i) := sp _ _ kn knn
  have tail (j : ι) (a : j≠i) (b : j≠e i) (c : j≠e.symm i) : v j=0 := by
    rcases far j a b c with h|h
    · subst k; simp [v,sideValue,det2]
    · subst k; simp [v,sideValue,side,det2]; ring
  have ne1 : i ≠ e i := (cyc i).1.symm
  have ne2 : i ≠ e.symm i := by intro h; have hu := congrArg e h; simp at hu; exact (cyc i).1 hu
  have ne3 : e i ≠ e.symm i := by intro h; have hu := congrArg e h; simp at hu; exact (cyc i).2.1 hu
  have hsum : (∑j, v j)=v i+(v (e i)+v (e.symm i)) := by
    calc _ = ∑j ∈ ({i,e i,e.symm i} : Finset ι), v j := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro j _ hj
            simp at hj
            exact tail j hj.1 hj.2.1 hj.2.2
         _ = _ := by simp [ne1,ne2,ne3]
  have tb := turn_bounds e P sp cyc
  have hd (j : ι) : 1<coefD e P j := (one_lt_div (tb j).1).mpr (tb j).2
  have hr := congrFun (deficit_slack_null e P (P k) (fun j => (tb j).1.ne')) i
  change (∑ j, deficit e P i j*v j)=0 at hr
  simp only [deficit,sub_mul,one_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hr
  rw [hsum] at hr
  rw [deficit_diagonal e P (fun t => (cyc t).1)]
  have hprod : 0<(1-coefW e P i)*v i := by
    nlinarith [mul_pos (sub_pos.mpr (hd i)) pn, mul_nonneg (sub_nonneg.mpr (hd (e.symm i)).le) (nn (e.symm i))]
  exact pos_of_mul_pos_left hprod pi.le

theorem five_deficit_psd (P : Fin 5→Pt) (sp : StrictSides next5 P) : (deficit next5 P).PosSemidef := by
  have cyc (i : Fin 5) : next5 i≠i ∧ next5 (next5 i)≠i ∧ next5 (next5 (next5 i))≠i := by
    fin_cases i <;> decide
  have cyc2 (i : Fin 5) : next5 i≠i ∧ next5 (next5 i)≠i := ⟨(cyc i).1,(cyc i).2.1⟩
  have tb := turn_bounds next5 P sp cyc
  have null (i : Fin 5) : deficit next5 P *ᵥ midpointSlack next5 P i=0 :=
    deficit_slack_null next5 P _ (fun j => (tb j).1.ne')
  apply rank_two_odd_positive _ (deficit_hermitian next5 P)
    (slack_rank _ _ (slack_zero next5 P) (slack_positive next5 P sp cyc2) null)
  · intro i
    apply strict_diagonal next5 P sp cyc i (i+3)
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> decide
  · intro i
    change deficit next5 P i (next5 i)<0
    rw [deficit_neighbor next5 P cyc2]
    have hd : 1<coefD next5 P i := (one_lt_div (tb i).1).mpr (tb i).2
    linarith

theorem five_Q_unconditional (P : Fin 5→Pt) (sp : StrictSides next5 P) (ρ : Fin 5→ℝ)
    (hp : ∀i, 0≤ρ i) (hq : ∀i, ρ i≤1) (mass : ∑i, ρ i=3) :
    3 ≤ 2*∑i, coefD next5 P i*(ρ i*ρ (i+1)) - ∑i, coefW next5 P i*(ρ i)^2 :=
  five_Q_of_vertices P sp (five_deficit_psd P sp) ρ hp hq mass

end ConvexFacet
end

end FacetDeficitAssembly

section FacetPolySmallAssembly

noncomputable section
open scoped BigOperators Matrix
namespace ConvexFacet

def next4 : Equiv.Perm (Fin 4) := Equiv.addRight 1

theorem four_Q_of_vertices (P : Fin 4 → Pt) (sp : StrictSides next4 P)
    (psd : (deficit next4 P).PosSemidef)
    (ρ : Fin 4→ℝ) (hp : ∀i, 0≤ρ i) (hq : ∀i, ρ i≤1) (mass : ∑i, ρ i=3) :
    3 ≤ 2*∑ i, coefD next4 P i*(ρ i*ρ (i+1)) - ∑ i, coefW next4 P i*(ρ i)^2 := by
  have cyc (i : Fin 4) : next4 i≠i ∧ next4 (next4 i)≠i ∧ next4 (next4 (next4 i))≠i := by
    fin_cases i <;> decide
  have tb := turn_bounds next4 P sp cyc
  apply four_Q _ _ ρ (deficit next4 P) psd
    (deficit_diagonal next4 P (fun i => (cyc i).1)) _
    hp hq mass (fun i => (one_le_div (tb i).1).mpr (tb i).2.le)
  intro i j h
  exact deficit_far next4 P i j h.1 h.2.1 h.2.2

def next3 : Equiv.Perm (Fin 3) := Equiv.addRight 1

private lemma triangle_coefficients (P : Fin 3→Pt) (sp : StrictSides next3 P) (i : Fin 3) :
    coefD next3 P i=1 ∧ coefW next3 P i=1 := by
  let A := area2 next3 P
  have sum3 (f : Fin 3→ℝ) : (∑ i, f i) = f 0 + (f 1+f 2) := by simp [Fin.sum_univ_succ]
  have n0 : next3 0=1 := by decide
  have n1 : next3 1=2 := by decide
  have n2 : next3 2=0 := by decide
  have p0 : next3.symm 0=2 := by decide
  have p1 : next3.symm 1=0 := by decide
  have p2 : next3.symm 2=1 := by decide
  have cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  have turns (i : Fin 3) : turn2 next3 P i=A := by
    rcases cases3 i with rfl|rfl|rfl <;> simp only [A,area2,sum3,turn2,side,n0,n1,n2,det2,Prod.fst_sub,Prod.snd_sub] <;> ring
  have reverse' (i : Fin 3) : det2 (side next3 P (next3.symm i)) (side next3 P (next3 i)) = -A := by
    rcases cases3 i with rfl|rfl|rfl <;> simp only [A,area2,sum3,side,n0,n1,n2,p0,p1,p2,det2,Prod.fst_sub,Prod.snd_sub] <;> ring
  have orient : 0<sideValue next3 P 0 (P 2) := sp 0 2 (by decide) (by decide)
  have pos : 0<A := by
    calc 0 < sideValue next3 P 0 (P 2) := orient
         _ = A := by
           simp only [A,area2,sum3,sideValue,side,n0,n1,n2,det2,Prod.fst_sub,Prod.snd_sub]
           ring
  constructor
  · change A / turn2 next3 P i=1
    rw [turns,div_self pos.ne']
  · unfold coefW
    change -A * _ / _ = 1
    rw [turns,turns,reverse']
    field_simp [pos.ne']

theorem three_Q_of_vertices (P : Fin 3→Pt) (sp : StrictSides next3 P)
    (ρ : Fin 3→ℝ) (hp : ∀i, 0≤ρ i) (hq : ∀i, ρ i≤1) (mass : ∑i, ρ i=3) :
    3 ≤ 2*∑ i, coefD next3 P i*(ρ i*ρ (i+1)) - ∑ i, coefW next3 P i*(ρ i)^2 := by
  have hd (i : Fin 3) : coefD next3 P i=1 := (triangle_coefficients P sp i).1
  have hw (i : Fin 3) : coefW next3 P i=1 := (triangle_coefficients P sp i).2
  simpa only [hd,hw,one_mul] using (three_Q ρ hp hq mass)

end ConvexFacet
end

end FacetPolySmallAssembly

section FacetFourSignsAssembly

noncomputable section
open scoped BigOperators Matrix
namespace ConvexFacet

lemma slack_rank_four (A : Matrix (Fin 4) (Fin 4) ℝ) (g : Fin 4 → Fin 4 → ℝ)
    (gz : ∀ i, g i i=0) (gp : ∀ i j, i≠j → 0<g i j)
    (ker : ∀i, A *ᵥ g i=0) : A.rank≤1 := by
  let V := LinearMap.ker A.mulVecLin
  let ix : Fin 3 → Fin 4 := ![0,1,2]
  let v (i : Fin 3) : V := ⟨g (ix i),ker (ix i)⟩
  have indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf k
    have eq (j : Fin 4) : f 0*g 0 j + (f 1*g 1 j + f 2*g 2 j)=0 := by
      have h := congrArg (fun b : V => b.val j) hf
      simpa [v,ix,Fin.sum_univ_succ] using h
    have h0 := eq 0
    have h1 := eq 1
    have h2 := eq 2
    simp only [gz,mul_zero,zero_add,add_zero] at h0 h1 h2
    have pp (i j : Fin 4) (h : i≠j) := gp i j h
    have detpos : 0<g 0 1*g 1 2*g 2 0 + g 0 2*g 1 0*g 2 1 :=
      add_pos (mul_pos (mul_pos (pp _ _ (by decide)) (pp _ _ (by decide))) (pp _ _ (by decide)))
        (mul_pos (mul_pos (pp _ _ (by decide)) (pp _ _ (by decide))) (pp _ _ (by decide)))
    have h00 : (g 0 1*g 1 2*g 2 0+g 0 2*g 1 0*g 2 1)*f 0=0 := by
      linear_combination (g 1 2*g 2 0)*h1 + (g 1 0*g 2 1)*h2 - (g 1 2*g 2 1)*h0
    have f0 := (mul_eq_zero.mp h00).resolve_left detpos.ne'
    rw [f0,zero_mul,zero_add] at h1 h2
    have f1 := (mul_eq_zero.mp h2).resolve_right (pp 1 2 (by decide)).ne'
    have f2 := (mul_eq_zero.mp h1).resolve_right (pp 2 1 (by decide)).ne'
    fin_cases k <;> assumption
  have lk : 3 ≤ Module.finrank ℝ V := by simpa using indep.fintype_card_le_finrank
  have nt := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  change A.rank + Module.finrank ℝ V = _ at nt
  simp at nt
  omega

theorem four_deficit_psd (P : Fin 4→Pt) (sp : StrictSides next4 P) : (deficit next4 P).PosSemidef := by
  have cyc (i : Fin 4) : next4 i≠i ∧ next4 (next4 i)≠i ∧ next4 (next4 (next4 i))≠i := by
    fin_cases i <;> decide
  have cyc2 (i : Fin 4) : next4 i≠i ∧ next4 (next4 i)≠i := ⟨(cyc i).1,(cyc i).2.1⟩
  have tb := turn_bounds next4 P sp cyc
  have null (i : Fin 4) : deficit next4 P *ᵥ midpointSlack next4 P i=0 :=
    deficit_slack_null next4 P _ (fun j => (tb j).1.ne')
  apply rank_one_positive _ (deficit_hermitian next4 P)
    (slack_rank_four _ _ (slack_zero next4 P) (slack_positive next4 P sp cyc2) null)
  refine ⟨0,?_⟩
  apply strict_diagonal next4 P sp cyc 0 3 <;> decide

theorem four_Q_unconditional (P : Fin 4→Pt) (sp : StrictSides next4 P) (ρ : Fin 4→ℝ)
    (hp : ∀i, 0≤ρ i) (hq : ∀i, ρ i≤1) (mass : ∑i, ρ i=3) :
    3 ≤ 2*∑i, coefD next4 P i*(ρ i*ρ (i+1)) - ∑i, coefW next4 P i*(ρ i)^2 :=
  four_Q_of_vertices P sp (four_deficit_psd P sp) ρ hp hq mass

end ConvexFacet
end

end FacetFourSignsAssembly

section FacetTerminalAssembly

noncomputable section
open scoped BigOperators
open ConvexTriple Real
namespace ConvexFacet

lemma rotate_eq_addRight (n : ℕ) : finRotate (n+1)=Equiv.addRight (1:Fin (n+1)) := by
  apply Equiv.ext
  exact finRotate_apply

theorem Q_of_small_vertices {n : ℕ} (nlo : 2≤n) (nhi : n≤4) (P : Fin (n+1)→Pt)
    (sp : StrictSides (finRotate _) P) (ρ : Fin (n+1)→ℝ)
    (hp : ∀i, 0≤ρ i) (hq : ∀i, ρ i≤1) (mass : ∑i, ρ i=3) :
    3≤pairQ (finRotate _) P ρ := by
  rcases (by omega : n=2 ∨ n=3 ∨ n=4) with rfl|rfl|rfl
  · have rot : finRotate 3=next3 := rotate_eq_addRight 2
    rw [rot] at sp ⊢
    exact three_Q_of_vertices P sp ρ hp hq mass
  · have rot : finRotate 4=next4 := rotate_eq_addRight 3
    rw [rot] at sp ⊢
    exact four_Q_unconditional P sp ρ hp hq mass
  · have rot : finRotate 5=next5 := rotate_eq_addRight 4
    rw [rot] at sp ⊢
    exact five_Q_unconditional P sp ρ hp hq mass

/-- Endpoint consumed by the length minimization: only ordinary lengths,
cyclically increasing direction angles, closure, and the normalized weights
are required. The cyclic angles may all be shifted by an arbitrary phase. -/
theorem small_closed_energy {n : ℕ} (nlo : 2≤n) (nhi : n≤4) (a L x : Fin (n+1)→ℝ)
    (offset : ℝ) (len : ∀i,0<L i) (gp : ∀i, 0<forwardGap a i)
    (closed : (∑i, L i • direction (a i+offset))=0)
    (hp : ∀i, 0≤L i*x i) (hq : ∀i, L i*x i≤1) (mass : ∑i, L i*x i=3) :
    3 ≤ area2 (finRotate _) (prefixVertices (fun i => L i • direction (a i+offset))) *
      ∑i, turnEnergy (forwardGap a i) (x i) (x (finRotate _ i)) := by
  let P := prefixVertices (fun i => L i • direction (a i+offset))
  have edge (i) : side (finRotate _) P i=L i • direction (a i+offset) := prefix_edges _ closed i
  have gu := gaps_lt_pi nlo P a L offset edge len gp
  have sp := strictSides_of_closed_directions nlo P a L offset edge len gp
  have ss (i) : sin (forwardGap a i)=sin ((a (finRotate _ i)+offset)-(a i+offset)) := by
    have hz : (a (finRotate _ i)+offset)-(a i+offset) = a (finRotate _ i)-a i := by ring
    rw [hz]
    by_cases h : i=Fin.last n <;> simp [forwardGap,h,sin_add_two_pi]
  have cc (i) : cos (forwardGap a i)=cos ((a (finRotate _ i)+offset)-(a i+offset)) := by
    have hz : (a (finRotate _ i)+offset)-(a i+offset) = a (finRotate _ i)-a i := by ring
    rw [hz]
    by_cases h : i=Fin.last n <;> simp [forwardGap,h,cos_add_two_pi]
  rw [← Q_eq_energy (finRotate _) P L (fun i => a i+offset) (forwardGap a) x len
    (fun i => sin_pos_of_pos_of_lt_pi (gp i) (gu i)) edge ss cc]
  exact Q_of_small_vertices nlo nhi P sp _ hp hq mass

end ConvexFacet
end

end FacetTerminalAssembly

section FacetArcAssembly

noncomputable section
open scoped BigOperators
open Fin.NatCast ConvexTriple Real
namespace ConvexFacet

private theorem merge_range (x a : ℕ→ℝ) (hp : ∀ i, 0 ≤ x i) (ha : ∀ i, 0 < a i)
    {k : ℕ} (hk : 0 < k) (hangle : ∑ j ∈ Finset.range k, a j < π) :
    turnEnergy (∑ j ∈ Finset.range k, a j) (x 0) (x k) ≤
      ∑ j ∈ Finset.range k, turnEnergy (a j) (x j) (x (j+1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hs : 0 < ∑j ∈ Finset.range (k+1), a j := Finset.sum_pos'
        (fun j _ => (ha j).le) ⟨0,Finset.mem_range.mpr (by omega),ha 0⟩
      rw [Finset.sum_range_succ] at hangle ⊢
      have hs' : ∑ j ∈ Finset.range (k+1), a j < π := by linarith [ha (k+1)]
      have he := turnEnergy_merge (sin_pos_of_pos_of_lt_pi hs hs')
        (sin_pos_of_pos_of_lt_pi (ha (k+1)) (by linarith))
        (sin_pos_of_pos_of_lt_pi (add_pos hs (ha _)) hangle) (hp 0) (hp (k+1)) (hp (k+2))
      conv_rhs => rw [Finset.sum_range_succ]
      exact he.trans (add_le_add (ih (by omega) hs') le_rfl)

private def totals {n : ℕ} (f : Fin (n+1)→ℝ) (k : ℕ) := ∑ j ∈ Finset.range k, f (j:Fin (n+1))

private lemma totals_add (n : ℕ) (f : Fin (n+1)→ℝ) (k d : ℕ) :
    totals f (k+d)=totals f k+∑j ∈ Finset.range d, f ((k:Fin (n+1))+(j:Fin (n+1))) := by
  simp [totals,Finset.sum_range_add,Nat.cast_add]

private lemma totals_period {n : ℕ} (f : Fin (n+1)→ℝ) (j : ℕ) :
    totals f ((n+1)+j)=(∑ i, f i)+totals f j := by
  rw [totals_add]
  simp only [Fin.natCast_self,zero_add]
  have h := Fin.sum_univ_eq_sum_range (fun k : ℕ => f (k:Fin (n+1))) (n+1)
  simpa [totals] using congrArg (fun z : ℝ => z+totals f j) h.symm

private lemma gap_prefix {n : ℕ} (a : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    totals (forwardGap a) i.val=a i-a 0 := by
  have h (k : ℕ) (hk : k < n+1) : totals (forwardGap a) k=a (k:Fin (n+1))-a 0 := by
    induction k with
    | zero => simp [totals]
    | succ k ih =>
      have hk' : k < n+1 := by omega
      have hi : (k : Fin (n+1))≠Fin.last n := by
        intro e
        have h0 := congrArg Fin.val e
        rw [Fin.val_cast_of_lt hk',Fin.val_last] at h0
        omega
      change ∑j ∈ Finset.range (k+1), _=_
      rw [Finset.sum_range_succ]
      change totals (forwardGap a) k+forwardGap a (k:Fin (n+1))=_
      rw [ih hk']
      simp only [forwardGap,if_neg hi,add_zero,finRotate_apply,Nat.cast_succ]
      ring
  simpa using h i.val i.isLt

private def stop {n m : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (i : Fin (m+1)) : ℕ :=
  (e (finRotate _ i)).val + if i=Fin.last m then n+1 else 0
private def span {n m : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (i : Fin (m+1)) : ℕ :=
  stop e i - (e i).val

private lemma lt_stop {n m : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (i : Fin (m+1)) : (e i).val < stop e i := by
  by_cases h : i=Fin.last m
  · subst i
    have hh := (e (Fin.last m)).isLt
    simp [stop]
    omega
  · have hi : i.val < m := by
      by_contra! hh
      apply h
      apply Fin.ext
      change i.val=m
      omega
    have next : i < finRotate _ i := by
      obtain ⟨i,hi'⟩ := i
      rw [finRotate_of_lt hi]
      exact Nat.lt_succ_self i
    simpa [stop,h] using e.strictMono next

private lemma endpoint {n m : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (i : Fin (m+1)) :
    e i+((span e i):Fin (n+1))=e (finRotate _ i) := by
  have eq : (e i).val+span e i=stop e i := Nat.add_sub_of_le (lt_stop e i).le
  have h := congrArg (fun k : ℕ => (k:Fin (n+1))) eq
  by_cases hh : i=Fin.last m <;> simpa [stop,hh,Nat.cast_add] using h

private theorem arc_total {n m : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (f : Fin (n+1)→ℝ)
    (i : Fin (m+1)) :
    (∑ k ∈ Finset.range (span e i), f (e i+(k:Fin (n+1))))=
      (totals f (e (finRotate _ i)).val - totals f (e i).val) +
      (if i=Fin.last m then ∑ j, f j else 0) := by
  have eq := totals_add n f (e i).val (span e i)
  have endAt : (e i).val+span e i=stop e i := Nat.add_sub_of_le (lt_stop e i).le
  rw [endAt] at eq
  simp only [Fin.cast_val_eq_self] at eq
  by_cases h : i=Fin.last m
  · have er : stop e i=(n+1)+(e (finRotate _ i)).val := by simp [stop,h,add_comm]
    rw [er,totals_period] at eq
    rw [if_pos h]
    linarith
  · simp [stop,h] at eq ⊢
    linarith

private lemma arc_gap {n m : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (a : Fin (n+1)→ℝ)
    (i : Fin (m+1)) : (∑k ∈ Finset.range (span e i), forwardGap a (e i+(k:Fin (n+1)))) =
      forwardGap (a ∘ e) i := by
  rw [arc_total, gap_prefix,gap_prefix,gap_sum]
  simp only [forwardGap,Function.comp_apply]
  ring

private lemma conserve {n m : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (f : Fin (n+1)→ℝ) :
    (∑i, ∑k ∈ Finset.range (span e i), f (e i+(k:Fin (n+1))))=∑j, f j := by
  simp_rw [arc_total,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have eq := Equiv.sum_comp (finRotate (m+1)) (fun i => totals f (e i).val)
  rw [eq,sub_self,zero_add]
  simp

theorem positive_gap_subsequence {n m : ℕ} (e : Fin (m+1) ↪o Fin (n+1))
    (a : Fin (n+1)→ℝ) (gp : ∀ i, 0 < forwardGap a i) (i : Fin (m+1)) :
    0 < forwardGap (a ∘ e) i := by
  rw [← arc_gap e a i]
  exact Finset.sum_pos (fun j _ => gp _) (Finset.nonempty_range_iff.mpr (Nat.sub_pos_of_lt (lt_stop e i)).ne')

theorem energy_drop {n m : ℕ} (e : Fin (m+1) ↪o Fin (n+1)) (a x : Fin (n+1)→ℝ)
    (gp : ∀ i, 0 < forwardGap a i) (hp : ∀i, 0 ≤ x i)
    (gu : ∀i, forwardGap (a ∘ e) i < π) :
    (∑i, turnEnergy (forwardGap (a ∘ e) i) (x (e i)) (x (e (finRotate _ i))))≤
      ∑j, turnEnergy (forwardGap a j) (x j) (x (finRotate _ j)) := by
  let f (j : Fin (n+1)) := turnEnergy (forwardGap a j) (x j) (x (finRotate _ j))
  change _ ≤ ∑j, f j
  rw [←conserve e f]
  apply Finset.sum_le_sum
  intro i _
  have hk : 0 < span e i := Nat.sub_pos_of_lt (lt_stop e i)
  have hh := merge_range (fun k : ℕ => x (e i+(k:Fin (n+1))))
    (fun k : ℕ => forwardGap a (e i+(k:Fin (n+1)))) (fun _ => hp _) (fun _ => gp _) hk
    ((arc_gap e a i).trans_lt (gu i))
  rw [arc_gap,endpoint] at hh
  simpa [f,finRotate_apply,add_assoc] using hh

end ConvexFacet
end

end FacetArcAssembly

section FacetDeleteAssembly

noncomputable section
open scoped BigOperators
open Fin.NatCast
namespace ConvexFacet

lemma cycle_sum_edges {n : ℕ} (P : Fin (n+1)→Pt) (i : Fin (n+1)) (m : ℕ) :
    (∑ k ∈ Finset.range m, side (finRotate _) P (i+(k:Fin (n+1)))) =
      P (i+(m:Fin (n+1)))-P i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    simp [side,finRotate_apply,add_assoc]

lemma closed_sides {n : ℕ} (P : Fin (n+1)→Pt) : (∑ i, side (finRotate _) P i)=0 := by
  simp only [side,Finset.sum_sub_distrib,Equiv.sum_comp,sub_self]

lemma area_translation {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (P : ι→Pt) (p : Pt) :
    area2 e (fun i => P i-p)=area2 e P := by
  have localE (i : ι) : det2 (P i-p) (P (e i)-p)=
      det2 (P i) (P (e i))+det2 (P (e i)) p-det2 (P i) p := by simp [det2]; ring
  have cyc := Equiv.sum_comp e (fun i => det2 (P i) p)
  simp only [area2,localE,Finset.sum_sub_distrib,Finset.sum_add_distrib,cyc,add_sub_cancel_right]

lemma area_prefix_of_sides {n : ℕ} (P : Fin (n+1)→Pt) :
    area2 (finRotate _) (prefixVertices (side (finRotate _) P))=area2 (finRotate _) P := by
  have pfx (i : Fin (n+1)) : prefixVertices (side (finRotate _) P) i=P i-P 0 := by
    simpa [prefixVertices] using cycle_sum_edges P 0 i.val
  simp_rw [funext pfx,area_translation]

private lemma prefix_as_order {n : ℕ} (v : Fin (n+1)→Pt) (i : Fin (n+1)) :
    prefixVertices v i=∑ j : Fin (n+1), if j < i then v j else 0 := by
  have ff : (Finset.range (n+1)).filter (fun k => k < i.val) = Finset.range i.val := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
    omega
  have eq := Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < i.val then v (k:Fin (n+1)) else 0) (n+1)
  conv_rhs at eq => rw [Finset.sum_ite,ff]
  simp only [Fin.cast_val_eq_self,Finset.sum_const_zero,add_zero] at eq
  exact eq.symm

private lemma det_sum {ι : Type*} (s : Finset ι) (v : ι→Pt) (w :Pt) :
    det2 (∑ i ∈ s, v i) w=∑ i ∈ s, det2 (v i) w := by
  simp [det2,Prod.fst_sum,Prod.snd_sum,Finset.sum_mul,Finset.sum_sub_distrib]

def edgeArea {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι→Pt) : ℝ :=
  ∑ j, ∑ i, if i < j then det2 (v i) (v j) else 0

lemma area_prefix_eq_edgeArea {n : ℕ} (v : Fin (n+1)→Pt) (closed : ∑i, v i=0) :
    area2 (finRotate _) (prefixVertices v)=edgeArea v := by
  let P := prefixVertices v
  have step (j : Fin (n+1)) : P (finRotate _ j)=P j+v j := by
    have e := prefix_edges v closed j
    change P (finRotate _ j)-P j=v j at e
    rw [sub_eq_iff_eq_add] at e
    simpa [add_comm] using e
  have term (j : Fin (n+1)) : det2 (P j) (P (finRotate _ j))=det2 (P j) (v j) := by
    rw [step]
    simp [det2]
    ring
  unfold area2 edgeArea
  apply Finset.sum_congr rfl
  intro j _
  rw [term]
  dsimp only [P]
  rw [prefix_as_order,det_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i < j <;> simp [h,det2]

lemma sum_over_nonzero_embedding {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    (e : κ ↪ ι) (f : ι→M) (hz : ∀ i, i∉Set.range e → f i=0) :
    (∑ i, f i)=∑ k, f (e k) := by
  classical
  calc _ = ∑i ∈ Finset.univ.image e, f i := by
           symm
           apply Finset.sum_subset (Finset.subset_univ _)
           intro i _ h
           apply hz i
           rintro ⟨k,rfl⟩
           exact h (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
       _ = _ := Finset.sum_image (fun _ _ _ _ he => e.injective he)

lemma edgeArea_drop_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
    (e : κ ↪o ι) (v : ι→Pt) (hz : ∀ i, i∉Set.range e → v i=0) :
    edgeArea v=edgeArea (v ∘ e) := by
  classical
  have row (j : ι) : (∑ i, if i < j then det2 (v i) (v j) else 0)=
      ∑ k, if e k < j then det2 (v (e k)) (v j) else 0 := by
    apply sum_over_nonzero_embedding e.toEmbedding
    intro i hi
    simp [hz i hi,det2]
  unfold edgeArea
  simp_rw [row]
  calc _ = ∑ l, ∑ k, if e k < e l then det2 (v (e k)) (v (e l)) else 0 := by
           apply sum_over_nonzero_embedding e.toEmbedding
           intro j hj
           simp [hz j hj,det2]
       _ = _ := by simp [Function.comp]

lemma shoelace_drop_zero {n m : ℕ} (v : Fin (n+1)→Pt) (e : Fin (m+1) ↪o Fin (n+1))
    (hz : ∀ i, i∉Set.range e → v i=0) (closed : ∑ i, v i=0) :
    area2 (finRotate _) (prefixVertices v)=area2 (finRotate _) (prefixVertices (v ∘ e)) := by
  have c' : ∑ k, (v ∘ e) k=0 := (sum_over_nonzero_embedding e.toEmbedding v hz).symm.trans closed
  rw [area_prefix_eq_edgeArea v closed,area_prefix_eq_edgeArea _ c']
  exact edgeArea_drop_zero e v hz

end ConvexFacet
end

end FacetDeleteAssembly

section FacetSparseAssembly

noncomputable section
open scoped BigOperators
open Fin.NatCast ConvexTriple Real
namespace ConvexFacet

lemma area2_positive {n : ℕ} (size : 2 ≤ n) (P : Fin (n+1)→Pt) (sp : StrictSides (finRotate _) P) :
    0 < area2 (finRotate _) P := by
  let j : Fin (n+1) := ⟨2,by omega⟩
  have j0 : j≠0 := by intro eq; have h := congrArg Fin.val eq; simp [j] at h
  have j1 : j≠finRotate _ 0 := by
    rw [finRotate_apply,zero_add]
    intro eq
    have h := congrArg Fin.val eq
    change 2 = 1%(n+1) at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  rw [←sum_sideValue (finRotate _) P (P j)]
  exact Finset.sum_pos' (fun i _ => sideValue_nonnegative _ P sp i j)
    ⟨0,Finset.mem_univ _,sp 0 j j0 j1⟩

theorem sparse_energy {n m : ℕ} (size : 2 ≤ m) (bound : m ≤ 4)
    (e : Fin (m+1) ↪o Fin (n+1)) (a L x : Fin (n+1)→ℝ) (offset : ℝ)
    (gp : ∀i, 0 < forwardGap a i) (xp : ∀i, 0 ≤ x i)
    (keep : ∀k, 0 < L (e k)) (drop : ∀i, i∉Set.range e → L i=0)
    (closed : (∑i, L i • direction (a i+offset))=0)
    (cap : ∀i, L i*x i ≤ 1) (mass : ∑i, L i*x i=3) :
    0 < area2 (finRotate _) (prefixVertices (fun i => L i • direction (a i+offset))) ∧
    3 ≤ area2 (finRotate _) (prefixVertices (fun i => L i • direction (a i+offset))) *
      ∑i, turnEnergy (forwardGap a i) (x i) (x (finRotate _ i)) := by
  let v (i : Fin (n+1)) := L i • direction (a i+offset)
  let K := prefixVertices (v ∘ e)
  have vz (i : Fin (n+1)) (h : i∉Set.range e) : v i=0 := by simp [v,drop i h]
  have c' : ∑i, (v ∘ e) i=0 := (sum_over_nonzero_embedding e.toEmbedding v vz).symm.trans closed
  have mass' : ∑k, L (e k)*x (e k)=3 := by
    rw [←mass]
    exact (sum_over_nonzero_embedding e.toEmbedding (fun i => L i*x i)
      (fun i hi => by simp [drop i hi])).symm
  have gp' := positive_gap_subsequence e a gp
  have edge (i : Fin (m+1)) : side (finRotate _) K i=(L ∘ e) i • direction ((a ∘ e) i+offset) :=
    prefix_edges _ c' i
  have gu := gaps_lt_pi size K (a ∘ e) (L ∘ e) offset edge keep gp'
  have sp := strictSides_of_closed_directions size K (a ∘ e) (L ∘ e) offset edge keep gp'
  have cert := small_closed_energy size bound (a ∘ e) (L ∘ e) (x ∘ e) offset keep gp' c'
    (fun k => mul_nonneg (keep k).le (xp (e k))) (fun k => cap (e k)) mass'
  have order := energy_drop e a x gp xp gu
  have hA : area2 (finRotate _) (prefixVertices v)=area2 (finRotate _) K :=
    shoelace_drop_zero v e vz closed
  change 0 < area2 (finRotate _) (prefixVertices v) ∧ 3 ≤ area2 (finRotate _) (prefixVertices v)*_
  rw [hA]
  exact ⟨area2_positive size K sp,cert.trans (mul_le_mul_of_nonneg_left order (area2_positive size K sp).le)⟩

theorem sparse_energy_of_card {n : ℕ} (a L x : Fin (n+1)→ℝ) (offset : ℝ)
    (gp : ∀i, 0 < forwardGap a i) (xp : ∀i, 0 ≤ x i) (lp : ∀i, 0 ≤ L i)
    (closed : (∑i, L i • direction (a i+offset))=0)
    (cap : ∀i, L i*x i ≤ 1) (mass : ∑i, L i*x i=3)
    (small : (Finset.univ.filter (fun i => 0 < L i)).card ≤ 5) :
    0 < area2 (finRotate _) (prefixVertices (fun i => L i • direction (a i+offset))) ∧
    3 ≤ area2 (finRotate _) (prefixVertices (fun i => L i • direction (a i+offset))) *
      ∑i, turnEnergy (forwardGap a i) (x i) (x (finRotate _ i)) := by
  classical
  let s := Finset.univ.filter (fun i => 0 < L i)
  have good : ∀ i ∉ s, L i=0 := by
    intro i h
    have hn : ¬0 < L i := by simpa [s] using h
    exact le_antisymm (le_of_not_gt hn) (lp i)
  have smass : ∑ i ∈ s, L i*x i=3 := by
    rw [←mass]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ h
    simp [good i h]
  have bound : (3:ℝ) ≤ s.card := by
    calc 3 = ∑i ∈ s, L i*x i := smass.symm
         _ ≤ ∑_i ∈ s, (1:ℝ) := Finset.sum_le_sum (fun i _ => cap i)
         _ = _ := by simp
  have low : 3 ≤ s.card := by exact_mod_cast bound
  let m := s.card-1
  have size : s.card=m+1 := by dsimp [m];omega
  let e := s.orderEmbOfFin size
  have keep (j : Fin (m+1)) : 0 < L (e j) := by
    have hh := s.orderEmbOfFin_mem size j
    exact (Finset.mem_filter.mp hh).2
  have drop (i : Fin (n+1)) (h : i∉Set.range e) : L i=0 := by
    apply good i
    intro hs
    apply h
    simpa [e,s.range_orderEmbOfFin size] using hs
  change s.card ≤ 5 at small
  apply sparse_energy (m := m) (by omega) (by omega) e a L x offset gp xp keep drop closed cap mass

theorem sparse_energy_of_weights {n : ℕ} (a x w : Fin (n+1)→ℝ) (offset : ℝ)
    (gp : ∀i, 0 < forwardGap a i) (xp : ∀i, 0 < x i) (wp : ∀i, 0 ≤ w i)
    (closed : (∑i, (w i/x i) • direction (a i+offset))=0)
    (cap : ∀i, w i ≤ 1) (mass : ∑i, w i=3)
    (small : (Finset.univ.filter (fun i => 0 < w i)).card ≤ 5) :
    0 < area2 (finRotate _) (prefixVertices (fun i => (w i/x i) • direction (a i+offset))) ∧
    3 ≤ area2 (finRotate _) (prefixVertices (fun i => (w i/x i) • direction (a i+offset))) *
      ∑i, turnEnergy (forwardGap a i) (x i) (x (finRotate _ i)) := by
  apply sparse_energy_of_card a (fun i => w i/x i) x offset gp (fun i => (xp i).le)
    (fun i => div_nonneg (wp i) (xp i).le) closed
  · intro i
    simpa [div_mul_cancel₀ _ (xp i).ne'] using cap i
  · simpa [div_mul_cancel₀ _ (xp _).ne'] using mass
  · simpa [div_pos_iff_of_pos_right (xp _)] using small

end ConvexFacet
end

end FacetSparseAssembly

section FacetCentralAssembly

noncomputable section
open scoped BigOperators Topology
open Real ConvexTriple Set Filter
namespace ConvexFacet

theorem weight_energy_of_concave {n : ℕ} (a x w : Fin (n+1)→ℝ) (offset : ℝ)
    (gp : ∀i, 0 < forwardGap a i) (xp : ∀i, 0 < x i)
    (cap : ∀i, 0 ≤ w i ∧ w i ≤ 1) (mass : ∑ i, w i=3)
    (closed : (∑i, (w i/x i) • direction (a i+offset))=0)
    (hc : ConcaveOn ℝ (weightSlice (weightConstraint a x offset) weightTarget)
      (fun q => sqrt (weightedArea a x offset q))) :
    3 ≤ weightedArea a x offset w *
      ∑ i, turnEnergy (forwardGap a i) (x i) (x (finRotate _ i)) := by
  have hw := (weightSlice_spec a x w offset).mpr ⟨cap,mass,closed⟩
  obtain ⟨q,hq,hmin,hcard⟩ := lower_area_with_five_edges (weightConstraint a x offset) hw
    (fun q h => ((weightSlice_spec a x q offset).mp h).2.1) (Real.continuous_sqrt.comp (continuous_weightedArea a x offset)) hc
  obtain ⟨hqbox,hqmass,hqcl⟩ := (weightSlice_spec a x q offset).mp hq
  obtain ⟨pos,cert⟩ := sparse_energy_of_weights a x q offset gp xp
    (fun i => (hqbox i).1) hqcl (fun i => (hqbox i).2) hqmass hcard
  change 0 < weightedArea a x offset q at pos
  change 3 ≤ weightedArea a x offset q * _ at cert
  have harea := (sqrt_le_sqrt_iff' pos).mp hmin
  have hpos : 0 < ∑i, turnEnergy (forwardGap a i) (x i) (x (finRotate _ i)) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos pos.le h]
  exact cert.trans (mul_le_mul_of_nonneg_right harea hpos.le)

private theorem positive_vertex_Q {n : ℕ} (size : 2 ≤ n) (P : Fin (n+1)→Pt)
    (a L ρ : Fin (n+1)→ℝ) (offset : ℝ) (gp : ∀i, 0 < forwardGap a i)
    (len : ∀i,0 < L i) (edge : ∀i, side (finRotate _) P i=L i • direction (a i+offset))
    (hp : ∀i,0 < ρ i) (cap : ∀i, ρ i ≤ 1) (mass : ∑i, ρ i=3)
    (hc : ∀ x : Fin (n+1)→ℝ, (∀i, 0 < x i) →
      (∃ q ∈ weightSlice (weightConstraint a x offset) weightTarget, ∀i, 0 < q i) →
      ConcaveOn ℝ (weightSlice (weightConstraint a x offset) weightTarget)
        (fun q => sqrt (weightedArea a x offset q))) :
    3 ≤ pairQ (finRotate _) P ρ := by
  let x (i : Fin (n+1)) := ρ i/L i
  have xp (i) : 0 < x i := div_pos (hp i) (len i)
  have hL (i) : ρ i/x i=L i := by dsimp [x];field_simp [(hp i).ne',(len i).ne']
  have hρ (i) : L i*x i=ρ i := by dsimp [x];field_simp [(len i).ne']
  have cl : (∑i, (ρ i/x i) • direction (a i+offset))=0 := by
    simp_rw [hL,← edge]
    exact closed_sides P
  have cert := weight_energy_of_concave a x ρ offset gp xp (fun i => ⟨(hp i).le,cap i⟩)
    mass cl (hc x xp ⟨ρ,(weightSlice_spec a x ρ offset).mpr ⟨fun i => ⟨(hp i).le,cap i⟩,mass,cl⟩,hp⟩)
  have hA : weightedArea a x offset ρ=area2 (finRotate _) P := by
    simp only [weightedArea,hL,← edge]
    exact area_prefix_of_sides P
  rw [hA] at cert
  have gu := gaps_lt_pi size P a L offset edge len gp
  have hs (i) : sin (forwardGap a i)=sin ((a (finRotate _ i)+offset)-(a i+offset)) := by
    rw [add_sub_add_right_eq_sub]
    by_cases h : i=Fin.last n <;> simp [forwardGap,h]
  have hcos (i) : cos (forwardGap a i)=cos ((a (finRotate _ i)+offset)-(a i+offset)) := by
    rw [add_sub_add_right_eq_sub]
    by_cases h : i=Fin.last n <;> simp [forwardGap,h]
  have hq := Q_eq_energy (finRotate _) P L (fun i => a i+offset) (forwardGap a) x len
    (fun i => sin_pos_of_pos_of_lt_pi (gp i) (gu i)) edge hs hcos
  simp_rw [hρ] at hq
  exact hq.symm ▸ cert

theorem vertex_Q_of_concavity {n : ℕ} (size : 2 ≤ n) (P : Fin (n+1)→Pt)
    (a L ρ : Fin (n+1)→ℝ) (offset : ℝ) (gp : ∀i, 0 < forwardGap a i)
    (len : ∀i, 0 < L i) (edge : ∀i, side (finRotate _) P i=L i • direction (a i+offset))
    (hp : ∀i, 0 ≤ ρ i) (cap : ∀i, ρ i ≤ 1) (mass : ∑i,ρ i=3)
    (hc : ∀ x : Fin (n+1)→ℝ, (∀i, 0 < x i) →
      (∃ q ∈ weightSlice (weightConstraint a x offset) weightTarget, ∀i, 0 < q i) →
      ConcaveOn ℝ (weightSlice (weightConstraint a x offset) weightTarget)
        (fun q => sqrt (weightedArea a x offset q))) :
    3 ≤ pairQ (finRotate _) P ρ := by
  let u : ℝ := 3/(n+1)
  have num : (3:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show 3 ≤ n+1 by omega)
  have up : 0 < u := by dsimp [u]; positivity
  have ub : u ≤ 1 := (div_le_one (by positivity : (0:ℝ)<n+1)).mpr num
  let p (t : ℝ) (i : Fin (n+1)) := (1-t)*ρ i+t*u
  have good (t : ℝ) (t0 : 0 < t) (t1 : t < 1) : 3 ≤ pairQ (finRotate _) P (p t) := by
    have s0 : 0 < 1-t := by linarith
    apply positive_vertex_Q size P a L _ offset gp len edge _ _ _ hc
    · intro i
      exact add_pos_of_nonneg_of_pos (mul_nonneg s0.le (hp i)) (mul_pos t0 up)
    · intro i
      dsimp [p]
      linarith [mul_nonneg s0.le (sub_nonneg.mpr (cap i)), mul_nonneg t0.le (sub_nonneg.mpr ub)]
    · dsimp [p]
      rw [Finset.sum_add_distrib,←Finset.mul_sum,mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      dsimp [u]
      push_cast
      field_simp [show (n:ℝ)+1≠0 by positivity]
      ring
  have ct : Continuous (fun t => pairQ (finRotate _) P (p t)) := by unfold pairQ p;fun_prop
  have ev : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), pairQ (finRotate _) P (p t) ∈ Ici (3:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht hj
    exact good t ht hj
  have endp := isClosed_Ici.mem_of_tendsto (ct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ev
  simpa [p] using endp

end ConvexFacet
end

end FacetCentralAssembly

section ConvexScoreBoundAssembly

namespace ConvexTriple.OrderedPolar
open Real MeasureTheory ConvexFacet
open scoped BigOperators

theorem score_bound {n : ℕ} (D : OrderedPolar n) (ρ : Fin (n+1)→ℝ)
    (hpos : ∀i,0≤ρ i) (hcap : ∀i,ρ i≤1) (hmass : (∑i,ρ i)=3) :
    3≤volume.real D.body*(∑i,(2*ρ i*ρ (next i)/Petal.innerArea next D.start (next i)
      -ρ i^2*Petal.slopeAt next D.start i)) := by
  rw [D.score_eq]
  apply vertex_Q_of_concavity D.at_least_three D.start D.angle D.len ρ (π/2) D.gap_pos
    D.len_positive D.tangent_side hpos hcap hmass
  rintro x hx ⟨q,hq,hr⟩
  exact weighted_sqrt_concave D.at_least_three D.angle x (π/2) D.gap_pos hx hq hr

end ConvexTriple.OrderedPolar

end ConvexScoreBoundAssembly

section ConvexCapsAssembly

noncomputable section
open MeasureTheory Set
namespace ConvexTriple

def coord (L : ℝ) (i : Fin 3) (x : ℝ × ℝ) : ℝ := ![x.1, x.2,L-x.1-x.2] i

def cell (L h : ℝ) (s : Finset (Fin 3)) : Set (ℝ × ℝ) :=
  {x | ∀ i, (if i ∈ s then h else 0) < coord L i x}

def kernelArea (L h : ℝ) (n : ℕ) : ℝ := ((max (L-n*h) 0)^2)/2

theorem cell_inter (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (s t : Finset (Fin 3)) :
    cell L h s ∩ cell L h t = cell L h (s ∪ t) := by
  ext x
  constructor
  · rintro ⟨hs,ht⟩ i
    by_cases hi : i ∈ s
    · simpa [hi] using hs i
    · simpa [hi] using ht i
  · intro hu
    constructor
    · intro i
      have hx := hu i
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs,ht] at hx ⊢ <;> linarith
    · intro i
      have hx := hu i
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs,ht] at hx ⊢ <;> linarith

theorem cell_triangle (L h : ℝ) (s : Finset (Fin 3)) : cell L h s =
    triangle (if 0 ∈ s then h else 0) (if 1 ∈ s then h else 0)
      (L - if 2 ∈ s then h else 0) := by
  ext x
  constructor
  · intro hx
    have h₂ : (if (2:Fin 3) ∈ s then h else 0) < L-x.1-x.2 := hx 2
    exact ⟨hx 0,hx 1,by linarith⟩
  · rintro ⟨hx,hy,hs⟩ i
    fin_cases i
    · exact hx
    · exact hy
    · change (if (2:Fin 3) ∈ s then h else 0) < L-x.1-x.2
      linarith

theorem cell_measurable (L h : ℝ) (s : Finset (Fin 3)) : MeasurableSet (cell L h s) := by
  rw [cell_triangle]
  have op (p q r : ℝ) : IsOpen (triangle p q r) :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  exact (op ..).measurableSet

theorem cell_volume (L h : ℝ) (s : Finset (Fin 3)) :
    volume (cell L h s) = ENNReal.ofReal (kernelArea L h s.card) := by
  rw [cell_triangle, volume_triangle]
  have hs : (∑ i : Fin 3, if i ∈ s then h else 0) = (s.card:ℝ)*h := by simp [nsmul_eq_mul]
  rw [Fin.sum_univ_three] at hs
  unfold kernelArea
  have ee : (L - (if (2:Fin 3) ∈ s then h else 0) - (if (0:Fin 3) ∈ s then h else 0)) -
      (if (1:Fin 3) ∈ s then h else 0) = L-(s.card:ℝ)*h := by linarith
  rw [ee]

end ConvexTriple
end

end ConvexCapsAssembly

section ConvexMeasureCutsAssembly

open MeasureTheory Set
namespace ConvexTriple

theorem two_deleted {α : Type*} [MeasurableSpace α] (μ : Measure α) (D B C : Set α)
    (hf : μ D ≠ ⊤) (hB : B ⊆ D) (hC : C ⊆ D) (mB : MeasurableSet B) (mC : MeasurableSet C) :
    μ.real ((D \ B) ∩ (D \ C)) = μ.real D - μ.real B - μ.real C + μ.real (B ∩ C) := by
  have he : (D \ B) ∩ (D \ C) = D \ (B ∪ C) := by ext; simp; tauto
  rw [he, measureReal_sdiff (union_subset hB hC) (mB.union mC) hf]
  have := measureReal_union_add_inter (μ:=μ) (s:=B) mC (measure_ne_top_of_subset hB hf)
    (measure_ne_top_of_subset hC hf)
  linarith

theorem three_deleted {α : Type*} [MeasurableSpace α] (μ : Measure α) (D B C E : Set α)
    (hf : μ D ≠ ⊤) (hB : B ⊆ D) (hC : C ⊆ D) (hE : E ⊆ D)
    (mB : MeasurableSet B) (mC : MeasurableSet C) (mE : MeasurableSet E) :
    μ.real ((D \ B) ∩ (D \ C) ∩ (D \ E)) = μ.real D - μ.real B - μ.real C - μ.real E +
      μ.real (B ∩ C) + μ.real (B ∩ E) + μ.real (C ∩ E) - μ.real (B ∩ C ∩ E) := by
  have f {S : Set α} (h : S ⊆ D) : μ S ≠ ⊤ := measure_ne_top_of_subset h hf
  have he : (D \ B) ∩ (D \ C) = D \ (B ∪ C) := by ext; simp; tauto
  rw [he, two_deleted μ D (B ∪ C) E hf (union_subset hB hC) hE (mB.union mC) mE,
    union_inter_distrib_right]
  have e₁ := measureReal_union_add_inter (μ:=μ) (s:=B) mC (f hB) (f hC)
  have e₂ := measureReal_union_add_inter (μ:=μ) (s:=B ∩ E) (mC.inter mE)
    (f (inter_subset_left.trans hB)) (f (inter_subset_left.trans hC))
  have sets : (B ∩ E) ∩ (C ∩ E) = B ∩ C ∩ E := by ext; simp; tauto
  rw [sets] at e₂
  linarith

end ConvexTriple

end ConvexMeasureCutsAssembly

section ConvexWitnessAssembly

noncomputable section
open MeasureTheory Set
namespace ConvexTriple
open OMA.S_mo_93008

def strip (L h : ℝ) (i : Fin 3) := cell L h ∅ \ cell L h {i}

private theorem coord_combine (L : ℝ) (i : Fin 3) (x y : ℝ×ℝ) (a b : ℝ) (hs : a+b=1) :
    coord L i (a • x + b • y) = a*coord L i x+b*coord L i y := by
  fin_cases i <;> simp [coord, smul_eq_mul]
  linear_combination (norm := ring_nf) -L*hs

theorem strip_convex (L h : ℝ) (i : Fin 3) : Convex ℝ (strip L h i) := by
  have mem (x : ℝ×ℝ) : x ∈ strip L h i ↔ (∀ j, 0 < coord L j x) ∧ coord L i x ≤ h := by
    simp only [strip,mem_sdiff,cell,mem_setOf_eq,Finset.notMem_empty,if_false]
    constructor
    · rintro ⟨hx,hn⟩
      refine ⟨hx, le_of_not_gt fun hi => hn ?_⟩
      intro j
      by_cases e : j=i
      · simpa [e] using hi
      · simpa [e] using hx j
    · rintro ⟨hx,hi⟩
      exact ⟨hx,fun hh => (not_lt.mpr hi) (by simpa using hh i)⟩
  intro x hx y hy a b ha hb hab
  rcases (mem x).mp hx with ⟨px,qx⟩
  rcases (mem y).mp hy with ⟨py,qy⟩
  apply (mem _).mpr
  constructor
  · intro j
    rw [coord_combine _ _ _ _ _ _ hab]
    rcases lt_or_eq_of_le ha with h|rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos h (px _)) (mul_nonneg hb (py _).le)
    · simpa [show b=1 by linarith] using py j
  · rw [coord_combine _ _ _ _ _ _ hab]
    calc
      _ ≤ a*h+b*h := add_le_add (mul_le_mul_of_nonneg_left qx ha) (mul_le_mul_of_nonneg_left qy hb)
      _ = h := by rw [← add_mul, hab,one_mul]

theorem attained_polynomial (L h : ℝ) (hh : 0 ≤ h) :
    let b₀ := kernelArea L h 0
    let b₁ := kernelArea L h 1
    let b₂ := kernelArea L h 2
    let b₃ := kernelArea L h 3
    b₀ - 3*b₁ + 3*b₂ - b₃ ∈ tripleValues (b₀-b₁) (b₀-2*b₁+b₂) := by
  classical
  let D := cell L h ∅
  let B (i : Fin 3) := cell L h {i}
  let g := kernelArea L h
  have hf (s : Finset (Fin 3)) : volume (cell L h s) ≠ ⊤ := by rw [cell_volume]; finiteness
  have realv (s : Finset (Fin 3)) : volume.real (cell L h s) = g s.card := by
    rw [measureReal_def,cell_volume,ENNReal.toReal_ofReal]
    exact div_nonneg (sq_nonneg _) (by norm_num)
  have sub (i : Fin 3) : B i ⊆ D := by
    have eq := cell_inter L hh {i} ∅
    simpa [B,D,inter_eq_left] using eq
  have m (i : Fin 3) : MeasurableSet (B i) := cell_measurable .. 
  have rD : volume.real D = g 0 := by simpa [D] using realv ∅
  have rB (i : Fin 3) : volume.real (B i) = g 1 := by simpa [B] using realv {i}
  have rBB (i j : Fin 3) (hij : i ≠ j) : volume.real (B i ∩ B j) = g 2 := by
    simp [B, cell_inter L hh, realv, hij]
  have rBBB : volume.real (B 0 ∩ B 1 ∩ B 2) = g 3 := by
    simp [B, cell_inter L hh, realv]
  have vv {s : Set (ℝ×ℝ)} (hs : s ⊆ D) {t : ℝ} (e : volume.real s = t) :
      volume s = ENNReal.ofReal t := by
    rw [← e, ofReal_measureReal (measure_ne_top_of_subset hs (hf ∅))]
  refine ⟨strip L h,strip_convex L h,?_,?_,?_⟩
  · intro i
    apply vv (sdiff_subset : D \ B i ⊆ D)
    change volume.real (D \ B i) = _
    rw [measureReal_sdiff (sub i) (m i) (hf ∅), rD, rB]
  · intro i j hij
    apply vv (inter_subset_left.trans (sdiff_subset : D \ B i ⊆ D))
    change volume.real ((D \ B i) ∩ (D \ B j)) = _
    rw [two_deleted volume D _ _ (hf ∅) (sub i) (sub j) (m i) (m j),rD,rB,rB,rBB i j hij]
    dsimp [g]; ring
  · change _ = volume.real ((D \ B 0) ∩ (D \ B 1) ∩ (D \ B 2))
    rw [three_deleted volume D _ _ _ (hf ∅) (sub _) (sub _) (sub _) (m _) (m _) (m _),
      rD,rB,rB,rB,rBB 0 1 (by decide), rBB 0 2 (by decide), rBB 1 2 (by decide),rBBB]
    dsimp [g]; ring

end ConvexTriple
end

end ConvexWitnessAssembly

section ConvexAttainmentAssembly

namespace ConvexTriple
open OMA.S_mo_93008

private theorem attain_by {a b L h : ℝ} (hh : 0 ≤ h)
    (ea : a = kernelArea L h 0 - kernelArea L h 1)
    (eb : b = kernelArea L h 0 - 2*kernelArea L h 1 + kernelArea L h 2)
    (et : minValue a b = kernelArea L h 0 - 3*kernelArea L h 1 + 3*kernelArea L h 2 -
        kernelArea L h 3) : minValue a b ∈ tripleValues a b := by
  rw [et,ea,eb]
  exact attained_polynomial L h hh

private theorem kpos (L h : ℝ) (n : ℕ) (hp : 0 ≤ L-n*h) :
    kernelArea L h n = (L-n*h)^2/2 := by simp [kernelArea, max_eq_left hp]

private theorem kneg (L h : ℝ) (n : ℕ) (hp : L-n*h ≤ 0) :
    kernelArea L h n = 0 := by simp [kernelArea, max_eq_right hp]

theorem minValue_attained (a b : ℝ) (hb : 0 < b) (ha : b < a) :
    minValue a b ∈ tripleValues a b := by
  by_cases hmid : 3*b ≤ 2*a
  · let h := Real.sqrt b
    let L := a/h+h/2
    have hpos : 0<h := Real.sqrt_pos.mpr hb
    have hsq : h^2=b := Real.sq_sqrt hb.le
    have harr : a = L*h - h^2/2 := by
      dsimp [L]
      field_simp
      ring
    have h2 : 0 ≤ L-2*h := by
      apply nonneg_of_mul_nonneg_left (b:=h) _ hpos
      nlinarith
    have p0 := kpos L h 0 (by norm_num; linarith)
    have p1 := kpos L h 1 (by norm_num; linarith)
    have p2 := kpos L h 2 (by norm_num; linarith)
    apply attain_by hpos.le
    · rw [p0,p1]; norm_num; nlinarith
    · rw [p0,p1,p2]; norm_num; nlinarith
    · rw [p0,p1,p2]
      by_cases hlo : 5*b ≤ 2*a
      · have h3 : 0 ≤ L-3*h := by
          apply nonneg_of_mul_nonneg_left (b:=h) _ hpos
          nlinarith
        rw [kpos L h 3 (by exact_mod_cast h3), minValue, if_pos hlo]
        norm_num
        ring
      · have h3 : L-3*h ≤ 0 := by
          apply nonpos_of_mul_nonpos_left (b:=h) _ hpos
          nlinarith
        rw [kneg L h 3 (by exact_mod_cast h3), minValue, if_neg hlo, if_pos hmid,
          div_eq_iff (by positivity : 8*b ≠ 0), harr, ← hsq]
        norm_num
        ring
  · let L := Real.sqrt (2*(2*a-b))
    let d := Real.sqrt (2*(a-b))
    let h := L-d
    have hl : 0 < L := Real.sqrt_pos.mpr (by linarith)
    have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
    have sL : L^2 = 2*(2*a-b) := Real.sq_sqrt (by linarith)
    have sd : d^2 = 2*(a-b) := Real.sq_sqrt (by linarith)
    have hsep : 2*d ≤ L := by
      by_contra! ht
      nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < 2*d+L by linarith)]
    have hpos : 0 ≤ h := by dsimp [h]; linarith
    have p0 := kpos L h 0 (by norm_num; linarith)
    have p1 := kpos L h 1 (by norm_num; dsimp [h]; linarith)
    have p2 := kneg L h 2 (by norm_num; dsimp [h]; linarith)
    have p3 := kneg L h 3 (by norm_num; dsimp [h]; linarith)
    apply attain_by hpos
    · rw [p0,p1]; dsimp [h]; norm_num; nlinarith
    · rw [p0,p1,p2]; dsimp [h]; norm_num; nlinarith
    · rw [p0,p1,p2,p3,minValue,if_neg (by linarith),if_neg hmid]
      dsimp [h]; norm_num; nlinarith

end ConvexTriple

end ConvexAttainmentAssembly

section ConvexLowerAssembly

open MeasureTheory Set
namespace ConvexTriple
open OMA.S_mo_93008

theorem universal_lower {a b v : ℝ} (hb : 0 < b) (ha : b < a) (hv : v ∈ tripleValues a b) :
    max 0 (2*b-a) ≤ v := by
  rcases hv with ⟨A,hconv,harea,hpairs,rfl⟩
  let B := A 0 ∩ A 1
  let C := A 0 ∩ A 2
  have eB : volume B = ENNReal.ofReal b := hpairs 0 1 (by decide)
  have eC : volume C = ENNReal.ofReal b := hpairs 0 2 (by decide)
  have e₀ : volume.real (A 0) = a := by
    simp [measureReal_def, harea, (lt_trans hb ha).le]
  have fB : volume B ≠ ⊤ := by rw [eB]; finiteness
  have fC : volume C ≠ ⊤ := by rw [eC]; finiteness
  have f₀ : volume (A 0) ≠ ⊤ := by rw [harea]; finiteness
  have add := measureReal_union_add_inter₀ (μ:=volume) (s:=B) (t:=C)
    (((hconv 0).inter (hconv 2)).nullMeasurableSet _) fB fC
  have sub : B ∪ C ⊆ A 0 := Set.union_subset inter_subset_left inter_subset_left
  have le := measureReal_mono sub f₀
  have hi : B ∩ C = A 0 ∩ A 1 ∩ A 2 := by ext; simp [B,C,and_assoc,and_left_comm]
  rw [e₀] at le
  rw [hi] at add
  simp only [measureReal_def,eB,eC,ENNReal.toReal_ofReal hb.le] at add
  apply max_le (by positivity)
  change (volume (B ∪ C)).toReal ≤ a at le
  linarith

theorem middle_reformulation {a b v : ℝ} (hb : 0<b) (hlo : 2*a < 5*b) (hhi : 3*b ≤ 2*a) :
    minValue a b ≤ v ↔ (5*b-2*a)^2 ≤ 8*b*v := by
  rw [minValue, if_neg (not_le.mpr hlo), if_pos hhi, div_le_iff₀ (by positivity)]
  ring_nf

end ConvexTriple

end ConvexLowerAssembly

section ConvexOuterAssembly

open OMA.S_mo_93008
namespace ConvexTriple

theorem sharp_outer {a b : ℝ} (hb : 0 < b) (ha : b < a)
    (h : 5*b ≤ 2*a ∨ 2*a ≤ 3*b) : IsLeast (tripleValues a b) (minValue a b) := by
  refine ⟨minValue_attained a b hb ha, ?_⟩
  intro v hv
  have hl := universal_lower hb ha hv
  rcases h with h|h
  · rw [minValue, if_pos h]
    exact (le_max_left _ _).trans hl
  · have hn : ¬ 5*b ≤ 2*a := by linarith
    rw [minValue, if_neg hn]
    by_cases eqr : 3*b ≤ 2*a
    · rw [if_pos eqr]
      have e : 3*b=2*a := by linarith
      have E : (5*b-2*a)^2/(8*b) = 2*b-a := by
        apply (div_eq_iff (by positivity : 8*b≠0)).mpr
        linear_combination (norm := ring_nf) (3*b-2*a) * e
      rw [E]; exact (le_max_right _ _).trans hl
    · rw [if_neg eqr]; exact (le_max_right _ _).trans hl

end ConvexTriple

end ConvexOuterAssembly

section ConvexApproxAssembly

open Set MeasureTheory Filter Topology TopologicalSpace
namespace ConvexTriple

/-- A finite-vertex approximation from inside changes only a null set in its increasing limit. -/
theorem exists_finite_hulls_ae (A : Set (ℝ × ℝ)) (hc : Convex ℝ A) :
    ∃ v : ℕ → Finset (ℝ × ℝ),
      Monotone (fun n => convexHull ℝ (v n : Set (ℝ × ℝ))) ∧
      (∀ n, convexHull ℝ (v n : Set (ℝ × ℝ)) ⊆ A) ∧
      (⋃ n, convexHull ℝ (v n : Set (ℝ × ℝ))) =ᵐ[volume] A := by
  classical
  by_cases h : A.Nonempty
  · let _ : Nonempty A := h.to_subtype
    let f : ℕ → ℝ × ℝ := fun n => (denseSeq A n : A)
    let v : ℕ → Finset (ℝ × ℝ) := fun n => (Finset.range n).image f
    let P : ℕ → Set (ℝ × ℝ) := fun n => convexHull ℝ (v n : Set (ℝ × ℝ))
    have hm : Monotone P := by
      intro n m hnm
      apply convexHull_mono
      exact Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono hnm))
    have hs (n : ℕ) : P n ⊆ A := by
      apply convexHull_min _ hc
      rintro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact (denseSeq A i).property
    let U := ⋃ n, P n
    have hU : Convex ℝ U := hm.directed_le.convex_iUnion fun i => convex_convexHull ℝ _
    have hua : U ⊆ A := iUnion_subset hs
    have hcl : A ⊆ closure U := by
      intro a ha
      have hd := mem_closure_image (continuous_subtype_val.continuousAt (x:=(⟨a,ha⟩ : A)))
        (TopologicalSpace.denseRange_denseSeq A ⟨a,ha⟩)
      apply closure_mono _ hd
      rintro z ⟨y,⟨n,rfl⟩,rfl⟩
      apply mem_iUnion.mpr
      exact ⟨n+1, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),rfl⟩)⟩
    refine ⟨v,hm,hs, ?_⟩
    change U =ᵐ[volume] A
    have hae : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∉ frontier U := by
      rw [ae_iff]
      simpa using hU.addHaar_frontier volume
    filter_upwards [hae] with x hx
    apply propext
    constructor
    · exact fun hy => hua hy
    · intro hy
      by_contra hnot
      exact hx ⟨hcl hy,fun hi => hnot (show x ∈ U from interior_subset (s:=U) hi)⟩
  · rw [not_nonempty_iff_eq_empty] at h
    subst A
    exact ⟨fun _ => ∅,by simp [Monotone],by simp,by simp⟩

structure IncreasingApprox (s : Set (ℝ × ℝ)) where
  sets : ℕ → Set (ℝ × ℝ)
  mono : Monotone sets
  cover : (⋃ n, sets n) =ᵐ[volume] s

def IncreasingApprox.inter {s t : Set (ℝ × ℝ)} (A : IncreasingApprox s)
    (B : IncreasingApprox t) : IncreasingApprox (s ∩ t) where
  sets n := A.sets n ∩ B.sets n
  mono := fun _ _ h => inter_subset_inter (A.mono h) (B.mono h)
  cover := by
    have eqn : (⋃ n, A.sets n ∩ B.sets n) = (⋃ n, A.sets n) ∩ (⋃ n, B.sets n) := by
      ext x
      simp only [mem_iUnion,mem_inter_iff]
      constructor
      · rintro ⟨n,ha,hb⟩
        exact ⟨⟨n,ha⟩,n,hb⟩
      · rintro ⟨⟨n,ha⟩,m,hb⟩
        exact ⟨max n m,A.mono (le_max_left _ _) ha,B.mono (le_max_right _ _) hb⟩
    rw [eqn]
    exact ae_eq_set_inter A.cover B.cover

theorem IncreasingApprox.volumeReal_tendsto {s : Set (ℝ × ℝ)}
    (A : IncreasingApprox s) (hf : volume s ≠ ⊤) :
    Tendsto (fun n => volume.real (A.sets n)) atTop (𝓝 (volume.real s)) := by
  have h := tendsto_measure_iUnion_atTop (μ := (volume : Measure (ℝ × ℝ))) A.mono
  rw [measure_congr A.cover] at h
  exact (ENNReal.tendsto_toReal hf).comp h

end ConvexTriple

end ConvexApproxAssembly

section ConvexSevenAreasAssembly

open Set MeasureTheory Filter Topology
namespace ConvexTriple

/-- Three single areas, three opposite pair areas, then the common area. -/
noncomputable def sevenAreas (A B C : Set (ℝ × ℝ)) : Fin 7 → ℝ :=
  ![volume.real A, volume.real B, volume.real C,
    volume.real (B ∩ C), volume.real (C ∩ A), volume.real (A ∩ B), volume.real (A ∩ B ∩ C)]

theorem all_convex_of_finite_hulls (S : Set (Fin 7 → ℝ)) (closed : IsClosed S)
    (poly : ∀ u v w : Finset (ℝ × ℝ),
      sevenAreas (convexHull ℝ (u : Set (ℝ × ℝ))) (convexHull ℝ (v : Set (ℝ × ℝ)))
        (convexHull ℝ (w : Set (ℝ × ℝ))) ∈ S)
    {A B C : Set (ℝ × ℝ)} (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤) :
    sevenAreas A B C ∈ S := by
  obtain ⟨u,mu,_,eu⟩ := exists_finite_hulls_ae A ca
  obtain ⟨v,mv,_,ev⟩ := exists_finite_hulls_ae B cb
  obtain ⟨w,mw,_,ew⟩ := exists_finite_hulls_ae C cc
  let P : IncreasingApprox A := ⟨_,mu,eu⟩
  let Q : IncreasingApprox B := ⟨_,mv,ev⟩
  let R : IncreasingApprox C := ⟨_,mw,ew⟩
  have ltAB : volume (A ∩ B) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left fa
  have ltBC : volume (B ∩ C) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left fb
  have ltCA : volume (C ∩ A) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left fc
  have ltABC : volume (A ∩ B ∩ C) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left ltAB
  have limit : Tendsto (fun n => sevenAreas (P.sets n) (Q.sets n) (R.sets n))
      atTop (𝓝 (sevenAreas A B C)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact P.volumeReal_tendsto fa
    · exact Q.volumeReal_tendsto fb
    · exact R.volumeReal_tendsto fc
    · exact (Q.inter R).volumeReal_tendsto ltBC
    · exact (R.inter P).volumeReal_tendsto ltCA
    · exact (P.inter Q).volumeReal_tendsto ltAB
    · exact ((P.inter Q).inter R).volumeReal_tendsto ltABC
  exact closed.mem_of_tendsto limit (Eventually.of_forall fun n => poly (u n) (v n) (w n))

/-- The generalized area inequality in seven coordinates. -/
def sharpSeven (z : Fin 7 → ℝ) : Prop :=
  Real.sqrt (min (min (z 3) (z 4)) (z 5)) ≤ Real.sqrt (2*z 6) +
    Real.sqrt (2*(z 0+z 1+z 2-2*(z 3+z 4+z 5)+3*z 6)/3)

theorem sharpSeven_closed : IsClosed {z | sharpSeven z} := by
  unfold sharpSeven
  apply isClosed_le <;> fun_prop

theorem sharpSeven_of_polygons (poly : ∀ u v w : Finset (ℝ × ℝ),
    sharpSeven (sevenAreas (convexHull ℝ (u : Set (ℝ × ℝ))) (convexHull ℝ (v : Set (ℝ × ℝ)))
      (convexHull ℝ (w : Set (ℝ × ℝ))))) {A B C : Set (ℝ × ℝ)}
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤) :
    sharpSeven (sevenAreas A B C) :=
  all_convex_of_finite_hulls _ sharpSeven_closed poly ca cb cc fa fb fc

end ConvexTriple

end ConvexSevenAreasAssembly

section ConvexEarSumAssembly

namespace ConvexTriple
open scoped BigOperators

-- Local width bound in expanded form, after replacing the petal by a lower bound.
theorem ear_expand {h ρ p l r w u v S T : ℝ}
    (hρ : 0 ≤ h * ρ) (hp : h * ρ ≤ p) (hST : 0 ≤ S + T)
    (hc : (l + r - w) * (p + S + T) ≤ (1 + u + v)^2)
    (hid : (l+r) * (S+T) ≥ (u+v)^2) :
    h * ρ * (l + r - w) ≤ 1 + 2*(u+v) + w*(S+T) := by
  have hh : (l + r - w) * (h*ρ + S + T) ≤ (1+u+v)^2 := by
    rcases le_total 0 (l+r-w) with hpos | hneg
    · exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hpos) hc
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)) (sq_nonneg _)
  nlinarith only [hh, hid]

theorem ear_scalar {h S M Ω : ℝ} (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hΩ : Ω ≤ 3) (hq : 3 ≤ M - Ω)
    (hmain : h*(M-Ω) ≤ 3+2*Real.sqrt (2*S*M)+2*S) :
    1+h ≤ 2*(1+Real.sqrt (S/3))^2 := by
  let x := M-Ω
  change 3 ≤ x at hq
  change h*x ≤ _ at hmain
  have hm : M ≤ x+3 := by dsimp [x]; linarith
  have hs : 0 ≤ 2*S*M := by positivity
  have hs' : 0 ≤ S/3 := by positivity
  have hquad : 3*M ≤ 2*x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2*x+3 by linarith) (sub_nonneg.mpr hq)]
  have hsqrt : Real.sqrt (2*S*M) ≤ 2*x*Real.sqrt (S/3) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hs, mul_pow, Real.sq_sqrt hs']
    nlinarith [mul_nonneg hS (sub_nonneg.mpr hquad)]
  have h' : h ≤ 1+4*Real.sqrt (S/3)+2*S/3 := by
    apply (mul_le_mul_iff_left₀ (by linarith : 0 < x)).mp
    nlinarith [mul_nonneg hS (sub_nonneg.mpr hq)]
  nlinarith [Real.sq_sqrt hs']

theorem ear_lower_middle {a b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hlo : 2*a < 5*b) (hhi : 3*b ≤ 2*a) (hl : 0 ≤ a-2*b+c)
    (h : Real.sqrt b ≤ Real.sqrt (2*c) + Real.sqrt (2*(a-2*b+c))) :
    (5*b-2*a)^2 ≤ 8*b*c := by
  rcases le_total b (2*c) with hlarge | hsmall
  · have h' : (5*b-2*a)^2 ≤ (2*b)^2 := by
      apply (sq_le_sq₀ (by linarith) (by positivity)).mpr
      linarith
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hlarge)]
  · have r : Real.sqrt (2*c) ≤ Real.sqrt b := Real.sqrt_le_sqrt hsmall
    have hh := (sq_le_sq₀ (sub_nonneg.mpr r) (Real.sqrt_nonneg _)).mpr (sub_le_iff_le_add.mpr (by linarith : Real.sqrt b ≤ Real.sqrt (2*(a-2*b+c))+Real.sqrt (2*c)))
    rw [sub_sq, Real.sq_sqrt hb.le, Real.sq_sqrt (by positivity : 0 ≤ 2*c),
      Real.sq_sqrt (by positivity : 0 ≤ 2*(a-2*b+c))] at hh
    have hsize : 5*b-2*a ≤ 2*Real.sqrt b*Real.sqrt (2*c) := by linarith
    have hg := (sq_le_sq₀ (show 0≤5*b-2*a by linarith) (by positivity)).2 hsize
    rw [mul_pow, mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt (by positivity : 0 ≤ 2*c)] at hg
    linarith

end ConvexTriple

namespace ConvexTriple
open scoped BigOperators

/-- The variables L,R are square roots of the two reciprocal ratios divided by their
respective inner triangle areas; t is the square root of each corner-triangle area. -/
theorem ear_weighted {ι : Type*} [Fintype ι] (next : Equiv.Perm ι)
    (ρ L R w t : ι → ℝ) (h : ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hρ' : ∀ i, ρ i ≤ 1) (hw : ∀ i, w i ≤ 1)
    (hweight : ∑ i, ρ i = 3)
    (hq : 3 ≤ ∑ i, (2*(ρ i*R i)*(ρ (next i)*L (next i)) - ρ i^2*w i))
    (he : ∀ i, h * ρ i * (L i^2+R i^2-w i) ≤
      1+2*(t i*L i+t (next i)*R i)+w i*(t i^2+t (next i)^2)) :
    1+h ≤ 2*(1+Real.sqrt ((∑ i, t i^2)/3))^2 := by
  classical
  let a := fun i => ρ i*L i
  let b := fun i => ρ i*R i
  let M := (∑ i, a i^2) + ∑ i, b i^2
  let Ω := ∑ i, ρ i^2*w i
  let S := ∑ i, t i^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hΩ : Ω ≤ 3 := by
    rw [←hweight]
    apply Finset.sum_le_sum
    intro i _
    calc
      ρ i^2*w i ≤ ρ i^2*1 := mul_le_mul_of_nonneg_left (hw i) (sq_nonneg _)
      _ ≤ ρ i := by nlinarith [mul_nonneg (hρ i) (sub_nonneg.mpr (hρ' i))]
  have ham : ∑ i, 2*b i*a (next i) ≤ M := by
    calc
      _ ≤ ∑ i, (b i^2 + a (next i)^2) := Finset.sum_le_sum fun i _ => by
        nlinarith [sq_nonneg (b i-a (next i))]
      _ = M := by
        rw [Finset.sum_add_distrib, Equiv.sum_comp next (fun i => a i^2)]
        dsimp only [M]
        ring
  have hqc : 3 ≤ M-Ω := by
    rw [Finset.sum_sub_distrib] at hq
    change 3 ≤ (∑ i, 2*b i*a (next i))-Ω at hq
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ)
    (Finset.univ : Finset (ι ⊕ ι)) (Sum.elim a b) (Sum.elim t (fun i => t (next i)))
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hcs
  rw [Equiv.sum_comp next (fun i => t i^2)] at hcs
  change ((∑ i, a i*t i)+(∑ i, b i*t (next i)))^2 ≤ M*(S+S) at hcs
  have hcross : (∑ i, a i*t i)+(∑ i, b i*t (next i)) ≤ Real.sqrt (2*S*M) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hcs])
  have hl (i : ι) : h * ((a i^2+b i^2)-ρ i^2*w i) ≤
      ρ i+2*(a i*t i+b i*t (next i))+(t i^2+t (next i)^2) := by
    have hprod : ρ i*w i ≤ 1 := calc
      _ ≤ ρ i*1 := mul_le_mul_of_nonneg_left (hw i) (hρ i)
      _ ≤ 1 := by simpa using hρ' i
    have hlast := mul_le_mul_of_nonneg_right hprod
      (show 0 ≤ t i^2+t (next i)^2 by positivity)
    have hl' := mul_le_mul_of_nonneg_left (he i) (hρ i)
    dsimp only [a,b]
    nlinarith only [hl', hlast]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  simp only [←Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [Equiv.sum_comp next (fun i => t i^2), hweight] at hsum
  change h*(M-Ω) ≤ 3+2*((∑ i, a i*t i)+(∑ i, b i*t (next i)))+(S+S) at hsum
  exact ear_scalar hS hM hΩ hqc (by linarith)

end ConvexTriple

namespace ConvexTriple

theorem ear_denormalize {b c S : ℝ} (hc : 0 < c)
    (h : b/c ≤ 2*(1+Real.sqrt ((S/c)/3))^2) :
    Real.sqrt b ≤ Real.sqrt (2*c)+Real.sqrt (2*(S/3)) := by
  have hs : Real.sqrt c * Real.sqrt ((S/c)/3) = Real.sqrt (S/3) := by
    rw [←Real.sqrt_mul hc.le]
    congr 1
    field_simp
  have hb' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2), Real.sqrt_sq (by positivity)] at hb'
  calc
    Real.sqrt b = Real.sqrt c * Real.sqrt (b/c) := by
      rw [←Real.sqrt_mul hc.le]
      congr 1
      field_simp
    _ ≤ Real.sqrt c*(Real.sqrt 2*(1+Real.sqrt ((S/c)/3))) :=
      mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),
        Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
      linear_combination Real.sqrt 2 * hs

end ConvexTriple

namespace ConvexTriple

theorem ear_reciprocal_pair {q D : ℝ} (hq : 0 < q) (hD : 0 < D) :
    Real.sqrt (q/D) * Real.sqrt ((1/q)/D) = 1/D := by
  rw [←Real.sqrt_mul (by positivity)]
  have : q/D*((1/q)/D) = (1/D)^2 := by field_simp
  rw [this, Real.sqrt_sq (by positivity)]

theorem ear_of_local_chord {h ρ p L R w t u : ℝ}
    (hρ : 0 ≤ h*ρ) (hp : h*ρ ≤ p)
    (hc : (L^2+R^2-w)*(p+t^2+u^2) ≤ (1+t*L+u*R)^2) :
    h*ρ*(L^2+R^2-w) ≤ 1+2*(t*L+u*R)+w*(t^2+u^2) := by
  apply ear_expand hρ hp (by positivity) (by nlinarith only [hc])
  nlinarith only [sq_nonneg (t*R-u*L)]

end ConvexTriple

end ConvexEarSumAssembly

section ConvexRegisteredAssembly

open Set MeasureTheory
namespace ConvexTriple
open OMA.S_mo_93008

def finiteTripleBound : Prop := ∀ u v w : Finset (ℝ × ℝ),
    sharpSeven (sevenAreas (convexHull ℝ (u : Set (ℝ × ℝ))) (convexHull ℝ (v : Set (ℝ × ℝ)))
      (convexHull ℝ (w : Set (ℝ × ℝ))))

theorem registered_of_finite_sharp (poly : finiteTripleBound) (a b : ℝ) (hb : 0 < b) (ha : b < a) :
    IsLeast (tripleValues a b) (minValue a b) := by
  by_cases outer : 5*b ≤ 2*a ∨ 2*a ≤ 3*b
  · exact sharp_outer hb ha outer
  push Not at outer
  refine ⟨minValue_attained a b hb ha,?_⟩
  intro t ht
  have lower := universal_lower hb ha ht
  have hzero : 0 ≤ t := (le_max_left _ _).trans lower
  have he : 0 ≤ a-2*b+t := by linarith [(le_max_right (0:ℝ) (2*b-a)).trans lower]
  obtain ⟨A,hc,hs,hp,ht⟩ := ht
  have hfin (i) : volume (A i) ≠ ⊤ := by rw [hs]; finiteness
  have hg := sharpSeven_of_polygons poly (hc 0) (hc 1) (hc 2) (hfin 0) (hfin 1) (hfin 2)
  have hs' (i) : volume.real (A i)=a := by simp [measureReal_def,hs,(hb.trans ha).le]
  have hp' (i j) (u : i ≠ j) : volume.real (A i ∩ A j)=b := by
    simp [measureReal_def,hp i j u,hb.le]
  change Real.sqrt (min (min (volume.real (A 1 ∩ A 2)) (volume.real (A 2 ∩ A 0)))
      (volume.real (A 0 ∩ A 1))) ≤ Real.sqrt (2*volume.real (A 0∩A 1∩A 2)) +
      Real.sqrt (2*(volume.real (A 0)+volume.real (A 1)+volume.real (A 2)-
        2*(volume.real (A 1∩A 2)+volume.real (A 2∩A 0)+volume.real (A 0∩A 1))+
        3*volume.real (A 0∩A 1∩A 2))/3) at hg
  change t = volume.real (A 0 ∩ A 1 ∩ A 2) at ht
  rw [hs',hs',hs',hp' 1 2 (by decide),hp' 2 0 (by decide),hp' 0 1 (by decide),←ht] at hg
  simp only [min_self] at hg
  rw [show 2*(a+a+a-2*(b+b+b)+3*t)/3=2*(a-2*b+t) by ring] at hg
  have hh := ear_lower_middle hb hzero outer.1 outer.2.le he hg
  rw [minValue,if_neg (not_le_of_gt outer.1),if_pos outer.2.le]
  apply (div_le_iff₀ (by positivity : 0 < 8*b)).mpr
  linarith

end ConvexTriple

end ConvexRegisteredAssembly

section ConvexSteinerBaseAssembly

open Set MeasureTheory Filter Topology
namespace ConvexTriple
namespace Steiner

abbrev Plane := ℝ × ℝ
def secV (A : Set Plane) (x : ℝ) : Set ℝ := (fun y => (x,y)) ⁻¹' A
def flow (s : ℝ) (A : Set Plane) : Set Plane :=
  {p | ∃ y ∈ secV A p.1, ∃ z ∈ secV A p.1, p.2 = (1-s)*y-s*z}

theorem secV_convex {A : Set Plane} (h : Convex ℝ A) (x : ℝ) : Convex ℝ (secV A x) := by
  intro a ha b hb u v hu hv huv
  have hp := h (show (x,a) ∈ A from ha) (show (x,b) ∈ A from hb) hu hv huv
  have he : u • (x,a) + v • (x,b) = (x, u • a+v • b) := by
    apply Prod.ext
    · change u*x+v*x=x
      linear_combination x*huv
    · rfl
  rw [he] at hp
  exact hp

theorem secV_compact {A : Set Plane} (h : IsCompact A) (x : ℝ) : IsCompact (secV A x) := by
  have eqn : secV A x = Prod.snd '' (A ∩ {p : Plane | p.1=x}) := by
    ext y
    constructor
    · intro hy
      exact ⟨(x,y),⟨hy,rfl⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨hab,hx⟩,rfl⟩
      change a=x at hx
      exact hx ▸ hab
  rw [eqn]
  exact (h.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

theorem flow_convex {A : Set Plane} (h : Convex ℝ A) (s : ℝ) : Convex ℝ (flow s A) := by
  rintro ⟨x,y⟩ ⟨a,ha,b,hb,hy⟩ ⟨z,w⟩ ⟨c,hc,d,hd,hw⟩ u v hu hv huv
  change y=(1-s)*a-s*b at hy
  change w=(1-s)*c-s*d at hw
  refine ⟨u*a+v*c,h ha hc hu hv huv,u*b+v*d,h hb hd hu hv huv,?_⟩
  change u*y+v*w=_
  rw [hy,hw]
  ring

theorem graph_compact {A : Set Plane} (ka : IsCompact A) :
    IsCompact {p : ℝ × Plane | p.1∈Icc 0 (1/2:ℝ) ∧ p.2∈flow p.1 A} := by
  let D : Set (Plane × Plane) := (A ×ˢ A) ∩ {q | q.1.1=q.2.1}
  let F : ℝ × (Plane × Plane) → ℝ × Plane := fun q =>
    (q.1, q.2.1.1, (1-q.1)*q.2.1.2 - q.1*q.2.2.2)
  have hk : IsCompact D :=
    (ka.prod ka).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  have eqn : {p : ℝ × Plane | p.1∈Icc 0 (1/2:ℝ) ∧ p.2∈flow p.1 A} =
      F '' (Icc 0 (1/2:ℝ) ×ˢ D) := by
    ext p
    rcases p with ⟨s,x,y⟩
    constructor
    · rintro ⟨hs,a,ha,b,hb,hy⟩
      exact ⟨(s,(x,a),(x,b)),⟨hs,⟨ha,hb⟩,rfl⟩,by simpa [F] using hy.symm⟩
    · rintro ⟨⟨s,⟨x,a⟩,⟨z,b⟩⟩,⟨hs,⟨ha,hb⟩,hx⟩,heq⟩
      rw [← heq]
      change x=z at hx
      subst z
      exact ⟨hs,a,ha,b,hb,rfl⟩
  rw [eqn]
  exact (isCompact_Icc.prod hk).image (by dsimp [F]; fun_prop)

theorem flow_compact {A : Set Plane} (ka : IsCompact A) {s : ℝ}
    (hs : s∈Icc 0 (1/2:ℝ)) : IsCompact (flow s A) := by
  let G : Set (ℝ × Plane) := {p | p.1 ∈ Icc 0 (1/2:ℝ) ∧ p.2 ∈ flow p.1 A}
  have eqn : flow s A = Prod.snd '' (G ∩ {p : ℝ × Plane | p.1=s}) := by
    ext y
    constructor
    · intro hy
      exact ⟨(s,y),⟨⟨hs,hy⟩,rfl⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨⟨_,hab⟩,ha⟩,rfl⟩
      change a=s at ha
      exact ha ▸ hab
  rw [eqn]
  exact ((graph_compact ka).inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

theorem flow_zero (A : Set Plane) : flow 0 A = A := by
  ext p
  rcases p with ⟨x,y⟩
  constructor
  · rintro ⟨a,ha,b,hb,hy⟩
    have h : y=a := by simpa using hy
    exact h ▸ ha
  · intro h
    exact ⟨y,h,y,h,by simp⟩

theorem secV_interval {A : Set Plane} (ka : IsCompact A) (ca : Convex ℝ A) (x : ℝ)
    (hn : (secV A x).Nonempty) : ∃ l r : ℝ, l≤r ∧ secV A x=Icc l r := by
  obtain ⟨l,hl⟩ := (secV_compact ka x).exists_isLeast hn
  obtain ⟨r,hr⟩ := (secV_compact ka x).exists_isGreatest hn
  exact ⟨l,r,hl.2 hr.1, Subset.antisymm (fun _ hy => ⟨hl.2 hy,hr.2 hy⟩) ((secV_convex ca x).ordConnected.out hl.1 hr.1)⟩

end Steiner
end ConvexTriple

end ConvexSteinerBaseAssembly

section ConvexSteinerAreaAssembly

open Set MeasureTheory
namespace ConvexTriple.Steiner

theorem flow_mono {A B : Set Plane} (h : A ⊆ B) (s : ℝ) : flow s A ⊆ flow s B := by
  rintro p ⟨a,ha,b,hb,hp⟩
  exact ⟨a,h ha,b,h hb,hp⟩

private theorem sec_flow_interval {A : Set Plane} (ca : Convex ℝ A)
    {s x l r : ℝ} (hs : s∈Icc 0 (1/2:ℝ)) (hlr : l≤r) (h : secV A x=Icc l r) :
    secV (flow s A) x = Icc ((1-s)*l-s*r) ((1-s)*r-s*l) := by
  have hs1 : 0≤1-s := by linarith [hs.2]
  have hl : l∈secV A x := h.symm ▸ left_mem_Icc.mpr hlr
  have hr : r∈secV A x := h.symm ▸ right_mem_Icc.mpr hlr
  have hL : (1-s)*l-s*r∈secV (flow s A) x := ⟨l,hl,r,hr,rfl⟩
  have hR : (1-s)*r-s*l∈secV (flow s A) x := ⟨r,hr,l,hl,rfl⟩
  refine Subset.antisymm ?_ ((secV_convex (flow_convex ca s) x).ordConnected.out hL hR)
  rintro y ⟨a,ha,b,hb,he⟩
  change a∈secV A x at ha
  change b∈secV A x at hb
  change y=(1-s)*a-s*b at he
  rw [h] at ha hb
  rw [he]
  exact ⟨sub_le_sub (mul_le_mul_of_nonneg_left ha.1 hs1) (mul_le_mul_of_nonneg_left hb.2 hs.1),
    sub_le_sub (mul_le_mul_of_nonneg_left ha.2 hs1) (mul_le_mul_of_nonneg_left hb.1 hs.1)⟩

theorem flow_volume {A : Set Plane} (ka : IsCompact A) (ca : Convex ℝ A) {s : ℝ}
    (hs : s∈Icc 0 (1/2:ℝ)) : volume (flow s A) = volume A := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (flow_compact ka hs).measurableSet,
    Measure.prod_apply ka.measurableSet]
  apply lintegral_congr
  intro x
  change volume (secV (flow s A) x)=volume (secV A x)
  by_cases n : (secV A x).Nonempty
  · obtain ⟨l,r,hlr,h⟩ := secV_interval ka ca x n
    rw [sec_flow_interval ca hs hlr h,h,Real.volume_Icc,Real.volume_Icc]
    congr 1
    ring
  · have n' : ¬(secV (flow s A) x).Nonempty := by
      rintro ⟨y,a,ha,b,hb,he⟩
      exact n ⟨a,ha⟩
    simp [not_nonempty_iff_eq_empty.mp n,not_nonempty_iff_eq_empty.mp n']

theorem flow_pair_volume {A B : Set Plane} (ka : IsCompact A) (kb : IsCompact B)
    (ca : Convex ℝ A) (cb : Convex ℝ B) {s : ℝ} (hs : s∈Icc 0 (1/2:ℝ)) :
    volume (A ∩ B) ≤ volume (flow s A ∩ flow s B) := by
  rw [← flow_volume (ka.inter kb) (ca.inter cb) hs]
  exact measure_mono (subset_inter (flow_mono inter_subset_left s) (flow_mono inter_subset_right s))

end ConvexTriple.Steiner

end ConvexSteinerAreaAssembly

section ConvexSteinerContactAssembly

open Set MeasureTheory Filter Topology
namespace ConvexTriple.Steiner

private theorem centered_of_between {A : Set Plane} (c : Convex ℝ A) {p q : Plane} {x : ℝ}
    (hp : p∈A) (hq : q∈A) (hx : x ∈ uIcc p.1 q.1) : (x,0) ∈ flow (1/2) A := by
  let L := LinearMap.fst ℝ ℝ ℝ
  have hl : x∈L '' A := (c.linear_image L).ordConnected.uIcc_subset ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ hx
  obtain ⟨⟨u,y⟩,hy,he⟩ := hl
  change u=x at he
  subst u
  exact ⟨y,hy,y,hy,by ring⟩

private theorem center_contact {A B C : Set Plane} (ca : Convex ℝ A) (cb : Convex ℝ B)
    (cc : Convex ℝ C) (ab : (A ∩ B).Nonempty) (bc : (B ∩ C).Nonempty) (ac : (C ∩ A).Nonempty) :
    (flow (1/2) A ∩ flow (1/2) B ∩ flow (1/2) C).Nonempty := by
  obtain ⟨a,ha,hb⟩ := ab
  obtain ⟨b,hb',hc⟩ := bc
  obtain ⟨c,hc',ha'⟩ := ac
  let x := max (min a.1 b.1) (min (max a.1 b.1) c.1)
  have h : x ∈ uIcc a.1 b.1 ∧ x ∈ uIcc b.1 c.1 ∧ x ∈ uIcc c.1 a.1 := by
    simp only [x, uIcc, mem_Icc, min_def,max_def]
    split_ifs <;> grind
  exact ⟨(x,0),⟨centered_of_between ca ha' ha h.2.2, centered_of_between cb hb hb' h.1⟩,
    centered_of_between cc hc hc' h.2.1⟩

private theorem persist_between {A : Set Plane} (ca : Convex ℝ A) {t x l r y : ℝ}
    (hl : (x,l)∈flow t A) (hr : (x,r)∈flow t A) (hy : l<y) (hy' : y<r) :
    ∀ᶠ s in 𝓝 t, (x,y) ∈ flow s A := by
  obtain ⟨a,ha,b,hb,he⟩ := hl
  obtain ⟨d,hd,e,he',hf⟩ := hr
  change l=(1-t)*a-t*b at he
  change r=(1-t)*d-t*e at hf
  have ct (a b : ℝ) : Continuous (fun s : ℝ => (1-s)*a-s*b) := by fun_prop
  have hL : ∀ᶠ s in 𝓝 t, (1-s)*a-s*b<y :=
    Filter.Tendsto.eventually_lt_const (by simpa only [← he] using hy) (ct a b).continuousAt
  have hR : ∀ᶠ s in 𝓝 t, y<(1-s)*d-s*e :=
    Filter.Tendsto.eventually_const_lt (by simpa only [← hf] using hy') (ct d e).continuousAt
  filter_upwards [hL,hR] with s hs hr
  have left : (1-s)*a-s*b ∈ secV (flow s A) x := ⟨a,ha,b,hb,rfl⟩
  have right : (1-s)*d-s*e ∈ secV (flow s A) x := ⟨d,hd,e,he',rfl⟩
  exact (secV_convex (flow_convex ca s) x).ordConnected.out left right ⟨hs.le,hr.le⟩

/-- An initially hollow pairwise-intersecting triple has a first contact of zero area. -/
theorem first_contact {A B C : Set Plane} (ka : IsCompact A) (kb : IsCompact B) (kc : IsCompact C)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (ab : (A ∩ B).Nonempty) (bc : (B ∩ C).Nonempty) (ac : (C ∩ A).Nonempty)
    (empty : A ∩ B ∩ C = ∅) : ∃ t∈Icc 0 (1/2:ℝ),
    (flow t A ∩ flow t B ∩ flow t C).Nonempty ∧ volume (flow t A ∩ flow t B ∩ flow t C)=0 := by
  let G (D : Set Plane) := {q : ℝ × Plane | q.1∈Icc 0 (1/2:ℝ) ∧ q.2∈flow q.1 D}
  let J := G A ∩ G B ∩ G C
  have kJ : IsCompact J := ((graph_compact ka).inter (graph_compact kb)).inter (graph_compact kc)
  obtain ⟨p,⟨pa,pb⟩,pc⟩ := center_contact ca cb cc ab bc ac
  have hi : (1/2:ℝ)∈Icc 0 (1/2:ℝ) := ⟨by norm_num,le_rfl⟩
  have nJ : J.Nonempty := ⟨(1/2,p),⟨⟨hi,pa⟩,⟨hi,pb⟩⟩,⟨hi,pc⟩⟩
  obtain ⟨⟨t,z⟩,⟨⟨⟨ht,za⟩,⟨_,zb⟩⟩,⟨_,zc⟩⟩,hm⟩ :=
    kJ.exists_isMinOn nJ continuous_fst.continuousOn
  change t∈Icc 0 (1/2:ℝ) at ht
  have pos : 0<t := by
    rcases ht.1.lt_or_eq with h|h
    · exact h
    · subst t
      have hz : z ∈ flow 0 A ∩ flow 0 B ∩ flow 0 C := ⟨⟨za,zb⟩,zc⟩
      simp only [flow_zero,empty,mem_empty_iff_false] at hz
  refine ⟨t,ht,⟨z,⟨za,zb⟩,zc⟩,?_⟩
  let U := flow t A ∩ flow t B ∩ flow t C
  change volume U=0
  have kU : IsCompact U := ((flow_compact ka ht).inter (flow_compact kb ht)).inter (flow_compact kc ht)
  have no_two (x l r : ℝ) (hl : l ∈ secV U x) (hr : r ∈ secV U x) (hle : l<r) : False := by
    let y := (l+r)/2
    have hY : l<y := by dsimp [y]; linarith
    have hY' : y<r := by dsimp [y]; linarith
    have ha := persist_between ca hl.1.1 hr.1.1 hY hY'
    have hb := persist_between cb hl.1.2 hr.1.2 hY hY'
    have hc := persist_between cc hl.2 hr.2 hY hY'
    have hn : ∀ᶠ s in 𝓝 t, 0<s := lt_mem_nhds pos
    have hn' : ∀ᶠ s in 𝓝[<] t, 0<s ∧ (x,y)∈flow s A ∧ (x,y)∈flow s B ∧ (x,y)∈flow s C :=
      (hn.and (ha.and (hb.and hc))).filter_mono nhdsWithin_le_nhds
    have hl' : ∀ᶠ s in 𝓝[<] t, s<t := self_mem_nhdsWithin
    obtain ⟨s,⟨hs,ha,hb,hc⟩,hlt⟩ := (hn'.and hl').exists
    have hs' : s∈Icc 0 (1/2:ℝ) := ⟨hs.le,hlt.le.trans ht.2⟩
    have hmem : (s,x,y)∈J := ⟨⟨⟨hs',ha⟩,⟨hs',hb⟩⟩,⟨hs',hc⟩⟩
    exact hlt.not_ge (isMinOn_iff.mp hm _ hmem)
  rw [Measure.volume_eq_prod,Measure.prod_apply kU.measurableSet]
  have zvol (x : ℝ) : volume (secV U x)=0 := by
    apply Set.Subsingleton.measure_zero
    intro l hl r hr
    exact le_antisymm (le_of_not_gt (no_two x r l hr hl)) (le_of_not_gt (no_two x l r hl hr))
  simp_rw [show ∀ x : ℝ, volume (Prod.mk x ⁻¹' U)=0 from zvol]
  simp

end ConvexTriple.Steiner

end ConvexSteinerContactAssembly

section ConvexNonemptyAssembly

open Set MeasureTheory Filter Topology Metric
namespace ConvexTriple

noncomputable def PositivePolygonSharp : Prop :=
  ∀ u v w : Finset (ℝ × ℝ),
    let A := convexHull ℝ (u : Set (ℝ × ℝ))
    let B := convexHull ℝ (v : Set (ℝ × ℝ))
    let C := convexHull ℝ (w : Set (ℝ × ℝ))
    0 < volume.real (A ∩ B ∩ C) → sharpSeven (sevenAreas A B C)

theorem sharp_of_positive_core (poly : PositivePolygonSharp) {A B C : Set (ℝ × ℝ)}
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤)
    (hpos : 0 < volume.real (A ∩ B ∩ C)) : sharpSeven (sevenAreas A B C) := by
  let S : Set (Fin 7 → ℝ) := {z | sharpSeven z} ∪ {z | z 6 ≤ 0}
  have hcl : IsClosed S := sharpSeven_closed.union (isClosed_le (continuous_apply _) continuous_const)
  have step (u v w : Finset (ℝ × ℝ)) :
      sevenAreas (convexHull ℝ (u : Set (ℝ × ℝ))) (convexHull ℝ (v : Set (ℝ × ℝ)))
        (convexHull ℝ (w : Set (ℝ × ℝ))) ∈ S := by
    by_cases h : 0 < volume.real (convexHull ℝ (u : Set (ℝ × ℝ)) ∩ convexHull ℝ (v : Set (ℝ × ℝ))
        ∩ convexHull ℝ (w : Set (ℝ × ℝ)))
    · exact Or.inl (poly u v w h)
    · exact Or.inr (le_of_not_gt h)
  rcases all_convex_of_finite_hulls S hcl step ca cb cc fa fb fc with h|h
  · exact h
  · exact (not_le_of_gt hpos h).elim

private structure OuterApprox (s : Set (ℝ × ℝ)) where
  sets : ℕ → Set (ℝ × ℝ)
  anti : Antitone sets
  compact : ∀ n, IsCompact (sets n)
  core : (⋂ n, sets n) = s

private noncomputable def thRad (n : ℕ) : ℝ := 1/(n+1 : ℝ)

private noncomputable def closedOuter {s : Set (ℝ × ℝ)} (h : IsCompact s) : OuterApprox s where
  sets n := cthickening (thRad n) s
  anti := by
    intro i j hij
    apply cthickening_mono _ _
    unfold thRad
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  compact _ := h.cthickening
  core := by
    apply Subset.antisymm
    · intro x hx
      rw [←h.isClosed.closure_eq, mem_closure_iff_infEDist_zero]
      have lim : Tendsto (fun n => ENNReal.ofReal (thRad n)) atTop (𝓝 0) := by
        simpa [thRad,Function.comp_def] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
      apply le_antisymm _ (by positivity)
      exact ge_of_tendsto lim (Eventually.of_forall fun n => mem_cthickening_iff.mp (mem_iInter.mp hx n))
    · exact subset_iInter fun _ => self_subset_cthickening _

private def OuterApprox.inter {s t : Set (ℝ × ℝ)} (A : OuterApprox s) (B : OuterApprox t) :
    OuterApprox (s ∩ t) where
  sets n := A.sets n ∩ B.sets n
  anti := fun _ _ h => inter_subset_inter (A.anti h) (B.anti h)
  compact n := (A.compact n).inter (B.compact n)
  core := by
    calc
      _ = (⋂ n, A.sets n) ∩ (⋂ n, B.sets n) := by ext x; simp [forall_and]
      _ = _ := congrArg₂ (· ∩ ·) A.core B.core

private theorem OuterApprox.limit {s : Set (ℝ × ℝ)} (A : OuterApprox s) (hs : IsCompact s) :
    Tendsto (fun n => volume.real (A.sets n)) atTop (𝓝 (volume.real s)) := by
  have h := tendsto_measure_iInter_atTop (μ:=(volume : Measure (ℝ × ℝ)))
    (fun n => (A.compact n).measurableSet.nullMeasurableSet) A.anti
    ⟨0,(A.compact 0).measure_lt_top.ne⟩
  rw [A.core] at h
  exact (ENNReal.tendsto_toReal hs.measure_lt_top.ne).comp h

/-- Thickening proves the generalized estimate even for a singleton or segment common core. -/
theorem sharp_of_nonempty_core (poly : PositivePolygonSharp) {A B C : Set (ℝ × ℝ)}
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (ka : IsCompact A) (kb : IsCompact B) (kc : IsCompact C)
    (hp : (A ∩ B ∩ C).Nonempty) : sharpSeven (sevenAreas A B C) := by
  obtain ⟨p,⟨pa,pb⟩,pc⟩ := hp
  let P := closedOuter ka
  let Q := closedOuter kb
  let R := closedOuter kc
  have lim : Tendsto (fun n => sevenAreas (P.sets n) (Q.sets n) (R.sets n))
      atTop (𝓝 (sevenAreas A B C)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact P.limit ka
    · exact Q.limit kb
    · exact R.limit kc
    · exact (Q.inter R).limit (kb.inter kc)
    · exact (R.inter P).limit (kc.inter ka)
    · exact (P.inter Q).limit (ka.inter kb)
    · exact ((P.inter Q).inter R).limit ((ka.inter kb).inter kc)
  apply sharpSeven_closed.mem_of_tendsto lim
  apply Eventually.of_forall
  intro n
  apply sharp_of_positive_core poly (ca.cthickening _) (cb.cthickening _) (cc.cthickening _)
    (P.compact n).measure_lt_top.ne (Q.compact n).measure_lt_top.ne (R.compact n).measure_lt_top.ne
  have hrad : 0 < thRad n := by unfold thRad; positivity
  have inc : closedBall p (thRad n) ⊆ P.sets n ∩ Q.sets n ∩ R.sets n :=
    subset_inter (subset_inter (closedBall_subset_cthickening pa _) (closedBall_subset_cthickening pb _))
      (closedBall_subset_cthickening pc _)
  have h0 : 0 < volume (P.sets n ∩ Q.sets n ∩ R.sets n) :=
    (measure_closedBall_pos volume p hrad).trans_le (measure_mono inc)
  exact ENNReal.toReal_pos h0.ne' (measure_ne_top_of_subset
    (inter_subset_left.trans inter_subset_left) (P.compact n).measure_lt_top.ne)

end ConvexTriple

end ConvexNonemptyAssembly

section ConvexAllCoresAssembly

open Set MeasureTheory
namespace ConvexTriple
open Steiner

private theorem hollow_estimate {A B C : Set Plane} (ka : IsCompact A) (kb : IsCompact B)
    (kc : IsCompact C) (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (pos : PositivePolygonSharp) (he : A ∩ B ∩ C = ∅) : sharpSeven (sevenAreas A B C) := by
  let m := min (min (volume.real (B ∩ C)) (volume.real (C ∩ A))) (volume.real (A ∩ B))
  change Real.sqrt m ≤ _
  by_cases hzero : m ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hzero]
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have b0 : 0 < m := lt_of_not_ge hzero
  have b1 : (B∩C).Nonempty := nonempty_of_measureReal_ne_zero
    (b0.trans_le ((min_le_left _ _).trans (min_le_left _ _))).ne'
  have b2 : (C∩A).Nonempty := nonempty_of_measureReal_ne_zero
    (b0.trans_le ((min_le_left _ _).trans (min_le_right _ _))).ne'
  have b3 : (A∩B).Nonempty := nonempty_of_measureReal_ne_zero (b0.trans_le (min_le_right _ _)).ne'
  obtain ⟨s,hs,common,vol0⟩ := first_contact ka kb kc ca cb cc b3 b1 b2 he
  let A' := flow s A
  let B' := flow s B
  let C' := flow s C
  have h := sharp_of_nonempty_core pos (flow_convex ca s) (flow_convex cb s) (flow_convex cc s)
    (flow_compact ka hs) (flow_compact kb hs) (flow_compact kc hs) common
  have i1 : volume.real (B∩C) ≤ volume.real (B'∩C') :=
    ENNReal.toReal_mono ((flow_compact kb hs).inter (flow_compact kc hs)).measure_lt_top.ne
      (flow_pair_volume kb kc cb cc hs)
  have i2 : volume.real (C∩A) ≤ volume.real (C'∩A') :=
    ENNReal.toReal_mono ((flow_compact kc hs).inter (flow_compact ka hs)).measure_lt_top.ne
      (flow_pair_volume kc ka cc ca hs)
  have i3 : volume.real (A∩B) ≤ volume.real (A'∩B') :=
    ENNReal.toReal_mono ((flow_compact ka hs).inter (flow_compact kb hs)).measure_lt_top.ne
      (flow_pair_volume ka kb ca cb hs)
  have j1 : volume.real A'=volume.real A := congrArg ENNReal.toReal (flow_volume ka ca hs)
  have j2 : volume.real B'=volume.real B := congrArg ENNReal.toReal (flow_volume kb cb hs)
  have j3 : volume.real C'=volume.real C := congrArg ENNReal.toReal (flow_volume kc cc hs)
  have j4 : volume.real (A'∩B'∩C')=0 := by simp [Measure.real, A',B',C',vol0]
  change Real.sqrt (min (min (volume.real (B'∩C')) (volume.real (C'∩A'))) (volume.real (A'∩B'))) ≤
    Real.sqrt (2*volume.real (A'∩B'∩C')) + Real.sqrt (2*(volume.real A'+volume.real B'+volume.real C'-
      2*(volume.real (B'∩C')+volume.real (C'∩A')+volume.real (A'∩B'))+3*volume.real (A'∩B'∩C'))/3) at h
  change Real.sqrt m ≤ Real.sqrt (2*volume.real (A∩B∩C))+
    Real.sqrt (2*(volume.real A+volume.real B+volume.real C-
    2*(volume.real (B∩C)+volume.real (C∩A)+volume.real (A∩B))+3*volume.real (A∩B∩C))/3)
  rw [j1,j2,j3,j4] at h
  rw [he,measureReal_empty]
  apply (Real.sqrt_le_sqrt (min_le_min (min_le_min i1 i2) i3)).trans
  apply h.trans
  apply add_le_add le_rfl
  apply Real.sqrt_le_sqrt
  linarith

/-- Positive-area polygon triples suffice for arbitrary finite-area convex triples. -/
theorem sharp_of_positive_polygons (pos : PositivePolygonSharp) {A B C : Set (ℝ × ℝ)}
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤) :
    sharpSeven (sevenAreas A B C) := by
  refine sharpSeven_of_polygons (fun u v w => ?_) ca cb cc fa fb fc
  let A := convexHull ℝ (u : Set (ℝ × ℝ))
  let B := convexHull ℝ (v : Set (ℝ × ℝ))
  let C := convexHull ℝ (w : Set (ℝ × ℝ))
  have ka : IsCompact A := u.finite_toSet.isCompact_convexHull ℝ
  have kb : IsCompact B := v.finite_toSet.isCompact_convexHull ℝ
  have kc : IsCompact C := w.finite_toSet.isCompact_convexHull ℝ
  by_cases h : (A∩B∩C).Nonempty
  · exact sharp_of_nonempty_core pos (convex_convexHull ..) (convex_convexHull ..)
      (convex_convexHull ..) ka kb kc h
  · exact hollow_estimate ka kb kc (convex_convexHull ..) (convex_convexHull ..)
      (convex_convexHull ..) pos (not_nonempty_iff_eq_empty.mp h)

end ConvexTriple

end ConvexAllCoresAssembly

section ConvexRegisteredPositiveAssembly

open Set MeasureTheory
namespace ConvexTriple
open OMA.S_mo_93008

theorem registered_of_positive_sharp (poly : PositivePolygonSharp) (a b : ℝ)
    (hb : 0 < b) (ha : b < a) : IsLeast (tripleValues a b) (minValue a b) :=
  registered_of_finite_sharp (fun u v w =>
    sharp_of_positive_polygons poly (convex_convexHull ..) (convex_convexHull ..)
      (convex_convexHull ..) (u.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne
      (v.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne
      (w.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne) a b hb ha

end ConvexTriple

end ConvexRegisteredPositiveAssembly

section ConvexFiniteCoreAssembly

open Set MeasureTheory
namespace ConvexTriple

theorem translated_hull_halfplanes (V : Finset Plane) {z : Plane}
    (hz : z∈interior (convexHull ℝ (V:Set Plane))) :
    ∃ N : Finset Plane, ∀ x : Plane, x∈convexHull ℝ (V:Set Plane) ↔
      ∀ i∈N, coordinateForm i (x-z) ≤ 1 := by
  classical
  let e := AffineEquiv.constVAdd ℝ Plane (-z)
  let A := convexHull ℝ (V:Set Plane)
  let W := V.image e
  have img : e '' A = convexHull ℝ (W:Set Plane) := by
    change e.toAffineMap '' convexHull ℝ (V:Set Plane)=_
    rw [AffineMap.image_convexHull]
    simp [W]
  have iz : (0:Plane) ∈ interior (e '' A) := by
    let h := Homeomorph.addLeft (-z)
    change (0:Plane)∈interior (h '' A)
    rw [←h.image_interior]
    exact ⟨z,hz,by change -z+z=0; abel⟩
  rw [img] at iz
  obtain ⟨N,hN⟩ := hull_finite_halfplanes W iz
  rw [←img] at hN
  refine ⟨N,fun x => ?_⟩
  have iff : x∈A ↔ e x∈planePolar (N:Set Plane) := by
    rw [←hN]
    constructor
    · exact fun h => mem_image_of_mem e h
    · rintro ⟨y,hy,he⟩
      exact e.injective he ▸ hy
  have he : e x=x-z := by change -z+x=x-z; abel
  simpa only [he,planePolar,Finset.mem_coe,mem_ofPred_eq] using iff

/-- The positive central intersection of finite convex hulls is the hull of its finite
set of extreme vertices, in the original coordinate system. -/
theorem finite_hull_core_extreme (u v w : Finset Plane) :
    let A := convexHull ℝ (u:Set Plane)
    let B := convexHull ℝ (v:Set Plane)
    let C := convexHull ℝ (w:Set Plane)
    0<volume.real (A∩B∩C) →
    ∃ U : Finset Plane, A∩B∩C=convexHull ℝ (U:Set Plane) ∧ ∀ x∈U, x∈(A∩B∩C).extremePoints ℝ := by
  classical
  intro A B C hpos
  let T := A∩B∩C
  have ca : Convex ℝ A := convex_convexHull ..
  have cb : Convex ℝ B := convex_convexHull ..
  have cc : Convex ℝ C := convex_convexHull ..
  have ct : Convex ℝ T := (ca.inter cb).inter cc
  have kt : IsCompact T := ((u.finite_toSet.isCompact_convexHull ℝ).inter
    (v.finite_toSet.isCompact_convexHull ℝ)).inter (w.finite_toSet.isCompact_convexHull ℝ)
  have pos : volume T ≠ 0 := fun h => by simp [Measure.real,show volume (A∩B∩C)=0 from h] at hpos
  obtain ⟨z,hz⟩ : (interior T).Nonempty := nonempty_of_measure_ne_zero
    (by rwa [measure_interior_of_null_frontier (ct.addHaar_frontier volume)])
  obtain ⟨P,p⟩ := translated_hull_halfplanes u (interior_mono (inter_subset_left.trans inter_subset_left) hz)
  obtain ⟨Q,q⟩ := translated_hull_halfplanes v (interior_mono (inter_subset_left.trans inter_subset_right) hz)
  obtain ⟨R,r⟩ := translated_hull_halfplanes w (interior_mono inter_subset_right hz)
  let N := P∪Q∪R
  let f (i:N) := coordinateForm i.val
  let b (i:N) := 1+f i z
  have repr : T=planePoly f b := by
    ext x
    change (x∈convexHull ℝ (u:Set Plane) ∧ x∈convexHull ℝ (v:Set Plane)) ∧
      x∈convexHull ℝ (w:Set Plane) ↔ ∀ i:N, coordinateForm i.val x ≤ 1+coordinateForm i.val z
    rw [p x,q x,r x]
    simp only [map_sub,sub_le_iff_le_add]
    constructor
    · rintro ⟨⟨hp,hq⟩,hr⟩ ⟨i,hi⟩
      simp only [N,Finset.mem_union] at hi
      rcases hi with (h|h)|h
      · exact hp i h
      · exact hq i h
      · exact hr i h
    · intro h
      refine ⟨⟨fun i hi => h ⟨i,?_⟩,fun i hi => h ⟨i,?_⟩⟩,fun i hi => h ⟨i,?_⟩⟩
      all_goals simp [N,hi]
  have hf : (T.extremePoints ℝ).Finite := repr ▸ poly_finite_extreme f b
  refine ⟨hf.toFinset,?_,fun x hx => hf.mem_toFinset.mp hx⟩
  rw [Finite.coe_toFinset]
  have gen := closure_convexHull_extremePoints kt ct
  rw [(hf.isCompact_convexHull ℝ).isClosed.closure_eq] at gen
  exact gen.symm

end ConvexTriple

end ConvexFiniteCoreAssembly

section ConvexHullCoverAssembly

open Set
namespace ConvexTriple

private abbrev Plane_ConvexHullCover := ℝ × ℝ

private theorem plane_basis_line {v : Plane_ConvexHullCover} (hv : v ≠ 0) (y : Plane_ConvexHullCover) :
    ∃ s t : ℝ, y = s • v + t • ((-v.2, v.1) : Plane_ConvexHullCover) := by
  have h : v.1^2+v.2^2 ≠ 0 := by
    intro hz
    apply hv
    apply Prod.ext
    · change v.1 = 0
      nlinarith [sq_nonneg v.2, sq_nonneg v.1]
    · change v.2 = 0
      nlinarith [sq_nonneg v.2, sq_nonneg v.1]
  refine ⟨(y.1*v.1+y.2*v.2)/(v.1^2+v.2^2),
    (y.2*v.1-y.1*v.2)/(v.1^2+v.2^2), ?_⟩
  apply Prod.ext
  · change _ = _ * v.1 + _ * -v.2
    field_simp [h]
    all_goals ring
  · change _ = _ * v.2 + _ * v.1
    field_simp [h]
    all_goals ring

private def midVal (a b c : ℝ) := max (min a b) (min (max a b) c)

private theorem midVal_spec (a b c : ℝ) :
    (min a b ≤ midVal a b c ∧ midVal a b c ≤ max a b) ∧
    (min b c ≤ midVal a b c ∧ midVal a b c ≤ max b c) ∧
    (min c a ≤ midVal a b c ∧ midVal a b c ≤ max c a) ∧
    (midVal a b c=a ∨ midVal a b c=b ∨ midVal a b c=c) := by
  unfold midVal
  simp only [min_def, max_def]
  split_ifs <;> grind

private theorem positive_affine_between {a b m u t : ℝ}
    (hm : min a b ≤ m ∧ m ≤ max a b)
    (ha : 0 < u+t*a) (hb : 0 < u+t*b) : 0 < u+t*m := by
  rcases le_total 0 t with ht|ht
  · have h : 0 < u+t*(min a b) := by
      rcases le_total a b with h|h
      · simpa only [min_eq_left h] using ha
      · simpa only [min_eq_right h] using hb
    exact h.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hm.1 ht) u)
  · have h : 0 < u+t*(max a b) := by
      rcases le_total a b with h|h
      · simpa only [max_eq_right h] using hb
      · simpa only [max_eq_left h] using ha
    exact h.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hm.2 ht) u)

private theorem normal_separator {A : Set Plane_ConvexHullCover} {x p : Plane_ConvexHullCover}
    (ha : Convex ℝ A) (cl : IsClosed A) (hx : x ∉ A) (hp : p ∈ A) :
    ∃ f : StrongDual ℝ Plane_ConvexHullCover, f (p-x)=1 ∧ ∀ y ∈ A, 0<f (y-x) := by
  obtain ⟨f,u,hu,h⟩ := geometric_hahn_banach_point_closed ha cl hx
  have hpos : 0<f (p-x) := by simpa only [map_sub, sub_pos] using hu.trans (h p hp)
  refine ⟨(f (p-x))⁻¹ • f, ?_, ?_⟩
  · change (f (p-x))⁻¹ * f (p-x)=1
    exact inv_mul_cancel₀ hpos.ne'
  · intro y hy
    change 0 < (f (p-x))⁻¹ * f (y-x)
    exact mul_pos (inv_pos.mpr hpos) (by simpa only [map_sub, sub_pos] using hu.trans (h y hy))

/-- For a planar triple sharing a point, the hull of its pair intersections is covered by the triple. -/
theorem hull_pairwise_subset_union (A B C : Set (ℝ × ℝ))
    (ha : Convex ℝ A) (hb : Convex ℝ B) (hc : Convex ℝ C)
    (hca : IsClosed A) (hcb : IsClosed B) (hcc : IsClosed C)
    (hp : (A ∩ B ∩ C).Nonempty) :
    convexHull ℝ ((A ∩ B) ∪ (B ∩ C) ∪ (C ∩ A)) ⊆ A ∪ B ∪ C := by
  rcases hp with ⟨p, ⟨pa,pb⟩,pc⟩
  intro x hx
  by_contra hx'
  simp only [mem_union, not_or] at hx'
  obtain ⟨F,hF,FA⟩ := normal_separator ha hca hx'.1.1 pa
  obtain ⟨G,hG,GB⟩ := normal_separator hb hcb hx'.1.2 pb
  obtain ⟨H,hH,HC⟩ := normal_separator hc hcc hx'.2 pc
  let v : Plane_ConvexHullCover := p-x
  let w : Plane_ConvexHullCover := (-v.2,v.1)
  have hv : v ≠ 0 := by
    intro eq
    change F v = 1 at hF
    simp [eq] at hF
  obtain ⟨hab,hbc,hca',hor⟩ := midVal_spec (F w) (G w) (H w)
  obtain ⟨M,hM,hw⟩ : ∃ M : StrongDual ℝ Plane_ConvexHullCover, M v=1 ∧ M w=midVal (F w) (G w) (H w) := by
    rcases hor with h|h|h
    · exact ⟨F,hF,h.symm⟩
    · exact ⟨G,hG,h.symm⟩
    · exact ⟨H,hH,h.symm⟩
  have subset : ((A ∩ B) ∪ (B ∩ C) ∪ (C ∩ A)) ⊆ {y | M x < M y} := by
    intro y hy
    obtain ⟨u,t,hy'⟩ := plane_basis_line hv (y-x)
    change y-x=u • v+t • w at hy'
    have calcN (N : StrongDual ℝ Plane_ConvexHullCover) (hn : N v=1) :
        N (y-x)=u+t*(N w) := by rw [hy', map_add, map_smul, map_smul, hn]; simp
    have hm : 0<M (y-x) := by
      rw [calcN M hM, hw]
      rcases hy with ((h|h)|h)
      · apply positive_affine_between hab
        · simpa only [←calcN F hF] using FA y h.1
        · simpa only [←calcN G hG] using GB y h.2
      · apply positive_affine_between hbc
        · simpa only [←calcN G hG] using GB y h.1
        · simpa only [←calcN H hH] using HC y h.2
      · apply positive_affine_between hca'
        · simpa only [←calcN H hH] using HC y h.1
        · simpa only [←calcN F hF] using FA y h.2
    simpa only [map_sub, sub_pos, mem_ofPred_eq] using hm
  exact (lt_irrefl (M x)) (convexHull_min subset (convex_halfSpace_gt M.toLinearMap.isLinear (M x)) hx)

end ConvexTriple

end ConvexHullCoverAssembly

section ConvexHullClippingAssembly

open Set
namespace ConvexTriple

noncomputable def pairwiseHull (A B C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ ((A ∩ B) ∪ (B ∩ C) ∪ (C ∩ A))

theorem pairwiseHull_clip (A B C : Set (ℝ × ℝ))
    (ha : Convex ℝ A) (hb : Convex ℝ B) (hc : Convex ℝ C)
    (hca : IsClosed A) (hcb : IsClosed B) (hcc : IsClosed C)
    (hp : (A ∩ B ∩ C).Nonempty) :
    let K := pairwiseHull A B C
    (A ∩ K ∩ (B ∩ K) = A ∩ B) ∧ (B ∩ K ∩ (C ∩ K) = B ∩ C) ∧
    (C ∩ K ∩ (A ∩ K) = C ∩ A) ∧
    ((A ∩ K) ∪ (B ∩ K) ∪ (C ∩ K) = K) := by
  dsimp only
  have u := hull_pairwise_subset_union A B C ha hb hc hca hcb hcc hp
  have k : (A ∩ B) ∪ (B ∩ C) ∪ (C ∩ A) ⊆ pairwiseHull A B C := subset_convexHull _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · exact fun h => ⟨h.1.1,h.2.1⟩
    · exact fun h => ⟨⟨h.1,k (Or.inl (Or.inl h))⟩,h.2,k (Or.inl (Or.inl h))⟩
  · ext x
    constructor
    · exact fun h => ⟨h.1.1,h.2.1⟩
    · exact fun h => ⟨⟨h.1,k (Or.inl (Or.inr h))⟩,h.2,k (Or.inl (Or.inr h))⟩
  · ext x
    constructor
    · exact fun h => ⟨h.1.1,h.2.1⟩
    · exact fun h => ⟨⟨h.1,k (Or.inr h)⟩,h.2,k (Or.inr h)⟩
  · ext x
    constructor
    · rintro ((h|h)|h) <;> exact h.2
    · intro hx
      rcases u hx with (h|h)|h
      · exact Or.inl (Or.inl ⟨h,hx⟩)
      · exact Or.inl (Or.inr ⟨h,hx⟩)
      · exact Or.inr ⟨h,hx⟩

theorem sole_clip_subset {α : Type*} (A B C K : Set α) :
    (A ∩ K) \ ((B ∩ K) ∪ (C ∩ K)) ⊆ A \ (B ∪ C) := by
  rintro x ⟨⟨ha,hk⟩,h⟩
  refine ⟨ha, ?_⟩
  rintro (hb|hc)
  · exact h (Or.inl ⟨hb,hk⟩)
  · exact h (Or.inr ⟨hc,hk⟩)

theorem sole_enlarge_subset {α : Type*} {A B C A' B' C' K : Set α}
    (hK : K ⊆ A ∪ B ∪ C) (hA' : A' ⊆ K) (hB : B ⊆ B') (hC : C ⊆ C') :
    A' \ (B' ∪ C') ⊆ A \ (B ∪ C) := by
  rintro x ⟨ha',out⟩
  have nbc : x ∉ B ∪ C := by
    rintro (h|h)
    · exact out (Or.inl (hB h))
    · exact out (Or.inr (hC h))
  rcases hK (hA' ha') with (h|h)|h
  · exact ⟨h,nbc⟩
  · exact (nbc (Or.inl h)).elim
  · exact (nbc (Or.inr h)).elim

theorem flatten_set_identities {α : Type*} {A B C A' : Set α}
    (ha : A' ⊆ A) (hloss : A \ A' ⊆ B ∩ C) :
    A' \ (B ∪ C) = A \ (B ∪ C) ∧
    B \ (A' ∪ C) = B \ (A ∪ C) ∧
    C \ (A' ∪ B) = C \ (A ∪ B) ∧
    (A ∩ B ∩ C) \ (A' ∩ B ∩ C) = A \ A' ∧
    (A ∩ B) \ (A' ∩ B) = A \ A' ∧
    (A ∩ C) \ (A' ∩ C) = A \ A' := by
  have localRule (x : α) : (x ∈ A' → x ∈ A) ∧ ((x ∈ A ∧ x ∉ A') → x ∈ B ∧ x ∈ C) :=
    ⟨fun h => ha h, fun h => hloss h⟩
  repeat' apply And.intro
  all_goals
    ext x
    have h := localRule x
    simp only [mem_sdiff, mem_union, mem_inter_iff] at *
    tauto

end ConvexTriple

end ConvexHullClippingAssembly

section ConvexSoleAreasAssembly

open Set MeasureTheory
namespace ConvexTriple

theorem sole_area_formula {A B C : Set (ℝ × ℝ)}
    (ma : NullMeasurableSet A volume) (mb : NullMeasurableSet B volume)
    (mc : NullMeasurableSet C volume) (fa : volume A ≠ ⊤) :
    volume.real (A \ (B ∪ C)) =
        volume.real A-volume.real (A ∩ B)-volume.real (A ∩ C)+volume.real (A ∩ B ∩ C) := by
  have hAB := measure_ne_top_of_subset (t:= A ∩ B) inter_subset_left fa
  have hAC := measure_ne_top_of_subset (t:= A ∩ C) inter_subset_left fa
  have h := measureReal_inter_add_sdiff₀ (μ:=volume) (s:=A) (mb.union mc) fa
  have g := measureReal_union_add_inter₀ (μ:=volume) (s:=A ∩ B) (t:=A ∩ C)
    (ma.inter mc) hAB hAC
  have eqn : (A ∩ B) ∩ (A ∩ C) = A ∩ B ∩ C := by
    ext x
    simp [and_assoc, and_left_comm]
  rw [eqn] at g
  rw [inter_union_distrib_left] at h
  linarith

theorem total_sole_area_formula {A B C : Set (ℝ × ℝ)}
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤) :
    volume.real (A \ (B ∪ C)) + volume.real (B \ (C ∪ A)) + volume.real (C \ (A ∪ B)) =
      volume.real A+volume.real B+volume.real C-
      2*(volume.real (B ∩ C)+volume.real (C ∩ A)+volume.real (A ∩ B))+
      3*volume.real (A ∩ B ∩ C) := by
  have hA := ca.nullMeasurableSet volume
  have hB := cb.nullMeasurableSet volume
  have hC := cc.nullMeasurableSet volume
  calc
    _ = (volume.real A - volume.real (A ∩ B) - volume.real (A ∩ C) + volume.real (A ∩ B ∩ C))
        + (volume.real B - volume.real (B ∩ C) - volume.real (B ∩ A) + volume.real (B ∩ C ∩ A))
        + (volume.real C - volume.real (C ∩ A) - volume.real (C ∩ B) + volume.real (C ∩ A ∩ B)) := by
      rw [sole_area_formula hA hB hC fa, sole_area_formula hB hC hA fb, sole_area_formula hC hA hB fc]
    _ = _ := by
      simp only [inter_left_comm,inter_comm]
      ring

end ConvexTriple

end ConvexSoleAreasAssembly

section ConvexAreaTransportAssembly

open Set MeasureTheory
namespace ConvexTriple

private abbrev V := ℝ × ℝ
noncomputable def soleTotal (A B C : Set V) : ℝ :=
  volume.real (A \ (B ∪ C))+volume.real (B \ (C ∪ A))+volume.real (C \ (A ∪ B))
noncomputable def lensMin (A B C : Set V) : ℝ :=
  min (min (volume.real (B ∩ C)) (volume.real (C ∩ A))) (volume.real (A ∩ B))

theorem sharp_iff_sole {A B C : Set V} (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤) :
    sharpSeven (sevenAreas A B C) ↔ Real.sqrt (lensMin A B C) ≤ 
      Real.sqrt (2*volume.real (A∩B∩C))+Real.sqrt (2*soleTotal A B C/3) := by
  unfold soleTotal
  rw [total_sole_area_formula ca cb cc fa fb fc]
  rfl

/-- The difference between the two radical terms can only grow when a common cap is removed. -/
theorem sqrt_cap_loss {c m δ : ℝ} (hc : 0 ≤ c) (hm : c ≤ m) (hd : 0 ≤ δ) :
    Real.sqrt (m+δ)-Real.sqrt m ≤ Real.sqrt (2*(c+δ))-Real.sqrt (2*c) := by
  have hu : 0 ≤ m := hc.trans hm
  have hmc := Real.sqrt_le_sqrt hm
  have hδ := Real.sqrt_le_sqrt (show c ≤ c+δ by linarith)
  have hmul := mul_nonneg (sub_nonneg.mpr hmc) (sub_nonneg.mpr hδ)
  have hle : Real.sqrt (m+δ) ≤ Real.sqrt m+(Real.sqrt (c+δ)-Real.sqrt c) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hδ))).mp
    nlinarith [Real.sq_sqrt (add_nonneg hu hd), Real.sq_sqrt hu, Real.sq_sqrt hc,
      Real.sq_sqrt (add_nonneg hc hd)]
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)),Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
  have one : 1 ≤ Real.sqrt 2 := by norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr hδ)]

theorem soleTotal_mono {A B C D E F : Set V}
    (ha : D \ (E ∪ F) ⊆ A \ (B ∪ C)) (hb : E \ (F ∪ D) ⊆ B \ (C ∪ A))
    (hc : F \ (D ∪ E) ⊆ C \ (A ∪ B)) (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤)
    (fc : volume C ≠ ⊤) : soleTotal D E F ≤ soleTotal A B C :=
  add_le_add (add_le_add (measureReal_mono ha (measure_ne_top_of_subset sdiff_subset fa))
    (measureReal_mono hb (measure_ne_top_of_subset sdiff_subset fb)))
    (measureReal_mono hc (measure_ne_top_of_subset sdiff_subset fc))

theorem lensMin_mono {A B C D E F : Set V} (ha : A ⊆ D) (hb : B ⊆ E) (hc : C ⊆ F)
    (fd : volume D ≠ ⊤) (fe : volume E ≠ ⊤) (ff : volume F ≠ ⊤) :
    lensMin A B C ≤ lensMin D E F :=
  min_le_min (min_le_min
    (measureReal_mono (inter_subset_inter hb hc) (measure_ne_top_of_subset inter_subset_left fe))
    (measureReal_mono (inter_subset_inter hc ha) (measure_ne_top_of_subset inter_subset_left ff)))
    (measureReal_mono (inter_subset_inter ha hb) (measure_ne_top_of_subset inter_subset_left fd))

/-- Pass a shape with larger pairs and fewer singly covered points back to the input triple. -/
theorem sharp_sole_transfer {A B C D E F : Set V}
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (cd : Convex ℝ D) (ce : Convex ℝ E) (cf : Convex ℝ F)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤)
    (fd : volume D ≠ ⊤) (fe : volume E ≠ ⊤) (ff : volume F ≠ ⊤)
    (pair : lensMin A B C ≤ lensMin D E F) (sole : soleTotal D E F ≤ soleTotal A B C)
    (triple : volume.real (D∩E∩F) ≤ volume.real (A∩B∩C)) :
    sharpSeven (sevenAreas D E F) → sharpSeven (sevenAreas A B C) := by
  rw [sharp_iff_sole ca cb cc fa fb fc,sharp_iff_sole cd ce cf fd fe ff]
  intro h
  apply (Real.sqrt_le_sqrt pair).trans (h.trans _)
  exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))

end ConvexTriple

end ConvexAreaTransportAssembly

section ConvexShaveAssembly

open Set MeasureTheory
namespace ConvexTriple
private abbrev Vp := ℝ × ℝ

/-- Trimming one body by a cap contained in both other bodies preserves the desired implication. -/
theorem sharp_of_common_shave {A B C D : Set Vp}
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C) (cd : Convex ℝ D)
    (md : MeasurableSet D) (mb : MeasurableSet B) (mc : MeasurableSet C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤)
    (sub : D ⊆ A) (cap : A \ D ⊆ B ∩ C) :
    sharpSeven (sevenAreas D B C) → sharpSeven (sevenAreas A B C) := by
  have fd := measure_ne_top_of_subset sub fa
  let δ := volume.real (A \ D)
  have hd : 0 ≤ δ := measureReal_nonneg
  obtain ⟨sA,sB,sC,ht,hAB,hAC⟩ := flatten_set_identities sub cap
  have sole : soleTotal D B C=soleTotal A B C := by
    unfold soleTotal
    rw [sA,union_comm C D,union_comm C A,sB,sC]
  have tr : volume.real (A∩B∩C) = volume.real (D∩B∩C)+δ := by
    have h := congrArg volume.real ht
    rw [measureReal_sdiff (inter_subset_inter_left C (inter_subset_inter_left B sub))
      ((md.inter mb).inter mc) (measure_ne_top_of_subset (inter_subset_left.trans inter_subset_left) fa)] at h
    dsimp [δ]; linarith
  have ab : volume.real (A∩B) = volume.real (D∩B)+δ := by
    have h := congrArg volume.real hAB
    rw [measureReal_sdiff (inter_subset_inter_left B sub) (md.inter mb)
      (measure_ne_top_of_subset inter_subset_left fa)] at h
    dsimp [δ]; linarith
  have ac : volume.real (C∩A) = volume.real (C∩D)+δ := by
    have h := congrArg volume.real hAC
    rw [measureReal_sdiff (inter_subset_inter_left C sub) (md.inter mc)
      (measure_ne_top_of_subset inter_subset_left fa)] at h
    dsimp [δ]; rw [inter_comm C A,inter_comm C D]; linarith
  have ml : lensMin A B C ≤ lensMin D B C+δ := by
    unfold lensMin
    rw [ab,ac]
    simp only [min_def]
    split_ifs <;> linarith
  have cm : volume.real (D∩B∩C) ≤ lensMin D B C := by
    refine le_min (le_min ?_ ?_) ?_
    · exact measureReal_mono (fun _ h => ⟨h.1.2,h.2⟩) (measure_ne_top_of_subset inter_subset_left fb)
    · exact measureReal_mono (fun _ h => ⟨h.2,h.1.1⟩) (measure_ne_top_of_subset inter_subset_left fc)
    · exact measureReal_mono inter_subset_left (measure_ne_top_of_subset inter_subset_left fd)
  rw [sharp_iff_sole cd cb cc fd fb fc,sharp_iff_sole ca cb cc fa fb fc,← sole,tr]
  intro h
  have capRad := sqrt_cap_loss (measureReal_nonneg (μ:=volume) (s:=D∩B∩C)) cm hd
  linarith [Real.sqrt_le_sqrt ml]

end ConvexTriple

end ConvexShaveAssembly

section ConvexRemoveVertexAssembly

open Set MeasureTheory
namespace ConvexTriple
private abbrev Vh := ℝ × ℝ

/-- A chord separating one named vertex deletes it from the finite hull whenever its trace is
already generated by the remaining vertices. -/
theorem trim_hull_vertex {S : Set Vh} (hn : S.Nonempty) (q : Vh) (f : Vh →ₗ[ℝ] ℝ)
    (k : ℝ) (below : f q < k) (retain : S ⊆ {x | k ≤ f x})
    (trace : ∀ x ∈ convexHull ℝ (insert q S), f x=k → x∈convexHull ℝ S) :
    convexHull ℝ (insert q S) ∩ {x | k ≤ f x} = convexHull ℝ S := by
  let T := convexHull ℝ (insert q S)
  let R := convexHull ℝ S
  have cvR : Convex ℝ R := convex_convexHull ..
  have cvT : Convex ℝ T := convex_convexHull ..
  have rH : R ⊆ {x | k ≤ f x} := convexHull_min retain (convex_halfSpace_ge f.isLinear k)
  have rt : R ⊆ T := convexHull_mono (subset_insert q S)
  apply Subset.antisymm _ (subset_inter rt rH)
  rintro x ⟨xt,xh⟩
  change k ≤ f x at xh
  change x ∈ convexHull ℝ (insert q S) at xt
  rw [convexHull_insert hn,mem_convexJoin] at xt
  obtain ⟨u,hu,y,yr,a,b,ha,hb,hab,he⟩ := xt
  have uq : u=q := hu
  subst u
  let F : ℝ →ᵃ[ℝ] Vh := AffineMap.lineMap q y
  have hx : F b=x := by rw [← he]; simp only [F,AffineMap.lineMap_apply_module]; rw [show 1-b=a by linarith]
  have hf (t : ℝ) : f (F t)=f q+t*(f y-f q) := by
    simp only [F,AffineMap.lineMap_apply_module,map_add,map_smul,smul_eq_mul]
    ring
  have yH : k ≤ f y := rH yr
  have G : 0 < f y-f q := by linarith
  let t := (k-f q)/(f y-f q)
  have small : t ≤ b := by
    apply (div_le_iff₀ G).mpr
    rw [←hx,hf] at xh
    linarith
  have tpos : 0 ≤ t := (div_pos (sub_pos.mpr below) G).le
  have b1 : b ≤ 1 := by linarith
  have qT : q∈T := subset_convexHull ℝ _ (mem_insert q S)
  have yT : y∈T := rt yr
  have zT : F t∈T := by
    rw [show F t=(1-t) • q+t • y from AffineMap.lineMap_apply_module ..]
    exact cvT qT yT (by linarith) tpos (by ring)
  have level : f (F t)=k := by
    rw [hf]; dsimp [t]; field_simp [G.ne']; ring
  have cut : t∈F ⁻¹' R := trace _ zT level
  have last : (1:ℝ)∈F ⁻¹' R := by simpa [F] using yr
  have convexPre := cvR.affine_preimage F
  exact hx ▸ convexPre.ordConnected.out cut last ⟨small,b1⟩

/-- Positive barycentric coordinates of a point below the chord place it in the three-vertex cap. -/
theorem mem_corner_cap {D : Set Vh} (cv : Convex ℝ D) {p q r : Vh}
    (hp : p∈D) (hq : q∈D) (hr : r∈D) {a b : ℝ}
    (pa : 0 ≤ a) (pb : 0 ≤ b) (small : a+b ≤ 1) :
    (1-a-b) • q+a • p+b • r ∈ D := by
  by_cases h : a+b=0
  · have a0 : a=0 := by linarith
    have b0 : b=0 := by linarith
    simpa [a0,b0] using hq
  have ab : 0<a+b := lt_of_le_of_ne (add_nonneg pa pb) (Ne.symm h)
  have e : a/(a+b)+b/(a+b)=1 := by field_simp
  have w := cv hp hr (div_nonneg pa ab.le) (div_nonneg pb ab.le) e
  have z := cv hq w (show 0 ≤ 1-a-b by linarith) ab.le (show 1-a-b+(a+b)=1 by ring)
  convert z using 1
  rw [smul_add,smul_smul,smul_smul,show (a+b)*(a/(a+b))=a by field_simp,show (a+b)*(b/(a+b))=b by field_simp]
  abel

/-- One body's two supporting halfplanes bound a conical corner. The chord across the two
neighboring vertices shaves only common area. -/
theorem corner_cap_subset {A B C : Set Vh} (cb : Convex ℝ B) (cc : Convex ℝ C)
    {q p r : Vh} (pT : p∈B∩C) (qT : q∈B∩C) (rT : r∈B∩C)
    {f : Vh →ₗ[ℝ] ℝ} {k : ℝ}
    (coord : ∀ x∈A, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (f x < k → a+b ≤ 1) ∧ x=(1-a-b) • q+a • p+b • r) :
    A \ (A∩{x | k ≤ f x}) ⊆ B∩C := by
  rintro x ⟨xa,h⟩
  have fx : f x<k := lt_of_not_ge (fun hh => h ⟨xa,hh⟩)
  obtain ⟨a,b,pa,pb,small,he⟩ := coord x xa
  rw [he]
  exact mem_corner_cap (cb.inter cc) pT qT rT pa pb (small fx)

end ConvexTriple

end ConvexRemoveVertexAssembly

section ConvexCornerCoordinatesAssembly

open Set MeasureTheory
namespace ConvexTriple
private abbrev Vj := ℝ × ℝ

noncomputable def cornerWeights (q p r x : Vj) : ℝ × ℝ :=
  (earDet (x-q) (r-q)/earDet (p-q) (r-q),earDet (p-q) (x-q)/earDet (p-q) (r-q))

noncomputable def cornerChord (q p r : Vj) : Vj →ₗ[ℝ] ℝ :=
  ((r.2-p.2)/earDet (p-q) (r-q)) • LinearMap.fst ℝ ℝ ℝ +
  ((p.1-r.1)/earDet (p-q) (r-q)) • LinearMap.snd ℝ ℝ ℝ

theorem chord_weight_sum (q p r x : Vj) :
    cornerChord q p r x-cornerChord q p r q = (cornerWeights q p r x).1+(cornerWeights q p r x).2 := by
  simp [cornerChord,cornerWeights,earDet,smul_eq_mul]
  ring

theorem corner_reconstruct {p q r : Vj} (D : earDet (p-q) (r-q) ≠ 0) (x : Vj) :
    let a := (cornerWeights q p r x).1
    let b := (cornerWeights q p r x).2
    x=(1-a-b) • q+a • p+b • r := by
  dsimp only
  ext <;> simp [cornerWeights,smul_eq_mul] <;> field_simp [D] <;> simp [earDet] <;> ring

def cornerCone (q p r : Vj) : Set Vj :=
  {x | 0 ≤ (cornerWeights q p r x).1 ∧ 0 ≤ (cornerWeights q p r x).2}

def cornerKept (q p r : Vj) : Set Vj :=
  {x | 1+cornerChord q p r q ≤ cornerChord q p r x}

theorem cornerKept_closed (q p r : Vj) : IsClosed (cornerKept q p r) :=
  isClosed_le continuous_const (cornerChord q p r).continuous_of_finiteDimensional

theorem cornerKept_convex (q p r : Vj) : Convex ℝ (cornerKept q p r) :=
  convex_halfSpace_ge (cornerChord q p r).isLinear _

theorem corner_shave {A B C : Set Vj} (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (ma : MeasurableSet A) (mb : MeasurableSet B) (mc : MeasurableSet C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤)
    {q p r : Vj} (D : earDet (p-q) (r-q) ≠ 0) (cone : A ⊆ cornerCone q p r)
    (pT : p∈B∩C) (qT : q∈B∩C) (rT : r∈B∩C) :
    sharpSeven (sevenAreas (A ∩ cornerKept q p r) B C) → sharpSeven (sevenAreas A B C) := by
  apply sharp_of_common_shave ca cb cc (ca.inter (cornerKept_convex ..))
    (ma.inter (cornerKept_closed ..).measurableSet) mb mc fa fb fc inter_subset_left
  apply corner_cap_subset cb cc pT qT rT
  intro x hx
  obtain ⟨ha,hb⟩ := cone hx
  refine ⟨_,_,ha,hb,?_,corner_reconstruct D x⟩
  intro h
  linarith [chord_weight_sum q p r x]

/-- If a vertex other than the tip lay strictly below the chord, it would be an interior
point of a segment from the tip to the opposite triangle edge. -/
theorem extreme_corner_kept {T : Set Vj} (ct : Convex ℝ T) {q p r x : Vj}
    (pT : p∈T) (qT : q∈T) (rT : r∈T) (ex : x∈T.extremePoints ℝ) (neq : x≠q)
    (D : earDet (p-q) (r-q) ≠ 0) (cone : x∈cornerCone q p r) : x∈cornerKept q p r := by
  let a := (cornerWeights q p r x).1
  let b := (cornerWeights q p r x).2
  have hu : 0 ≤ a := cone.1
  have hv : 0 ≤ b := cone.2
  have recon : x=(1-a-b) • q+a • p+b • r := corner_reconstruct D x
  have pos : 0<a+b := by
    by_contra! neg
    have ea : a=0 := by linarith
    have eb : b=0 := by linarith
    exact neq (by simpa [ea,eb] using recon)
  change 1+cornerChord q p r q ≤ cornerChord q p r x
  by_contra! h
  have small : a+b<1 := by dsimp [a,b]; linarith [chord_weight_sum q p r x]
  let w := (a/(a+b)) • p + (b/(a+b)) • r
  have wT : w∈T := ct pT rT (div_nonneg hu pos.le) (div_nonneg hv pos.le)
    (show a/(a+b)+b/(a+b)=1 by field_simp)
  apply neq
  apply (ex.2 qT wT _).symm
  refine ⟨1-a-b,a+b,by linarith,pos,by ring,?_⟩
  rw [recon]
  dsimp only [w]
  rw [smul_add,smul_smul,smul_smul,show (a+b)*(a/(a+b))=a by field_simp,show (a+b)*(b/(a+b))=b by field_simp]
  abel

end ConvexTriple

end ConvexCornerCoordinatesAssembly

section ConvexEraseCornerAssembly

open Set MeasureTheory
namespace ConvexTriple
private abbrev Vk := ℝ × ℝ

/-- In a finite extreme vertex presentation, shaving an owned corner deletes exactly the tip. -/
theorem erase_corner_hull (U : Finset Vk) {q p r : Vk}
    (hq : q∈U) (hp : p∈U.erase q) (hr : r∈U.erase q)
    (D : earDet (p-q) (r-q)≠0)
    (extreme : ∀ x∈U, x∈(convexHull ℝ (U:Set Vk)).extremePoints ℝ)
    (cone : convexHull ℝ (U:Set Vk) ⊆ cornerCone q p r) :
    convexHull ℝ (U:Set Vk) ∩ cornerKept q p r = convexHull ℝ (U.erase q:Set Vk) := by
  let T := convexHull ℝ (U:Set Vk)
  let S : Set Vk := U.erase q
  have cT : Convex ℝ T := convex_convexHull ..
  have tU : ∀ x∈U, x∈T := fun _ h => subset_convexHull ℝ _ h
  have ins : insert q S = (U:Set Vk) := by
    ext x
    simp only [S,mem_insert_iff,Finset.mem_coe,Finset.mem_erase]
    by_cases hx : x=q <;> grind
  have pT := tU p (Finset.mem_of_mem_erase hp)
  have qT := tU q hq
  have rT := tU r (Finset.mem_of_mem_erase hr)
  have retain : S ⊆ cornerKept q p r := by
    intro x hx
    obtain ⟨xq,xU⟩ := Finset.mem_erase.mp hx
    exact extreme_corner_kept cT pT qT rT (extreme x xU) xq D (cone (tU x xU))
  rw [←ins]
  apply trim_hull_vertex (S:=S) ⟨p,hp⟩ q (cornerChord q p r) (1+cornerChord q p r q)
    (by linarith) retain
  intro x hx hxLevel
  rw [ins] at hx
  have cn := cone hx
  let a := (cornerWeights q p r x).1
  let b := (cornerWeights q p r x).2
  have sum : a+b=1 := by dsimp [a,b]; linarith [chord_weight_sum q p r x]
  have recn : x=(1-a-b) • q+a • p+b • r := corner_reconstruct D x
  rw [show 1-a-b=0 by linarith,zero_smul,zero_add] at recn
  rw [recn]
  exact (convex_convexHull ℝ S) (subset_convexHull ℝ S hp) (subset_convexHull ℝ S hr)
    cn.1 cn.2 sum

/-- The replacement body has one fewer central vertex, with the area implication in the
direction needed for induction. -/
theorem shave_owned_vertex {A B C : Set Vk} (ca : Convex ℝ A) (cb : Convex ℝ B)
    (cc : Convex ℝ C) (ka : IsCompact A) (kb : IsCompact B) (kc : IsCompact C)
    (U : Finset Vk) (core : A∩B∩C=convexHull ℝ (U:Set Vk))
    (extreme : ∀ x∈U, x∈(A∩B∩C).extremePoints ℝ)
    {q p r : Vk} (hq : q∈U) (hp : p∈U.erase q) (hr : r∈U.erase q)
    (D : earDet (p-q) (r-q)≠0) (cone : A ⊆ cornerCone q p r) :
    let A' := A ∩ cornerKept q p r
    IsCompact A' ∧ Convex ℝ A' ∧
      A'∩B∩C=convexHull ℝ (U.erase q:Set Vk) ∧
      (U.erase q).card<U.card ∧
      (sharpSeven (sevenAreas A' B C) → sharpSeven (sevenAreas A B C)) := by
  have incl : ∀ x∈U, x∈A∩B∩C := fun _ h => core.symm ▸ subset_convexHull ℝ _ h
  have pT := incl p (Finset.mem_of_mem_erase hp)
  have qT := incl q hq
  have rT := incl r (Finset.mem_of_mem_erase hr)
  refine ⟨ka.inter_right (cornerKept_closed ..),ca.inter (cornerKept_convex ..),?_,
    Finset.card_erase_lt_of_mem hq,?_⟩
  · have eqn : A∩cornerKept q p r∩B∩C=(A∩B∩C)∩cornerKept q p r := by
      ext x; simp [and_left_comm,and_comm,and_assoc]
    rw [eqn,core]
    exact erase_corner_hull U hq hp hr D (fun x h => core ▸ extreme x h)
      (fun x h => cone ((show x∈A∩B∩C from core.symm ▸ h).1.1))
  · exact corner_shave ca cb cc ka.measurableSet kb.measurableSet kc.measurableSet
      ka.measure_lt_top.ne kb.measure_lt_top.ne kc.measure_lt_top.ne D cone
      ⟨pT.1.2,pT.2⟩ ⟨qT.1.2,qT.2⟩ ⟨rT.1.2,rT.2⟩

end ConvexTriple

end ConvexEraseCornerAssembly

section ConvexRetainedAreaAssembly

open Set MeasureTheory
namespace ConvexTriple
private abbrev Vx := ℝ × ℝ

theorem finite_extreme_presentation {T : Set Vx} (U : Finset Vx)
    (eqn : T=convexHull ℝ (U:Set Vx)) :
    ∃ V : Finset Vx, T=convexHull ℝ (V:Set Vx) ∧ ∀ x∈V, x∈T.extremePoints ℝ := by
  classical
  subst T
  let T := convexHull ℝ (U:Set Vx)
  have k : IsCompact T := U.finite_toSet.isCompact_convexHull ℝ
  have hfin : (T.extremePoints ℝ).Finite := U.finite_toSet.subset extremePoints_convexHull_subset
  refine ⟨hfin.toFinset,?_,fun x hx => hfin.mem_toFinset.mp hx⟩
  rw [Finite.coe_toFinset]
  have hh := closure_convexHull_extremePoints k (convex_convexHull ℝ (U:Set Vx))
  rw [(hfin.isCompact_convexHull ℝ).isClosed.closure_eq] at hh
  exact hh.symm

theorem extreme_corner_strict {T : Set Vx} (ct : Convex ℝ T) {q p r x : Vx}
    (pT : p∈T) (qT : q∈T) (rT : r∈T) (ex : x∈T.extremePoints ℝ)
    (xq : x≠q) (xp : x≠p) (xr : x≠r)
    (D : earDet (p-q) (r-q) ≠ 0) (cone : x∈cornerCone q p r) :
    1+cornerChord q p r q < cornerChord q p r x := by
  apply lt_of_le_of_ne (extreme_corner_kept ct pT qT rT ex xq D cone)
  intro eqn
  let a := (cornerWeights q p r x).1
  let b := (cornerWeights q p r x).2
  have sum : a+b=1 := by dsimp [a,b]; linarith [chord_weight_sum q p r x]
  have recn : x=(1-a-b) • q+a • p+b • r := corner_reconstruct D x
  rw [show 1-a-b=0 by linarith,zero_smul,zero_add] at recn
  have hp : 0<a := by
    refine lt_of_le_of_ne cone.1 ?_
    intro he
    have h' : a=0 := he.symm
    have b1 : b=1 := by linarith
    exact xr (by simpa [h',b1] using recn)
  have hr : 0<b := by
    refine lt_of_le_of_ne cone.2 ?_
    intro he
    have h' : b=0 := he.symm
    have a1 : a=1 := by linarith
    exact xp (by simpa [h',a1] using recn)
  exact xp (ex.2 pT rT ⟨a,b,hp,hr,sum,recn.symm⟩).symm

private theorem det_from_chord {q p r x : Vx} (D : earDet (p-q) (r-q)≠0)
    (above : 1+cornerChord q p r q < cornerChord q p r x) : earDet (r-p) (x-p)≠0 := by
  intro zero
  have id : earDet (r-p) (x-p) = earDet (p-q) (r-q) *
      (1+cornerChord q p r q-cornerChord q p r x) := by
    simp [cornerChord,smul_eq_mul]
    field_simp [D]
    simp [earDet]
    ring
  have := (mul_eq_zero.mp (id.symm.trans zero)).resolve_left D
  linarith

/-- The retained central polygon has positive area whenever at least three vertices survive. -/
theorem erase_corner_positive (U : Finset Vx) {q p r : Vx} (hq : q∈U)
    (hp : p∈U.erase q) (hr : r∈U.erase q) (count : 2<(U.erase q).card)
    (D : earDet (p-q) (r-q)≠0)
    (extreme : ∀ x∈U, x∈(convexHull ℝ (U:Set Vx)).extremePoints ℝ)
    (cone : convexHull ℝ (U:Set Vx) ⊆ cornerCone q p r) :
    0<volume.real (convexHull ℝ (U.erase q:Set Vx)) := by
  classical
  obtain ⟨x,hx,xo⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_le_two.trans_lt count : ({p,r}:Finset Vx).card<(U.erase q).card)
  have tU : ∀ z∈U, z∈convexHull ℝ (U:Set Vx) := fun _ h => subset_convexHull ℝ _ h
  have xr : x≠r := fun h => xo (by simp [h])
  have xp : x≠p := fun h => xo (by simp [h])
  obtain ⟨xq,xU⟩ := Finset.mem_erase.mp hx
  have up := extreme_corner_strict (convex_convexHull ..) (tU p (Finset.mem_of_mem_erase hp))
    (tU q hq) (tU r (Finset.mem_of_mem_erase hr)) (extreme x xU) xq xp xr D (cone (tU x xU))
  have det := det_from_chord D up
  have inc : ({p,r,x}:Set Vx) ⊆ (U.erase q:Set Vx) := by
    intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with h|h|h <;> subst z <;> assumption
  have hpos : 0<volume (convexHull ℝ ({p,r,x}:Set Vx)) := by
    rw [volume_convexHull_three]
    apply ENNReal.ofReal_pos.mpr
    exact div_pos (abs_pos.mpr det) (by norm_num)
  exact ENNReal.toReal_pos (hpos.trans_le (measure_mono (convexHull_mono inc))).ne'
    ((U.erase q).finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne

end ConvexTriple

end ConvexRetainedAreaAssembly

section ConvexFacetOwnerAssembly

open Set
namespace ConvexTriple
private abbrev Vf := ℝ × ℝ

private theorem facet_basis {u v : Vf} {f : Vf →ₗ[ℝ] ℝ}
    (hu : u ≠ 0) (fu : f u=0) (fv : 0 < f v) (w : Vf) :
    ∃ a b : ℝ, w = a • u + b • v := by
  let D := u.1*v.2-u.2*v.1
  have d : D ≠ 0 := by
    intro hd
    change u.1*v.2-u.2*v.1=0 at hd
    have col : ∃ r : ℝ, v=r • u := by
      by_cases h : u.1=0
      · have k : u.2 ≠ 0 := fun k => hu (Prod.ext h k)
        refine ⟨v.2/u.2, Prod.ext ?_ ?_⟩
        · change v.1 = v.2/u.2*u.1
          rw [h,mul_zero]
          rcases mul_eq_zero.mp (show u.2*v.1=0 by rw [h,zero_mul] at hd; linarith) with g|g
          · exact (k g).elim
          · exact g
        · change v.2 = v.2/u.2*u.2
          field_simp
      · refine ⟨v.1/u.1,Prod.ext ?_ ?_⟩
        · change v.1 = v.1/u.1*u.1
          field_simp
        · change v.2 = v.1/u.1*u.2
          field_simp
          linarith
    obtain ⟨r,hr⟩ := col
    simp [hr,map_smul,fu] at fv
  refine ⟨(w.1*v.2-w.2*v.1)/D,(u.1*w.2-u.2*w.1)/D,Prod.ext ?_ ?_⟩
  · change w.1 = _*u.1+_*v.1
    field_simp [d]
    dsimp [D]
    ring
  · change w.2 = _*u.2+_*v.2
    field_simp [d]
    dsimp [D]
    ring

private theorem facet_excursion_nonneg {A : Set Vf} (ca : Convex ℝ A) {m u v : Vf} {a b : ℝ}
    (ha : 0 ≤ a) (negU : m-u∈A) (outside : m+a • u+b • v∈A) (hb : 0 < b) :
    ∃ t : ℝ, 0<t ∧ m+t • v∈A := by
  have hpos : 0<a+1 := by linarith
  have h := ca negU outside (div_nonneg ha hpos.le) (one_div_nonneg.mpr hpos.le)
    (show a/(a+1)+1/(a+1)=1 by field_simp)
  refine ⟨b/(a+1),div_pos hb hpos,?_⟩
  convert h using 1
  ext <;> simp [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp <;> ring

private theorem facet_excursion {A : Set Vf} {m u v : Vf} {f : Vf →ₗ[ℝ] ℝ}
    (c : Convex ℝ A) (negU : m-u∈A) (posU : m+u∈A)
    (hu : u≠0) (fu : f u=0) (fv : 0<f v)
    (out : ¬ A ⊆ {x | f x ≤ f m}) : ∃ t : ℝ, 0<t ∧ m+t • v∈A := by
  obtain ⟨x,hx,hf⟩ := not_subset.mp out
  change ¬f x ≤ f m at hf
  obtain ⟨a,b,hw⟩ := facet_basis hu fu fv (x-m)
  have hx' : x=m+a • u+b • v := calc
    x = m + (x-m) := by abel
    _ = _ := by rw [hw]; abel
  have hb : 0<b := by
    rw [hx',map_add,map_add,map_smul,map_smul,fu] at hf
    simp only [smul_eq_mul,mul_zero,add_zero] at hf
    exact pos_of_mul_pos_left (by linarith : 0<b*f v) fv.le
  have ho : m+a • u+b • v∈A := hx' ▸ hx
  rcases le_total 0 a with ha|ha
  · exact facet_excursion_nonneg c ha negU ho hb
  · apply facet_excursion_nonneg (u:=-u) (a:=-a) c (neg_nonneg.mpr ha) (by simpa using posU) _ hb
    simpa only [neg_smul,smul_neg,neg_neg] using ho

private theorem shorten_excursion {A : Set Vf} {m v : Vf} {s t : ℝ}
    (c : Convex ℝ A) (hm : m∈A) (ht : m+t • v∈A) (hs : 0 ≤ s) (hst : s ≤ t) (pos : 0<t) :
    m+s • v∈A := by
  have h := c hm ht (sub_nonneg.mpr ((div_le_one pos).mpr hst)) (div_nonneg hs pos.le)
    (show 1-s/t+s/t=1 by ring)
  convert h using 1
  ext <;> simp [smul_eq_mul] <;> field_simp <;> ring

/-- A supporting line through two distinct points of the common intersection supports a whole body. -/
theorem facet_owner {A B C : Set Vf} (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (f : Vf →ₗ[ℝ] ℝ) {p q : Vf} (hpq : p≠q) (hp : p∈A∩B∩C) (hq : q∈A∩B∩C)
    (feq : f p=f q) (bound : A∩B∩C ⊆ {x | f x ≤ f p}) :
    A ⊆ {x | f x ≤ f p} ∨ B ⊆ {x | f x ≤ f p} ∨ C ⊆ {x | f x ≤ f p} := by
  let m := (1/2:ℝ) • (p+q)
  let u := (1/2:ℝ) • (q-p)
  have negU : m-u=p := by dsimp [m,u]; module
  have posU : m+u=q := by dsimp [m,u]; module
  have hu : u≠0 := by
    intro eq
    apply hpq
    rw [←negU,←posU,eq,sub_zero,add_zero]
  have fu : f u=0 := by simp [u,map_smul,feq]
  have fm : f m=f p := by simp [m,map_smul,← feq]; ring
  by_contra! out
  rcases out with ⟨a,b,c⟩
  obtain ⟨z,hzA,hz⟩ := not_subset.mp a
  change ¬ f z ≤ f p at hz
  let v := z-m
  have fv : 0<f v := by dsimp [v]; rw [map_sub,fm]; linarith
  have a' := facet_excursion ca (negU.symm ▸ hp.1.1) (posU.symm ▸ hq.1.1) hu fu fv (by rwa [fm])
  have b' := facet_excursion cb (negU.symm ▸ hp.1.2) (posU.symm ▸ hq.1.2) hu fu fv (by rwa [fm])
  have c' := facet_excursion cc (negU.symm ▸ hp.2) (posU.symm ▸ hq.2) hu fu fv (by rwa [fm])
  obtain ⟨ta,pa,ha⟩ := a'
  obtain ⟨tb,pb,hb⟩ := b'
  obtain ⟨tc,pc,hc⟩ := c'
  let t := min (min ta tb) tc
  have pt : 0<t := lt_min (lt_min pa pb) pc
  have mid : m∈ A∩B∩C := by
    have e := ((ca.inter cb).inter cc) hp hq (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
    simpa only [m,smul_add] using e
  have localA := shorten_excursion ca mid.1.1 ha pt.le ((min_le_left ..).trans (min_le_left ..)) pa
  have localB := shorten_excursion cb mid.1.2 hb pt.le ((min_le_left ..).trans (min_le_right ..)) pb
  have localC := shorten_excursion cc mid.2 hc pt.le (min_le_right ..) pc
  have h := bound ⟨⟨localA,localB⟩,localC⟩
  change f (m+t • v) ≤ f p at h
  rw [f.map_add m (t • v),fm,f.map_smul t v] at h
  change f p+t*f v ≤ f p at h
  linarith [mul_pos pt fv]

end ConvexTriple

end ConvexFacetOwnerAssembly

section ConvexSmallCornerAssembly

open Set MeasureTheory
namespace ConvexTriple
private abbrev Vs := ℝ × ℝ

theorem sharpSeven_cyclic (A B C : Set Vs) :
    sharpSeven (sevenAreas A B C) ↔ sharpSeven (sevenAreas B C A) := by
  simp [sharpSeven,sevenAreas,inter_left_comm,inter_comm,
    min_assoc,min_comm, add_assoc,add_comm]

private theorem chord_at_tips {q p r : Vs} (D : earDet (p-q) (r-q)≠0) :
    cornerChord q p r p=1+cornerChord q p r q ∧ cornerChord q p r r=1+cornerChord q p r q := by
  constructor <;> simp [cornerChord,smul_eq_mul] <;> field_simp [D] <;> simp [earDet] <;> ring

/-- If a triangular central polygon has two sides with one owner, some pair intersection
coincides with the central polygon, which already gives the estimate. -/
theorem small_owned_sharp {A B C : Set Vs} (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (fa : volume A≠⊤) (U : Finset Vs) (core : A∩B∩C=convexHull ℝ (U:Set Vs))
    {q p r : Vs} (hq : q∈U) (hp : p∈U.erase q) (hr : r∈U.erase q) (size : U.card≤3)
    (D : earDet (p-q) (r-q)≠0) (cone : A ⊆ cornerCone q p r) : sharpSeven (sevenAreas A B C) := by
  classical
  let T := A∩B∩C
  let f := cornerChord q p r
  let k := 1+f q
  have pr : p≠r := by
    rintro rfl
    apply D
    simp [earDet,mul_comm]
  have pq := (Finset.mem_erase.mp hp).1
  have rq := (Finset.mem_erase.mp hr).1
  have allv : ({p,q,r}:Finset Vs)=U := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h|h|h <;> subst x
      · exact Finset.mem_of_mem_erase hp
      · exact hq
      · exact Finset.mem_of_mem_erase hr
    · simpa [pq,pr,rq.symm] using size
  have tU : ∀ x∈U, x∈T := by
    intro x hx
    change x∈ A∩B∩C
    rw [core]
    exact subset_convexHull ℝ _ hx
  have pT := tU p (Finset.mem_of_mem_erase hp)
  have qT := tU q hq
  have rT := tU r (Finset.mem_of_mem_erase hr)
  obtain ⟨pv,rv⟩ := chord_at_tips D
  have edge : T ⊆ {x | f x≤f p} := by
    change A∩B∩C ⊆ _
    rw [core]
    apply convexHull_min _ (convex_halfSpace_le f.isLinear _)
    intro x hx
    change x∈U at hx
    rw [←allv] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    change f x≤f p
    rcases hx with h|h|h <;> subst x
    · rfl
    · change cornerChord q p r q ≤ cornerChord q p r p
      linarith
    · change cornerChord q p r r ≤ cornerChord q p r p
      linarith
  have own := facet_owner ca cb cc f pr pT rT (pv.trans rv.symm) edge
  have both (x : Vs) (xa : x∈A) (lim : f x≤f p) : x∈T := by
    obtain ⟨a,b⟩ := cone xa
    have small : (cornerWeights q p r x).1+(cornerWeights q p r x).2≤1 := by
      change cornerChord q p r x ≤ cornerChord q p r p at lim
      linarith [chord_weight_sum q p r x]
    have h := mem_corner_cap ((ca.inter cb).inter cc) pT qT rT a b small
    exact corner_reconstruct D x ▸ h
  have fin : volume T≠⊤ := measure_ne_top_of_subset (inter_subset_left.trans inter_subset_left) fa
  have least : lensMin A B C ≤ volume.real T := by
    rcases own with h|h|h
    · exact (min_le_right ..).trans (measureReal_mono (fun x (hx : x∈A∩B) => both x hx.1 (h hx.1)) fin)
    · exact (min_le_right ..).trans (measureReal_mono (fun x (hx : x∈A∩B) => both x hx.1 (h hx.2)) fin)
    · exact ((min_le_left ..).trans (min_le_right ..)).trans
        (measureReal_mono (fun x (hx : x∈C∩A) => both x hx.2 (h hx.1)) fin)
  change Real.sqrt (lensMin A B C) ≤ Real.sqrt (2*volume.real T)+_
  have bound : lensMin A B C ≤ 2*volume.real T := by linarith [measureReal_nonneg (μ:=volume) (s:=T)]
  apply (Real.sqrt_le_sqrt bound).trans
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

end ConvexTriple

end ConvexSmallCornerAssembly

section ConvexReducedCoreAssembly

namespace ConvexTriple
open Set MeasureTheory

/-- No single body owns both bounding sides at any nondegenerate corner of this vertex presentation. -/
def NoOwnedCorner (A B C : Set Plane) (U : Finset Plane) : Prop :=
  ∀ q∈U, ∀ p∈U.erase q, ∀ r∈U.erase q, earDet (p-q) (r-q) ≠ 0 →
    ¬ (A ⊆ cornerCone q p r ∨ B ⊆ cornerCone q p r ∨ C ⊆ cornerCone q p r)

/-- The positive central polygon case after removal of adjacent equal owners. -/
def ReducedPolygonSharp : Prop :=
  ∀ (A B C : Set Plane) (U : Finset Plane),
    Convex ℝ A → Convex ℝ B → Convex ℝ C → IsCompact A → IsCompact B → IsCompact C →
    A∩B∩C=convexHull ℝ (U:Set Plane) → (∀ x∈U, x∈(A∩B∩C).extremePoints ℝ) →
    0 < volume.real (A∩B∩C) → NoOwnedCorner A B C U → sharpSeven (sevenAreas A B C)

private theorem sharp_induct_corner (base : ReducedPolygonSharp) (n : ℕ) :
    ∀ (U : Finset Plane), U.card=n → ∀ (A B C : Set Plane),
    Convex ℝ A → Convex ℝ B → Convex ℝ C → IsCompact A → IsCompact B → IsCompact C →
    A∩B∩C=convexHull ℝ (U:Set Plane) → (∀ x∈U, x∈(A∩B∩C).extremePoints ℝ) →
    0 < volume.real (A∩B∩C) → sharpSeven (sevenAreas A B C) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn A B C ca cb cc ka kb kc core extm pos
    by_cases clean : NoOwnedCorner A B C U
    · exact base A B C U ca cb cc ka kb kc core extm pos clean
    unfold NoOwnedCorner at clean
    push Not at clean
    obtain ⟨q,hq,p,hp,r,hr,D,own⟩ := clean
    have solve (X Y Z : Set Plane) (cx : Convex ℝ X) (cy : Convex ℝ Y) (cz : Convex ℝ Z)
        (kx : IsCompact X) (ky : IsCompact Y) (kz : IsCompact Z)
        (core' : X∩Y∩Z=convexHull ℝ (U:Set Plane))
        (ex' : ∀ x∈U, x∈(X∩Y∩Z).extremePoints ℝ)
        (owner : X ⊆ cornerCone q p r) : sharpSeven (sevenAreas X Y Z) := by
      by_cases small : U.card ≤ 3
      · exact small_owned_sharp cx cy cz kx.measure_lt_top.ne U core' hq hp hr small D owner
      obtain ⟨kk,cv,newCore,smaller,transfer⟩ :=
        shave_owned_vertex cx cy cz kx ky kz U core' ex' hq hp hr D owner
      apply transfer
      apply ih (U.erase q).card (smaller.trans_eq hn) (U.erase q) rfl _ _ _ cv cy cz kk ky kz newCore
      · intro x hx
        apply inter_extremePoints_subset_extremePoints_of_subset
          (inter_subset_inter_left Z (inter_subset_inter_left Y inter_subset_left))
        exact ⟨newCore.symm ▸ subset_convexHull ℝ _ hx,ex' x (Finset.mem_of_mem_erase hx)⟩
      · rw [newCore]
        have card := Finset.card_erase_of_mem hq
        apply erase_corner_positive U hq hp hr (by omega) D
        · intro x hx
          rw [←core']
          exact ex' x hx
        · rw [←core']
          exact (inter_subset_left.trans inter_subset_left).trans owner
    rcases own with o|o|o
    · exact solve A B C ca cb cc ka kb kc core extm o
    · have eqn : B∩C∩A=A∩B∩C := by ext x; simp only [mem_inter_iff]; tauto
      exact (sharpSeven_cyclic A B C).mpr (solve B C A cb cc ca kb kc ka (eqn.trans core)
        (fun x h => eqn.symm ▸ extm x h) o)
    · have eqn : C∩A∩B=A∩B∩C := by ext x; simp only [mem_inter_iff]; tauto
      exact (sharpSeven_cyclic C A B).mp (solve C A B cc ca cb kc ka kb (eqn.trans core)
        (fun x h => eqn.symm ▸ extm x h) o)

theorem positive_sharp_of_reduced (base : ReducedPolygonSharp) : PositivePolygonSharp := by
  intro u v w A B C pos
  obtain ⟨U,core,ex⟩ := finite_hull_core_extreme u v w pos
  exact sharp_induct_corner base U.card U rfl A B C (convex_convexHull ..) (convex_convexHull ..)
    (convex_convexHull ..) (u.finite_toSet.isCompact_convexHull ℝ) (v.finite_toSet.isCompact_convexHull ℝ)
    (w.finite_toSet.isCompact_convexHull ℝ) core ex pos

end ConvexTriple

end ConvexReducedCoreAssembly

section ConvexCenteredCoreAssembly

namespace ConvexTriple
open Set MeasureTheory

def centerAt (z : Plane) (S : Set Plane) : Set Plane := (fun x => z+x) ⁻¹' S

theorem centerAt_image (z : Plane) (S : Set Plane) : centerAt z S=(fun x => x-z) '' S := by
  ext x
  constructor
  · intro h
    exact ⟨z+x,h,by abel⟩
  · rintro ⟨w,hw,rfl⟩
    change z+(w-z)∈S
    rwa [show z+(w-z)=w by abel]

theorem centerAt_measure (z : Plane) (S : Set Plane) : volume.real (centerAt z S)=volume.real S :=
  congrArg ENNReal.toReal (measure_preimage_add volume z S)

theorem centerAt_seven (z : Plane) (A B C : Set Plane) :
    sevenAreas (centerAt z A) (centerAt z B) (centerAt z C) = sevenAreas A B C := by
  funext i
  fin_cases i
  · exact centerAt_measure z A
  · exact centerAt_measure z B
  · exact centerAt_measure z C
  · exact centerAt_measure z (B∩C)
  · exact centerAt_measure z (C∩A)
  · exact centerAt_measure z (A∩B)
  · exact centerAt_measure z (A∩B∩C)

private theorem centerAt_extreme {S : Set Plane} {x : Plane} (h : x∈S.extremePoints ℝ) (z : Plane) :
    x-z∈(centerAt z S).extremePoints ℝ := by
  have mem (a : Plane) {T : Set Plane} (ha : a∈T) : a-z∈centerAt z T := by
    rw [centerAt_image]; exact mem_image_of_mem _ ha
  refine ⟨mem x h.1,?_⟩
  rintro a ha b hb ⟨u,v,hu,hv,huv,he⟩
  have hs : x ∈ openSegment ℝ (z+a) (z+b) := by
    refine ⟨u,v,hu,hv,huv,?_⟩
    calc
      u • (z+a)+v • (z+b) = (u+v) • z+(u • a+v • b) := by module
      _ = x := by rw [huv,one_smul,he]; abel
  have eq := h.2 (show z+a∈S from ha) (show z+b∈S from hb) hs
  rw [← eq]
  abel

private theorem centerAt_clean {A B C : Set Plane} {U : Finset Plane} (clean : NoOwnedCorner A B C U)
    (z : Plane) : NoOwnedCorner (centerAt z A) (centerAt z B) (centerAt z C) (U.image (fun x => x-z)) := by
  classical
  rintro qs qsU ps psU rs rsU D own
  obtain ⟨pq,psT⟩ := Finset.mem_erase.mp psU
  obtain ⟨rq,rsT⟩ := Finset.mem_erase.mp rsU
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp qsU
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp psT
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp rsT
  have lift {X : Set Plane} (h : centerAt z X ⊆ cornerCone (q-z) (p-z) (r-z)) : X ⊆ cornerCone q p r := by
    intro x hx
    have mem : x-z∈centerAt z X := centerAt_image z X ▸ mem_image_of_mem _ hx
    simpa only [cornerCone,cornerWeights,mem_ofPred_eq,sub_sub_sub_cancel_right] using h mem
  apply clean q hq p (Finset.mem_erase.mpr ⟨fun e => pq (congrArg (fun x => x-z) e),hp⟩)
    r (Finset.mem_erase.mpr ⟨fun e => rq (congrArg (fun x => x-z) e),hr⟩)
    (by simpa only [sub_sub_sub_cancel_right] using D)
  exact own.elim (fun h => Or.inl (lift h)) (fun h => Or.inr (h.imp lift lift))

def CenteredReducedSharp : Prop :=
  ∀ (A B C : Set Plane) (U : Finset Plane),
    Convex ℝ A → Convex ℝ B → Convex ℝ C → IsCompact A → IsCompact B → IsCompact C →
    A∩B∩C=convexHull ℝ (U:Set Plane) → (∀ x∈U, x∈(A∩B∩C).extremePoints ℝ) →
    (0:Plane)∈interior (A∩B∩C) → NoOwnedCorner A B C U → sharpSeven (sevenAreas A B C)

theorem reduced_of_centered (base : CenteredReducedSharp) : ReducedPolygonSharp := by
  classical
  intro A B C U ca cb cc ka kb kc core extm pos clean
  let T := A∩B∩C
  have ct : Convex ℝ T := (ca.inter cb).inter cc
  have pn : volume T≠0 := fun h => by simp [Measure.real,show volume (A∩B∩C)=0 from h] at pos
  obtain ⟨z,hz⟩ : (interior T).Nonempty := nonempty_of_measure_ne_zero
    (by rwa [measure_interior_of_null_frontier (ct.addHaar_frontier volume)])
  let W := U.image (fun x => x-z)
  have conv {S : Set Plane} (c : Convex ℝ S) : Convex ℝ (centerAt z S) :=
    c.affine_preimage (AffineEquiv.constVAdd ℝ Plane z).toAffineMap
  have comp {S : Set Plane} (k : IsCompact S) : IsCompact (centerAt z S) := by
    rw [centerAt_image]; exact k.image (by fun_prop)
  have newCore : centerAt z T=convexHull ℝ (W:Set Plane) := by
    rw [centerAt_image]
    let e := (AffineEquiv.constVAdd ℝ Plane (-z)).toAffineMap
    have ee (x : Plane) : e x=x-z := by change -z+x=x-z; abel
    have : (fun x : Plane => x-z)=e := funext fun x => (ee x).symm
    rw [this,show T=convexHull ℝ (U:Set Plane) from core,AffineMap.image_convexHull]
    apply congrArg
    simp [W,←this]
  have eX (x : Plane) (hx : x∈W) : x∈(centerAt z T).extremePoints ℝ := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact centerAt_extreme (extm y hy) z
  have origin : (0:Plane)∈interior (centerAt z T) := by
    let h := Homeomorph.addLeft z
    change (0:Plane)∈interior (h ⁻¹' T)
    rw [←h.preimage_interior]
    change z+0∈interior T
    simpa using hz
  rw [←centerAt_seven z A B C]
  exact base _ _ _ W (conv ca) (conv cb) (conv cc) (comp ka) (comp kb) (comp kc)
    newCore eX origin (centerAt_clean clean z)

end ConvexTriple

end ConvexCenteredCoreAssembly

section ConvexAdjacentOwnersAssembly

open Set MeasureTheory
namespace ConvexTriple

private theorem corner_eval (f : Plane →ₗ[ℝ] ℝ) {q p r : Plane} (D : earDet (p-q) (r-q)≠0)
    (x : Plane) : f x=f q+(cornerWeights q p r x).1*(f p-f q)+(cornerWeights q p r x).2*(f r-f q) := by
  have he := congrArg f (corner_reconstruct D x)
  simp only [map_add,map_smul,smul_eq_mul] at he
  linarith

theorem cornerCone_of_two_supports {X : Set Plane} {q p r : Plane} {f g : Plane →ₗ[ℝ] ℝ}
    (D : earDet (p-q) (r-q)≠0)
    (fp : f p=f q) (fr : f r<f q) (gp : g p<g q) (gr : g r=g q)
    (hf : X ⊆ {x | f x ≤ f q}) (hg : X ⊆ {x | g x ≤ g q}) :
    X ⊆ cornerCone q p r := by
  intro x hx
  have ef := corner_eval f D x
  have eg := corner_eval g D x
  rw [fp,sub_self,mul_zero,add_zero] at ef
  rw [gr,sub_self,mul_zero,add_zero] at eg
  have xs : f x ≤ f q := hf hx
  have xt : g x ≤ g q := hg hx
  constructor
  · apply le_of_not_gt
    intro neg
    linarith [mul_pos_of_neg_of_neg neg (sub_neg.mpr gp)]
  · apply le_of_not_gt
    intro neg
    linarith [mul_pos_of_neg_of_neg neg (sub_neg.mpr fr)]

/-- In a reduced positive core no body can own its two neighboring supporting lines. -/
theorem no_shared_support {A B C : Set Plane} {U : Finset Plane} (clean : NoOwnedCorner A B C U)
    {p q r : Plane} (hq : q∈U) (hp : p∈U.erase q) (hr : r∈U.erase q)
    {f g : Plane →ₗ[ℝ] ℝ} (D : earDet (p-q) (r-q)≠0)
    (fp : f p=f q) (fr : f r<f q) (gp : g p<g q) (gr : g r=g q)
    {X : Set Plane} (which : X=A ∨ X=B ∨ X=C)
    (hf : X ⊆ {x | f x ≤ f q}) : ¬ X ⊆ {x | g x ≤ g q} := by
  intro hg
  have cone := cornerCone_of_two_supports D fp fr gp gr hf hg
  apply clean q hq p hp r hr D
  rcases which with eqn|eqn|eqn <;> subst X <;> tauto

end ConvexTriple

end ConvexAdjacentOwnersAssembly

section ConvexOrderedOwnersAssembly

open Set MeasureTheory
namespace ConvexTriple.OrderedPolar

theorem alternating_owners {n : ℕ} (D : OrderedPolar n) {A B C : Set Plane} {U : Finset Plane}
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C) (core : A∩B∩C=D.body)
    (hull : D.body=convexHull ℝ (U:Set Plane)) (clean : NoOwnedCorner A B C U) :
    ∃ color : Fin (n+1) → Fin 3, (∀ i, color i ≠ color (next i)) ∧
      ∀ i, (![A,B,C] : Fin 3 → Set Plane) (color i) ⊆ {x | planeNormal (D.angle i) x ≤ D.height i} := by
  classical
  let bodies : Fin 3 → Set Plane := ![A,B,C]
  let f (i : Fin (n+1)) := planeNormal (D.angle i)
  have at_next (i : Fin (n+1)) : f i (D.start (next i))=D.height i := by
    rw [D.start_next]
    exact D.vertex_on_own i
  have memT (i : Fin (n+1)) : D.start i∈A∩B∩C := core ▸ D.vertex_mem _
  have memU (i : Fin (n+1)) : D.start i∈U := extremePoints_convexHull_subset
    (show D.start i∈(convexHull ℝ (U:Set Plane)).extremePoints ℝ from hull ▸ D.vertex_extreme _)
  have chooseBody (i : Fin (n+1)) : ∃ j : Fin 3,
      bodies j ⊆ {x | f i x ≤ D.height i} := by
    have one := facet_owner ca cb cc (f i)
      (fun h => (D.step_ne i).1 (D.start_inj h.symm)) (memT i) (memT (next i))
      ((D.start_incident i).trans (at_next i).symm)
      (by intro x hx; rw [D.start_incident]; exact (D.body_planePoly ▸ core ▸ hx) i)
    rw [D.start_incident] at one
    rcases one with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  choose color owner using chooseBody
  refine ⟨color,?_,owner⟩
  intro i same
  let j := next i
  let k := next j
  have ji : j≠i := (D.step_ne i).1
  have ki : k≠i := (D.step_ne i).2
  have kj : k≠j := (D.step_ne j).1
  have eps := D.strict_sides i k ki kj
  have ori : earDet (D.start i-D.start j) (D.start k-D.start j) ≠ 0 := by
    have sign : earDet (D.start i-D.start j) (D.start k-D.start j) =
        -ConvexFacet.sideValue next D.start i (D.start k) := by
      simp [j,earDet,ConvexFacet.sideValue,ConvexFacet.side,ConvexFacet.det2]
      ring
    rw [sign]
    exact neg_ne_zero.mpr eps.ne'
  have which (c : Fin 3) : bodies c=A ∨ bodies c=B ∨ bodies c=C := by fin_cases c <;> simp [bodies]
  apply no_shared_support clean (memU j)
    (Finset.mem_erase.mpr ⟨fun h => ji (D.start_inj h.symm),memU i⟩)
    (Finset.mem_erase.mpr ⟨fun h => kj (D.start_inj h),memU k⟩) ori
    ((D.start_incident i).trans (at_next i).symm)
    ((D.start_normal_lt ki kj).trans_eq (at_next i).symm)
    ((D.start_normal_lt ji.symm ki.symm).trans_eq (D.start_incident j).symm)
    ((at_next j).trans (D.start_incident j).symm)
    (which (color i)) (by rw [at_next]; exact owner i)
  rw [show color i=color j from same,D.start_incident]
  exact owner j

end ConvexTriple.OrderedPolar

end ConvexOrderedOwnersAssembly

section ConvexPetalScaleAssembly

namespace ConvexTriple.Petal
open scoped BigOperators

private theorem scaled_extent {c s r : ℝ} (hc : 0<c) (hs : 0<s) (hr : 0<r) :
    Real.sqrt (s*r/c)*Real.sqrt (c*s/r)=s := by
  rw [←Real.sqrt_mul (by positivity)]
  have he : s*r/c*(c*s/r)=s^2 := by field_simp
  rw [he,Real.sqrt_sq hs.le]

theorem scaled_ears {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (ρ p s u r v ω D : ι→ℝ) (c h : ℝ) (hc : 0<c) (hh : 0≤h)
    (hρ : ∀ i,0≤ρ i) (hρ' : ∀ i,ρ i≤1) (hweight : ∑ i,ρ i=3)
    (hquota : ∀ i,h*ρ i≤p i) (hw : ∀ i,c*ω i≤1) (hd : ∀ i,0<D i)
    (hs : ∀ i,0<s i) (hu : ∀ i,0<u i) (hr : ∀ i,0<r i) (hv : ∀ i,0<v i)
    (hshare : ∀ i,u i*v i=s (σ i)*r (σ i))
    (hdual : ∀ i,(u i/v i)*(s (σ i)/r (σ i))=(1/D (σ i))^2)
    (hQ : 3≤c*(∑ i, (2*ρ i*ρ (σ i)/D (σ i) - ρ i^2*ω i)))
    (hlocal : ∀ i,(s i/r i+u i/v i-ω i)*(p i+s i*r i+u i*v i)≤(1+s i+u i)^2) :
    Real.sqrt (c+h) ≤ Real.sqrt (2*c)+Real.sqrt (2*((∑ i,s i*r i)/3)) := by
  let L := fun i => Real.sqrt (c*s i/r i)
  let R := fun i => Real.sqrt (c*u i/v i)
  let t := fun i => Real.sqrt (s i*r i/c)
  let w := fun i => c*ω i
  have hL (i : ι) : L i^2=c*s i/r i := Real.sq_sqrt (div_nonneg (mul_nonneg hc.le (hs _).le) (hr _).le)
  have hR (i : ι) : R i^2=c*u i/v i := Real.sq_sqrt (div_nonneg (mul_nonneg hc.le (hu _).le) (hv _).le)
  have ht (i : ι) : t i^2=s i*r i/c := Real.sq_sqrt (div_nonneg (mul_nonneg (hs _).le (hr _).le) hc.le)
  have htl (i : ι) : t i*L i=s i := scaled_extent hc (hs i) (hr i)
  have htr (i : ι) : t (σ i)*R i=u i := by
    dsimp only [t,R]
    rw [←hshare]
    exact scaled_extent hc (hu i) (hv i)
  have hrl (i : ι) : R i*L (σ i)=c/D (σ i) := by
    dsimp only [R,L]
    rw [←Real.sqrt_mul (div_nonneg (mul_nonneg hc.le (hu i).le) (hv i).le)]
    have he : c*u i/v i*(c*s (σ i)/r (σ i)) = c^2*((u i/v i)*(s (σ i)/r (σ i))) := by ring
    rw [he,hdual,←mul_pow,Real.sqrt_sq (mul_nonneg hc.le (one_div_nonneg.mpr (hd _).le))]
    ring
  have score : 3≤∑ i, (2*(ρ i*R i)*(ρ (σ i)*L (σ i))-ρ i^2*w i) := by
    rw [Finset.mul_sum] at hQ
    convert hQ using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show 2*(ρ i*R i)*(ρ (σ i)*L (σ i)) =2*ρ i*ρ (σ i)*(R i*L (σ i)) by ring,hrl]
    dsimp [w]
    ring
  have loc (i : ι) : h/c*ρ i*(L i^2+R i^2-w i) ≤
      1+2*(t i*L i+t (σ i)*R i)+w i*(t i^2+t (σ i)^2) := by
    have hquot : (h/c)*ρ i≤p i/c := by
      rw [div_mul_eq_mul_div]; exact (div_le_div_iff_of_pos_right hc).mpr (hquota i)
    apply ear_of_local_chord (mul_nonneg (div_nonneg hh hc.le) (hρ i)) hquot
    rw [hL,hR,ht,ht,htl,htr,←hshare]
    have he : (c*s i/r i+c*u i/v i-w i)*(p i/c+s i*r i/c+u i*v i/c)=
        (s i/r i+u i/v i-ω i)*(p i+s i*r i+u i*v i) := by
      dsimp [w]; field_simp [hc.ne',(hr i).ne',(hv i).ne']
    rw [he]
    exact hlocal i
  have hb := ear_weighted σ ρ L R w t (h/c) hρ hρ' hw hweight score loc
  apply ear_denormalize hc
  rw [add_div,div_self hc.ne']
  simpa only [ht,Finset.sum_div] using hb

end ConvexTriple.Petal

end ConvexPetalScaleAssembly

section ConvexPetalLimitAssembly

namespace ConvexTriple.Petal
open MeasureTheory Set Metric Filter
open scoped Topology Pointwise

theorem thicken_outer {W : Set (ℝ×ℝ)} (hk : IsCompact W) (hc : Convex ℝ W)
    {r : ℝ} (hr : 0<r) : IsCompact (cthickening r W) ∧ Convex ℝ (cthickening r W) ∧
      W ⊆ interior (cthickening r W) := by
  have he : W+closedBall 0 r=cthickening r W := hk.add_closedBall_zero hr.le
  refine ⟨he ▸ hk.add (isCompact_closedBall _ _), he ▸ hc.add (convex_closedBall _ _), ?_⟩
  intro z hz
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset (isOpen_thickening.mem_nhds (self_subset_thickening hr W hz))
    (thickening_subset_cthickening _ _)

theorem thicken_inter_measure {W : Set (ℝ×ℝ)} (hk : IsCompact W) (A : Set (ℝ×ℝ)) :
    Tendsto (fun r : ℝ => volume.real (cthickening r W ∩ A)) (𝓝 0) (𝓝 (volume.real (W∩A))) := by
  let μ := (volume : Measure (ℝ×ℝ)).restrict A
  have hf : μ W≠⊤ := hk.measure_lt_top.ne
  have h := (ENNReal.continuousAt_toReal hf).tendsto.comp
    (tendsto_measure_cthickening_of_isCompact (μ:=μ) hk)
  change Tendsto (fun r : ℝ => μ.real (cthickening r W)) _ (𝓝 (μ.real W)) at h
  simpa only [μ,measureReal_restrict_apply isClosed_cthickening.measurableSet,
    measureReal_restrict_apply hk.measurableSet] using h

theorem sole_inter {α ι : Type*} (W : Set α) (H : ι→Set α) (c : ι→Fin 3) (k : Fin 3) :
    sole W H c k = W ∩ sole univ H c k := by
  ext z
  simp only [sole,body,mem_ofPred_eq,mem_inter_iff,mem_univ,true_and]
  constructor
  · rintro ⟨⟨hz,hk⟩,hh⟩
    exact ⟨hz,hk,fun j hj h => hh j hj ⟨hz,h⟩⟩
  · rintro ⟨hz,hk,hh⟩
    exact ⟨⟨hz,hk⟩,fun j hj h => hh j hj h.2⟩

theorem outer_limit {W : Set (ℝ×ℝ)} (hk : IsCompact W) {ι : Type*}
    (H : ι→Set (ℝ×ℝ)) (col : ι→Fin 3) {b c : ℝ}
    (h : ∀ r : ℝ, 0<r → Real.sqrt b ≤ Real.sqrt (2*c)+
      Real.sqrt (2*((∑ k, volume.real (sole (cthickening r W) H col k))/3))) :
    Real.sqrt b ≤ Real.sqrt (2*c)+Real.sqrt (2*((∑ k, volume.real (sole W H col k))/3)) := by
  have hl (k : Fin 3) : Tendsto (fun r : ℝ => volume.real (sole (cthickening r W) H col k))
      (𝓝 0) (𝓝 (volume.real (sole W H col k))) := by
    simpa only [sole_inter (cthickening _ W),sole_inter W] using thicken_inter_measure hk (sole univ H col k)
  have hsum := tendsto_finsetSum Finset.univ (fun k _ => hl k)
  have hbound : Tendsto (fun r : ℝ => Real.sqrt (2*c)+
      Real.sqrt (2*((∑ k,volume.real (sole (cthickening r W) H col k))/3))) (𝓝[>] 0)
      (𝓝 (Real.sqrt (2*c)+Real.sqrt (2*((∑ k, volume.real (sole W H col k))/3)))) :=
    (tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (hsum.div_const 3)))).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hbound
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
  exact h r hr

end ConvexTriple.Petal

end ConvexPetalLimitAssembly

section ConvexPetalGlobalAssembly

namespace ConvexTriple.Petal
open Set MeasureTheory
variable {ι : Type*}

def central (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) : Set (ℝ×ℝ) :=
  {z | ∀ i, 0≤guard σ P i z}

theorem central_width (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ) (hD : ∀ i, 0 < innerArea σ P i) (i : ι) :
    volume.real (central σ P) * slopeAt σ P i ≤ 1 := by
  rw [chart_measure σ P i (hD i)]
  apply ear_width_guard
  intro z hz
  change ∀ k,0≤guard σ P k (chartAt σ P i z) at hz
  obtain ⟨h₁,h₂,h₃⟩ := chart_guards σ P hD i z
  have hp := hz (σ.symm i)
  have hc := hz i
  have hn := hz (σ i)
  rw [h₁] at hp
  rw [h₂] at hc
  rw [h₃] at hn
  have hd (j : ι) : 0<2*innerArea σ P j := mul_pos (by norm_num) (hD _)
  exact ⟨by linarith, nonneg_of_mul_nonneg_right hp (hd _),
    by linarith only [nonneg_of_mul_nonneg_right hn (hd _)]⟩

theorem core_cell (W : Set (ℝ×ℝ)) (σ : Equiv.Perm ι) (P : ι→ℝ×ℝ)
    (hT : central σ P ⊆ W) : cell W (half σ P) ∅ = central σ P := by
  ext z
  constructor
  · rintro ⟨_,he⟩ j
    by_contra h
    exact Finset.notMem_empty j ((he j).mpr h)
  · intro hz
    exact ⟨hT hz,fun j => by simp [show z∈half σ P j from hz j]⟩

theorem interior_fan_bound [Fintype ι] (W : Set (ℝ×ℝ)) (σ : Equiv.Perm ι)
    (P : ι→ℝ×ℝ) (owner : ι→Fin 3) (b : ℝ)
    (hk : IsCompact W) (hw : Convex ℝ W) (hP : ∀ i,P i ∈ interior W)
    (hT : central σ P ⊆ W) (hc : 0 < volume.real (central σ P))
    (hcol : ∀ i,owner i≠owner (σ i)) (hcycle : ∀ i,σ (σ i)≠i)
    (hD : ∀ i,0 < innerArea σ P i)
    (hin : ∀ e j,0≤guard σ P e (P j))
    (hst : ∀ e j,j≠e → j≠σ e → 0<guard σ P e (P j))
    (hb : ∀ k,b≤volume.real (lens W (half σ P) owner k))
    (hscore : ∀ ρ : ι→ℝ, (∀ i,0≤ρ i) → (∀ i,ρ i≤1) → (∑ i,ρ i)=3 →
      3≤volume.real (central σ P)*(∑ i,(2*ρ i*ρ (σ i)/innerArea σ P (σ i)-ρ i^2*slopeAt σ P i))) :
    Real.sqrt b ≤ Real.sqrt (2*volume.real (central σ P))+
      Real.sqrt (2*((∑ k,volume.real (sole W (half σ P) owner k))/3)) := by
  classical
  let c := volume.real (central σ P)
  let p := fun i => volume.real (earSet W σ P i)
  let m := fun k => ∑ i ∈ Finset.univ.filter (fun j => owner j=k),p i
  have hfix (i : ι) : σ i≠i := fun h => hcol i (congrArg owner h.symm)
  rcases le_or_gt b c with hsmall|hbig
  · exact (Real.sqrt_le_sqrt (hsmall.trans (show c≤2*volume.real (central σ P) by dsimp [c]; linarith))).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hsingle (z : ℝ×ℝ) (_ : z∈W) (k : Fin 3)
      (hc₁ : ∀ e,z∉half σ P e → owner e=k) (e : ι) (he : z∉half σ P e) :
      ∀ j,j≠e → z∈half σ P j := by
    exact guard_mono_unique σ P owner hcol hcycle hD hin hst (lt_of_not_ge he)
      (fun j hj => hc₁ j (not_le.mpr hj))
  have hquota (k : Fin 3) : b-c ≤ m k := by
    have h := lens_area volume owner hk.measurableSet (fun i => (half_closed σ P i).measurableSet)
      hk.measure_lt_top.ne hsingle k
    rw [core_cell W σ P hT] at h
    change volume.real _ = c+m k at h
    linarith only [hb k,h]
  obtain ⟨ρ,hρ,hρ',hweight,hcap⟩ := weight_selection owner p m (b-c)
    (fun _ => measureReal_nonneg) (fun k => (sub_pos.mpr hbig).trans_le (hquota k))
    hquota (fun _ => rfl)
  let R (i : ι) := (rays_exist σ P hk hP hst hD i).some
  let G (i : ι) := gapTriangle (P i) (side σ P (σ.symm i)) (side σ P i) (R i).a (R i).b
  have hm (i : ι) : volume.real (G i)=innerArea σ P i*(R i).a*(R i).b :=
    gapTriangle_area _ _ _ (R i).apos (R i).bpos (hD _)
  have hmask (i : ι) : G (σ i) ⊆ cell W (half σ P) {i,σ i} := by
    simpa only [G,Equiv.symm_apply_apply] using gap_subset_mask σ P hw (σ i) (R (σ i)) (hD _)
      (interior_subset (corner_interior σ P hP hst _))
  have hgap := gap_area_bound volume W (half σ P) owner σ (fun i => G (σ i)) hcol hcycle hmask
    (fun i => (gapTriangle_convex _ _ _ _ _).nullMeasurableSet volume) hk.measure_lt_top.ne
  have hsum : (∑ i,(R i).b*(innerArea σ P i*(R i).a)) ≤ ∑ k,volume.real (sole W (half σ P) owner k) := by
    rw [Equiv.sum_comp σ (fun i => volume.real (G i))] at hgap
    convert hgap using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hm i]
    ring
  have hdst (i : ι) :
      ((R (σ i)).a/(innerArea σ P (σ i)*(R (σ i)).b))*
        ((R (σ i)).b/(innerArea σ P (σ i)*(R (σ i)).a)) = (1/innerArea σ P (σ i))^2 := by
    field_simp [(R (σ i)).apos.ne',(R (σ i)).bpos.ne',(hD _).ne']
  have harr := scaled_ears σ ρ p (fun i => (R i).b) (fun i => (R (σ i)).a)
    (fun i => innerArea σ P i*(R i).a) (fun i => innerArea σ P (σ i)*(R (σ i)).b)
    (slopeAt σ P) (innerArea σ P) c (b-c) hc (sub_pos.mpr hbig).le hρ hρ' hweight hcap
    (central_width σ P hD) hD (fun i => (R i).bpos) (fun i => (R (σ i)).apos)
    (fun i => mul_pos (hD _) (R i).apos) (fun i => mul_pos (hD _) (R (σ i)).bpos)
    (fun i => by ring) hdst (hscore ρ hρ hρ' hweight)
    (fun i => local_area σ P hw hD hfix i (R i) (R (σ i)))
  rw [add_sub_cancel] at harr
  refine harr.trans (add_le_add (le_refl _) (Real.sqrt_le_sqrt ?_))
  linarith only [hsum]

theorem colored_polygon_bound [Fintype ι] (W : Set (ℝ×ℝ)) (σ : Equiv.Perm ι)
    (P : ι→ℝ×ℝ) (owner : ι→Fin 3) (b : ℝ)
    (hk : IsCompact W) (hw : Convex ℝ W)
    (hT : central σ P ⊆ W) (hc : 0 < volume.real (central σ P))
    (hcol : ∀ i,owner i≠owner (σ i)) (hcycle : ∀ i,σ (σ i)≠i)
    (hD : ∀ i,0 < innerArea σ P i) (hin : ∀ e j,0≤guard σ P e (P j))
    (hst : ∀ e j,j≠e → j≠σ e → 0<guard σ P e (P j))
    (hb : ∀ k,b≤volume.real (lens W (half σ P) owner k))
    (hscore : ∀ ρ : ι→ℝ, (∀ i,0≤ρ i) → (∀ i,ρ i≤1) → (∑ i,ρ i)=3 →
      3≤volume.real (central σ P)*(∑ i,(2*ρ i*ρ (σ i)/innerArea σ P (σ i)-ρ i^2*slopeAt σ P i))) :
    Real.sqrt b ≤ Real.sqrt (2*volume.real (central σ P))+
      Real.sqrt (2*((∑ k,volume.real (sole W (half σ P) owner k))/3)) := by
  apply outer_limit hk
  intro r hr
  obtain ⟨hk',hw',hwint⟩ := thicken_outer hk hw hr
  have hww := hwint.trans interior_subset
  have hP (j : ι) := hwint (hT (show P j∈central σ P from fun e => hin e j))
  apply interior_fan_bound _ σ P owner b hk' hw' hP (hT.trans hww) hc hcol hcycle hD hin hst _ hscore
  intro k
  exact (hb k).trans (measureReal_mono (fun z hz => ⟨hww hz.1,hz.2⟩)
    (measure_ne_top_of_subset (fun _ h => h.1) hk'.measure_lt_top.ne))

end ConvexTriple.Petal

end ConvexPetalGlobalAssembly

section ConvexOrderedPremisesAssembly

open Set MeasureTheory
namespace ConvexTriple.OrderedPolar

theorem petal_half_eq {n : ℕ} (D : OrderedPolar n) (i : Fin (n+1)) :
    Petal.half next D.start i={x | planeNormal (D.angle i) x ≤ D.height i} := by
  ext x
  change 0 ≤ Petal.guard next D.start i x ↔ _
  rw [D.guard_value,D.side_value,mul_nonneg_iff_of_pos_left (D.len_positive i),sub_nonneg]
  rfl

theorem petal_central_eq {n : ℕ} (D : OrderedPolar n) : Petal.central next D.start=D.body := by
  rw [D.body_by_edges]
  ext x
  exact forall_congr' fun i => by rw [D.guard_value]

end ConvexTriple.OrderedPolar

end ConvexOrderedPremisesAssembly

section ConvexRegisteredOrderedAssembly

open Set MeasureTheory
namespace ConvexTriple
open OMA.S_mo_93008

/-- The only shape estimate left after the compact, hollow, and adjacent-owner reductions. -/
def OrderedColoredSharp : Prop :=
  ∀ (n : ℕ) (D : OrderedPolar n) (A B C : Set Plane) (color : Fin (n+1) → Fin 3),
    Convex ℝ A → Convex ℝ B → Convex ℝ C → IsCompact A → IsCompact B → IsCompact C →
    A∩B∩C = Petal.central OrderedPolar.next D.start → 0 < volume.real (Petal.central OrderedPolar.next D.start) →
    (∀ i, (![A,B,C] : Fin 3 → Set Plane) (color i) ⊆ Petal.half OrderedPolar.next D.start i) →
    (∀ i, color i≠color (OrderedPolar.next i)) → sharpSeven (sevenAreas A B C)

theorem centered_of_ordered (base : OrderedColoredSharp) : CenteredReducedSharp := by
  intro A B C U ca cb cc ka kb kc core ex origin clean
  have h0 : (0:Plane)∈interior (convexHull ℝ (U:Set Plane)) := core ▸ origin
  obtain ⟨n,D,hD⟩ := orderedPolar_of_hull U h0
  change convexHull ℝ (U:Set Plane)=D.body at hD
  have bd := core.trans hD
  obtain ⟨color,alt,owned⟩ := D.alternating_owners ca cb cc bd hD.symm clean
  have central := bd.trans D.petal_central_eq.symm
  have vpos : 0<volume (A∩B∩C) := (isOpen_interior.measure_pos volume ⟨0,origin⟩).trans_le
    (measure_mono interior_subset)
  have pos := ENNReal.toReal_pos vpos.ne' ((ka.inter kb).inter kc).measure_lt_top.ne
  apply base n D A B C color ca cb cc ka kb kc central (central ▸ pos) _ alt
  intro i
  rw [D.petal_half_eq]
  exact owned i

theorem registered_of_ordered (base : OrderedColoredSharp) (a b : ℝ) (hb : 0<b) (ha : b<a) :
    IsLeast (tripleValues a b) (minValue a b) :=
  registered_of_positive_sharp (positive_sharp_of_reduced (reduced_of_centered (centered_of_ordered base)))
    a b hb ha

end ConvexTriple

end ConvexRegisteredOrderedAssembly

section ConvexOrderedScoreAssembly

open MeasureTheory
open scoped BigOperators
namespace ConvexTriple

def OrderedScore : Prop :=
  ∀ (n : ℕ) (D : OrderedPolar n) (ρ : Fin (n+1) → ℝ),
    (∀ i, 0 ≤ ρ i) → (∀ i, ρ i ≤ 1) → (∑ i,ρ i)=3 →
    3 ≤ volume.real D.body * (∑ i,
      (2*ρ i*ρ (OrderedPolar.next i) / Petal.innerArea OrderedPolar.next D.start (OrderedPolar.next i) -
        ρ i^2*Petal.slopeAt OrderedPolar.next D.start i))

end ConvexTriple

end ConvexOrderedScoreAssembly

section ConvexPetalSharpAssembly

namespace ConvexTriple.Petal
open MeasureTheory Set
variable {ι : Type*} {X : Type*}

theorem sole_three (W : Set X) (H : ι→Set X) (col : ι→Fin 3) {i j k : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    sole W H col i = body W H col i \ (body W H col j ∪ body W H col k) := by
  ext z
  constructor
  · rintro ⟨hi,hn⟩
    exact ⟨hi,fun h => h.elim (hn j hij.symm) (hn k hik.symm)⟩
  · rintro ⟨hi,hn⟩
    exact ⟨hi,fun l hl h => hn (by
      rcases (show l=j ∨ l=k by omega) with rfl|rfl
      · exact Or.inl h
      · exact Or.inr h)⟩

theorem colored_sharp [Fintype ι] (W : Set (ℝ×ℝ)) (σ : Equiv.Perm ι)
    (P : ι→ℝ×ℝ) (owner : ι→Fin 3)
    (hk : IsCompact W) (hw : Convex ℝ W)
    (hT : central σ P ⊆ W) (hc : 0 < volume.real (central σ P))
    (hcol : ∀ i,owner i≠owner (σ i)) (hcycle : ∀ i,σ (σ i)≠i)
    (hD : ∀ i,0 < innerArea σ P i) (hin : ∀ e j,0≤guard σ P e (P j))
    (hst : ∀ e j,j≠e → j≠σ e → 0<guard σ P e (P j))
    (hscore : ∀ ρ : ι→ℝ,(∀ i,0≤ρ i) → (∀ i,ρ i≤1) → (∑ i,ρ i)=3 →
      3≤volume.real (central σ P)*(∑ i,(2*ρ i*ρ (σ i)/innerArea σ P (σ i)-ρ i^2*slopeAt σ P i))) :
    let A := body W (half σ P) owner
    sharpSeven (sevenAreas (A 0) (A 1) (A 2)) := by
  intro A
  have cv (k : Fin 3) : Convex ℝ (A k) := by
    intro x hx y hy a b ha hb eq
    exact ⟨hw hx.1 hy.1 ha hb eq,fun e he =>
      half_convex σ P e (hx.2 e he) (hy.2 e he) ha hb eq⟩
  have fin (k : Fin 3) : volume (A k)≠⊤ :=
    measure_ne_top_of_subset (fun _ h => h.1) hk.measure_lt_top.ne
  have ht : A 0∩A 1∩A 2 = central σ P := by
    ext z
    constructor
    · rintro ⟨⟨h₀,h₁⟩,h₂⟩ i
      rcases (show owner i=0 ∨ owner i=1 ∨ owner i=2 by omega) with ho|ho|ho
      · exact h₀.2 i ho
      · exact h₁.2 i ho
      · exact h₂.2 i ho
    · intro hz
      have hh (k : Fin 3) : z∈A k := ⟨hT hz,fun e _ => hz e⟩
      exact ⟨⟨hh _,hh _⟩,hh _⟩
  have sEq : (∑ k,volume.real (sole W (half σ P) owner k))=soleTotal (A 0) (A 1) (A 2) := by
    rw [Fin.sum_univ_three,sole_three (i:=0) (j:=1) (k:=2) _ _ _ (by decide) (by decide) (by decide),
      sole_three (i:=1) (j:=2) (k:=0) _ _ _ (by decide) (by decide) (by decide),
      sole_three (i:=2) (j:=0) (k:=1) _ _ _ (by decide) (by decide) (by decide)]
    rfl
  have lb (k : Fin 3) : lensMin (A 0) (A 1) (A 2) ≤ volume.real (lens W (half σ P) owner k) := by
    unfold lensMin
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · rw [lens_pair (i:=1) (j:=2) (k:=0) _ _ _ (by decide) (by decide) (by decide)]
      exact (min_le_left _ _).trans (min_le_left _ _)
    · rw [lens_pair (i:=2) (j:=0) (k:=1) _ _ _ (by decide) (by decide) (by decide)]
      exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [lens_pair (i:=0) (j:=1) (k:=2) _ _ _ (by decide) (by decide) (by decide)]
      exact min_le_right _ _
  apply (sharp_iff_sole (cv _) (cv _) (cv _) (fin _) (fin _) (fin _)).mpr
  have h := colored_polygon_bound W σ P owner _ hk hw hT hc hcol hcycle hD hin hst lb hscore
  rw [sEq] at h
  rw [ht]
  simpa only [mul_div_assoc] using h

end ConvexTriple.Petal

end ConvexPetalSharpAssembly

section ConvexClipSharpAssembly

open Set MeasureTheory
namespace ConvexTriple
private abbrev Vc := ℝ × ℝ

theorem sharp_of_hull_clip {A B C : Set Vc} (ca : Convex ℝ A) (cb : Convex ℝ B)
    (cc : Convex ℝ C) (kla : IsClosed A) (klb : IsClosed B) (klc : IsClosed C)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (fc : volume C ≠ ⊤) (hp : (A∩B∩C).Nonempty) :
    let K := pairwiseHull A B C
    sharpSeven (sevenAreas (A∩K) (B∩K) (C∩K)) → sharpSeven (sevenAreas A B C) := by
  let K := pairwiseHull A B C
  have ck : Convex ℝ K := convex_convexHull ..
  obtain ⟨ab,bc,ac,_⟩ := pairwiseHull_clip A B C ca cb cc kla klb klc hp
  apply sharp_sole_transfer ca cb cc (ca.inter ck) (cb.inter ck) (cc.inter ck) fa fb fc
    (measure_ne_top_of_subset inter_subset_left fa) (measure_ne_top_of_subset inter_subset_left fb)
    (measure_ne_top_of_subset inter_subset_left fc)
  · unfold lensMin
    rw [ab,bc,ac]
  · exact soleTotal_mono (sole_clip_subset A B C K) (sole_clip_subset B C A K)
      (sole_clip_subset C A B K) fa fb fc
  · exact measureReal_mono (inter_subset_inter (inter_subset_inter inter_subset_left inter_subset_left)
      inter_subset_left) (measure_ne_top_of_subset (inter_subset_left.trans inter_subset_left) fa)

/-- Enlarge the three bodies inside their covered hull with the triple core held fixed. -/
theorem sharp_of_covered_enlargement {A B C D E F K : Set Vc} (ca : Convex ℝ A) (cb : Convex ℝ B)
    (cc : Convex ℝ C) (cd : Convex ℝ D) (ce : Convex ℝ E) (cf : Convex ℝ F)
    (fd : volume D ≠ ⊤) (fe : volume E ≠ ⊤) (ff : volume F ≠ ⊤)
    (ad : A ⊆ D) (be : B ⊆ E) (cf' : C ⊆ F)
    (cover : K ⊆ A ∪ B ∪ C) (dk : D ⊆ K) (ek : E ⊆ K) (fk : F ⊆ K)
    (core : D∩E∩F ⊆ A∩B∩C) :
    sharpSeven (sevenAreas D E F) → sharpSeven (sevenAreas A B C) := by
  have fa := measure_ne_top_of_subset ad fd
  have fb := measure_ne_top_of_subset be fe
  have fc := measure_ne_top_of_subset cf' ff
  apply sharp_sole_transfer ca cb cc cd ce cf fa fb fc fd fe ff
    (lensMin_mono ad be cf' fd fe ff) _ (measureReal_mono core
      (measure_ne_top_of_subset (inter_subset_left.trans inter_subset_left) fa))
  have covB : K ⊆ B∪C∪A := by simpa only [union_assoc,union_comm,union_left_comm] using cover
  have covC : K ⊆ C∪A∪B := by simpa only [union_assoc,union_comm,union_left_comm] using cover
  exact soleTotal_mono (sole_enlarge_subset cover dk be cf') (sole_enlarge_subset covB ek cf' ad)
    (sole_enlarge_subset covC fk ad be) fa fb fc

end ConvexTriple

end ConvexClipSharpAssembly

section ConvexPetalOriginalAssembly

namespace ConvexTriple.Petal
open MeasureTheory Set
variable {ι : Type*}

private theorem clip_eq {X Y W : Set (ℝ×ℝ)} (h : X∩Y⊆W) : (X∩W)∩(Y∩W)=X∩Y :=
  Set.Subset.antisymm (fun _ hz => ⟨hz.1.1,hz.2.1⟩)
    (fun _ hz => ⟨⟨hz.1,h hz⟩,hz.2,h hz⟩)

theorem original_sharp [Fintype ι] (A B C : Set (ℝ×ℝ)) (σ : Equiv.Perm ι)
    (P : ι→ℝ×ℝ) (owner : ι→Fin 3)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (ka : IsCompact A) (kb : IsCompact B) (kc : IsCompact C)
    (hcore : A∩B∩C=central σ P) (hc : 0 < volume.real (central σ P))
    (howned : ∀ i, (![A,B,C] : Fin 3→Set (ℝ×ℝ)) (owner i) ⊆ half σ P i)
    (hcol : ∀ i,owner i≠owner (σ i)) (hcycle : ∀ i,σ (σ i)≠i)
    (hD : ∀ i,0 < innerArea σ P i) (hin : ∀ e j,0≤guard σ P e (P j))
    (hst : ∀ e j,j≠e → j≠σ e → 0<guard σ P e (P j))
    (hscore : ∀ ρ : ι→ℝ,(∀ i,0≤ρ i) → (∀ i,ρ i≤1) → (∑ i,ρ i)=3 →
      3≤volume.real (central σ P)*(∑ i,(2*ρ i*ρ (σ i)/innerArea σ P (σ i)-ρ i^2*slopeAt σ P i))) :
    sharpSeven (sevenAreas A B C) := by
  classical
  let W := closure (pairwiseHull A B C)
  let Z := body W (half σ P) owner
  have hp : (A∩B∩C).Nonempty := by
    by_contra hn
    rw [←hcore,Set.not_nonempty_iff_eq_empty.mp hn,measureReal_empty] at hc
    exact lt_irrefl _ hc
  have cover : W⊆A∪B∪C := closure_minimal
    (hull_pairwise_subset_union A B C ca cb cc ka.isClosed kb.isClosed kc.isClosed hp)
    ((ka.union kb).union kc).isClosed
  have kw : IsCompact W := ((ka.union kb).union kc).of_isClosed_subset isClosed_closure cover
  have cw : Convex ℝ W := (convex_convexHull ℝ _).closure
  have inW : (A∩B)∪(B∩C)∪(C∩A)⊆W := (subset_convexHull ℝ _).trans subset_closure
  have ab : A∩B ⊆ W := fun _ hz => inW (Or.inl (Or.inl hz))
  have bc : B∩C ⊆ W := fun _ hz => inW (Or.inl (Or.inr hz))
  have ac : C∩A ⊆ W := fun _ hz => inW (Or.inr hz)
  have tw : central σ P ⊆ W := by rw [←hcore]; exact inter_subset_left.trans ab
  have sub (k : Fin 3) : (![A,B,C] : Fin 3→Set (ℝ×ℝ)) k ∩ W ⊆ Z k :=
    fun z hz => ⟨hz.2,fun i hi => howned i (hi ▸ hz.1)⟩
  have cvz (k : Fin 3) : Convex ℝ (Z k) := by
    intro x hx y hy s t hs ht eq
    exact ⟨cw hx.1 hy.1 hs ht eq,fun e he => half_convex σ P e (hx.2 e he) (hy.2 e he) hs ht eq⟩
  have zw (k : Fin 3) : Z k⊆W := fun _ h => h.1
  have fz (k : Fin 3) : volume (Z k)≠⊤ := measure_ne_top_of_subset (zw k) kw.measure_lt_top.ne
  have clipped : sharpSeven (sevenAreas (A∩W) (B∩W) (C∩W)) := by
    refine sharp_of_covered_enlargement (K:=W) (ca.inter cw) (cb.inter cw) (cc.inter cw)
      (cvz 0) (cvz 1) (cvz 2) (fz 0) (fz 1) (fz 2) (sub 0) (sub 1) (sub 2)
      ?_ (zw _) (zw _) (zw _) ?_ ?_
    · intro z hz
      rcases cover hz with (a|b)|c
      · exact Or.inl (Or.inl ⟨a,hz⟩)
      · exact Or.inl (Or.inr ⟨b,hz⟩)
      · exact Or.inr ⟨c,hz⟩
    · intro z hz
      have H : z ∈ central σ P := by
        intro i
        rcases (show owner i=0 ∨ owner i=1 ∨ owner i=2 by omega) with ho|ho|ho
        · exact hz.1.1.2 i ho
        · exact hz.1.2.2 i ho
        · exact hz.2.2 i ho
      have h : z ∈ A∩B∩C := by rwa [hcore]
      exact ⟨⟨⟨h.1.1,tw H⟩,h.1.2,tw H⟩,h.2,tw H⟩
    · exact colored_sharp W σ P owner kw cw tw hc hcol hcycle hD hin hst hscore
  have fa : volume A≠⊤ := ka.measure_lt_top.ne
  have fb : volume B≠⊤ := kb.measure_lt_top.ne
  have fc : volume C≠⊤ := kc.measure_lt_top.ne
  apply sharp_sole_transfer ca cb cc (ca.inter cw) (cb.inter cw) (cc.inter cw) fa fb fc
    (measure_ne_top_of_subset inter_subset_left fa) (measure_ne_top_of_subset inter_subset_left fb)
    (measure_ne_top_of_subset inter_subset_left fc) _ _ _ clipped
  · unfold lensMin
    rw [clip_eq ab,clip_eq bc,clip_eq ac]
  · exact soleTotal_mono (sole_clip_subset A B C W) (sole_clip_subset B C A W)
      (sole_clip_subset C A B W) fa fb fc
  · exact measureReal_mono (inter_subset_inter (inter_subset_inter inter_subset_left inter_subset_left)
      inter_subset_left) (measure_ne_top_of_subset (inter_subset_left.trans inter_subset_left) fa)

end ConvexTriple.Petal

end ConvexPetalOriginalAssembly

section ConvexRegisteredScoreAssembly

open Set MeasureTheory
namespace ConvexTriple
open OMA.S_mo_93008

theorem registered_of_score (score : OrderedScore) (a b : ℝ) (hb : 0<b) (ha : b<a) :
    IsLeast (tripleValues a b) (minValue a b) := by
  apply registered_of_ordered _ a b hb ha
  intro n D A B C color ca cb cc ka kb kc core pos owner alt
  apply Petal.original_sharp A B C OrderedPolar.next D.start color ca cb cc ka kb kc
    core pos owner alt (fun i => (D.step_ne i).2) D.ear_pos D.guard_inside D.guard_strict
  rw [D.petal_central_eq]
  exact score n D

end ConvexTriple

end ConvexRegisteredScoreAssembly

section ConvexOriginalResultAssembly

theorem OMA.solution : type_of% @OMA.S_mo_93008.main := by
  intro a b hb ha
  exact ConvexTriple.registered_of_score (fun _ D => D.score_bound) a b hb ha

end ConvexOriginalResultAssembly
