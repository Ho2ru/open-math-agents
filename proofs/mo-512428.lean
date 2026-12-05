import OMAStatements.S_mo_512428

-- Problem: Is the following aperiodic tileset of 18 edge-marked equilateral triangular prototiles minimal?
-- Credit: @Ho2ru

/-!
Sixteen freely rotatable signed equilateral triangles assemble into the two handed
forms of the marked Walton–Whittaker hexagon. The six radial edge labels record the
sector within a hexagon. The outer labels encode its two seam conditions.

The proof constructs a plane tiling by midpoint subdivision of the hexagon-center
lattice. To exclude periods it pumps a putative periodic triangle tiling to a torus,
recovers its hexagons, and proves strict growth of straight and turning runs.
The hexagon design and growing-edge argument come from James J. Walton and
Michael F. Whittaker, “An aperiodic tile with edge-to-edge orientational matching
rules” (Figure 1 and Theorem 1.1), https://arxiv.org/abs/1907.10139.
-/

namespace WWTorus

abbrev Vertex := ℤ × ℤ
abbrev D := Fin 6
def step (d : D) : Vertex := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] d
structure State where
  dir : D
  hand : Bool
  deriving DecidableEq, Fintype, Repr

def Starts (d k : D) : Prop := k = d-1 ∨ k = d ∨ k = d+2
instance (d k : D) : Decidable (Starts d k) := by unfold Starts; infer_instance

/-- The oriented stripe endpoints alternate across each seam. On its positive
straight side a tile imposes a charge equation on its neighbor. All other
positive sides are wildcard ports. -/
def HexValid (f : Vertex → State) : Prop :=
  ∀ p k, (Starts (f p).dir k ↔ ¬ Starts (f (p+step k)).dir (k+3)) ∧
    (k = (f p).dir → (f (p+step k)).hand =
      if (f (p+step k)).dir = k+2 then !(f p).hand else (f p).hand)

def ray (p : Vertex) (d : D) (i : ℤ) : Vertex := p + i • step d

def HexPeriod (f : Vertex → State) (v : Vertex) : Prop := ∀ p, f (p+v)=f p

/-- At the far end of a backwards straight stretch, the preceding edge of
the same triangular track lasts long enough to reach this opposite vertex. -/
def NearGuard (f : Vertex → State) : Prop :=
  ∀ (p : Vertex) (e : D) (m : ℕ), 0 < m →
    (∀ j : ℕ, j < m → (f (ray p (e+2) j)).dir = e+5) →
    (f (ray p (e+2) m)).dir ≠ e+5 →
    (f (ray p e (-(m:ℤ)))).dir = e+1

/-- Strict run growth in a form that also covers an infinite successor.
When n straight sites lead up to the turn p, every one of the n+1
successor sites on the rightward ray has the orientation at p. -/
def Growth (f : Vertex → State) : Prop :=
  ∀ (p : Vertex) (e : D) (n : ℕ),
    (∀ j : ℕ, 0<j → j≤n → (f (ray p e (-(j:ℤ)))).dir = e) →
    (f p).dir ≠ e →
    ∀ j : ℕ, j≤n → (f (ray p (e+2) j)).dir = (f p).dir
end WWTorus

namespace TilePeriod
open OMA.S_mo_512428

private theorem splice {A : Type*} [Finite A] (F : ℤ → A) (R : ℕ) :
    ∃ (G : ℤ → A) (L : ℤ), 0 < L ∧ Function.Periodic G L ∧
      ∀ x, ∃ X, ∀ d : ℤ, -(R : ℤ) ≤ d → d ≤ (R : ℤ) → G (x+d) = F (X+d) := by
  classical
  let K : ℤ := 2*(R:ℤ)+1
  let word (n : ℕ) (r : Fin (2*R+1)) := F ((n:ℤ)*K+(r:ℕ)-R)
  obtain ⟨n,m,hnm,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := word) (fun _ ↦ Set.mem_univ _)
  let start : ℤ := n*K
  let L : ℤ := ((m:ℤ)-n)*K
  have hmn : 1 ≤ (m:ℤ)-n := by omega
  have hk : 0 < K := by dsimp [K]; omega
  have hL : (R:ℤ) < L := by
    have := mul_le_mul_of_nonneg_right hmn hk.le
    dsimp [L]; dsimp [K] at *; linarith
  have hpos : 0 < L := by omega
  have heq (z : ℤ) (hz : -(R:ℤ) ≤ z) (hz' : z ≤ R) :
      F (start+z) = F (start+L+z) := by
    let u : Fin (2*R+1) := ⟨(z+R).toNat, by omega⟩
    have he' := congrFun he u
    have hu : ((u : ℕ):ℤ) = z+R := by dsimp [u]; omega
    change F ((n:ℤ)*K+(u:ℕ)-R) = F ((m:ℤ)*K+(u:ℕ)-R) at he'
    rw [hu] at he'
    convert he' using 1 <;> congr 1 <;> dsimp [start,L] <;> ring
  refine ⟨fun x ↦ F (start+x%L), L, hpos, ?_, ?_⟩
  · intro x
    simp
  intro x
  refine ⟨start+x%L, fun d hd hd' ↦ ?_⟩
  change F (start+(x+d)%L) = _
  let z := x%L+d
  have hxn := Int.emod_nonneg x hpos.ne'
  have hxl := Int.emod_lt_of_pos x hpos
  have hx : (x+d)%L = z%L := by simp [z, Int.emod_add_emod]
  rw [hx, add_assoc]
  change F (start+z%L) = F (start+z)
  by_cases hneg : z < 0
  · have hn : 0 ≤ z+L := by dsimp [z] at *; omega
    have hl : z+L < L := by omega
    have hm : z%L = z+L := by
      calc z%L = (z+L)%L := by simp
           _ = _ := Int.emod_eq_of_lt hn hl
    rw [hm]
    convert (heq z (by dsimp [z]; omega) (by omega)).symm using 1; congr 1; ring
  by_cases hover : L ≤ z
  · have hn : 0 ≤ z-L := by omega
    have hl : z-L < L := by dsimp [z] at *; omega
    have hm : z%L = z-L := by
      calc z%L = (z-L)%L := by simp
           _ = _ := Int.emod_eq_of_lt hn hl
    rw [hm]
    convert heq (z-L) (by omega) (by dsimp [z] at *; omega) using 1; congr 1; ring
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

private def RectCopy {A : Type*} (f : ℤ → ℤ → A) : Prop :=
  ∃ (g : ℤ → ℤ → A) (m n : ℤ), 0 < m ∧ 0 < n ∧
    (∀ x y, g (x+m) y = g x y) ∧ (∀ x y, g x (y+n) = g x y) ∧
    ∀ x y, ∃ X Y, ∀ dx dy : ℤ, -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
      g (x+dx) (y+dy) = f (X+dx) (Y+dy)

private theorem shear {A : Type*} [Finite A] (f : ℤ → ℤ → A) (a b : ℤ) (hb : 0 < b)
    (hp : ∀ x y, f (x+a) (y+b) = f x y) : RectCopy f := by
  let F (r s : ℤ) := f ((r+a*s)/b) s
  have fp (r : ℤ) : Function.Periodic (F r) b := by
    intro s
    dsimp [F]
    rw [show r+a*(s+b) = (r+a*s)+a*b by ring, Int.add_mul_ediv_right _ _ hb.ne']
    exact hp _ _
  let ix (s : ℤ) : Fin b.toNat := ⟨(s%b).toNat, by
    have := Int.emod_nonneg s hb.ne'
    have := Int.emod_lt_of_pos s hb
    omega⟩
  have fix (s : ℤ) : (((ix s):ℕ):ℤ) = s%b := by
    dsimp [ix]; have := Int.emod_nonneg s hb.ne'; omega
  let C (r : ℤ) (s : Fin b.toNat) := F r s
  have spec (r s : ℤ) : C r (ix s) = F r s := by
    change F r ((ix s):ℕ) = _
    rw [fix]
    have h := ((fp r).int_mul (s/b) (s%b)).symm
    simpa [mul_comm (s/b) b, Int.emod_add_mul_ediv] using h
  let R := b.natAbs + a.natAbs
  obtain ⟨G,L,hL,pg,localG⟩ := splice C R
  let g (x y : ℤ) := G (b*x-a*y) (ix y)
  refine ⟨g,L,b*L,hL,mul_pos hb hL,?_,?_,?_⟩
  · intro x y
    dsimp [g]
    rw [show b*(x+L)-a*y = (b*x-a*y)+b*L by ring]
    simpa using congrFun ((pg.int_mul b) (b*x-a*y)) (ix y)
  · intro x y
    have hi : ix (y+b*L) = ix y := by apply Fin.ext; simp [ix]
    dsimp only [g]
    rw [hi,show b*x-a*(y+b*L) = (b*x-a*y)+(-(a*b))*L by ring]
    simpa using congrFun ((pg.int_mul (-(a*b))) (b*x-a*y)) (ix y)
  intro x y
  obtain ⟨X,hX⟩ := localG (b*x-a*y)
  refine ⟨(X+a*y)/b,y,?_⟩
  intro dx dy hd hd' he he'
  have habs : |b*dx-a*dy| ≤ (R:ℤ) := by
    have hdx : |dx| ≤ 1 := abs_le.mpr ⟨by omega,hd'⟩
    have hdy : |dy| ≤ 1 := abs_le.mpr ⟨by omega,he'⟩
    calc |b*dx-a*dy| ≤ |b*dx|+|a*dy| := abs_sub _ _
         _ ≤ |b| * 1 + |a| * 1 := by
           simp only [abs_mul]; gcongr
         _ = _ := by simp [R]
  have eq1 := congrFun (hX (b*dx-a*dy) (abs_le.mp habs).1 (abs_le.mp habs).2) (ix (y+dy))
  dsimp only [g]
  rw [show b*(x+dx)-a*(y+dy) = (b*x-a*y)+(b*dx-a*dy) by ring, eq1, spec]
  dsimp only [F]
  rw [show X+(b*dx-a*dy)+a*(y+dy) = (X+a*y)+dx*b by ring, Int.add_mul_ediv_right _ _ hb.ne']

private theorem shear_nonzero {A : Type*} [Finite A] (f : ℤ → ℤ → A) (a b : ℤ) (hb : b ≠ 0)
    (hp : ∀ x y, f (x+a) (y+b) = f x y) : RectCopy f := by
  rcases lt_or_gt_of_ne hb with hn | h
  · apply shear f (-a) (-b) (by omega)
    intro x y
    simpa using (hp (x + -a) (y + -b)).symm
  exact shear f a b h hp

private theorem any_period {A : Type*} [Finite A] (f : ℤ → ℤ → A) (a b : ℤ)
    (hu : a ≠ 0 ∨ b ≠ 0) (hp : ∀ x y, f (x+a) (y+b) = f x y) : RectCopy f := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hu.resolve_right (not_not.mpr hb)
    obtain ⟨g,m,n,hm,hn,hh,hv,hl⟩ := shear_nonzero (fun x y ↦ f y x) b a ha (fun x y ↦ hp y x)
    refine ⟨fun x y ↦ g y x, n,m,hn,hm,fun x y ↦ hv y x,fun x y ↦ hh y x,?_⟩
    intro x y
    obtain ⟨Y,X,h⟩ := hl y x
    exact ⟨X,Y,fun dx dy hx hx' hy hy' ↦ h dy dx hy hy' hx hx'⟩
  exact shear_nonzero f a b hb hp

/-- Every valid signed triangular tiling with a nonzero period gives a
possibly different valid tiling with two rectangular periods. -/
theorem rectangular_of_period {S : Finset Triangle} {f : Assignment}
    (hf : Valid S f) {u : Vertex} (hu : u ≠ 0) (hp : IsPeriod f u) :
    ∃ (g : Assignment) (m n : ℤ), Valid S g ∧ 0 < m ∧ 0 < n ∧
      IsPeriod g (m,0) ∧ IsPeriod g (0,n) := by
  classical
  let palette : Finset ℤ := S.biUnion (fun t ↦ Finset.univ.image t)
  have mem (v : Vertex) (k : Direction) : f v k ∈ palette := by
    obtain ⟨t,ht,r,hr⟩ := hf.2 v k
    have h0 := hr 0
    change f v k = t (0+r) at h0
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image.mpr ⟨0+r,Finset.mem_univ _,h0.symm⟩⟩
  let F (x y : ℤ) (k : Direction) : ↥palette := ⟨f (x,y) k,mem _ _⟩
  obtain ⟨a,b⟩ := u
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hz
    exact hu (Prod.ext hz.1 hz.2)
  have hP (x y : ℤ) : F (x+a) (y+b) = F x y := by
    funext k
    exact Subtype.ext (hp (x,y) k)
  obtain ⟨G,m,n,hm,hn,hx,hy,hl⟩ := any_period F a b hab hP
  let g (v : Vertex) (k : Direction) : ℤ := G v.1 v.2 k
  have patch (v : Vertex) : ∃ w : Vertex, (∀ k, g v k = f w k) ∧
      ∀ k d, g (v+step k) d = f (w+step k) d := by
    obtain ⟨X,Y,h⟩ := hl v.1 v.2
    refine ⟨(X,Y),?_,?_⟩
    · intro k
      have e := congrArg Subtype.val (congrFun (h 0 0 (by decide) (by decide) (by decide) (by decide)) k)
      simpa [g,F] using e
    · intro k d
      have bounds : ∀ k : Direction, -1 ≤ (step k).1 ∧ (step k).1 ≤ 1 ∧
          -1 ≤ (step k).2 ∧ (step k).2 ≤ 1 := by decide
      obtain ⟨e1,e2,e3,e4⟩ := bounds k
      exact congrArg Subtype.val (congrFun (h _ _ e1 e2 e3 e4) d)
  refine ⟨g,m,n,⟨?_,?_⟩,hm,hn,?_,?_⟩
  · intro v k
    obtain ⟨w,hw,hs⟩ := patch v
    rw [hw,hs]
    exact hf.1 w k
  · intro v k
    obtain ⟨w,hw,hs⟩ := patch v
    obtain ⟨t,ht,r,hr⟩ := hf.2 w k
    refine ⟨t,ht,r,?_⟩
    simpa only [face,hw,hs] using hr
  · intro v k
    simpa [g] using congrArg Subtype.val (congrFun (hx v.1 v.2) k)
  · intro v k
    simpa [g] using congrArg Subtype.val (congrFun (hy v.1 v.2) k)

end TilePeriod

namespace WWTorus
namespace GrowthProof

private theorem ray_zero (p : Vertex) (d : D) : ray p d 0 = p := by simp [ray]

private theorem ray_add (p : Vertex) (d : D) (x y : ℤ) :
    ray (ray p d x) d y = ray p d (x+y) := by
  simp only [ray, add_smul, add_assoc]

private theorem ray_step (p : Vertex) (d : D) (x : ℤ) :
    ray p d x + step d = ray p d (x+1) := by simp [ray,add_smul,add_assoc]

private theorem cancel_three (p : Vertex) (d : D) (m : ℤ) :
    ray (ray (ray p (d+2) m) ((d+2)+2) m) (((d+2)+2)+2) m = p := by
  have c : ∀ e : D, step (e+2) + step ((e+2)+2) + step (((e+2)+2)+2) = 0 := by decide
  calc _ = p + m • (step (d+2) + step ((d+2)+2) + step (((d+2)+2)+2)) := by
          simp only [ray,smul_add]; abel
       _ = p := by rw [c]; simp

private theorem opposite_site (p : Vertex) (d : D) (m : ℤ) :
    ray (ray p (d+2) m) ((d+2)+2) m = ray p d (-m) := by
  have c : ∀ e : D, step (e+2) + step ((e+2)+2) = -step e := by decide
  calc _ = p + m • (step (d+2)+step ((d+2)+2)) := by simp [ray,smul_add,add_assoc]
       _ = _ := by rw [c]; simp [ray]

private theorem seam {f : Vertex → State} (hv : HexValid f) (p : Vertex) (d : D)
    (hp : (f (ray p d (-1))).dir = d) :
    (f p).dir = d ∨ (f p).dir = d+2 ∨ (f p).dir = d+5 := by
  have he := (hv (ray p d (-1)) d).1
  rw [hp,ray_step,show (-1:ℤ)+1=0 by decide,ray_zero] at he
  have no := he.mp (Or.inr (Or.inl rfl))
  have possibilities : ∀ e t : D, ¬ Starts t (e+3) → t=e ∨ t=e+2 ∨ t=e+5 := by decide
  exact possibilities _ _ no

private theorem charges_along {f : Vertex → State} (hv : HexValid f) (p : Vertex) (d : D)
    (j : ℕ) (hor : ∀ i : ℕ, i ≤ j → (f (ray p d i)).dir = d) :
    (f (ray p d j)).hand = (f p).hand := by
  induction j with
  | zero => simp [ray]
  | succ j ih =>
    have ho := hor j (by omega)
    have stepcharge := (hv (ray p d j) d).2 ho.symm
    rw [ray_step,←Nat.cast_succ] at stepcharge
    have hneq : ∀ t : D, t ≠ t+2 := by decide
    rw [hor (j+1) (by omega),if_neg (hneq d)] at stepcharge
    exact stepcharge.trans (ih (fun i hi => hor i (by omega)))

structure Fault (f : Vertex → State) where
  p : Vertex
  e : D
  m : ℕ
  pos : 0 < m
  previous : ∀ j : ℕ, 0 < j → j ≤ m → (f (ray p e (-(j:ℤ)))).dir=e
  turns : (f p).dir ≠ e
  same : ∀ j : ℕ, j < m → (f (ray p (e+2) j)).dir=(f p).dir
  changes : (f (ray p (e+2) m)).dir ≠ (f p).dir

private theorem far {f : Vertex → State} (hv : HexValid f) (ng : NearGuard f) (x : Fault f) :
    (f x.p).dir = x.e+2 := by
  have h1 := x.previous 1 (by decide) x.pos
  rcases seam hv x.p x.e (by simpa using h1) with h|h|h
  · exact False.elim (x.turns h)
  · exact h
  · have hn := ng x.p x.e x.m x.pos (fun j hj => (x.same j hj).trans h)
      (fun z => x.changes (z.trans h.symm))
    have hb := x.previous x.m x.pos (by omega)
    have hnq : ∀ d : D, d ≠ d+1 := by decide
    exact False.elim ((hnq x.e) (hb.symm.trans hn))

private theorem first_change {f : Vertex → State} (p : Vertex) (e : D) (n : ℕ)
    (prev : ∀ j : ℕ, 0 < j → j ≤ n → (f (ray p e (-(j:ℤ)))).dir=e)
    (turns : (f p).dir ≠ e)
    (ex : ∃ j : ℕ, j ≤ n ∧ (f (ray p (e+2) j)).dir ≠ (f p).dir) :
    ∃ x : Fault f, x.p=p ∧ x.e=e ∧ x.m ≤ n := by
  classical
  let m := Nat.find ex
  have hm := Nat.find_spec ex
  change m ≤ n ∧ _ at hm
  have hp : 0 < m := by
    by_contra! he
    have z : m=0 := by omega
    have h := hm.2
    rw [show Nat.find ex=m by rfl,z] at h
    simp [ray] at h
  have hs (j : ℕ) (hj : j < m) : (f (ray p (e+2) j)).dir=(f p).dir := by
    by_contra h
    have := Nat.find_min' ex (show j ≤ n ∧ _ from ⟨by omega,h⟩)
    change m ≤ j at this
    omega
  exact ⟨⟨p,e,m,hp,fun j hj h => prev j hj (by omega),turns,hs,hm.2⟩,rfl,rfl,hm.1⟩

private theorem successor {f : Vertex → State} (hv : HexValid f) (ng : NearGuard f) (x : Fault f) :
    ∃ y : Fault f, y.p=ray x.p (x.e+2) x.m ∧ y.e=x.e+2 ∧ y.m ≤ x.m ∧ (f y.p).hand= !(f x.p).hand := by
  let q := ray x.p (x.e+2) x.m
  let a := x.e+2
  have hx := far hv ng x
  have prev (j : ℕ) (hj : 0 < j) (hm : j ≤ x.m) : (f (ray q a (-(j:ℤ)))).dir=a := by
    dsimp only [q,a]
    rw [ray_add,show (x.m:ℤ) + -(j:ℤ) = ((x.m-j:ℕ):ℤ) by omega]
    exact (x.same _ (by omega)).trans hx
  have turns : (f q).dir ≠ a := fun h => x.changes (h.trans hx.symm)
  have hq : (f q).dir ≠ x.e := by
    have poss := seam hv q a (by simpa using prev 1 (by decide) x.pos)
    obtain h|h|h := poss
    · exact (turns h).elim
    · rw [h]; exact (by decide : ∀ s : D, (s+2)+2 ≠ s) x.e
    · rw [h]; exact (by decide : ∀ s : D, (s+2)+5 ≠ s) x.e
  have changed : (f (ray q (a+2) x.m)).dir ≠ (f q).dir := by
    dsimp only [q,a]
    rw [opposite_site,x.previous _ x.pos (by omega)]
    exact Ne.symm hq
  obtain ⟨y,yp,ye,ym⟩ := first_change q a x.m prev turns ⟨x.m,by omega,changed⟩
  have yd := far hv ng y
  rw [yp,ye] at yd
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt x.pos)
  have ho (i : ℕ) (hi : i ≤ k) : (f (ray x.p a i)).dir=a := (x.same _ (by omega)).trans hx
  have hc := (hv (ray x.p a k) a).2 (ho k (by omega)).symm
  rw [ray_step,←Nat.cast_succ,←hk] at hc
  change (f q).hand = if (f q).dir=a+2 then _ else _ at hc
  rw [if_pos yd,charges_along hv x.p a k ho] at hc
  exact ⟨y,yp,ye,ym,yp ▸ hc⟩

theorem growth_of_nearGuard {f : Vertex → State} (hv : HexValid f) (ng : NearGuard f) : Growth f := by
  classical
  intro p e n prev turns j hj
  by_contra h
  obtain ⟨x,_,_,_⟩ := first_change p e n prev turns ⟨j,hj,h⟩
  have existsFault : ∃ m : ℕ, ∃ z : Fault f, z.m=m := ⟨x.m,x,rfl⟩
  let M := Nat.find existsFault
  obtain ⟨z,hz⟩ := Nat.find_spec existsFault
  change z.m=M at hz
  have lower (u : Fault f) : M ≤ u.m := Nat.find_min' existsFault ⟨u,rfl⟩
  obtain ⟨u,up,ue,um,uh⟩ := successor hv ng z
  obtain ⟨v,vp,ve,vm,vh⟩ := successor hv ng u
  obtain ⟨w,wp,we,wm,wh⟩ := successor hv ng v
  have uu : u.m=z.m := by have := lower u; omega
  have vv : v.m=z.m := by have := lower v; omega
  have same : w.p=z.p := by rw [wp,vp,up,ve,ue,uu,vv,cancel_three]
  rw [vh,uh,same] at wh
  cases c : (f z.p).hand <;> simp [c] at wh
end GrowthProof
end WWTorus

namespace WWTorus
abbrev Field := Vertex → State
private def Turn (a d : D) := d = a-1 ∨ d = a+2
private instance (a d : D) : Decidable (Turn a d) := by unfold Turn; infer_instance

set_option maxHeartbeats 500000 in
private theorem turn_entry : ∀ a d : D, Turn a d → a ≠ d ∧ a ≠ d+2 := by decide
set_option maxHeartbeats 500000 in
private theorem turn_exits : ∀ a d : D, Turn a d → Starts a d := by decide
set_option maxHeartbeats 500000 in
private theorem straight_exits : ∀ a : D, Starts a a := by decide
set_option maxHeartbeats 500000 in
private theorem exit_cases : ∀ a d : D, Starts a d → a = d ∨ Turn a d := by decide
set_option maxHeartbeats 500000 in
private theorem input_cases : ∀ a d : D, ¬ Starts a (d+3) → a = d ∨ Turn a (d+4) := by decide
set_option maxHeartbeats 500000 in
private theorem turn_input : ∀ a d : D, Turn a (d+4) → ¬ Starts a (d+3) := by decide
set_option maxHeartbeats 500000 in
private theorem straight_input : ∀ a : D, ¬ Starts a (a+3) := by decide
set_option maxHeartbeats 500000 in
private theorem three_dirs (d : D) : step d + step (d+4) + step (d+2) = 0 := by
  fin_cases d <;> decide
set_option maxHeartbeats 500000 in
private theorem opposite (d : D) : step (d+3) = -step d := by fin_cases d <;> decide
set_option maxHeartbeats 500000 in
private theorem add_dir (d : D) : d+2+4=d ∧ d+4+2=d ∧ d+4+4=d+2 ∧ d+2+2=d+4 := by
  fin_cases d <;> decide

set_option maxHeartbeats 500000 in
private theorem ray_iter (p : Vertex) (d : D) (m n : ℤ) :
    ray (ray p d m) d n = ray p d (m+n) := by simp only [ray,add_zsmul]; abel
set_option maxHeartbeats 500000 in
private theorem ray_zero (p : Vertex) (d : D) : ray p d 0 = p := by simp [ray]
set_option maxHeartbeats 500000 in
private theorem ray_succ (p : Vertex) (d : D) (i : ℤ) :
    ray p d i + step d = ray p d (i+1) := by simp only [ray,add_zsmul,one_zsmul]; abel

private def Cyclic (f : Field) (N : ℕ) := ∀ p d, f (ray p d N) = f p
set_option maxHeartbeats 500000 in
private theorem cyclic_of_periods {f : Field} {N : ℕ} (hX : HexPeriod f ((N:ℤ),0))
    (hY : HexPeriod f (0,(N:ℤ))) : Cyclic f N := by
  have neg {u : Vertex} (h : HexPeriod f u) : HexPeriod f (-u) := by
    intro x
    simpa only [add_assoc,neg_add_cancel,add_zero] using (h (x + -u)).symm
  have comb {u v : Vertex} (h : HexPeriod f u) (k : HexPeriod f v) : HexPeriod f (u+v) := by
    intro x
    rw [← add_assoc, k, h]
  intro p d
  have base {u : Vertex} (hu : HexPeriod f u) (h : (N:ℤ) • step d = u) :
      f (ray p d N) = f p := by simpa only [ray,h] using hu p
  fin_cases d
  · exact base hX (by ext <;> simp [step])
  · exact base hY (by ext <;> simp [step])
  · exact base (comb (neg hX) hY) (by ext <;> simp [step])
  · exact base (neg hX) (by ext <;> simp [step])
  · exact base (neg hY) (by ext <;> simp [step])
  · exact base (comb hX (neg hY)) (by ext <;> simp [step])

-- The ordered sequence of turns along a stripe. Runs count center-to-center steps.
private structure Run (f : Field) (p : Vertex) (d : D) (n : ℕ) : Prop where
  pos : 0 < n
  start : Turn (f p).dir d
  body : ∀ j : ℕ, 0 < j → j < n → (f (ray p d j)).dir = d
  stop : Turn (f (ray p d n)).dir (d+4)

set_option maxHeartbeats 500000 in
private theorem forward {f : Field} {N : ℕ} (hv : HexValid f) (hN : 0 < N) (hc : Cyclic f N)
    (p : Vertex) (d : D) (ht : Turn (f p).dir d) : ∃ n, Run f p d n := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (f (ray p d n)).dir ≠ d :=
    ⟨N,hN,by rw [hc]; exact (turn_entry _ _ ht).1⟩
  let n := Nat.find hex
  have hn := Nat.find_spec hex
  change 0 < n ∧ (f (ray p d n)).dir ≠ d at hn
  have bod (j : ℕ) (hj : 0 < j) (H : j < n) : (f (ray p d j)).dir = d := by
    by_contra h
    exact Nat.find_min hex H ⟨hj,h⟩
  refine ⟨n, hn.1, ht, bod, ?_⟩
  have old : Starts (f (ray p d (n-1:ℕ))).dir d := by
    by_cases E : n=1
    · simpa only [E, Nat.sub_self, Nat.cast_zero, ray_zero] using turn_exits _ _ ht
    · rw [bod (n-1) (by omega) (by omega)]
      exact straight_exits _
  have h := ((hv (ray p d (n-1:ℕ)) d).1).mp old
  rw [ray_succ, show ((n-1:ℕ):ℤ)+1 = (n:ℤ) by omega] at h
  exact (input_cases _ _ h).resolve_left hn.2

set_option maxHeartbeats 500000 in
private theorem backward {f : Field} {N : ℕ} (hv : HexValid f) (hN : 0 < N) (hc : Cyclic f N)
    (p : Vertex) (d : D) (ht : Turn (f p).dir (d+4)) : ∃ n : ℕ, Run f (ray p d (-(n:ℤ))) d n := by
  classical
  have perneg : f (ray p d (-(N:ℤ))) = f p := by
    have := hc (ray p d (-(N:ℤ))) d
    rw [ray_iter,neg_add_cancel,ray_zero] at this
    exact this.symm
  have nd : (f p).dir ≠ d := by simpa only [(add_dir d).2.1] using (turn_entry _ _ ht).2
  have hnex : ∃ n : ℕ, 0 < n ∧ (f (ray p d (-(n:ℤ)))).dir ≠ d :=
    ⟨N,hN,by rw [perneg];exact nd⟩
  let n := Nat.find hnex
  have hn := Nat.find_spec hnex
  change 0 < n ∧ (f (ray p d (-(n:ℤ)))).dir ≠ d at hn
  have bod (j : ℕ) (hj : 0 < j) (H : j < n) : (f (ray p d (-(j:ℤ)))).dir = d := by
    by_contra h
    exact Nat.find_min hnex H ⟨hj,h⟩
  have hinput : ¬ Starts (f (ray p d (-(n:ℤ)+1))).dir (d+3) := by
    by_cases E : n=1
    · simpa only [E, Nat.cast_one, neg_add_cancel, ray_zero] using turn_input _ _ ht
    · rw [show -(n:ℤ)+1 = -((n-1:ℕ):ℤ) by omega, bod (n-1) (by omega) (by omega)]
      exact straight_input d
  have hO := ((hv (ray p d (-(n:ℤ))) d).1).mpr (by rwa [ray_succ])
  refine ⟨n, hn.1, (exit_cases _ _ hO).resolve_left hn.2, ?_, ?_⟩
  · intro j hj hjn
    rw [ray_iter,show -(n:ℤ)+(j:ℤ) = -((n-j:ℕ):ℤ) by omega]
    exact bod (n-j) (by omega) (by omega)
  · simpa only [ray_iter, neg_add_cancel, ray_zero] using ht
set_option maxHeartbeats 500000 in
private theorem local_min {f : Field} {p : Vertex} {u : D} {a b c : ℕ}
    (A : Run f p u a) (B : Run f (ray p u a) (u+4) b)
    (C : Run f (ray (ray p u a) (u+4) b) (u+2) c) (ha : b ≤ a) (hc : b ≤ c) :
    a=b ∧ c=b := by
  let P := ray p u ((a-b:ℕ):ℤ)
  let q := ray (ray p u a) (u+4) b
  have point : ray q (u+2) b = P := by
    have es := three_dirs u
    have mul := congrArg (fun v : Vertex => (b:ℤ) • v) es
    simp only [smul_add,smul_zero] at mul
    simp only [q,P,ray,Nat.cast_sub ha,sub_zsmul]
    abel_nf at *
    exact by linear_combination mul
  have n₁ : (f P).dir ≠ u+2 := by
    by_cases H : a=b
    · simpa only [P,H,Nat.sub_self,Nat.cast_zero,ray_zero] using (turn_entry _ _ A.start).2
    · have h := A.body (a-b) (by omega) (by have := B.pos; omega)
      change (f P).dir = u at h
      rw [h]
      exact (by decide : ∀ k : D, k ≠ k+2) _
  have ec : c=b := by
    by_contra H
    have h := C.body b B.pos (by omega)
    rw [point] at h
    exact n₁ h
  refine ⟨?_,ec⟩
  by_contra H
  have h := A.body (a-b) (by omega) (by have := B.pos; omega)
  change (f P).dir = u at h
  have no := (turn_entry _ _ C.stop).1
  rw [ec,point,(add_dir u).1] at no
  exact no h

private structure Node (f : Field) where
  p : Vertex
  d : D
  n : ℕ
  run : Run f p d n

private def Link {f : Field} (a b : Node f) :=
  b.p = ray a.p a.d a.n ∧ b.d = a.d+4

set_option maxHeartbeats 500000 in
private theorem succ_of {f : Field} {N : ℕ} (hv : HexValid f) (hN : 0 < N) (hc : Cyclic f N)
    (s : Node f) : ∃ t, Link s t := by
  obtain ⟨n,h⟩ := forward hv hN hc _ _ s.run.stop
  exact ⟨⟨_,_,n,h⟩,rfl,rfl⟩

set_option maxHeartbeats 500000 in
private theorem prev_of {f : Field} {N : ℕ} (hv : HexValid f) (hN : 0 < N) (hc : Cyclic f N)
    (s : Node f) : ∃ t, Link t s := by
  have ht : Turn (f s.p).dir ((s.d+2)+4) := by simpa only [(add_dir _).1] using s.run.start
  obtain ⟨n,h⟩ := backward hv hN hc s.p (s.d+2) ht
  refine ⟨⟨_,_,n,h⟩,?_,(add_dir _).1.symm⟩
  exact (by simp only [ray_iter,neg_add_cancel,ray_zero])

set_option maxHeartbeats 500000 in
private theorem link_min {f : Field} {a b c : Node f} (ab : Link a b) (bc : Link b c)
    (ha : b.n ≤ a.n) (hc : b.n ≤ c.n) : a.n=b.n ∧ c.n=b.n := by
  obtain ⟨A,U⟩ := ab
  obtain ⟨B,V⟩ := bc
  have bb := b.run
  have cc := c.run
  rw [B,V,A,U,(add_dir _).2.2.1] at cc
  rw [A,U] at bb
  exact local_min a.run bb cc ha hc

-- A least run length exists on the entire connected stripe. The three consecutive
-- sides around any least run close a triangle, and that equality propagates.
set_option maxHeartbeats 500000 in
private theorem same_length {f : Field} {N : ℕ} (hv : HexValid f) (hN : 0 < N) (hc : Cyclic f N)
    {a b : Node f} (hab : Link a b) : a.n=b.n := by
  classical
  let C := Relation.EqvGen (@Link f)
  have HH : ∃ n, ∃ t : Node f, C a t ∧ t.n=n := ⟨a.n,a,.refl _,rfl⟩
  let k := Nat.find HH
  obtain ⟨u, hu, hk⟩ := Nat.find_spec HH
  have lo {s : Node f} (h : C a s) : k ≤ s.n :=
    Nat.find_min' HH ⟨s,h,rfl⟩
  have adj {s t : Node f} (st : Link s t) : (C a s ∧ s.n=k) ↔ (C a t ∧ t.n=k) := by
    have edge : C s t := .rel _ _ st
    constructor
    · rintro ⟨hs,hsn⟩
      have ht : C a t := .trans _ _ _ hs edge
      obtain ⟨z,zs⟩ := prev_of hv hN hc s
      have hz : C a z := .trans _ _ _ hs (.symm _ _ (.rel _ _ zs))
      exact ⟨ht,(link_min zs st (hsn ▸ lo hz) (hsn ▸ lo ht)).2.trans hsn⟩
    · rintro ⟨ht,htn⟩
      have hs : C a s := .trans _ _ _ ht (.symm _ _ edge)
      obtain ⟨z,tz⟩ := succ_of hv hN hc t
      have hz : C a z := .trans _ _ _ ht (.rel _ _ tz)
      exact ⟨hs,(link_min st tz (htn ▸ lo hs) (htn ▸ lo hz)).1.trans htn⟩
  have eqv {s t : Node f} (h : C s t) : (C a s ∧ s.n=k) ↔ (C a t ∧ t.n=k) := by
    induction h with
    | rel _ _ h => exact adj h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  have ak := (eqv hu).mpr ⟨hu,hk⟩
  exact ak.2.trans ((adj hab).mp ak).2.symm


set_option maxHeartbeats 500000 in
private theorem ray_rev (p : Vertex) (d : D) (i : ℤ) : ray p (d+3) i = ray p d (-i) := by
  simp only [ray,opposite,smul_neg,neg_smul]
set_option maxHeartbeats 500000 in
private theorem d5 (d : D) : d+2+3=d+5 ∧ d+5+2=d+1 := by fin_cases d <;> decide
set_option maxHeartbeats 500000 in
private theorem prev_body {f : Field} {N : ℕ} (hv : HexValid f) (hN : 0 < N) (hc : Cyclic f N)
    {p : Vertex} {d : D} {n : ℕ} (R : Run f p d n) (m : ℕ) (hp : 0 < m) (hb : m < n) :
    (f (ray p (d+2) (-(m:ℤ)))).dir = d+2 := by
  let s : Node f := ⟨p,d,n,R⟩
  obtain ⟨w,wl⟩ := prev_of hv hN hc s
  have H := same_length hv hN hc wl
  obtain ⟨hpos,hd⟩ := wl
  change p = ray w.p w.d w.n at hpos
  change d = w.d+4 at hd
  change w.n = n at H
  have hdir : d+2=w.d := by rw [hd,(add_dir _).2.1]
  rw [hdir,hpos,ray_iter]
  have h := w.run.body (w.n-m) (by omega) (by omega)
  rwa [show ((w.n-m:ℕ):ℤ) = (w.n:ℤ)+ -(m:ℤ) by omega] at h

set_option maxHeartbeats 500000 in
theorem nearGuard_of_periods {f : Field} {N : ℕ} (hv : HexValid f) (hN : 0 < N)
    (hX : HexPeriod f ((N:ℤ),0)) (hY : HexPeriod f (0,(N:ℤ))) : NearGuard f := by
  have hc := cyclic_of_periods hX hY
  intro p e m hm strip stop
  let d := e+5
  let q := ray p (e+2) m
  have conv (j : ℤ) : ray q d j = ray p (e+2) ((m:ℤ)-j) := by
    simp only [q,d,←(d5 e).1,ray_rev,ray_iter,sub_eq_add_neg]
  have nex : (f (q+step d)).dir = d := by
    rw [show q+step d = ray q d 1 by simp [ray],conv]
    rw [show (m:ℤ)-1 = ((m-1:ℕ):ℤ) by omega]
    exact strip _ (by omega)
  have out := ((hv q d).1).mpr (by rw [nex]; exact straight_input d)
  have T := (exit_cases _ _ out).resolve_left stop
  obtain ⟨n, R⟩ := forward hv hN hc q d T
  have mn : m < n := by
    by_contra! nn
    have hn := R.pos
    have ss := strip (m-n) (by omega)
    have ns := (turn_entry _ _ R.stop).2
    rw [(add_dir _).2.1,conv,←Nat.cast_sub nn] at ns
    exact ns ss
  have h := prev_body hv hN hc R m hm mn
  rw [show d+2=e+1 from (d5 e).2] at h
  have proj : ray q (e+1) (-(m:ℤ)) = ray p e (-(m:ℤ)) := by
    have div : step (e+2) - step (e+1) = -step e := by fin_cases e <;> decide
    have eq := congrArg (fun v : Vertex => (m:ℤ) • v) div
    simp only [smul_sub,smul_neg] at eq
    simp only [q,ray,neg_smul]
    abel_nf at *
    exact by linear_combination eq
  rwa [proj] at h

set_option maxHeartbeats 500000 in
private theorem forward_line {f : Field} {N K : ℕ} (hv : HexValid f) (hN : 0 < N)
    (hc : Cyclic f N) (hK : 0 < K) (maxi : ∀ s : Node f, s.n ≤ K)
    {p : Vertex} {d : D} (block : ∀ j : ℕ, j < K → (f (ray p d j)).dir=d) :
    ∀ j : ℤ, (f (ray p d j)).dir = d := by
  have natline (t : ℕ) : (f (ray p d (t:ℤ))).dir=d := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases h : t < K
      · exact block _ h
      · by_contra ne
        let q := ray p d t
        have pred := ih (t-1) (by omega)
        have ex : Starts (f (ray p d (t-1:ℕ))).dir d := by rw [pred]; exact straight_exits _
        have hx := ((hv (ray p d (t-1:ℕ)) d).1).mp ex
        rw [ray_succ,show ((t-1:ℕ):ℤ)+1 = (t:ℤ) by omega] at hx
        have ht := (input_cases _ _ hx).resolve_left ne
        obtain ⟨n,R⟩ := backward hv hN hc q d ht
        have bnd := maxi ⟨_,_,_,R⟩
        change n ≤ K at bnd
        have npos := R.pos
        have hne := (turn_entry _ _ R.start).1
        have gg : ray q d (-(n:ℤ)) = ray p d (t-n:ℕ) := by
          simp only [q,ray_iter,Nat.cast_sub (by omega : n ≤ t),sub_eq_add_neg]
        rw [gg] at hne
        exact hne (ih _ (by omega))
  have iter (t : ℤ) (k : ℕ) : f (ray p d (t+(k:ℤ)*N)) = f (ray p d t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show t+((k+1:ℕ):ℤ)*N=t+(k:ℤ)*N+N by push_cast; ring,←ray_iter,hc,ih]
  intro j
  have hzero : 0 ≤ j + (j.natAbs:ℤ)*N := by
    have hj : -(j.natAbs:ℤ) ≤ j := by cases j <;> simp; omega
    have h := mul_nonneg (by positivity : 0 ≤ (j.natAbs:ℤ)) (show 0 ≤ (N:ℤ)-1 by omega)
    nlinarith
  rw [← iter j j.natAbs]
  simpa only [Int.toNat_of_nonneg hzero] using natline (j+(j.natAbs:ℤ)*N).toNat

set_option maxHeartbeats 500000 in
private theorem longest {f : Field} {N : ℕ} (hv : HexValid f) (hN : 0 < N) (hc : Cyclic f N) :
    ∃ s : Node f, ∀ t : Node f, t.n ≤ s.n := by
  classical
  let P (k : ℕ) := ∃ t : Node f, t.n=k
  have U (t : Node f) : t.n ≤ N := by
    by_contra! h
    have bad := t.run.body N hN h
    rw [hc] at bad
    exact (turn_entry _ _ t.run.start).1 bad
  have turn : Turn (f 0).dir ((f 0).dir-1) := Or.inl rfl
  obtain ⟨m,R⟩ := forward hv hN hc _ _ turn
  let a : Node f := ⟨_,_,_,R⟩
  have Pa : P a.n := ⟨a,rfl⟩
  obtain ⟨s,hs⟩ := Nat.findGreatest_spec (U a) Pa
  refine ⟨s,fun t => ?_⟩
  rw [hs]
  exact Nat.le_findGreatest (U t) (show P t.n from ⟨t,rfl⟩)

set_option maxHeartbeats 500000 in
private theorem large_axis {f : Field} {N : ℕ} (hv : HexValid f) (hN : 0 < N) (hc : Cyclic f N)
    (G : Growth f) (s : Node f) (mx : ∀ t : Node f, t.n ≤ s.n) :
    ∃ z : Vertex, ∃ d : D, (d=s.d+2 ∨ d=s.d+5) ∧ ∀ j : ℤ, (f (ray z d j)).dir=d := by
  let p := ray s.p s.d s.n
  let u := (f p).dir
  have hpos := s.run.pos
  have st : Turn u (s.d+4) := s.run.stop
  have ori : u=s.d+2 ∨ u=s.d+5 := by
    exact (by decide : ∀ x e : D, Turn x (e+4) → x=e+2 ∨ x=e+5) _ _ st
  have nd : u≠s.d := by simpa only [(add_dir _).2.1] using (turn_entry _ _ st).2
  have B (j : ℕ) (hj : j < s.n) : (f (ray p (s.d+2) j)).dir = u := by
    apply G p s.d (s.n-1) _ nd _ (by omega)
    intro i hi ib
    unfold p
    rw [ray_iter,←show ((s.n-i:ℕ):ℤ) = (s.n:ℤ) + -(i:ℤ) by omega]
    exact s.run.body _ (by omega) (by omega)
  rcases ori with h|h
  · exact ⟨p,s.d+2,Or.inl rfl,forward_line hv hN hc hpos mx (fun j J => (B j J).trans h)⟩
  · let z := ray p (s.d+2) (s.n-1:ℕ)
    refine ⟨z,s.d+5,Or.inr rfl,forward_line hv hN hc hpos mx ?_⟩
    intro j hj
    rw [show ray z (s.d+5) (j:ℤ) = ray p (s.d+2) ((s.n-1-j:ℕ):ℤ) by
      simp only [z,←(d5 _).1,ray_rev,ray_iter]; congr 1; omega]
    exact (B _ (by omega)).trans h

set_option maxHeartbeats 500000 in
private theorem meet_axes (p q : Vertex) (a b : D) (ne : a≠b) (opp : a≠b+3) :
    ∃ i j : ℤ, ray p a i=ray q b j := by
  let u := step a
  let v := step b
  let det := u.1*v.2-u.2*v.1
  have hd : det=1 ∨ det= -1 := by
    fin_cases a <;> fin_cases b <;> first | contradiction | decide
  let x := q.1-p.1
  let y := q.2-p.2
  refine ⟨det*(x*v.2-y*v.1),det*(x*u.2-y*u.1),?_⟩
  change p+_ • u=q+_ • v
  apply Prod.ext
  all_goals first | change p.1 + det*(x*v.2-y*v.1)*u.1 = q.1 + det*(x*u.2-y*u.1)*v.1 | change p.2 + det*(x*v.2-y*v.1)*u.2 = q.2 + det*(x*u.2-y*u.1)*v.2
  all_goals
    rcases hd with h|h <;> rw [h] <;> dsimp only [det] at h <;> dsimp only [x,y] <;>
    first | linear_combination (q.1 - p.1) * h | linear_combination (p.1 - q.1) * h |
            linear_combination (q.2 - p.2) * h | linear_combination (p.2 - q.2) * h

set_option maxHeartbeats 500000 in
theorem no_growth_of_periods {f : Field} {N : ℕ} (hv : HexValid f) (hN : 0 < N)
    (hX : HexPeriod f ((N:ℤ),0)) (hY : HexPeriod f (0,(N:ℤ))) (G : Growth f) : False := by
  have hc := cyclic_of_periods hX hY
  obtain ⟨s,S⟩ := longest hv hN hc
  obtain ⟨t,st⟩ := succ_of hv hN hc s
  have h := same_length hv hN hc st
  obtain ⟨p,a,ha,A⟩ := large_axis hv hN hc G s S
  obtain ⟨q,b,hb,B⟩ := large_axis hv hN hc G t (fun u => (S u).trans_eq h)
  rw [st.2] at hb
  have sep := (by decide : ∀ d a b : D, (a=d+2 ∨ a=d+5) →
    (b=d+4+2 ∨ b=d+4+5) → a≠b ∧ a≠b+3) _ _ _ ha hb
  obtain ⟨i,j,hx⟩ := meet_axes p q a b sep.1 sep.2
  exact sep.1 ((A i).symm.trans ((congrArg (fun x => (f x).dir) hx).trans (B j)))
end WWTorus

namespace WWTorus.Example
open WWTorus

def Edge (a b : State) (d : D) : Prop :=
  (Starts a.dir d ↔ ¬ Starts b.dir (d+3)) ∧
    (d = a.dir → b.hand = if b.dir = d+2 then !a.hand else a.hand)
instance (a b : State) (d : D) : Decidable (Edge a b d) := by unfold Edge; infer_instance

def Link (a b : State) (d : D) : Prop := Edge a b d ∧ Edge b a (d+3)
instance (a b : State) (d : D) : Decidable (Link a b d) := by unfold Link; infer_instance

def mid (a b : State) (d : D) : State :=
  if Starts a.dir d then ⟨d,if b.dir = d+2 then !b.hand else b.hand⟩
  else ⟨d+3,if a.dir = d+5 then !a.hand else a.hand⟩

set_option maxHeartbeats 3000000 in
theorem splitEdge : ∀ (a b : State) (d : D), Link a b d →
    Link a (mid a b d) d ∧ Link (mid a b d) b d := by decide

theorem midAxis : ∀ (a b : State) (d : D), (mid a b d).dir.val % 3 = d.val % 3 := by
  decide

set_option maxHeartbeats 3000000 in
theorem crossing : ∀ (a b : State) (d : D), a.dir.val % 3 ≠ b.dir.val % 3 →
    a.dir.val % 3 ≠ d.val % 3 → b.dir.val % 3 ≠ d.val % 3 → Link a b d := by decide

structure Frame (a b c d : State) : Prop where
  ab : Link a b 0
  ac : Link a c 1
  bc : Link b c 2
  bd : Link b d 1
  cd : Link c d 0

theorem splitFrame {a b c d : State} (h : Frame a b c d) :
    let x := mid a b 0
    let y := mid a c 1
    let z := mid b c 2
    let u := mid b d 1
    let v := mid c d 0
    Frame a x y z ∧ Frame x b z u ∧ Frame y z c v ∧ Frame z u v d := by
  dsimp only
  obtain ⟨ab,ba⟩ := splitEdge _ _ _ h.ab
  obtain ⟨ac,ca⟩ := splitEdge _ _ _ h.ac
  obtain ⟨bc,cb⟩ := splitEdge _ _ _ h.bc
  obtain ⟨bd,db⟩ := splitEdge _ _ _ h.bd
  obtain ⟨cd,dc⟩ := splitEdge _ _ _ h.cd
  refine ⟨⟨ab,ac,?_,?_,?_⟩, ⟨ba,?_,bc,bd,?_⟩, ⟨?_,ca,cb,?_,cd⟩, ⟨?_,?_,?_,db,dc⟩⟩ <;>
    apply crossing <;> simp only [midAxis] <;> decide
end WWTorus.Example

namespace WWTorus.Example
open WWTorus

abbrev Grid := ℤ → ℤ → State
def expand (f : Grid) (x y : ℤ) : State :=
  let a := x/2
  let b := y/2
  if x%2=0 then
    if y%2=0 then f a b else mid (f a b) (f a (b+1)) 1
  else
    if y%2=0 then mid (f a b) (f (a+1) b) 0 else mid (f (a+1) b) (f a (b+1)) 2

private theorem e00 (f : Grid) (a b : ℤ) : expand f (2*a) (2*b) = f a b := by
  simp [expand]
private theorem e10 (f : Grid) (a b : ℤ) :
    expand f (2*a+1) (2*b) = mid (f a b) (f (a+1) b) 0 := by
  simp [expand,show (2*a+1)/2=a by omega]
private theorem e01 (f : Grid) (a b : ℤ) :
    expand f (2*a) (2*b+1) = mid (f a b) (f a (b+1)) 1 := by
  simp [expand,show (2*b+1)/2=b by omega]
private theorem e11 (f : Grid) (a b : ℤ) :
    expand f (2*a+1) (2*b+1) = mid (f (a+1) b) (f a (b+1)) 2 := by
  simp [expand,show (2*a+1)/2=a by omega,show (2*b+1)/2=b by omega]

def frameAt (f : Grid) (x y : ℤ) : Prop :=
  Frame (f x y) (f (x+1) y) (f x (y+1)) (f (x+1) (y+1))

private theorem nextFrame (f : Grid) (x y : ℤ) (h : frameAt f (x/2) (y/2)) :
    frameAt (expand f) x y := by
  let a := x/2
  let b := y/2
  have hab : frameAt f a b := h
  have halves := splitFrame hab
  have hx : x=2*a ∨ x=2*a+1 := by dsimp [a]; omega
  have hy : y=2*b ∨ y=2*b+1 := by dsimp [b]; omega
  have ax : 2*a+1+1=2*(a+1) := by omega
  have byy : 2*b+1+1=2*(b+1) := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · simpa only [frameAt,hx,hy,e00,e01,e10,e11] using halves.1
  · simpa only [frameAt,hx,hy,byy,e00,e01,e10,e11] using halves.2.2.1
  · simpa only [frameAt,hx,hy,ax,e00,e01,e10,e11] using halves.2.1
  · simpa only [frameAt,hx,hy,ax,byy,e00,e01,e10,e11] using halves.2.2.2

def seed (x y : ℤ) : State :=
  if x = -1 then
    if y = -1 then ⟨5,true⟩ else if y = 0 then ⟨0,false⟩ else ⟨2,false⟩
  else if x = 0 then
    if y = -1 then ⟨1,false⟩ else if y = 0 then ⟨0,false⟩ else ⟨4,true⟩
  else
    if y = -1 then ⟨5,false⟩ else if y = 0 then ⟨0,false⟩ else ⟨2,false⟩

private theorem seedFrame (x y : ℤ) (hx : -1≤x ∧ x≤0) (hy : -1≤y ∧ y≤0) :
    frameAt seed x y := by
  obtain ⟨xl,xh⟩ := hx
  obtain ⟨yl,yh⟩ := hy
  interval_cases x <;> interval_cases y <;> constructor <;> decide

private theorem seedStable (x y : ℤ) (hx : -1≤x ∧ x≤1) (hy : -1≤y ∧ y≤1) :
    expand seed x y = seed x y := by
  obtain ⟨xl,xh⟩ := hx
  obtain ⟨yl,yh⟩ := hy
  interval_cases x <;> interval_cases y <;> decide

def iteration : ℕ → Grid
  | 0 => seed
  | n+1 => expand (iteration n)

private theorem iterationFrame (n : ℕ) (x y : ℤ)
    (hx : -(n:ℤ)-1 ≤ x ∧ x ≤ n) (hy : -(n:ℤ)-1 ≤ y ∧ y ≤ n) :
    frameAt (iteration n) x y := by
  induction n generalizing x y with
  | zero => exact seedFrame x y (by omega) (by omega)
  | succ n ih =>
    apply nextFrame
    apply ih <;> omega

private theorem stable (n : ℕ) (x y : ℤ)
    (hx : -(n:ℤ)-1 ≤ x ∧ x ≤ (n:ℤ)+1) (hy : -(n:ℤ)-1 ≤ y ∧ y ≤ (n:ℤ)+1) :
    iteration (n+1) x y = iteration n x y := by
  induction n generalizing x y with
  | zero => exact seedStable x y (by omega) (by omega)
  | succ n ih =>
    change expand (iteration (n+1)) x y = expand (iteration n) x y
    dsimp only [expand]
    split <;> split
    · apply ih <;> omega
    all_goals congr 1 <;> apply ih <;> omega

private def radius (x y : ℤ) : ℕ := x.toNat + (-x).toNat + y.toNat + (-y).toNat
def plane (x y : ℤ) : State := iteration (radius x y) x y

private theorem eventually (x y : ℤ) (n : ℕ) (hn : radius x y ≤ n) :
    iteration n x y = plane x y := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact (stable n x y (by unfold radius at hn; omega) (by unfold radius at hn; omega)).trans ih

private theorem planeFrame (x y : ℤ) : frameAt plane x y := by
  let n := radius x y + radius (x+1) y + radius x (y+1) + radius (x+1) (y+1)
  have h := iterationFrame n x y (by dsimp [n,radius]; omega) (by dsimp [n,radius]; omega)
  unfold frameAt at *
  rw [← eventually x y n (by dsimp [n]; omega),
    ← eventually (x+1) y n (by dsimp [n]; omega),
    ← eventually x (y+1) n (by dsimp [n]; omega),
    ← eventually (x+1) (y+1) n (by dsimp [n]; omega)]
  exact h

theorem hex_exists : ∃ f : Vertex → State, HexValid f := by
  refine ⟨fun p => plane p.1 p.2,?_⟩
  rintro ⟨x,y⟩ d
  change Edge (plane x y) (plane _ _) d
  fin_cases d
  · simpa [step,Prod.mk_add_mk] using (planeFrame x y).ab.1
  · simpa [step,Prod.mk_add_mk] using (planeFrame x y).ac.1
  · simpa [step,Prod.mk_add_mk,←sub_eq_add_neg] using (planeFrame (x-1) y).bc.1
  · simpa [step,Prod.mk_add_mk,←sub_eq_add_neg] using (planeFrame (x-1) y).ab.2
  · simpa [step,Prod.mk_add_mk,←sub_eq_add_neg] using (planeFrame x (y-1)).ac.2
  · simpa [step,Prod.mk_add_mk,←sub_eq_add_neg] using (planeFrame x (y-1)).bc.2
end WWTorus.Example

namespace WW16

open WWTorus
open OMA.S_mo_512428 (Triangle Assignment Valid IsPeriod face)
abbrev V := WWTorus.Vertex
def tri : Fin 16 → Triangle :=
  ![![1,11,-10],![2,11,-10],![1,12,-11],![-2,13,-12],![1,14,-13],![2,14,-13],
    ![-1,15,-14],![-1,10,-15],![1,21,-20],![2,21,-20],![2,22,-21],![-1,23,-22],
    ![1,24,-23],![2,24,-23],![-2,25,-24],![-2,20,-25]]
def tileSet : Finset Triangle := Finset.univ.image tri
theorem small : tileSet.card < 18 := by
  calc tileSet.card ≤ (Finset.univ : Finset (Fin 16)).card := Finset.card_image_le
       _ < 18 := by decide

def sector (s : State) (k : D) : D := k - s.dir + 1
def rad (s : State) (k : D) : ℤ := (if s.hand then 20 else 10) + (sector s k).val
def code (s : State) (k : D) (b : Bool) : ℤ :=
  let star : ℤ := if b then 2 else 1
  (if s.hand then ![star,2,-1,star,-2,-2] else ![star,1,-2,star,-1,-1]) (sector s k)
def Allowed (s : State) (k : D) (z : ℤ) : Prop := ∃ b : Bool, code s k b = z
instance (s : State) (k : D) (z : ℤ) : Decidable (Allowed s k z) := by unfold Allowed; infer_instance


set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem rad_inj : ∀ (k : D) (s t : State), rad s k = rad t k → s=t := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem negSpec : ∀ (a : Fin 16) (r : Fin 3) (s : State) (k : D),
    tri a (0+r) = -rad s k → Allowed s k (tri a (1+r)) ∧ tri a (2+r) = rad s (k+1) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem outsideSize : ∀ s k b, (code s k b).natAbs ≤ 2 := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem outsideSpec : ∀ (a : Fin 16) (r : Fin 3) (k : D), (tri a (0+r)).natAbs ≤ 2 →
    ∃ s : State, tri a (2+r) = -rad s k := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem anyNeg : ∀ (a : Fin 16) (r : Fin 3), ∃ i : Fin 3, ∀ k : D, ∃ s : State,
    tri a (i+r) = -rad s k := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem faceLookup : ∀ (s : State) (k : D) (b : Bool), ∃ a : Fin 16,
    tri a = ![code s k b,rad s (k+1),-rad s k] := by decide
def Seam (s t : State) (k : D) : Prop :=
  (Starts s.dir k ↔ ¬ Starts t.dir (k+3)) ∧
    (k=s.dir → t.hand = if t.dir=k+2 then !s.hand else s.hand)
instance (s t : State) (k : D) : Decidable (Seam s t k) := by unfold Seam; infer_instance
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem seam_iff : ∀ (s t : State) (k : D),
    ((∃ b c : Bool, code s k b + code t (k+3) c = 0) ↔ Seam s t k ∧ Seam t s (k+3)) := by decide

def H (p : V) : V := (p.1-p.2,p.1+2*p.2)
theorem H_add (p q : V) : H (p+q) = H p + H q := by ext <;> simp [H] <;> ring
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem H_step : ∀ k : D, H (step k) = step k + step (k+1) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem shape : ∀ k : D, step (k+3) = -step k ∧
    step (k+1)-step k = step (k+2) ∧ step (k+5)=step k-step (k+1) ∧
    ((k+1)+3=k+4) ∧ ((k+2)+3=k+5) ∧ ((k+3)+2=k+5) ∧ ((k+5)+4=k+3) := by decide
end WW16

namespace WW16
open WWTorus
open OMA.S_mo_512428 (Triangle Assignment Valid face)

private theorem seams {g : V → State} (hg : HexValid g) :
    ∃ z : V → D → ℤ, (∀ p k, Allowed (g p) k (z p k)) ∧
    ∀ p k, z p k + z (p+step k) (k+3) = 0 := by
  classical
  have hh (p : V) (k : D) : ∃ b c : Bool, code (g p) k b + code (g (p+step k)) (k+3) c = 0 := by
    apply (seam_iff _ _ _).mpr
    refine ⟨hg p k,?_⟩
    have h := hg (p+step k) (k+3)
    have eq : p+step k+step (k+3) = p := by rw [(shape k).1]; abel
    simpa only [Seam,eq] using h
  let A (p : V) (k : D) := code (g p) k (hh p k).choose
  let z (p : V) (k : D) :=
    if k.val < 3 then A p k else -A (p+step k) (k+3)
  have half : ∀ k : D, ((k+3).val < 3 ↔ ¬ k.val < 3) ∧ (k+3)+3=k := by decide
  refine ⟨z,?_,?_⟩
  · intro p k
    by_cases h : k.val < 3
    · exact ⟨(hh p k).choose,by simp [z,h,A]⟩
    · obtain ⟨c,hc⟩ := (hh (p+step k) (k+3)).choose_spec
      have eq : p+step k+step (k+3) = p := by rw [(shape k).1]; abel
      change A (p+step k) (k+3) + code (g (p+step k+step (k+3))) ((k+3)+3) c = 0 at hc
      rw [eq,(half k).2] at hc
      refine ⟨c,?_⟩
      simp only [z,if_neg h]
      omega
  · intro p k
    obtain ⟨h,h'⟩ := half k
    have he : p+step k+step (k+3) = p := by rw [(shape k).1]; abel
    by_cases hh : k.val < 3 <;> simp [z,h,hh,h',he]

private def cl (v : V) := (v.2 - v.1) % 3
private def ind (v : V) : V := (v.1+(v.2-v.1)/3,(v.2-v.1)/3)
private theorem clH (p : V) : cl (H p) = 0 := by simp [cl,H]; omega
private theorem indH (p : V) : ind (H p) = p := by ext <;> simp [ind,H] <;> omega
private theorem Hindex {v : V} (h : cl v = 0) : H (ind v) = v := by
  unfold cl at h; ext <;> simp [ind,H]; omega
private theorem off (p : V) (k : D) : cl (H p+step k) ≠ 0 := by
  fin_cases k <;> simp [cl,H,step] <;> omega
private theorem three (v : V) (k : D) :
    cl v = 0 ∨ cl (v+step k) = 0 ∨ cl (v+step (k+1)) = 0 := by
  fin_cases k <;> simp [cl,step] <;> omega
private theorem nonnext {v : V} (h : cl v = 0) (k : D) : cl (v+step k) ≠ 0 := by
  simpa [Hindex h] using off (ind v) k

private def draw (g : V → State) (z : V → D → ℤ) (v : V) (k : D) : ℤ :=
  if cl v = 0 then -rad (g (ind v)) k
  else if cl (v+step k) = 0 then rad (g (ind (v+step k))) (k+3)
  else z (ind (v+step (k+1))) (k+4)

private theorem sectorFace {g : V → State} {z : V → D → ℤ}
    (p : V) (k : D) : face (draw g z) (H p) k =
    ![-rad (g p) k,z p k,rad (g p) (k+1)] := by
  have ix : ∀ j : D, (j+2)+1=j+3 ∧ (j+2)+4=j ∧ (j+4)+3=j+1 := by decide
  obtain ⟨i1,i2,i3⟩ := ix k
  have eq : H p+step k+step (k+2) = H p+step (k+1) := by
    rw [←(shape k).2.1]; abel
  have eq' : H p+step k+step (k+3) = H p := by rw [(shape k).1]; abel
  have en : H p+step (k+1)+step (k+4) = H p := by
    rw [← (shape k).2.2.2.1, (shape (k+1)).1]; abel
  funext i
  fin_cases i
  · change draw g z (H p) k = _
    simp [draw,clH,indH]
  · change draw g z (H p+step k) (k+2) = _
    simp [draw,off,eq,i1,i2,eq',indH]
  · change draw g z (H p+step (k+1)) (k+4) = _
    simp [draw,off,en,clH,indH,i3]

private theorem antipodal {g : V → State} {z : V → D → ℤ}
    (hz : ∀ p k, z p k+z (p+step k) (k+3) = 0) (v : V) (k : D) :
    draw g z v k + draw g z (v+step k) (k+3) = 0 := by
  have ix : ∀ j : D, (j+3)+3=j ∧ (j+3)+1=j+4 ∧ (j+3)+4=(j+4)+3 := by decide
  obtain ⟨i1,i2,i3⟩ := ix k
  have back : v+step k+step (k+3)=v := by rw [(shape k).1]; abel
  by_cases h : cl v=0
  · simp [draw,h,nonnext h,back,i1]
  by_cases hn : cl (v+step k)=0
  · simp [draw,h,hn]
  have hc : cl (v+step (k+1))=0 := (three v k).resolve_left h |>.resolve_left hn
  let p := ind (v+step (k+1))
  have hp : H p = v+step (k+1) := Hindex hc
  have eq : v+step k+step (k+4) = H (p+step (k+4)) := by
    rw [H_add,hp,H_step]
    have A : ∀ j : D, (j+4)+1 = j+5 := by decide
    rw [A,(shape k).2.2.1]; abel
  simp only [draw,h,hn,back,if_false,i2,i3,eq,indH]
  exact hz p (k+4)

private theorem shiftFace (f : Assignment) (v : V) (k : D) (i : Fin 3) :
    face f v k i = face f (v+step k) (k+2) (i+2) := by
  have eq : v+step k+step (k+2)=v+step (k+1) := by rw [←(shape k).2.1]; abel
  have ix : ∀ j : D, (j+2)+1=j+3 ∧ (j+2)+4=j ∧ (j+2)+2=j+4 := by decide
  obtain ⟨i1,i2,i3⟩ := ix k
  have back : v+step k+step (k+3)=v := by rw [(shape k).1]; abel
  fin_cases i
  · change f v k = f (v+step k+step ((k+2)+1)) ((k+2)+4)
    rw [i1,i2,back]
  · rfl
  · change f (v+step (k+1)) (k+4) = f (v+step k+step (k+2)) ((k+2)+2)
    rw [eq,i3]

theorem lift {g : V → State} (hg : HexValid g) : ∃ f, Valid tileSet f := by
  obtain ⟨z,ha,hz⟩ := seams hg
  let f := draw g z
  let good (v : V) (k : D) := ∃ t ∈ tileSet, ∃ r : Fin 3, ∀ i, face f v k i = t (i+r)
  have core (v : V) (k : D) (hc : cl v=0) : good v k := by
    obtain ⟨b,hb⟩ := ha (ind v) k
    obtain ⟨a,h⟩ := faceLookup (g (ind v)) k b
    refine ⟨tri a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,2,?_⟩
    have hf := sectorFace (g:=g) (z:=z) (ind v) k
    rw [Hindex hc,←hb] at hf
    intro i
    change face (draw g z) v k i = _
    rw [hf,h]
    fin_cases i <;> rfl
  have shift (v : V) (k : D) (h : good (v+step k) (k+2)) : good v k := by
    obtain ⟨t,ht,r,hr⟩ := h
    refine ⟨t,ht,2+r,fun i ↦ ?_⟩
    rw [shiftFace,hr,add_assoc]
  refine ⟨f,fun v k ↦ antipodal hz v k,?_⟩
  intro v k
  rcases three v k with h|h|h
  · exact core v k h
  · exact shift v k (core _ _ h)
  · apply shift v k
    apply shift
    have eq : v+step k+step (k+2)=v+step (k+1) := by rw [←(shape k).2.1]; abel
    exact core _ _ (eq ▸ h)
end WW16

namespace WW16
open WWTorus
open OMA.S_mo_512428 (Assignment Valid IsPeriod face)

private theorem unpack {f : Assignment} (hf : Valid tileSet f) (v : V) (k : D) :
    ∃ a : Fin 16, ∃ r : Fin 3, ∀ i : Fin 3, face f v k i = tri a (i+r) := by
  obtain ⟨t,ht,r,h⟩ := hf.2 v k
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨a,r,h⟩

private def Center (f : Assignment) (v : V) (s : State) : Prop := ∀ k, f v k = -rad s k

private theorem next {f : Assignment} (hf : Valid tileSet f) {v : V} {k : D} {s : State}
    (h : f v k = -rad s k) :
    Allowed s k (f (v+step k) (k+2)) ∧ f v (k+1) = -rad s (k+1) := by
  obtain ⟨a,r,hf'⟩ := unpack hf v k
  have fst := hf' 0
  have snd := hf' 1
  have third := hf' 2
  change f v k = _ at fst
  change f (v+step k) (k+2) = _ at snd
  change f (v+step (k+1)) (k+4) = _ at third
  obtain ⟨h1,h2⟩ := negSpec a r s k (fst.symm.trans h)
  rw [← snd] at h1
  have opp := hf.1 v (k+1)
  change f v (k+1) + f (v+step (k+1)) ((k+1)+3) = 0 at opp
  rw [(shape k).2.2.2.1,third,h2] at opp
  exact ⟨h1,by omega⟩

private theorem ringCenter {f : Assignment} (hf : Valid tileSet f) {v : V} {k : D} {s : State}
    (h : f v k = -rad s k) : Center f v s := by
  intro d
  have cycle : ∀ j k : D, j = k ∨ j = (k+1) ∨ j = ((k+1)+1) ∨ j = (((k+1)+1)+1) ∨ j = ((((k+1)+1)+1)+1) ∨ j = (((((k+1)+1)+1)+1)+1) := by decide
  have h1 := (next hf h).2
  have h2 := (next hf h1).2
  have h3 := (next hf h2).2
  have h4 := (next hf h3).2
  have h5 := (next hf h4).2
  rcases cycle d k with h' | h' | h' | h' | h' | h' <;> rw [h'] <;> assumption

private theorem originCenter {f : Assignment} (hf : Valid tileSet f) :
    ∃ v s, Center f v s := by
  obtain ⟨a,r,h⟩ := unpack hf 0 0
  obtain ⟨i,hi⟩ := anyNeg a r
  fin_cases i
  · obtain ⟨s,hs⟩ := hi 0
    exact ⟨0,s,ringCenter hf ((h 0).trans hs)⟩
  · obtain ⟨s,hs⟩ := hi 2
    exact ⟨0+step 0,s,ringCenter hf ((h 1).trans hs)⟩
  · obtain ⟨s,hs⟩ := hi 4
    exact ⟨0+step 1,s,ringCenter hf ((h 2).trans hs)⟩

private theorem neighborCenter {f : Assignment} (hf : Valid tileSet f) {v : V} {s : State}
    (hc : Center f v s) (k : D) : ∃ t, Center f (v+H (step k)) t := by
  obtain ⟨b,hb⟩ := (next hf (hc k)).1
  let w := v+step (k+1)
  have eql : (v+step k)+step (k+2) = w := by rw [← (shape k).2.1]; dsimp [w]; abel
  have hop := hf.1 (v+step k) (k+2)
  change f (v+step k) (k+2) + f ((v+step k)+step (k+2)) ((k+2)+3) = 0 at hop
  rw [eql,(shape k).2.2.2.2.1,←hb] at hop
  obtain ⟨a,r,h⟩ := unpack hf w (k+5)
  have h0 := h 0
  change f w (k+5) = tri a (0+r) at h0
  have he : tri a (0+r) = -code s k b := by omega
  have hs := outsideSpec a r (k+3) (by rw [he,Int.natAbs_neg]; exact outsideSize _ _ _)
  obtain ⟨t,ht⟩ := hs
  have h2 := (h 2).trans ht
  change f (w+step ((k+5)+1)) ((k+5)+4) = -rad t (k+3) at h2
  have red : ∀ j : D, (j+5)+1=j := by decide
  rw [red,(shape k).2.2.2.2.2.2] at h2
  have eq : w+step k = v+H (step k) := by dsimp [w]; rw [H_step]; abel
  rw [eq] at h2
  exact ⟨t,ringCenter hf h2⟩

private theorem walk (P : V → Prop) (h0 : P 0) (h : ∀ p k, P p → P (p+step k)) (p : V) : P p := by
  have a (x : ℤ) : P (x,0) := by
    induction x using Int.induction_on with
    | zero => exact h0
    | succ n ih => simpa [step] using h _ 0 ih
    | pred n ih => simpa [step,sub_eq_add_neg] using h _ 3 ih
  have b (x y : ℤ) : P (x,y) := by
    induction y using Int.induction_on with
    | zero => exact a x
    | succ n ih => simpa [step] using h _ 1 ih
    | pred n ih => simpa [step,sub_eq_add_neg] using h _ 4 ih
  exact b p.1 p.2

private noncomputable def stateAt (z : ℤ) : State :=
  if h : ∃ s, z = -rad s 0 then h.choose else ⟨0,false⟩
private theorem readCenter {f : Assignment} {v : V} {s : State} (hc : Center f v s) :
    stateAt (f v 0) = s := by
  have he : ∃ t, f v 0 = -rad t 0 := ⟨s,hc 0⟩
  rw [stateAt,dif_pos he]
  apply rad_inj 0
  have := he.choose_spec
  have := hc 0
  omega

private theorem signedSeam {f : Assignment} (hf : Valid tileSet f) {v : V} {s t : State}
    (hc : Center f v s) (k : D) (hc' : Center f (v+H (step k)) t) : Seam s t k := by
  obtain ⟨a,ha⟩ := (next hf (hc k)).1
  obtain ⟨b,hb⟩ := (next hf (hc' (k+3))).1
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := shape k
  have eq : v+H (step k)+step (k+3) = v+step (k+1) := by rw [H_step,h1]; abel
  rw [eq,h6] at hb
  have h := hf.1 (v+step k) (k+2)
  change f (v+step k) (k+2) + f (v+step k+step (k+2)) ((k+2)+3) = 0 at h
  have eq' : v+step k+step (k+2) = v+step (k+1) := by rw [←h2]; abel
  rw [eq',h5,←ha,←hb] at h
  exact ((seam_iff s t k).mp ⟨a,b,h⟩).1

private theorem periods {f : Assignment} {m n : ℤ} (hx : IsPeriod f (m,0)) (hy : IsPeriod f (0,n))
    (a b : ℤ) : IsPeriod f (a*m,b*n) := by
  intro p d
  have xper : Function.Periodic (fun x ↦ f (x,p.2+b*n) d) m := by
    intro x; simpa using hx (x,p.2+b*n) d
  have yper : Function.Periodic (fun y ↦ f (p.1,y) d) n := by
    intro y; simpa using hy (p.1,y) d
  calc f (p+(a*m,b*n)) d = f (p.1,p.2+b*n) d := by
         change f (p.1+a*m,p.2+b*n) d = _
         simpa using xper.int_mul a p.1
       _ = f p d := by simpa using yper.int_mul b p.2

theorem extract {f : Assignment} (hf : Valid tileSet f) {m n : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hx : IsPeriod f (m,0)) (hy : IsPeriod f (0,n)) :
    ∃ (g : V → State) (L : ℤ), 0 < L ∧ HexValid g ∧ HexPeriod g (L,0) ∧ HexPeriod g (0,L) := by
  obtain ⟨c,s,hs⟩ := originCenter hf
  have allcent (p : V) : ∃ t, Center f (c+H p) t := by
    apply walk (fun p ↦ ∃ t, Center f (c+H p) t) _ _ p
    · change ∃ t, Center f (c+0) t
      rw [add_zero]; exact ⟨s,hs⟩
    · intro p k h
      obtain ⟨u,hu⟩ := h
      rw [H_add,←add_assoc]
      exact neighborCenter hf hu k
  let g (p : V) := stateAt (f (c+H p) 0)
  have hc (p : V) : Center f (c+H p) (g p) := by
    obtain ⟨t,ht⟩ := allcent p; simpa [g,readCenter ht] using ht
  have hper (u : V) (pu : IsPeriod f (H u)) : HexPeriod g u := by
    intro p; dsimp [g]; rw [H_add,←add_assoc,pu _ 0]
  refine ⟨g,m*n,mul_pos hm hn,?_,?_,?_⟩
  · intro p k
    apply signedSeam hf (hc p) k
    simpa [H_add,add_assoc] using hc (p+step k)
  · apply hper
    have he : H (m*n,0) = (n*m,m*n) := by ext <;> simp [H]; ring
    rw [he]; exact periods hx hy n m
  · apply hper
    have he : H (0,m*n) = ((-n)*m,(2*m)*n) := by ext <;> simp [H] <;> ring
    rw [he]; exact periods hx hy (-n) (2*m)
end WW16

theorem OMA.solution : type_of% @OMA.S_mo_512428.main := by
  refine ⟨WW16.tileSet, WW16.small, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := WWTorus.Example.hex_exists
    exact WW16.lift hg
  · intro f hv u hp
    by_contra hu
    obtain ⟨f', m, n, hv', hm, hn, hx, hy⟩ :=
      TilePeriod.rectangular_of_period hv hu hp
    obtain ⟨g, L, hL, hg, he, hf⟩ := WW16.extract hv' hm hn hx hy
    obtain ⟨N, hN⟩ : ∃ N : ℕ, L = N := ⟨L.toNat, by omega⟩
    subst L
    have hpos : 0 < N := by omega
    exact WWTorus.no_growth_of_periods hg hpos he hf
      (WWTorus.GrowthProof.growth_of_nearGuard hg (WWTorus.nearGuard_of_periods hg hpos he hf))
