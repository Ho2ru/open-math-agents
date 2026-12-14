import OMAStatements.S_mo_515627

/-
MathOverflow 515627. Recovery from one optimal edge or two optimal endpoints.
Credit: @Ho2ru

A query compares three families of tours. Each input vertex is replaced by
two six-vertex graphs. Their three cheapest traversals share no edge, so
any single optimal edge rules out one family while preserving a minimizer.
A two-list algorithm shrinks the search space using this operation twice
per split. In particular no consistency between oracle tie choices is needed.

The endpoint variant uses the potential shift of RGerhardt-Pressmind
(mo-515627.R1.H2). The low-level instruction lemmas below are adapted
from svengeboers' mo-515627.R1.H3, PR 199101. The three-family comparison,
decoding and two-list search are proved here directly from the original
definitions. No auxiliary problem is imported.
-/

/- Segment -/

namespace OMA.Lift
open OMA.S_mo_515627

abbrev Word := List ℕ
abbrev Edge := ℕ × ℕ

def start (p : Word) (z : ℕ) : ℕ := p.headD z
def edges (p : Word) (z : ℕ) : List Edge := p.zip (p.tail ++ [z])
def ring (p : Word) : List Edge := edges p (start p 0)
def total (w : ℕ → ℕ → ℝ) (es : List Edge) : ℝ :=
  (es.map (fun e => w e.1 e.2)).sum

@[simp] theorem starts (a z : ℕ) (t : Word) : start (a::t) z = a := rfl
@[simp] theorem start_nil (z : ℕ) : start [] z = z := rfl
@[simp] theorem edges_nil (z : ℕ) : edges [] z = [] := rfl

theorem step_edges (a : ℕ) (t : Word) (z : ℕ) :
    edges (a::t) z = (a,start t z) :: edges t z := by
  cases t <;> rfl

theorem edges_append (p q : Word) (z : ℕ) :
    edges (p ++ q) z = edges p (start q z) ++ edges q z := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.cons_append, step_edges, step_edges a p, ih, List.cons_append]
    cases p <;> rfl

theorem edges_last {p : Word} {v : ℕ} (h : p.getLast? = some v) (z : ℕ) :
    edges p z = p.zip p.tail ++ [(v,z)] := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    cases p with
    | nil =>
      have ha : a = v := Option.some.inj h
      subst a
      rfl
    | cons b p =>
      rw [step_edges, ih (by simpa using h)]
      rfl

@[simp] theorem total_append (w : ℕ → ℕ → ℝ) (p q : List Edge) :
    total w (p ++ q) = total w p + total w q := by
  simp [total]

@[simp] theorem total_cons (w : ℕ → ℕ → ℝ) (a b : ℕ) (p : List Edge) :
    total w ((a,b)::p) = w a b + total w p := by
  simp [total]

theorem ring_cost (w : ℕ → ℕ → ℝ) (p : Word) :
    tourCost w p = total w (ring p) := by
  have aux (a : ℕ) (q : Word) (z : ℕ) :
      walkCost w a q z = total w (edges (a::q) z) := by
    induction q generalizing a with
    | nil => simp [walkCost, step_edges, total]
    | cons b t ih =>
      rw [walkCost, step_edges, total_cons, starts, ih]
  cases p with
  | nil => simp [tourCost, total, ring]
  | cons a q => exact aux a q a

theorem ring_perm (p q : Word) : (ring (p ++ q)).Perm (ring (q ++ p)) := by
  cases p with
  | nil => simp
  | cons a p =>
    cases q with
    | nil => simp
    | cons b q =>
      unfold ring
      rw [edges_append, edges_append]
      exact List.perm_append_comm

theorem ring_mem (a b : ℕ) (p : Word) :
    onTour a b p ↔ (a,b) ∈ ring p ∨ (b,a) ∈ ring p := by
  cases p with
  | nil => simp [onTour, ring]
  | cons a t => rfl

theorem ring_arcs (p : Word) : ring p = p.zip (p.drop 1 ++ p.take 1) := by
  cases p <;> rfl

theorem endpoints_in {p : Word} {z a b : ℕ} (he : (a,b) ∈ edges p z) :
    a ∈ p ∧ (b ∈ p ∨ b = z) := by
  induction p with
  | nil => simp at he
  | cons x t ih =>
    rw [step_edges, List.mem_cons] at he
    rcases he with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      cases t <;> simp
    · obtain ⟨ha,hb⟩ := ih h
      simp only [List.mem_cons]
      exact ⟨.inr ha, hb.imp_left Or.inr⟩

def group (v : ℕ) := v / 12
def localId (v : ℕ) := v % 12
def node (u t : ℕ) := 12*u+t

theorem one_visit (a : ℕ) (p : Word) :
    ∃ r s : Word, a::p = (a::r) ++ s ∧ (∀ v ∈ a::r, group v = group a) ∧
      (∀ v ∈ s.head?, group v ≠ group a) := by
  induction p generalizing a with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons b p ih =>
    by_cases h : group b = group a
    · obtain ⟨r,s,hr,hu,hv⟩ := ih b
      refine ⟨b::r,s,congrArg (List.cons a) hr, ?_, ?_⟩
      · intro v hmem
        rcases List.mem_cons.mp hmem with rfl|hm
        · rfl
        · exact (hu v hm).trans h
      · intro v hm
        rw [← h]
        exact hv v hm
    · exact ⟨[], b::p, rfl, by simp, by simpa using h⟩

theorem visit_bound {p : Word} {u : ℕ} (hn : p.Nodup)
    (hu : ∀ v ∈ p, group v = u) :
    p.length ≤ 12 ∧ (p.length = 12 → (p.map localId).Perm (List.range 12)) := by
  have hf : Set.InjOn localId {v | v ∈ p} := by
    intro a ha b hb he
    have h₁ := hu a ha
    have h₂ := hu b hb
    unfold localId at he
    unfold group at h₁ h₂
    omega
  have hd := hn.map_on (f := localId) (fun _ ha _ hb he => hf ha hb he)
  have hs : p.map localId ⊆ List.range 12 := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hl := hd.length_le_of_subset hs
  simp only [List.length_map, List.length_range] at hl
  exact ⟨hl,fun h => (List.subperm_of_subset hd hs).perm_of_length_le (by simp [h])⟩

end OMA.Lift

/- Prism -/

namespace OMA.Prism

def X (i : ℕ) : ℕ := if i = 0 then 0 else if i = 1 then 2 else 3

def Y (i : ℕ) : ℕ := if i = 0 then 5 else if i = 1 then 1 else 4

def P (i : ℕ) : List ℕ :=
  if i = 0 then [0,3,1,4,2,5] else if i = 1 then [2,4,5,3,0,1] else [3,1,0,2,5,4]

def rowCost (i : ℕ) : ℕ := if i = 1 then 5 else 4

def weight (u v : ℕ) : ℕ :=
  match min u v, max u v with
  | 0, 3 | 1, 3 | 2, 5 | 4, 5 => 0
  | 0, 1 | 2, 4 => 1
  | 0, 2 | 1, 4 | 3, 5 => 3
  | _, _ => 600

theorem weight_symm (u v : ℕ) : weight u v = weight v u := by
  unfold weight
  rw [min_comm u v, max_comm u v]

def cost (p : List ℕ) : ℕ := (List.zipWith weight p p.tail).sum

def hasEdge (a b : ℕ) (p : List ℕ) : Prop :=
  (a,b) ∈ p.zip p.tail ∨ (b,a) ∈ p.zip p.tail

theorem canonical {i : ℕ} (hi : i < 3) :
    (P i).Perm [0,1,2,3,4,5] ∧ (P i).head? = some (X i) ∧
      (P i).getLast? = some (Y i) ∧ cost (P i) = rowCost i := by
  interval_cases i <;> decide +kernel

private def checkTail (i : ℕ) (t : List ℕ) : Bool :=
  let p := X i :: t
  decide ((p.getLast? = some 5 ∨ p.getLast? = some 1 ∨ p.getLast? = some 4) →
    rowCost i ≤ cost p ∧ (cost p = rowCost i → p = P i))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem checked {i : ℕ} (hi : i < 3) :
    (([0,1,2,3,4,5].erase (X i)).permutations').all (checkTail i) = true := by
  interval_cases i <;> decide +kernel

theorem optimal {i j : ℕ} {p : List ℕ} (hi : i < 3) (hj : j < 3)
    (hp : p.Perm [0,1,2,3,4,5]) (h : p.head? = some (X i))
    (l : p.getLast? = some (Y j)) :
    rowCost i ≤ cost p ∧ (cost p = rowCost i → p = P i ∧ j = i) := by
  cases p with
  | nil => simp at h
  | cons v t =>
    have hv : v = X i := Option.some.inj h
    subst v
    have hperm := hp.erase (X i)
    rw [List.erase_cons_head] at hperm
    have hc := List.all_eq_true.mp (checked hi) t (List.mem_permutations'.mpr hperm)
    simp only [checkTail, decide_eq_true_eq] at hc
    have hy : (X i :: t).getLast? = some 5 ∨ (X i :: t).getLast? = some 1 ∨
        (X i :: t).getLast? = some 4 := by
      rw [l]
      interval_cases j <;> decide
    obtain ⟨hle, heq⟩ := hc hy
    refine ⟨hle, fun hcost => ⟨heq hcost, ?_⟩⟩
    rw [heq hcost, (canonical hi).2.2.1] at l
    interval_cases i <;> interval_cases j <;> simp [Y] at l ⊢

theorem no_common (a b : ℕ) :
    ¬ (hasEdge a b (P 0) ∧ hasEdge a b (P 1) ∧ hasEdge a b (P 2)) := by
  simp [hasEdge, P, List.zip, List.zipWith]
  omega

end OMA.Prism

/- Block -/

namespace OMA.Prism

def port (v : ℕ) : Prop := ∃ i < 3, v % 6 = Y i

def link (u v : ℕ) : ℕ :=
  if u = v then if u = 2 then 20 else if u = 0 ∨ u = 3 then 22 else 600 else 600

def internal (u v : ℕ) : ℕ :=
  if u < 6 ↔ v < 6 then weight (u % 6) (v % 6) else link (u % 6) (v % 6)

def internalCost (p : List ℕ) : ℕ := (List.zipWith internal p p.tail).sum

def itinerary (i : ℕ) : List ℕ := (P i).reverse ++ (P i).map (· + 6)

theorem block_canonical {i : ℕ} (hi : i < 3) :
    (itinerary i).Perm (List.range 12) ∧ (itinerary i).head? = some (Y i) ∧
      (itinerary i).getLast? = some (Y i + 6) ∧ internalCost (itinerary i) = 30 := by
  interval_cases i <;> decide +kernel

theorem internal_symm (u v : ℕ) : internal u v = internal v u := by
  have hs : link (u % 6) (v % 6) = link (v % 6) (u % 6) := by
    by_cases he : u % 6 = v % 6
    · rw [he]
    · simp [link, he, Ne.symm he]
  unfold internal
  by_cases h : u < 6 ↔ v < 6
  · rw [if_pos h, if_pos h.symm, weight_symm (u % 6)]
  · rw [if_neg h, if_neg (mt Iff.symm h), hs]

private theorem cost_step (u v : ℕ) (t : List ℕ) :
    internalCost (u :: v :: t) = internal u v + internalCost (v :: t) := by
  simp [internalCost]

private theorem cost_split (s : List ℕ) (a b : ℕ) (t : List ℕ) :
    internalCost (s ++ a :: b :: t) =
      internalCost (s ++ [a]) + internal a b + internalCost (b :: t) := by
  induction s with
  | nil => simp [internalCost]
  | cons x xs ih =>
    cases xs with
    | nil => simp [internalCost, Nat.add_assoc]
    | cons y ys =>
      simp only [List.cons_append] at ih ⊢
      rw [cost_step x, cost_step x, ih]
      omega

theorem internalCost_reverse (p : List ℕ) : internalCost p.reverse = internalCost p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b s =>
      rw [List.reverse_cons] at ih
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      change internalCost (s.reverse ++ b :: a :: []) = _
      rw [cost_split, ih, cost_step a, internal_symm b a]
      simp [internalCost, Nat.add_comm]

private theorem crossing {p : List ℕ} (hl : ∃ a ∈ p, a < 6) (hr : ∃ b ∈ p, 6 ≤ b) :
    ∃ s a b t, p = s ++ a :: b :: t ∧ ¬ (a < 6 ↔ b < 6) := by
  induction p with
  | nil => simp at hl
  | cons x xs ih =>
    cases xs with
    | nil => simp at hl hr; omega
    | cons y ys =>
      by_cases h : x < 6 ↔ y < 6
      · obtain ⟨a, ha, hla⟩ := hl
        obtain ⟨b, hb, hrb⟩ := hr
        have hleft : ∃ z ∈ y :: ys, z < 6 := by
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨y, List.mem_cons_self, h.mp hla⟩
          · exact ⟨a, ha, hla⟩
        have hright : ∃ z ∈ y :: ys, 6 ≤ z := by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨y, List.mem_cons_self, by omega⟩
          · exact ⟨b, hb, hrb⟩
        obtain ⟨s, c, d, t, he, hd⟩ := ih hleft hright
        exact ⟨x :: s, c, d, t, congrArg (List.cons x) he, hd⟩
      · exact ⟨[], x, y, ys, rfl, h⟩

private theorem mixed_cost {p : List ℕ} (hl : ∃ a ∈ p, a < 6) (hr : ∃ b ∈ p, 6 ≤ b) :
    20 ≤ internalCost p := by
  obtain ⟨s, a, b, t, rfl, hd⟩ := crossing hl hr
  have h : 20 ≤ internal a b := by
    simp only [internal, if_neg hd, link]
    split_ifs <;> decide
  rw [cost_split]
  omega

private theorem link_small {u v : ℕ} (h : link u v ≤ 30) :
    20 ≤ link u v ∧ ∃ i < 3, u = X i ∧ v = X i ∧ link u v + 2 * rowCost i = 30 := by
  by_cases hEq : u = v
  · subst v
    have hval : u = 0 ∨ u = 2 ∨ u = 3 := by
      unfold link at h
      split_ifs at h <;> omega
    rcases hval with rfl | rfl | rfl
    · exact ⟨by decide, 0, by decide⟩
    · exact ⟨by decide, 1, by decide⟩
    · exact ⟨by decide, 2, by decide⟩
  · simp [link, hEq] at h

private theorem cost_inside (p : List ℕ) (hs : ∀ a ∈ p, ∀ b ∈ p, a < 6 ↔ b < 6) :
    internalCost p = cost (p.map (· % 6)) := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b l =>
      have hh := hs a (by simp) b (by simp)
      have ht := ih (fun x hx y hy =>
        hs x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
      rw [cost_step, ht]
      simp [internal, hh, cost]

private theorem ending {p : List ℕ} (hne : p ≠ []) (hp : ∀ v ∈ p.getLast?, port v) :
    ∃ i < 3, (p.map (· % 6)).getLast? = some (Y i) := by
  have he := List.getLast?_eq_some_getLast hne
  obtain ⟨i, hi, hy⟩ := hp (p.getLast hne) (by rw [he]; rfl)
  exact ⟨i, hi, by rw [List.getLast?_map, he]; exact congrArg some hy⟩

private theorem same_map {p : List ℕ} {f : ℕ → ℕ} (h : ∀ x ∈ p, f x = x) :
    p.map f = p := by
  calc
    _ = p.map id := List.map_congr_left h
    _ = p := by simp

private theorem directed {s t : List ℕ} {a b : ℕ} (ha : a < 6) (hb : 6 ≤ b)
    (hp : (s ++ a :: b :: t).Perm (List.range 12))
    (hle : ∀ v ∈ (s ++ a :: b :: t).head?, port v)
    (hre : ∀ v ∈ (s ++ a :: b :: t).getLast?, port v)
    (hc : internalCost (s ++ a :: b :: t) ≤ 30) :
    internalCost (s ++ a :: b :: t) = 30 ∧
      ∃ i < 3, s ++ a :: b :: t = itinerary i := by
  let L := s ++ [a]
  let R := b :: t
  have hLR : s ++ a :: b :: t = L ++ R := by simp [L, R]
  have hperm : (L ++ R).Perm (List.range 12) := hLR ▸ hp
  have hsplit : internalCost (s ++ a :: b :: t) =
      internalCost L + link (a % 6) (b % 6) + internalCost R := by
    rw [cost_split, internal, if_neg (show ¬ (a < 6 ↔ b < 6) by omega)]
  obtain ⟨hmin, i, hi, hx, hx', hrow⟩ := link_small
    (show link (a % 6) (b % 6) ≤ 30 by omega)
  have hL : ∀ x ∈ L, x < 6 := by
    intro x h
    by_contra! hn
    have := mixed_cost (p := L) ⟨a, by simp [L], ha⟩ ⟨x, h, hn⟩
    omega
  have hR : ∀ x ∈ R, 6 ≤ x := by
    intro x h
    by_contra! hn
    have := mixed_cost (p := R) ⟨x, h, hn⟩ ⟨b, List.mem_cons_self, hb⟩
    omega
  have hLp : (L.reverse.map (· % 6)).Perm [0,1,2,3,4,5] := by
    have h := hperm.filter (fun x => decide (x < 6))
    rw [List.filter_append, (List.filter_eq_self (l := L) (p := fun x => decide (x < 6))).mpr (by simpa using hL),
      (List.filter_eq_nil_iff (l := R) (p := fun x => decide (x < 6))).mpr (by simpa using hR), List.append_nil] at h
    exact ((List.reverse_perm L).trans h).map (· % 6)
  have hRp : (R.map (· % 6)).Perm [0,1,2,3,4,5] := by
    have h := hperm.filter (fun x => decide (6 ≤ x))
    rw [List.filter_append, (List.filter_eq_nil_iff (l := L) (p := fun x => decide (6 ≤ x))).mpr (by simpa using hL),
      (List.filter_eq_self (l := R) (p := fun x => decide (6 ≤ x))).mpr (by simpa using hR), List.nil_append] at h
    exact h.map (· % 6)
  have hLlast : ∀ v ∈ L.reverse.getLast?, port v := by
    rw [List.getLast?_reverse]
    cases s <;> exact hle
  have hRlast : ∀ v ∈ R.getLast?, port v := by
    rw [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_cons] at hre
    unfold R
    rw [List.getLast?_cons]
    exact hre
  obtain ⟨j, hj, hjy⟩ := ending (by simp [L]) hLlast
  obtain ⟨k, hk, hky⟩ := ending (by simp [R]) hRlast
  have hLc : internalCost L = cost (L.reverse.map (· % 6)) := by
    rw [← internalCost_reverse L]
    apply cost_inside
    intro x hx y hy
    exact iff_of_true (hL x (List.mem_reverse.mp hx)) (hL y (List.mem_reverse.mp hy))
  have hRc : internalCost R = cost (R.map (· % 6)) := by
    apply cost_inside
    intro x hx y hy
    exact iff_of_false (not_lt.mpr (hR x hx)) (not_lt.mpr (hR y hy))
  obtain ⟨hlb, hlu⟩ := optimal hi hj hLp (by
    unfold L
    rw [List.head?_map, List.head?_reverse, List.getLast?_concat]
    exact congrArg some hx) hjy
  obtain ⟨hrb, hru⟩ := optimal hi hk hRp (by
    rw [List.head?_map]
    exact congrArg some hx') hky
  have hleft := (hlu (by omega)).1
  have hright := (hru (by omega)).1
  have hlid : L.map (· % 6) = L := same_map (fun x h => Nat.mod_eq_of_lt (hL x h))
  rw [List.map_reverse, hlid] at hleft
  have hrid : (P i).map (· + 6) = R := by
    rw [← hright, List.map_map]
    apply same_map
    intro x hx
    have hx₁ := hR x hx
    have hx₂ := List.mem_range.mp (hperm.mem_iff.mp (List.mem_append_right L hx))
    change x % 6 + 6 = x
    omega
  exact ⟨by omega, i, hi, by rw [hLR, itinerary, hrid, ← List.reverse_eq_iff.mp hleft]⟩

theorem block_optimal {p : List ℕ} (hp : p.Perm (List.range 12))
    (hle : ∀ v ∈ p.head?, port v) (hre : ∀ v ∈ p.getLast?, port v)
    (hc : internalCost p ≤ 30) :
    internalCost p = 30 ∧ ∃ i < 3, p = itinerary i ∨ p = (itinerary i).reverse := by
  have hl : 0 ∈ p := hp.mem_iff.mpr (by decide)
  have hr : 6 ∈ p := hp.mem_iff.mpr (by decide)
  obtain ⟨s, a, b, t, he, hd⟩ := crossing ⟨0, hl, by decide⟩ ⟨6, hr, by decide⟩
  by_cases ha : a < 6
  · subst p
    obtain ⟨hc', i, hi, h⟩ := directed (b := b) ha (by omega) hp hle hre hc
    exact ⟨hc', i, hi, Or.inl h⟩
  · have hrev : p.reverse = t.reverse ++ b :: a :: s.reverse := by
      rw [he]
      simp [List.reverse_cons]
    have hp' := (List.reverse_perm p).trans hp
    have hle' : ∀ v ∈ p.reverse.head?, port v := by simpa using hre
    have hre' : ∀ v ∈ p.reverse.getLast?, port v := by simpa using hle
    have hc' : internalCost p.reverse ≤ 30 := by rwa [internalCost_reverse]
    rw [hrev] at hp' hle' hre' hc'
    obtain ⟨heq, i, hi, h⟩ := directed (a := b) (b := a) (by omega) (by omega) hp' hle' hre' hc'
    rw [← hrev, internalCost_reverse] at heq
    exact ⟨heq, i, hi, Or.inr (List.reverse_eq_iff.mp (hrev.trans h))⟩

end OMA.Prism

/- Visit -/

namespace OMA.Lift
open OMA.Prism

abbrev Matrix := ℕ → ℕ → ℕ → ℝ

def tag (a : ℕ) := if a % 6 = 5 then 0 else if a % 6 = 1 then 1 else 2

theorem tagY {i : ℕ} (hi : i < 3) :
    tag (Y i) = i ∧ tag (Y i + 6) = i ∧ Y i < 6 := by
  interval_cases i <;> decide

def entry (i : ℕ) (rev : Bool) := if rev then Y i + 6 else Y i
def exitId (i : ℕ) (rev : Bool) := entry i (!rev)
def route (i : ℕ) (rev : Bool) := if rev then (itinerary i).reverse else itinerary i

def change (a b : ℕ) : Prop :=
  (a = Y (tag a) + 6 ∧ b = Y (tag a)) ∨
  (a = Y (tag a) ∧ b = Y (tag a) + 6)

instance (a b : ℕ) : Decidable (change a b) := by unfold change; infer_instance

noncomputable def query (c : Matrix) (a b : ℕ) : ℝ :=
  if group a = group b then (internal (localId a) (localId b) : ℝ)
  else if change (localId a) (localId b) then
    450 + if 6 ≤ localId a then c (tag (localId a)) (group a) (group b)
          else c (tag (localId a)) (group b) (group a)
  else 600

theorem tag_lt (a : ℕ) : tag a < 3 := by unfold tag; split_ifs <;> decide

theorem flip_change {a b : ℕ} (h : change a b) :
    change b a ∧ tag b = tag a ∧ (6 ≤ a ↔ ¬ 6 ≤ b) ∧ port a ∧ port b := by
  have hi := tag_lt a
  generalize ht : tag a = i at hi
  unfold change at h
  rw [ht] at h
  have hp : port (Y i) := ⟨i,hi, Nat.mod_eq_of_lt (tagY hi).2.2⟩
  have hq : port (Y i + 6) := ⟨i,hi, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (tagY hi).2.2]⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨?_, ?_, ?_, hq, hp⟩
    · unfold change
      rw [(tagY hi).1]
      exact Or.inr ⟨rfl,rfl⟩
    · exact (tagY hi).1
    · have := (tagY hi).2.2
      omega
  · refine ⟨?_, ?_, ?_, hp, hq⟩
    · unfold change
      rw [(tagY hi).2.1]
      exact Or.inl ⟨rfl,rfl⟩
    · exact (tagY hi).2.1
    · have := (tagY hi).2.2
      omega

theorem query_symm (c : Matrix) (a b : ℕ) : query c a b = query c b a := by
  unfold query
  by_cases h : group a = group b
  · rw [if_pos h, if_pos h.symm, internal_symm]
  rw [if_neg h, if_neg (Ne.symm h)]
  by_cases g : change (localId a) (localId b)
  · obtain ⟨g',he,hs,_⟩ := flip_change g
    rw [if_pos g, if_pos g', he]
    split_ifs <;> simp_all
  · rw [if_neg g, if_neg (fun e => g (flip_change e).1)]

noncomputable def debt (a : ℕ) : ℝ :=
  open Classical in if port (localId a) then 0 else 50

theorem debt_bounds (a : ℕ) : 0 ≤ debt a ∧ debt a ≤ 50 := by
  unfold debt
  split <;> norm_num

def Nonnegative (c : Matrix) := ∀ i u v, i < 3 → 0 ≤ c i u v

theorem cross_cost {c : Matrix} (hc : Nonnegative c) {a b : ℕ} (hn : group a ≠ group b) :
    450 ≤ query c a b ∧
    (query c a b < 600 → change (localId a) (localId b) ∧ debt b = 0) := by
  unfold query
  rw [if_neg hn]
  split
  next g =>
    refine ⟨?_, fun _ => ⟨g,?_⟩⟩
    · split <;> exact le_add_of_nonneg_right (hc _ _ _ (tag_lt _))
    · exact if_pos (flip_change g).2.2.2.2
  next => norm_num

theorem local_cost (c : Matrix) {p : Word} {u : ℕ} (hu : ∀ v ∈ p, group v = u) :
    total (query c) (p.zip p.tail) = (internalCost (p.map localId) : ℝ) := by
  induction p with
  | nil => simp [total, internalCost]
  | cons a p ih =>
    cases p with
    | nil => simp [total, internalCost]
    | cons b p =>
      have h := ih (fun v hv => hu v (by simp [hv]))
      have hab := (hu a (by simp)).trans (hu b (by simp)).symm
      change total _ ((a,b) :: (b::p).zip (b::p).tail) = _
      rw [total_cons, h, query, if_pos hab]
      simp [internalCost]

def GoodVisit (p : Word) (z : ℕ) :=
    ∃ i < 3, ∃ rev : Bool, p.map localId = route i rev ∧ localId z = entry i rev

theorem visit_estimate {c : Matrix} (hc : Nonnegative c) {a z : ℕ} {p : Word}
    (hn : (a::p).Nodup) (hu : ∀ v ∈ a::p, group v = group a) (hz : group a ≠ group z) :
    40 * ((a::p).length : ℝ) + debt z ≤ debt a + total (query c) (edges (a::p) z) ∧
    (debt a + total (query c) (edges (a::p) z) < 40 * ((a::p).length : ℝ) + debt z + 1 →
      GoodVisit (a::p) z) := by
  classical
  obtain ⟨v,hv⟩ : ∃ v, (a::p).getLast? = some v :=
    ⟨_,List.getLast?_eq_some_getLast (by simp)⟩
  have hg := hu v (List.mem_of_getLast? hv)
  obtain ⟨hl,hperm⟩ := visit_bound hn hu
  obtain ⟨hcost,hsmall⟩ := cross_cost hc (a := v) (b := z) (by rwa [hg])
  rw [edges_last hv, total_append, local_cost c hu, total_cons]
  have hempty : total (query c) [] = 0 := rfl
  rw [hempty, add_zero]
  have ha := (debt_bounds a).1
  have hb := (debt_bounds z).2
  have hr : ((a::p).length : ℝ) ≤ 12 := by exact_mod_cast hl
  have hi : 0 ≤ (internalCost ((a::p).map localId) : ℝ) := by positivity
  by_cases hcross : query c v z < 600
  case neg => constructor <;> intros <;> linarith
  obtain ⟨hchange,hd⟩ := hsmall hcross
  rw [hd]
  by_cases hlen : (a::p).length = 12
  case neg =>
    have hshort : ((a::p).length : ℝ) ≤ 11 := by exact_mod_cast (show (a::p).length ≤ 11 by omega)
    constructor <;> intros <;> linarith
  rw [hlen]
  norm_num only
  by_cases hport : port (localId a)
  case neg =>
    have hx : debt a = 50 := if_neg hport
    constructor <;> intros <;> linarith
  by_cases hlim : internalCost ((a::p).map localId) ≤ 30
  case neg =>
    have hx : 31 ≤ (internalCost ((a::p).map localId) : ℝ) :=
      by exact_mod_cast (show 31 ≤ internalCost ((a::p).map localId) by omega)
    constructor <;> intros <;> linarith
  have last : ((a::p).map localId).getLast? = some (localId v) := by rw [List.getLast?_map,hv]; rfl
  obtain ⟨ht,i,hi',hroute⟩ := block_optimal (hperm hlen) (by simpa using hport)
    (by rw [last]; simpa using (flip_change hchange).2.2.2.1) hlim
  constructor
  · rw [ht]
    norm_num
    linarith
  intro _
  obtain ⟨_,hx,hy,_⟩ := block_canonical hi'
  rcases hroute with h|h
  · refine ⟨i,hi',false,h,?_⟩
    rw [h,hy] at last
    rw [← Option.some.inj last] at hchange
    unfold change at hchange
    rw [(tagY hi').2.1] at hchange
    unfold entry
    simp
    omega
  · refine ⟨i,hi',true,h,?_⟩
    rw [h,List.getLast?_reverse,hx] at last
    rw [← Option.some.inj last] at hchange
    unfold change at hchange
    rw [(tagY hi').1] at hchange
    unfold entry
    simp
    omega

def expand (i : ℕ) (rev : Bool) (p : Word) : Word :=
  p.flatMap (fun u => (route i rev).map (node u))

end OMA.Lift

/- Decode -/

namespace OMA.Lift
open OMA.Prism OMA.S_mo_515627

theorem route_head {i : ℕ} (hi : i < 3) (d : Bool) :
    (route i d).head? = some (entry i d) := by
  interval_cases i <;> cases d <;> decide

theorem entry_inj {i j : ℕ} {d e : Bool} (hi : i < 3) (hj : j < 3)
    (h : entry i d = entry j e) : i = j ∧ d = e := by
  interval_cases i <;> interval_cases j <;> cases d <;> cases e <;> simp [entry,Y] at h ⊢

theorem restore {p : Word} {u : ℕ} (hu : ∀ v ∈ p, group v = u) :
    (p.map localId).map (node u) = p := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) (l := p) ?_).trans (List.map_id _)
  intro a ha
  have h := hu a ha
  unfold group at h
  simp only [Function.comp_apply, node, localId, id]
  omega

def Encoded (p : Word) (z : ℕ) : Prop :=
  ∃ (i : ℕ) (d : Bool) (qs : Word), i < 3 ∧ p = expand i d qs ∧
    localId (start p z) = entry i d ∧ localId z = entry i d

theorem encoded_append {z a : ℕ} {r s : Word}
    (hu : ∀ v ∈ a::r, group v = group a)
    (hg : GoodVisit (a::r) (start s z))
    (hs : s ≠ [] → Encoded s z) : Encoded ((a::r) ++ s) z := by
  obtain ⟨i,hi,d,hp,ht⟩ := hg
  have ha : localId a = entry i d := by
    have h := route_head hi d
    rw [← hp] at h
    exact Option.some.inj h
  have hn : (route i d).map (node (group a)) = a::r := by rw [← hp]; exact restore hu
  by_cases hempty : s = []
  · subst s
    refine ⟨i,d,[group a],hi,?_,ha,ht⟩
    simp [expand,hn]
  obtain ⟨j,e,qs,hj,hq,hb,hz⟩ := hs hempty
  obtain ⟨rfl,rfl⟩ := entry_inj hi hj (ht.symm.trans hb)
  refine ⟨i,d,group a :: qs,hi,?_,ha,hz⟩
  simp only [expand,List.flatMap_cons,hn]
  exact congrArg (fun t => (a::r) ++ t) hq

def Separated (p : Word) (z : ℕ) := ∀ v ∈ p.getLast?, group v ≠ group z

theorem decode {c : Matrix} (hc : Nonnegative c) (z : ℕ) (p : Word)
    (hn : p.Nodup) (hs : Separated p z) :
    40 * (p.length : ℝ) + debt z ≤ debt (start p z) + total (query c) (edges p z) ∧
    (p ≠ [] → debt (start p z) + total (query c) (edges p z) <
      40 * (p.length : ℝ) + debt z + 1 → Encoded p z) := by
  induction p using (measure List.length).wf.induction with
  | h p ih =>
    cases p with
    | nil => simp [total]
    | cons a p =>
      obtain ⟨r,s,hp,hu,hv⟩ := one_visit a p
      have hs' : Separated s z := by
        cases s with
        | nil => simp [Separated]
        | cons b s =>
          unfold Separated at hs ⊢
          rw [hp,List.getLast?_append_of_ne_nil _ (by simp)] at hs
          exact hs
      have hz : group a ≠ group (start s z) := by
        cases s with
        | nil =>
          rw [List.append_nil] at hp
          unfold Separated at hs
          rw [hp] at hs
          obtain ⟨v,he⟩ : ∃ v, (a::r).getLast? = some v :=
            ⟨_,List.getLast?_eq_some_getLast (by simp)⟩
          rw [← hu v (List.mem_of_getLast? he)]
          exact hs v he
        | cons b s => exact Ne.symm (hv b rfl)
      have hlen : s.length < (a::p).length := by rw [hp,List.length_append]; simp
      rw [hp] at hn
      have nd := List.nodup_append.mp hn
      obtain ⟨l₁,e₁⟩ := visit_estimate hc nd.1 hu hz
      obtain ⟨l₂,e₂⟩ := ih s hlen nd.2.1 hs'
      rw [hp,edges_append,total_append,List.length_append,Nat.cast_add]
      have hstart : start ((a::r) ++ s) z = a := rfl
      rw [hstart]
      constructor
      · linarith
      intro _ h
      apply encoded_append hu
      · apply e₁
        linarith
      · intro hne
        apply e₂ hne
        linarith

end OMA.Lift

/- Rotate -/

namespace OMA.Lift
open OMA.S_mo_515627

theorem cut_run {p : Word} (hn : p.Nodup) (hl : 12 < p.length) :
    ∃ q : Word, q.Perm p ∧ (ring p).Perm (ring q) ∧ Separated q (start q 0) := by
  cases p with
  | nil => simp at hl
  | cons a p =>
    obtain ⟨r,s,hp,hu,hv⟩ := one_visit a p
    rw [hp] at hn hl ⊢
    have hshort := (visit_bound (List.nodup_append.mp hn).1 hu).1
    cases s with
    | nil => simp only [List.append_nil] at hl; omega
    | cons b s =>
      refine ⟨(b::s) ++ (a::r), List.perm_append_comm, ring_perm _ _, ?_⟩
      unfold Separated
      rw [List.getLast?_append_of_ne_nil _ (by simp)]
      intro v hm
      have he : group v = group a := hu v (List.mem_of_getLast? hm)
      show group v ≠ group b
      rw [he]
      exact Ne.symm (hv b rfl)

theorem decode_cycle {n a b : ℕ} {p : Word} {c : Matrix}
    (hc : Nonnegative c) (hn : 3 ≤ n)
    (hp : p.Perm (List.range (12*n)))
    (hcost : tourCost (query c) p ≤ 480 * (n : ℝ) + 1/2) (he : onTour a b p) :
    ∃ (i : ℕ) (d : Bool) (t : Word), i < 3 ∧
      (expand i d t).Perm (List.range (12*n)) ∧ onTour a b (expand i d t) ∧
      tourCost (query c) p = tourCost (query c) (expand i d t) := by
  have hl : p.length = 12*n := hp.length_eq.trans List.length_range
  obtain ⟨q, hq, hr, hs⟩ := cut_run (hp.symm.nodup List.nodup_range) (by omega)
  have hqt := hq.trans hp
  have hql : q.length = 12*n := hq.length_eq.trans hl
  have hne : q ≠ [] := by intro h; rw [h] at hql; simp at hql; omega
  have hprice : tourCost (query c) p = tourCost (query c) q := by
    rw [ring_cost,ring_cost]
    exact (hr.map _).sum_eq
  have hbound : debt (start q 0) + total (query c) (edges q (start q 0)) <
      40 * (q.length : ℝ) + debt (start q 0) + 1 := by
    rw [hprice, ring_cost] at hcost
    unfold ring at hcost
    rw [hql]
    push_cast
    linarith
  have dec := (decode hc _ _ (hqt.symm.nodup List.nodup_range) hs).2 hne
  rw [show start q (start q 0) = start q 0 by cases q <;> rfl] at dec
  obtain ⟨i,d,t,hi,rfl,_,_⟩ := dec hbound
  refine ⟨i,d,t,hi,hqt,?_,hprice⟩
  rw [ring_mem] at he ⊢
  exact he.imp hr.mem_iff.mp hr.mem_iff.mp

end OMA.Lift

/- Exclude -/

namespace OMA.Prism

-- Compare the two local labels, regardless of the original vertices.
def exclude (a b : ℕ) : ℕ :=
  let x := min a b
  let y := max a b
  if y ≤ x + 1 then 0
  else if x + y ≤ 10 then
    if y ≤ x + x then 2 else if y ≤ x + x + 2 then 1 else 2
  else
    if y + y ≤ x + 11 then 1 else if y + y ≤ x + 13 then 2 else 1

theorem exclude_lt (a b : ℕ) : exclude a b < 3 := by
  simp only [exclude]
  split_ifs <;> decide

theorem exclude_symm (a b : ℕ) : exclude a b = exclude b a := by
  unfold exclude
  rw [min_comm a b, max_comm a b]

private def checkEdges (i : ℕ) (p : List ℕ) : Bool :=
  (p.zip p.tail).all (fun e => decide (exclude e.1 e.2 ≠ i))

private theorem exclude_of_checked {a b i : ℕ} {p : List ℕ} (h : checkEdges i p = true)
    (he : hasEdge a b p) : exclude a b ≠ i := by
  unfold checkEdges at h
  rcases he with h' | h'
  · exact of_decide_eq_true (List.all_eq_true.mp h (a,b) h')
  · rw [exclude_symm]
    exact of_decide_eq_true (List.all_eq_true.mp h (b,a) h')

theorem exclude_internal {a b i : ℕ} (hi : i < 3)
    (he : hasEdge a b (itinerary i)) : exclude a b ≠ i := by
  exact exclude_of_checked (by interval_cases i <;> decide +kernel) he

theorem exclude_reverse {a b i : ℕ} (hi : i < 3)
    (he : hasEdge a b (itinerary i).reverse) : exclude a b ≠ i := by
  exact exclude_of_checked (by interval_cases i <;> decide +kernel) he

theorem exclude_external {i : ℕ} (hi : i < 3) : exclude (Y i + 6) (Y i) ≠ i := by
  interval_cases i <;> decide +kernel

end OMA.Prism

/- Encoding -/

namespace OMA.Lift
open OMA.Prism OMA.S_mo_515627

private theorem route_spec {i : ℕ} (hi : i < 3) (rev : Bool) :
    (route i rev).Perm (List.range 12) ∧ (route i rev).head? = some (entry i rev) ∧
      (route i rev).getLast? = some (exitId i rev) ∧ internalCost (route i rev) = 30 := by
  obtain ⟨hp, ha, hb, hc⟩ := block_canonical hi
  cases rev with
  | false => exact ⟨hp, ha, hb, hc⟩
  | true =>
    exact ⟨(List.reverse_perm _).trans hp, List.head?_reverse.trans hb,
      List.getLast?_reverse.trans ha, (internalCost_reverse _).trans hc⟩

private theorem route_lt {i v : ℕ} {rev : Bool} (hi : i < 3) (hv : v ∈ route i rev) :
    v < 12 := List.mem_range.mp ((route_spec hi rev).1.mem_iff.mp hv)

private theorem node_id (u : ℕ) {x : ℕ} (hx : x < 12) :
    group (node u x) = u ∧ localId (node u x) = x := by
  unfold group localId node
  omega

private theorem expand_mem {i : ℕ} {p : Word} {rev : Bool} (hi : i < 3) (x : ℕ) :
    x ∈ expand i rev p ↔ group x ∈ p := by
  rw [expand, List.mem_flatMap]
  constructor
  · rintro ⟨u, hu, hx⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    rwa [(node_id u (route_lt hi hv)).1]
  · intro hx
    refine ⟨group x, hx, List.mem_map.mpr ⟨localId x, ?_, ?_⟩⟩
    · exact (route_spec hi rev).1.mem_iff.mpr
        (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    · unfold group localId node
      omega

private theorem expand_length {i : ℕ} (hi : i < 3) (rev : Bool) (p : Word) :
    (expand i rev p).length = 12 * p.length := by
  have h := (route_spec hi rev).1.length_eq
  rw [List.length_range] at h
  induction p with
  | nil => rfl
  | cons u t ih =>
    unfold expand at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_map, h, ih, List.length_cons]
    omega

theorem expand_perm {i n : ℕ} {p : Word} {rev : Bool} (hi : i < 3) :
    (expand i rev p).Perm (List.range (12 * n)) ↔ p.Perm (List.range n) := by
  constructor
  · intro hp
    have hs : List.range n ⊆ p := by
      intro u hu
      have h := List.mem_range.mp hu
      have he := (expand_mem (p := p) (rev := rev) hi (12 * u)).mp
        (hp.mem_iff.mpr (List.mem_range.mpr (by omega)))
      rwa [show group (12 * u) = u by unfold group; omega] at he
    have h := hp.length_eq
    rw [expand_length hi, List.length_range] at h
    exact ((List.subperm_of_subset List.nodup_range hs).perm_of_length_le
      (by rw [List.length_range]; omega)).symm
  · intro hp
    have hs : List.range (12 * n) ⊆ expand i rev p := by
      intro u hu
      have h := List.mem_range.mp hu
      apply (expand_mem hi u).mpr
      apply hp.mem_iff.mpr
      rw [List.mem_range, group]
      omega
    exact ((List.subperm_of_subset List.nodup_range hs).perm_of_length_le
      (by rw [expand_length hi, hp.length_eq, List.length_range, List.length_range])).symm

private def portion (i : ℕ) (rev : Bool) (u : ℕ) : Word := (route i rev).map (node u)

private def leg (i : ℕ) (rev : Bool) (e : Edge) : List Edge :=
  edges (portion i rev e.1) (node e.2 (entry i rev))

private theorem portion_map {i : ℕ} (hi : i < 3) (rev : Bool) (u : ℕ) :
    (portion i rev u).map localId = route i rev := by
  rw [portion, List.map_map]
  calc
    _ = (route i rev).map id := List.map_congr_left
      (fun _ hv => (node_id u (route_lt hi hv)).2)
    _ = _ := by simp

private theorem portion_last {i : ℕ} (hi : i < 3) (rev : Bool) (u : ℕ) :
    (portion i rev u).getLast? = some (node u (exitId i rev)) := by
  rw [portion, List.getLast?_map, (route_spec hi rev).2.2.1]
  rfl

private theorem start_expand {i : ℕ} (hi : i < 3) (rev : Bool) (u : ℕ) (p : Word) (z : ℕ) :
    start (expand i rev (u :: p)) z = node u (entry i rev) := by
  simp [start, expand, (route_spec hi rev).2.1]

private theorem ring_expand {i : ℕ} (hi : i < 3) (rev : Bool) (p : Word) :
    ring (expand i rev p) = (ring p).flatMap (leg i rev) := by
  have aux (q : Word) (z : ℕ) :
      edges (expand i rev q) (node z (entry i rev)) = (edges q z).flatMap (leg i rev) := by
    induction q with
    | nil => rfl
    | cons u t ih =>
      have hs : start (expand i rev t) (node z (entry i rev)) = node (start t z) (entry i rev) := by
        cases t with
        | nil => rfl
        | cons a r => exact start_expand hi rev a r _
      change edges (portion i rev u ++ expand i rev t) _ = _
      rw [edges_append, hs, ih, step_edges u t, List.flatMap_cons]
      rfl
  cases p with
  | nil => rfl
  | cons u t =>
    unfold ring
    rw [start_expand hi]
    exact aux _ u

private theorem port_bounds {i : ℕ} (hi : i < 3) (rev : Bool) :
    entry i rev < 12 ∧ exitId i rev < 12 := by
  have hy := (tagY hi).2.2
  cases rev <;> simp [entry, exitId] <;> omega

private theorem leg_excludes {i a b : ℕ} {rev : Bool} {e : Edge} (hi : i < 3)
    (he : (a,b) ∈ leg i rev e) : exclude (localId a) (localId b) ≠ i := by
  rw [leg, edges_last (portion_last hi rev _), List.mem_append] at he
  rcases he with h | h
  · have hm := List.mem_map_of_mem (f := Prod.map localId localId) h
    rw [← List.zip_map, List.map_tail, portion_map hi] at hm
    cases rev with
    | false => exact exclude_internal hi (Or.inl hm)
    | true => exact exclude_reverse hi (Or.inl hm)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    rw [(node_id _ (port_bounds hi rev).2).2, (node_id _ (port_bounds hi rev).1).2]
    cases rev with
    | false => exact exclude_external hi
    | true => rw [exclude_symm]; exact exclude_external hi

theorem expand_excludes {a b i : ℕ} {p : Word} {rev : Bool} (hi : i < 3)
    (he : onTour a b (expand i rev p)) : exclude (localId a) (localId b) ≠ i := by
  rw [ring_mem, ring_expand hi] at he
  rcases he with h | h
  · obtain ⟨e, _, he⟩ := List.mem_flatMap.mp h
    exact leg_excludes hi he
  · obtain ⟨e, _, he⟩ := List.mem_flatMap.mp h
    rw [exclude_symm]
    exact leg_excludes hi he

private def oriented (w : ℕ → ℕ → ℝ) (rev : Bool) (u v : ℕ) :=
  if rev then w v u else w u v

private theorem priced_link (c : Matrix) {i u v : ℕ} (hi : i < 3) (rev : Bool) (hn : u ≠ v) :
    query c (node u (exitId i rev)) (node v (entry i rev)) =
      450 + oriented (c i) rev u v := by
  obtain ⟨hu, hu'⟩ := node_id u (port_bounds hi rev).2
  obtain ⟨hv, hv'⟩ := node_id v (port_bounds hi rev).1
  have valid : change (exitId i rev) (entry i rev) ∧ tag (exitId i rev) = i := by
    interval_cases i <;> cases rev <;> decide +kernel
  rw [query, hu, hv, hu', hv', if_neg hn, if_pos valid.1, valid.2]
  have hy := (tagY hi).2.2
  cases rev <;> simp [oriented, exitId, entry, not_le.mpr hy]

private theorem priced_leg (c : Matrix) {i u v : ℕ} (hi : i < 3) (rev : Bool) (hn : u ≠ v) :
    total (query c) (leg i rev (u,v)) = 480 + oriented (c i) rev u v := by
  have hu : ∀ x ∈ portion i rev u, group x = u := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact (node_id u (route_lt hi hv)).1
  change total _ (edges (portion i rev u) (node v (entry i rev))) = _
  rw [edges_last (portion_last hi rev u), total_append, local_cost c hu,
    portion_map hi, (route_spec hi rev).2.2.2, total_cons, priced_link c hi rev hn]
  have hz : total (query c) [] = 0 := rfl
  rw [hz]
  push_cast
  ring

private theorem no_loops {p : Word} (hd : p.Nodup) (hp : 2 ≤ p.length) :
    ∀ e ∈ ring p, e.1 ≠ e.2 := by
  have aux (q : Word) (z : ℕ) (hq : q.Nodup) (hz : z ∉ q) :
      ∀ e ∈ edges q z, e.1 ≠ e.2 := by
    induction q with
    | nil => simp
    | cons u t ih =>
      obtain ⟨hu, ht⟩ := List.nodup_cons.mp hq
      obtain ⟨hne, hz'⟩ : z ≠ u ∧ z ∉ t := by simpa using hz
      have hs : u ≠ start t z := by
        cases t with
        | nil => exact Ne.symm hne
        | cons a l =>
          intro he
          exact hu (List.mem_cons.mpr (Or.inl he))
      intro e he
      rw [step_edges, List.mem_cons] at he
      rcases he with rfl | he
      · exact hs
      · exact ih ht hz' e he
  match p with
  | [] | [_] => simp at hp
  | a :: b :: t =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    intro e he
    rw [ring, starts, step_edges, List.mem_cons] at he
    rcases he with rfl | he
    · exact fun h => ha (List.mem_cons.mpr (Or.inl h))
    · exact aux _ a ht ha e he

private theorem reverse_tour (w : ℕ → ℕ → ℝ) (p : Word) :
    tourCost w p.reverse = tourCost (oriented w true) p := by
  have addLast (t : Word) (x y z : ℕ) :
      walkCost w x (t ++ [y]) z = walkCost w x t y + w y z := by
    induction t generalizing x with
    | nil => rfl
    | cons u t ih => simp [walkCost, ih, add_assoc]
  have flipWalk (t : Word) (x y : ℕ) :
      walkCost w x t.reverse y = walkCost (oriented w true) y t x := by
    induction t generalizing y with
    | nil => rfl
    | cons u t ih =>
      rw [List.reverse_cons, addLast, ih, walkCost]
      exact add_comm _ _
  cases p with
  | nil => rfl
  | cons a t =>
    have h : tourCost w (t.reverse ++ [a]) = tourCost w (a :: t.reverse) := by
      rw [ring_cost, ring_cost]
      exact ((ring_perm t.reverse [a]).map (fun e => w e.1 e.2)).sum_eq
    rw [List.reverse_cons, h]
    exact flipWalk t a a

theorem expand_cost {i n : ℕ} {p : Word} {rev : Bool} (c : Matrix) (hi : i < 3)
    (hn : 3 ≤ n) (hp : p.Perm (List.range n)) :
    tourCost (query c) (expand i rev p) =
      480 * (n : ℝ) + tourCost (c i) (if rev then p.reverse else p) := by
  have price (es : List Edge) (hne : ∀ e ∈ es, e.1 ≠ e.2) :
      total (query c) (es.flatMap (leg i rev)) =
        480 * (es.length : ℝ) + total (oriented (c i) rev) es := by
    induction es with
    | nil => simp [total]
    | cons e es ih =>
      obtain ⟨u,v⟩ := e
      have huv : u ≠ v := hne _ List.mem_cons_self
      rw [List.flatMap_cons, total_append, priced_leg c hi rev huv,
        ih (fun e h => hne e (List.mem_cons_of_mem _ h)), total_cons, List.length_cons]
      push_cast
      ring
  have hl : p.length = n := hp.length_eq.trans List.length_range
  have hr : (ring p).length = n := by
    rw [← hl]
    cases p <;> simp [ring, edges]
  have hcost : tourCost (c i) (if rev then p.reverse else p) =
      total (oriented (c i) rev) (ring p) := by
    cases rev with
    | false => exact ring_cost _ _
    | true => exact (reverse_tour _ _).trans (ring_cost _ _)
  rw [ring_cost, ring_expand hi, price _ (no_loops (hp.nodup_iff.mpr List.nodup_range)
    (by omega)), hr, hcost]

end OMA.Lift

/- Search -/

namespace OMA.TriSearch

def Family (P : List ℕ) (k r : ℕ) (T : List ℕ) : Prop :=
  T.take k = P.take k ∧ ∃ v, T[k]? = some v ∧ v ∈ P.take r

def Allowed (P : List ℕ) (k r u v : ℕ) : Prop :=
  ∀ i < k, P[i]? = some u →
    if i + 1 < k then P[i + 1]? = some v else v ∈ P.take r

def Arcs (T : List ℕ) (A : ℕ → ℕ → Prop) : Prop :=
  ∀ uv ∈ T.zip (T.drop 1 ++ T.take 1), A uv.1 uv.2

def swapLast (P : List ℕ) : ℕ → List ℕ
  | j + 2 => P.take j ++ (P[j + 1]?.toList ++ (P[j]?.toList ++ P.drop (j + 2)))
  | _ => P

variable {P T : List ℕ} {i j k r : ℕ}

theorem pos_mem_take (hp : P.Nodup) (hi : i < P.length) :
    P[i] ∈ P.take r ↔ i < r := by
  constructor
  · intro hm
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp hm
    have har : a < r := by
      have hb := (List.getElem?_eq_some_iff.mp ha).choose
      rw [List.length_take] at hb
      omega
    rw [List.getElem?_take_of_lt har] at ha
    have hia : i = a := (List.getElem?_inj hi hp).mp
      ((List.getElem?_eq_getElem hi).trans ha.symm)
    exact hia.symm ▸ har
  · intro hir
    exact List.mem_iff_getElem?.mpr ⟨i,
      (List.getElem?_take_of_lt hir).trans (List.getElem?_eq_getElem hi)⟩

theorem allowed_pos (hp : P.Nodup) (hi : i < P.length) (hj : j < P.length) :
    Allowed P k r P[i] P[j] ↔
    (if i < k then if i + 1 < k then j = i + 1 else j < r else True) := by
  have hi' : P[i]? = some P[i] := List.getElem?_eq_getElem hi
  have hj' : P[j]? = some P[j] := List.getElem?_eq_getElem hj
  constructor
  · intro h
    by_cases hik : i < k
    · rw [if_pos hik]
      have he := h i hik hi'
      by_cases hstep : i + 1 < k
      · rw [if_pos hstep] at he ⊢
        exact (List.getElem?_inj hj hp).mp (hj'.trans he.symm)
      · rw [if_neg hstep] at he ⊢
        exact (pos_mem_take hp hj).mp he
    · rw [if_neg hik]
      trivial
  · intro h a ha hva
    have hia : i = a := (List.getElem?_inj hi hp).mp (hi'.trans hva.symm)
    subst a
    rw [if_pos ha] at h
    by_cases hstep : i + 1 < k
    · rw [if_pos hstep] at h ⊢
      exact ((List.getElem?_inj hj hp).mpr h).symm.trans hj'
    · rw [if_neg hstep] at h ⊢
      exact (pos_mem_take hp hj).mpr h

theorem prefix_get (h : T.take k = P.take k) (hi : i < k) : T[i]? = P[i]? := by
  rw [← List.getElem?_take_of_lt (l := T) hi, h, List.getElem?_take_of_lt hi]

theorem next_get (hi : i + 1 < T.length) :
    (T.drop 1 ++ T.take 1)[i]? = T[i + 1]? := by
  rw [List.getElem?_append_left (by rw [List.length_drop]; omega),
    List.getElem?_drop, Nat.add_comm 1 i]

theorem arced_iff (hp : P.Nodup) (ht : T.Perm P) (head : T.head? = P.head?)
    (hk : 1 ≤ k) (hkr : k < r) (hr : r ≤ P.length) :
    Arcs T (Allowed P k r) ↔ Family P k r T := by
  have hlen := ht.length_eq
  constructor
  · intro h
    have step (i : ℕ) (hi : i < k) (eq : T[i]? = P[i]?) :
        if i + 1 < k then T[i + 1]? = P[i + 1]?
        else ∃ v, T[i + 1]? = some v ∧ v ∈ P.take r := by
      have hit : i < T.length := by omega
      have hs : i + 1 < T.length := by omega
      have hu : T[i]? = some T[i] := List.getElem?_eq_getElem hit
      have hv : T[i + 1]? = some T[i + 1] := List.getElem?_eq_getElem hs
      have hm : (T[i], T[i + 1]) ∈ T.zip (T.drop 1 ++ T.take 1) :=
        List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr
          ⟨hu, (next_get hs).trans hv⟩⟩
      have ha := h _ hm i hi (eq.symm.trans hu)
      by_cases hnext : i + 1 < k
      · rw [if_pos hnext] at ha ⊢
        exact hv.trans ha.symm
      · rw [if_neg hnext] at ha ⊢
        exact ⟨_, hv, ha⟩
    have he (i : ℕ) : i < k → T[i]? = P[i]? := by
      induction i with
      | zero =>
        intro _
        simpa only [List.head?_eq_getElem?] using head
      | succ i ih =>
        intro hi
        have hlt : i < k := by omega
        have e := step i hlt (ih hlt)
        rwa [if_pos hi] at e
    constructor
    · apply List.ext_getElem?
      intro i
      by_cases hi : i < k
      · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, he i hi]
      · rw [List.getElem?_take_eq_none (by omega), List.getElem?_take_eq_none (by omega)]
    · have hlast : k - 1 < k := by omega
      have e := step (k - 1) hlast (he _ hlast)
      rw [show k - 1 + 1 = k by omega, if_neg (lt_irrefl k)] at e
      exact e
  · rintro ⟨pre, v, hv, vm⟩ uv hm i hi hu
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨hu', hv'⟩ := List.getElem?_zip_eq_some.mp hj
    have hij : i = j := (List.getElem?_inj (l := T) (by omega) (ht.symm.nodup hp)).mp
      (((prefix_get pre hi).trans hu).trans hu'.symm)
    subst j
    rw [next_get (by omega)] at hv'
    by_cases hn : i + 1 < k
    · rw [if_pos hn]
      exact (prefix_get pre hn).symm.trans hv'
    · rw [if_neg hn]
      rw [show i + 1 = k by omega] at hv'
      exact (Option.some.inj (hv.symm.trans hv')) ▸ vm

theorem self_family (hkr : k < r) (hr : r ≤ P.length) : Family P k r P := by
  have hi : k < P.length := by omega
  have h : P[k]? = some P[k] := List.getElem?_eq_getElem hi
  exact ⟨rfl, P[k], h, List.mem_iff_getElem?.mpr
    ⟨k, (List.getElem?_take_of_lt hkr).trans h⟩⟩

theorem root_family (ht : T.Perm P) (head : T.head? = P.head?) (hn : 1 < P.length) :
    Family P 1 P.length T := by
  have ht1 : 1 < T.length := by rw [ht.length_eq]; exact hn
  constructor
  · rw [List.head?_eq_getElem?, List.head?_eq_getElem?] at head
    rw [show 1 = 0 + 1 by rfl, List.take_add_one, List.take_add_one, head,
      List.take_zero, List.take_zero]
  · refine ⟨T[1], List.getElem?_eq_getElem ht1, ?_⟩
    rw [List.take_of_length_le (Nat.le_refl _)]
    exact ht.mem_iff.mp (List.getElem_mem ht1)

theorem forced_prefix (hp : P.Nodup) (ht : T.Perm P) (hk : k < P.length)
    (h : Family P k (k + 1) T) : T.take (k + 1) = P.take (k + 1) := by
  obtain ⟨pre,v,hv,vm⟩ := h
  have ht' : k < T.length := by rw [ht.length_eq]; exact hk
  have hv' : T[k] = v := Option.some.inj ((List.getElem?_eq_getElem ht').symm.trans hv)
  rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton] at vm
  rw [List.take_succ_eq_append_getElem ht', List.take_succ_eq_append_getElem hk]
  rcases vm with hmem | he
  · rw [← pre, ← hv'] at hmem
    exact False.elim ((lt_irrefl k) ((pos_mem_take (ht.symm.nodup hp) ht').mp hmem))
  · rw [pre, hv', he]

theorem reset_family (hp : P.Nodup) (ht : T.Perm P) (hk : k + 1 < P.length) :
    Family P k (k + 1) T ↔ Family P (k + 1) P.length T := by
  have hlen := ht.length_eq
  have ht' : k + 1 < T.length := by omega
  constructor
  · intro h
    refine ⟨forced_prefix hp ht (by omega) h, T[k + 1], List.getElem?_eq_getElem ht', ?_⟩
    rw [List.take_of_length_le (Nat.le_refl _)]
    exact ht.mem_iff.mp (List.getElem_mem ht')
  · rintro ⟨pre, _⟩
    have hkt : k < T.length := by omega
    have hkv : T[k]? = some T[k] := List.getElem?_eq_getElem hkt
    have hlt : k < k + 1 := Nat.lt_succ_self _
    refine ⟨?_, T[k], hkv, List.mem_iff_getElem?.mpr
      ⟨k, (List.getElem?_take_of_lt hlt).trans ((prefix_get pre hlt).symm.trans hkv)⟩⟩
    have eq := congrArg (List.take k) pre
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_succ k)] using eq

theorem final_family (hp : P.Nodup) (ht : T.Perm P) (hk : k + 1 = P.length) :
    Family P k (k + 1) T ↔ T = P := by
  have hlen := ht.length_eq
  constructor
  · intro h
    have he := forced_prefix hp ht (by omega) h
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at he
    exact he
  · rintro rfl
    exact self_family (by omega) (by omega)

theorem swap_shape (hj : j + 2 ≤ P.length) :
    swapLast P (j + 2) = P.take j ++
      P[j + 1]'(by omega) :: P[j]'(by omega) :: P.drop (j + 2) := by
  have h0 : j < P.length := by omega
  have h1 : j + 1 < P.length := by omega
  rw [swapLast, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h0]
  rfl

theorem swap_perm (hr : r ≤ P.length) : (swapLast P r).Perm P := by
  match r with
  | 0 => exact List.Perm.refl _
  | 1 => exact List.Perm.refl _
  | j + 2 =>
    rw [swap_shape hr]
    have h0 : j < P.length := by omega
    have h1 : j + 1 < P.length := by omega
    have e : P.take j ++ P[j] :: P[j + 1] :: P.drop (j + 2) = P := by
      rw [List.getElem_cons_drop h1, List.getElem_cons_drop h0, List.take_append_drop]
    exact (List.Perm.append_left (P.take j)
      (List.Perm.swap P[j] P[j + 1] (P.drop (j + 2)))).trans (List.Perm.of_eq e)

theorem swap_prefix (hkr : k < r) (hr : r + 1 ≤ P.length) :
    (swapLast P (r + 1)).take k = P.take k := by
  cases r with
  | zero => omega
  | succ j =>
    rw [swap_shape hr, List.take_append_of_le_length (by rw [List.length_take]; omega),
      List.take_take, Nat.min_eq_left (by omega)]

theorem swap_head (hr : 1 < r) (hlen : r + 1 ≤ P.length) :
    (swapLast P (r + 1)).head? = P.head? := by
  rw [List.head?_eq_getElem?, List.head?_eq_getElem?]
  exact prefix_get (swap_prefix hr hlen) (Nat.zero_lt_succ _)

theorem swap_cover (hr : 0 < r) (hlen : r + 1 ≤ P.length) (v : ℕ) :
    v ∈ P.take (r + 1) ↔ v ∈ P.take r ∨ v ∈ (swapLast P (r + 1)).take r := by
  cases r with
  | zero => omega
  | succ j =>
    have h0 : j < P.length := by omega
    have h1 : j + 1 < P.length := by omega
    have hj : (P.take j).length = j := by rw [List.length_take, Nat.min_eq_left (by omega)]
    have hi : (swapLast P (j + 2))[j]? = some P[j + 1] := by
      rw [swap_shape hlen, List.getElem?_append_right (by omega), hj, Nat.sub_self]
      rfl
    have e : (swapLast P (j + 2)).take (j + 1) = P.take j ++ [P[j + 1]] := by
      rw [List.take_add_one, hi, swap_prefix (Nat.lt_succ_self j) hlen]
      rfl
    rw [e, List.take_succ_eq_append_getElem h1, List.take_succ_eq_append_getElem h0]
    simp only [List.mem_append, List.mem_singleton]
    tauto

theorem split_family (hkr : k < r) (hr : r + 1 ≤ P.length) :
    Family P k (r + 1) T ↔ Family P k r T ∨ Family (swapLast P (r + 1)) k r T := by
  unfold Family
  rw [swap_prefix hkr hr]
  constructor
  · rintro ⟨pre, v, hv, hm⟩
    rcases (swap_cover (by omega) hr v).mp hm with left | right
    · exact Or.inl ⟨pre, v, hv, left⟩
    · exact Or.inr ⟨pre, v, hv, right⟩
  · rintro (⟨pre,v,hv,hm⟩ | ⟨pre,v,hv,hm⟩)
    · exact ⟨pre,v,hv,(swap_cover (by omega) hr v).mpr (Or.inl hm)⟩
    · exact ⟨pre,v,hv,(swap_cover (by omega) hr v).mpr (Or.inr hm)⟩

end OMA.TriSearch

/- Selection -/

namespace OMA.TriSearch

open OMA.S_mo_515627

def Entry (n : ℕ) (P : List ℕ) : Prop :=
  P.Perm (List.range n) ∧ P.head? = some 0

def Eligible (n k r : ℕ) (P T : List ℕ) : Prop :=
  Entry n T ∧ Family P k r T

def Champion (w : ℕ → ℕ → ℝ) (k r : ℕ) (P : List ℕ) : Prop :=
  ∃ T, admissibleTour P.length w T ∧ T.head? = P.head? ∧ Family P k r T

def Pair (n : ℕ) (w : ℕ → ℕ → ℝ) (k r : ℕ) (P Q : List ℕ) : Prop :=
  Entry n P ∧ Entry n Q ∧ (Champion w k r P ∨ Champion w k r Q)

def Picks (n : ℕ) (w : ℕ → ℕ → ℝ) (k r : ℕ) (A B C U V : List ℕ) : Prop :=
  Entry n U ∧ Entry n V ∧
    ((Champion w k r A ∨ Champion w k r B ∨ Champion w k r C) →
      Champion w k r U ∨ Champion w k r V)

variable {n k r : ℕ} {w : ℕ → ℕ → ℝ} {P Q T A B C U V X Y : List ℕ}

theorem Entry.len (hp : Entry n P) : P.length = n := by
  rw [hp.1.length_eq, List.length_range]

theorem Entry.nd (hp : Entry n P) : P.Nodup :=
  hp.1.symm.nodup List.nodup_range

theorem Entry.swap (hp : Entry n P) (hr : 1 < r) (hlen : r + 1 ≤ n) :
    Entry n (swapLast P (r + 1)) := by
  have hb : r + 1 ≤ P.length := by rw [hp.len]; exact hlen
  exact ⟨(swap_perm hb).trans hp.1, (swap_head hr hb).trans hp.2⟩

theorem Entry.eligible (hp : Entry n P) (hkr : k < r) (hr : r ≤ n) :
    Eligible n k r P P :=
  ⟨hp, self_family hkr (by rw [hp.len]; exact hr)⟩

theorem Entry.arcs (hp : Entry n P) (ht : Entry n T)
    (hk : 1 ≤ k) (hkr : k < r) (hr : r ≤ n) :
    Arcs T (Allowed P k r) ↔ Eligible n k r P T := by
  rw [arced_iff hp.nd (ht.1.trans hp.1.symm) (ht.2.trans hp.2.symm)
    hk hkr (by rw [hp.len]; exact hr)]
  exact ⟨fun h => ⟨ht,h⟩, fun h => h.2⟩

theorem champion_iff (hp : Entry n P) :
    Champion w k r P ↔ ∃ T, admissibleTour n w T ∧ Eligible n k r P T := by
  unfold Champion
  rw [hp.len, hp.2]
  constructor
  · rintro ⟨T, ht, head, h⟩
    exact ⟨T, ht, ⟨ht.1, head⟩, h⟩
  · rintro ⟨T, ht, he, h⟩
    exact ⟨T, ht, he.2, h⟩

theorem picks_of_min (ha : Entry n A) (hb : Entry n B) (hc : Entry n C)
    (hu : Entry n U) (hv : Entry n V)
    (ht : Eligible n k r U T ∨ Eligible n k r V T)
    (hm : ∀ S, (Eligible n k r A S ∨ Eligible n k r B S ∨ Eligible n k r C S) →
       tourCost w T ≤ tourCost w S) :
    Picks n w k r A B C U V := by
  refine ⟨hu, hv, ?_⟩
  intro h
  have win : ∃ S, admissibleTour n w S ∧
      (Eligible n k r A S ∨ Eligible n k r B S ∨ Eligible n k r C S) := by
    rcases h with a | b | c
    · obtain ⟨S,hS,e⟩ := (champion_iff ha).mp a
      exact ⟨S,hS,Or.inl e⟩
    · obtain ⟨S,hS,e⟩ := (champion_iff hb).mp b
      exact ⟨S,hS,Or.inr (Or.inl e)⟩
    · obtain ⟨S,hS,e⟩ := (champion_iff hc).mp c
      exact ⟨S,hS,Or.inr (Or.inr e)⟩
  obtain ⟨S,hS,e⟩ := win
  have opt : admissibleTour n w T := by
    have hperm : T.Perm (List.range n) := ht.elim (fun h => h.1.1) (fun h => h.1.1)
    exact ⟨hperm, fun Z hz => le_trans (hm S e) (hS.2 Z hz)⟩
  rcases ht with u | v
  · exact Or.inl ((champion_iff hu).mpr ⟨T,opt,u⟩)
  · exact Or.inr ((champion_iff hv).mpr ⟨T,opt,v⟩)

theorem walk_split (w : ℕ → ℕ → ℝ) (x : ℕ) (a : List ℕ) (y : ℕ) (b : List ℕ) (z : ℕ) :
    walkCost w x (a ++ y :: b) z = walkCost w x a y + walkCost w y b z := by
  induction a generalizing x with
  | nil => simp [walkCost]
  | cons v a ih => simp only [List.cons_append, walkCost, ih, add_assoc]

theorem rotate_cost (w : ℕ → ℕ → ℝ) (a : List ℕ) (y : ℕ) (b : List ℕ) :
    tourCost w (a ++ y :: b) = tourCost w ((y :: b) ++ a) := by
  cases a with
  | nil => simp
  | cons x a =>
    simp only [List.cons_append, tourCost, walk_split]
    exact add_comm _ _

theorem rotate_zero (h : admissibleTour n w T) (hn : 0 < n) :
    ∃ S, admissibleTour n w S ∧ S.head? = some 0 := by
  have hm : 0 ∈ T := h.1.mem_iff.mpr (List.mem_range.mpr hn)
  obtain ⟨a,b,hab⟩ := List.append_of_mem hm
  subst T
  have he := rotate_cost w a 0 b
  refine ⟨(0 :: b) ++ a, ⟨List.perm_append_comm.trans h.1, ?_⟩, rfl⟩
  intro Z hz
  rw [← he]
  exact h.2 Z hz

theorem exists_zero (n : ℕ) (w : ℕ → ℕ → ℝ) (hn : 0 < n) :
    ∃ S, admissibleTour n w S ∧ S.head? = some 0 := by
  let perms := (List.range n).permutations.toFinset
  have mem (T : List ℕ) : T ∈ perms ↔ T.Perm (List.range n) := by
    unfold perms
    rw [List.mem_toFinset, List.mem_permutations]
  have ne : perms.Nonempty := ⟨_, (mem _).mpr (List.Perm.refl (List.range n))⟩
  obtain ⟨T,hT,hm⟩ := Finset.exists_min_image perms (tourCost w) ne
  exact rotate_zero (T := T) ⟨(mem T).mp hT, fun S hs => hm S ((mem S).mpr hs)⟩ hn

theorem root_pair (w : ℕ → ℕ → ℝ) (hn : 1 < n) :
    Pair n w 1 n (List.range n) (List.range n) := by
  have hp : Entry n (List.range n) :=
    ⟨List.Perm.refl _, by rw [List.head?_range, if_neg (by omega)]⟩
  obtain ⟨T,ht,head⟩ := exists_zero n w (by omega)
  refine ⟨hp, hp, Or.inl ((champion_iff hp).mpr ⟨T, ht, ⟨ht.1,head⟩, ?_⟩)⟩
  have e := root_family ht.1 (head.trans hp.2.symm) (by rw [List.length_range]; exact hn)
  rwa [List.length_range] at e

theorem split_champion (hp : Entry n P) (hk : 1 ≤ k) (hkr : k < r) (hr : r + 1 ≤ n) :
    Champion w k (r + 1) P ↔ Champion w k r P ∨ Champion w k r (swapLast P (r + 1)) := by
  have hs := hp.swap (by omega : 1 < r) hr
  rw [champion_iff hp, champion_iff hp, champion_iff hs]
  have hlen : r + 1 ≤ P.length := by rw [hp.len]; exact hr
  constructor
  · rintro ⟨T, ht, e, hf⟩
    rcases (split_family hkr hlen).mp hf with h | h
    · exact Or.inl ⟨T, ht, e, h⟩
    · exact Or.inr ⟨T, ht, e, h⟩
  · rintro (⟨T,ht,e,hf⟩ | ⟨T,ht,e,hf⟩)
    · exact ⟨T, ht, e, (split_family hkr hlen).mpr (Or.inl hf)⟩
    · exact ⟨T, ht, e, (split_family hkr hlen).mpr (Or.inr hf)⟩

theorem Pair.step (h : Pair n w k (r+1) P Q)
    (hk : 1 ≤ k) (hkr : k < r) (hr : r+1 ≤ n)
    (first : Picks n w k r P (swapLast P (r+1)) Q U V)
    (second : Picks n w k r U V (swapLast Q (r+1)) X Y) :
    Pair n w k r X Y := by
  refine ⟨second.1, second.2.1, second.2.2 ?_⟩
  have keep : Champion w k r U ∨ Champion w k r V ∨ Champion w k r (swapLast Q (r+1)) := by
    have hwin := h.2.2
    rw [split_champion h.1 hk hkr hr, split_champion h.2.1 hk hkr hr] at hwin
    rcases hwin with (a | b) | (c | d)
    · exact (first.2.2 (Or.inl a)).imp_right Or.inl
    · exact (first.2.2 (Or.inr (Or.inl b))).imp_right Or.inl
    · exact (first.2.2 (Or.inr (Or.inr c))).imp_right Or.inl
    · exact Or.inr (Or.inr d)
  exact keep

theorem reset_champion (hp : Entry n P) (hk : k + 1 < n) :
    Champion w k (k+1) P ↔ Champion w (k+1) n P := by
  rw [champion_iff hp, champion_iff hp]
  apply exists_congr
  intro T
  apply and_congr_right
  intro ht
  unfold Eligible
  apply and_congr_right
  intro _
  have e := reset_family hp.nd (ht.1.trans hp.1.symm) (k := k) (by rw [hp.len]; exact hk)
  rwa [hp.len] at e

theorem Pair.reset (h : Pair n w k (k+1) P Q) (hk : k + 1 < n) :
    Pair n w (k+1) n P Q := by
  refine ⟨h.1,h.2.1,?_⟩
  rw [← reset_champion h.1 hk, ← reset_champion h.2.1 hk]
  exact h.2.2

theorem champion_final (hp : Entry n P) (hk : k+1 = n) (h : Champion w k (k+1) P) :
    admissibleTour n w P := by
  obtain ⟨T, ht, _, hf⟩ := (champion_iff hp).mp h
  have e := (final_family hp.nd (ht.1.trans hp.1.symm) (k := k) (by rw [hp.len]; exact hk)).mp hf
  exact e ▸ ht

theorem Pair.final (h : Pair n w k (k+1) P Q) (hk : k+1 = n) :
    admissibleTour n w (if tourCost w P ≤ tourCost w Q then P else Q) := by
  have a : admissibleTour n w P ∨ admissibleTour n w Q :=
    h.2.2.imp (champion_final h.1 hk) (champion_final h.2.1 hk)
  split
  next hle =>
    rcases a with p | q
    · exact p
    · exact ⟨h.1.1, fun T ht => le_trans hle (q.2 T ht)⟩
  next hle =>
    rcases a with p | q
    · exact ⟨h.2.1.1, fun T ht => le_trans (le_of_not_ge hle) (p.2 T ht)⟩
    · exact q

theorem swap_get {i j : ℕ} (h : j + 2 ≤ P.length) :
    (swapLast P (j + 2))[i]? =
      P[if i = j then j + 1 else if i = j + 1 then j else i]? := by
  have hj : (P.take j).length = j := by rw [List.length_take, Nat.min_eq_left (by omega)]
  rw [swap_shape h]
  by_cases hi : i < j
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi,
      if_neg (show i ≠ j by omega), if_neg (show i ≠ j + 1 by omega)]
  rw [List.getElem?_append_right (by omega), hj]
  by_cases h0 : i = j
  · subst i
    rw [if_pos rfl, Nat.sub_self, List.getElem?_eq_getElem (l := P) (i := j + 1) (by omega)]
    rfl
  rw [if_neg h0]
  by_cases h1 : i = j + 1
  · rw [if_pos h1, show i - j = 1 by omega,
      List.getElem?_eq_getElem (l := P) (i := j) (by omega)]
    rfl
  rw [if_neg h1, show i - j = i - j - 2 + 2 by omega]
  change (P.drop (j+2))[i-j-2]? = P[i]?
  rw [List.getElem?_drop, show j + 2 + (i - j - 2) = i by omega]

abbrev Slot := List ℕ × List ℕ
abbrev Selector := ℕ → ℕ → List ℕ → List ℕ → List ℕ → Slot

def Sound (n : ℕ) (w : ℕ → ℕ → ℝ) (f : Selector) : Prop :=
  ∀ k r, 1 ≤ k → k < r → r ≤ n → ∀ A B C, Entry n A → Entry n B → Entry n C →
    Picks n w k r A B C (f k r A B C).1 (f k r A B C).2

def one (f : Selector) (k r : ℕ) (xy : Slot) : Slot :=
  let uv := f k r xy.1 (swapLast xy.1 (r+1)) xy.2
  f k r uv.1 uv.2 (swapLast xy.2 (r+1))

def shrink (f : Selector) (k : ℕ) : ℕ → Slot → Slot
  | 0, xy => xy
  | j + 1, xy => shrink f k j (one f k (k+1+j) xy)

def rounds (f : Selector) (n : ℕ) : ℕ → Slot → Slot
  | 0, xy => xy
  | j + 1, xy => rounds f n j (shrink f (n-2-j) (j+1) xy)

noncomputable def solve (f : Selector) (n : ℕ) (w : ℕ → ℕ → ℝ) : List ℕ :=
  let xy := rounds f n (n-2) (List.range n, List.range n)
  if tourCost w xy.1 ≤ tourCost w xy.2 then xy.1 else xy.2

variable {j : ℕ} {xy : Slot} {f : Selector}

theorem Sound.one_ok (hf : Sound n w f) (hk : 1 ≤ k) (hkr : k < r) (hr : r + 1 ≤ n)
    (h : Pair n w k (r+1) xy.1 xy.2) :
    Pair n w k r (one f k r xy).1 (one f k r xy).2 := by
  have pick := hf k r hk hkr (by omega)
  have first := pick _ _ _ h.1 (h.1.swap (by omega : 1 < r) hr) h.2.1
  have second := pick _ _ _ first.1 first.2.1 (h.2.1.swap (by omega : 1 < r) hr)
  exact h.step hk hkr hr first second

theorem Sound.shrink_ok (hf : Sound n w f) (hk : 1 ≤ k) (hr : k+1+j ≤ n)
    (h : Pair n w k (k+1+j) xy.1 xy.2) :
    Pair n w k (k+1) (shrink f k j xy).1 (shrink f k j xy).2 := by
  induction j generalizing xy with
  | zero => exact h
  | succ j ih =>
    rw [shrink]
    exact ih (by omega) (hf.one_ok hk (by omega) hr h)

theorem Sound.rounds_ok (hf : Sound n w f) (hk : 1 ≤ k) (hr : k+1+j = n)
    (h : Pair n w k n xy.1 xy.2) :
    Pair n w (n-1) n (rounds f n j xy).1 (rounds f n j xy).2 := by
  induction j generalizing k xy with
  | zero =>
    rw [rounds, show n - 1 = k by omega]
    exact h
  | succ j ih =>
    rw [rounds, show n - 2 - j = k by omega]
    have h0 : Pair n w k (k + 1 + (j + 1)) xy.1 xy.2 := by rw [hr]; exact h
    have hs := hf.shrink_ok hk hr.le h0
    exact ih (k := k+1) (by omega) (by omega) (hs.reset (by omega))

theorem Sound.solve_ok (hf : Sound n w f) (hn : 1 < n) :
    admissibleTour n w (solve f n w) := by
  have h := hf.rounds_ok (xy := (List.range n, List.range n)) (k := 1) (j := n-2)
    le_rfl (by omega) (root_pair w hn)
  have he : n - 1 + 1 = n := by omega
  have hr : Pair n w (n - 1) (n - 1 + 1)
      (rounds f n (n-2) (List.range n, List.range n)).1
      (rounds f n (n-2) (List.range n, List.range n)).2 := by rw [he]; exact h
  exact hr.final he

end OMA.TriSearch

/- Simulate -/

namespace OMA.TriSearch

open OMA.S_mo_515627

-- Endpoint potentials as in RGerhardt-Pressmind's note #1100424 on mo-515627.
noncomputable def deleteZero (W : ℕ → ℕ → ℝ) (i j : ℕ) :=
  W (i+1) (j+1) - W 0 (i+1) - W 0 (j+1)

noncomputable def dummy (w : ℕ → ℕ → ℝ) (i j : ℕ) :=
  if i = 0 ∨ j = 0 then 0 else w (i-1) (j-1)

def insertZero (T : List ℕ) : List ℕ := 0 :: T.map Nat.succ

def unpad (T : List ℕ) : List ℕ := T.tail.map Nat.pred

variable {n : ℕ} {T P : List ℕ} {W w q : ℕ → ℕ → ℝ} {o : EdgeOracle}

theorem insert_perm (ht : T.Perm (List.range n)) :
    (insertZero T).Perm (List.range (n+1)) := by
  rw [List.range_succ_eq_map]
  exact (ht.map Nat.succ).cons 0

theorem unpad_perm (ht : T.Perm (List.range (n+1))) (head : T.head? = some 0) :
    (unpad T).Perm (List.range n) ∧ insertZero (unpad T) = T := by
  obtain ⟨t, eq⟩ := List.head?_eq_some_iff.mp head
  subst T
  rw [List.range_succ_eq_map, List.perm_cons] at ht
  constructor
  · change (t.map Nat.pred).Perm _
    simpa [List.map_map, Function.comp_def] using ht.map Nat.pred
  · change 0 :: (t.map Nat.pred).map Nat.succ = 0 :: t
    have he : (t.map Nat.pred).map Nat.succ = t := by
      rw [List.map_map]
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp (ht.mem_iff.mp ha)
      rfl
    rw [he]

theorem shifted_tail (hs : ∀ i, W (i+1) 0 = W 0 (i+1))
    (hq : ∀ i < n, ∀ j < n, q i j = deleteZero W i j)
    (x : ℕ) (xs : List ℕ) (hb : ∀ i ∈ x :: xs, i < n) :
    walkCost W (x+1) (xs.map Nat.succ) 0 =
      pathCost q (x :: xs) + W 0 (x+1) +
      2 * (xs.map (fun i => W 0 (i+1))).sum := by
  induction xs generalizing x with
  | nil => simp [walkCost, pathCost, hs]
  | cons y ys ih =>
    have hxy := hq x (hb x (by simp)) y (hb y (by simp))
    have htail := ih y (fun i hi => hb i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons, walkCost, pathCost, List.sum_cons, htail, hxy, deleteZero]
    ring

theorem shifted_tour (hs : ∀ i, W (i+1) 0 = W 0 (i+1))
    (hq : ∀ i < n, ∀ j < n, q i j = deleteZero W i j)
    (hn : 0 < n) (hp : P.Perm (List.range n)) :
    tourCost W (insertZero P) = pathCost q P +
      2 * ((List.range n).map (fun i => W 0 (i+1))).sum := by
  rw [← (hp.map (fun i => W 0 (i+1))).sum_eq]
  cases P with
  | nil =>
    have h := hp.length_eq
    simp only [List.length_nil, List.length_range] at h
    omega
  | cons x xs =>
    have eq := shifted_tail hs hq x xs (fun i hi => List.mem_range.mp (hp.mem_iff.mp hi))
    simp only [insertZero, List.map_cons, tourCost, walkCost, List.sum_cons, eq]
    ring

theorem insert_opt (hs : ∀ i, W (i+1) 0 = W 0 (i+1))
    (hq : ∀ i < n, ∀ j < n, q i j = deleteZero W i j)
    (hn : 0 < n) (hp : admissiblePath n q P) :
    admissibleTour (n+1) W (insertZero P) := by
  refine ⟨insert_perm hp.1, ?_⟩
  intro T ht
  have hm : 0 ∈ T := ht.mem_iff.mpr (List.mem_range.mpr (Nat.zero_lt_succ n))
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hm
  have hz : ((0 :: b) ++ a).Perm (List.range (n+1)) := List.perm_append_comm.trans ht
  obtain ⟨hu, he⟩ := unpad_perm hz rfl
  rw [rotate_cost W a 0 b, ← he, shifted_tour hs hq hn hp.1, shifted_tour hs hq hn hu]
  exact add_le_add_left (hp.2 _ hu) _

theorem endpoint_oracle (ho : validEndpoints o) (hn : 3 ≤ n)
    (hq : ∀ i < n-1, ∀ j < n-1, undirected q i j = deleteZero (undirected W) i j) :
    ∃ T, admissibleTour n (undirected W) T ∧ onTour 0 ((o (n-1) q).1+1) T := by
  obtain ⟨P,hp,head,_⟩ := ho (n-1) q (by omega)
  have hs : ∀ i, undirected W (i+1) 0 = undirected W 0 (i+1) := by
    intro i
    simp only [undirected, min_comm (i+1) 0, max_comm (i+1) 0]
  have h := insert_opt hs hq (by omega) hp
  rw [show n - 1 + 1 = n by omega] at h
  refine ⟨insertZero P, h, ?_⟩
  obtain ⟨t, eq⟩ := List.head?_eq_some_iff.mp head
  rw [eq]
  exact Or.inl (List.Mem.head _)

theorem dummy_cost (w : ℕ → ℕ → ℝ) (P : List ℕ) :
    tourCost (dummy w) (insertZero P) = pathCost w P := by
  cases P with
  | nil => simp [insertZero, dummy, tourCost, walkCost, pathCost]
  | cons x xs =>
    have tail : ∀ (a : ℕ) (l : List ℕ),
        walkCost (dummy w) (a+1) (l.map Nat.succ) 0 = pathCost w (a :: l) := by
      intro a l
      induction l generalizing a with
      | nil => simp [walkCost, pathCost, dummy]
      | cons b bs ih =>
        simp only [List.map_cons, walkCost, pathCost, ih]
        simp [dummy]
    simp only [insertZero, List.map_cons, tourCost, walkCost, tail]
    simp [dummy]

theorem unpad_opt (ht : admissibleTour (n+1) (dummy w) T) (head : T.head? = some 0) :
    admissiblePath n w (unpad T) := by
  obtain ⟨hp,he⟩ := unpad_perm ht.1 head
  refine ⟨hp, ?_⟩
  intro P hP
  have h := ht.2 (insertZero P) (insert_perm hP)
  rw [← dummy_cost w (unpad T), he, ← dummy_cost w P]
  exact h

theorem Sound.solve_head {f : Selector} (hf : Sound n w f) (hn : 1 < n) :
    (solve f n w).head? = some 0 := by
  have h := hf.rounds_ok (xy := (List.range n, List.range n)) (k := 1) (j := n-2)
    le_rfl (by omega) (root_pair w hn)
  unfold solve
  dsimp only
  split
  · exact h.1.2
  · exact h.2.1.2

theorem Sound.solve_path {f : Selector} (hf : Sound (n+1) (dummy w) f) (hn : 0 < n) :
    admissiblePath n w (unpad (solve f (n+1) (dummy w))) :=
  unpad_opt (hf.solve_ok (by omega)) (hf.solve_head (by omega))

end OMA.TriSearch

/- Oracle -/

namespace OMA.TriSearch

open OMA.S_mo_515627 OMA.Lift

noncomputable def clip (m : ℕ) (W : ℕ → ℕ → ℝ) (i j : ℕ) :=
  if i < m ∧ j < m then W i j else 0

noncomputable def actual (isEnd : Bool) (o : EdgeOracle) (m : ℕ) (W : ℕ → ℕ → ℝ) :=
  if isEnd then (0,(o (m-1) (clip (m-1) (deleteZero W))).1 + 1) else o m (clip m W)

variable {isEnd : Bool} {o : EdgeOracle} {m i j : ℕ} {W w : ℕ → ℕ → ℝ} {T : List ℕ}

theorem symm_undirected (hs : ∀ i j, W i j = W j i) : undirected W = W := by
  funext i j
  unfold undirected
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, hs j i]

theorem clip_eq (hs : ∀ i j, W i j = W j i) (hi : i < m) (hj : j < m) :
    undirected (clip m W) i j = W i j := by
  have eq : undirected (clip m W) i j = undirected W i j := by
    unfold undirected clip
    rw [if_pos ⟨lt_of_le_of_lt (min_le_left i j) hi, max_lt hi hj⟩]
  rw [eq, symm_undirected hs]

theorem ring_bounds (ht : T.Perm (List.range m)) (he : (i,j) ∈ ring T) :
    i < m ∧ j < m := by
  have hb (x : ℕ) (hx : x ∈ T) := List.mem_range.mp (ht.mem_iff.mp hx)
  obtain ⟨hi,hj⟩ := endpoints_in (p := T) (z := start T 0) (a := i) (b := j) he
  refine ⟨hb i hi, hb j ?_⟩
  rcases hj with h | h
  · exact h
  · rw [h]
    cases T with
    | nil => simp at hi
    | cons a l => exact List.Mem.head _

theorem tour_agree (eq : ∀ i < m, ∀ j < m, W i j = w i j) (ht : T.Perm (List.range m)) :
    tourCost W T = tourCost w T := by
  rw [ring_cost, ring_cost]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,b⟩ h
  have hb := ring_bounds ht h
  exact eq a hb.1 b hb.2

theorem actual_ok (ho : if isEnd then validEndpoints o else validOracle o)
    (hm : 3 ≤ m) (hs : ∀ i j, W i j = W j i) :
    ∃ T, admissibleTour m W T ∧ onTour (actual isEnd o m W).1 (actual isEnd o m W).2 T := by
  cases isEnd with
  | false =>
    have hv : validOracle o := ho
    obtain ⟨T,ht,he⟩ := hv m (clip m W) hm
    refine ⟨T, ⟨ht.1, ?_⟩, he⟩
    intro S hS
    have eq : ∀ i < m, ∀ j < m, undirected (clip m W) i j = W i j :=
      fun _ hi _ hj => clip_eq hs hi hj
    rw [← tour_agree eq ht.1, ← tour_agree eq hS]
    exact ht.2 _ hS
  | true =>
    have hv : validEndpoints o := ho
    have hd : ∀ i j, deleteZero W i j = deleteZero W j i := by
      intro i j
      unfold deleteZero
      rw [hs (i+1) (j+1)]
      ring
    have hq : ∀ i < m-1, ∀ j < m-1,
        undirected (clip (m-1) (deleteZero W)) i j = deleteZero (undirected W) i j := by
      intro i hi j hj
      rw [symm_undirected hs, clip_eq hd hi hj]
    obtain ⟨T,ht,he⟩ := endpoint_oracle hv hm hq
    rw [symm_undirected hs] at ht
    exact ⟨T,ht,he⟩

end OMA.TriSearch

/- Costs -/

namespace OMA.TriSearch

open OMA.S_mo_515627 OMA.Lift

noncomputable def price (n k r : ℕ) (B : ℝ) (w : ℕ → ℕ → ℝ) (P : List ℕ) (u v : ℕ) : ℝ := by
  classical
  exact if Allowed P k r u v then (w u v + B) / (4 * n * B) else 150

variable {n k r u v : ℕ} {B : ℝ} {w : ℕ → ℕ → ℝ} {P Q T U : List ℕ}

theorem price_allow (h : Allowed P k r u v) :
    price n k r B w P u v = (w u v + B) / (4 * n * B) := by
  unfold price
  exact if_pos h

theorem price_deny (h : ¬ Allowed P k r u v) :
    price n k r B w P u v = 150 := by
  unfold price
  exact if_neg h

theorem price_nonneg (hB : 0 < B) (hw : ∀ i j, |w i j| ≤ B) (u v : ℕ) :
    0 ≤ price n k r B w P u v := by
  by_cases h : Allowed P k r u v
  · rw [price_allow h]
    have hl := (abs_le.mp (hw u v)).1
    exact div_nonneg (by linarith) (by positivity)
  · rw [price_deny h]
    norm_num

theorem ring_size (T : List ℕ) : (ring T).length = T.length := by
  cases T with
  | nil => rfl
  | cons x xs => simp [ring, edges]

theorem total_upper (hw : ∀ i j, |w i j| ≤ B) (es : List Edge) :
    total w es ≤ (es.length : ℝ) * B := by
  induction es with
  | nil => simp [total]
  | cons e t ih =>
    obtain ⟨i,j⟩ := e
    rw [total_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [(abs_le.mp (hw i j)).2]

theorem member_le_total {c : ℕ → ℕ → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    {es : List Edge} (hm : (u,v) ∈ es) : c u v ≤ total c es := by
  have pos (l : List Edge) : 0 ≤ total c l := by
    induction l with
    | nil => simp [total]
    | cons e t ih =>
      obtain ⟨i,j⟩ := e
      rw [total_cons]
      exact add_nonneg (hc i j) ih
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hm
  rw [total_append, total_cons]
  linarith [pos a, pos b]

theorem price_formula {es : List Edge} (h : ∀ uv ∈ es, Allowed P k r uv.1 uv.2) :
    total (price n k r B w P) es = (total w es + es.length * B) / (4 * n * B) := by
  induction es with
  | nil => simp [total]
  | cons e t ih =>
    obtain ⟨i,j⟩ := e
    have ha : Allowed P k r i j := h _ (List.Mem.head _)
    have hb := ih (fun uv hm => h uv (List.mem_cons_of_mem _ hm))
    rw [total_cons, price_allow ha, hb, total_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

theorem eligible_price (hp : Entry n P) (hk : 1 ≤ k) (hkr : k < r) (hr : r ≤ n)
    (he : Eligible n k r P T) :
    tourCost (price n k r B w P) T = (tourCost w T + n * B) / (4 * n * B) := by
  have ha : ∀ uv ∈ ring T, Allowed P k r uv.1 uv.2 := by
    rw [ring_arcs]
    exact (hp.arcs he.1 hk hkr hr).mpr he
  rw [ring_cost, ring_cost, price_formula ha, ring_size, he.1.len]

theorem price_upper (hp : Entry n P) (hk : 1 ≤ k) (hkr : k < r) (hr : r ≤ n)
    (hB : 0 < B) (hw : ∀ i j, |w i j| ≤ B) (he : Eligible n k r P T) :
    tourCost (price n k r B w P) T ≤ 1/2 := by
  have hn : 0 < n := by omega
  have hu := total_upper hw (ring T)
  rw [ring_size, he.1.len] at hu
  rw [eligible_price hp hk hkr hr he, div_le_iff₀ (by positivity), ring_cost]
  linarith

theorem price_eligible (hp : Entry n P) (hk : 1 ≤ k) (hkr : k < r) (hr : r ≤ n)
    (hB : 0 < B) (hw : ∀ i j, |w i j| ≤ B) (ht : Entry n T)
    (hc : tourCost (price n k r B w P) T ≤ 1/2) :
    Eligible n k r P T := by
  apply (hp.arcs ht hk hkr hr).mp
  unfold Arcs
  rw [← ring_arcs]
  rintro ⟨u,v⟩ hm
  change Allowed P k r u v
  by_contra h
  have hle := member_le_total (c := price n k r B w P) (price_nonneg hB hw) hm
  rw [price_deny h, ← ring_cost] at hle
  linarith

theorem price_decode (hp : Entry n P) (hk : 1 ≤ k) (hkr : k < r) (hr : r ≤ n)
    (hB : 0 < B) (hw : ∀ i j, |w i j| ≤ B) (ht : T.Perm (List.range n))
    (hc : tourCost (price n k r B w P) T ≤ 1/2) :
    ∃ S, Eligible n k r P S ∧ ∀ Q U, Entry n Q → Eligible n k r Q U →
      tourCost (price n k r B w P) T ≤ tourCost (price n k r B w Q) U →
      tourCost w S ≤ tourCost w U := by
  have hn : 0 < n := by omega
  have hm : 0 ∈ T := ht.mem_iff.mpr (List.mem_range.mpr hn)
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hm
  have hs : Entry n ((0 :: b) ++ a) := ⟨List.perm_append_comm.trans ht, rfl⟩
  rw [rotate_cost _ a 0 b] at hc
  have he := price_eligible hp hk hkr hr hB hw hs hc
  refine ⟨_, he, ?_⟩
  intro Q U hq hu hle
  rw [rotate_cost _ a 0 b, eligible_price hp hk hkr hr he,
      eligible_price hq hk hkr hr hu, div_le_div_iff_of_pos_right (by positivity)] at hle
  linarith

end OMA.TriSearch

/- Selector -/

namespace OMA.TriSearch
open OMA.Lift OMA.Prism OMA.S_mo_515627

def pick (P Q R : Word) (i : ℕ) := if i = 0 then P else if i = 1 then Q else R

def retain (P Q R : Word) (d : ℕ) : Slot :=
  (if d = 0 then R else P, if d = 1 then R else Q)

noncomputable def matrices (n k r : ℕ) (B : ℝ) (w : ℕ → ℕ → ℝ) (P Q R : Word) :
    Matrix := fun i => price n k r B w (pick P Q R i)

noncomputable def ruling (isEnd : Bool) (o : EdgeOracle) (n : ℕ) (c : Matrix) :=
  let ans := actual isEnd o (12*n) (query c)
  exclude (localId ans.1) (localId ans.2)

noncomputable def selectThree (isEnd : Bool) (o : EdgeOracle) (n : ℕ)
    (B : ℝ) (w : ℕ → ℕ → ℝ) : Selector :=
  fun k r P Q R => retain P Q R (ruling isEnd o n (matrices n k r B w P Q R))

variable {n k r : ℕ} {B : ℝ} {w : ℕ → ℕ → ℝ} {P Q R T : Word}
    {o : EdgeOracle} {isEnd : Bool}

theorem cheapest_mode {c : Matrix} (hn : 3 ≤ n)
    (ho : if isEnd then validEndpoints o else validOracle o)
    (hc : Nonnegative c) (hcheap : ∃ U, U.Perm (List.range n) ∧ tourCost (c 0) U ≤ 1/2) :
    ∃ i S, i < 3 ∧ ruling isEnd o n c ≠ i ∧ S.Perm (List.range n) ∧
      tourCost (c i) S ≤ 1/2 ∧
      ∀ j < 3, ∀ U, U.Perm (List.range n) → tourCost (c i) S ≤ tourCost (c j) U := by
  obtain ⟨p,hp,he⟩ := actual_ok ho (show 3 ≤ 12*n by omega) (query_symm c)
  have upper (j : ℕ) (hj : j < 3) (U : Word) (hU : U.Perm (List.range n)) :
      tourCost (query c) p ≤ 480 * (n : ℝ) + tourCost (c j) U := by
    have h := hp.2 (expand j false U) ((expand_perm hj).mpr hU)
    rw [expand_cost c hj hn hU] at h
    exact h
  obtain ⟨U,hU,hb⟩ := hcheap
  have low := (upper 0 (by decide) U hU).trans (add_le_add_right hb _)
  obtain ⟨i,d,t,hi,ht,hed,hval⟩ := decode_cycle hc hn hp.1 low he
  have hd := (expand_perm hi).mp ht
  rw [expand_cost c hi hn hd] at hval
  refine ⟨i,if d then t.reverse else t,hi,expand_excludes hi hed,?_,?_,?_⟩
  · split
    · exact (List.reverse_perm t).trans hd
    · exact hd
  · linarith
  · intro j hj u hu
    linarith [upper j hj u hu]

theorem retain_valid {d i : ℕ} (hp : Entry n P) (hq : Entry n Q) (hr : Entry n R)
    (hi : i < 3) (hd : d < 3) (hne : d ≠ i) (he : Eligible n k r (pick P Q R i) T) :
    Entry n (retain P Q R d).1 ∧ Entry n (retain P Q R d).2 ∧
    (Eligible n k r (retain P Q R d).1 T ∨ Eligible n k r (retain P Q R d).2 T) := by
  simp only [retain]
  constructor
  · split <;> assumption
  constructor
  · split <;> assumption
  interval_cases i
  · left
    simpa [hne] using (show Eligible n k r P T from he)
  · right
    simpa [hne] using (show Eligible n k r Q T from he)
  · by_cases hz : d = 0
    · left
      simpa [hz] using (show Eligible n k r R T from he)
    · right
      have : d = 1 := by omega
      simpa [this] using (show Eligible n k r R T from he)

theorem selectThree_sound (hn : 3 ≤ n)
    (ho : if isEnd then validEndpoints o else validOracle o)
    (hB : 0 < B) (hw : ∀ i j, |w i j| ≤ B) :
    Sound n w (selectThree isEnd o n B w) := by
  intro k r hk hkr hr P Q R hp hq ht
  let c := matrices n k r B w P Q R
  have hc : Nonnegative c := fun _ u v _ => price_nonneg hB hw u v
  have hu : tourCost (c 0) P ≤ 1/2 :=
    price_upper hp hk hkr hr hB hw (hp.eligible hkr hr)
  obtain ⟨i,S,hi,hne,hS,hprice,hmin⟩ := cheapest_mode hn ho hc ⟨P,hp.1,hu⟩
  have he : Entry n (pick P Q R i) := by unfold pick; split_ifs <;> assumption
  obtain ⟨T,hT,hbest⟩ := price_decode he hk hkr hr hB hw hS hprice
  obtain ⟨ha,hb,hc'⟩ := retain_valid hp hq ht hi (exclude_lt _ _) hne hT
  apply picks_of_min hp hq ht ha hb hc'
  intro V hv
  rcases hv with hv|hv|hv
  · exact hbest P V hp hv (hmin 0 (by decide) V hv.1.1)
  · exact hbest Q V hq hv (hmin 1 (by decide) V hv.1.1)
  · exact hbest R V ht hv (hmin 2 (by decide) V hv.1.1)

theorem optimal_recovery (hn : 3 ≤ n)
    (ho : if isEnd then validEndpoints o else validOracle o)
    (hB : 0 < B) (hw : ∀ i j, |w i j| ≤ B) :
    admissibleTour n w (solve (selectThree isEnd o n B w) n w) :=
  (selectThree_sound hn ho hB hw).solve_ok (by omega)

theorem optimal_path (hn : 3 ≤ n) (ho : validEndpoints o)
    (hB : 0 < B) (hw : ∀ i j, |dummy w i j| ≤ B) :
    admissiblePath n w
      (unpad (solve (selectThree true o (n+1) B (dummy w)) (n+1) (dummy w))) :=
  (selectThree_sound (n := n+1) (isEnd := true) (o := o) (by omega) ho hB hw).solve_path
    (by omega)

end OMA.TriSearch

/- MachineBase -/

-- Instruction lemmas adapted from svengeboers, PR 199101.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27ec7f93432e72d61e26ffaaf74176e6508fd97e/proofs/mo-515627.R1.H3.lean
namespace OMA.P_mo_515627_R1_H3

open OMA.S_mo_515627

lemma run_halted (prog : List Instruction) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ)
    {s : Registers} (h : prog[s.pc]? = none) :
    ∀ fuel, run prog w oracle limit fuel s = s
  | 0 => rfl
  | _ + 1 => by simp [run, h]

lemma run_add (prog : List Instruction) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    ∀ (t₁ t₂ : ℕ) (s : Registers),
      run prog w oracle limit (t₁ + t₂) s =
        run prog w oracle limit t₂ (run prog w oracle limit t₁ s)
  | 0, t₂, s => by simp [run]
  | t₁ + 1, t₂, s => by
    rw [Nat.succ_add]
    simp only [run]
    cases h : prog[s.pc]? with
    | none =>
      rw [run_halted prog w oracle limit h]
    | some c =>
      exact run_add prog w oracle limit t₁ t₂ (advance c s w oracle limit)

def Reaches (prog : List Instruction) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ)
    (s₁ : Registers) (bound : ℕ) (s₂ : Registers) : Prop :=
  ∃ t ≤ bound, run prog w oracle limit t s₁ = s₂

lemma Reaches.refl {prog w oracle limit s} : Reaches prog w oracle limit s 0 s :=
  ⟨0, le_refl 0, rfl⟩

lemma Reaches.trans {prog w oracle limit s₁ s₂ s₃ b₁ b₂}
    (h₁ : Reaches prog w oracle limit s₁ b₁ s₂)
    (h₂ : Reaches prog w oracle limit s₂ b₂ s₃) :
    Reaches prog w oracle limit s₁ (b₁ + b₂) s₃ := by
  rcases h₁ with ⟨t₁, ht₁, hr₁⟩
  rcases h₂ with ⟨t₂, ht₂, hr₂⟩
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, by rw [run_add, hr₁, hr₂]⟩

lemma Reaches.mono {prog w oracle limit s₁ s₂ b₁ b₂}
    (hle : b₁ ≤ b₂) (h : Reaches prog w oracle limit s₁ b₁ s₂) :
    Reaches prog w oracle limit s₁ b₂ s₂ := by
  rcases h with ⟨t, ht, hr⟩
  exact ⟨t, le_trans ht hle, hr⟩

lemma Reaches.step {prog w oracle limit s c} (h : prog[s.pc]? = some c) :
    Reaches prog w oracle limit s 1 (advance c s w oracle limit) :=
  ⟨1, le_refl 1, by simp [run, h]⟩

lemma Reaches.to_cap {prog w oracle cap s₁ bound s₂}
    (h : Reaches prog w oracle cap s₁ bound s₂) (hb : bound ≤ cap) (hhalt : prog[s₂.pc]? = none) :
    run prog w oracle cap cap s₁ = s₂ := by
  rcases h with ⟨t, ht, hr⟩
  have hle : t ≤ cap := le_trans ht hb
  have hcap : t + (cap - t) = cap := by omega
  calc run prog w oracle cap cap s₁
      = run prog w oracle cap (t + (cap - t)) s₁ := by rw [hcap]
    _ = run prog w oracle cap (cap - t) (run prog w oracle cap t s₁) := run_add ..
    _ = run prog w oracle cap (cap - t) s₂ := by rw [hr]
    _ = s₂ := run_halted prog w oracle cap hhalt (cap - t)

def shiftInstr (off : ℕ) : Instruction → Instruction
  | .branchN a b yes no => .branchN a b (yes + off) (no + off)
  | .branchR a b yes no => .branchR a b (yes + off) (no + off)
  | c => c

lemma shiftInstr_zero (c : Instruction) : shiftInstr 0 c = c := by
  cases c <;> simp [shiftInstr]

lemma shiftInstr_add (a b : ℕ) (c : Instruction) :
    shiftInstr a (shiftInstr b c) = shiftInstr (a + b) c := by
  cases c <;> simp [shiftInstr] <;> omega

def shiftProg (off : ℕ) (b : List Instruction) : List Instruction :=
  b.map (shiftInstr off)

@[simp] lemma shiftProg_length (off : ℕ) (b : List Instruction) :
    (shiftProg off b).length = b.length := by
  simp [shiftProg]

lemma shiftProg_zero (b : List Instruction) : shiftProg 0 b = b := by
  induction b with
  | nil => rfl
  | cons c cs ih =>
    unfold shiftProg at ih ⊢
    simp [shiftInstr_zero, ih]

lemma shiftProg_add (a b : ℕ) (p : List Instruction) :
    shiftProg a (shiftProg b p) = shiftProg (a + b) p := by
  simp [shiftProg, List.map_map, Function.comp_def, shiftInstr_add]

def Contains (prog : List Instruction) (off : ℕ) (b : List Instruction) : Prop :=
  ∀ i (hi : i < b.length), prog[off + i]? = some (shiftInstr off b[i])

lemma Contains.self (b : List Instruction) : Contains b 0 b := by
  intro i hi
  simp [shiftInstr_zero, hi]

lemma Contains.at {prog off b} (h : Contains prog off b) (i : ℕ) (hi : i < b.length) :
    prog[off + i]? = some (shiftInstr off b[i]) :=
  h i hi

lemma Contains.of_getElem? {prog off b} (h : Contains prog off b) {i : ℕ} {c : Instruction}
    (hc : b[i]? = some c) : prog[off + i]? = some (shiftInstr off c) := by
  have hi : i < b.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc
    cases hc
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hc
  subst hc
  exact h i hi

lemma Contains.of_append_left {prog off b₁ b₂} (h : Contains prog off (b₁ ++ b₂)) :
    Contains prog off b₁ := by
  intro i hi
  have hc : (b₁ ++ b₂)[i]? = some b₁[i] := by
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  exact h.of_getElem? hc

lemma Contains.of_append_right {prog off b₁ b₂}
    (h : Contains prog off (b₁ ++ shiftProg b₁.length b₂)) :
    Contains prog (off + b₁.length) b₂ := by
  intro i hi
  have hc : (b₁ ++ shiftProg b₁.length b₂)[b₁.length + i]? = some (shiftInstr b₁.length b₂[i]) := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    simp [shiftProg, hi]
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc, shiftInstr_add] at h1
  exact h1

def seq (b₁ b₂ : List Instruction) : List Instruction :=
  b₁ ++ shiftProg b₁.length b₂

@[simp] lemma seq_length (b₁ b₂ : List Instruction) :
    (seq b₁ b₂).length = b₁.length + b₂.length := by
  simp [seq]

lemma Contains.seq_left {prog off b₁ b₂} (h : Contains prog off (seq b₁ b₂)) :
    Contains prog off b₁ :=
  h.of_append_left

lemma Contains.seq_right {prog off b₁ b₂} (h : Contains prog off (seq b₁ b₂)) :
    Contains prog (off + b₁.length) b₂ :=
  h.of_append_right

def ifLeN (a b : ℕ) (thenB elseB : List Instruction) : List Instruction :=
  [.branchN a b 1 (thenB.length + 2)] ++
    shiftProg 1 thenB ++
    [.branchN 0 0 (thenB.length + elseB.length + 2) (thenB.length + elseB.length + 2)] ++
    shiftProg (thenB.length + 2) elseB

@[simp] lemma ifLeN_length (a b : ℕ) (thenB elseB : List Instruction) :
    (ifLeN a b thenB elseB).length = thenB.length + elseB.length + 2 := by
  simp [ifLeN]; omega

lemma Contains.ifLeN_head {prog off a b thenB elseB}
    (h : Contains prog off (ifLeN a b thenB elseB)) :
    prog[off]? = some (.branchN a b (1 + off) (thenB.length + 2 + off)) := by
  have h0 := h.of_getElem? (i := 0) (c := .branchN a b 1 (thenB.length + 2)) (by simp [ifLeN])
  simpa [shiftInstr] using h0

lemma Contains.ifLeN_then {prog off a b thenB elseB}
    (h : Contains prog off (ifLeN a b thenB elseB)) :
    Contains prog (off + 1) thenB := by
  intro i hi
  have hc : (ifLeN a b thenB elseB)[1 + i]? = some (shiftInstr 1 thenB[i]) := by
    simp only [ifLeN, List.append_assoc, List.cons_append, List.nil_append]
    rw [show 1 + i = i + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp [hi])]
    simp [shiftProg, hi]
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc, shiftInstr_add] at h1
  exact h1

lemma Contains.ifLeN_jump {prog off a b thenB elseB}
    (h : Contains prog off (ifLeN a b thenB elseB)) :
    prog[off + 1 + thenB.length]? =
      some (.branchN 0 0 (thenB.length + elseB.length + 2 + off)
        (thenB.length + elseB.length + 2 + off)) := by
  have hc : (ifLeN a b thenB elseB)[1 + thenB.length]? =
      some (.branchN 0 0 (thenB.length + elseB.length + 2) (thenB.length + elseB.length + 2)) := by
    simp only [ifLeN, List.append_assoc, List.cons_append, List.nil_append]
    rw [show 1 + thenB.length = thenB.length + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp)]
    simp
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc] at h1
  simpa [shiftInstr] using h1

lemma Contains.ifLeN_else {prog off a b thenB elseB}
    (h : Contains prog off (ifLeN a b thenB elseB)) :
    Contains prog (off + (thenB.length + 2)) elseB := by
  intro i hi
  have hc : (ifLeN a b thenB elseB)[(thenB.length + 2) + i]? =
      some (shiftInstr (thenB.length + 2) elseB[i]) := by
    simp only [ifLeN, List.append_assoc, List.cons_append, List.nil_append]
    rw [show thenB.length + 2 + i = (thenB.length + 1 + i) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp; omega)]
    simp only [shiftProg_length]
    rw [show thenB.length + 1 + i - thenB.length = i + 1 by omega, List.getElem?_cons_succ]
    simp [shiftProg, hi]
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc, shiftInstr_add] at h1
  exact h1

lemma reaches_ifLeN_true {prog off a b thenB elseB w oracle limit s s' bound}
    (hc : Contains prog off (ifLeN a b thenB elseB))
    (hpc : s.pc = off) (hcond : s.natReg a ≤ s.natReg b)
    (hthen : Reaches prog w oracle limit {s with pc := off + 1} bound s')
    (hs'pc : s'.pc = off + 1 + thenB.length) :
    Reaches prog w oracle limit s (bound + 2) {s' with pc := off + (ifLeN a b thenB elseB).length} := by
  have h1 : Reaches prog w oracle limit s 1 {s with pc := off + 1} := by
    have hstep := Reaches.step (w := w) (oracle := oracle) (limit := limit)
      (by rw [hpc]; exact hc.ifLeN_head)
    simpa [advance, hcond, Nat.add_comm] using hstep
  have h2 : Reaches prog w oracle limit s' 1
      {s' with pc := off + (ifLeN a b thenB elseB).length} := by
    have hstep := Reaches.step (w := w) (oracle := oracle) (limit := limit)
      (by rw [hs'pc]; exact hc.ifLeN_jump)
    simpa [advance, ifLeN_length, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep
  exact ((h1.trans hthen).trans h2).mono (by omega)

lemma reaches_ifLeN_false {prog off a b thenB elseB w oracle limit s s' bound}
    (hc : Contains prog off (ifLeN a b thenB elseB))
    (hpc : s.pc = off) (hcond : ¬ (s.natReg a ≤ s.natReg b))
    (helse : Reaches prog w oracle limit {s with pc := off + (thenB.length + 2)} bound s') :
    Reaches prog w oracle limit s (bound + 1) s' := by
  have h1 : Reaches prog w oracle limit s 1 {s with pc := off + (thenB.length + 2)} := by
    have hstep := Reaches.step (w := w) (oracle := oracle) (limit := limit)
      (by rw [hpc]; exact hc.ifLeN_head)
    simpa [advance, hcond, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep
  exact (h1.trans helse).mono (by omega)

def whileLeN (a b : ℕ) (body : List Instruction) : List Instruction :=
  [.branchN a b 1 (body.length + 2)] ++
    shiftProg 1 body ++
    [.branchN 0 0 0 0]

@[simp] lemma whileLeN_length (a b : ℕ) (body : List Instruction) :
    (whileLeN a b body).length = body.length + 2 := by
  simp [whileLeN]

lemma Contains.whileLeN_head {prog off a b body}
    (h : Contains prog off (whileLeN a b body)) :
    prog[off]? = some (.branchN a b (1 + off) (body.length + 2 + off)) := by
  have h0 := h.of_getElem? (i := 0) (c := .branchN a b 1 (body.length + 2)) (by simp [whileLeN])
  simpa [shiftInstr] using h0

lemma Contains.whileLeN_body {prog off a b body}
    (h : Contains prog off (whileLeN a b body)) :
    Contains prog (off + 1) body := by
  intro i hi
  have hc : (whileLeN a b body)[1 + i]? = some (shiftInstr 1 body[i]) := by
    simp only [whileLeN, List.cons_append, List.nil_append]
    rw [show 1 + i = i + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp [hi])]
    simp [shiftProg, hi]
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc, shiftInstr_add] at h1
  exact h1

lemma Contains.whileLeN_back {prog off a b body}
    (h : Contains prog off (whileLeN a b body)) :
    prog[off + 1 + body.length]? = some (.branchN 0 0 off off) := by
  have hc : (whileLeN a b body)[1 + body.length]? = some (.branchN 0 0 0 0) := by
    simp only [whileLeN, List.cons_append, List.nil_append]
    rw [show 1 + body.length = body.length + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp)]
    simp
  have h1 := h.of_getElem? hc
  rw [← Nat.add_assoc] at h1
  simpa [shiftInstr] using h1

lemma reaches_whileLeN {prog off a b body w oracle limit}
    (hc : Contains prog off (whileLeN a b body))
    (Inv : ℕ → Registers → Prop) (stepBound : ℕ)
    (hstop : ∀ s, Inv 0 s → ¬ (s.natReg a ≤ s.natReg b))
    (hstep : ∀ k s, Inv (k + 1) s → s.pc = off →
      s.natReg a ≤ s.natReg b ∧
      ∃ s', Reaches prog w oracle limit {s with pc := off + 1} stepBound s' ∧
        s'.pc = off + 1 + body.length ∧ Inv k {s' with pc := off}) :
    ∀ k s, Inv k s → s.pc = off →
      ∃ s_end, Reaches prog w oracle limit s (k * (stepBound + 2) + 1) s_end ∧
        s_end.pc = off + (whileLeN a b body).length ∧ Inv 0 {s_end with pc := off} := by
  intro k
  induction k with
  | zero =>
    intro s hinv hpc
    have hcond := hstop s hinv
    have h1 : Reaches prog w oracle limit s 1 {s with pc := off + (whileLeN a b body).length} := by
      have hs := Reaches.step (w := w) (oracle := oracle) (limit := limit)
        (by rw [hpc]; exact hc.whileLeN_head)
      simpa [advance, hcond, whileLeN_length, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hs
    refine ⟨{s with pc := off + (whileLeN a b body).length}, h1.mono (by omega), rfl, ?_⟩
    have heq : {s with pc := off} = s := by cases s; simp at hpc; subst hpc; rfl
    simpa [heq] using hinv
  | succ k ih =>
    intro s hinv hpc
    obtain ⟨hcond, s', hbody, hs'pc, hinv'⟩ := hstep k s hinv hpc
    have h1 : Reaches prog w oracle limit s 1 {s with pc := off + 1} := by
      have hs := Reaches.step (w := w) (oracle := oracle) (limit := limit)
        (by rw [hpc]; exact hc.whileLeN_head)
      simpa [advance, hcond, Nat.add_comm] using hs
    have hback : Reaches prog w oracle limit s' 1 {s' with pc := off} := by
      have hs := Reaches.step (w := w) (oracle := oracle) (limit := limit)
        (by rw [hs'pc]; exact hc.whileLeN_back)
      simpa [advance] using hs
    obtain ⟨s_end, hrest, hpc_end, hinv_end⟩ := ih {s' with pc := off} hinv' rfl
    refine ⟨s_end, (((h1.trans hbody).trans hback).trans hrest).mono ?_, hpc_end, hinv_end⟩
    ring_nf; omega

/-! ### Section 3: Straight-line Execution, `ifEqN`, Register Map, and `recoverProg` -/

def isStraightInstr : Instruction → Bool
  | .branchN _ _ _ _ => false
  | .branchR _ _ _ _ => false
  | _ => true

lemma shiftInstr_of_straight {off : ℕ} {c : Instruction} (hc : isStraightInstr c = true) :
    shiftInstr off c = c := by
  cases c <;> simp [isStraightInstr, shiftInstr] at hc ⊢

lemma advance_pc_of_straight {c : Instruction} (hc : isStraightInstr c = true)
    (s : Registers) (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    (advance c s w oracle limit).pc = s.pc + 1 := by
  cases c <;> simp [isStraightInstr, advance] at hc ⊢

noncomputable def execStraight (w : ℕ → ℕ → ℝ) (oracle : EdgeOracle) (limit : ℕ) :
    List Instruction → Registers → Registers
  | [], s => s
  | c :: cs, s => execStraight w oracle limit cs (advance c s w oracle limit)

lemma execStraight_pc {w oracle limit} :
    ∀ (b : List Instruction), (∀ c ∈ b, isStraightInstr c = true) →
      ∀ s : Registers, (execStraight w oracle limit b s).pc = s.pc + b.length
  | [], _, s => by simp [execStraight]
  | c :: cs, hb, s => by
    simp only [execStraight, List.length_cons]
    rw [execStraight_pc cs (fun x hx => hb x (by simp [hx])),
      advance_pc_of_straight (hb c (by simp))]
    omega

lemma reaches_straight {prog off w oracle limit} :
    ∀ (b : List Instruction) (s : Registers),
      Contains prog off b →
      (∀ c ∈ b, isStraightInstr c = true) →
      s.pc = off →
      Reaches prog w oracle limit s b.length (execStraight w oracle limit b s)
  | [], s, _, _, _ => by simpa [execStraight] using Reaches.refl
  | c :: cs, s, hc, hst, hpc => by
    have h0 : prog[s.pc]? = some c := by
      have hget := hc.of_getElem? (i := 0) (c := c) rfl
      rw [Nat.add_zero, shiftInstr_of_straight (hst c (by simp))] at hget
      rw [hpc]; exact hget
    have hstep : Reaches prog w oracle limit s 1 (advance c s w oracle limit) := Reaches.step h0
    have htail : Contains prog (off + 1) cs := by
      intro i hi
      have hget := hc.of_getElem? (i := i + 1) (c := cs[i]) (by simp [hi])
      have hidx : off + (i + 1) = off + 1 + i := by omega
      rw [hidx] at hget
      rw [hget]
      congr 1
      rw [shiftInstr_of_straight (hst cs[i] (by simp)),
          shiftInstr_of_straight (hst cs[i] (by simp))]
    have hrec := reaches_straight (off := off + 1) (w := w) (oracle := oracle) (limit := limit)
      cs (advance c s w oracle limit)
      htail (fun x hx => hst x (by simp [hx]))
      (by rw [advance_pc_of_straight (hst c (by simp)), hpc])
    simpa [execStraight, List.length_cons, Nat.add_comm] using hstep.trans hrec

abbrev N_N : ℕ := 0
abbrev N_ONE : ℕ := 1
abbrev N_ZERO : ℕ := 2
abbrev N_TWO : ℕ := 3
abbrev N_THREE : ℕ := 4
abbrev N_OUT_BASE : ℕ := 5
abbrev N_ACT_BASE : ℕ := 6
abbrev N_TMP1 : ℕ := 19
abbrev R_W : ℕ := 0
abbrev R_ONE : ℕ := 4
abbrev R_SIX : ℕ := 5
abbrev R_THREE : ℕ := 6
def initConstProg : List Instruction :=
  [ .nset N_ONE 1,
    .nset N_ZERO 0,
    .nset N_TWO 2,
    .nset N_THREE 3,
    .nset N_TMP1 64,
    .nplus N_OUT_BASE N_N N_TMP1,
    .nplus N_ACT_BASE N_OUT_BASE N_N,
    .rconst R_ONE 1,
    .rconst R_SIX 6,
    .rconst R_THREE 3,
    .rconst R_W 0 ]

def finalCopyPhaseABody : List Instruction :=
  [ .nplus 4 0 2,
    .nload 5 4,
    .nstore 2 5,
    .nplus 2 2 1 ]

def finalCopyPhaseB : List Instruction :=
  [ .nset 2 5, .nplus 5 0 2, .nload 5 5,
    .nset 2 4, .nplus 4 0 2, .nload 4 4,
    .nset 2 3, .nplus 3 0 2, .nload 3 3,
    .nset 2 2, .nplus 2 0 2, .nload 2 2,
    .nplus 1 0 1, .nload 1 1,
    .nload 0 0 ]

def finalCopyProg : List Instruction :=
  seq [.nminus 3 0 1, .nplus 0 5 2, .nset 2 6]
    (seq (whileLeN 2 3 finalCopyPhaseABody) finalCopyPhaseB)

structure BaseEnv (n : ℕ) (s : Registers) : Prop where
  hN : s.natReg N_N = n
  hOne : s.natReg N_ONE = 1
  hZero : s.natReg N_ZERO = 0
  hTwo : s.natReg N_TWO = 2
  hThree : s.natReg N_THREE = 3
  hOutBase : s.natReg N_OUT_BASE = n + 64
  hActBase : s.natReg N_ACT_BASE = 2 * n + 64
  hROne : s.realReg R_ONE = 1
  hRSix : s.realReg R_SIX = 6
  hRThree : s.realReg R_THREE = 3

lemma spec_finalCopy {prog off n w oracle limit}
    (hc : Contains prog off finalCopyProg) (hn : 3 ≤ n) (s : Registers)
    (hpc : s.pc = off) (henv : BaseEnv n s) :
    ∃ s', Reaches prog w oracle limit s (7 * n + 25) s' ∧
      s'.pc = off + finalCopyProg.length ∧
      ∀ i < n, s'.natReg i = s.natReg (n + 64 + i) := by
  let setup : List Instruction := [.nminus 3 0 1, .nplus 0 5 2, .nset 2 6]
  have hst_setup : ∀ c ∈ setup, isStraightInstr c = true := by
    intro c h; simp [setup] at h; rcases h with rfl | rfl | rfl <;> rfl
  let s1 := execStraight w oracle limit setup s
  have hr1 : Reaches prog w oracle limit s 3 s1 :=
    reaches_straight setup s hc.seq_left hst_setup hpc
  have hs1pc : s1.pc = off + 3 := by rw [execStraight_pc setup hst_setup, hpc]; rfl
  have hc_loop := hc.seq_right.seq_left
  let k0 := n - 6
  let Inv (k : ℕ) (st : Registers) : Prop :=
    k ≤ k0 ∧
    st.natReg 0 = n + 64 ∧
    st.natReg 1 = 1 ∧
    st.natReg 2 = max 6 n - k ∧
    st.natReg 3 = n - 1 ∧
    (∀ i, 6 ≤ i → i < max 6 n - k → st.natReg i = s.natReg (n + 64 + i)) ∧
    (∀ i < n, st.natReg (n + 64 + i) = s.natReg (n + 64 + i))
  have hinv0 : Inv k0 s1 := by
    refine ⟨le_refl k0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s1, setup, execStraight, advance, Function.update, henv.hOutBase, henv.hZero]
    · simp [s1, setup, execStraight, advance, Function.update, henv.hOne]
    · simp [s1, setup, execStraight, advance, Function.update, k0]; omega
    · simp [s1, setup, execStraight, advance, Function.update, henv.hN, henv.hOne]
    · intro i hi1 hi2; simp [k0] at hi2; omega
    · intro i hi
      simp only [s1, setup, execStraight, advance, Function.update]
      split_ifs <;> omega
  have hst_body : ∀ c ∈ finalCopyPhaseABody, isStraightInstr c = true := by
    intro c h; simp [finalCopyPhaseABody] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  have hloop := reaches_whileLeN (w := w) (oracle := oracle) (limit := limit) hc_loop
    Inv 4
    (fun st h => by rcases h with ⟨_, _, _, h2, h3, _, _⟩; rw [h2, h3]; omega)
    (fun k st hinv _ => by
      rcases hinv with ⟨hk, h0, h1, h2, h3, hcopied, hout⟩
      have hidx_val : max 6 n - (k + 1) = n - (k + 1) := by dsimp [k0] at hk; omega
      have hi_ge : 6 ≤ n - (k + 1) := by dsimp [k0] at hk; omega
      have hi_lt : n - (k + 1) < n := by dsimp [k0] at hk; omega
      have h2' : st.natReg 2 = n - (k + 1) := by omega
      refine ⟨by rw [h2', h3]; omega, ?_⟩
      let st_a := advance (.nplus 4 0 2) {st with pc := off + 3 + 1} w oracle limit
      have h_a_nr : st_a.natReg = Function.update st.natReg 4 (n + 64 + (n - (k + 1))) := by
        simp [st_a, advance, h0, h2']
      let st_b := advance (.nload 5 4) st_a w oracle limit
      have h_b_nr : st_b.natReg = Function.update st_a.natReg 5 (s.natReg (n + 64 + (n - (k + 1)))) := by
        have h4ne : n + 64 + (n - (k + 1)) ≠ 4 := by omega
        simp [st_b, advance, h_a_nr, Function.update_self, Function.update_of_ne h4ne,
          hout (n - (k + 1)) hi_lt]
      let st_c := advance (.nstore 2 5) st_b w oracle limit
      have h_c_nr : st_c.natReg =
          Function.update st_b.natReg (n - (k + 1)) (s.natReg (n + 64 + (n - (k + 1)))) := by
        simp [st_c, advance, h_b_nr, h_a_nr, Function.update_self, h2']
      let st2 := execStraight w oracle limit finalCopyPhaseABody {st with pc := off + 3 + 1}
      have hst2_eq : st2 = advance (.nplus 2 2 1) st_c w oracle limit := rfl
      have h_2_nr : st2.natReg = Function.update st_c.natReg 2 (n - k) := by
        have h2ne : (2 : ℕ) ≠ n - (k + 1) := by omega
        have h1ne : (1 : ℕ) ≠ n - (k + 1) := by omega
        rw [hst2_eq]
        simp only [advance, h_c_nr, h_b_nr, h_a_nr,
          Function.update_of_ne h2ne, Function.update_of_ne h1ne,
          Function.update_of_ne (show (2 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (2 : ℕ) ≠ 4 by decide),
          Function.update_of_ne (show (1 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (1 : ℕ) ≠ 4 by decide),
          h2', h1]
        congr 1; omega
      have hr_b : Reaches prog w oracle limit {st with pc := off + 3 + 1} 4 st2 :=
        reaches_straight finalCopyPhaseABody _ hc_loop.whileLeN_body hst_body rfl
      refine ⟨st2, hr_b, by rw [execStraight_pc finalCopyPhaseABody hst_body]; rfl, ?_⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h_2_nr, h_c_nr, h_b_nr, h_a_nr]
        simp [Function.update_of_ne (show (0 : ℕ) ≠ n - (k + 1) by omega), h0]
      · rw [h_2_nr, h_c_nr, h_b_nr, h_a_nr]
        simp [Function.update_of_ne (show (1 : ℕ) ≠ n - (k + 1) by omega), h1]
      · rw [h_2_nr, Function.update_self]; dsimp [k0] at hk; omega
      · rw [h_2_nr, h_c_nr, h_b_nr, h_a_nr]
        simp [Function.update_of_ne (show (3 : ℕ) ≠ n - (k + 1) by omega), h3]
      · intro i hi1 hi2
        rw [h_2_nr, h_c_nr, h_b_nr, h_a_nr]
        rw [Function.update_of_ne (by omega)]
        by_cases heq : i = n - (k + 1)
        · subst heq; simp
        · rw [Function.update_of_ne heq, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hcopied i hi1 (by dsimp [k0] at hk; omega)
      · intro i hi
        rw [h_2_nr, h_c_nr, h_b_nr, h_a_nr]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hout i hi)
    k0 s1 hinv0 hs1pc
  obtain ⟨s2, hr_loop, hs2pc, hinv2⟩ := hloop
  rcases hinv2 with ⟨_, h0, h1, _, _, hcopied, hout⟩
  dsimp only at h0 h1 hcopied hout
  have hc_B : Contains prog (off + 3 + (whileLeN 2 3 finalCopyPhaseABody).length) finalCopyPhaseB := by
    simpa [Nat.add_assoc] using hc.seq_right.seq_right
  have hst_B : ∀ c ∈ finalCopyPhaseB, isStraightInstr c = true := by
    intro c h; simp [finalCopyPhaseB] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> rfl
  let s3 := execStraight w oracle limit finalCopyPhaseB s2
  have hr_B : Reaches prog w oracle limit s2 finalCopyPhaseB.length s3 :=
    reaches_straight finalCopyPhaseB s2 hc_B hst_B (by simpa [Nat.add_assoc] using hs2pc)
  -- Step finalCopyPhaseB cleanly in 6 small pieces to keep terms tiny
  have hload_slot : ∀ (k : ℕ) (st : Registers), 2 ≤ k → k ≤ 5 →
      st.natReg 0 = n + 64 →
      (execStraight w oracle limit [.nset 2 k, .nplus k 0 2, .nload k k] st).natReg =
        Function.update (Function.update st.natReg 2 k) k (st.natReg (n + 64 + k)) := by
    intro k st hk1 hk2 hst0
    have h0ne2 : (0 : ℕ) ≠ 2 := by decide
    have h0nek : (0 : ℕ) ≠ k := by omega
    have hmemne : n + 64 + k ≠ k := by omega
    have hmemne2 : n + 64 + k ≠ 2 := by omega
    funext x
    simp only [execStraight, advance, Function.update_self, Function.update_of_ne h0ne2, hst0]
    by_cases hxk : x = k
    · subst hxk
      simp only [Function.update_self, Function.update_of_ne hmemne, Function.update_of_ne hmemne2]
    · rw [Function.update_of_ne hxk, Function.update_of_ne hxk, Function.update_of_ne hxk]
  let t5 := execStraight w oracle limit [.nset 2 5, .nplus 5 0 2, .nload 5 5] s2
  have ht5 : t5.natReg = Function.update (Function.update s2.natReg 2 5) 5 (s2.natReg (n + 64 + 5)) :=
    hload_slot 5 s2 (by omega) (by omega) h0
  let t4 := execStraight w oracle limit [.nset 2 4, .nplus 4 0 2, .nload 4 4] t5
  have ht4 : t4.natReg = Function.update (Function.update t5.natReg 2 4) 4 (t5.natReg (n + 64 + 4)) :=
    hload_slot 4 t5 (by omega) (by omega) (by rw [ht5]; simp [h0])
  let t3 := execStraight w oracle limit [.nset 2 3, .nplus 3 0 2, .nload 3 3] t4
  have ht3 : t3.natReg = Function.update (Function.update t4.natReg 2 3) 3 (t4.natReg (n + 64 + 3)) :=
    hload_slot 3 t4 (by omega) (by omega) (by rw [ht4, ht5]; simp [h0])
  let t2 := execStraight w oracle limit [.nset 2 2, .nplus 2 0 2, .nload 2 2] t3
  have ht2 : t2.natReg = Function.update (Function.update t3.natReg 2 2) 2 (t3.natReg (n + 64 + 2)) :=
    hload_slot 2 t3 (by omega) (by omega) (by rw [ht3, ht4, ht5]; simp [h0])
  let t1 := execStraight w oracle limit [.nplus 1 0 1, .nload 1 1] t2
  have ht1 : t1.natReg = Function.update t2.natReg 1 (t2.natReg (n + 64 + 1)) := by
    have ht2_0 : t2.natReg 0 = n + 64 := by rw [ht2, ht3, ht4, ht5]; simp [h0]
    have ht2_1 : t2.natReg 1 = 1 := by rw [ht2, ht3, ht4, ht5]; simp [h1]
    have hmem1 : n + 64 + 1 ≠ 1 := by omega
    funext x
    simp only [t1, execStraight, advance, ht2_0, ht2_1]
    by_cases hx1 : x = 1
    · subst hx1; simp [Function.update_self]
    · rw [Function.update_of_ne hx1, Function.update_of_ne hx1, Function.update_of_ne hx1]
  have hs3_eq : s3 = execStraight w oracle limit [.nload 0 0] t1 := rfl
  have ht0 : s3.natReg = Function.update t1.natReg 0 (t1.natReg (n + 64)) := by
    have ht1_0 : t1.natReg 0 = n + 64 := by rw [ht1, ht2, ht3, ht4, ht5]; simp [h0]
    rw [hs3_eq]
    simp [execStraight, advance, ht1_0]
  refine ⟨s3, ((hr1.trans hr_loop).trans hr_B).mono ?_, ?_, ?_⟩
  · simp [finalCopyPhaseB, k0]; omega
  · rw [execStraight_pc finalCopyPhaseB hst_B, hs2pc]
    simp [finalCopyProg, Nat.add_assoc]
  · intro i hi
    by_cases h6 : 6 ≤ i
    · rw [ht0, ht1, ht2, ht3, ht4, ht5]
      repeat rw [Function.update_of_ne (by omega)]
      exact hcopied i h6 (by omega)
    · have h05 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases h05 with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [ht0, Function.update_self, ht1, ht2, ht3, ht4, ht5]
        repeat rw [Function.update_of_ne (by omega)]
        simpa using hout 0 (by omega)
      · rw [ht0, Function.update_of_ne (by decide), ht1, Function.update_self, ht2, ht3, ht4, ht5]
        repeat rw [Function.update_of_ne (by omega)]
        exact hout 1 (by omega)
      · rw [ht0, Function.update_of_ne (by decide), ht1, Function.update_of_ne (by decide),
          ht2, Function.update_self, ht3, ht4, ht5]
        repeat rw [Function.update_of_ne (by omega)]
        exact hout 2 (by omega)
      · rw [ht0, Function.update_of_ne (by decide), ht1, Function.update_of_ne (by decide),
          ht2, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht3, Function.update_self, ht4, ht5]
        repeat rw [Function.update_of_ne (by omega)]
        exact hout 3 (by omega)
      · rw [ht0, Function.update_of_ne (by decide), ht1, Function.update_of_ne (by decide),
          ht2, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht3, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht4, Function.update_self, ht5]
        repeat rw [Function.update_of_ne (by omega)]
        exact hout 4 (by omega)
      · rw [ht0, Function.update_of_ne (by decide), ht1, Function.update_of_ne (by decide),
          ht2, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht3, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht4, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          ht5, Function.update_self]
        exact hout 5 (by omega)

end OMA.P_mo_515627_R1_H3

/- Compiler -/

namespace OMA.RegisterCode
open OMA.S_mo_515627 OMA.P_mo_515627_R1_H3

abbrev Code := List Instruction
abbrev chain := OMA.P_mo_515627_R1_H3.seq

structure Context where
  input : ℕ → ℕ → ℝ
  oracle : EdgeOracle
  cap : ℕ

structure Memory where
  nat : ℕ → ℕ
  real : ℕ → ℝ
  mat : ℕ × ℕ → ℝ

def cell (i : ℕ) := 64 + i

def view (s : Registers) : Memory :=
  ⟨fun i => s.natReg (cell i), fun i => s.realReg (cell i), s.query⟩

def Memory.put (s : Memory) (i x : ℕ) : Memory :=
  { s with nat := Function.update s.nat i x }

def Memory.putR (s : Memory) (i : ℕ) (x : ℝ) : Memory :=
  { s with real := Function.update s.real i x }

def Memory.entry (s : Memory) (i j : ℕ) (x : ℝ) : Memory :=
  { s with mat := Function.update s.mat (i,j) x }

def Memory.answer (s : Memory) (i j : ℕ) (x : ℕ × ℕ) : Memory :=
  (s.put i x.1).put j x.2

@[simp] lemma view_pc (s : Registers) (p : ℕ) : view {s with pc := p} = view s := rfl

lemma view_update {α : Type} (a : ℕ → α) (i : ℕ) (v : α) :
    (fun j => Function.update a (cell i) v (cell j)) =
    Function.update (fun j => a (cell j)) i v := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · have hd : cell j ≠ cell i := by unfold cell; omega
    simp [h, hd]

lemma view_scratch {α : Type} (a : ℕ → α) {i : ℕ} (hi : i < 64) (v : α) :
    (fun j => Function.update a i v (cell j)) = fun j => a (cell j) := by
  funext j
  exact Function.update_of_ne (show cell j ≠ i by unfold cell; omega) _ _

/-- An instruction block with a local time bound. The machine's scratch
    registers may have arbitrary values upon entry and exit. -/
def Runs (e : Context) (b : Code) (s t : Memory) (fuel : ℕ) : Prop :=
  ∀ {prog off} (r : Registers), Contains prog off b → r.pc = off → view r = s →
    ∃ r', Reaches prog e.input e.oracle e.cap r fuel r' ∧
      r'.pc = off + b.length ∧ view r' = t

variable {e : Context} {s t u : Memory} {a b : Code} {k l : ℕ}

lemma Runs.weaken (h : Runs e a s t k) (hkl : k ≤ l) : Runs e a s t l := by
  intro prog off r hc hp hs
  obtain ⟨r', hr, hp', ht⟩ := h r hc hp hs
  exact ⟨r', hr.mono hkl, hp', ht⟩

lemma Runs.thenDo (h : Runs e a s t k) (g : Runs e b t u l) :
    Runs e (chain a b) s u (k + l) := by
  intro prog off r hc hp hs
  obtain ⟨r', hr, hp', ht⟩ := h r hc.seq_left hp hs
  obtain ⟨r'', hr', hp'', hu⟩ := g r' hc.seq_right hp' ht
  refine ⟨r'', hr.trans hr', ?_, hu⟩
  rw [hp'', Nat.add_assoc, chain, seq_length]

lemma Runs.skip : Runs e [] s s 0 := by
  intro prog off r hc hp hs
  exact ⟨r, Reaches.refl, hp, hs⟩

lemma Runs.direct (hs : ∀ c ∈ a, isStraightInstr c = true)
    (he : ∀ r, view r = s → view (execStraight e.input e.oracle e.cap a r) = t) :
    Runs e a s t a.length := by
  intro prog off r hc hp h
  exact ⟨_, reaches_straight _ _ hc hs hp, by rw [execStraight_pc _ hs, hp], he r h⟩

def branch (i j : ℕ) (a b : Code) := ifLeN (cell i) (cell j) a b

lemma Runs.branchLeft {i j : ℕ} (h : Runs e a s t k) (b : Code) (hcnd : s.nat i ≤ s.nat j) :
    Runs e (branch i j a b) s t (k + 2) := by
  intro prog off r hc hp hs
  obtain ⟨r', hr, hp', ht⟩ := h { r with pc := off + 1 } hc.ifLeN_then rfl hs
  rw [← hs] at hcnd
  exact ⟨_, reaches_ifLeN_true hc hp hcnd hr hp', rfl, ht⟩

lemma Runs.branchRight {i j : ℕ} (h : Runs e b s t k) (a : Code) (hcnd : ¬ s.nat i ≤ s.nat j) :
    Runs e (branch i j a b) s t (k + 2) := by
  intro prog off r hc hp hs
  obtain ⟨r', hr, hp', ht⟩ :=
    h { r with pc := off + (a.length + 2) } hc.ifLeN_else rfl hs
  rw [← hs] at hcnd
  refine ⟨_, (reaches_ifLeN_false hc hp hcnd hr).mono (by omega), ?_, ht⟩
  rw [hp', branch, ifLeN_length]
  omega

lemma Runs.branchBoth {i j : ℕ}
    (left : s.nat i ≤ s.nat j → Runs e a s t k)
    (right : ¬ s.nat i ≤ s.nat j → Runs e b s t k) :
    Runs e (branch i j a b) s t (k + 2) := by
  by_cases h : s.nat i ≤ s.nat j
  · exact Runs.branchLeft (left h) b h
  · exact Runs.branchRight (right h) a h

def loop (i j : ℕ) (body : Code) := whileLeN (cell i) (cell j) body

/-- The loop invariant is indexed by a count of remaining iterations. -/
lemma Runs.loopInv {i j n : ℕ} (I : ℕ → Memory → Prop) (hinit : I n s)
    (hexit : ∀ m, I 0 m → ¬ m.nat i ≤ m.nat j)
    (hstep : ∀ k m, I (k+1) m → m.nat i ≤ m.nat j ∧
      ∃ m', Runs e a m m' l ∧ I k m') :
    ∃ t, Runs e (loop i j a) s t (n * (l + 2) + 1) ∧ I 0 t := by
  induction n generalizing s with
  | zero =>
    refine ⟨s, ?_, hinit⟩
    intro prog off r hc hp hs
    have hn := hexit s hinit
    rw [← hs] at hn
    have hno : ¬ r.natReg (cell i) ≤ r.natReg (cell j) := hn
    have h : Reaches prog e.input e.oracle e.cap r 1
        {r with pc := off + (loop i j a).length} := by
      have hr := Reaches.step (w := e.input) (oracle := e.oracle) (limit := e.cap)
        (s := r) (by rw [hp]; exact hc.whileLeN_head)
      simpa [advance, hno, loop, Nat.add_comm] using hr
    exact ⟨_, h.mono (by simp), rfl, hs⟩
  | succ n ih =>
    obtain ⟨hcond, m, hb, hm⟩ := hstep n s hinit
    obtain ⟨t, ht, hi⟩ := ih hm
    refine ⟨t, ?_, hi⟩
    intro prog off r hc hp hs
    obtain ⟨r', hr, hp', hv⟩ := hb {r with pc := off+1} hc.whileLeN_body rfl hs
    obtain ⟨r'', hr', hp'', hv'⟩ := ht {r' with pc := off} hc rfl hv
    rw [← hs] at hcond
    have hy : r.natReg (cell i) ≤ r.natReg (cell j) := hcond
    have h₀ : Reaches prog e.input e.oracle e.cap r 1 {r with pc := off+1} := by
      have hr₀ := Reaches.step (w := e.input) (oracle := e.oracle) (limit := e.cap)
        (s := r) (by rw [hp]; exact hc.whileLeN_head)
      simpa [advance, hy, Nat.add_comm] using hr₀
    have h₁ : Reaches prog e.input e.oracle e.cap r' 1 {r' with pc := off} := by
      have hr₁ := Reaches.step (w := e.input) (oracle := e.oracle) (limit := e.cap)
        (s := r') (by rw [hp']; exact hc.whileLeN_back)
      simpa [advance] using hr₁
    refine ⟨_, (((h₀.trans hr).trans h₁).trans hr').mono ?_, hp'', hv'⟩
    rw [Nat.succ_mul]
    omega

end OMA.RegisterCode

namespace OMA.RegisterCode
open OMA.S_mo_515627 OMA.P_mo_515627_R1_H3

variable {e : Context} {s t u : Memory} {a b : Code} {k l : ℕ}

def assign (i x : ℕ) : Code := [.nset (cell i) x]
def add (i j k : ℕ) : Code := [.nplus (cell i) (cell j) (cell k)]
def sub (i j k : ℕ) : Code := [.nminus (cell i) (cell j) (cell k)]
def constR (i : ℕ) (x : ℤ) : Code := [.rconst (cell i) x]
def plusR (i j k : ℕ) : Code := [.rplus (cell i) (cell j) (cell k)]
def minusR (i j k : ℕ) : Code := [.rminus (cell i) (cell j) (cell k)]
def timesR (i j k : ℕ) : Code := [.rtimes (cell i) (cell j) (cell k)]
def divR (i j k : ℕ) : Code := [.rdiv (cell i) (cell j) (cell k)]
def weight (i j k : ℕ) : Code := [.readWeight (cell i) (cell j) (cell k)]
def write (i j k : ℕ) : Code := [.queryEntry (cell i) (cell j) (cell k)]
def ask (n i j : ℕ) : Code := [.ask (cell n) (cell i) (cell j)]
def incr (i : ℕ) : Code := [.nset 0 1, .nplus (cell i) (cell i) 0]

lemma Runs.assign (i x : ℕ) : Runs e (assign i x) s (s.put i x) 1 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.assign] at hc; subst c; rfl
  · intro r hr; subst s; simp [RegisterCode.assign, execStraight, advance, view, Memory.put, view_update]

lemma Runs.add (i j k : ℕ) :
    Runs e (add i j k) s (s.put i (s.nat j + s.nat k)) 1 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.add] at hc; subst c; rfl
  · intro r hr; subst s; simp [RegisterCode.add, execStraight, advance, view, Memory.put, view_update]

lemma Runs.sub (i j k : ℕ) :
    Runs e (sub i j k) s (s.put i (s.nat j - s.nat k)) 1 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.sub] at hc; subst c; rfl
  · intro r hr; subst s; simp [RegisterCode.sub, execStraight, advance, view, Memory.put, view_update]

lemma Runs.constR (i : ℕ) (x : ℤ) :
    Runs e (constR i x) s (s.putR i x) 1 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.constR] at hc; subst c; rfl
  · intro r hr; subst s; simp [RegisterCode.constR, execStraight, advance, view, Memory.putR, view_update]

lemma Runs.plusR (i j k : ℕ) :
    Runs e (plusR i j k) s (s.putR i (s.real j + s.real k)) 1 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.plusR] at hc; subst c; rfl
  · intro r hr; subst s; simp [RegisterCode.plusR, execStraight, advance, view, Memory.putR, view_update]

lemma Runs.minusR (i j k : ℕ) :
    Runs e (minusR i j k) s (s.putR i (s.real j - s.real k)) 1 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.minusR] at hc; subst c; rfl
  · intro r hr; subst s; simp [RegisterCode.minusR, execStraight, advance, view, Memory.putR, view_update]

lemma Runs.timesR (i j k : ℕ) :
    Runs e (timesR i j k) s (s.putR i (s.real j * s.real k)) 1 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.timesR] at hc; subst c; rfl
  · intro r hr; subst s; simp [RegisterCode.timesR, execStraight, advance, view, Memory.putR, view_update]

lemma Runs.divR (i j k : ℕ) :
    Runs e (divR i j k) s (s.putR i (s.real j / s.real k)) 1 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.divR] at hc; subst c; rfl
  · intro r hr; subst s; simp [RegisterCode.divR, execStraight, advance, view, Memory.putR, view_update]

lemma Runs.weight (i j k : ℕ) :
    Runs e (weight i j k) s (s.putR i (undirected e.input (s.nat j) (s.nat k))) 1 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.weight] at hc; subst c; rfl
  · intro r hr; subst s; simp [RegisterCode.weight, execStraight, advance, view, Memory.putR, view_update]

lemma Runs.write (i j k : ℕ) :
    Runs e (write i j k) s (s.entry (s.nat i) (s.nat j) (s.real k)) 1 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.write] at hc; subst c; rfl
  · intro r hr; subst s; rfl

lemma Runs.ask (n i j : ℕ) (h : s.nat n ≤ e.cap) :
    Runs e (ask n i j) s
      (s.answer i j (e.oracle (s.nat n) (fun x y => s.mat (x,y)))) 1 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.ask] at hc; subst c; rfl
  · intro r hr; subst s
    change r.natReg (cell n) ≤ e.cap at h
    simp [RegisterCode.ask, execStraight, advance, view, Memory.answer, Memory.put,
      view_update, min_eq_right h]

@[simp] lemma cell_ne_zero (i : ℕ) : cell i ≠ 0 := by unfold cell; omega

lemma Runs.incr (i : ℕ) : Runs e (incr i) s (s.put i (s.nat i + 1)) 2 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.incr] at hc; rcases hc with rfl | rfl <;> rfl
  · intro r hr; subst s
    simp [RegisterCode.incr, execStraight, advance, view, Memory.put, view_update]

def load (i j : ℕ) : Code :=
  [.nset 0 64, .nplus 0 0 (cell j), .nload (cell i) 0]

def store (i j : ℕ) : Code :=
  [.nset 0 64, .nplus 0 0 (cell i), .nstore 0 (cell j)]

lemma Runs.load (i j : ℕ) :
    Runs e (load i j) s (s.put i (s.nat (s.nat j))) 3 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.load] at hc; rcases hc with rfl | rfl | rfl <;> rfl
  · intro r hr; subst s
    have h : ∀ n, 64 + n = cell n := fun n => rfl
    simp [RegisterCode.load, execStraight, advance, view, Memory.put, view_update, h]

lemma Runs.store (i j : ℕ) :
    Runs e (store i j) s (s.put (s.nat i) (s.nat j)) 3 := by
  apply Runs.direct
  · intro c hc; simp [RegisterCode.store] at hc; rcases hc with rfl | rfl | rfl <;> rfl
  · intro r hr; subst s
    have h : ∀ n, 64 + n = cell n := fun n => rfl
    simp [RegisterCode.store, execStraight, advance, view, Memory.put, view_update, h]

def scan (i top : ℕ) (body : Code) :=
  chain (assign i 0) (loop i top (chain body (incr i)))

def scanBound (n step : ℕ) := 1 + (n * (step + 2 + 2) + 1)

/-- Scan indices from zero through the inclusive upper register.
    The invariant need not know anything about low scratch registers or the PC. -/
lemma Runs.scanInv {i top n : ℕ} (I : ℕ → Memory → Prop)
    (hi : I 0 (s.put i 0))
    (htest : ∀ k ≤ n, ∀ m, I k m → (m.nat i ≤ m.nat top ↔ k < n))
    (hstep : ∀ k < n, ∀ m, I k m →
      ∃ m', Runs e a m m' l ∧ I (k+1) (m'.put i (m'.nat i + 1))) :
    ∃ t, Runs e (scan i top a) s t (scanBound n l) ∧ I n t := by
  let J := fun r m => r ≤ n ∧ I (n-r) m
  have hinit : J n (s.put i 0) := ⟨le_rfl, by simpa using hi⟩
  have hexit : ∀ m, J 0 m → ¬ m.nat i ≤ m.nat top := by
    rintro m ⟨_, h⟩
    exact fun hh => (lt_irrefl n) ((htest n le_rfl m h).mp hh)
  have hbody : ∀ k m, J (k+1) m → m.nat i ≤ m.nat top ∧
      ∃ m', Runs e (chain a (RegisterCode.incr i)) m m' (l+2) ∧ J k m' := by
    rintro k m ⟨hk, hm⟩
    have hlt : n-(k+1) < n := by omega
    obtain ⟨u, hu, hv⟩ := hstep _ hlt m hm
    refine ⟨(htest _ hlt.le m hm).mpr hlt, _, hu.thenDo (Runs.incr i), by omega, ?_⟩
    rwa [show n-k = n-(k+1)+1 by omega]
  obtain ⟨t, ht, _, hI⟩ := Runs.loopInv J hinit hexit hbody
  exact ⟨t, Runs.thenDo (Runs.assign i 0) ht, hI⟩

end OMA.RegisterCode

namespace OMA.RegisterCode
open OMA.S_mo_515627 OMA.P_mo_515627_R1_H3

def fill (i j top : ℕ) (body : Code) := scan i top (scan j top body)

/-- The body can use any workspace outside P. Every matrix cell in the
    requested square is overwritten, independently of earlier queries. -/
lemma Runs.fillMatrix {e : Context} {a : Code} {s : Memory} {n l i j top : ℕ}
    (hn : 0 < n) (hij : i ≠ j)
    (P : Memory → Prop) (f : ℕ → ℕ → ℝ) (hs : P s)
    (htop : ∀ m, P m → m.nat top = n-1)
    (hrow : ∀ m, P m → ∀ x, P (m.put i x))
    (hcol : ∀ m, P m → ∀ y, P (m.put j y))
    (body : ∀ m, P m → m.nat i < n → m.nat j < n →
      ∃ u, Runs e a m u l ∧ P u ∧ u.nat i = m.nat i ∧ u.nat j = m.nat j ∧
        u.mat = Function.update m.mat (m.nat i,m.nat j) (f (m.nat i) (m.nat j))) :
    ∃ t, Runs e (fill i j top a) s t (scanBound n (scanBound n l)) ∧
      P t ∧ ∀ x < n, ∀ y < n, t.mat (x,y) = f x y := by
  let I := fun x (m : Memory) => P m ∧ m.nat i = x ∧
    ∀ u < x, ∀ v < n, m.mat (u,v) = f u v
  have start : I 0 (s.put i 0) :=
    ⟨hrow s hs _, by simp [Memory.put], fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have test : ∀ x ≤ n, ∀ m, I x m → (m.nat i ≤ m.nat top ↔ x < n) := by
    rintro x hx m ⟨hm, hi, _⟩
    rw [hi, htop m hm]
    omega
  have row : ∀ x < n, ∀ m, I x m →
      ∃ u, Runs e (scan j top a) m u (scanBound n l) ∧ I (x+1) (u.put i (u.nat i + 1)) := by
    rintro x hx m ⟨hm, hi, old⟩
    let J := fun y (r : Memory) => I x r ∧ r.nat j = y ∧
      ∀ v < y, r.mat (x,v) = f x v
    have init : J 0 (m.put j 0) :=
      ⟨⟨hcol m hm _, by simp [Memory.put, hij, hi], old⟩,
        by simp [Memory.put], fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    have test' : ∀ y ≤ n, ∀ r, J y r → (r.nat j ≤ r.nat top ↔ y < n) := by
      rintro y hy r ⟨⟨hr, _, _⟩, hj, _⟩
      rw [hj, htop r hr]
      omega
    have col : ∀ y < n, ∀ r, J y r →
        ∃ u, Runs e a r u l ∧ J (y+1) (u.put j (u.nat j + 1)) := by
      rintro y hy r ⟨⟨hr, hi', hprev⟩, hj, hcurr⟩
      obtain ⟨u, hu, hp, hui, huj, hmat⟩ :=
        body r hr (by omega) (by omega)
      rw [hi', hj] at hmat
      refine ⟨u, hu, ⟨hcol u hp _, by simp [Memory.put, hij, hui, hi'], ?_⟩,
        by simp [Memory.put, huj, hj], ?_⟩
      · intro p hp' q hq
        have hne : (p,q) ≠ (x,y) := fun h => (ne_of_lt hp') (congrArg Prod.fst h)
        change u.mat (p,q) = _
        rw [hmat, Function.update_of_ne hne]
        exact hprev _ hp' _ hq
      · intro v hv
        change u.mat (x,v) = _
        rw [hmat]
        by_cases h : v = y
        · subst v; simp
        · rw [Function.update_of_ne (show (x,v) ≠ (x,y) by simp [h])]
          exact hcurr v (by omega)
    obtain ⟨u, hu, ⟨hp, hui, prev⟩, _, curr⟩ := Runs.scanInv J init test' col
    refine ⟨u, hu, hrow u hp _, by simp [Memory.put, hui], ?_⟩
    intro p hp' q hq
    by_cases h : p = x
    · subst p; exact curr q hq
    · exact prev p (by omega) q hq
  obtain ⟨t, ht, hp, _, hall⟩ := Runs.scanInv I start test row
  exact ⟨t, ht, hp, hall⟩

end OMA.RegisterCode

namespace OMA.RegisterCode
open OMA.S_mo_515627 OMA.P_mo_515627_R1_H3

/-- Record the result of a comparison, choosing the left operand at ties. -/
def compareR (d i j : ℕ) : Code :=
  [.branchR (cell i) (cell j) 1 3, .nset (cell d) 1,
   .branchN 0 0 4 4, .nset (cell d) 0]

lemma Runs.compareR {e : Context} {s : Memory} (d i j : ℕ) :
    Runs e (compareR d i j) s (s.put d (if s.real i ≤ s.real j then 1 else 0)) 3 := by
  intro prog off r hc hp hs
  subst s
  have hget := hc.of_getElem? (i := 0) (c := .branchR (cell i) (cell j) 1 3) rfl
  rw [Nat.add_zero] at hget
  have step₀ := Reaches.step (w := e.input) (oracle := e.oracle) (limit := e.cap)
    (s := r) (by rw [hp]; exact hget)
  by_cases cond : r.realReg (cell i) ≤ r.realReg (cell j)
  · have hs₁ : Reaches prog e.input e.oracle e.cap r 1 {r with pc := off+1} := by
      simpa [advance, shiftInstr, cond, Nat.add_comm] using step₀
    have h₁ := hc.of_getElem? (i := 1) (c := .nset (cell d) 1) rfl
    have hs₂ := Reaches.step (w := e.input) (oracle := e.oracle) (limit := e.cap)
      (s := {r with pc := off+1}) h₁
    have h₂ := hc.of_getElem? (i := 2) (c := .branchN 0 0 4 4) rfl
    have hs₃ := Reaches.step (w := e.input) (oracle := e.oracle) (limit := e.cap)
      (s := advance (shiftInstr off (.nset (cell d) 1)) {r with pc := off+1}
        e.input e.oracle e.cap) h₂
    refine ⟨_, (hs₁.trans hs₂).trans hs₃, ?_, ?_⟩
    · simp [shiftInstr, advance, RegisterCode.compareR, Nat.add_comm]
    · simp [shiftInstr, advance, view, Memory.put, cond, view_update]
  · have hs₁ : Reaches prog e.input e.oracle e.cap r 1 {r with pc := off+3} := by
      simpa [advance, shiftInstr, cond, Nat.add_comm] using step₀
    have h₁ := hc.of_getElem? (i := 3) (c := .nset (cell d) 0) rfl
    have hs₂ := Reaches.step (w := e.input) (oracle := e.oracle) (limit := e.cap)
      (s := {r with pc := off+3}) h₁
    refine ⟨_, (hs₁.trans hs₂).mono (by decide), rfl, ?_⟩
    simp [shiftInstr, advance, view, Memory.put, cond, view_update]

end OMA.RegisterCode

namespace OMA.RegisterCode
open OMA.S_mo_515627 OMA.P_mo_515627_R1_H3

def initial (n : ℕ) : Memory :=
  ⟨Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩

def rawInitial (n : ℕ) : Registers :=
  ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩

def output (n : ℕ) (s : Memory) := (List.range n).map (fun i => s.nat (n+i))

def startup : Code := [.nplus (cell 0) 0 1]
def restore : Code := [.nset 0 64, .nload 0 0] ++ initConstProg
def compile (a : Code) := chain startup (chain a (chain restore finalCopyProg))

lemma startup_spec {e : Context} {prog : Code} {n : ℕ}
    (hc : Contains prog 0 startup) :
    ∃ r, Reaches prog e.input e.oracle e.cap (rawInitial n) 1 r ∧
      r.pc = 0 + startup.length ∧ view r = initial n := by
  have hs : ∀ c ∈ startup, isStraightInstr c = true := by
    intro c h; simp [startup] at h; subst c; rfl
  refine ⟨_, reaches_straight startup (rawInitial n) hc hs rfl, rfl, ?_⟩
  simp [view, startup, execStraight, advance, rawInitial, initial, view_update]

lemma restore_spec {e : Context} {prog : Code} {off n : ℕ} {r : Registers}
    (hc : Contains prog off restore) (hp : r.pc = off) (hn : r.natReg 64 = n) :
    ∃ u, Reaches prog e.input e.oracle e.cap r 13 u ∧
      u.pc = off + restore.length ∧ BaseEnv n u ∧
      ∀ i, u.natReg (cell i) = r.natReg (cell i) := by
  have hs : ∀ c ∈ restore, isStraightInstr c = true := by
    intro c h; simp [restore, initConstProg] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨_, reaches_straight restore r hc hs hp, by rw [execStraight_pc restore hs, hp], ?_, ?_⟩
  · constructor <;> (simp [restore, initConstProg, execStraight, advance, Function.update, hn]; try omega)
  · intro i
    have h : ∀ j < 64, cell i ≠ j := by unfold cell; omega
    simp [restore, initConstProg, execStraight, advance, Function.update_of_ne (h 1 (by decide)),
      Function.update_of_ne (h 2 (by decide)), Function.update_of_ne (h 3 (by decide)),
      Function.update_of_ne (h 4 (by decide)), Function.update_of_ne (h 5 (by decide)),
      Function.update_of_ne (h 6 (by decide)), Function.update_of_ne (h 19 (by decide)),
      N_N, N_ONE, N_ZERO, N_TWO, N_THREE, N_OUT_BASE, N_ACT_BASE, N_TMP1]

theorem Runs.finish {e : Context} {a : Code} {n fuel : ℕ} {t : Memory}
    (h : Runs e a (initial n) t fuel) (hn : 3 ≤ n) (hz : t.nat 0 = n)
    (hb : fuel + 7*n + 39 ≤ e.cap) :
    let done := run (compile a) e.input e.oracle e.cap e.cap (rawInitial n)
    (compile a)[done.pc]? = none ∧ (List.range n).map done.natReg = output n t := by
  let hc := Contains.self (compile a)
  obtain ⟨r₁, h₁, hpc₁, hv₁⟩ := startup_spec (n := n) (e := e) hc.seq_left
  obtain ⟨r₂, h₂, hpc₂, hv₂⟩ := h r₁ hc.seq_right.seq_left hpc₁ hv₁
  have hr₂ : r₂.natReg 64 = n := by
    change (view r₂).nat 0 = n
    rw [hv₂, hz]
  obtain ⟨r₃, h₃, hpc₃, he₃, hkeep⟩ :=
    restore_spec (e := e) hc.seq_right.seq_right.seq_left hpc₂ hr₂
  obtain ⟨r₄, h₄, hpc₄, hcopy⟩ := spec_finalCopy (w := e.input) (oracle := e.oracle)
    (limit := e.cap) hc.seq_right.seq_right.seq_right hn r₃ hpc₃ he₃
  have hhalt : (compile a)[r₄.pc]? = none := by
    apply List.getElem?_eq_none
    rw [hpc₄]
    simp only [compile, chain, seq_length]
    omega
  have run_eq := (((h₁.trans h₂).trans h₃).trans h₄).to_cap (by omega) hhalt
  dsimp only
  rw [run_eq]
  refine ⟨hhalt, ?_⟩
  unfold output
  apply List.map_congr_left
  intro i hi
  rw [hcopy i (List.mem_range.mp hi), show n + 64 + i = cell (n+i) by unfold cell; omega,
    hkeep, ← hv₂]
  rfl

def context (n k : ℕ) (w : ℕ → ℕ → ℝ) (o : EdgeOracle) : Context :=
  ⟨fun i j => if i < n ∧ j < n then w i j else 0, o, (n+1)^k⟩

theorem recovery_of_runs {spec : EdgeOracle → Prop}
    {goal : ℕ → (ℕ → ℕ → ℝ) → List ℕ → Prop} (a : Code) (k : ℕ)
    (main : ∀ o, spec o → ∀ n, 3 ≤ n → ∀ w, ∃ t fuel,
      Runs (context n k w o) a (initial n) t fuel ∧ t.nat 0 = n ∧
      fuel + 7*n + 39 ≤ (n+1)^k ∧ goal n (undirected w) (output n t)) :
    recovery spec goal := by
  refine ⟨compile a, k, ?_⟩
  intro o ho n hn w
  obtain ⟨t, fuel, h, hz, hb, hg⟩ := main o ho n hn w
  obtain ⟨halt, eq⟩ := h.finish hn hz hb
  exact ⟨halt, eq.symm ▸ hg⟩

end OMA.RegisterCode

/- Arrays -/

namespace OMA.RegisterCode

open OMA.TriSearch

def Stored (s : Memory) (base : ℕ) (P : List ℕ) : Prop :=
  ∀ i (hi : i < P.length), s.nat (base+i) = P[i]

structure Stable (s t : Memory) (base n : ℕ) : Prop where
  real : t.real = s.real
  mat : t.mat = s.mat
  eq : ∀ i, (i < 50 ∨ 60 ≤ i) → (i < base ∨ base + n ≤ i) → t.nat i = s.nat i

variable {e : Context} {s t : Memory} {base n b j : ℕ} {P : List ℕ}

lemma Stable.low (h : Stable s t base n) (hb : 60 ≤ base) (hj : j < 50) :
    t.nat j = s.nat j := h.eq j (.inl hj) (.inl (by omega))

lemma Stable.keep (h : Stable s t base n) (hs : Stored s b P) (hb : 60 ≤ b)
    (hd : b + P.length ≤ base ∨ base + n ≤ b) : Stored t b P := by
  intro i hi
  rw [h.eq _ (.inr (by omega)) (by omega)]
  exact hs i hi

lemma Stored.put (hs : Stored s b P) (hb : 60 ≤ b) (hj : j < 60) (x : ℕ) :
    Stored (s.put j x) b P := by
  intro i hi
  exact (Function.update_of_ne (show b + i ≠ j by omega) _ _).trans (hs i hi)

private def fillArray (dst : ℕ) (gen : Code) : Code :=
  scan 50 2 (chain gen (chain (add 53 dst 50) (store 53 52)))

private lemma fillArray_spec {dst cost : ℕ} {gen : Code}
    (hn : 0 < n) (hlen : P.length = n) (htop : s.nat 2 = n-1)
    (hd : dst < 50) (hdst : s.nat dst = base) (hb : 60 ≤ base)
    (hgen : ∀ m, Stable s m base n → ∀ i (hi : i < P.length), m.nat 50 = i →
      ∃ u, Runs e gen m u cost ∧ u.nat 50 = i ∧ u.nat 52 = P[i] ∧ u.real = m.real ∧ u.mat = m.mat ∧
        ∀ j, j < 50 ∨ 60 ≤ j → u.nat j = m.nat j) :
    ∃ t, Runs e (fillArray dst gen) s t (scanBound n (cost + (1+3))) ∧
      Stable s t base n ∧ Stored t base P := by
  let I := fun k (m : Memory) => Stable s m base n ∧ m.nat 50 = k ∧
    ∀ i < k, ∀ hi : i < P.length, m.nat (base+i) = P[i]
  have init : I 0 (s.put 50 0) := by
    refine ⟨⟨rfl, rfl, fun j hj _ => Function.update_of_ne (show j ≠ 50 by omega) _ _⟩,
      by simp [Memory.put], ?_⟩
    intro i hi; omega
  have test : ∀ k ≤ n, ∀ m, I k m → (m.nat 50 ≤ m.nat 2 ↔ k < n) := by
    rintro k _ m ⟨h, hi, _⟩
    rw [hi, h.low hb (j := 2) (by decide), htop]
    omega
  have step : ∀ k < n, ∀ m, I k m →
      ∃ u, Runs e (chain gen (chain (add 53 dst 50) (store 53 52))) m u (cost+(1+3)) ∧
        I (k+1) (u.put 50 (u.nat 50 + 1)) := by
    rintro k hk m ⟨h, hi, prev⟩
    have hk' : k < P.length := by omega
    obtain ⟨u, hu, hu50, hu52, hr, hm, hkeep⟩ := hgen m h k hk' hi
    have hd' : u.nat dst = base := (hkeep dst (.inl hd)).trans ((h.low hb hd).trans hdst)
    let v := u.put 53 (base+k)
    let w := v.put (base+k) P[k]
    have hv : Runs e (add 53 dst 50) u v 1 := by
      unfold v; rw [← hd', ← hu50]; exact Runs.add _ _ _
    have hw : Runs e (store 53 52) v w 3 := by
      have a : v.nat 53 = base+k := by simp [v, Memory.put]
      have b : v.nat 52 = P[k] := by simp [v, Memory.put, hu52]
      have hstore : Runs e (store 53 52) v (v.put (v.nat 53) (v.nat 52)) 3 := Runs.store 53 52
      rw [a,b] at hstore
      intro prog off r
      exact hstore r
    have same (j : ℕ) (hj : j < 50 ∨ 60 ≤ j) (hne : j ≠ base+k) :
        (w.put 50 (w.nat 50+1)).nat j = m.nat j := by
      simp [w, v, Memory.put, hne, show j ≠ 50 by omega, show j ≠ 53 by omega, hkeep j hj]
    refine ⟨w, hu.thenDo (hv.thenDo hw), ?_, ?_, ?_⟩
    · exact ⟨hr.trans h.real, hm.trans h.mat, fun j hj he =>
        (same j hj (by omega)).trans (h.eq j hj he)⟩
    · simp [w, v, Memory.put, show 50 ≠ base + k by omega, hu50]
    · intro i hik hip
      by_cases hki : i = k
      · subst i; simp [w, Memory.put, show base+k ≠ 50 by omega]
      · rw [same _ (.inr (by omega)) (by omega)]
        exact prev i (by omega) hip
  obtain ⟨t, ht, hs, _, hp⟩ := Runs.scanInv I init test step
  exact ⟨t, ht, hs, fun i hi => hp i (by omega) hi⟩

def copyArray (src dst : ℕ) : Code := fillArray dst (chain (add 51 src 50) (load 52 51))

lemma Runs.copyArray {src dst : ℕ}
    (hn : 0 < n) (hlen : P.length = n) (htop : s.nat 2 = n-1)
    (hs : src < 50) (hd : dst < 50) (hsrc : s.nat src = b) (hdst : s.nat dst = base)
    (hsource : 60 ≤ b) (hb : 60 ≤ base) (hdisj : b + n ≤ base ∨ base + n ≤ b)
    (hp : Stored s b P) :
    ∃ t, Runs e (copyArray src dst) s t (scanBound n 8) ∧ Stable s t base n ∧ Stored t base P := by
  apply fillArray_spec (cost := 4) hn hlen htop hd hdst hb
  intro m h i hi h50
  have hsrc' : m.nat src = b := (h.low hb hs).trans hsrc
  have hval := h.keep hp hsource (by omega) i hi
  refine ⟨_, Runs.thenDo (Runs.add _ _ _) (Runs.load _ _), ?_, ?_, rfl, rfl, ?_⟩
  · simp [Memory.put, h50]
  · simp [Memory.put, h50, hsrc', show b+i ≠ 51 by omega, hval]
  · intro j hj; simp [Memory.put, show j ≠ 51 by omega, show j ≠ 52 by omega]

private def rangeArray (dst : ℕ) : Code := fillArray dst (chain (assign 51 0) (add 52 50 51))

private lemma rangeArray_spec {dst : ℕ}
    (hn : 0 < n) (htop : s.nat 2 = n-1) (hd : dst < 50)
    (hdst : s.nat dst = base) (hb : 60 ≤ base) :
    ∃ t, Runs e (rangeArray dst) s t (scanBound n 6) ∧
      Stable s t base n ∧ Stored t base (List.range n) := by
  apply fillArray_spec (cost := 2) hn List.length_range htop hd hdst hb
  intro m h i hi h50
  refine ⟨_, Runs.thenDo (Runs.assign _ _) (Runs.add _ _ _), ?_, ?_, rfl, rfl, ?_⟩
  · simp [Memory.put, h50]
  · simp [Memory.put, h50]
  · intro j hj; simp [Memory.put, show j ≠ 51 by omega, show j ≠ 52 by omega]

def arrayBase (n : ℕ) := 64 + 2*n

private def setupBases : Code :=
  chain (assign 59 1) (chain (sub 2 1 59) (chain (assign 3 64)
    (chain (add 3 3 1) (chain (add 3 3 1) (chain (add 4 3 1)
      (chain (add 7 4 1) (add 8 7 1)))))))

def initArrays : Code := chain setupBases (chain (rangeArray 3) (rangeArray 4))

def initArraysBound (n : ℕ) := 8 + (scanBound n 6 + scanBound n 6)

def Bases (m : Memory) (n : ℕ) : Prop :=
  m.nat 1 = n ∧ m.nat 2 = n-1 ∧ m.nat 3 = arrayBase n ∧
  m.nat 4 = arrayBase n+n ∧ m.nat 7 = arrayBase n+n+n ∧ m.nat 8 = arrayBase n+n+n+n

private lemma setup_spec (h : s.nat 1 = n) :
    ∃ t, Runs e setupBases s t 8 ∧ Bases t n ∧
      t.real = s.real ∧ t.mat = s.mat ∧ ∀ j < 50, (j = 0 ∨ j = 5 ∨ j = 6 ∨ 9 ≤ j) → t.nat j = s.nat j := by
  refine ⟨_, Runs.thenDo (Runs.assign _ _) (Runs.thenDo (Runs.sub _ _ _)
    (Runs.thenDo (Runs.assign _ _) (Runs.thenDo (Runs.add _ _ _)
      (Runs.thenDo (Runs.add _ _ _) (Runs.thenDo (Runs.add _ _ _)
        (Runs.thenDo (Runs.add _ _ _) (Runs.add _ _ _))))))), ?_, rfl, rfl, ?_⟩
  · simp [Bases, Memory.put, h, arrayBase, two_mul, Nat.add_assoc]
  · intro j hj hj'
    simp [Memory.put, show j ≠ 2 by omega, show j ≠ 3 by omega, show j ≠ 4 by omega,
      show j ≠ 7 by omega, show j ≠ 8 by omega, show j ≠ 59 by omega]

lemma Runs.initArrays (hn : 0 < n) (h : s.nat 1 = n) :
    ∃ t, Runs e initArrays s t (initArraysBound n) ∧ Bases t n ∧
      Stored t (arrayBase n) (List.range n) ∧ Stored t (arrayBase n+n) (List.range n) ∧
      t.real = s.real ∧ t.mat = s.mat ∧ ∀ j < 50, (j = 0 ∨ j = 5 ∨ j = 6 ∨ 9 ≤ j) → t.nat j = s.nat j := by
  obtain ⟨u, hu, ⟨h1,h2,h3,h4,h7,h8⟩, hr, hm, keep⟩ := setup_spec (e := e) h
  have hb : 60 ≤ arrayBase n := by unfold arrayBase; omega
  have hb' : 60 ≤ arrayBase n+n := by omega
  obtain ⟨v, hv, sv, pv⟩ := rangeArray_spec (e := e) hn h2 (by decide) h3 hb
  have h2' := (sv.low hb (j := 2) (by decide)).trans h2
  have h4' := (sv.low hb (j := 4) (by decide)).trans h4
  obtain ⟨t, ht, st, pt⟩ := rangeArray_spec (e := e) hn h2' (by decide) h4' hb'
  have same (j : ℕ) (hj : j < 50) := (st.low hb' hj).trans (sv.low hb hj)
  refine ⟨t, hu.thenDo (hv.thenDo ht), ?_, st.keep pv hb (by simp), pt,
    st.real.trans (sv.real.trans hr), st.mat.trans (sv.mat.trans hm), fun j hj h' => (same j hj).trans (keep j hj h')⟩
  exact ⟨(same 1 (by decide)).trans h1, (same 2 (by decide)).trans h2,
    (same 3 (by decide)).trans h3, (same 4 (by decide)).trans h4,
    (same 7 (by decide)).trans h7, (same 8 (by decide)).trans h8⟩

end OMA.RegisterCode

namespace OMA.RegisterCode

open OMA.TriSearch

def swapArray (ptr : ℕ) : Code :=
  chain (chain (add 50 ptr 5) (chain (assign 51 1) (sub 52 50 51)))
    (chain (load 53 50) (chain (load 54 52) (chain (store 50 54) (store 52 53))))

lemma Runs.swapArray {e : Context} {s : Memory} {ptr base r n : ℕ} {P : List ℕ}
    (hptr : s.nat ptr = base) (hb : 60 ≤ base)
    (h5 : s.nat 5 = r) (hr : 0 < r) (hrn : r+1 ≤ n)
    (hlen : P.length = n) (hs : Stored s base P) :
    ∃ t, Runs e (swapArray ptr) s t 15 ∧ Stable s t base n ∧
      Stored t base (swapLast P (r+1)) := by
  cases r with
  | zero => omega
  | succ j =>
    have hj : j+2 ≤ P.length := by omega
    have hj0 : j < P.length := by omega
    have hj1 : j+1 < P.length := by omega
    let u := ((s.put 50 (base+(j+1))).put 51 1).put 52 (base+j)
    have haddr : Runs e (chain (RegisterCode.add 50 ptr 5) (chain (RegisterCode.assign 51 1) (RegisterCode.sub 52 50 51))) s u 3 := by
      let v := (s.put 50 (base+(j+1))).put 51 1
      have h₂ : Runs e (RegisterCode.sub 52 50 51) v u 1 := by
        have eq : v.nat 50 - v.nat 51 = base+j := by simp [v, Memory.put]
        change Runs e _ _ (v.put 52 (base+j)) 1
        rw [← eq]; exact Runs.sub _ _ _
      have h₀ : Runs e (RegisterCode.add 50 ptr 5) s (s.put 50 (base+(j+1))) 1 := by
        rw [← hptr, ← h5]; exact Runs.add _ _ _
      intro prog off mach
      exact (h₀.thenDo (Runs.thenDo (Runs.assign 51 1) h₂)) mach
    let v := (u.put 53 P[j+1]).put 54 P[j]
    have keep (x : ℕ) (hx : x < 50 ∨ 60 ≤ x) : v.nat x = s.nat x := by
      simp [v, u, Memory.put, show x ≠ 50 by omega, show x ≠ 51 by omega,
        show x ≠ 52 by omega, show x ≠ 53 by omega, show x ≠ 54 by omega]
    have h₁ : Runs e (RegisterCode.load 53 50) u (u.put 53 P[j+1]) 3 := by
      have eq : u.nat (u.nat 50) = P[j+1] := by
        simp [u, Memory.put, show base+(j+1) ≠ 50 by omega, show base+(j+1) ≠ 51 by omega,
          show base+(j+1) ≠ 52 by omega, hs _ hj1]
      rw [← eq]; intro prog off mach; exact Runs.load 53 50 mach
    have h₂ : Runs e (RegisterCode.load 54 52) (u.put 53 P[j+1]) v 3 := by
      let m := u.put 53 P[j+1]
      have eq : m.nat (m.nat 52) = P[j] := by
        simp [m, u, Memory.put, show base+j ≠ 50 by omega, show base+j ≠ 51 by omega,
          show base+j ≠ 52 by omega, show base+j ≠ 53 by omega, hs _ hj0]
      unfold v; rw [← eq]; intro prog off mach; exact Runs.load 54 52 mach
    let w := v.put (base+(j+1)) P[j]
    let t := w.put (base+j) P[j+1]
    have h₃ : Runs e (RegisterCode.store 50 54) v w 3 := by
      have a : v.nat 50 = base+(j+1) := by simp [v, u, Memory.put]
      have b : v.nat 54 = P[j] := by simp [v, Memory.put]
      unfold w; rw [← a, ← b]; intro prog off mach; exact Runs.store 50 54 mach
    have h₄ : Runs e (RegisterCode.store 52 53) w t 3 := by
      have a : w.nat 52 = base+j := by simp [w, v, u, Memory.put, show 52 ≠ base+(j+1) by omega]
      have b : w.nat 53 = P[j+1] := by simp [w, v, Memory.put, show 53 ≠ base+(j+1) by omega]
      unfold t; rw [← a, ← b]; intro prog off mach; exact Runs.store 52 53 mach
    refine ⟨t, haddr.thenDo (h₁.thenDo (h₂.thenDo (h₃.thenDo h₄))), ⟨rfl, rfl, ?_⟩, ?_⟩
    · intro x hx ho
      simp [t, w, Memory.put, show x ≠ base+j by omega, show x ≠ base+(j+1) by omega, keep x hx]
    · intro i hi
      change i < (swapLast P (j+2)).length at hi
      have hlen' := (swap_perm hj).length_eq
      have hip : i < P.length := by omega
      have hget := (List.getElem?_eq_getElem hi).symm.trans (swap_get hj)
      by_cases hi0 : i = j
      · subst i
        rw [if_pos rfl, List.getElem?_eq_getElem hj1] at hget
        simp [t, Memory.put, Option.some.inj hget]
      rw [if_neg hi0] at hget
      by_cases hi1 : i = j+1
      · subst i
        rw [if_pos rfl, List.getElem?_eq_getElem hj0] at hget
        simp [t, w, Memory.put, Option.some.inj hget]
      rw [if_neg hi1, List.getElem?_eq_getElem hip] at hget
      simp [t, w, Memory.put, hi0, hi1, Option.some.inj hget, keep (base+i) (.inr (by omega)), hs i hip]

end OMA.RegisterCode

/- Positions -/

namespace OMA.RegisterCode
open OMA.TriSearch

def ifSame (a b : ℕ) (c d : Code) := branch a b (branch b a c d) d

lemma runs_ifSame {e : Context} {s t : Memory} {a b k : ℕ} {c d : Code}
    (yes : s.nat a = s.nat b → Runs e c s t k)
    (no : s.nat a ≠ s.nat b → Runs e d s t k) :
    Runs e (ifSame a b c d) s t (k+2+2) := by
  apply Runs.branchBoth
  · intro h
    apply Runs.branchBoth
    · intro h'; exact yes (by omega)
    · intro h'; exact no (by omega)
  · intro h
    exact Runs.weaken (no (by omega)) (by omega)

def searchStep (p x d : ℕ) :=
  chain (add 27 p 26) (chain (load 27 27) (ifSame 27 x (add d 26 28) []))

def locate (p x d : ℕ) := chain (assign 28 0) (scan 26 2 (searchStep p x d))

def locTime (n : ℕ) := 1 + scanBound n 9

variable {s : Memory} {e : Context} {P : List ℕ} {n p x d i : ℕ}

lemma locate_run (hn : 0 < n) (hP : P.Perm (List.range n))
    (hptr : 60 ≤ s.nat p) (hmem : Stored s (s.nat p) P)
    (htop : s.nat 2 = n - 1) (hp : p < 20) (hx : x < 23)
    (hd : 23 ≤ d ∧ d < 26) (hi : i < P.length) (hval : P[i] = s.nat x) :
    ∃ t, Runs e (locate p x d) s t (locTime n) ∧ t.nat d = i ∧
      (∀ a, a ≠ d → (a < 26 ∨ 28 < a) → t.nat a = s.nat a) ∧
      t.real = s.real ∧ t.mat = s.mat := by
  have hlen := hP.length_eq.trans (List.length_range (n := n))
  let Keep := fun (m : Memory) => ∀ a, a ≠ d → (a < 26 ∨ 28 < a) → m.nat a = s.nat a
  let I := fun k (m : Memory) => Keep m ∧ m.real = s.real ∧ m.mat = s.mat ∧
    m.nat 26 = k ∧ m.nat 28 = 0 ∧ (i < k → m.nat d = i)
  have start : I 0 ((s.put 28 0).put 26 0) := by
    refine ⟨?_, rfl, rfl, by simp [Memory.put], by simp [Memory.put], fun h => by omega⟩
    intro a ha hb
    simp [Memory.put, show a ≠ 26 by omega, show a ≠ 28 by omega]
  have test : ∀ k ≤ n, ∀ m, I k m → (m.nat 26 ≤ m.nat 2 ↔ k < n) := by
    rintro k _ m ⟨keep,_,_,h,_,_⟩
    rw [h, keep 2 (by omega) (by decide), htop]
    omega
  have step : ∀ k < n, ∀ m, I k m → ∃ t, Runs e (searchStep p x d) m t 9 ∧
      I (k+1) (t.put 26 (t.nat 26+1)) := by
    rintro k hk m ⟨keep,hr,hq,hm,hz,prev⟩
    have hk' : k < P.length := by omega
    let u := m.put 27 (m.nat p + m.nat 26)
    let v := u.put 27 (u.nat (u.nat 27))
    have haddr : u.nat 27 = s.nat p+k := by
      simp [u, Memory.put, keep p (by omega) (by omega), hm]
    have hv : v.nat 27 = P[k] := by
      simp only [v, Memory.put, Function.update_self, haddr]
      have hbig : 60 ≤ s.nat p+k := by omega
      simp [u, Memory.put, show s.nat p+k ≠ 27 by omega, keep (s.nat p+k) (by omega) (by omega), hmem k hk']
    have hread : ∀ a, a ≠ 27 → v.nat a = m.nat a := by
      intro a ha; simp [v, u, Memory.put, ha]
    have hiff : v.nat 27 = v.nat x ↔ i = k := by
      rw [hv, hread x (by omega), keep x (by omega) (by omega), ← hval]
      constructor
      · intro h
        apply (List.getElem?_inj hi (hP.symm.nodup List.nodup_range)).mp
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk', h]
      · rintro rfl; rfl
    have hv26 : v.nat 26 = k := (hread 26 (by decide)).trans hm
    have hv28 : v.nat 28 = 0 := (hread 28 (by decide)).trans hz
    let t := if i = k then v.put d (v.nat 26 + v.nat 28) else v
    have ht : Runs e (ifSame 27 x (add d 26 28) []) v t 5 := by
      apply runs_ifSame (k := 1)
      · intro h; simp only [t, if_pos (hiff.mp h)]; exact Runs.add _ _ _
      · intro h; simp only [t, if_neg (mt hiff.mpr h)]; exact Runs.weaken Runs.skip (by decide)
    have hfree : ∀ a, a ≠ d → a ≠ 27 → t.nat a = m.nat a := by
      intro a ha hb
      unfold t
      split <;> simp [Memory.put, ha, hread a hb]
    have ht26 := (hfree 26 (by omega) (by decide)).trans hm
    refine ⟨t, Runs.thenDo (Runs.add _ _ _) (Runs.thenDo (Runs.load _ _) ht), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha hb
      simp [Memory.put, show a ≠ 26 by omega, hfree a ha (by omega), keep a ha hb]
    · change t.real = s.real
      unfold t; split <;> exact hr
    · change t.mat = s.mat
      unfold t; split <;> exact hq
    · simp [Memory.put, ht26]
    · simp [Memory.put, hfree 28 (by omega) (by decide), hz]
    · intro h
      simp only [Memory.put, Function.update_of_ne (show d ≠ 26 by omega)]
      unfold t
      split
      · simp [Memory.put, hv26, hv28]; omega
      · exact (hread d (by omega)).trans (prev (by omega))
  obtain ⟨t, ht, keep, hr, hq, _, _, find⟩ := Runs.scanInv I start test step
  exact ⟨t, Runs.thenDo (Runs.assign 28 0) ht, find (by omega), keep, hr, hq⟩

end OMA.RegisterCode

/- Weight -/

namespace OMA.RegisterCode
open OMA.S_mo_515627 OMA.TriSearch OMA.P_mo_515627_R1_H3

private def readShifted : Code :=
  [.nset 0 1, .nminus 1 (cell 20) 0, .nminus 2 (cell 21) 0,
   .readWeight (cell 6) 1 2]

private lemma shifted_spec {e : Context} {s : Memory} :
    Runs e readShifted s
      (s.putR 6 (undirected e.input (s.nat 20 - 1) (s.nat 21 - 1))) 4 := by
  apply Runs.direct
  · intro c hc
    simp [readShifted] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> rfl
  · intro r hr
    subst s
    have h1 : ∀ i, cell i ≠ 1 := by intro i; unfold cell; omega
    have h2 : ∀ i, cell i ≠ 2 := by intro i; unfold cell; omega
    simp [readShifted, execStraight, advance, view, Memory.putR, view_update, h1, h2]

def readEdge (padded : Bool) : Code :=
  chain (assign 38 0)
    (if padded then branch 20 38 (constR 6 0) (branch 21 38 (constR 6 0) readShifted)
     else weight 6 20 21)

lemma Runs.readEdge {e : Context} {s : Memory} (padded : Bool) :
    Runs e (readEdge padded) s ((s.put 38 0).putR 6
      ((if padded then dummy (undirected e.input) else undirected e.input)
        (s.nat 20) (s.nat 21))) 10 := by
  let m := s.put 38 0
  have h20 : m.nat 20 = s.nat 20 := by simp [m, Memory.put]
  have h21 : m.nat 21 = s.nat 21 := by simp [m, Memory.put]
  have h38 : m.nat 38 = 0 := by simp [m, Memory.put]
  have h0 : Runs e (RegisterCode.constR 6 0) m (m.putR 6 0) 1 := by
    have h : Runs e (RegisterCode.constR 6 0) m (m.putR 6 (0 : ℤ)) 1 := Runs.constR _ _
    rw [← show ((0 : ℤ) : ℝ) = 0 by simp]
    intro prog off r hp hc hv
    exact h r hp hc hv
  have start : Runs e (RegisterCode.assign 38 0) s m 1 := Runs.assign _ _
  cases padded with
  | false =>
    have h : Runs e (RegisterCode.weight 6 20 21) m
        (m.putR 6 (undirected e.input (m.nat 20) (m.nat 21))) 1 := Runs.weight _ _ _
    rw [← h20, ← h21]
    intro prog off r hp hc hv
    exact Runs.weaken (l := 10) (Runs.thenDo start h) (by decide) r hp hc hv
  | true =>
    simp only [RegisterCode.readEdge, ↓reduceIte, dummy]
    apply Runs.thenDo (l := 9) start
    apply Runs.branchBoth (k := 7)
    · intro hi
      rw [if_pos (Or.inl (by omega))]
      intro prog off r hp hc hv
      exact Runs.weaken (l := 7) h0 (by decide) r hp hc hv
    intro hi
    apply Runs.branchBoth (k := 5)
    · intro hj
      rw [if_pos (Or.inr (by omega))]
      intro prog off r hp hc hv
      exact Runs.weaken (l := 5) h0 (by decide) r hp hc hv
    intro hj
    rw [if_neg (by omega)]
    have h : Runs e readShifted m
        (m.putR 6 (undirected e.input (m.nat 20 - 1) (m.nat 21 - 1))) 4 := shifted_spec
    rw [← h20, ← h21]
    intro prog off r hp hc hv
    exact Runs.weaken (l := 5) h (by decide) r hp hc hv

end OMA.RegisterCode

namespace OMA.TriSearch
open OMA.S_mo_515627

variable {n : ℕ} {w : ℕ → ℕ → ℝ} {T : List ℕ}

private lemma clip_edge (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
    undirected (clip n w) i j = undirected w i j :=
  if_pos ⟨lt_of_le_of_lt (min_le_left i j) hi, max_lt hi hj⟩

lemma tour_unclip (ht : admissibleTour n (undirected (clip n w)) T) :
    admissibleTour n (undirected w) T := by
  refine ⟨ht.1, ?_⟩
  intro S hs
  have h := ht.2 S hs
  rw [tour_agree clip_edge ht.1, tour_agree clip_edge hs] at h
  exact h

lemma path_unclip (ht : admissiblePath n (undirected (clip n w)) T) :
    admissiblePath n (undirected w) T := by
  have agree : ∀ i < n+1, ∀ j < n+1,
      dummy (undirected (clip n w)) i j = dummy (undirected w) i j := by
    intro i hi j hj
    unfold dummy
    split
    · rfl
    · exact clip_edge _ (by omega) _ (by omega)
  refine ⟨ht.1, ?_⟩
  intro S hs
  have h := ht.2 S hs
  rw [← dummy_cost _ T, ← dummy_cost _ S, tour_agree agree (insert_perm ht.1),
    tour_agree agree (insert_perm hs), dummy_cost, dummy_cost] at h
  exact h

end OMA.TriSearch

/- Billing -/

namespace OMA.RegisterCode
open OMA.TriSearch OMA.S_mo_515627 OMA.Lift

noncomputable def activeW (padded : Bool) (e : Context) :=
  if padded then dummy (undirected e.input) else undirected e.input

def permitted (yes no : Code) : Code :=
  branch 6 23 yes (branch 6 25 (branch 5 24 no yes) (ifSame 24 25 yes no))

def posTest (s : Memory) : Prop :=
  if s.nat 23 < s.nat 6 then
    if s.nat 23 + 1 < s.nat 6 then s.nat 24 = s.nat 23 + 1 else s.nat 24 < s.nat 5
  else True

variable {s t : Memory} {e : Context} {n k r p : ℕ} {P Q R : List ℕ} {B : ℝ}

lemma permitted_run {a b : Code} {l : ℕ} (h : s.nat 25 = s.nat 23 + 1)
    (ha : posTest s → Runs e a s t l) (hb : ¬ posTest s → Runs e b s t l) :
    Runs e (permitted a b) s t (l+4+2+2) := by
  unfold posTest at ha hb
  apply Runs.branchBoth
  · intro h₁
    refine Runs.weaken (l := l+4+2) (ha ?_) (by omega)
    rw [if_neg (by omega)]
    trivial
  · intro h₁
    rw [if_pos (by omega : s.nat 23 < s.nat 6)] at ha hb
    apply Runs.branchBoth
    · intro h₂
      rw [if_neg (by omega : ¬s.nat 23 + 1 < s.nat 6)] at ha hb
      refine Runs.weaken (k := l+2) (l := l+4) ?_ (by omega)
      apply Runs.branchBoth
      · intro h₃; exact hb (by omega)
      · intro h₃; exact ha (by omega)
    · intro h₂
      rw [if_pos (by omega : s.nat 23 + 1 < s.nat 6)] at ha hb
      apply runs_ifSame (k := l)
      · intro h₃; exact ha (by omega)
      · intro h₃; exact hb (by omega)

def payPrice (padded : Bool) :=
  chain (readEdge padded) (chain (plusR 6 6 0) (divR 2 6 1))

def charge (padded : Bool) := permitted (payPrice padded) (constR 2 150)

def SameAfter (s t : Memory) : Prop :=
  (∀ j, j < 20 ∨ 45 < j → t.nat j = s.nat j) ∧
  (∀ j, j < 2 ∨ 10 ≤ j → t.real j = s.real j) ∧ t.mat = s.mat

lemma charge_run (padded : Bool) (hB : s.real 0 = B) (hD : s.real 1 = 4*n*B)
    (h : s.nat 25 = s.nat 23 + 1) (ha : Allowed P k r (s.nat 20) (s.nat 21) ↔ posTest s) :
    ∃ t, Runs e (charge padded) s t 20 ∧
      t.real 2 = price n k r B (activeW padded e) P (s.nat 20) (s.nat 21) ∧ SameAfter s t := by
  by_cases hh : posTest s
  · let w := activeW padded e (s.nat 20) (s.nat 21)
    let u := (s.put 38 0).putR 6 w
    let v := u.putR 6 (u.real 6 + u.real 0)
    let t := v.putR 2 (v.real 6 / v.real 1)
    have hpay : Runs e (payPrice padded) s t 12 :=
      Runs.thenDo (Runs.readEdge _) (Runs.thenDo (Runs.plusR _ _ _) (Runs.divR _ _ _))
    refine ⟨t, permitted_run (l := 12) h (fun _ => hpay) (fun hn => (hn hh).elim), ?_, ?_, ?_, rfl⟩
    · rw [price_allow (ha.mpr hh)]
      simp [t, v, u, w, Memory.putR, Memory.put, hB, hD]
    · intro j hj; simp [t,v,u,Memory.putR,Memory.put,show j ≠ 38 by omega]
    · intro j hj; simp [t,v,u,Memory.putR,Memory.put,show j ≠ 2 by omega,show j ≠ 6 by omega]
  · have hpay : Runs e (constR 2 150) s (s.putR 2 (150 : ℤ)) 12 :=
      Runs.weaken (Runs.constR _ _) (by decide)
    refine ⟨_, permitted_run (l := 12) h (fun hy => (hh hy).elim) (fun _ => hpay), ?_,
      fun _ _ => rfl, ?_, rfl⟩
    · rw [price_deny (mt ha.mp hh)]
      simp [Memory.putR]
    · intro j hj; simp [Memory.putR,show j ≠ 2 by omega]

def lookupPrice (p : ℕ) (padded : Bool) :=
  chain (locate p 20 23) (chain (locate p 21 24)
    (chain (assign 28 1) (chain (add 25 23 28) (charge padded))))

def lookupTime (n : ℕ) := locTime n + (locTime n + (1+(1+20)))

lemma lookup_run (padded : Bool) (hn : 0 < n) (hP : P.Perm (List.range n))
    (hptr : 60 ≤ s.nat p) (hmem : Stored s (s.nat p) P) (hp : p < 20)
    (htop : s.nat 2 = n-1) (hk : s.nat 6 = k) (hr : s.nat 5 = r)
    (hB : s.real 0 = B) (hD : s.real 1 = 4*n*B)
    (hu : s.nat 20 < n) (hv : s.nat 21 < n) :
    ∃ t, Runs e (lookupPrice p padded) s t (lookupTime n) ∧
      t.real 2 = price n k r B (activeW padded e) P (s.nat 20) (s.nat 21) ∧ SameAfter s t := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (hP.mem_iff.mpr (List.mem_range.mpr hu))
  obtain ⟨j,hj,hf⟩ := List.mem_iff_getElem.mp (hP.mem_iff.mpr (List.mem_range.mpr hv))
  obtain ⟨u,tu,hi',ku,ru,mu⟩ := locate_run (e := e) (x:=20) (d:=23) hn hP hptr hmem
    htop hp (by decide) (by decide) hi he
  have up := ku p (by omega) (by omega)
  have mem : Stored u (u.nat p) P := by
    rw [up]
    intro z hz
    rw [ku (s.nat p+z) (by omega) (by omega)]
    exact hmem z hz
  have top : u.nat 2 = n-1 := (ku 2 (by decide) (by decide)).trans htop
  obtain ⟨v,tv,hj',kv,rv,mv⟩ := locate_run (e := e) (x:=21) (d:=24) hn hP (by omega) mem
    top hp (by decide) (by decide) hj (hf.trans (ku 21 (by decide) (by decide)).symm)
  let z := v.put 28 1
  let a := z.put 25 (z.nat 23 + z.nat 28)
  have ai : a.nat 23 = i := by simp [a,z,Memory.put,kv 23 (by decide) (by decide),hi']
  have aj : a.nat 24 = j := by simp [a,z,Memory.put,hj']
  have asu (l : ℕ) (hl : l < 23 ∨ 45 < l) : a.nat l = s.nat l := by
    simp [a,z,Memory.put,show l ≠ 25 by omega,show l ≠ 28 by omega,kv l (by omega) (by omega),
      ku l (by omega) (by omega)]
  have ar : a.real = s.real := rv.trans ru
  have test : Allowed P k r (a.nat 20) (a.nat 21) ↔ posTest a := by
    unfold posTest
    rw [ai,aj,asu 6 (by decide), asu 5 (by decide), hk,hr,asu 20 (by decide),asu 21 (by decide),←he,←hf]
    exact allowed_pos (hP.symm.nodup List.nodup_range) hi hj
  obtain ⟨t,ht,val,nt,rt,mt⟩ := charge_run (e := e) (B:=B) (n:=n) padded
    (by rw [ar,hB]) (by rw [ar,hD]) (by simp [a,z,Memory.put]) test
  refine ⟨t,Runs.thenDo tu (Runs.thenDo tv (Runs.thenDo (Runs.assign _ _)
    (Runs.thenDo (Runs.add _ _ _) ht))), ?_, ?_, ?_, mt.trans (mv.trans mu)⟩
  · rw [val,asu 20 (by decide), asu 21 (by decide)]
  · intro l hl; exact (nt l hl).trans (asu l (by omega))
  · intro l hl; rw [rt l hl,ar]

end OMA.RegisterCode

/- Reader -/

namespace OMA.RegisterCode
open OMA.TriSearch OMA.S_mo_515627 OMA.Lift

structure Params (n k r : ℕ) (B : ℝ) (P Q R : List ℕ) (s : Memory) : Prop where
  size : 3 ≤ n
  top : s.nat 2 = n-1
  prefLen : s.nat 6 = k
  limit : s.nat 5 = r
  scale : s.real 0 = B
  den : s.real 1 = 4*n*B
  ptr : ∀ a < 3, 60 ≤ s.nat (10+a)
  stored : ∀ a < 3, Stored s (s.nat (10+a)) (pick P Q R a)
  perm : ∀ a < 3, (pick P Q R a).Perm (List.range n)

variable {s t : Memory} {e : Context} {n k r : ℕ} {P Q R : List ℕ} {B : ℝ}

lemma Params.keep (h : Params n k r B P Q R s)
    (hn : ∀ j, j < 13 ∨ 45 < j → t.nat j = s.nat j)
    (hr : ∀ j, j < 2 → t.real j = s.real j) :
    Params n k r B P Q R t := by
  refine ⟨h.size,(hn _ (by decide)).trans h.top,(hn _ (by decide)).trans h.prefLen,
    (hn _ (by decide)).trans h.limit,(hr _ (by decide)).trans h.scale,
    (hr _ (by decide)).trans h.den,?_,?_,h.perm⟩
  · intro a ha
    rw [hn (10+a) (by omega)]
    exact h.ptr a ha
  · intro a ha i hi
    have hb := h.ptr a ha
    rw [hn (10+a) (by omega),hn (s.nat (10+a)+i) (by omega)]
    exact h.stored a ha i hi

def readPrices (padded : Bool) :=
  chain (assign 29 0) (chain (assign 30 1)
    (branch 22 29 (lookupPrice 10 padded)
      (branch 22 30 (lookupPrice 11 padded) (lookupPrice 12 padded))))

def readTime (n : ℕ) := 1+(1+(lookupTime n+2+2))

lemma readPrices_run (padded : Bool) (h : Params n k r B P Q R s)
    (hu : s.nat 20 < n) (hv : s.nat 21 < n) (ha : s.nat 22 < 3) :
    ∃ t, Runs e (readPrices padded) s t (readTime n) ∧
      t.real 2 = matrices n k r B (activeW padded e) P Q R (s.nat 22) (s.nat 20) (s.nat 21) ∧
      SameAfter s t := by
  let m := (s.put 29 0).put 30 1
  have hmn (j : ℕ) (hj : j < 29 ∨ 45 < j) : m.nat j = s.nat j := by
    simp [m,Memory.put,show j ≠ 29 by omega,show j ≠ 30 by omega]
  have hm : Params n k r B P Q R m :=
    h.keep (fun j hj => hmn j (by omega)) (fun _ _ => rfl)
  have hm22 := hmn 22 (by decide)
  have hm29 : m.nat 29 = 0 := by simp [m,Memory.put]
  have hm30 : m.nat 30 = 1 := by simp [m,Memory.put]
  have h3 := hm.size
  obtain ⟨t,ht,hv',htn,htr,htm⟩ := lookup_run (e:=e) (n:=n) (p:=10+s.nat 22) padded (by omega)
    (hm.perm _ ha) (hm.ptr _ ha) (hm.stored _ ha) (by omega) hm.top hm.prefLen hm.limit
    hm.scale hm.den (by rwa [hmn 20 (by decide)]) (by rwa [hmn 21 (by decide)])
  refine ⟨t, Runs.thenDo (Runs.assign _ _) (Runs.thenDo (Runs.assign _ _) ?_), ?_,
    fun j hj => (htn j hj).trans (hmn j (by omega)), htr, htm⟩
  · apply Runs.branchBoth (s := m)
    · intro h₀
      rw [show s.nat 22 = 0 by omega] at ht
      intro prog off reg hc ho hh; exact Runs.weaken (l := lookupTime n+2) ht (by omega) reg hc ho hh
    · intro h₀
      apply Runs.branchBoth (s := m)
      · intro h₁
        rw [show s.nat 22 = 1 by omega] at ht
        intro prog off reg hc ho hh; exact ht reg hc ho hh
      · intro h₁
        rw [show s.nat 22 = 2 by omega] at ht
        intro prog off reg hc ho hh; exact ht reg hc ho hh
  · rw [hv',hmn 20 (by decide),hmn 21 (by decide)]
    rfl

end OMA.RegisterCode

/- Query -/

namespace OMA.RegisterCode
open OMA.Lift OMA.Prism

private def divide12 (x i q : ℕ) : Code :=
  chain (chain (chain (chain (assign 19 0) (add i x 19)) (assign q 0)) (assign 19 12))
    (loop 19 i (chain (sub i i 19) (incr q)))

private lemma divide12_run {e : Context} {s : Memory} {N x i q : ℕ}
    (hx : x ≠ 19) (hi : i ≠ 19) (hq : q ≠ 19) (hd : i ≠ q) (hb : s.nat x < 12*N) :
    ∃ t, Runs e (divide12 x i q) s t (5*N+5) ∧
      t.nat i = localId (s.nat x) ∧ t.nat q = group (s.nat x) ∧
      (∀ j, j ≠ 19 → j ≠ i → j ≠ q → t.nat j = s.nat j) ∧ t.real = s.real ∧ t.mat = s.mat := by
  let I := fun k (m : Memory) => m.nat 19 = 12 ∧ m.nat i = k*12 + s.nat x % 12 ∧
    m.nat q + k = s.nat x / 12 ∧
    (∀ j, j ≠ 19 → j ≠ i → j ≠ q → m.nat j = s.nat j) ∧ m.real = s.real ∧ m.mat = s.mat
  let p := s.put 19 0
  let m := ((p.put i (p.nat x + p.nat 19)).put q 0).put 19 12
  have setup : Runs e (chain (chain (chain (assign 19 0) (add i x 19))
      (assign q 0)) (assign 19 12)) s m 4 :=
    Runs.thenDo (Runs.thenDo (Runs.thenDo (Runs.assign _ _) (Runs.add _ _ _))
      (Runs.assign _ _)) (Runs.assign _ _)
  have init : I (s.nat x / 12) m := by
    refine ⟨by simp [m, Memory.put], ?_, by simp [m, Memory.put, hq], ?_, rfl, rfl⟩
    · simp [m, p, Memory.put, hi, hd, hx]
      omega
    · intro j a b c
      simp [m, p, Memory.put, a, b, c]
  have stop : ∀ t, I 0 t → ¬ t.nat 19 ≤ t.nat i := by
    rintro t ⟨a,b,_⟩
    omega
  have step : ∀ k m, I (k+1) m → m.nat 19 ≤ m.nat i ∧
      ∃ t, Runs e (chain (sub i i 19) (incr q)) m t 3 ∧ I k t := by
    rintro k t ⟨a,b,c,d,f,g⟩
    refine ⟨by omega, _, Runs.thenDo (Runs.sub _ _ _) (Runs.incr _), ?_, ?_, ?_, ?_, f, g⟩
    · simp [Memory.put, hi.symm, hq.symm, a]
    · simp [Memory.put, hd]
      omega
    · simp [Memory.put, hd.symm]
      omega
    · intro j u v w
      simp [Memory.put, v, w, d j u v w]
  obtain ⟨t,hr,_,ht,hq',rest⟩ := Runs.loopInv I init stop step
  refine ⟨t, Runs.weaken (l := 5*N+5) (Runs.thenDo setup hr) (by omega), ?_, ?_, rest⟩
  · simpa [localId] using ht
  · simpa [group] using hq'

private def StopsAt (e : Context) (s : Memory) (a : Code) (K : ℕ) (P : Memory → Prop) :=
  ∃ t, Runs e a s t K ∧ P t

/-- A bounded case split, with register 19 reserved for constants. -/
private def casesCode (i : ℕ) (f : ℕ → Code) : ℕ → Code
  | 0 => f 0
  | n+1 => chain (assign 19 (n+1)) (branch 19 i (f (n+1)) (casesCode i f n))

private lemma casesCode_run {e : Context} {s : Memory} {n i K : ℕ}
    {P : Memory → Prop} {f : ℕ → Code} (hi : i ≠ 19) (hn : s.nat i ≤ n)
    (hf : ∀ k, StopsAt e (s.put 19 k) (f (s.nat i)) K P) :
    StopsAt e s (casesCode i f n) (K + 3*n) P := by
  induction n generalizing s with
  | zero =>
    have h := hf (s.nat 19)
    rw [show s.put 19 (s.nat 19) = s by simp [Memory.put, Function.update_eq_self],
      show s.nat i = 0 by omega] at h
    exact h
  | succ n ih =>
    let t := s.put 19 (n+1)
    have ht : t.nat i = s.nat i := by simp [t, Memory.put, hi]
    have h19 : t.nat 19 = n+1 := by simp [t, Memory.put]
    by_cases hc : t.nat 19 ≤ t.nat i
    · have h := hf (n+1)
      rw [show s.nat i = n+1 by omega] at h
      obtain ⟨u, run, hu⟩ := h
      exact ⟨u, Runs.weaken (l := K + 3*(n+1)) (Runs.thenDo (Runs.assign _ _)
        (Runs.branchLeft run (casesCode i f n) hc)) (by omega), hu⟩
    · have next : ∀ k, StopsAt e (t.put 19 k) (f (t.nat i)) K P := by
        intro k
        rw [ht, show t.put 19 k = s.put 19 k by simp [t, Memory.put, Function.update_idem]]
        exact hf k
      obtain ⟨u, run, hu⟩ := ih (s:=t) (by omega) next
      exact ⟨u, Runs.weaken (l := K + 3*(n+1)) (Runs.thenDo (Runs.assign _ _)
        (Runs.branchRight run (f (n+1)) hc)) (by omega), hu⟩

private def equalCode (i j : ℕ) (a b : Code) := branch i j (branch j i a b) b

private lemma equalCode_run {e : Context} {s : Memory} {i j K : ℕ}
    {P : Memory → Prop} {a b : Code}
    (hr : StopsAt e s (if s.nat i = s.nat j then a else b) K P) :
    StopsAt e s (equalCode i j a b) (K + 4) P := by
  by_cases h : s.nat i ≤ s.nat j
  · by_cases g : s.nat j ≤ s.nat i
    · rw [if_pos (le_antisymm h g)] at hr
      obtain ⟨t,r,p⟩ := hr
      exact ⟨t, Runs.branchLeft (Runs.branchLeft r b g) b h, p⟩
    · rw [if_neg (show s.nat i ≠ s.nat j by omega)] at hr
      obtain ⟨t,r,p⟩ := hr
      exact ⟨t, Runs.branchLeft (Runs.branchRight r a g) b h, p⟩
  · rw [if_neg (show s.nat i ≠ s.nat j by omega)] at hr
    obtain ⟨t,r,p⟩ := hr
    exact ⟨t, Runs.weaken (l := K+4) (Runs.branchRight r (branch j i a b) h) (by omega), p⟩

private def QueryFrame (s m : Memory) : Prop :=
  (∀ j, j < 19 ∨ 45 < j → m.nat j = s.nat j) ∧ m.real = s.real ∧ m.mat = s.mat

private def QueryValue (s : Memory) (x : ℝ) (t : Memory) : Prop :=
  t.real 2 = x ∧ (∀ j, j < 19 ∨ 45 < j → t.nat j = s.nat j) ∧
    (∀ j, j < 2 ∨ 10 ≤ j → t.real j = s.real j) ∧ t.mat = s.mat

private def ReadValue (e : Context) (s : Memory) (read : Code) (N K : ℕ) (c : Matrix) :=
  ∀ m : Memory, (∀ j, j < 19 ∨ 45 < j → m.nat j = s.nat j) →
    m.real = s.real → m.mat = s.mat → m.nat 20 < N → m.nat 21 < N → m.nat 22 < 3 →
    ∃ t, Runs e read m t K ∧ t.real 2 = c (m.nat 22) (m.nat 20) (m.nat 21) ∧
      (∀ j, j < 20 ∨ 45 < j → t.nat j = m.nat j) ∧
      (∀ j, j < 2 ∨ 10 ≤ j → t.real j = m.real j) ∧ t.mat = m.mat

private lemma returnNat_run {e : Context} {s m : Memory} (n K : ℕ)
    (hf : QueryFrame s m) :
    StopsAt e m (constR 2 n) (K+6) (QueryValue s n) := by
  refine ⟨_, Runs.weaken (l:=K+6) (Runs.constR 2 n) (by omega), ?_, hf.1, ?_, hf.2.2⟩
  · simp [Memory.putR]
  · intro j hj
    simp [Memory.putR, show j ≠ 2 by omega, hf.2.1]

private def surcharge (read : Code) (i j d : ℕ) : Code :=
  chain (chain (chain (chain (chain (chain (assign 19 0) (add 20 i 19)) (add 21 j 19))
    (assign 22 d)) read) (constR 3 450)) (plusR 2 3 2)

private lemma surcharge_run {e : Context} {s m : Memory} {read : Code}
    {N K i j d : ℕ} {c : Matrix} (hf : QueryFrame s m) (hr : ReadValue e s read N K c)
    (hi : i ≠ 19) (hj : j ≠ 19) (hj' : j ≠ 20)
    (hu : m.nat i < N) (hv : m.nat j < N) (hd : d < 3) :
    StopsAt e m (surcharge read i j d) (K+6)
      (QueryValue s (450 + c d (m.nat i) (m.nat j))) := by
  let a := m.put 19 0
  let b := a.put 20 (a.nat i + a.nat 19)
  let w := (b.put 21 (b.nat j + b.nat 19)).put 22 d
  have setup : Runs e (chain (chain (chain (assign 19 0) (add 20 i 19)) (add 21 j 19))
      (assign 22 d)) m w 4 :=
    Runs.thenDo (Runs.thenDo (Runs.thenDo (Runs.assign _ _) (Runs.add _ _ _))
      (Runs.add _ _ _)) (Runs.assign _ _)
  have h20 : w.nat 20 = m.nat i := by simp [w, b, a, Memory.put, hi]
  have h21 : w.nat 21 = m.nat j := by simp [w, b, a, Memory.put, hj, hj']
  have h22 : w.nat 22 = d := by simp [w, Memory.put]
  have hw : QueryFrame s w := by
    refine ⟨?_, hf.2⟩
    intro k hk
    simp [w, b, a, Memory.put, show k ≠ 19 by omega, show k ≠ 20 by omega,
      show k ≠ 21 by omega, show k ≠ 22 by omega, hf.1 k hk]
  obtain ⟨u,run,val,un,ur,um⟩ := hr w hw.1 hw.2.1 hw.2.2
    (by rwa [h20]) (by rwa [h21]) (by rwa [h22])
  rw [h20, h21, h22] at val
  refine ⟨_, Runs.weaken (l := K+6) (Runs.thenDo (Runs.thenDo (Runs.thenDo setup run)
    (Runs.constR 3 450)) (Runs.plusR 2 3 2)) (by omega), ?_, ?_, ?_, um.trans hw.2.2⟩
  · simp [Memory.putR, val]
  · intro k hk
    exact (un k (by omega)).trans (hw.1 k hk)
  · intro k hk
    simp [Memory.putR, show k ≠ 2 by omega, show k ≠ 3 by omega, ur k hk, hw.2.1]

private def chooseEntry (read : Code) (u v : ℕ) : Code :=
  equalCode 25 26 (constR 2 (internal u v))
    (if change u v then
      if 6 ≤ u then surcharge read 25 26 (tag u) else surcharge read 26 25 (tag u)
     else constR 2 600)

private lemma chooseEntry_run {e : Context} {s m : Memory} {read : Code}
    {N K x y : ℕ} {c : Matrix} (hf : QueryFrame s m) (hr : ReadValue e s read N K c)
    (hx : x < 12*N) (hy : y < 12*N) (hu : m.nat 25 = group x) (hv : m.nat 26 = group y) :
    StopsAt e m (chooseEntry read (localId x) (localId y)) (K+6+4)
      (QueryValue s (query c x y)) := by
  have h25 : m.nat 25 < N := by rw [hu, group]; omega
  have h26 : m.nat 26 < N := by rw [hv, group]; omega
  unfold chooseEntry
  apply equalCode_run
  rw [hu, hv, query]
  by_cases h : group x = group y
  · simp only [if_pos h]
    exact returnNat_run _ K hf
  simp only [if_neg h]
  by_cases g : change (localId x) (localId y)
  · simp only [if_pos g]
    by_cases j : 6 ≤ localId x
    · simp only [if_pos j]
      have hrun := surcharge_run hf hr (by decide) (by decide) (by decide)
        h25 h26 (tag_lt (localId x))
      rw [hu, hv] at hrun
      exact hrun
    · simp only [if_neg j]
      have hrun := surcharge_run hf hr (by decide) (by decide) (by decide)
        h26 h25 (tag_lt (localId x))
      rw [hu, hv] at hrun
      exact hrun
  · simp only [if_neg g]
    simpa using (returnNat_run (e := e) 600 K hf)

def queryCode (read : Code) : Code :=
  chain (chain (divide12 17 23 25) (divide12 18 24 26))
    (casesCode 23 (fun u => casesCode 24 (chooseEntry read u) 11) 11)

theorem Runs.queryCode {e : Context} {s : Memory} {N K : ℕ} {c : Matrix} {read : Code}
    (hx : s.nat 17 < 12*N) (hy : s.nat 18 < 12*N)
    (hread : ∀ m : Memory, (∀ j, j < 19 ∨ 45 < j → m.nat j = s.nat j) →
      m.real = s.real → m.mat = s.mat → m.nat 20 < N → m.nat 21 < N → m.nat 22 < 3 →
      ∃ t, Runs e read m t K ∧ t.real 2 = c (m.nat 22) (m.nat 20) (m.nat 21) ∧
        (∀ j, j < 20 ∨ 45 < j → t.nat j = m.nat j) ∧
        (∀ j, j < 2 ∨ 10 ≤ j → t.real j = m.real j) ∧ t.mat = m.mat) :
    ∃ t, Runs e (queryCode read) s t (K+10*N+100) ∧
      t.real 2 = query c (s.nat 17) (s.nat 18) ∧
      (∀ j, j < 19 ∨ 45 < j → t.nat j = s.nat j) ∧
      (∀ j, j < 2 ∨ 10 ≤ j → t.real j = s.real j) ∧ t.mat = s.mat := by
  obtain ⟨a,runA,ai,aq,an,ar,am⟩ := divide12_run (e := e) (i:=23) (q:=25)
    (by decide) (by decide) (by decide) (by decide) hx
  have a18 := an 18 (by decide) (by decide) (by decide)
  obtain ⟨b,runB,bi,bq,bn,br,bm⟩ := divide12_run (e := e) (i:=24) (q:=26)
    (show 18 ≠ 19 by decide) (by decide) (by decide) (by decide)
    (s := a) (N := N) (by rwa [a18])
  rw [a18] at bi bq
  have h23 := (bn 23 (by decide) (by decide) (by decide)).trans ai
  have h25 := (bn 25 (by decide) (by decide) (by decide)).trans aq
  have hb : QueryFrame s b := by
    refine ⟨?_, br.trans ar, bm.trans am⟩
    intro j hj
    exact (bn j (by omega) (by omega) (by omega)).trans (an j (by omega) (by omega) (by omega))
  have last : StopsAt e b (casesCode 23 (fun u => casesCode 24 (chooseEntry read u) 11) 11)
      (K+6+4+3*11+3*11) (QueryValue s (query c (s.nat 17) (s.nat 18))) := by
    refine casesCode_run (i := 23) (by decide) ?_ ?_
    · rw [h23, localId]
      omega
    intro k
    refine casesCode_run (i := 24) (by decide) ?_ ?_
    · simp [Memory.put, bi, localId]
      omega
    intro l
    rw [h23, show (b.put 19 k).nat 24 = localId (s.nat 18) by simp [Memory.put, bi]]
    refine chooseEntry_run (N := N) ?_ hread hx hy ?_ ?_
    · refine ⟨?_, hb.2⟩
      intro j hj
      simp [Memory.put, show j ≠ 19 by omega, hb.1 j hj]
    · simp [Memory.put, h25]
    · simp [Memory.put, bq]
  obtain ⟨t,run,ht⟩ := last
  exact ⟨t, Runs.weaken (l:=K+10*N+100)
    (Runs.thenDo (Runs.thenDo runA runB) run) (by omega), ht⟩

end OMA.RegisterCode

/- Entry -/

namespace OMA.RegisterCode
open OMA.Lift OMA.TriSearch

private def EntryFrame (s m : Memory) : Prop :=
  (∀ j, j < 17 ∨ 45 < j → m.nat j = s.nat j) ∧
    (∀ j, j < 2 → m.real j = s.real j) ∧ m.mat = s.mat

private lemma EntryFrame.refl (s : Memory) : EntryFrame s s := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

private lemma EntryFrame.putR {s m : Memory} (hm : EntryFrame s m)
    {i : ℕ} {x : ℝ} (hi : 2 ≤ i) : EntryFrame s (m.putR i x) := by
  refine ⟨hm.1, ?_, hm.2.2⟩
  intro j hj
  exact (Function.update_of_ne (show j ≠ i by omega) _ _).trans (hm.2.1 j hj)

private def EntryRead (e : Context) (s : Memory) (read : Code) (N K : ℕ) (c : Matrix) :=
  ∀ m : Memory, (∀ j, j < 17 ∨ 45 < j → m.nat j = s.nat j) →
    (∀ j, j < 2 → m.real j = s.real j) → m.mat = s.mat →
    m.nat 20 < N → m.nat 21 < N → m.nat 22 < 3 →
    ∃ t, Runs e read m t K ∧ t.real 2 = c (m.nat 22) (m.nat 20) (m.nat 21) ∧
      (∀ j, j < 20 ∨ 45 < j → t.nat j = m.nat j) ∧
      (∀ j, j < 2 ∨ 10 ≤ j → t.real j = m.real j) ∧ t.mat = m.mat

private def atCoords (read : Code) (front : Bool) (j b : ℕ) : Code :=
  chain (chain (chain (assign 19 b) (if front then assign 17 0 else add 17 14 19))
    (add 18 j 19)) (queryCode read)

private lemma atCoords_run {e : Context} {s m : Memory} {read : Code} {N K : ℕ}
    {c : Matrix} (front : Bool) (j b : ℕ) (hm : EntryFrame s m)
    (hr : EntryRead e s read N K c) (hj : j < 17)
    (hx : (if front then 0 else s.nat 14 + b) < 12*N) (hy : s.nat j + b < 12*N) :
    ∃ t, Runs e (atCoords read front j b) m t (K+10*N+103) ∧
      t.real 2 = query c (if front then 0 else s.nat 14 + b) (s.nat j + b) ∧
      t.real 10 = m.real 10 ∧ EntryFrame s t := by
  let a := m.put 19 b
  let u := a.put 17 (if front then 0 else a.nat 14 + a.nat 19)
  let v := u.put 18 (u.nat j + u.nat 19)
  have h17 : Runs e (if front then assign 17 0 else add 17 14 19) a u 1 := by
    cases front with
    | false => exact Runs.add _ _ _
    | true => exact Runs.assign _ _
  have hv17 : v.nat 17 = (if front then 0 else s.nat 14 + b) := by
    simp [v, u, a, Memory.put, hm.1 14 (by decide)]
  have hv18 : v.nat 18 = s.nat j + b := by
    simp [v, u, a, Memory.put, show j ≠ 17 by omega, show j ≠ 19 by omega, hm.1 j (.inl hj)]
  have hv : EntryFrame s v := by
    refine ⟨?_, hm.2⟩
    intro i hi
    simp [v, u, a, Memory.put, show i ≠ 17 by omega, show i ≠ 18 by omega,
      show i ≠ 19 by omega, hm.1 i hi]
  have hr' : ∀ m : Memory, (∀ i, i < 19 ∨ 45 < i → m.nat i = v.nat i) →
      m.real = v.real → m.mat = v.mat → m.nat 20 < N → m.nat 21 < N → m.nat 22 < 3 →
      ∃ t, Runs e read m t K ∧ t.real 2 = c (m.nat 22) (m.nat 20) (m.nat 21) ∧
        (∀ i, i < 20 ∨ 45 < i → t.nat i = m.nat i) ∧
        (∀ i, i < 2 ∨ 10 ≤ i → t.real i = m.real i) ∧ t.mat = m.mat := by
    intro w wn wr wm
    exact hr w (fun i hi => (wn i (by omega)).trans (hv.1 i hi))
      (fun i hi => (congrFun wr i).trans (hv.2.1 i hi)) (wm.trans hv.2.2)
  obtain ⟨t,run,val,tn,tr,tm⟩ := Runs.queryCode (s := v) (c := c) (N := N)
    (by rwa [hv17]) (by rwa [hv18]) hr'
  rw [hv17, hv18] at val
  refine ⟨t, Runs.weaken (l:=K+10*N+103) (Runs.thenDo (Runs.thenDo
    (Runs.thenDo (Runs.assign 19 b) h17) (Runs.add 18 j 19)) run) (by omega), val,
    tr 10 (by decide), ?_, ?_, tm.trans hv.2.2⟩
  · exact fun i hi => (tn i (by omega)).trans (hv.1 i hi)
  · exact fun i hi => (tr i (.inl hi)).trans (hv.2.1 i hi)

def entryCode (isEnd : Bool) (read : Code) : Code :=
  if isEnd then
    chain (chain (chain (chain (chain (chain (atCoords read false 15 1)
      (constR 3 0)) (plusR 10 2 3)) (atCoords read true 14 1))
      (minusR 10 10 2)) (atCoords read true 15 1)) (minusR 2 10 2)
  else atCoords read false 15 0

theorem Runs.entryCode {e : Context} {s : Memory} {N K : ℕ} {isEnd : Bool}
    {c : Matrix} {read : Code}
    (hx : s.nat 14 < if isEnd then 12*N-1 else 12*N)
    (hy : s.nat 15 < if isEnd then 12*N-1 else 12*N)
    (hread : ∀ m : Memory, (∀ j, j < 17 ∨ 45 < j → m.nat j = s.nat j) →
      (∀ j, j < 2 → m.real j = s.real j) → m.mat = s.mat →
      m.nat 20 < N → m.nat 21 < N → m.nat 22 < 3 →
      ∃ t, Runs e read m t K ∧ t.real 2 = c (m.nat 22) (m.nat 20) (m.nat 21) ∧
        (∀ j, j < 20 ∨ 45 < j → t.nat j = m.nat j) ∧
        (∀ j, j < 2 ∨ 10 ≤ j → t.real j = m.real j) ∧ t.mat = m.mat) :
    ∃ t, Runs e (entryCode isEnd read) s t (3*K+30*N+320) ∧
      t.real 2 = (if isEnd then deleteZero (query c) else query c) (s.nat 14) (s.nat 15) ∧
      (∀ j, j < 17 ∨ 45 < j → t.nat j = s.nat j) ∧
      (∀ j, j < 2 → t.real j = s.real j) ∧ t.mat = s.mat := by
  have hr : EntryRead e s read N K c := hread
  cases isEnd with
  | false =>
    obtain ⟨t,run,val,_,ht⟩ := atCoords_run false 15 0 (EntryFrame.refl s) hr (by decide) hx hy
    exact ⟨t, Runs.weaken (l:=3*K+30*N+320) run (by omega), val, ht⟩
  | true =>
    simp only [↓reduceIte] at hx hy
    obtain ⟨a,ra,va,_,ha⟩ := atCoords_run false 15 1 (EntryFrame.refl s) hr
      (by decide) (by simp; omega) (by omega)
    let b := a.putR 3 (0 : ℤ)
    let d := b.putR 10 (b.real 2 + b.real 3)
    have hd : EntryFrame s d := (ha.putR (i:=3) (by decide)).putR (by decide)
    obtain ⟨f,rf,vf,pf,hf⟩ := atCoords_run true 14 1 hd hr
      (by decide) (by simp; omega) (by omega)
    let g := f.putR 10 (f.real 10 - f.real 2)
    have hg : EntryFrame s g := hf.putR (by decide)
    obtain ⟨u,ru,vu,pu,hu⟩ := atCoords_run true 15 1 hg hr
      (by decide) (by simp; omega) (by omega)
    refine ⟨_, Runs.weaken (l:=3*K+30*N+320) (Runs.thenDo (Runs.thenDo (Runs.thenDo
      (Runs.thenDo (Runs.thenDo (Runs.thenDo ra (Runs.constR 3 0)) (Runs.plusR 10 2 3))
        rf) (Runs.minusR 10 10 2)) ru) (Runs.minusR 2 10 2)) (by omega),
      ?_, hu.putR (by decide)⟩
    simp [Memory.putR, pu, g, pf, d, b, va, vf, vu, deleteZero]

end OMA.RegisterCode

/- Answer -/

namespace OMA.RegisterCode
open OMA.S_mo_515627 OMA.TriSearch OMA.Lift OMA.Prism

private def Preserved (s t : Memory) : Prop :=
  (∀ j, j < 13 ∨ 25 < j → t.nat j = s.nat j) ∧ t.real = s.real ∧ t.mat = s.mat

private theorem Preserved.refl (s : Memory) : Preserved s s := ⟨fun _ _ => rfl, rfl, rfl⟩

private theorem Preserved.trans {s t u : Memory} (h : Preserved s t) (h' : Preserved t u) :
    Preserved s u := ⟨fun j hj => (h'.1 j hj).trans (h.1 j hj),
      h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

private theorem Preserved.put {s t : Memory} (h : Preserved s t)
    {i : ℕ} {v : ℕ} (hi : 13 ≤ i ∧ i ≤ 25) : Preserved s (t.put i v) := by
  refine ⟨?_, h.2⟩
  intro j hj
  exact (Function.update_of_ne (show j ≠ i by omega) _ _).trans (h.1 j hj)

private def residue (i : ℕ) := loop 16 i (sub i i 16)

private theorem residue_run {e : Context} {s : Memory} {i N : ℕ}
    (hi : i ≠ 16) (hc : s.nat 16 = 12) (hb : s.nat i < 12 * N) :
    Runs e (residue i) s (s.put i (s.nat i % 12)) (3*N+1) := by
  let I := fun k (m : Memory) => m = s.put i (k * 12 + s.nat i % 12)
  have init : I (s.nat i / 12) s := by
    unfold I
    rw [show s.nat i / 12 * 12 + s.nat i % 12 = s.nat i by omega]
    simp [Memory.put, Function.update_eq_self]
  have stop : ∀ m, I 0 m → ¬ m.nat 16 ≤ m.nat i := by
    rintro m rfl
    simp [Memory.put, hi.symm, hc]
    omega
  have step : ∀ k m, I (k+1) m → m.nat 16 ≤ m.nat i ∧
      ∃ t, Runs e (sub i i 16) m t 1 ∧ I k t := by
    intro k m hm
    have h1 : m.nat 16 = 12 := by rw [hm]; simp [Memory.put, hi.symm, hc]
    have h2 : m.nat i = (k+1)*12 + s.nat i % 12 := by rw [hm]; simp [Memory.put]
    refine ⟨by omega, _, Runs.sub i i 16, ?_⟩
    unfold I
    rw [show m.nat i - m.nat 16 = k*12 + s.nat i % 12 by omega, hm]
    simp [Memory.put, Function.update_idem]
  obtain ⟨t, run, ht⟩ := Runs.loopInv I init stop step
  unfold I at ht
  rw [ht, Nat.zero_mul, Nat.zero_add] at run
  intro prog off r hc₁ hp hs
  exact Runs.weaken (l:=3*N+1) run (by omega) r hc₁ hp hs

private def cmpSum (a b c d k : ℕ) (yes no : Code) : Code :=
  chain (chain (chain (chain (add 17 a b) (add 18 c d)) (assign 19 k)) (add 18 18 19))
    (branch 17 18 yes no)

private def choose (x y : ℕ) : Code :=
  cmpSum y 16 x 16 1 (assign 13 0)
    (cmpSum x y 16 16 10
      (cmpSum y 16 x x 0 (assign 13 2)
        (cmpSum y 16 x x 2 (assign 13 1) (assign 13 2)))
      (cmpSum y y x 16 11 (assign 13 1)
        (cmpSum y y x 16 13 (assign 13 2) (assign 13 1))))

private def Gives (e : Context) (s : Memory) (code : Code) (z k : ℕ) : Prop :=
  ∃ t, Runs e code s t k ∧ t.nat 13 = z ∧ Preserved s t

private def Good (e : Context) (s : Memory) (code : Code) (z k : ℕ) : Prop :=
  ∀ m : Memory, (∀ i ≤ 16, m.nat i = s.nat i) → Gives e m code z k

private theorem constant_good {e : Context} {s : Memory} (k : ℕ) :
    Good e s (assign 13 k) k 1 := by
  intro m _
  exact ⟨_, Runs.assign _ _, by simp [Memory.put], (Preserved.refl m).put (by decide)⟩

private theorem branch_good {e : Context} {s : Memory} {l r : Code} {u v m n : ℕ}
    (a b c d k : ℕ) (ha : a ≤ 16) (hb : b ≤ 16) (hc : c ≤ 16) (hd : d ≤ 16)
    (hl : Good e s l u m) (hr : Good e s r v n) :
    Good e s (cmpSum a b c d k l r)
      (if s.nat a + s.nat b ≤ s.nat c + s.nat d + k then u else v) (max m n + 6) := by
  intro w hw
  let p := w.put 17 (w.nat a + w.nat b)
  let q := p.put 18 (p.nat c + p.nat d)
  let t := q.put 19 k
  let z := t.put 18 (t.nat 18 + t.nat 19)
  have init : Runs e (chain (chain (chain (add 17 a b) (add 18 c d))
      (assign 19 k)) (add 18 18 19)) w z 4 :=
    Runs.thenDo (Runs.thenDo (Runs.thenDo (Runs.add 17 a b) (Runs.add 18 c d))
      (Runs.assign 19 k)) (Runs.add 18 18 19)
  have hz : ∀ i ≤ 16, z.nat i = s.nat i := by
    intro i hi
    simp [z, t, q, p, Memory.put, show i ≠ 17 by omega, show i ≠ 18 by omega,
      show i ≠ 19 by omega, hw i hi]
  have hpres : Preserved w z :=
    ((((Preserved.refl w).put (i := 17) (by decide)).put (i := 18) (by decide)).put
      (i := 19) (by decide)).put (by decide)
  have cmp : z.nat 17 ≤ z.nat 18 ↔ s.nat a + s.nat b ≤ s.nat c + s.nat d + k := by
    simp [z, t, q, p, Memory.put, show c ≠ 17 by omega, show d ≠ 17 by omega,
      hw a ha, hw b hb, hw c hc, hw d hd]
  by_cases h : s.nat a + s.nat b ≤ s.nat c + s.nat d + k
  · rw [if_pos h]
    obtain ⟨out, run, val, saved⟩ := hl z hz
    exact ⟨out, Runs.weaken (l:=max m n + 6) (Runs.thenDo init (Runs.branchLeft run r (cmp.mpr h))) (by omega),
      val, hpres.trans saved⟩
  · rw [if_neg h]
    obtain ⟨out, run, val, saved⟩ := hr z hz
    exact ⟨out, Runs.weaken (l:=max m n + 6) (Runs.thenDo init (Runs.branchRight run l (mt cmp.mp h))) (by omega),
      val, hpres.trans saved⟩

private theorem choose_run {e : Context} {s : Memory} {x y : ℕ}
    (hx : x ≤ 16) (hy : y ≤ 16) (hz : s.nat 16 = 0) (h : s.nat x ≤ s.nat y) :
    Gives e s (choose x y) (exclude (s.nat x) (s.nat y)) 25 := by
  have h16 : 16 ≤ (16 : ℕ) := le_rfl
  have tree := branch_good (e := e) (s := s) y 16 x 16 1 hy h16 hx h16 (constant_good 0)
    (branch_good x y 16 16 10 hx hy h16 h16
      (branch_good y 16 x x 0 hy h16 hx hx (constant_good 2)
        (branch_good y 16 x x 2 hy h16 hx hx (constant_good 1) (constant_good 2)))
      (branch_good y y x 16 11 hy hy hx h16 (constant_good 1)
        (branch_good y y x 16 13 hy hy hx h16 (constant_good 2) (constant_good 1))))
  have hrun := tree s (fun _ _ => rfl)
  simp only [hz, Nat.add_zero] at hrun
  simp only [exclude, min_eq_left h, max_eq_right h]
  exact hrun

private def classify := branch 14 15 (choose 14 15) (choose 15 14)

private theorem classify_run {e : Context} {s : Memory} (hz : s.nat 16 = 0) :
    Gives e s classify (exclude (s.nat 14) (s.nat 15)) 27 := by
  by_cases h : s.nat 14 ≤ s.nat 15
  · obtain ⟨t, hr, ht⟩ := choose_run (e := e) (by decide) (by decide) hz h
    exact ⟨t, hr.branchLeft _ h, ht⟩
  · have h' : s.nat 15 ≤ s.nat 14 := by omega
    obtain ⟨t, hr, ht⟩ := choose_run (e := e) (by decide) (by decide) hz h'
    rw [exclude_symm]
    exact ⟨t, hr.branchRight _ h, ht⟩

private def readPair (isEnd : Bool) : Code :=
  if isEnd then chain (chain (ask 9 15 14) (assign 14 0)) (incr 15) else ask 9 14 15

private theorem readPair_run {e : Context} {s : Memory} (isEnd : Bool) (hc : s.nat 9 ≤ e.cap) :
    ∃ t, Runs e (readPair isEnd) s t 4 ∧
      (t.nat 14,t.nat 15) =
        (let ans := e.oracle (s.nat 9) (fun i j => s.mat (i,j))
         if isEnd then (0, ans.1 + 1) else ans) ∧ Preserved s t := by
  cases isEnd with
  | false =>
    refine ⟨_, Runs.weaken (l:=4) (Runs.ask 9 14 15 hc) (by decide), ?_, ?_⟩
    · simp [Memory.answer, Memory.put]
    · exact ((Preserved.refl s).put (i := 14) (by decide)).put (by decide)
  | true =>
    refine ⟨_, Runs.thenDo (Runs.thenDo (Runs.ask 9 15 14 hc) (Runs.assign 14 0)) (Runs.incr 15), ?_, ?_⟩
    · simp [Memory.answer, Memory.put]
    · exact ((((Preserved.refl s).put (i := 15) (by decide)).put (i := 14)
        (by decide)).put (i := 14) (by decide)).put (by decide)

def answerCode (isEnd : Bool) : Code :=
  chain (chain (chain (chain (chain (readPair isEnd) (assign 16 12))
    (residue 14)) (residue 15)) (assign 16 0)) classify

theorem Runs.answerCode {e : Context} {s : Memory} {N : ℕ} {isEnd : Bool}
    {W : ℕ → ℕ → ℝ} (ho : if isEnd then validEndpoints e.oracle else validOracle e.oracle)
    (hn : 3 ≤ N) (hs : ∀ i j, W i j = W j i) (hcap : 12*N ≤ e.cap)
    (hsize : s.nat 9 = if isEnd then 12*N-1 else 12*N)
    (hmat : (fun i j => s.mat (i,j)) =
      if isEnd then clip (12*N-1) (deleteZero W) else clip (12*N) W) :
    ∃ t, Runs e (answerCode isEnd) s t (6*N+100) ∧
      t.nat 13 = exclude (localId (actual isEnd e.oracle (12*N) W).1)
        (localId (actual isEnd e.oracle (12*N) W).2) ∧
      (∀ j, j < 13 ∨ 25 < j → t.nat j = s.nat j) ∧ t.real = s.real ∧ t.mat = s.mat := by
  let ans := actual isEnd e.oracle (12*N) W
  have hb : ans.1 < 12*N ∧ ans.2 < 12*N := by
    obtain ⟨T, hT, he⟩ := actual_ok ho (show 3 ≤ 12*N by omega) hs
    rcases (ring_mem _ _ _).mp he with h | h
    · exact ring_bounds hT.1 h
    · exact (ring_bounds hT.1 h).symm
  have cap : s.nat 9 ≤ e.cap := by rw [hsize]; split <;> omega
  obtain ⟨u, hu, hp, hsu⟩ := readPair_run isEnd cap
  have heq : (u.nat 14,u.nat 15) = ans := by
    rw [hsize, hmat] at hp
    cases isEnd <;> exact hp
  have h14 : u.nat 14 = ans.1 := congrArg Prod.fst heq
  have h15 : u.nat 15 = ans.2 := congrArg Prod.snd heq
  let v := u.put 16 12
  have hv : Runs e (chain (readPair isEnd) (RegisterCode.assign 16 12)) s v 5 :=
    Runs.thenDo hu (Runs.assign 16 12)
  have hv14 : v.nat 14 = ans.1 := by simp [v, Memory.put, h14]
  have hv15 : v.nat 15 = ans.2 := by simp [v, Memory.put, h15]
  let w := v.put 14 (v.nat 14 % 12)
  have hw : Runs e (residue 14) v w (3*N+1) :=
    residue_run (by decide) (by simp [v, Memory.put]) (by rw [hv14]; exact hb.1)
  have hw15 : w.nat 15 = ans.2 := by simp [w, Memory.put, hv15]
  let z := w.put 15 (w.nat 15 % 12)
  have hz : Runs e (residue 15) w z (3*N+1) :=
    residue_run (by decide) (by simp [w, v, Memory.put]) (by rw [hw15]; exact hb.2)
  let r := z.put 16 0
  have hsr : Preserved s r :=
    (((hsu.put (i := 16) (by decide)).put (i := 14) (by decide)).put
      (i := 15) (by decide)).put (by decide)
  have hr : r.nat 16 = 0 := by simp [r, Memory.put]
  obtain ⟨t, run, val, hrt⟩ := classify_run (e := e) hr
  refine ⟨t, Runs.weaken (l:=6*N+100) (Runs.thenDo (Runs.thenDo (Runs.thenDo (Runs.thenDo hv hw) hz)
    (Runs.assign 16 0)) run) (by omega), ?_, hsr.trans hrt⟩
  rw [val]
  change _ = exclude (ans.1 % 12) (ans.2 % 12)
  have hr14 : r.nat 14 = ans.1 % 12 := by simp [r, z, w, Memory.put, hv14]
  have hr15 : r.nat 15 = ans.2 % 12 := by simp [r, z, Memory.put, hw15]
  rw [hr14, hr15]

end OMA.RegisterCode

/- SelectorAPI -/

namespace OMA.RegisterCode

open OMA.TriSearch

def Ready (s : Memory) (n q : ℕ) (B : ℝ) : Prop :=
  s.nat 9 = q ∧ s.real 0 = B ∧ s.real 1 = 4*n*B ∧
    ∀ i j, q ≤ i ∨ q ≤ j → s.mat (i,j) = 0

abbrev RulingFn := ℕ → ℕ → List ℕ → List ℕ → List ℕ → ℕ

def SelectorRuns (e : Context) (code : Code) (cost n q : ℕ) (B : ℝ) (f : RulingFn) : Prop :=
  ∀ (s : Memory) (k r : ℕ) (P Q R : List ℕ),
    Ready s n q B → s.nat 1 = n → s.nat 2 = n-1 → s.nat 5 = r → s.nat 6 = k →
    1 ≤ k → k < r → r ≤ n → Entry n P → Entry n Q → Entry n R →
    60 ≤ s.nat 10 → 60 ≤ s.nat 11 → 60 ≤ s.nat 12 →
    Stored s (s.nat 10) P → Stored s (s.nat 11) Q → Stored s (s.nat 12) R →
    ∃ t, Runs e code s t cost ∧ Ready t n q B ∧ t.nat 13 = f k r P Q R ∧
      ∀ i, i < 10 ∨ 45 < i → t.nat i = s.nat i

end OMA.RegisterCode

/- Fill -/

namespace OMA.RegisterCode
open OMA.TriSearch OMA.S_mo_515627 OMA.Lift

def dimension (isEnd : Bool) (n : ℕ) := if isEnd then 12*n-1 else 12*n

def pixel (padded isEnd : Bool) := chain (entryCode isEnd (readPrices padded)) (write 14 15 2)

def pixelTime (n : ℕ) := 3*readTime n+30*n+320+1

def render (padded isEnd : Bool) :=
  chain (assign 16 1) (chain (sub 16 9 16) (fill 14 15 16 (pixel padded isEnd)))

def renderTime (n q : ℕ) := 1+(1+scanBound q (scanBound q (pixelTime n)))

def board (s t : Memory) (q : ℕ) :=
  (∀ j, j < 13 ∨ 45 < j → t.nat j = s.nat j) ∧
  (∀ j, j < 2 → t.real j = s.real j) ∧
  t.nat 16 = q-1 ∧
  ∀ i j, q ≤ i ∨ q ≤ j → t.mat (i,j) = 0

variable {s t m : Memory} {e : Context} {n k r q : ℕ} {P Q R : List ℕ} {B : ℝ}

lemma board.put (h : board s m q) {a : ℕ} (ha : a = 14 ∨ a = 15) (b : ℕ) :
    board s (m.put a b) q := by
  refine ⟨?_, h.2.1, ?_, h.2.2.2⟩
  · intro j hj
    simp [Memory.put, show j ≠ a by omega, h.1 j hj]
  · simp [Memory.put, show 16 ≠ a by omega, h.2.2.1]

lemma pixel_run (padded isEnd : Bool) (hp : Params n k r B P Q R s)
    (h : board s m (dimension isEnd n))
    (hx : m.nat 14 < dimension isEnd n) (hy : m.nat 15 < dimension isEnd n) :
    let W := query (matrices n k r B (activeW padded e) P Q R)
    ∃ u, Runs e (pixel padded isEnd) m u (pixelTime n) ∧ board s u (dimension isEnd n) ∧
      u.nat 14 = m.nat 14 ∧ u.nat 15 = m.nat 15 ∧
      u.mat = Function.update m.mat (m.nat 14, m.nat 15)
        ((if isEnd then deleteZero W else W) (m.nat 14) (m.nat 15)) := by
  have pm := hp.keep h.1 h.2.1
  obtain ⟨v,hv,val,vn,vr,vm⟩ := Runs.entryCode (e:=e) (K:=readTime n)
    (read:=readPrices padded) (N:=n) (isEnd:=isEnd)
    (c:=matrices n k r B (activeW padded e) P Q R) hx hy
    (fun z zn zr _ zu zv za => readPrices_run padded
      (pm.keep (t:=z) (fun j hj => zn j (by omega)) zr) zu zv za)
  have vx := vn 14 (by decide)
  have vy := vn 15 (by decide)
  refine ⟨_,Runs.thenDo hv (Runs.write _ _ _), ⟨?_,?_,?_,?_⟩,vx,vy,?_⟩
  · intro j hj; exact (vn j (by omega)).trans (h.1 j hj)
  · intro j hj; exact (vr j hj).trans (h.2.1 j hj)
  · exact (vn 16 (by decide)).trans h.2.2.1
  · intro i j hij
    have ne : (i,j) ≠ (v.nat 14,v.nat 15) := by
      intro he; obtain ⟨h₀,h₁⟩ := Prod.mk.inj he; omega
    simp only [Memory.entry,Function.update_of_ne ne, vm,h.2.2.2 i j hij]
  · simp only [Memory.entry,vm,vx,vy,val]

lemma render_run (padded isEnd : Bool) (hp : Params n k r B P Q R s)
    (hs : Ready s n (dimension isEnd n) B) :
    let W := query (matrices n k r B (activeW padded e) P Q R)
    ∃ t, Runs e (render padded isEnd) s t (renderTime n (dimension isEnd n)) ∧
      board s t (dimension isEnd n) ∧
      (fun i j => t.mat (i,j)) =
        if isEnd then clip (12*n-1) (deleteZero W) else clip (12*n) W := by
  let q := dimension isEnd n
  let W := query (matrices n k r B (activeW padded e) P Q R)
  let f := if isEnd then deleteZero W else W
  let u := s.put 16 1
  let v := u.put 16 (u.nat 9 - u.nat 16)
  have hv : board s v q := by
    refine ⟨?_,fun _ _ => rfl, ?_,hs.2.2.2⟩
    · intro j hj; simp [u,v,Memory.put,show j ≠ 16 by omega]
    · simp [u,v,q,Memory.put,hs.1]
  have hq : 0 < q := by
    have := hp.size
    unfold q dimension
    split <;> omega
  obtain ⟨t,ht,bd,done⟩ := Runs.fillMatrix (e:=e) (i:=14) (j:=15) (top:=16)
    (a:=pixel padded isEnd) (l:=pixelTime n) hq (by decide) (fun m => board s m q) f hv
    (fun _ h => h.2.2.1) (fun _ h x => h.put (.inl rfl) x)
    (fun _ h x => h.put (.inr rfl) x) (fun _ h => pixel_run padded isEnd hp h)
  have eq : (fun i j => t.mat (i,j)) = clip q f := by
    funext i j
    unfold clip
    split
    · next h => exact done i h.1 j h.2
    · next h => exact bd.2.2.2 i j (by omega)
  refine ⟨t,Runs.thenDo (Runs.assign _ _) (Runs.thenDo (Runs.sub _ _ _) ht),bd,?_⟩
  cases isEnd <;> exact eq

end OMA.RegisterCode

/- SelectorProgram -/

namespace OMA.RegisterCode
open OMA.TriSearch OMA.S_mo_515627 OMA.Lift

def decideTriple (padded isEnd : Bool) := chain (render padded isEnd) (answerCode isEnd)

lemma decide_time (n : ℕ) (isEnd : Bool) :
    renderTime n (dimension isEnd n) + (6*n+100) ≤ 1000000*(n+1)^4 := by
  have hd : dimension isEnd n ≤ 12*n := by unfold dimension; split <;> omega
  calc
    _ ≤ renderTime n (12*n) + (6*n+100) := by
      unfold renderTime scanBound
      gcongr
    _ ≤ 1000000*(n+1)^4 := by
      unfold renderTime pixelTime readTime lookupTime locTime scanBound
      ring_nf
      omega

theorem run_triple (padded isEnd : Bool) (e : Context) (n : ℕ) (B : ℝ) (hn : 3 ≤ n)
    (ho : if isEnd then validEndpoints e.oracle else validOracle e.oracle) (hc : 12*n ≤ e.cap) :
    SelectorRuns e (decideTriple padded isEnd) (1000000*(n+1)^4) n (dimension isEnd n) B
      (fun k r P Q R => ruling isEnd e.oracle n (matrices n k r B (activeW padded e) P Q R)) := by
  intro s k r P Q R hs _ htop hr hk _ _ _ hp hq hR h10 h11 h12 p q z
  let c := matrices n k r B (activeW padded e) P Q R
  have params : Params n k r B P Q R s := by
    refine ⟨hn,htop,hk,hr,hs.2.1,hs.2.2.1,?_,?_,?_⟩
    · intro a ha; interval_cases a
      · exact h10
      · exact h11
      · exact h12
    · intro a ha; interval_cases a
      · exact p
      · exact q
      · exact z
    · intro a ha; interval_cases a
      · exact hp.1
      · exact hq.1
      · exact hR.1
  obtain ⟨m,hm,bd,hmat⟩ := render_run (e:=e) padded isEnd params hs
  have mq := (bd.1 9 (by decide)).trans hs.1
  obtain ⟨t,ht,val,nt,rt,mt⟩ := Runs.answerCode (s:=m) (isEnd:=isEnd) ho hn
    (query_symm c) hc mq hmat
  refine ⟨t,Runs.weaken (Runs.thenDo hm ht) (decide_time n isEnd),⟨?_,?_,?_,?_⟩,val,?_⟩
  · exact (nt 9 (by decide)).trans mq
  · rw [rt,bd.2.1 0 (by decide),hs.2.1]
  · rw [rt,bd.2.1 1 (by decide),hs.2.2.1]
  · rw [mt]; exact bd.2.2.2
  · intro j hj; exact (nt j (by omega)).trans (bd.1 j (by omega))

end OMA.RegisterCode

/- Prep -/

namespace OMA.RegisterCode

open OMA.S_mo_515627 OMA.TriSearch

noncomputable def scale (n : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  1 + ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (undirected w i j)^2

lemma scale_pos (n : ℕ) (w : ℕ → ℕ → ℝ) : 0 < scale n w := by
  unfold scale
  positivity

lemma scale_clip (n : ℕ) (w : ℕ → ℕ → ℝ) : scale n (clip n w) = scale n w := by
  unfold scale
  apply congrArg (1 + ·)
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  unfold undirected clip
  rw [if_pos ⟨lt_of_le_of_lt (min_le_left i j) hi', max_lt hi' hj'⟩]

lemma scale_le {n : ℕ} {w : ℕ → ℕ → ℝ} (padded : Bool) (i j : ℕ) :
    |(if padded then dummy (undirected (clip n w)) else undirected (clip n w)) i j| ≤
      scale n w := by
  have zero : |(0 : ℝ)| ≤ scale n w := by simpa using (scale_pos n w).le
  have bound (u v : ℕ) : |undirected (clip n w) u v| ≤ scale n w := by
    by_cases h : min u v < n ∧ max u v < n
    · have hv := Finset.mem_range.mpr (lt_of_le_of_lt (le_max_right u v) h.2)
      have hu := Finset.mem_range.mpr (lt_of_le_of_lt (le_max_left u v) h.2)
      let f := fun a b => (undirected w a b)^2
      have h₁ : f u v ≤ ∑ b ∈ Finset.range n, f u b :=
        Finset.single_le_sum (fun b _ => sq_nonneg _) hv
      have h₂ : (∑ b ∈ Finset.range n, f u b) ≤
          ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, f a b :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _)) hu
      have he : undirected (clip n w) u v = undirected w u v := if_pos h
      rw [he]
      apply le_trans (b := 1 + f u v) _ (add_le_add_right (h₁.trans h₂) 1)
      unfold f
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (undirected w u v + 1)],
        by nlinarith [sq_nonneg (undirected w u v - 1)]⟩
    · have he : undirected (clip n w) u v = 0 := if_neg h
      rw [he]
      exact zero
  cases padded with
  | false => exact bound i j
  | true =>
    change |dummy (undirected (clip n w)) i j| ≤ _
    unfold dummy
    split
    · exact zero
    · exact bound _ _

private def sumsStart (padded : Bool) : Code :=
  chain (assign 3 1) (chain (sub 3 0 3) (chain (constR 0 1)
    (chain (constR 1 padded.toNat) (constR 2 1))))

private def sumCell : Code :=
  chain (weight 3 4 5) (chain (timesR 3 3 3) (plusR 0 0 3))

private def sumRow : Code :=
  chain (scan 5 3 sumCell) (plusR 1 1 2)

private def sumsEnd (padded isEnd : Bool) : Code :=
  chain (assign 1 padded.toNat) (chain (add 1 0 1)
    (chain (add 9 1 1) (chain (add 9 9 1) (chain (add 9 9 9) (chain (add 9 9 9)
    (chain (assign 2 isEnd.toNat) (chain (sub 9 9 2) (chain (constR 2 4)
    (chain (timesR 1 2 1) (timesR 1 1 0))))))))))

def prep (padded isEnd : Bool) : Code :=
  chain (chain (sumsStart padded) (scan 4 3 sumRow)) (sumsEnd padded isEnd)

def prepBound (n : ℕ) := 5 + scanBound n (scanBound n 3 + 1) + 11

variable {n : ℕ} {e : Context} {s : Memory}

private lemma sumRow_spec (hn : 0 < n) (top : s.nat 3 = n-1) :
    ∃ t, Runs e sumRow s t (scanBound n 3 + 1) ∧ t.nat 0 = s.nat 0 ∧
      t.nat 3 = s.nat 3 ∧ t.nat 4 = s.nat 4 ∧ t.mat = s.mat ∧
      t.real 0 = s.real 0 + ∑ j ∈ Finset.range n, (undirected e.input (s.nat 4) j)^2 ∧
      t.real 1 = s.real 1 + s.real 2 ∧ t.real 2 = s.real 2 := by
  let I := fun y (m : Memory) => m.nat 5 = y ∧ m.nat 0 = s.nat 0 ∧
    m.nat 3 = s.nat 3 ∧ m.nat 4 = s.nat 4 ∧ m.mat = s.mat ∧
    m.real 0 = s.real 0 + ∑ j ∈ Finset.range y, (undirected e.input (s.nat 4) j)^2 ∧
    m.real 1 = s.real 1 ∧ m.real 2 = s.real 2
  have init : I 0 (s.put 5 0) := by simp [I, Memory.put]
  have test : ∀ y ≤ n, ∀ m, I y m → (m.nat 5 ≤ m.nat 3 ↔ y < n) := by
    rintro y hy m ⟨hj, _, ht, _⟩
    rw [hj, ht, top]
    omega
  have step : ∀ y < n, ∀ m, I y m →
      ∃ u, Runs e sumCell m u 3 ∧ I (y+1) (u.put 5 (u.nat 5+1)) := by
    rintro y hy m ⟨hj, hz, ht, hi, hm, h0, h1, h2⟩
    refine ⟨_, Runs.thenDo (Runs.weight _ _ _) (Runs.thenDo (Runs.timesR _ _ _)
      (Runs.plusR _ _ _)), ?_⟩
    simp [I, Memory.put, Memory.putR, hj, hz, ht, hi, hm, h0, h1, h2,
      Finset.sum_range_succ, pow_two, add_assoc]
  obtain ⟨u, hu, _, hz, ht, hi, hm, h0, h1, h2⟩ := Runs.scanInv I init test step
  refine ⟨_, hu.thenDo (Runs.plusR 1 1 2), hz, ht, hi, hm, ?_⟩
  simp [Memory.putR, h0, h1, h2]

private lemma sums_spec (padded : Bool) (hn : 0 < n) (hs : s.nat 0 = n) :
    ∃ t, Runs e (chain (sumsStart padded) (scan 4 3 sumRow)) s t
        (5 + scanBound n (scanBound n 3 + 1)) ∧
      t.nat 0 = n ∧ t.real 0 = scale n e.input ∧
      t.real 1 = ((n + padded.toNat : ℕ) : ℝ) ∧ t.mat = s.mat := by
  let I := fun x (m : Memory) => m.nat 4 = x ∧ m.nat 0 = n ∧
    m.nat 3 = n-1 ∧ m.mat = s.mat ∧
    m.real 0 = 1 + ∑ i ∈ Finset.range x, ∑ j ∈ Finset.range n, (undirected e.input i j)^2 ∧
    m.real 1 = ((x + padded.toNat : ℕ) : ℝ) ∧ m.real 2 = 1
  have init : ∃ u, Runs e (sumsStart padded) s u 5 ∧ I 0 (u.put 4 0) := by
    refine ⟨_, Runs.thenDo (Runs.assign _ _) (Runs.thenDo (Runs.sub _ _ _)
      (Runs.thenDo (Runs.constR _ _) (Runs.thenDo (Runs.constR _ _) (Runs.constR _ _)))), ?_⟩
    simp [I, Memory.put, Memory.putR, hs]
  obtain ⟨u, hu, hinit⟩ := init
  have test : ∀ x ≤ n, ∀ m, I x m → (m.nat 4 ≤ m.nat 3 ↔ x < n) := by
    rintro x hx m ⟨hi, _, ht, _⟩
    rw [hi, ht]
    omega
  have step : ∀ x < n, ∀ m, I x m →
      ∃ v, Runs e sumRow m v (scanBound n 3 + 1) ∧ I (x+1) (v.put 4 (v.nat 4+1)) := by
    rintro x hx m ⟨hi, hz, ht, hm, h0, h1, h2⟩
    obtain ⟨v, hv, vz, vt, vi, vm, v0, v1, v2⟩ := sumRow_spec (e := e) hn ht
    refine ⟨v, hv, ?_⟩
    simp [I, Memory.put, vz, vt, vi, vm, v0, v1, v2, hi, hz, ht, hm, h0, h1, h2,
      Finset.sum_range_succ, add_assoc, add_comm, add_left_comm]
  obtain ⟨t, h, _, hz, _, hm, h0, h1, _⟩ := Runs.scanInv I hinit test step
  exact ⟨t, hu.thenDo h, hz, h0, h1, hm⟩

lemma Runs.prep (padded isEnd : Bool) (hn : 0 < n) (hs : s.nat 0 = n) :
    let N := n + padded.toNat
    ∃ t, Runs e (prep padded isEnd) s t (prepBound n) ∧ t.nat 0 = n ∧
      t.nat 1 = N ∧ t.nat 9 = (if isEnd then 12*N-1 else 12*N) ∧
      t.real 0 = scale n e.input ∧ t.real 1 = 4*N*scale n e.input ∧ t.mat = s.mat := by
  obtain ⟨u, hu, hz, h0, h1, hm⟩ := sums_spec (e := e) padded hn hs
  refine ⟨_, hu.thenDo (Runs.thenDo (Runs.assign _ _) (Runs.thenDo (Runs.add _ _ _)
    (Runs.thenDo (Runs.add _ _ _) (Runs.thenDo (Runs.add _ _ _) (Runs.thenDo (Runs.add _ _ _)
    (Runs.thenDo (Runs.add _ _ _) (Runs.thenDo (Runs.assign _ _) (Runs.thenDo (Runs.sub _ _ _)
    (Runs.thenDo (Runs.constR _ _) (Runs.thenDo (Runs.timesR _ _ _) (Runs.timesR _ _ _))))))))))),
    ?_⟩
  simp [Memory.put, Memory.putR, hz, h0, h1, hm]
  cases isEnd <;> simp [Bool.toNat] <;> omega

end OMA.RegisterCode

/- Bill -/

namespace OMA.RegisterCode
open OMA.S_mo_515627 OMA.TriSearch

private def billStart (dst : ℕ) :=
  chain (assign 25 1) (chain (sub 24 2 25) (chain (assign 20 0) (constR dst 0)))

private def billStep (padded : Bool) (ptr dst : ℕ) :=
  chain (chain (add 23 ptr 22) (chain (add 23 23 25) (load 21 23)))
    (chain (readEdge padded) (chain (plusR dst dst 6) (sub 20 21 38)))

private def billEnd (padded : Bool) (dst : ℕ) :=
  chain (assign 21 0) (chain (readEdge padded) (plusR dst dst 6))

def bill (padded : Bool) (ptr dst : ℕ) :=
  chain (chain (billStart dst) (scan 22 24 (billStep padded ptr dst))) (billEnd padded dst)

def billBound (N : ℕ) := 4 + scanBound (N-1) 17 + 12

def SameLists (s t : Memory) :=
  ∀ i, i < 20 ∨ 60 ≤ i → t.nat i = s.nat i

variable {e : Context} {s t : Memory} {P : List ℕ} {base N ptr dst other : ℕ}

lemma SameLists.stored (h : SameLists s t) (hb : 60 ≤ base) (hs : Stored s base P) :
    Stored t base P := by
  intro i hi
  rw [h _ (.inr (by omega))]
  exact hs i hi

noncomputable def inputCost (e : Context) (padded : Bool) :=
  if padded then dummy (undirected e.input) else undirected e.input

private lemma step_spec (padded : Bool) (hd : dst ≠ 6) (ho : other ≠ 6)
    (hod : other ≠ dst) (h1 : s.nat 25 = 1) (hb : 60 ≤ s.nat ptr) :
    let x := s.nat (s.nat ptr + (s.nat 22 + 1))
    ∃ t, Runs e (billStep padded ptr dst) s t 17 ∧ SameLists s t ∧
      t.nat 20 = x ∧ t.nat 22 = s.nat 22 ∧ t.nat 24 = s.nat 24 ∧ t.nat 25 = 1 ∧
      t.real dst = s.real dst + inputCost e padded (s.nat 20) x ∧ t.real other = s.real other := by
  have hne : s.nat ptr + (s.nat 22 + 1) ≠ 23 := by omega
  refine ⟨_, Runs.thenDo (Runs.thenDo (Runs.add _ _ _)
    (Runs.thenDo (Runs.add _ _ _) (Runs.load _ _)))
    (Runs.thenDo (Runs.readEdge padded) (Runs.thenDo (Runs.plusR _ _ _) (Runs.sub _ _ _))),
    ?_, ?_⟩
  · intro i hi
    simp [Memory.put, Memory.putR, show i ≠ 20 by omega, show i ≠ 21 by omega,
      show i ≠ 23 by omega, show i ≠ 38 by omega]
  · simp [Memory.put, Memory.putR, h1, add_assoc, hne, hd, ho, hod, inputCost]

lemma Runs.bill (padded : Bool) (hn : 2 ≤ N) (hp : Entry N P)
    (ht : s.nat 2 = N-1) (hptr : ptr < 20) (hbase : s.nat ptr = base)
    (hb : 60 ≤ base) (hs : Stored s base P)
    (hd : dst ≠ 6) (ho : other ≠ 6) (hod : other ≠ dst) :
    ∃ t, Runs e (bill padded ptr dst) s t (billBound N) ∧ SameLists s t ∧
      t.real dst = tourCost (inputCost e padded) P ∧ t.real other = s.real other := by
  let w := inputCost e padded
  let I := fun k (m : Memory) => SameLists s m ∧ m.nat 22 = k ∧ m.nat 24 = N-2 ∧
    m.nat 25 = 1 ∧ m.real other = s.real other ∧
    m.real dst + walkCost w (m.nat 20) (P.drop (k+1)) 0 = tourCost w P
  have init : ∃ u, Runs e (billStart dst) s u 4 ∧ I 0 (u.put 22 0) := by
    refine ⟨_, Runs.thenDo (Runs.assign _ _) (Runs.thenDo (Runs.sub _ _ _)
      (Runs.thenDo (Runs.assign _ _) (Runs.constR _ _))), ?_, ?_⟩
    · intro i hi
      simp [Memory.put, Memory.putR, show i ≠ 20 by omega, show i ≠ 22 by omega,
        show i ≠ 24 by omega, show i ≠ 25 by omega]
    · obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hp.2
      simp [Memory.put, Memory.putR, tourCost, ht, Nat.sub_sub, hod]
  obtain ⟨u, hu, hi⟩ := init
  have test : ∀ k ≤ N-1, ∀ m, I k m → (m.nat 22 ≤ m.nat 24 ↔ k < N-1) := by
    rintro k hk m ⟨_, h22, h24, _⟩
    omega
  have step : ∀ k < N-1, ∀ m, I k m →
      ∃ v, Runs e (billStep padded ptr dst) m v 17 ∧ I (k+1) (v.put 22 (v.nat 22+1)) := by
    rintro k hk m ⟨he, h22, h24, h25, ho', hcost⟩
    have hmp : m.nat ptr = base := (he ptr (.inl hptr)).trans hbase
    have hlt : k+1 < P.length := by rw [hp.len]; omega
    obtain ⟨v, hv, hev, h20, v22, v24, v25, hvd, hvo⟩ :=
      step_spec (e := e) (ptr := ptr) padded hd ho hod h25 (by omega)
    rw [hmp, h22, he.stored hb hs (k+1) hlt] at h20 hvd
    refine ⟨v, hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi'
      exact (Function.update_of_ne (show i ≠ 22 by omega) _ _).trans
        ((hev i hi').trans (he i hi'))
    · simp [Memory.put, v22, h22]
    · simp [Memory.put, v24, h24]
    · simp [Memory.put, v25]
    · exact hvo.trans ho'
    · rw [← List.getElem_cons_drop hlt, walkCost] at hcost
      simp only [Memory.put, Function.update_of_ne (show 20 ≠ 22 by decide), h20,
        hvd, add_assoc]
      exact hcost
  obtain ⟨v, hv, he, _, _, _, ho', hcost⟩ := Runs.scanInv I hi test step
  have hnul : P.drop N = [] := List.length_eq_zero_iff.mp (by simp [hp.len])
  rw [show N-1+1 = N by omega, hnul, walkCost] at hcost
  refine ⟨_, Runs.thenDo (Runs.thenDo hu hv) (Runs.thenDo (Runs.assign _ _)
    (Runs.thenDo (Runs.readEdge padded) (Runs.plusR _ _ _))), ?_, ?_⟩
  · intro i hi'
    simp [Memory.put, Memory.putR, show i ≠ 21 by omega, show i ≠ 38 by omega, he i hi']
  · simpa [Memory.put, Memory.putR, hd, ho, hod, w, inputCost] using And.intro hcost ho'

end OMA.RegisterCode

/- ArrayOutput -/

namespace OMA.RegisterCode

open OMA.TriSearch OMA.P_mo_515627_R1_H3 OMA.S_mo_515627

private def emitValue (d : ℕ) : Code :=
  [.nset 0 (63+d), .nplus 0 0 (cell 2), .nplus 0 0 (cell 1), .nload 0 0,
   .nset 1 d, .nminus 0 0 1, .nset 1 63, .nplus 1 1 (cell 0),
   .nplus 1 1 (cell 1), .nstore 1 0]

private lemma emitValue_spec {e : Context} {s : Memory} {i : ℕ} (d : ℕ) (hi : s.nat 1 = i+1) :
    Runs e (emitValue d) s (s.put (s.nat 0+i) (s.nat (s.nat 2+(i+d))-d)) 10 := by
  apply Runs.direct
  · intro c hc; simp [emitValue] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro r hr; subst s
    change r.natReg (cell 1) = i+1 at hi
    have hsrc : 63 + d + r.natReg (cell 2) + (i+1) = cell (r.natReg (cell 2) + (i+d)) := by
      unfold cell; omega
    have hdst : 63 + r.natReg (cell 0) + (i+1) = cell (r.natReg (cell 0) + i) := by
      unfold cell; omega
    have hne : ∀ x, cell x ≠ 1 := by intro x; unfold cell; omega
    simp [emitValue, execStraight, advance, view, Memory.put, hne, hi, hsrc, hdst, view_update]

private def outputSetup (ptr : ℕ) : Code :=
  chain (assign 1 0) (chain (add 2 ptr 1) (assign 1 1))

def writeOutput (ptr : ℕ) (dropZero : Bool) : Code :=
  chain (outputSetup ptr) (loop 1 0 (chain (emitValue dropZero.toNat) (incr 1)))

def writeOutputBound (n : ℕ) := 3 + (n * (12+2) + 1)

private lemma output_eq {dropZero : Bool} {n : ℕ} {m : Memory} {P : List ℕ}
    (hlen : P.length = n + dropZero.toNat)
    (h : ∀ i < n, m.nat (n+i) = P[i+dropZero.toNat]?.getD 0 - dropZero.toNat) :
    output n m = if dropZero then unpad P else P := by
  cases dropZero with
  | false =>
    simp only [Bool.toNat_false, Nat.add_zero, Nat.sub_zero] at hlen h
    apply List.ext_getElem
    · simp [output, hlen]
    · intro i hi hi'
      have hip : i < P.length := by simpa using hi'
      simpa [output, List.getElem?_eq_getElem hip] using h i (by omega)
  | true =>
    simp only [Bool.toNat_true] at hlen h
    apply List.ext_getElem
    · simp [output, unpad, hlen]
    · intro i hi hi'
      have hin : i < n := by simpa [output] using hi
      have hip : i+1 < P.length := by omega
      simpa [output, unpad, List.getElem?_eq_getElem hip, Nat.pred_eq_sub_one] using h i hin

/-- The output starts at n, so only registers 0,1,2 are kept during the final loop. -/
lemma Runs.writeOutput {e : Context} {s : Memory} {ptr n base : ℕ} {P : List ℕ}
    (dropZero : Bool) (hn : 3 ≤ n) (h0 : s.nat 0 = n)
    (hp : 3 ≤ ptr) (hptr : s.nat ptr = base) (hb : 2*n ≤ base)
    (hlen : P.length = n + dropZero.toNat) (hs : Stored s base P) :
    ∃ t, Runs e (writeOutput ptr dropZero) s t (writeOutputBound n) ∧
      t.nat 0 = n ∧ output n t = if dropZero then unpad P else P := by
  let d := dropZero.toNat
  let u := ((s.put 1 0).put 2 base).put 1 1
  have setup : Runs e (outputSetup ptr) s u 3 := by
    have hadd : Runs e (RegisterCode.add 2 ptr 1) (s.put 1 0) ((s.put 1 0).put 2 base) 1 := by
      have he : (s.put 1 0).nat ptr + (s.put 1 0).nat 1 = base := by
        simp [Memory.put, show ptr ≠ 1 by omega, hptr]
      rw [← he]
      intro _ _ mach; exact Runs.add 2 ptr 1 mach
    intro _ _ mach
    exact (Runs.thenDo (Runs.assign 1 0) (hadd.thenDo (Runs.assign 1 1))) mach
  let I := fun k (m : Memory) => k ≤ n ∧ m.nat 0 = n ∧ m.nat 1 = n-k+1 ∧
    m.nat 2 = base ∧ Stored m base P ∧
    ∀ i < n-k, m.nat (n+i) = P[i+d]?.getD 0 - d
  have init : I n u := by
    refine ⟨le_rfl, by simp [u, Memory.put, h0], by simp [u, Memory.put],
      by simp [u, Memory.put], ?_, ?_⟩
    · intro i hi
      simp [u, Memory.put, show base+i ≠ 1 by omega, show base+i ≠ 2 by omega, hs i hi]
    · intro i hi; omega
  have exit : ∀ m, I 0 m → ¬ m.nat 1 ≤ m.nat 0 := by
    rintro m ⟨_,hm,hmi,_⟩; omega
  have step : ∀ k m, I (k+1) m → m.nat 1 ≤ m.nat 0 ∧
      ∃ t, Runs e (chain (emitValue d) (RegisterCode.incr 1)) m t 12 ∧ I k t := by
    rintro k m ⟨hk,hm,hmi,hmb,hstore,hout⟩
    let i := n-(k+1)
    have hi : i < n := by unfold i; omega
    have hi' : i+d < P.length := by unfold d; omega
    let v := m.put (n+i) (P[i+d]?.getD 0 - d)
    have hv : Runs e (emitValue d) m v 10 := by
      have he : Runs e (emitValue d) m (m.put (m.nat 0+i) (m.nat (m.nat 2+(i+d))-d)) 10 :=
        emitValue_spec d hmi
      rw [hm, hmb, hstore _ hi'] at he
      unfold v; rw [List.getElem?_eq_getElem hi']; intro _ _ mach; exact he mach
    refine ⟨by omega, _, hv.thenDo (Runs.incr 1), by omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [v, Memory.put, show 0 ≠ n+i by omega, hm]
    · simp [v, Memory.put, show 1 ≠ n+i by omega, hmi]; omega
    · simp [v, Memory.put, show 2 ≠ n+i by omega, hmb]
    · intro j hj
      simp [v, Memory.put, show base+j ≠ 1 by omega, show base+j ≠ n+i by omega, hstore j hj]
    · intro j hj
      have hne : n+j ≠ 1 := by omega
      by_cases h : j = i
      · subst j; simp [v, Memory.put, hne]
      · have hji : j < n-(k+1) := by unfold i at h; omega
        simp [v, Memory.put, hne, h, hout j hji]
  obtain ⟨t, ht, _, h0', _, _, _, h⟩ := Runs.loopInv I init exit step
  exact ⟨t, setup.thenDo ht, h0', output_eq hlen h⟩

end OMA.RegisterCode

/- Best -/

namespace OMA.RegisterCode
open OMA.S_mo_515627 OMA.TriSearch

def chooseBest (padded : Bool) : Code :=
  chain (chain (chain (bill padded 3 2) (bill padded 4 3))
      (chain (compareR 5 2 3) (assign 6 1)))
    (branch 6 5 (writeOutput 3 padded) (writeOutput 4 padded))

def bestBound (n : ℕ) (padded : Bool) :=
  billBound (n+padded.toNat) + billBound (n+padded.toNat) + 4 + (writeOutputBound n + 2)

lemma Runs.chooseBest {e : Context} {n : ℕ} {s : Memory} {P Q : List ℕ}
    (padded : Bool) (hn : 3 ≤ n) (h0 : s.nat 0 = n) (hb : Bases s (n + padded.toNat))
    (hp : Entry (n + padded.toNat) P) (hq : Entry (n + padded.toNat) Q)
    (hs : Stored s (arrayBase (n + padded.toNat)) P)
    (ht : Stored s (arrayBase (n + padded.toNat) + (n + padded.toNat)) Q) :
    let w := if padded then dummy (undirected e.input) else undirected e.input
    let T := if tourCost w P ≤ tourCost w Q then P else Q
    ∃ t, Runs e (chooseBest padded) s t (bestBound n padded) ∧
      t.nat 0 = n ∧ output n t = (if padded then unpad T else T) := by
  let N := n + padded.toNat
  let w := inputCost e padded
  have hn' : 2 ≤ N := by unfold N; omega
  have ha : 60 ≤ arrayBase N := by unfold arrayBase; omega
  have ha' : 2*n ≤ arrayBase N := by unfold arrayBase N; omega
  obtain ⟨_, h2, h3, h4, _⟩ := hb
  obtain ⟨u, hu, eu, cu, _⟩ := Runs.bill (e := e) (dst := 2) (other := 3)
    padded hn' hp h2 (by decide) h3 ha hs (by decide) (by decide) (by decide)
  have hb' : 60 ≤ arrayBase N + N := by omega
  obtain ⟨v, hv, ev, cv, cv'⟩ := Runs.bill (e := e) (dst := 3) (other := 2)
    padded hn' hq ((eu 2 (.inl (by decide))).trans h2) (by decide)
    ((eu 4 (.inl (by decide))).trans h4) hb' (eu.stored hb' ht)
    (by decide) (by decide) (by decide)
  let m := (v.put 5 (if v.real 2 ≤ v.real 3 then 1 else 0)).put 6 1
  have compare : Runs e (chain (RegisterCode.compareR 5 2 3) (RegisterCode.assign 6 1))
      v m 4 := Runs.thenDo (Runs.compareR _ _ _) (Runs.assign _ _)
  have start : Runs e (chain (chain (RegisterCode.bill padded 3 2) (RegisterCode.bill padded 4 3))
      (chain (RegisterCode.compareR 5 2 3) (RegisterCode.assign 6 1))) s m
      (billBound N + billBound N + 4) := Runs.thenDo (Runs.thenDo hu hv) compare
  have keep (i : ℕ) (hi : i ≤ 4 ∨ 60 ≤ i) : m.nat i = s.nat i := by
    have low : i < 20 ∨ 60 ≤ i := by omega
    simp [m, Memory.put, show i ≠ 5 by omega, show i ≠ 6 by omega, ev i low, eu i low]
  have hz := (keep 0 (.inl (by decide))).trans h0
  have yes : m.nat 6 ≤ m.nat 5 ↔ tourCost w P ≤ tourCost w Q := by
    by_cases h : tourCost (inputCost e padded) P ≤ tourCost (inputCost e padded) Q <;>
      simp [m, Memory.put, cv', cu, cv, w, h]
  change ∃ t, Runs e (RegisterCode.chooseBest padded) s t (bestBound n padded) ∧
    t.nat 0 = n ∧ output n t = (if padded then unpad (if tourCost w P ≤ tourCost w Q then P else Q)
      else if tourCost w P ≤ tourCost w Q then P else Q)
  by_cases h : tourCost w P ≤ tourCost w Q
  · rw [if_pos h]
    have st : Stored m (arrayBase N) P := by
      intro i hi
      rw [keep _ (.inr (by omega))]
      exact hs i hi
    obtain ⟨t, rt, ht0, hout⟩ := Runs.writeOutput (e := e) padded hn hz (by decide)
      ((keep 3 (.inl (by decide))).trans h3) ha' hp.len st
    exact ⟨t, start.thenDo (rt.branchLeft _ (yes.mpr h)), ht0, hout⟩
  · rw [if_neg h]
    have st : Stored m (arrayBase N+N) Q := by
      intro i hi
      rw [keep _ (.inr (by omega))]
      exact ht i hi
    obtain ⟨t, rt, ht0, hout⟩ := Runs.writeOutput (e := e) padded hn hz (by decide)
      ((keep 4 (.inl (by decide))).trans h4) (show 2*n ≤ arrayBase N+N by omega) hq.len st
    exact ⟨t, start.thenDo (rt.branchRight _ (mt yes.mp h)), ht0, hout⟩

end OMA.RegisterCode

/- PairArrays -/

namespace OMA.RegisterCode

open OMA.TriSearch

def asSelector (f : RulingFn) : Selector := fun k r P Q R => retain P Q R (f k r P Q R)

structure Header (s : Memory) (x n q : ℕ) (B : ℝ) (k r : ℕ) : Prop where
  ready : Ready s n q B
  bases : Bases s n
  original : s.nat 0 = x
  child : s.nat 5 = r
  prefixLen : s.nat 6 = k
  top : s.nat 46 = n-2
  unit : s.nat 47 = 1
  next : s.nat 48 = k+1

variable {s t u : Memory} {x n q k r a b : ℕ} {B : ℝ} {e : Context} {P Q R Z : List ℕ}

lemma Header.transfer (h : Header s x n q B k r) (ht : Ready t n q B)
    (same : ∀ i, i < 10 ∨ 45 < i ∧ i < 50 → t.nat i = s.nat i) : Header t x n q B k r := by
  refine ⟨ht, ?_, (same 0 (by decide)).trans h.original, (same 5 (by decide)).trans h.child,
    (same 6 (by decide)).trans h.prefixLen, (same 46 (by decide)).trans h.top,
    (same 47 (by decide)).trans h.unit, (same 48 (by decide)).trans h.next⟩
  obtain ⟨h1,h2,h3,h4,h7,h8⟩ := h.bases
  exact ⟨(same 1 (by decide)).trans h1, (same 2 (by decide)).trans h2,
    (same 3 (by decide)).trans h3, (same 4 (by decide)).trans h4,
    (same 7 (by decide)).trans h7, (same 8 (by decide)).trans h8⟩

lemma Header.stable (h : Header s x n q B k r) (st : Stable s t a n) (ha : 60 ≤ a) :
    Header t x n q B k r := by
  apply h.transfer
  · unfold Ready
    rw [st.real, st.mat, st.low ha (j := 9) (by decide)]
    exact h.ready
  · exact fun _ hi => st.low ha (by omega)

lemma Header.put (h : Header s x n q B k r) {j : ℕ} (hj : 10 ≤ j ∧ j ≤ 45 ∨ 50 ≤ j)
    (v : ℕ) : Header (s.put j v) x n q B k r := by
  apply h.transfer
  · exact ⟨(Function.update_of_ne (show 9 ≠ j by omega) _ _).trans h.ready.1, h.ready.2⟩
  · exact fun i hi => Function.update_of_ne (show i ≠ j by omega) _ _

lemma Stable.trans (h : Stable s t a n) (g : Stable t u a n) : Stable s u a n :=
  ⟨g.real.trans h.real, g.mat.trans h.mat, fun i hi hi' => (g.eq i hi hi').trans (h.eq i hi hi')⟩

def makeChild (src dst : ℕ) := chain (copyArray src dst) (swapArray dst)

theorem makeChild_spec {src dst : ℕ} (h : Header s x n q B k r)
    (hs : src < 50) (hd : dst < 50) (hsrc : s.nat src = a) (hdst : s.nat dst = b)
    (ha : 60 ≤ a) (hb : 60 ≤ b) (hdisj : a+n ≤ b ∨ b+n ≤ a)
    (hr : 0 < r) (hrn : r+1 ≤ n) (hp : Entry n P) (ps : Stored s a P) :
    ∃ t, Runs e (makeChild src dst) s t (scanBound n 8 + 15) ∧ Stable s t b n ∧
      Stored t b (swapLast P (r+1)) := by
  obtain ⟨m,hm,sm,pm⟩ := Runs.copyArray (e := e) (by omega) hp.len h.bases.2.1 hs hd
    hsrc hdst ha hb hdisj ps
  have h5 := (sm.low hb (j := 5) (by decide)).trans h.child
  obtain ⟨t,ht,st,pt⟩ := Runs.swapArray (e := e) ((sm.low hb hd).trans hdst) hb h5 hr hrn hp.len pm
  exact ⟨t, hm.thenDo ht, sm.trans st, pt⟩

private def savePair (src : ℕ) :=
  chain (chain (assign 50 0) (assign 51 1))
    (branch 13 50 (copyArray src 3) (branch 13 51 (copyArray src 7) []))

def Saved (m : Memory) (n : ℕ) (P Q Z : List ℕ) :=
  Stored m (arrayBase n) P ∧ Stored m (arrayBase n+n+n) Q ∧ Stored m (arrayBase n+n+n+n) Z

private theorem savePair_spec {src v : ℕ} (h : Header s x n q B k r)
    (hn : 0 < n) (hp : Entry n P) (hq : Entry n Q) (hr : Entry n R) (hz : Entry n Z)
    (hsrc : s.nat src = a) (hslot : src = 4 ∨ src = 8)
    (ha : a = arrayBase n+n ∨ a = arrayBase n+n+n+n)
    (hv : s.nat 13 = v) (hs : Saved s n P Q Z) (hR : Stored s a R) :
    ∃ t, Runs e (savePair src) s t (2 + (scanBound n 8 + 4)) ∧ Header t x n q B k r ∧
      Saved t n (retain P Q R v).1 (retain P Q R v).2 Z := by
  have hb : 60 ≤ arrayBase n := by unfold arrayBase; omega
  let m := (s.put 50 0).put 51 1
  have init : Runs e (chain (assign 50 0) (assign 51 1)) s m 2 :=
    Runs.thenDo (Runs.assign _ _) (Runs.assign _ _)
  have hm : Header m x n q B k r :=
    (h.put (j := 50) (by decide) 0).put (j := 51) (by decide) 1
  have keep {b : ℕ} {T : List ℕ} (hb : 60 ≤ b) (ht : Stored s b T) : Stored m b T :=
    (ht.put hb (j := 50) (by decide) _).put hb (j := 51) (by decide) _
  have hp' := keep hb hs.1
  have hq' := keep (by omega) hs.2.1
  have hz' := keep (by omega) hs.2.2
  have hr' := keep (by omega) hR
  have hsrc' : m.nat src = a := by
    simp [m, Memory.put, show src ≠ 50 by omega, show src ≠ 51 by omega, hsrc]
  have h13 : m.nat 13 = v := by simp [m, Memory.put, hv]
  have h50 : m.nat 50 = 0 := by simp [m, Memory.put]
  have h51 : m.nat 51 = 1 := by simp [m, Memory.put]
  obtain ⟨_,top,ap,_,cp,_⟩ := hm.bases
  have hpl := hp.len
  have hql := hq.len
  have hzl := hz.len
  by_cases h0 : v = 0
  · obtain ⟨t,ht,st,pt⟩ := Runs.copyArray (e := e) hn hr.len top (by omega) (by decide)
      hsrc' ap (by omega) hb (by omega) hr'
    have hl : m.nat 13 ≤ m.nat 50 := by omega
    refine ⟨t, init.thenDo (Runs.weaken (ht.branchLeft _ hl) (by omega)), hm.stable st hb, ?_⟩
    simpa [retain, h0, Saved] using
      (show Saved t n R Q Z from ⟨pt, st.keep hq' (by omega) (by omega), st.keep hz' (by omega) (by omega)⟩)
  have hl : ¬m.nat 13 ≤ m.nat 50 := by omega
  by_cases h1 : v = 1
  · obtain ⟨t,ht,st,qt⟩ := Runs.copyArray (e := e) hn hr.len top (by omega) (by decide)
      hsrc' cp (by omega) (by omega) (by omega) hr'
    have hl' : m.nat 13 ≤ m.nat 51 := by omega
    refine ⟨t, init.thenDo (Runs.branchRight (ht.branchLeft [] hl') _ hl), hm.stable st (by omega), ?_⟩
    simpa [retain, h1, Saved] using
      (show Saved t n P R Z from ⟨st.keep hp' hb (by omega), qt, st.keep hz' (by omega) (by omega)⟩)
  have hl' : ¬m.nat 13 ≤ m.nat 51 := by omega
  refine ⟨m, init.thenDo (Runs.weaken (Runs.branchRight
    (Runs.branchRight Runs.skip _ hl') _ hl) (by omega)), hm, ?_⟩
  simpa [retain, h0, h1, Saved] using (show Saved m n P Q Z from ⟨hp',hq',hz'⟩)

end OMA.RegisterCode

namespace OMA.RegisterCode
open OMA.TriSearch

variable {s : Memory} {x n q k r a cost : ℕ} {B : ℝ} {e : Context}
    {P Q R Z : List ℕ} {f : RulingFn} {code : Code}

private def putPointers (src : ℕ) :=
  chain (assign 50 0) (chain (add 10 3 50) (chain (add 11 7 50) (add 12 src 50)))

def reduceTriple (code : Code) (src : ℕ) :=
  chain (putPointers src) (chain code (savePair src))

def tripleBound (n cost : ℕ) := 4 + (cost + (2 + (scanBound n 8 + 4)))

theorem reduceTriple_spec {src : ℕ} (hprog : SelectorRuns e code cost n q B f)
    (h : Header s x n q B k r) (hk : 1 ≤ k) (hkr : k < r) (hrn : r ≤ n)
    (hp : Entry n P) (hq : Entry n Q) (hr : Entry n R) (hz : Entry n Z)
    (hsrc : s.nat src = a) (hslot : src = 4 ∨ src = 8)
    (ha : a = arrayBase n+n ∨ a = arrayBase n+n+n+n)
    (hs : Saved s n P Q Z) (hR : Stored s a R) :
    let xy := asSelector f k r P Q R
    ∃ t, Runs e (reduceTriple code src) s t (tripleBound n cost) ∧
      Header t x n q B k r ∧ Saved t n xy.1 xy.2 Z := by
  have hb : 60 ≤ arrayBase n := by unfold arrayBase; omega
  have init : ∃ m, Runs e (putPointers src) s m 4 ∧ Header m x n q B k r ∧
      m.nat 10 = arrayBase n ∧ m.nat 11 = arrayBase n+n+n ∧ m.nat 12 = a ∧
      ∀ i, i < 10 ∨ 60 ≤ i → m.nat i = s.nat i := by
    refine ⟨_, Runs.thenDo (Runs.assign _ _) (Runs.thenDo (Runs.add _ _ _)
      (Runs.thenDo (Runs.add _ _ _) (Runs.add _ _ _))), ?_, ?_⟩
    · exact (((h.put (j := 50) (by decide) _).put (j := 10) (by decide) _).put
        (j := 11) (by decide) _).put (j := 12) (by decide) _
    · obtain ⟨_,_,pa,_,pc,_⟩ := h.bases
      simp [Memory.put, pa, pc, show src ≠ 50 by omega, show src ≠ 10 by omega,
        show src ≠ 11 by omega, hsrc]
      intro i hi
      simp [show i ≠ 50 by omega, show i ≠ 10 by omega, show i ≠ 11 by omega, show i ≠ 12 by omega]
  obtain ⟨m,hm,head,p10,p11,p12,keep⟩ := init
  have stored {b : ℕ} {T : List ℕ} (hb : 60 ≤ b) (ht : Stored s b T) : Stored m b T :=
    fun i hi => (keep _ (.inr (by omega))).trans (ht i hi)
  have sp := stored hb hs.1
  have sq := stored (by omega) hs.2.1
  have sr := stored (by omega) hR
  have sz := stored (by omega) hs.2.2
  obtain ⟨u, hu, ready, hv, same⟩ :=
    hprog m k r P Q R head.ready head.bases.1 head.bases.2.1 head.child head.prefixLen
      hk hkr hrn hp hq hr
      (by omega) (by omega) (by omega)
      (p10.symm ▸ sp) (p11.symm ▸ sq) (p12.symm ▸ sr)
  have lift {b : ℕ} {T : List ℕ} (hb : 60 ≤ b) (ht : Stored m b T) : Stored u b T :=
    fun i hi => (same _ (.inr (by omega))).trans (ht i hi)
  have hu' := head.transfer ready (fun i hi => same i (by omega))
  have huSrc := (same src (by omega)).trans ((keep src (by omega)).trans hsrc)
  obtain ⟨t,ht,head',hresult⟩ := savePair_spec (e := e) hu' (by omega) hp hq hr hz huSrc hslot ha hv
    ⟨lift hb sp, lift (by omega) sq, lift (by omega) sz⟩ (lift (by omega) sr)
  exact ⟨t, hm.thenDo (hu.thenDo ht), head', hresult⟩

end OMA.RegisterCode

/- PairStep -/

namespace OMA.RegisterCode
open OMA.TriSearch

variable {s : Memory} {x n q k r cost : ℕ} {B : ℝ} {e : Context}
    {f : RulingFn} {code : Code} {P Q R : List ℕ}

def PairStored (s : Memory) (n : ℕ) (xy : Slot) :=
  Stored s (arrayBase n) xy.1 ∧ Stored s (arrayBase n+n) xy.2

private def splitBoth := chain (makeChild 3 7) (makeChild 4 8)

private theorem splitBoth_spec (h : Header s x n q B k r) (hr : 1 < r) (hrn : r+1 ≤ n)
    (hp : Entry n P) (hq : Entry n Q) (ps : Stored s (arrayBase n) P)
    (qs : Stored s (arrayBase n+n) Q) :
    ∃ t, Runs e splitBoth s t ((scanBound n 8 + 15)+(scanBound n 8 + 15)) ∧
      Header t x n q B k r ∧ Saved t n P (swapLast P (r+1)) (swapLast Q (r+1)) ∧
      Stored t (arrayBase n+n) Q := by
  have hb : 60 ≤ arrayBase n := by unfold arrayBase; omega
  have h1 : 60 ≤ arrayBase n+n := by omega
  have h2 : 60 ≤ arrayBase n+n+n := by omega
  have h3 : 60 ≤ arrayBase n+n+n+n := by omega
  obtain ⟨_,_,pa,_,pc,_⟩ := h.bases
  obtain ⟨u,hu,su,cu⟩ := makeChild_spec (e := e) h (by decide) (by decide) pa pc hb
    h2 (.inl (Nat.le_add_right _ _)) (by omega) hrn hp ps
  have hpu := su.keep ps hb (.inl (by rw [hp.len]; exact Nat.le_add_right _ _))
  have hqu := su.keep qs h1 (.inl (by rw [hq.len]))
  have hu' := h.stable su h2
  obtain ⟨_,_,_,pb',_,pd'⟩ := hu'.bases
  obtain ⟨v,hv,sv,dv⟩ := makeChild_spec (e := e) hu' (by decide) (by decide) pb' pd'
    h1 h3 (.inl (Nat.le_add_right _ _)) (by omega) hrn hq hqu
  have hpv := sv.keep hpu hb (.inl (by rw [hp.len]; omega))
  have hqv := sv.keep hqu h1 (.inl (by rw [hq.len]; exact Nat.le_add_right _ _))
  have hcv := sv.keep cu h2 (.inl (by rw [(hp.swap hr hrn).len]))
  exact ⟨v, hu.thenDo hv, hu'.stable sv h3, ⟨hpv,hcv,dv⟩,hqv⟩

private theorem copyFinal_spec (h : Header s x n q B k r) (hn : 0 < n)
    (hp : Entry n P) (hq : Entry n Q) (hs : Saved s n P Q R) :
    ∃ t, Runs e (copyArray 7 4) s t (scanBound n 8) ∧
      Header t x n q B k r ∧ PairStored t n (P,Q) := by
  have hb : 60 ≤ arrayBase n := by unfold arrayBase; omega
  have h1 : 60 ≤ arrayBase n+n := by omega
  obtain ⟨_,top,_,pb,pc,_⟩ := h.bases
  obtain ⟨t,ht,st,pt⟩ := Runs.copyArray (e := e) hn hq.len top (by decide)
    (by decide) pc pb (by omega) h1 (.inr le_rfl) hs.2.1
  exact ⟨t, ht, h.stable st h1, st.keep hs.1 hb (.inl (by rw [hp.len])), pt⟩

private def secondReduction (code : Code) := chain (reduceTriple code 8) (copyArray 7 4)

private theorem second_spec {w : ℕ → ℕ → ℝ}
    (hprog : SelectorRuns e code cost n q B f) (hf : Sound n w (asSelector f))
    (h : Header s x n q B k r) (hk : 1 ≤ k) (hkr : k < r) (hrn : r ≤ n)
    (hp : Entry n P) (hq : Entry n Q) (hr : Entry n R) (hs : Saved s n P Q R) :
    ∃ t, Runs e (secondReduction code) s t (tripleBound n cost + scanBound n 8) ∧
      Header t x n q B k r ∧ PairStored t n (asSelector f k r P Q R) := by
  have hn : 0 < n := by omega
  obtain ⟨_,_,_,_,_,pd⟩ := h.bases
  obtain ⟨m,hm,hm',pm⟩ := reduceTriple_spec hprog h hk hkr hrn hp hq hr hr
    pd (by decide) (.inr rfl) hs hs.2.2
  have pick := hf k r hk hkr hrn P Q R hp hq hr
  obtain ⟨t,ht,head,pt⟩ := copyFinal_spec (e := e) hm' hn pick.1 pick.2.1 pm
  exact ⟨t, hm.thenDo ht, head, pt⟩

def stepPair (code : Code) :=
  chain splitBoth (chain (reduceTriple code 4) (secondReduction code))

def pairBound (n cost : ℕ) := (scanBound n 8 + 15 + (scanBound n 8 + 15)) +
    (tripleBound n cost + (tripleBound n cost + scanBound n 8))

theorem Runs.stepPair {w : ℕ → ℕ → ℝ} {xy : Slot}
    (hprog : SelectorRuns e code cost n q B f) (hf : Sound n w (asSelector f))
    (h : Header s x n q B k r) (hk : 1 ≤ k) (hkr : k < r) (hrn : r+1 ≤ n)
    (hp : Entry n xy.1) (hq : Entry n xy.2) (hs : PairStored s n xy) :
    ∃ t, Runs e (stepPair code) s t (pairBound n cost) ∧ Header t x n q B k r ∧
      PairStored t n (one (asSelector f) k r xy) := by
  have hr : 1 < r := by omega
  have hr' : r ≤ n := by omega
  have hc := hp.swap hr hrn
  have hd := hq.swap hr hrn
  obtain ⟨v,hv,hv',sv,qv⟩ := splitBoth_spec (e := e) h hr hrn hp hq hs.1 hs.2
  obtain ⟨_,_,_,pb,_,_⟩ := hv'.bases
  obtain ⟨m,hm,hm',pm⟩ := reduceTriple_spec hprog hv' hk hkr hr' hp hc hq hd
    pb (by decide) (.inl rfl) sv qv
  have pick := hf k r hk hkr hr' _ _ _ hp hc hq
  obtain ⟨t,ht,head,pt⟩ := second_spec hprog hf hm' hk hkr hr' pick.1 pick.2.1 hd pm
  exact ⟨t, hv.thenDo (hm.thenDo ht), head, pt⟩

end OMA.RegisterCode

/- OuterLoops -/

namespace OMA.RegisterCode

open OMA.TriSearch

variable {s : Memory} {x n q k r j cost : ℕ} {B : ℝ} {e : Context}
    {xy : Slot} {f : RulingFn} {code : Code} {w : ℕ → ℕ → ℝ}

private lemma PairStored.put (h : PairStored s n xy) {i : ℕ} (hi : i < 60) {v : ℕ} :
    PairStored (s.put i v) n xy :=
  ⟨h.1.put (by unfold arrayBase; omega) hi _, h.2.put (by unfold arrayBase; omega) hi _⟩

private lemma Header.decrease (h : Header s x n q B k (r+1)) :
    Header (s.put 5 (s.nat 5 - s.nat 47)) x n q B k r := by
  obtain ⟨ready,bases,orig,child,pref,top,unit,hnext⟩ := h
  constructor
  · simpa [Ready, Memory.put] using ready
  · simpa [Bases, Memory.put] using bases
  · simp [Memory.put, orig]
  · simp [Memory.put, child, unit]
  · simp [Memory.put, pref]
  · simp [Memory.put, top]
  · simp [Memory.put, unit]
  · simp [Memory.put, hnext]

private def innerLoop (code : Code) :=
  loop 48 5 (chain (stepPair code) (sub 5 5 47))

def innerBound (n cost : ℕ) := n * (pairBound n cost + 1 + 2) + 1

private lemma innerLoop_spec (hprog : SelectorRuns e code cost n q B f)
    (hf : Sound n w (asSelector f)) (h : Header s x n q B k (n-1))
    (hk : 1 ≤ k) (hr : k+1+j = n) (hp : Pair n w k n xy.1 xy.2) (hs : PairStored s n xy) :
    ∃ t, Runs e (innerLoop code) s t (innerBound n cost) ∧ Header t x n q B k k ∧
      PairStored t n (shrink (asSelector f) k j xy) := by
  let I := fun i (m : Memory) => i ≤ j ∧ Header m x n q B k (k+i) ∧
    ∃ z : Slot, Pair n w k (k+i+1) z.1 z.2 ∧ PairStored m n z ∧
      shrink (asSelector f) k i z = shrink (asSelector f) k j xy
  have init : I j s := by
    refine ⟨le_rfl, ?_, xy, ?_, hs, rfl⟩
    · rwa [show k+j = n-1 by omega]
    · rwa [show k+j+1 = n by omega]
  have done : ∀ m, I 0 m → ¬ m.nat 48 ≤ m.nat 5 := by
    rintro m ⟨_,hm,_⟩
    rw [hm.child, hm.next]; omega
  have step : ∀ i m, I (i+1) m → m.nat 48 ≤ m.nat 5 ∧
      ∃ t, Runs e (chain (stepPair code) (sub 5 5 47)) m t (pairBound n cost + 1) ∧
        I i t := by
    rintro i m ⟨hi, hm, z, hz, sz, hz'⟩
    have hrn : k+(i+1)+1 ≤ n := by omega
    have hkr : k < k+(i+1) := by omega
    obtain ⟨u,hu,head,pu⟩ := Runs.stepPair hprog hf hm hk hkr hrn hz.1 hz.2.1 sz
    refine ⟨by rw [hm.next,hm.child]; omega, _, hu.thenDo (Runs.sub 5 5 47),
      by omega, head.decrease, _, hf.one_ok (xy := z) hk hkr hrn hz, pu.put (by decide), ?_⟩
    rw [← hz', shrink, show k+1+i = k+i+1 by omega]
  obtain ⟨t,ht,_,head,z,_,pt,he⟩ := Runs.loopInv I init done step
  have hm := Nat.mul_le_mul_right (pairBound n cost + 1 + 2) (show j ≤ n by omega)
  refine ⟨t, ht.weaken (by unfold innerBound; omega), head, ?_⟩
  rw [← he]; exact pt

private def restart := chain (incr 6) (chain (incr 48) (sub 5 1 47))

private lemma restart_spec (h : Header s x n q B k k) (p : PairStored s n xy) :
    ∃ t, Runs e restart s t 5 ∧ Header t x n q B (k+1) (n-1) ∧ PairStored t n xy := by
  refine ⟨_, Runs.thenDo (Runs.incr _)
    (Runs.thenDo (Runs.incr _) (Runs.sub _ _ _)), ?_,
    ((p.put (i := 6) (by decide)).put (i := 48) (by decide)).put (i := 5) (by decide)⟩
  obtain ⟨ready,bases,orig,child,pref,top,unit,hnext⟩ := h
  have hn := bases.1
  constructor
  · simpa [Ready, Memory.put] using ready
  · simpa [Bases, Memory.put] using bases
  · simp [Memory.put, orig]
  · simp [Memory.put, hn, unit]
  · simp [Memory.put, pref]
  · simp [Memory.put, top]
  · simp [Memory.put, unit]
  · simp [Memory.put, hnext]

private def seed := chain (assign 6 1) (chain (assign 47 1)
  (chain (sub 46 2 47) (chain (assign 48 2) (sub 5 1 47))))

private lemma seed_spec (hr : Ready s n q B) (hb : Bases s n) (hp : PairStored s n xy) :
    ∃ t, Runs e seed s t 5 ∧ Header t (s.nat 0) n q B 1 (n-1) ∧ PairStored t n xy := by
  refine ⟨_, Runs.thenDo (Runs.assign _ _) (Runs.thenDo (Runs.assign _ _)
    (Runs.thenDo (Runs.sub _ _ _) (Runs.thenDo (Runs.assign _ _) (Runs.sub _ _ _)))), ?_,
    ((((hp.put (i := 6) (by decide)).put (i := 47) (by decide)).put (i := 46)
      (by decide)).put (i := 48) (by decide)).put (i := 5) (by decide)⟩
  have hn := hb.1
  have hn' := hb.2.1
  constructor
  · simpa [Ready, Memory.put] using hr
  · simpa [Bases, Memory.put] using hb
  · simp [Memory.put]
  · simp [Memory.put, hn]
  · simp [Memory.put]
  · simp [Memory.put, hn', Nat.sub_sub]
  · simp [Memory.put]
  · simp [Memory.put]

end OMA.RegisterCode

namespace OMA.RegisterCode

open OMA.TriSearch

def outerLoops (program : Code) := chain initArrays (chain seed
  (loop 6 46 (chain (innerLoop program) restart)))

def outerBound (n cost : ℕ) := initArraysBound n + (5 + (n*(innerBound n cost + 5 + 2) + 1))

theorem Runs.outerLoops {w : ℕ → ℕ → ℝ} {e : Context} {s : Memory} {cost n q : ℕ}
    {B : ℝ} {f : RulingFn} (program : Code) (hprog : SelectorRuns e program cost n q B f)
    (hs : Sound n w (asSelector f)) (hn : 3 ≤ n) (h : Ready s n q B) (hn' : s.nat 1 = n) :
    let xy := rounds (asSelector f) n (n-2) (List.range n,List.range n)
    ∃ t, Runs e (outerLoops program) s t (outerBound n cost) ∧ Ready t n q B ∧
      t.nat 0 = s.nat 0 ∧ Bases t n ∧ Stored t (arrayBase n) xy.1 ∧
      Stored t (arrayBase n+n) xy.2 := by
  let start : Slot := (List.range n, List.range n)
  let target := rounds (asSelector f) n (n-2) start
  let I := fun j (m : Memory) => j ≤ n-2 ∧ Header m (s.nat 0) n q B (n-1-j) (n-1) ∧
    ∃ z : Slot, Pair n w (n-1-j) n z.1 z.2 ∧ PairStored m n z ∧
      rounds (asSelector f) n j z = target
  obtain ⟨u,hu,bases,pa,pb,hr,hm,same⟩ := Runs.initArrays (e := e) (by omega) hn'
  have ready : Ready u n q B := by
    unfold Ready
    rw [hr,hm,same 9 (by decide) (by decide)]
    exact h
  obtain ⟨v,hv,head,stored⟩ := seed_spec (e := e) ready bases (xy := start) ⟨pa,pb⟩
  rw [same 0 (by decide) (by decide)] at head
  have init : I (n-2) v := by
    unfold I
    rw [show n-1-(n-2) = 1 by omega]
    exact ⟨le_rfl, head, start, root_pair w (by omega), stored, rfl⟩
  have done : ∀ m, I 0 m → ¬ m.nat 6 ≤ m.nat 46 := by
    rintro m ⟨_,hd,_⟩
    rw [hd.prefixLen, hd.top]; omega
  have step : ∀ j m, I (j+1) m → m.nat 6 ≤ m.nat 46 ∧
      ∃ t, Runs e (chain (innerLoop program) restart) m t (innerBound n cost + 5) ∧ I j t := by
    rintro j m ⟨hj, header, z, hz, sz, eq⟩
    have hk : 1 ≤ n-1-(j+1) := by omega
    have hr : n-1-(j+1)+1+(j+1) = n := by omega
    obtain ⟨l,hl,head',pl⟩ := innerLoop_spec hprog hs header hk hr hz sz
    obtain ⟨t,ht,head'',pt⟩ := restart_spec (e := e) head' pl
    have hp := hs.shrink_ok (j := j+1) (xy := z) hk hr.le (by rwa [hr])
    have hp' := hp.reset (by omega)
    have he : n-1-(j+1)+1 = n-1-j := by omega
    rw [he] at head'' hp'
    refine ⟨by rw [header.prefixLen, header.top]; omega, t, hl.thenDo ht, by omega,
      head'', _, hp', pt, ?_⟩
    rw [← eq, rounds, show n-2-j = n-1-(j+1) by omega]
  obtain ⟨t,ht,_,head',z,_,ps,he⟩ := Runs.loopInv I init done step
  have hmul := Nat.mul_le_mul_right (innerBound n cost + 5 + 2) (Nat.sub_le n 2)
  have final : PairStored t n target := by rw [← he]; exact ps
  exact ⟨t, hu.thenDo (hv.thenDo (ht.weaken (by omega))), head'.ready, head'.original,
    head'.bases, final⟩

end OMA.RegisterCode

/- Recovery -/

namespace OMA.RegisterCode

open OMA.S_mo_515627 OMA.TriSearch

def SelectorProgram (code : Bool → Bool → Code) : Prop :=
  ∀ (padded isEnd : Bool) (e : Context) (N : ℕ) (B : ℝ), 3 ≤ N →
    (if isEnd then validEndpoints e.oracle else validOracle e.oracle) → 12*N ≤ e.cap →
    SelectorRuns e (code padded isEnd) (1000000*(N+1)^4) N (if isEnd then 12*N-1 else 12*N)
      B (fun k r P Q R => ruling isEnd e.oracle N (matrices N k r B (activeW padded e) P Q R))

private def expense (n N m : ℕ) :=
  let b := 4 + scanBound m 17 + 12
  prepBound n + outerBound N (1000000*(N+1)^4) +
    (b+b+4+(writeOutputBound n+2)) + 7*n + 39

private lemma expense_bound {n N m x : ℕ} (hn : n ≤ x) (hN : N ≤ x) (hm : m ≤ x)
    (hx : 4 ≤ x) : expense n N m ≤ x^20 ∧ 12*N ≤ x^20 := by
  have one : 1 ≤ x := by omega
  have hpow (i : ℕ) (hi : i ≤ 6) : x^i ≤ x^6 := Nat.pow_le_pow_right one hi
  have h1 : x ≤ x^6 := by simpa using hpow 1 (by decide)
  have total : 100000000 * x^6 ≤ x^20 := by
    rw [show 20 = 14 + 6 by decide, pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by decide : 100000000 ≤ (4 : ℕ)^14)
      (Nat.pow_le_pow_left hx _))
  refine ⟨le_trans ?_ total, le_trans (by omega) total⟩
  calc
    expense n N m ≤ expense x x x := by
      simp only [expense, prepBound, outerBound, initArraysBound, innerBound, pairBound,
        tripleBound, scanBound, writeOutputBound]
      gcongr
    _ ≤ 100000000 * x^6 := by
      have h2 := hpow 2 (by decide)
      have h3 := hpow 3 (by decide)
      have h4 := hpow 4 (by decide)
      have h5 := hpow 5 (by decide)
      simp only [expense, prepBound, outerBound, initArraysBound, innerBound, pairBound,
        tripleBound, scanBound, writeOutputBound]
      ring_nf
      omega

private theorem solve_final {padded : Bool} {w : ℕ → ℕ → ℝ} {n : ℕ} {f : Selector}
    (hn : 3 ≤ n)
    (hs : Sound (n+padded.toNat)
      (if padded then dummy (undirected (clip n w)) else undirected (clip n w)) f) :
    let W := if padded then dummy (undirected (clip n w)) else undirected (clip n w)
    let T := solve f (n+padded.toNat) W
    (if padded then admissiblePath else admissibleTour) n (undirected w)
      (if padded then unpad T else T) := by
  cases padded with
  | false => exact tour_unclip (hs.solve_ok (by simp; omega))
  | true => exact path_unclip (Sound.solve_path (w := undirected (clip n w))
      (n := n) hs (by omega))

private theorem recover_mode {code : Bool → Bool → Code} (hc : SelectorProgram code)
    (padded isEnd : Bool) :
    recovery (if isEnd then validEndpoints else validOracle)
      (if padded then admissiblePath else admissibleTour) := by
  apply recovery_of_runs
    (chain (chain (prep padded isEnd) (outerLoops (code padded isEnd))) (chooseBest padded)) 20
  intro o ho n hn w
  let e := context n 20 w o
  let N := n + padded.toNat
  let B := scale n e.input
  let q := if isEnd then 12*N-1 else 12*N
  let f : RulingFn := fun k r P Q R =>
    ruling isEnd o N (matrices N k r B (activeW padded e) P Q R)
  have hN : 3 ≤ N := by unfold N; omega
  have hupper : N ≤ n+1 := by unfold N; cases padded <;> simp
  obtain ⟨hcost,hcap⟩ := expense_bound (n := n) (m := N-1) (by omega) hupper
    (by omega) (by omega)
  have valid : if isEnd then validEndpoints o else validOracle o := by
    cases isEnd <;> exact ho
  have hprog : SelectorRuns e (code padded isEnd) (1000000*(N+1)^4) N q B f :=
    hc padded isEnd e N B hN valid hcap
  have hw : ∀ i j, |activeW padded e i j| ≤ B := by
    intro i j
    change |(if padded then dummy (undirected (clip n w)) else undirected (clip n w)) i j| ≤
      scale n (clip n w)
    rw [scale_clip]
    exact scale_le padded i j
  have hs : Sound N (activeW padded e) (asSelector f) :=
    selectThree_sound (isEnd := isEnd) (o := o) hN valid (scale_pos n e.input) hw
  obtain ⟨u, ru, hu, h1, h9, hb, hd, hm⟩ := Runs.prep (e := e) (s := initial n)
    (n := n) padded isEnd (by omega) (by simp [initial])
  have ready : Ready u N q B :=
    ⟨h9,hb,hd,fun i j _ => by rw [hm]; rfl⟩
  obtain ⟨v, rv, _, hv, bases, hP, hQ⟩ := Runs.outerLoops _ hprog hs hN ready h1
  have ha := hs.rounds_ok (xy := (List.range N,List.range N)) (k := 1) (j := N-2)
    le_rfl (by omega) (root_pair (activeW padded e) (by omega))
  obtain ⟨t, rt, ht, hout⟩ := Runs.chooseBest (e := e) padded hn (hv.trans hu) bases
    ha.1 ha.2.1 hP hQ
  refine ⟨t, _, Runs.thenDo (Runs.thenDo ru rv) rt, ht, hcost, ?_⟩
  rw [hout]
  exact solve_final (padded := padded) (w := w) hn hs

theorem recover_all (code : Bool → Bool → Code) (h : SelectorProgram code) :
    recovery validEndpoints admissiblePath ∧ recovery validEndpoints admissibleTour ∧
      recovery validOracle admissibleTour :=
  ⟨recover_mode h true true, recover_mode h false true, recover_mode h false false⟩

end OMA.RegisterCode

theorem OMA.solution : type_of% @OMA.S_mo_515627.main := by
  exact OMA.RegisterCode.recover_all OMA.RegisterCode.decideTriple OMA.RegisterCode.run_triple
