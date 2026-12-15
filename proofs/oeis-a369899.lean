import OMAStatements.S_oeis_a369899

/-
OEIS A369899. Scott R. Shannon's permutation conjecture.
Credit: @Ho2ru

Thanks to @jaykobdetar for the prefix count, scaling-limit approach and
periodic-point analysis in the A369899 research note #2413691, which
also points to the related binary A370046 notes #2388631 and #2393208.
The statement was formalized by Sudharsan Rajendiran.
For the separate binary conjecture see also damred's PR #295929. We
learned of this filing after developing the decimal argument below.

If a number is missing, late sums avoid its decimal word. Rescale their
set by powers of ten. We obtain a closed limit with empty interior whose
gap lengths permute the gap starts. Positive suffixes survive in the
limit, and every gap length comes from deleting digits of its start.

We study one-sided accumulation at rational numbers by magnifying a
periodic tail. Ruling out carries links the successive mean fractional
parts. The remaining case of one nine per period is excluded by comparing
two accumulated endpoints. The terminating case requires an additional
argument using rescaled integer offsets.

Working back through predecessors now forces 1 to be accumulated from
the right. Finally, periodic streams must occur at all sufficiently late
scales. In the original sequence this forces visits to every sufficiently
large string of nines and hence a gap at 1, the contradiction.
-/

/- Base -/
section
open Filter Topology
noncomputable section
namespace Shannon

def Block (m x : ℕ) : Prop :=
  ∃ t r : ℕ, m = x / 10 ^ t % 10 ^ r

structure Greedy (S A : ℕ → ℕ) : Prop where
  start : S 0 = 0
  pos : ∀ n, 0 < A n
  succ : ∀ n, S (n+1) = S n + A n
  inj : Function.Injective A
  mem : ∀ n, 2 ≤ n → Block (A n) (S n)
  small : ∀ n, 2 ≤ n → ∀ m, 0 < m → Block m (S n) → m < A n → ∃ j < n, A j = m
  bound : ∀ᶠ n in atTop, 10 * A n ≤ S n

def Gap (H : Set ℝ) (x w : ℝ) : Prop :=
  0 < x ∧ 0 < w ∧ x ∈ H ∧ x+w ∈ H ∧ ∀ y ∈ H, x < y → x+w ≤ y

def XP (H : Set ℝ) (x : ℝ) : Prop := ∃ w, Gap H x w

def Scales (H : Set ℝ) : Prop :=
  ∀ x : ℝ, ∀ k : ℤ, x ∈ H ↔ x * 10^k ∈ H

def Tails (H : Set ℝ) : Prop :=
  ∀ x ∈ H, ∀ (k : ℤ) (c : ℕ), 0 < x - c * (10:ℝ)^k →
    x - c * (10:ℝ)^k < 10^k → x - c * (10:ℝ)^k ∈ H

def TermD (x : ℝ) : Prop := ∃ n : ℕ, ∃ k : ℤ, x = n * (10:ℝ)^k

def PureAt (x w : ℝ) : Prop := ∃ n : ℕ, 0 < n ∧ w = x / 10^n

def Large (S A : ℕ → ℕ) (B n : ℕ) : Prop := S n < B * A n

structure Links (S A : ℕ → ℕ) : Prop where
  fwd : ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, Large S A (10^r) n →
    ∃ k, n < k ∧ Large S A (10^r) k ∧ S k / 10^r = A n
  bwd : ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, Large S A (10^r) n →
    ∃ k, k < n ∧ Large S A (10^r) k ∧ S n / 10^r = A k
  lower : ∀ r : ℕ, 0 < r → ∀ᶠ n in atTop, Large S A (10^r) n →
    S n + A n < 10^r * (A n + 1)

end Shannon
end
end

/- DigDefs -/
section
open Filter Topology
noncomputable section
namespace Shannon

def DigCut (x w : ℝ) : Prop :=
  ∃ (t : ℕ) (q : ℤ) (c : ℕ), w = (x - c * (10:ℝ)^q) / 10^t ∧
    x - c * (10:ℝ)^q ≤ 10^q

def Mark (H : Set ℝ) (r : ℕ) (x : ℝ) : Prop :=
  ∃ w, Gap H x w ∧ x < 10^r * w

def CyclicD (x : ℝ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ k : ℤ, ∃ u : ℕ,
    x * (10:ℝ)^k * (10^p - 1) = u ∧ 0 < x * (10:ℝ)^k ∧ x * (10:ℝ)^k < 1

structure CycleData (H : Set ℝ) : Prop where
  scales : Scales H
  form : ∀ x w, Gap H x w → DigCut x w
  short : ∀ x w, Gap H x w → 10*w ≤ x
  finite : ∀ r, {x : ℝ | 1 ≤ x ∧ x < 10 ∧ Mark H r x}.Finite
  preserve : ∀ r x w, Gap H x w → (Mark H r x ↔ Mark H r w)
  unique : ∀ x y w, Gap H x w → Gap H y w → x = y

end Shannon
end
end

/- World -/
section
open Filter Topology
noncomputable section
namespace Shannon

def FromL (H : Set ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ H, x-ε < y ∧ y < x

def FromR (H : Set ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ H, x < y ∧ y < x+ε

def Earlier (H : Set ℝ) : Prop :=
  ∀ x w, Gap H x w → ∀ (k : ℤ) (c t : ℕ), 0 < x-c*(10:ℝ)^k →
    x-c*(10:ℝ)^k < 10^k → (x-c*(10:ℝ)^k)/10^t < w →
      ∃ z, Gap H z ((x-c*(10:ℝ)^k)/10^t) ∧ z+(x-c*(10:ℝ)^k)/10^t ≤ x

structure World (H : Set ℝ) : Prop extends CycleData H where
  closed : IsClosed H
  meets : ∀ {x : ℝ}, 0 < x → ∃ y ∈ H, x ≤ y ∧ y ≤ 2*x
  hole : ∀ {a b : ℝ}, 0 < a → a < b → ∃ x, a < x ∧ x < b ∧ x ∉ H
  near : ∀ {x ε : ℝ}, 0 < x → x ∈ H → 0 < ε → ∃ y, XP H y ∧ x ≤ y ∧ y < x+ε
  tails : Tails H
  earlier : Earlier H

end Shannon
end
end

/- machine.LimDefs -/
section
open Filter Topology
noncomputable section
namespace Shannon

def scaled (S : ℕ → ℕ) (j n : ℕ) : ℝ := (S n : ℝ) / 10^j

def Avoid (S : ℕ → ℕ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧
    ∀ᶠ j in atTop, ∀ n, scaled S j n ∉ Set.Ioo c d

structure LocalLim (S j : ℕ → ℕ) (H : Set ℝ) : Prop where
  top : Tendsto j atTop atTop
  closed : IsClosed H
  approx : ∀ x ∈ H, ∃ n : ℕ → ℕ, Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x)
  upper : ∀ (φ n : ℕ → ℕ) (x : ℝ), Tendsto φ atTop atTop →
    Tendsto (fun i => scaled S (j (φ i)) (n i)) atTop (𝓝 x) → x ∈ H

end Shannon
end
end

/- machine.Compact -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {S A j : ℕ → ℕ} {H : Set ℝ}

def SDist (S : ℕ → ℕ) (j : ℕ) (x : ℝ) := Metric.infDist x (Set.range (scaled S j))

lemma sdist_lip (S : ℕ → ℕ) (k : ℕ) (x y : ℝ) :
    dist (SDist S k x) (SDist S k y) ≤ dist x y := by
  simpa [SDist] using (Metric.lipschitz_infDist_pt (Set.range (scaled S k))).dist_le_mul x y

lemma local_of_dist (ht : Tendsto j atTop atTop) (d : ℝ → ℝ)
    (hd : ∀ x, Tendsto (fun i => SDist S (j i) x) atTop (𝓝 (d x))) :
    LocalLim S j {x | d x = 0} := by
  refine ⟨ht, ?_, ?_, ?_⟩
  · have hc : LipschitzWith 1 d := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa using (le_of_tendsto ((hd x).dist (hd y))
        (Eventually.of_forall fun i => sdist_lip S (j i) x y))
    exact isClosed_eq hc.continuous continuous_const
  · intro x hx
    change d x = 0 at hx
    have ha (i : ℕ) : ∃ n, dist x (scaled S (j i) n) <
        SDist S (j i) x + 1/((i:ℝ)+1) := by
      obtain ⟨_, ⟨n, rfl⟩, h⟩ := (Metric.infDist_lt_iff
        (Set.range_nonempty (scaled S (j i)))).mp
        (show SDist S (j i) x < SDist S (j i) x + 1/((i:ℝ)+1) by simpa using (show 0 < 1/(↑i+1:ℝ) by positivity))
      exact ⟨n,h⟩
    choose n hn using ha
    refine ⟨n, Metric.tendsto_nhds.mpr ?_⟩
    intro ε hε
    have hv := (hd x).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [hx, zero_add] at hv
    filter_upwards [hv.eventually (gt_mem_nhds hε)] with i hi
    rw [dist_comm]
    exact (hn i).trans hi
  · intro φ n x hφ hx
    change d x = 0
    refine le_antisymm ?_ (ge_of_tendsto (hd x) (Eventually.of_forall fun _ => Metric.infDist_nonneg))
    have hv := tendsto_iff_dist_tendsto_zero.mp hx
    refine le_of_tendsto_of_tendsto ((hd x).comp hφ) hv (Eventually.of_forall fun i => ?_)
    dsimp only [Function.comp_apply]
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem (Set.mem_range_self (n i))

lemma extract_local (h0 : S 0 = 0) (ht : Tendsto j atTop atTop) :
    ∃ H φ, StrictMono φ ∧ LocalLim S (j ∘ φ) H := by
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq ℝ
  let f : ℕ → ℕ → ℝ := fun i k => SDist S (j i) (q k)
  have hb : ∀ i k, f i k ∈ Set.Icc 0 (dist (q k) 0) := by
    intro i k
    refine ⟨Metric.infDist_nonneg, Metric.infDist_le_dist_of_mem ⟨0, ?_⟩⟩
    simp [scaled, h0]
  obtain ⟨v, _, φ, hm, hv⟩ :=
    (isCompact_pi_infinite fun k => isCompact_Icc).tendsto_subseq hb
  have hh (x : ℝ) : ∃ y, Tendsto (fun i => SDist S (j (φ i)) x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp hq x (ε/3) (by positivity)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp
      ((tendsto_pi_nhds.mp hv k).cauchySeq) (ε/3) (by positivity)
    refine ⟨N, fun m h₁ n h₂ => ?_⟩
    have hmn : dist (SDist S (j (φ m)) (q k)) (SDist S (j (φ n)) (q k)) < ε/3 :=
      hN m h₁ n h₂
    apply lt_of_le_of_lt (dist_triangle _ (SDist S (j (φ m)) (q k)) _)
    have h₃ := sdist_lip S (j (φ m)) x (q k)
    have h₄ := sdist_lip S (j (φ n)) (q k) x
    rw [dist_comm (q k)] at h₄
    linarith [dist_triangle (SDist S (j (φ m)) (q k)) (SDist S (j (φ n)) (q k))
      (SDist S (j (φ n)) x)]
  choose d hd using hh
  exact ⟨_, φ, hm, local_of_dist (ht.comp hm.tendsto_atTop) d hd⟩


lemma LocalLim.inner (L : LocalLim S j H) (K : Set ℝ) (hK : IsCompact K)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ K, x ∈ H → ∃ n, dist (scaled S (j i) n) x < ε := by
  by_contra bad
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  push Not at h
  choose x hx hH hx' using h
  obtain ⟨y, _, ψ, hψ, hy⟩ := hK.tendsto_subseq hx
  obtain ⟨n, hn⟩ := L.approx y
    (L.closed.mem_of_tendsto hy (Eventually.of_forall fun i => hH (ψ i)))
  have hh := (hn.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).dist hy
  rw [dist_self] at hh
  exact he.not_ge (ge_of_tendsto hh (Eventually.of_forall fun i => hx' (ψ i) _))

lemma LocalLim.outer (L : LocalLim S j H) (K : Set ℝ) (hK : IsCompact K)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n, scaled S (j i) n ∈ K → ∃ y ∈ H, dist (scaled S (j i) n) y < ε := by
  by_contra bad
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  push Not at h
  choose n hn hn' using h
  obtain ⟨y, _, ψ, hψ, hy⟩ := hK.tendsto_subseq hn
  have hY := L.upper (φ ∘ ψ) (n ∘ ψ) y (hφ.tendsto_atTop.comp hψ.tendsto_atTop) hy
  exact he.not_ge (ge_of_tendsto (tendsto_iff_dist_tendsto_zero.mp hy)
    (Eventually.of_forall fun i => hn' (ψ i) y hY))

end Shannon
end
end

/- switch.Links -/
section
open Filter
noncomputable section
namespace Shannon

/-- A regressive injection on a tail of a subset of ℕ has cofinite image there. -/
theorem eventualLinks {P : ℕ → Prop} {R : ℕ → ℕ → Prop}
    (h : ∀ᶠ n in atTop, P n → (∃ j < n, P j ∧ R j n) ∧
      ∀ m, n < m → P m → ∀ j, R j n → ¬ R j m) :
    ∀ᶠ j in atTop, P j → ∃ n, j < n ∧ P n ∧ R j n := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let bad : Set ℕ := {j | P j ∧ ¬ ∃ n, j < n ∧ P n ∧ R j n}
  have hb : bad.Finite := by
    by_contra hn
    obtain ⟨t,ht,hc⟩ := Set.Infinite.exists_subset_card_eq hn (N+1)
    let U := (Finset.range (t.sup id + 1)).filter P
    let V := U \ Finset.range N
    have v : ∀ n ∈ V, P n ∧ N ≤ n ∧ n ≤ t.sup id := by
      simp only [V, U, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
      rintro n ⟨⟨h1,h2⟩,h3⟩
      exact ⟨h2,by omega,by omega⟩
    have ex : ∀ n, ∃ j, n ∈ V → j < n ∧ P j ∧ R j n := by
      intro n
      by_cases a : n ∈ V
      · obtain ⟨j,hj⟩ := (hN n (v n a).2.1 (v n a).1).1
        exact ⟨j, fun _ => hj⟩
      · exact ⟨0,fun q => (a q).elim⟩
    choose f hf using ex
    have aux {m n : ℕ} (a : m ∈ V) (b : n ∈ V) (lt : m < n) : f m ≠ f n := by
      intro eq
      exact (hN m (v m a).2.1 (v m a).1).2 n lt (v n b).1 (f m)
        (hf m a).2.2 (eq.symm ▸ (hf n b).2.2)
    have inj : Set.InjOn f (↑V : Set ℕ) := by
      intro m a n b eq
      rcases lt_trichotomy m n with l | e | l
      · exact (aux a b l eq).elim
      · exact e
      · exact (aux b a l eq.symm).elim
    have dis : Disjoint (V.image f) t := by
      rw [Finset.disjoint_left]
      intro j hj htj
      obtain ⟨n,a,rfl⟩ := Finset.mem_image.1 hj
      exact (ht htj).2 ⟨n,(hf n a).1,(v n a).1,(hf n a).2.2⟩
    have sub : V.image f ∪ t ⊆ U := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range]
      rcases Finset.mem_union.1 hj with h1 | h2
      · obtain ⟨n,a,rfl⟩ := Finset.mem_image.1 h1
        exact ⟨Nat.lt_succ_of_le ((hf n a).1.le.trans (v n a).2.2),(hf n a).2.1⟩
      · exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) h2),(ht h2).1⟩
    have sub' : U ⊆ V ∪ Finset.range N := by
      intro n hn'
      by_cases h' : n ∈ Finset.range N
      · exact Finset.mem_union_right _ h'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hn',h'⟩)
    have le := ((Finset.card_le_card sub).trans (Finset.card_le_card sub')).trans
      (Finset.card_union_le _ _)
    rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj,
      Finset.card_range,hc] at le
    omega
  obtain ⟨k,hk⟩ := hb.bddAbove
  filter_upwards [eventually_gt_atTop k] with j hj p
  by_contra h'
  exact hj.not_ge (hk (show j ∈ bad from ⟨p,h'⟩))

namespace Greedy
variable {S A : ℕ → ℕ} (g : Greedy S A)
include g

theorem linkMono : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [g.succ]
  exact Nat.lt_add_of_pos_right (g.pos n)

theorem linkIndex (n : ℕ) : n ≤ S n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [g.succ]
    exact Nat.add_le_add ih (g.pos n)

omit g in
theorem prefixBlock (x r : ℕ) : Block (x / 10 ^ r) x := by
  refine ⟨r,x / 10^r, (Nat.mod_eq_of_lt ?_).symm⟩
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)

theorem linkBack (r : ℕ) :
    ∀ᶠ n in atTop, Large S A (10^r) n →
      (∃ j < n, Large S A (10^r) j ∧ S n / 10^r = A j) ∧
      ∀ m, n < m → Large S A (10^r) m → ∀ j, S n / 10^r = A j → S m / 10^r ≠ A j := by
  filter_upwards [eventually_ge_atTop (10^r * 10^r + 2)] with n hn h
  have hB : 0 < 10^r := Nat.pow_pos (by decide)
  have hsn := g.linkIndex n
  have hp : 10^r ≤ S n / 10^r := (Nat.le_div_iff_mul_le hB).2 (by omega)
  have hd : S n / 10^r < A n := (Nat.div_lt_iff_lt_mul hB).2 (by
    rw [Nat.mul_comm]; exact h)
  constructor
  · obtain ⟨j,hj,he⟩ := g.small n (by omega) _ (hB.trans_le hp) (prefixBlock _ _) hd
    refine ⟨j,hj,?_,he.symm⟩
    have hl := g.linkMono.monotone (show j+1 ≤ n from hj)
    rw [g.succ] at hl
    have ht := Nat.lt_mul_div_succ (S n) hB
    rw [Nat.mul_add, Nat.mul_one, ← he] at ht
    unfold Large
    omega
  · intro m hm _ j he hu
    have hl := g.linkMono.monotone (show n+1 ≤ m from hm)
    rw [g.succ] at hl
    have ht := Nat.lt_mul_div_succ (S m) hB
    rw [Nat.mul_add, Nat.mul_one, hu, ← he, Nat.mul_comm] at ht
    have := Nat.div_mul_le_self (S n) (10^r)
    omega

theorem links : Links S A := by
  have hf (r : ℕ) : ∀ᶠ n in atTop, Large S A (10^r) n →
      ∃ k, n < k ∧ Large S A (10^r) k ∧ S k / 10^r = A n :=
    eventualLinks (R := fun n k => S k / 10^r = A n) (g.linkBack r)
  refine ⟨fun r _ => hf r,fun r _ => (g.linkBack r).mono fun _ h l => (h l).1,?_⟩
  intro r _
  filter_upwards [hf r] with n hn h
  obtain ⟨k,hk,_,he⟩ := hn h
  have hl := g.linkMono.monotone (show n+1 ≤ k from hk)
  rw [g.succ] at hl
  have ht := Nat.lt_mul_div_succ (S k) (show 0 < 10^r from by positivity)
  rw [he] at ht
  exact hl.trans_lt ht


theorem blockSep (r : ℕ) (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ x y, Block x (S n) → Block y (S n) →
      x < y → y < A n → S n < 10^r * x → (10^r+1)*x < 10^r*(y+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (g.links.fwd r hr)
  filter_upwards [eventually_ge_atTop (10^r * S N + 2)] with n hn x y hx hy lt ha hb
  have hsn := g.linkIndex n
  have hpos : 0 < x := Nat.pos_of_ne_zero (by intro e; rw [e, Nat.mul_zero] at hb; omega)
  obtain ⟨i,hi,ei⟩ := g.small n (by omega) _ hpos hx (lt.trans ha)
  obtain ⟨j,hj,ej⟩ := g.small n (by omega) _ (hpos.trans lt) hy ha
  have aux {l : ℕ} (hl : l < n) (he : x ≤ A l) :
      N ≤ l ∧ Large S A (10^r) l := by
    have ht := hb.trans_le (Nat.mul_le_mul_left _ he)
    refine ⟨?_,(g.linkMono hl).trans ht⟩
    by_contra! hh
    have hs := g.linkMono.monotone (show l+1 ≤ N from hh)
    rw [g.succ] at hs
    have := Nat.mul_le_mul_left (10^r) (show A l ≤ S N by omega)
    omega
  obtain ⟨hin,hi'⟩ := aux hi ei.ge
  obtain ⟨hjn,hj'⟩ := aux hj (lt.le.trans ej.ge)
  obtain ⟨u,_,hu,eu⟩ := hN i hin hi'
  obtain ⟨v,_,_,ev⟩ := hN j hjn hj'
  rw [ei] at eu
  rw [ej] at ev
  have hB : 0 < 10^r := by positivity
  have h1 := Nat.div_mul_le_self (S u) (10^r)
  rw [eu,Nat.mul_comm] at h1
  have h2 := Nat.lt_mul_div_succ (S v) hB
  rw [ev] at h2
  have huv : u < v := by
    by_contra! ge
    have g' := Nat.div_le_div_right (c := 10^r) (g.linkMono.monotone ge)
    omega
  have le := g.linkMono.monotone (show u+1 ≤ v from huv)
  rw [g.succ] at le
  have a : x < A u := by
    rw [← eu, Nat.div_lt_iff_lt_mul hB, Nat.mul_comm]
    exact hu
  rw [Nat.add_mul, Nat.one_mul]
  omega

end Greedy
end Shannon
end
end

/- machine.Limits -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {S A j n : ℕ → ℕ} {H : Set ℝ} {x w : ℝ}

lemma Greedy.smono (g : Greedy S A) (k : ℕ) : StrictMono (scaled S k) := by
  intro u v h
  exact (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<10^k)).mpr (by exact_mod_cast g.linkMono h)

lemma Greedy.snext (g : Greedy S A) (k i : ℕ) :
    scaled S k (i+1) = scaled S k i + scaled A k i := by
  simp [scaled, g.succ, add_div]

lemma Greedy.bracket (g : Greedy S A) (k : ℕ) (hx : 0 < x) :
    ∃ n, scaled S k n ≤ x ∧ x < scaled S k (n+1) := by
  have h : ∃ n, x < scaled S k n :=
    ((((tendsto_natCast_atTop_atTop (R := ℝ)).comp g.linkMono.tendsto_atTop).atTop_div_const
      (by positivity : (0:ℝ) < 10^k)).eventually_gt_atTop x).exists
  have hp := Nat.find_spec h
  cases e : Nat.find h with
  | zero =>
    rw [e] at hp
    simp [scaled, g.start] at hp
    exact (hx.not_ge hp.le).elim
  | succ k =>
    refine ⟨k, le_of_not_gt (Nat.find_min h (show k < Nat.find h by omega)), ?_⟩
    rwa [e] at hp

lemma scaled_top {f : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (h : ∀ᶠ i in atTop, x < scaled f (j i) (n i)) (hx : 0 < x) : Tendsto n atTop atTop := by
  apply tendsto_atTop.2
  intro k
  let C := (Finset.range k).sup f
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).comp hj).const_div_atTop (C:ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds hx), h] with i hi hi'
  by_contra! hlt
  have hC : f (n i) ≤ C := Finset.le_sup (f := f) (Finset.mem_range.mpr hlt)
  exact (not_le_of_gt (hi.trans hi')) (div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity))

lemma scaled_top_of_limit {f : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (h : Tendsto (fun i => scaled f (j i) (n i)) atTop (𝓝 x)) (hx : 0 < x) :
    Tendsto n atTop atTop :=
  scaled_top hj (h.eventually (lt_mem_nhds (show x/2 < x by linarith))) (by positivity)

namespace LocalLim

lemma subseq (L : LocalLim S j H) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    LocalLim S (j ∘ φ) H := by
  refine ⟨L.top.comp hφ, L.closed, ?_, fun ψ t y hψ => L.upper (φ ∘ ψ) t y (hφ.comp hψ)⟩
  intro x hx
  obtain ⟨u, hu⟩ := L.approx x hx
  exact ⟨u ∘ φ, hu.comp hφ⟩

lemma absent (L : LocalLim S j H) {K : Set ℝ} (hK : IsCompact K)
    (hn : ∀ y ∈ K, y ∉ H) : ∀ᶠ i in atTop, ∀ n, scaled S (j i) n ∉ K := by
  by_contra bad
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  push Not at h
  choose u hu using h
  obtain ⟨y,hy,ψ,hψ,ht⟩ := hK.tendsto_subseq hu
  exact hn y hy (L.upper (φ ∘ ψ) (u ∘ ψ) y (hφ.tendsto_atTop.comp hψ.tendsto_atTop) ht)

lemma gap (L : LocalLim S j H) (g : Greedy S A)
    (_hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x))
    (ha : Tendsto (fun i => scaled A (j i) (n i)) atTop (𝓝 w))
    (hx : 0 < x) (hw : 0 < w) : Gap H x w := by
  have ht : Tendsto (fun i => scaled S (j i) (n i + 1)) atTop (𝓝 (x+w)) := by
    simpa only [g.snext] using hs.add ha
  refine ⟨hx, hw, L.upper id n x tendsto_id hs, L.upper id _ _ tendsto_id ht, ?_⟩
  intro y hy hxy
  by_contra! hy'
  obtain ⟨u,hu⟩ := L.approx y hy
  obtain ⟨i, hi, hi'⟩ := ((hs.eventually_lt hu hxy).and (hu.eventually_lt ht hy')).exists
  have hi₁ := (g.smono (j i)).lt_iff_lt.mp hi
  have hi₂ := (g.smono (j i)).lt_iff_lt.mp hi'
  omega

lemma realize (L : LocalLim S j H) (g : Greedy S A) (h : Gap H x w) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x) ∧
      Tendsto (fun i => scaled A (j i) (n i)) atTop (𝓝 w) := by
  obtain ⟨hx,hw,hh,ht,hr⟩ := h
  let m := x + w/2
  have hm : x < m := by unfold m; linarith
  have hm' : m < x+w := by unfold m; linarith
  choose n hn hn' using fun i => g.bracket (j i) (hx.trans hm)
  have hs : Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨u,hu⟩ := L.approx x hh
      filter_upwards [hu.eventually (lt_mem_nhds hb), hu.eventually (gt_mem_nhds hm)] with i hi hi'
      have he := (g.smono (j i)).lt_iff_lt.mp (hi'.trans (hn' i))
      exact hi.trans_le ((g.smono _).monotone (Nat.le_of_lt_succ he))
    · intro b hb
      have hnH : ∀ y ∈ Set.Icc b m, y ∉ H := by
        rintro y ⟨h₁,h₂⟩ hy
        exact hm'.not_ge ((hr y hy (hb.trans_le h₁)).trans h₂)
      filter_upwards [L.absent isCompact_Icc hnH] with i hi
      exact lt_of_not_ge fun hl => hi (n i) ⟨hl,hn i⟩
  have hv : Tendsto (fun i => scaled S (j i) (n i+1)) atTop (𝓝 (x+w)) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro b hb
      have hnH : ∀ y ∈ Set.Icc m b, y ∉ H := by
        rintro y ⟨h₁,h₂⟩ hy
        exact hb.not_ge ((hr y hy (hm.trans_le h₁)).trans h₂)
      filter_upwards [L.absent isCompact_Icc hnH] with i hi
      exact lt_of_not_ge fun hl => hi (n i+1) ⟨(hn' i).le,hl⟩
    · intro b hb
      obtain ⟨u,hu⟩ := L.approx (x+w) ht
      filter_upwards [hu.eventually (gt_mem_nhds hb), hu.eventually (lt_mem_nhds hm')] with i hi hi'
      have he := (g.smono (j i)).lt_iff_lt.mp ((hn i).trans_lt hi')
      exact lt_of_le_of_lt ((g.smono _).monotone he) hi
  refine ⟨n, scaled_top_of_limit L.top hs hx, hs, ?_⟩
  simpa only [g.snext, add_sub_cancel_left] using hv.sub hs

end LocalLim
end Shannon
end
end

/- machine.Geometry -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {S A j n : ℕ → ℕ} {H : Set ℝ} {x w : ℝ}

lemma Greedy.late_bound (g : Greedy S A) (hj : ℕ → ℕ) (ht : Tendsto n atTop atTop) :
    ∀ᶠ i in atTop, 10 * scaled A (hj i) (n i) ≤ scaled S (hj i) (n i) := by
  filter_upwards [ht.eventually g.bound] with i hi
  unfold scaled
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)

namespace LocalLim

lemma meets (L : LocalLim S j H) (g : Greedy S A) (hx : 0 < x) :
    ∃ y ∈ H, x ≤ y ∧ y ≤ 2*x := by
  choose u hu hv using fun i => g.bracket (j i) hx
  have htop : Tendsto u atTop atTop := by
    have h := scaled_top (n := fun i => u i+1) L.top (Eventually.of_forall hv) hx
    apply tendsto_atTop.2
    intro k
    filter_upwards [h.eventually_ge_atTop (k+1)] with i hi
    exact Nat.le_of_succ_le_succ hi
  have hb : ∀ᶠ i in atTop, scaled S (j i) (u i+1) ∈ Set.Icc x (2*x) := by
    filter_upwards [g.late_bound j htop] with i hi
    refine ⟨(hv i).le, ?_⟩
    rw [g.snext]
    linarith [hu i]
  obtain ⟨y,hy,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  exact ⟨y, L.upper φ (fun i => u (φ i)+1) y hφ.tendsto_atTop ht, hy⟩

lemma short (L : LocalLim S j H) (g : Greedy S A) (x w : ℝ)
    (h : Gap H x w) : 10*w ≤ x := by
  obtain ⟨u,ht,hs,ha⟩ := L.realize g h
  exact le_of_tendsto_of_tendsto (ha.const_mul 10) hs (g.late_bound j ht)

lemma hole (L : LocalLim S j H) (av : Avoid S) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ x, a < x ∧ x < b ∧ x ∉ H := by
  obtain ⟨c,d,hc,hcd,hd,h⟩ := av a b ha hab
  obtain ⟨x,hx,hx'⟩ := exists_between hcd
  refine ⟨x,hc.trans hx,hx'.trans hd,fun hm => ?_⟩
  obtain ⟨u,hu⟩ := L.approx x hm
  obtain ⟨i,hi,hi'⟩ := ((L.top.eventually h).and (hu.eventually (Ioo_mem_nhds hx hx'))).exists
  exact hi (u i) hi'

lemma near (L : LocalLim S j H) (g : Greedy S A) (av : Avoid S) (hx : 0 < x)
    (hm : x ∈ H) {ε : ℝ} (he : 0 < ε) : ∃ y, XP H y ∧ x ≤ y ∧ y < x+ε := by
  obtain ⟨z,h₁,h₂,hz⟩ := L.hole av hx (lt_add_of_pos_right x he)
  obtain ⟨u,hu,hzu,_⟩ := L.meets g (hx.trans h₁)
  let a := H ∩ Set.Iic z
  let b := H ∩ Set.Ici z
  have ha : a.Nonempty := ⟨x,hm,h₁.le⟩
  have hb : b.Nonempty := ⟨u,hu,hzu⟩
  have hA : BddAbove a := ⟨z,fun _ h => h.2⟩
  have hB : BddBelow b := ⟨z,fun _ h => h.2⟩
  have hy : sSup a ∈ a := (L.closed.inter isClosed_Iic).csSup_mem ha hA
  have ht : sInf b ∈ b := (L.closed.inter isClosed_Ici).csInf_mem hb hB
  have ht' : z < sInf b := lt_of_le_of_ne ht.2 fun e => hz (e.symm ▸ ht.1)
  have hy' : sSup a ≤ z := hy.2
  have hxy : x ≤ sSup a := le_csSup hA ⟨hm,h₁.le⟩
  refine ⟨sSup a, ⟨sInf b-sSup a, hx.trans_le hxy, sub_pos.mpr (hy'.trans_lt ht'), hy.1, ?_, ?_⟩,
    hxy, hy'.trans_lt h₂⟩
  · simpa using ht.1
  · intro t htm hyt
    have hzt : z < t := lt_of_not_ge fun h => hyt.not_ge (le_csSup hA ⟨htm,h⟩)
    simpa using (csInf_le hB (show t ∈ b from ⟨htm,hzt.le⟩))

end LocalLim
end Shannon
end
end

/- machine.Mark -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {S A j n k : ℕ → ℕ} {H : Set ℝ} {x w : ℝ} {r : ℕ}

lemma scale_rem_bounds {s a : ℕ} (e : s / 10^r = a) (i : ℕ) :
    10^r * ((a:ℝ) / 10^i) ≤ (s:ℝ) / 10^i ∧
    (s:ℝ) / 10^i ≤ 10^r * ((a:ℝ) / 10^i) + 10^r / 10^i := by
  subst a
  rw [← mul_div_assoc, ← add_div]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.mul_div_le s (10^r)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have h := Nat.lt_mul_div_succ s (show 0 < 10^r by positivity)
    rw [mul_add, mul_one] at h
    exact_mod_cast h.le

lemma large_scaled (i m : ℕ) :
    Large S A (10^r) m ↔ scaled S i m < 10^r * scaled A i m := by
  unfold Large scaled
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)]
  norm_cast

lemma tendsto_scaled_iff (hj : Tendsto j atTop atTop)
    (he : ∀ᶠ i in atTop, S (k i) / 10^r = A (n i)) :
    Tendsto (fun i => scaled S (j i) (k i)) atTop (𝓝 (10^r * w)) ↔
    Tendsto (fun i => scaled A (j i) (n i)) atTop (𝓝 w) := by
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).comp hj).const_div_atTop
    ((10:ℝ)^r)
  have ha : ∀ᶠ i in atTop, 10^r * scaled A (j i) (n i) ≤ scaled S (j i) (k i) ∧
      scaled S (j i) (k i) ≤ 10^r * scaled A (j i) (n i) + (10:ℝ)^r / 10^(j i) :=
    he.mono fun i hi => scale_rem_bounds hi (j i)
  constructor
  · intro h
    have h' := h.sub ht
    rw [sub_zero] at h'
    have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le' h' h
      (ha.mono fun i hi => sub_le_iff_le_add.mpr hi.2) (ha.mono fun i hi => hi.1)
    simpa [mul_div_cancel_left₀, show (10:ℝ)^r ≠ 0 by positivity] using
      hl.div_const ((10:ℝ)^r)
  · intro h
    have h' := h.const_mul ((10:ℝ)^r)
    have h'' := h'.add ht
    rw [add_zero] at h''
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h' h''
      (ha.mono fun i hi => hi.1) (ha.mono fun i hi => hi.2)

lemma lower_large (lk : Links S A) (hr : 0 < r) (hj : Tendsto j atTop atTop)
    (hn : Tendsto n atTop atTop) (hl : ∀ᶠ i in atTop, Large S A (10^r) (n i))
    (hs : Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x))
    (ha : Tendsto (fun i => scaled A (j i) (n i)) atTop (𝓝 w)) :
    x + w ≤ 10^r * w ∧ x ≤ 10^r * w := by
  have h : x ≤ 10^r * w := le_of_tendsto_of_tendsto hs (ha.const_mul ((10:ℝ)^r))
    (hl.mono fun i hi => ((large_scaled (j i) _).mp hi).le)
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).comp hj).const_div_atTop
    ((10:ℝ)^r)
  have h' := (ha.const_mul ((10:ℝ)^r)).add ht
  rw [add_zero] at h'
  refine ⟨le_of_tendsto_of_tendsto (hs.add ha) h' ?_, h⟩
  filter_upwards [hn.eventually (lk.lower r hr),hl] with i hi hi'
  specialize hi hi'
  rw [mul_add, mul_one] at hi
  dsimp only [scaled, Function.comp_apply]
  rw [← add_div, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hi.le

namespace LocalLim

lemma exit (L : LocalLim S j H) (g : Greedy S A) (lk : Links S A) (hr : 0 < r)
    (h : Gap H x w) (hb : x < 10^r*w) :
    ∃ n k : ℕ → ℕ, Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x) ∧
      Tendsto (fun i => scaled S (j i) (k i)) atTop (𝓝 (10^r*w)) ∧
      (∀ᶠ i in atTop, Large S A (10^r) (k i) ∧ S (k i) / 10^r = A (n i)) := by
  obtain ⟨u,ht,hs,ha⟩ := L.realize g h
  have hh : ∀ᶠ i in atTop, ∃ k, Large S A (10^r) k ∧ S k / 10^r = A (u i) := by
    filter_upwards [ht.eventually (lk.fwd r hr),hs.eventually_lt (ha.const_mul ((10:ℝ)^r)) hb]
      with i hi hi'
    obtain ⟨k,_,hk⟩ := hi ((large_scaled (j i) _).2 hi')
    exact ⟨k,hk⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  choose! k hk hk' using hN
  have h₀ := eventually_ge_atTop N
  exact ⟨u,k,hs,(tendsto_scaled_iff L.top (h₀.mono hk')).mpr ha,
    h₀.mono fun i hi => ⟨hk i hi, hk' i hi⟩⟩

lemma fwd (L : LocalLim S j H) (g : Greedy S A) (lk : Links S A) (hr : 0 < r)
    (h : Gap H x w) (hb : x < 10^r*w) : Mark H r (10^r * w) := by
  obtain ⟨_,u,_,hs,hl⟩ := L.exit g lk hr h hb
  have hx := h.2.1
  have hv : 0 < 10^r*w := by positivity
  have ht := scaled_top_of_limit L.top hs hv
  have he : ∀ᶠ i in atTop, scaled A (j i) (u i) ∈ Set.Icc 0 (10^r*w+1) := by
    filter_upwards [g.late_bound j ht,
      hs.eventually (gt_mem_nhds (show 10^r*w < 10^r*w+1 by linarith))] with i hi hi'
    have h₀ : 0 ≤ scaled A (j i) (u i) := by unfold scaled; positivity
    exact ⟨h₀,by linarith⟩
  obtain ⟨v,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq' he.frequently
  have hφ' := hφ.tendsto_atTop
  have h₁ := lower_large lk hr (L.top.comp hφ') (ht.comp hφ')
    (hφ'.eventually (hl.mono fun _ h => h.1)) (hs.comp hφ') ha
  have h₂ := pos_of_mul_pos_right (hv.trans_le h₁.2) (by positivity)
  exact ⟨v,(L.subseq hφ').gap g (ht.comp hφ') (hs.comp hφ') ha hv h₂,
    (lt_add_of_pos_right _ h₂).trans_le h₁.1⟩

end LocalLim
end Shannon
end
end

/- machine.Back -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {S A j n k : ℕ → ℕ} {H : Set ℝ} {x w : ℝ} {r : ℕ}

lemma exit_sep (g : Greedy S A) {i b c : ℕ} (hl : Large S A (10^r) b)
    (lt : b < c) : (10^r+1)*scaled S i b < 10^r*scaled S i c := by
  have h := (large_scaled i b).mp hl
  have hu := (g.smono i).monotone (show b+1 ≤ c from lt)
  rw [g.snext] at hu
  linarith [mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 10^r by positivity)]

lemma exit_coincide (g : Greedy S A) (hx : 0 < x)
    (hn : Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x))
    (hk : Tendsto (fun i => scaled S (j i) (k i)) atTop (𝓝 x))
    (hl : ∀ᶠ i in atTop, Large S A (10^r) (n i))
    (hm : ∀ᶠ i in atTop, Large S A (10^r) (k i)) :
    n =ᶠ[atTop] k := by
  have h : 10^r*x < (10^r+1)*x := by linarith
  filter_upwards [hl,hm, (hk.const_mul _).eventually_lt (hn.const_mul _) h,
    (hn.const_mul _).eventually_lt (hk.const_mul _) h] with i h₁ h₂ h₃ h₄
  exact le_antisymm (le_of_not_gt fun he => lt_asymm h₄ (exit_sep g h₂ he))
    (le_of_not_gt fun he => lt_asymm h₃ (exit_sep g h₁ he))

namespace LocalLim

lemma unique (L : LocalLim S j H) (g : Greedy S A) (lk : Links S A) (x y w : ℝ)
    (h : Gap H x w) (h' : Gap H y w) : x = y := by
  have hw := h.2.1
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 10 by norm_num)).atTop_mul_const hw
  obtain ⟨r,hr,hx,hy⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hpow.eventually_gt_atTop x).and (hpow.eventually_gt_atTop y))).exists
  obtain ⟨u,n,hu,hn,hl⟩ := L.exit g lk hr h hx
  obtain ⟨v,k,hv,hk,hm⟩ := L.exit g lk hr h' hy
  have he := exit_coincide g (show 0 < 10^r*w by positivity) hn hk
    (hl.mono fun _ hi => hi.1) (hm.mono fun _ hi => hi.1)
  refine tendsto_nhds_unique ?_ hv
  apply hu.congr'
  filter_upwards [hl,hm,he] with i h₁ h₂ h₃
  have ee := g.inj (h₁.2.symm.trans ((congrArg (fun z => S z / 10^r) h₃).trans h₂.2))
  exact congrArg (scaled S (j i)) ee

lemma bwd (L : LocalLim S j H) (g : Greedy S A) (lk : Links S A) (hr : 0 < r)
    (h : Mark H r x) : ∃ y, Gap H y (x/10^r) ∧ y < 10^r*(x/10^r) := by
  obtain ⟨w,hg,hb⟩ := h
  obtain ⟨n,ht,hs,ha⟩ := L.realize g hg
  have hh : ∀ᶠ i in atTop, ∃ k, Large S A (10^r) k ∧ S (n i) / 10^r = A k := by
    filter_upwards [ht.eventually (lk.bwd r hr),hs.eventually_lt (ha.const_mul ((10:ℝ)^r)) hb]
      with i hi hi'
    obtain ⟨k,_,hk⟩ := hi ((large_scaled (j i) _).2 hi')
    exact ⟨k,hk⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  choose! k hk hk' using hN
  have h₀ := eventually_ge_atTop N
  have h₁ : Tendsto (fun i => scaled A (j i) (k i)) atTop (𝓝 (x/10^r)) :=
    (tendsto_scaled_iff L.top (h₀.mono hk')).mp (by
      rwa [mul_div_cancel₀ _ (by positivity)] )
  have hl := h₀.mono hk
  have hx := hg.1
  have ht' := scaled_top_of_limit L.top h₁ (by positivity)
  have h₂ := h₁.const_mul ((10:ℝ)^r)
  rw [mul_div_cancel₀ _ (by positivity)] at h₂
  have he : ∀ᶠ i in atTop, scaled S (j i) (k i) ∈ Set.Icc 0 (x+1) := by
    filter_upwards [hl, h₂.eventually (gt_mem_nhds (show x < x+1 by linarith))] with i hi hi'
    exact ⟨by unfold scaled; positivity, ((large_scaled (j i) _).mp hi).le.trans hi'.le⟩
  obtain ⟨y,_,φ,hφ,hy⟩ := isCompact_Icc.tendsto_subseq' he.frequently
  have hφ' := hφ.tendsto_atTop
  have hp : 0 < x/10^r := by positivity
  have hm := le_of_tendsto_of_tendsto ((h₁.comp hφ').const_mul 10) hy
    (hφ'.eventually (g.late_bound j ht'))
  have hy' : 0 < y := (mul_pos (by norm_num) hp).trans_le hm
  have h₃ := lower_large lk hr (L.top.comp hφ') (ht'.comp hφ')
    (hφ'.eventually hl) hy (h₁.comp hφ')
  exact ⟨y,(L.subseq hφ').gap g (ht'.comp hφ') hy (h₁.comp hφ') hy' hp,
    (lt_add_of_pos_right _ hp).trans_le h₃.1⟩

end LocalLim
end Shannon
end
end

/- machine.Diagonal -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {S A j : ℕ → ℕ} {H : Set ℝ}

def magnify (H : Set ℝ) (n : ℕ) := {x : ℝ | x / 10^n ∈ H}

lemma scaled_sub (S : ℕ → ℕ) {m n : ℕ} (h : n ≤ m) (t : ℕ) :
    scaled S (m - n) t = scaled S m t * 10^n := by
  unfold scaled
  rw [pow_sub₀ _ (by norm_num : (10:ℝ) ≠ 0) h]
  field_simp

lemma LocalLim.shift (L : LocalLim S j H) (n : ℕ) :
    LocalLim S (fun i => j i - n) (magnify H n) := by
  have h := L.top.eventually_ge_atTop n
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro b
    filter_upwards [L.top.eventually_ge_atTop (b+n)] with i hi
    omega
  · exact L.closed.preimage (continuous_id.div_const _)
  · intro x hx
    obtain ⟨u,hu⟩ := L.approx (x / 10^n) hx
    have hh := hu.mul_const ((10:ℝ)^n)
    rw [div_mul_cancel₀ _ (by positivity)] at hh
    refine ⟨u, hh.congr' ?_⟩
    filter_upwards [h] with i hi
    exact (scaled_sub S hi (u i)).symm
  · intro φ t x ht hx
    apply L.upper φ t _ ht
    refine (hx.div_const ((10:ℝ)^n)).congr' ?_
    filter_upwards [ht.eventually h] with i hi
    rw [scaled_sub S hi, mul_div_cancel_right₀ _ (by positivity)]

lemma LocalLim.diagonal (L : LocalLim S j H)
    (ha : ∀ x ∈ H, x * 10 ∈ H) :
    ∃ k J, LocalLim S k J ∧ Scales J := by
  let J := ⋂ n : ℕ, magnify H n
  have sub : Antitone (magnify H) := by
    apply antitone_nat_of_succ_le
    intro n x hx
    have h := ha (x / 10^(n+1)) hx
    change x / 10^n ∈ H
    convert h using 1
    rw [pow_succ]
    field_simp
  have hs (x : ℝ) : x ∈ J ↔ x * 10 ∈ J := by
    simp only [J, Set.mem_iInter, magnify, Set.mem_ofPred_eq]
    constructor
    · exact fun h n => by
        convert ha _ (h n) using 1
        ring
    · intro h n
      convert h (n+1) using 1
      rw [pow_succ]
      field_simp
  let K (n : ℕ) := Metric.closedBall (0:ℝ) n
  let e (n : ℕ) := 1 / ((n:ℝ)+1)
  have kp (n : ℕ) : IsCompact (K n) := isCompact_closedBall _ _
  have ep (n : ℕ) : 0 < e n := by unfold e; positivity
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pick (n : ℕ) := (((L.shift n).top.eventually_ge_atTop n).and
    (((L.shift n).inner (K n) (kp n) _ (ep n)).and
      ((L.shift n).outer (K n) (kp n) _ (ep n)))).exists
  choose i hi hf hg using pick
  let k (n : ℕ) := j (i n) - n
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono hi tendsto_id
  refine ⟨k, J, ⟨hk, ?_, ?_, ?_⟩, ?_⟩
  · exact isClosed_iInter fun n => (L.shift n).closed
  · intro x hx
    have hq : ∀ᶠ n : ℕ in atTop, ∃ u, dist (scaled S (k n) u) x < e n := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (dist x 0)] with n hn
      exact hf n x hn (Set.mem_iInter.mp hx n)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hq
    choose! u hu using hN
    refine ⟨u, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => dist_nonneg) (Eventually.mono (eventually_ge_atTop N) fun n hn => (hu n hn).le)
  · intro φ u x hφ hx
    refine Set.mem_iInter.mpr fun m => ?_
    rw [← (L.shift m).closed.closure_eq]
    refine Metric.mem_closure_iff.mpr fun δ hδ => ?_
    have hδ₂ : 0 < δ / 2 := by positivity
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ
    obtain ⟨n,hn₁,hn₂,hn₃,hn₄⟩ := ((hφ.eventually_ge_atTop m).and
      ((ht.eventually_ge_atTop (dist x 0 + δ)).and
      (((he.comp hφ).eventually (gt_mem_nhds hδ₂)).and
      (Metric.tendsto_nhds.mp hx (δ/2) hδ₂)))).exists
    let z := scaled S (k (φ n)) (u n)
    have hz : dist z x < δ/2 := hn₄
    have hb : z ∈ K (φ n) := by
      change dist z 0 ≤ ↑(φ n)
      change dist x 0 + δ ≤ ↑(φ n) at hn₂
      linarith [dist_triangle z x 0]
    obtain ⟨y,hy,hy'⟩ := hg (φ n) (u n) hb
    refine ⟨y, sub hn₁ hy, ?_⟩
    have hy'' : dist z y < δ/2 := hy'.trans hn₃
    linarith [dist_triangle x z y, dist_comm x z]
  · intro x m
    have hu (x : ℝ) (n : ℕ) : x ∈ J ↔ x * 10^n ∈ J := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, ← hs, ih]
    cases m with
    | ofNat n => simpa using hu x n
    | negSucc n =>
      have hh := hu (x * 10^(Int.negSucc n)) (n+1)
      rw [mul_assoc, zpow_negSucc, inv_mul_cancel₀ (by positivity), mul_one] at hh
      exact hh.symm

end Shannon
end
end

/- machine.Invariant -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {S A j : ℕ → ℕ} {H : Set ℝ} {x : ℝ}

lemma LocalLim.upScale (L : LocalLim S j H) (g : Greedy S A)
    (lk : Links S A) (h : XP H x) : XP H (x*10) := by
  obtain ⟨w,hg⟩ := h
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 10 by norm_num)).atTop_mul_const hg.2.1
  obtain ⟨r,hr,hx⟩ := ((eventually_gt_atTop (0:ℕ)).and (hp.eventually_gt_atTop x)).exists
  obtain ⟨y,hy,he⟩ := L.bwd g lk hr ⟨w,hg,hx⟩
  have hw : 10^(r+1)*(x/10^r) = x*10 := by
    rw [pow_succ]
    field_simp
  have hx' := hg.1
  have hq : y < 10^(r+1)*(x/10^r) := by
    rw [hw]
    rw [mul_div_cancel₀ _ (by positivity)] at he
    linarith
  obtain ⟨v,hv,_⟩ := L.fwd g lk (Nat.succ_pos _) hy hq
  exact ⟨v, hw ▸ hv⟩

lemma LocalLim.upMem (L : LocalLim S j H) (g : Greedy S A) (lk : Links S A) (av : Avoid S)
    (x : ℝ) (hx : x ∈ H) : x * 10 ∈ H := by
  obtain ⟨u,hu⟩ := L.approx x hx
  have hn : 0 ≤ x := ge_of_tendsto hu (Eventually.of_forall fun i => by unfold scaled; positivity)
  rcases hn.eq_or_lt with he|hp
  · rw [← he, zero_mul]
    rwa [← he] at hx
  rw [← L.closed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,hy,hxy,he⟩ := L.near g av hp hx (show 0 < ε/10 by positivity)
  obtain ⟨_,hg⟩ := L.upScale g lk hy
  exact ⟨_,hg.2.2.1, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩

theorem exists_limit (g : Greedy S A) (lk : Links S A) (av : Avoid S) :
    ∃ j H, LocalLim S j H ∧ Scales H := by
  obtain ⟨_,_,_,L⟩ := extract_local g.start tendsto_id
  exact L.diagonal (L.upMem g lk av)

end Shannon
end
end

/- tsp.Cycle -/
section
open Filter Topology
noncomputable section
namespace Shannon
variable {H : Set ℝ} {x y z w u v : ℝ} {r : ℕ}

theorem Gap.unique (h : Gap H x u) (h' : Gap H x v) : u = v := by
  linarith [h.2.2.2.2 _ h'.2.2.2.1 (by linarith [h'.2.1]),
    h'.2.2.2.2 _ h.2.2.2.1 (by linarith [h.2.1])]

theorem Gap.scale (h : Gap H x w) (hs : Scales H) (k : ℤ) :
    Gap H (x*10^k) (w*10^k) := by
  have hp : (0:ℝ) < 10^k := by positivity
  refine ⟨mul_pos h.1 hp,mul_pos h.2.1 hp,(hs _ k).mp h.2.2.1,?_,?_⟩
  · rw [← add_mul]
    exact (hs _ k).mp h.2.2.2.1
  intro y hy hxy
  have hy' := (hs _ (-k)).mp hy
  rw [zpow_neg, ← div_eq_mul_inv] at hy'
  rw [← add_mul, ← le_div_iff₀ hp]
  exact h.2.2.2.2 _ hy' ((lt_div_iff₀ hp).2 hxy)

theorem Mark.scale (h : Mark H r x) (hs : Scales H) (k : ℤ) :
    Mark H r (x*10^k) := by
  obtain ⟨w,g,hw⟩ := h
  exact ⟨_,g.scale hs k,by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hw (by positivity)⟩

namespace CutCycle
private def Slice (x y : ℝ) (c : ℕ) : Prop :=
  ∃ p q : ℤ, x * 10^p = (c:ℝ) + y * 10^q ∧ 0 < y * 10^q ∧ y * 10^q ≤ 1

private lemma of_cut (h : DigCut x y) (hy : 0 < y) : ∃ c, Slice x y c := by
  obtain ⟨t,q,c,h,tq⟩ := h
  refine ⟨c,-q,(t:ℤ)-q,?_,by positivity,?_⟩
  · rw [zpow_neg,zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0),zpow_natCast,h]
    field_simp
    ring
  · rw [zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0),zpow_natCast,h]
    field_simp
    exact tq

private lemma scale_out {c : ℕ} (h : Slice x y c) (k : ℤ) : Slice x (y*10^k) c := by
  obtain ⟨p,q,h,u,v⟩ := h
  refine ⟨p,q-k,?_⟩
  rw [mul_assoc,← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),add_sub_cancel]
  exact ⟨h,u,v⟩

private lemma join {c d : ℕ} (h : Slice x y c) (g : Slice y z d) :
    ∃ e, c ≤ e ∧ Slice x z e := by
  obtain ⟨p,q,h,hu,hv⟩ := h
  obtain ⟨r,s,g,gu,gv⟩ := g
  by_cases hd : d = 0
  · simp only [hd,Nat.cast_zero,zero_add] at g
    have he : z * 10^(s+(q-r)) = y * 10^q := by
      rw [zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),← mul_assoc,← g,mul_assoc,
        ← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),show r+(q-r)=q by omega]
    exact ⟨c,le_rfl,p,s+(q-r),by rw [he]; exact h,by rw [he]; exact hu,by rw [he]; exact hv⟩
  have hdy : y * 10^q < y * 10^r := by
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith
  have hy : 0 < y := pos_of_mul_pos_left hu (by positivity)
  have hqr : q < r :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp
      (lt_of_mul_lt_mul_left hdy hy.le)
  let n := (r-q).toNat
  have hn : (n:ℤ) = r-q := Int.toNat_of_nonneg (by omega)
  refine ⟨c*10^n+d,le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (10:ℕ)^n))
    (Nat.le_add_right _ _),p+n,s,?_,gu,gv⟩
  rw [zpow_add₀ (by norm_num : (10:ℝ) ≠ 0), ← mul_assoc,h,add_mul,mul_assoc y,
    ← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),show q+n=r by omega,g,zpow_natCast]
  push_cast
  ring

private lemma normal (hx : 0 < x) : ∃ k : ℤ, 1 ≤ x*10^k ∧ x*10^k < 10 := by
  obtain ⟨j,hl,hu⟩ := exists_mem_Ico_zpow hx (by norm_num : (1:ℝ) < 10)
  refine ⟨-j,?_⟩
  rw [zpow_neg,← div_eq_mul_inv]
  rw [zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),zpow_one] at hu
  exact ⟨(le_div_iff₀ (by positivity)).2 (by linarith),
    (div_lt_iff₀ (by positivity)).2 (by linarith)⟩

private lemma normal_unique {k : ℤ} (hx : 1 ≤ x) (hx' : x < 10) (hy : 1 ≤ y)
    (hy' : y < 10) (he : x*10^k = y) : x = y := by
  have hk : k = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have hh : (10:ℝ)^k ≤ 10^(-1:ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_neg_one] at hh
      linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ x by linarith)]
    · have hh : (10:ℝ)^(1:ℤ) ≤ 10^k := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_one] at hh
      linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ x by linarith)]
  simpa [hk] using he

private lemma roundtrip (D : CycleData H) (g : Gap H x w)
    {c : ℕ} (h : Slice x w c) : ∃ d, c ≤ d ∧ Slice x x d := by
  obtain ⟨r,hr⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 10 by norm_num)).eventually (eventually_gt_atTop (x/w))).exists
  have hx : Mark H r x := ⟨w,g,(div_lt_iff₀ g.2.1).mp hr⟩
  let S := {z : ℝ | 1 ≤ z ∧ z < 10 ∧ Mark H r z ∧ ∃ d, c ≤ d ∧ Slice x z d}
  have hfin : S.Finite := (D.finite r).subset fun z hz => ⟨hz.1,hz.2.1,hz.2.2.1⟩
  let _ := hfin.to_subtype
  have hs : ∀ z : S, ∃ v : S, ∃ k : ℤ, Gap H (z.val * 10^k) v.val := by
    intro z
    obtain ⟨y,gy,_⟩ := z.property.2.2.1
    obtain ⟨d,hd,hz⟩ := z.property.2.2.2
    obtain ⟨e,he⟩ := of_cut (D.form _ _ gy) gy.2.1
    obtain ⟨b,hb,hb'⟩ := join hz he
    obtain ⟨k,hk,hk'⟩ := normal gy.2.1
    have hm := ((D.preserve r _ _ gy).mp z.property.2.2.1).scale D.scales k
    exact ⟨⟨y*10^k,hk,hk',hm,b,hd.trans hb,scale_out hb' k⟩,k,gy.scale D.scales k⟩
  choose f hf using hs
  have hinj : Function.Injective f := by
    intro u v huv
    obtain ⟨i,hi⟩ := hf u
    obtain ⟨j,hj⟩ := hf v
    rw [huv] at hi
    have he := D.unique _ _ _ hi hj
    apply Subtype.ext
    refine normal_unique (k := i-j) u.property.1 u.property.2.1 v.property.1 v.property.2.1 ?_
    rw [zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0),← mul_div_assoc,he]
    field_simp
  obtain ⟨k,hk,hk'⟩ := normal g.2.1
  let W : S := ⟨w*10^k,hk,hk',((D.preserve r _ _ g).mp hx).scale D.scales k,
    c,le_rfl,scale_out h k⟩
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hinj W
  obtain ⟨j,hj⟩ := hf z
  rw [hz] at hj
  have he : z.val * 10^j = x * 10^k := D.unique _ _ _ hj (g.scale D.scales k)
  obtain ⟨d,hd,hslice⟩ := z.property.2.2.2
  have he' : z.val * 10^(j-k) = x := by
    rw [zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0),← mul_div_assoc,he]
    field_simp
  exact ⟨d,hd,he' ▸ scale_out hslice (j-k)⟩

private lemma to_power (hx : 0 < x) (hw : w < x) (k : ℤ)
    (he : w = x * 10^k) : PureAt x w := by
  have hk : k < 0 := by
    have hi : x*10^k < x*10^(0:ℤ) := by simpa [← he] using hw
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp
      (lt_of_mul_lt_mul_left hi hx.le)
  refine ⟨(-k).toNat,by omega,?_⟩
  rw [he,← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_neg,div_inv_eq_mul]

private lemma int_exp {m p : ℤ} (hu : x*10^m ≤ 1) (hv : 1 < x*10^p)
    (hx : 0 < x) : m < p :=
  (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp
    (lt_of_mul_lt_mul_left (lt_of_le_of_lt hu hv) hx.le)

private lemma one_slice {k : ℤ} (hx : 0 < x) (hw : w < x)
    (he : x*10^k = 1) {c : ℕ} (hc : 0 < c) (h : Slice x w c) : PureAt x w := by
  obtain ⟨p,q,h,hq,hq'⟩ := h
  have hp : 1 < x*10^p := by
    linarith [show (1:ℝ) ≤ c by exact_mod_cast hc]
  have hk := int_exp he.le hp hx
  have inat : x * 10^p = ((10 ^ (p-k).toNat : ℕ):ℝ) := by
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega),zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0)]
    field_simp
    linarith [congrArg (fun a : ℝ => a * 10^p) he]
  rw [inat] at h
  have hh : (c:ℝ) < ((10 ^ (p-k).toNat : ℕ):ℝ) := by linarith
  have hn : c < 10^(p-k).toNat := by exact_mod_cast hh
  have hr : (c:ℝ)+1 ≤ ((10 ^ (p-k).toNat : ℕ):ℝ) := by exact_mod_cast hn
  have h1 : w * 10^q = 1 := by linarith
  apply to_power hx hw (k-q)
  rw [zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0),← mul_div_assoc,he]
  exact (eq_div_iff (by positivity)).mpr h1

end CutCycle
open CutCycle

theorem CycleData.pure_or_cyclic (D : CycleData H) (h : Gap H x w) :
    PureAt x w ∨ CyclicD x := by
  have hw : w < x := by linarith [D.short _ _ h,h.2.1]
  obtain ⟨c,hc⟩ := of_cut (D.form _ _ h) h.2.1
  by_cases hz : c = 0
  · obtain ⟨p,q,he,_,_⟩ := hc
    simp only [hz,Nat.cast_zero,zero_add] at he
    left
    apply to_power h.1 hw (p-q)
    rw [zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0),← mul_div_assoc,he]
    field_simp
  obtain ⟨d,hd,p,q,he,hq,hu⟩ := roundtrip D h hc
  rcases hu.eq_or_lt with h1|hlt
  · exact Or.inl (one_slice h.1 hw h1 (by omega) hc)
  right
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hqp := int_exp hlt.le (show 1 < x * 10^p by linarith) h.1
  refine ⟨(p-q).toNat,by omega,q,d,?_,hq,hlt⟩
  rw [mul_sub,← zpow_natCast,Int.toNat_of_nonneg (by omega),mul_assoc,
    ← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),show q+(p-q)=p by omega]
  linarith

theorem CyclicD.not_term (h : CyclicD x) (ht : TermD x) : False := by
  obtain ⟨p,hp,k,u,he,hx,hy⟩ := h
  obtain ⟨n,e,rfl⟩ := ht
  simp only [mul_assoc,← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0)] at hx hy
  rw [mul_assoc (n:ℝ),← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0)] at he
  have hn : 0 < n := by contrapose! hx; simp [Nat.eq_zero_of_le_zero hx]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hneg : e+k < 0 := by
    by_contra! hne
    have hu : (10:ℝ)^(0:ℤ) ≤ 10^(e+k) := zpow_le_zpow_right₀ (by norm_num) hne
    rw [zpow_zero] at hu
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]
  let m := (-(e+k)).toNat
  have hm : e+k = -(m:ℤ) := by unfold m; omega
  rw [hm,zpow_neg,zpow_natCast,← div_eq_mul_inv] at he hy
  have hlt : n < (10:ℕ)^m := by
    rw [div_lt_iff₀ (by positivity),one_mul] at hy
    exact_mod_cast hy
  have hn1 : 1 ≤ (10:ℕ)^p := Nat.one_le_pow _ _ (by decide)
  have hcp : Nat.Coprime (10^m) (10^p-1) :=
    ((Nat.coprime_pow_left_iff hp 10 _).mp
      ((Nat.coprime_self_sub_right hn1).mpr (by simp))).pow_left _
  have he' : n * (10^p-1) = u * (10:ℕ)^m := by
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)] at he
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul,Nat.cast_sub hn1]
    push_cast
    exact he
  have hd := hcp.dvd_of_dvd_mul_right (show 10^m ∣ n*(10^p-1) from
    he' ▸ dvd_mul_left (10^m) u)
  exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hn hd)

theorem CycleData.pure_term (D : CycleData H) (h : Gap H x w) (hx : TermD x) : PureAt x w :=
  (D.pure_or_cyclic h).resolve_right fun hc => hc.not_term hx

end Shannon
end
end

/- machine.Preserve -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {S A j : ℕ → ℕ} {H : Set ℝ}

lemma LocalLim.preserve (L : LocalLim S j H) (g : Greedy S A) (lk : Links S A)
    (sc : Scales H) (r : ℕ) (x w : ℝ) (h : Gap H x w) :
    Mark H r x ↔ Mark H r w := by
  by_cases hr : 0 < r
  · constructor
    · rintro ⟨u,hu,hu'⟩
      obtain rfl := h.unique hu
      have hm := (L.fwd g lk hr h hu').scale sc (-(r:ℤ))
      rwa [zpow_neg, zpow_natCast, ← div_eq_mul_inv, mul_div_cancel_left₀ _ (by positivity)] at hm
    · intro hm
      have hs := hm.scale sc (r:ℤ)
      rw [zpow_natCast, mul_comm] at hs
      obtain ⟨y,hy,hy'⟩ := L.bwd g lk hr hs
      rw [mul_div_cancel_left₀ _ (by positivity)] at hy hy'
      exact L.unique g lk y x w hy h ▸ (show Mark H r y from ⟨w,hy,hy'⟩)
  · have hn (z : ℝ) : ¬Mark H r z := by
      rintro ⟨v,hv,he⟩
      rw [show r = 0 by omega, pow_zero, one_mul] at he
      linarith [L.short g z v hv, hv.2.1]
    exact iff_of_false (hn _) (hn _)

end Shannon
end
end

/- CutInfo -/
section
open Filter Topology
noncomputable section
namespace Shannon

def AtCut (x y e : ℝ) (t : ℕ) (q : ℤ) (c : ℕ) :=
  c * (10:ℝ)^q + y * 10^t ≤ x ∧ x < c * (10:ℝ)^q + (y+e) * 10^t ∧
  x ≤ (c+1) * (10:ℝ)^q

theorem block_cut {x y : ℕ} (hb : Block y x) (j : ℕ) :
    ∃ t q c, AtCut (x / (10:ℝ)^j) (y / (10:ℝ)^j) (1/(10:ℝ)^j) t q c := by
  obtain ⟨t,r,h⟩ := hb
  let c := x / 10^t / 10^r
  have eq : c * 10^r + y = x / 10^t := by
    rw [h, mul_comm]; exact Nat.div_add_mod _ _
  have hl : (c * 10^r + y) * 10^t ≤ x := by rw [eq]; exact Nat.div_mul_le_self _ _
  have hu : x < (c * 10^r + y + 1) * 10^t := by
    rw [eq, mul_comm]; exact Nat.lt_mul_div_succ _ (by positivity)
  have hy : y < 10^r := by rw [h]; exact Nat.mod_lt _ (by positivity)
  have hv : x ≤ (c+1)*10^r*10^t := hu.le.trans (Nat.mul_le_mul_right _ (by
    rw [add_mul, one_mul]; omega))
  refine ⟨t,((r:ℤ) + (t:ℤ) - j), c, ?_⟩
  unfold AtCut
  rw [zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0), zpow_add₀ (by norm_num : (10:ℝ) ≠ 0)]
  simp only [zpow_natCast]
  have h₁ : ((c:ℝ) * 10^r + y) * 10^t ≤ x := by exact_mod_cast hl
  have h₂ : (x:ℝ) < ((c:ℝ)*10^r+y+1)*10^t := by exact_mod_cast hu
  have h₃ : (x:ℝ) ≤ ((c:ℝ)+1)*10^r*10^t := by exact_mod_cast hv
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith

theorem bound_cut {x y e : ℝ} {t c K : ℕ} {q : ℤ}
    (a : AtCut x y e t q c) (hy : 1 / (10:ℝ)^K < y) (hx : x < 10^K) :
    ∃ t' ≤ 2*K, ∃ q' ∈ Set.Icc (-(K:ℤ)) (K:ℤ), ∃ c' ≤ 10^(2*K),
      AtCut x y e t' q' c' := by
  obtain ⟨h₁,h₂,h₃⟩ := a
  have py : 0 < y := (by positivity : 0 < 1 / (10:ℝ)^K).trans hy
  have hyt := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n:=t)) py.le
  rw [mul_one] at hyt
  have hz : 0 ≤ (c:ℝ)*10^q := by positivity
  have ht : t ≤ 2*K := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<10)).mp
    rw [two_mul, pow_add]
    have hv := (div_lt_iff₀ (by positivity : (0:ℝ)<10^K)).mp hy
    calc
      (10:ℝ)^t ≤ (y * 10^K) * 10^t := le_mul_of_one_le_left (by positivity) hv.le
      _ = y * 10^t * 10^K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨t,ht,?_⟩
  by_cases hc : c = 0
  · subst c
    refine ⟨K, ⟨by omega, le_rfl⟩, 0, Nat.zero_le _, ?_⟩
    simpa only [AtCut, Nat.cast_zero, zero_mul, zero_add, one_mul, zpow_natCast]
      using (show y * 10^t ≤ x ∧ x < (y+e)*10^t ∧ x ≤ 10^K from
        ⟨by simpa using h₁,by simpa using h₂,hx.le⟩)
  have lo : 1 / (10:ℝ)^K < 10^q := by linarith
  have hi : (10:ℝ)^q ≤ (c:ℝ)*10^q :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc)
  refine ⟨q, ⟨?_,?_⟩,c,?_,h₁,h₂,h₃⟩
  · apply (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<10)).mp
    simpa [zpow_neg] using lo.le
  · apply (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<10)).mp
    rw [zpow_natCast]; linarith
  · have hh : (c:ℝ) * (1/10^K) ≤ 10^K :=
      (mul_le_mul_of_nonneg_left lo.le (by positivity : 0 ≤ (c:ℝ))).trans (by linarith)
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), ← pow_add, ← two_mul] at hh
    exact_mod_cast hh
end Shannon
end
end

/- Cut -/
section
open Filter Topology
noncomputable section
namespace Shannon

theorem fix_cut {U V E : ℕ → ℝ} {x w : ℝ}
    (hu : Tendsto U atTop (𝓝 x)) (hv : Tendsto V atTop (𝓝 w))
    (he : Tendsto E atTop (𝓝 0)) (t : ℕ) (q : ℤ) (c : ℕ) :
    ∀ᶠ i in atTop, AtCut (U i) (V i) (E i) t q c →
      w = (x - c*10^q)/10^t ∧ x - c*10^q ≤ 10^q := by
  have h1 := (hv.mul_const ((10:ℝ)^t)).const_add (c*(10:ℝ)^q)
  have h2 := ((hv.add he).mul_const ((10:ℝ)^t)).const_add (c*(10:ℝ)^q)
  rw [add_zero] at h2
  rcases lt_trichotomy x (c*10^q+w*10^t) with lt|eq|gt
  · filter_upwards [hu.eventually_lt h1 lt] with i hi h
    exact (hi.not_ge h.1).elim
  · by_cases hh : x - c*10^q ≤ 10^q
    · exact Eventually.of_forall fun _ _ => ⟨(eq_div_iff (by positivity)).2 (by linarith),hh⟩
    filter_upwards [hu.eventually (Ioi_mem_nhds (show (c+1)*10^q < x by linarith))]
      with i hi h
    exact (not_lt.mpr h.2.2 hi).elim
  · filter_upwards [h2.eventually_lt hu gt] with i hi h
    exact (hi.not_gt h.2.1).elim

theorem floor_cut {S A j t c : ℕ} {q : ℤ} {x w : ℝ}
    (hc : AtCut ((S:ℝ)/10^j) ((A:ℝ)/10^j) (1/10^j) t q c)
    (h : w = (x - c*10^q)/10^t) (hj : 0 ≤ q + (j:ℤ))
    (hx : 0 < x) (he : S = ⌊x * 10^j⌋₊) :
    A = ⌊w * 10^j⌋₊ := by
  obtain ⟨h₁,h₂,_⟩ := hc
  let b := c * 10^(q + (j:ℤ)).toNat
  have hb : (b:ℝ) = c*10^q*10^j := by
    unfold b
    push_cast
    rw [← zpow_natCast,Int.toNat_of_nonneg hj,zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),
      zpow_natCast,mul_assoc]
  have hl : (b:ℝ) + A * 10^t ≤ S := by rw [hb]; field_simp at h₁; linarith
  have hu : (S:ℝ) < (b:ℝ) + ((A:ℝ)+1) * 10^t := by rw [hb]; field_simp at h₂; linarith
  have hu' : S+1 ≤ b + (A+1)*10^t := Nat.succ_le_of_lt (by exact_mod_cast hu)
  have hm : (S:ℝ)+1 ≤ b + ((A:ℝ)+1)*10^t := by exact_mod_cast hu'
  have hr : (S:ℝ) ≤ x*10^j := by rw [he]; exact Nat.floor_le (by positivity)
  have hs : x*10^j < (S:ℝ)+1 := by rw [he]; exact Nat.lt_floor_add_one _
  have eq : w*10^j*10^t = x*10^j-b := by rw [h,hb];field_simp
  symm
  have le : (A:ℝ) ≤ w*10^j := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<10^t)
    linarith
  apply (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans le)).mpr
  refine ⟨le, ?_⟩
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ)≤10^t)
  linarith

theorem Greedy.cuts {S A} (g : Greedy S A) {j n : ℕ → ℕ} {x w : ℝ}
    (hj : Tendsto j atTop atTop) (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x))
    (ha : Tendsto (fun i => scaled A (j i) (n i)) atTop (𝓝 w)) (hw : 0 < w) :
    DigCut x w ∧ (∀ᶠ i in atTop, 0 < x → S (n i) = ⌊x*10^(j i)⌋₊ →
      A (n i) = ⌊w*10^(j i)⌋₊) := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (max x (1/w)) (by norm_num : (1:ℝ)<10)
  rw [max_lt_iff,div_lt_iff₀ hw] at hK
  have hh : 1/10^K < w := (div_lt_iff₀ (by positivity)).2 (by linarith)
  have he : Tendsto (fun i => 1 / (10:ℝ)^j i) atTop (𝓝 0) := by
    simp only [one_div]
    exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).comp hj).inv_tendsto_atTop
  have good : ∀ᶠ i in atTop, ∀ t ∈ Finset.range (2*K+1),
      ∀ q ∈ Set.Icc (-(K:ℤ)) (K:ℤ), ∀ c ∈ Finset.range (10^(2*K)+1),
      AtCut (scaled S (j i) (n i)) (scaled A (j i) (n i)) (1/10^(j i)) t q c →
        w = (x - c*10^q)/10^t ∧ x - c*10^q ≤ 10^q := by
    exact (eventually_all_finset _).mpr fun t _ =>
      (eventually_all_finite (Set.finite_Icc _ _)).mpr fun q _ =>
      (eventually_all_finset _).mpr fun c _ => fix_cut hs ha he t q c
  suffices H : ∀ᶠ i in atTop, DigCut x w ∧ (0 < x → S (n i) = ⌊x*10^(j i)⌋₊ →
      A (n i) = ⌊w*10^(j i)⌋₊) from ⟨H.exists.choose_spec.1,H.mono fun _ h => h.2⟩
  filter_upwards [good, hj.eventually (eventually_ge_atTop K),
    hn.eventually (eventually_ge_atTop 2), hs.eventually (Iio_mem_nhds hK.1),
    ha.eventually (Ioi_mem_nhds hh)] with i hi hji hni hsi hai
  obtain ⟨t,q,c,hc⟩ := block_cut (g.mem _ hni) (j i)
  obtain ⟨u,hu,v,hv,z,hz,H⟩ := bound_cut hc hai hsi
  obtain ⟨e,d⟩ := hi u (Finset.mem_range.mpr (by omega)) v hv z (Finset.mem_range.mpr (by omega)) H
  have := hv.1
  exact ⟨⟨u,v,z,e,d⟩,floor_cut H e (by omega)⟩

theorem Greedy.exactTerm {S A} (g : Greedy S A) {j n : ℕ → ℕ} {x w : ℝ}
    (hj : Tendsto j atTop atTop) (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x))
    (ha : Tendsto (fun i => scaled A (j i) (n i)) atTop (𝓝 w)) (hw : 0 < w)
    (he : ∀ᶠ i in atTop, S (n i) = ⌊x * 10^(j i)⌋₊) :
    ∀ᶠ i in atTop, A (n i) = ⌊w * 10^(j i)⌋₊ := by
  obtain ⟨h,h'⟩ := g.cuts hj hn hs ha hw
  obtain ⟨t,q,c,eq,_⟩ := h
  have hx : 0 < x := by
    rw [eq] at hw
    rw [lt_div_iff₀ (by positivity)] at hw
    linarith [show 0 ≤ (c:ℝ)*10^q by positivity]
  filter_upwards [he,h'] with i ei hi using hi hx ei

end Shannon
end
end

/- switch.Lock -/
section
open Filter Topology
noncomputable section
namespace Shannon

private theorem lkVan {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    Tendsto (fun i => 1 / (10:ℝ)^j i) atTop (𝓝 0) := by
  simp only [one_div]
  exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).comp hj).inv_tendsto_atTop

private theorem lkDiv {j y : ℕ → ℕ} {x : ℝ} (hj : Tendsto j atTop atTop)
    (hy : Tendsto (fun i => (y i:ℝ)/10^j i) atTop (𝓝 x)) (p : ℕ) :
    Tendsto (fun i => ((y i / 10^p:ℕ):ℝ)/10^j i) atTop (𝓝 (x/10^p)) := by
  have h₁ := hy.div_const ((10:ℝ)^p)
  have h₂ := h₁.sub (lkVan hj)
  rw [sub_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ h₁
  · filter_upwards with i
    have h : (y i:ℝ) < 10^p * (((y i / 10^p : ℕ):ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ (y i) (show 0 < 10^p from by positivity)
    rw [div_right_comm, ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  · filter_upwards with i
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (y i) (10^p)

private theorem lkPow {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (d : ℕ) :
    Tendsto (fun i => ((10^(j i-d):ℕ):ℝ)/10^j i) atTop (𝓝 (1/10^d)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hj.eventually (eventually_ge_atTop d)] with i hi
  push_cast
  rw [pow_sub₀ _ (by norm_num) hi]
  field_simp

def lockWord (y : ℕ → ℕ) (j : ℕ → ℕ) (d p i : ℕ) :=
  y i / 10^p % 10^(j i-d)

theorem lockCut {j y : ℕ → ℕ} {x : ℝ} (hj : Tendsto j atTop atTop)
    (hy : Tendsto (fun i => (y i:ℝ)/10^j i) atTop (𝓝 x)) (d p c : ℕ)
    (hl : c * (1/(10:ℝ)^d) < x/10^p) (hu : x/10^p < (c+1) * (1/(10:ℝ)^d)) :
    (∀ᶠ i in atTop, y i / 10^p = c*10^(j i-d) + lockWord y j d p i) ∧
    Tendsto (fun i => (lockWord y j d p i:ℝ)/10^j i)
      atTop (𝓝 (x/10^p-c*(1/10^d))) := by
  have h := lkDiv hj hy p
  have w := lkPow hj d
  have eq : ∀ᶠ i in atTop, y i / 10^p = c*10^(j i-d) + lockWord y j d p i := by
    filter_upwards [(w.const_mul (c:ℝ)).eventually_lt h hl,
      h.eventually_lt (w.const_mul ((c:ℝ)+1)) hu] with i hi hj'
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)] at hi hj'
    have h1 : c*10^(j i-d) ≤ y i/10^p := by exact_mod_cast hi.le
    have h2 : y i/10^p < (c+1)*10^(j i-d) := by exact_mod_cast hj'
    unfold lockWord
    rw [Nat.mod_eq_sub_div_mul, Nat.div_eq_of_lt_le h1 h2]
    omega
  refine ⟨eq,(h.sub (w.const_mul (c:ℝ))).congr' ?_⟩
  filter_upwards [eq] with i hi
  rw [← mul_div_assoc, ← sub_div, hi]
  push_cast
  ring

namespace Greedy
variable {S A : ℕ → ℕ} (g : Greedy S A)
include g

theorem agreeBlocks {j n u v : ℕ → ℕ} {x w y : ℝ}
    (hj : Tendsto j atTop atTop) (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x))
    (ha : Tendsto (fun i => scaled A (j i) (n i)) atTop (𝓝 w))
    (hy : 0<y) (hyw : y<w)
    (hu : Tendsto (fun i => (u i:ℝ)/10^j i) atTop (𝓝 y))
    (hv : Tendsto (fun i => (v i:ℝ)/10^j i) atTop (𝓝 y))
    (bu : ∀ i, Block (u i) (S (n i))) (bv : ∀ i, Block (v i) (S (n i))) :
    ∀ᶠ i in atTop, u i = v i := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (x/y) (by norm_num : (1:ℝ)<10)
  let B : ℕ := 10^(r+1)
  have hb : x < B*y := by
    rw [div_lt_iff₀ hy] at hr
    have h' : (10:ℝ)^r ≤ B := by unfold B; push_cast; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ)<10) r]
    exact hr.trans_le (mul_le_mul_of_nonneg_right h' hy.le)
  have hq : B*(y+0)<(B+1)*y := by linarith
  have hsep := hn.eventually (g.blockSep (r+1) (by omega))
  filter_upwards [hsep, hu.eventually_lt ha hyw,hv.eventually_lt ha hyw,
    hs.eventually_lt (hu.const_mul (B:ℝ)) hb,hs.eventually_lt (hv.const_mul (B:ℝ)) hb,
    ((hv.add (lkVan hj)).const_mul (B:ℝ)).eventually_lt (hu.const_mul (B+1:ℝ)) hq,
    ((hu.add (lkVan hj)).const_mul (B:ℝ)).eventually_lt (hv.const_mul (B+1:ℝ)) hq]
    with i hsep' h1 h2 h3 h4 h5 h6
  dsimp [scaled] at h1 h2 h3 h4 h5 h6
  rw [← add_div, ← mul_div_assoc, ← mul_div_assoc] at h5 h6
  rw [← mul_div_assoc] at h3 h4
  rw [div_lt_div_iff_of_pos_right (by positivity)] at h1 h2 h3 h4 h5 h6
  norm_cast at h1 h2 h3 h4 h5 h6
  rcases lt_trichotomy (u i) (v i) with l | e | l
  · exact (h5.not_ge (hsep' _ _ (bu i) (bv i) l h2 h3).le).elim
  · exact e
  · exact (h6.not_ge (hsep' _ _ (bv i) (bu i) l h1 h4).le).elim

omit g in
theorem lockStrict {x : ℝ} (hnt : ¬ TermD x) (j n : ℕ) :
    x * 10^j ≠ n := by
  intro h
  apply hnt
  refine ⟨n,-(j:ℤ),?_⟩
  rw [zpow_neg, zpow_natCast, ← h]
  field_simp

omit g in
private theorem lockFloor {x : ℝ} (hx : 0 < x) (hnt : ¬TermD x) (j s P : ℕ)
    (hP : 1 < P)
    (he : x*10^j*((P:ℝ)-1) = ((s:ℝ)-(s/P:ℕ))*P) :
    s = ⌊x * 10^j⌋₊ := by
  have hlo : ((s/P:ℕ):ℝ)*P ≤ s := by exact_mod_cast Nat.div_mul_le_self s P
  have hup : (s:ℝ)+1 ≤ P*(((s/P:ℕ):ℝ)+1) := by
    exact_mod_cast (show s+1 ≤ P*(s/P+1) from Nat.lt_mul_div_succ s (by omega))
  have hp : 0 < (P:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hP)
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [he]
    linarith
  · apply lt_of_le_of_ne
    · apply le_of_mul_le_mul_right _ hp
      rw [he]
      linarith
    · simpa using lockStrict hnt j (s+1)

theorem exactStart {j n : ℕ → ℕ} {x w : ℝ}
    (hj : Tendsto j atTop atTop) (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x))
    (ha : Tendsto (fun i => scaled A (j i) (n i)) atTop (𝓝 w))
    (hx : 0 < x) (hw : 0 < w) (hnt : ¬TermD x)
    (hq : ∃ u p : ℕ, 0 < p ∧ ∃ b : ℕ, x*10^u*(10^p-1)=b) :
    ∀ᶠ i in atTop, S (n i) = ⌊x*10^(j i)⌋₊ := by
  obtain ⟨u,p,hp,b,hb⟩ := hq
  obtain ⟨v,hv⟩ := pow_unbounded_of_one_lt (1/w) (by norm_num : (1:ℝ)<10)
  let d := u+v+p
  let a := ⌊x * 10^(u+v)⌋₊
  let c := b * 10^v
  have hc : x*10^d = x*10^(u+v)+(c:ℝ) := by
    unfold d c
    push_cast
    rw [← hb,pow_add,pow_add]
    ring
  have hl : (a:ℝ)<x * 10^(u+v) :=
    lt_of_le_of_ne (Nat.floor_le (by positivity)) (Ne.symm (lockStrict hnt _ _))
  have hu : x * 10^(u+v)<(a:ℝ)+1 := Nat.lt_floor_add_one _
  have heq : x/10^p = x*10^(u+v) * (1/(10:ℝ)^d) := by
    unfold d
    rw [pow_add _ (u+v) p]
    field_simp
  have h1 : a * (1/(10:ℝ)^d) < x/10^p := by
    rw [heq]; exact mul_lt_mul_of_pos_right hl (by positivity)
  have h2 : x/10^p < (a+1) * (1/(10:ℝ)^d) := by
    rw [heq]; exact mul_lt_mul_of_pos_right hu (by positivity)
  have h3 : ((a+c:ℕ):ℝ) * (1/(10:ℝ)^d) < x/10^0 := by
    rw [pow_zero,div_one,← mul_div_assoc, mul_one,div_lt_iff₀ (by positivity),hc]
    push_cast
    linarith
  have h4 : x/10^0 < (((a+c:ℕ):ℝ)+1) * (1/(10:ℝ)^d) := by
    rw [pow_zero,div_one,← mul_div_assoc, mul_one,lt_div_iff₀ (by positivity),hc]
    push_cast
    linarith
  obtain ⟨ea,ta⟩ := lockCut (y := S ∘ n) hj hs d p a h1 h2
  obtain ⟨eb,tb⟩ := lockCut (y := S ∘ n) hj hs d 0 (a+c) h3 h4
  have hd : x/10^0 - ((a+c:ℕ):ℝ)*(1/10^d) = x/10^p - a*(1/10^d) := by
    rw [heq,pow_zero,div_one]
    push_cast
    field_simp
    linarith
  rw [hd] at tb
  have hy : x/10^p - a*(1/10^d) < w := by
    have hm : (1:ℝ)/10^d < w := by
      have le : (10:ℝ)^v ≤ 10^d := pow_le_pow_right₀ (by norm_num) (show v ≤ d by unfold d; omega)
      rw [div_lt_iff₀ hw] at hv
      rw [div_lt_iff₀ (by positivity),mul_comm]
      exact hv.trans_le (mul_le_mul_of_nonneg_right le hw.le)
    linarith
  have eq := g.agreeBlocks hj hn hs ha (sub_pos.mpr h1) hy ta tb
    (fun i => ⟨p,j i-d,rfl⟩) (fun i => ⟨0,j i-d,rfl⟩)
  filter_upwards [ea,eb,eq,hj.eventually (eventually_ge_atTop d)] with i e1 e2 e3 hi
  simp only [Function.comp_apply,pow_zero,Nat.div_one] at e1 e2
  rw [Nat.add_mul, ← e3] at e2
  have h0 : S (n i) = S (n i)/10^p + c * 10^(j i-d) := by omega
  apply lockFloor hx hnt _ _ (10^p) (one_lt_pow₀ (by decide) hp.ne')
  have hr : (S (n i):ℝ) = ((S (n i)/10^p:ℕ):ℝ) + c * (10:ℝ)^(j i-d) := by
    exact_mod_cast h0
  rw [show (S (n i):ℝ)-((S (n i)/10^p:ℕ):ℝ) = c * (10:ℝ)^(j i-d) by linarith]
  push_cast
  have ht : (10:ℝ)^(j i) = 10^(j i-d)*10^d := by rw [← pow_add,Nat.sub_add_cancel hi]
  rw [ht,show (c:ℝ)=x*10^d-x*10^(u+v) by linarith]
  unfold d
  rw [pow_add _ (u+v) p]
  ring

end Greedy
end Shannon
end
end

/- Prior -/
section
open Filter Topology
noncomputable section
namespace Shannon
variable {S A j n : ℕ → ℕ} {H : Set ℝ} {x w y : ℝ}

theorem finiteMarks (H : Set ℝ) (r : ℕ) :
    {x : ℝ | 1 ≤ x ∧ x < 10 ∧ Mark H r x}.Finite := by
  let f : ℝ → ℕ := fun x => ⌊10^r * x⌋₊
  let X := {x : ℝ | 1 ≤ x ∧ x < 10 ∧ Mark H r x}
  have mono : StrictMonoOn f X := by
    rintro x ⟨hx,_,a,hg,ha⟩ y ⟨hy,_,b,hk,hb⟩ hxy
    have h := hg.2.2.2.2 y hk.2.2.1 hxy
    have hp := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 10^r)
    have hx0 : 0 ≤ (10:ℝ)^r*x := mul_nonneg (by positivity) (by linarith)
    have hy0 : 0 ≤ (10:ℝ)^r*y := mul_nonneg (by positivity) (by linarith)
    have hfy : ((f x:ℕ):ℝ) + 1 ≤ 10^r*y := by
      have hle : ((f x:ℕ):ℝ) ≤ 10^r*x := Nat.floor_le hx0
      linarith
    exact Nat.lt_of_succ_le (Nat.le_floor (by simpa using hfy : ((f x + 1 : ℕ):ℝ) ≤ 10^r*y))
  refine Set.Finite.of_finite_image ?_ mono.injOn
  apply (Set.finite_Iic (⌊10^r * (10:ℝ)⌋₊)).subset
  rintro _ ⟨v,hv,rfl⟩
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hv.2.1.le (by positivity))

theorem LocalLim.prior (L : LocalLim S j H) (g : Greedy S A)
    (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun i => scaled S (j i) (n i)) atTop (𝓝 x))
    (ha : Tendsto (fun i => scaled A (j i) (n i)) atTop (𝓝 w))
    {u : ℕ → ℕ} (hb : ∀ i, Block (u i) (S (n i)))
    (hu : Tendsto (fun i => (u i:ℝ)/10^j i) atTop (𝓝 y))
    (hy : 0 < y) (hyw : y < w) :
    ∃ z, Gap H z y ∧ z+y ≤ x := by
  have h : ∀ᶠ i in atTop, ∃ k < n i, A k = u i := by
    filter_upwards [hn.eventually (eventually_ge_atTop 2), hu.eventually (lt_mem_nhds hy),
      hu.eventually_lt ha hyw] with i hi h1 h2
    unfold scaled at h2
    rw [div_lt_div_iff_of_pos_right (by positivity)] at h2
    refine g.small _ hi _ ?_ (hb i) (by exact_mod_cast h2)
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity : (0:ℝ)<10^j i)).mp h1
  have h' : ∀ i, ∃ k, (∃ v < n i, A v = u i) → k < n i ∧ A k = u i := by
    intro i
    by_cases b : ∃ v < n i, A v = u i
    · exact ⟨b.choose,fun _ => b.choose_spec⟩
    exact ⟨0,fun e => (b e).elim⟩
  choose k hk using h'
  have ea : Tendsto (fun i => scaled A (j i) (k i)) atTop (𝓝 y) := by
    apply hu.congr'
    filter_upwards [h] with i hi
    simp [scaled,(hk i hi).2]
  have kt := scaled_top_of_limit L.top ea hy
  have le : ∀ᶠ i in atTop, scaled S (j i) (k i)+scaled A (j i) (k i) ≤ scaled S (j i) (n i) := by
    filter_upwards [h] with i hi
    rw [← g.snext]
    exact (g.smono _).monotone (Nat.succ_le_of_lt (hk i hi).1)
  have hI : ∀ᶠ i in atTop, scaled S (j i) (k i) ∈ Set.Icc (y/2) (x+1) := by
    filter_upwards [le, g.late_bound j kt,ea.eventually (lt_mem_nhds (show y/2<y by linarith)),
      hs.eventually (gt_mem_nhds (show x<x+1 by linarith))] with i i1 i2 i3 i4
    constructor <;> linarith
  obtain ⟨z,hz,φ,hφ,hf⟩ := isCompact_Icc.tendsto_subseq' hI.frequently
  have t := hφ.tendsto_atTop
  exact ⟨z,(L.subseq t).gap g (kt.comp t) hf (ea.comp t) (by linarith [hz.1]) hy,
    le_of_tendsto_of_tendsto (hf.add (ea.comp t)) (hs.comp t) (t.eventually le)⟩

theorem LocalLim.int_tail (L : LocalLim S j H) (g : Greedy S A)
    (h : Gap H x w) (c t : ℕ) (hl : 0 < x-c) (hu : x-c < 1)
    (hw : (x-c)/10^t < w) :
    ∃ z, Gap H z ((x-c)/10^t) ∧ z+(x-c)/10^t ≤ x := by
  obtain ⟨n,hn,hs,ha⟩ := L.realize g h
  have h₀ : (c:ℝ) * (1/10^t) < x/10^t :=
    by rw [← mul_div_assoc,mul_one,div_lt_div_iff_of_pos_right (by positivity)]; linarith
  have h₁ : x / 10^t < (c+1) * (1/10^t) :=
    by rw [← mul_div_assoc,mul_one,div_lt_div_iff_of_pos_right (by positivity)]; linarith
  have he := (lockCut (y:=S ∘ n) L.top hs t t c h₀ h₁).2
  rw [← mul_div_assoc,mul_one,← sub_div] at he
  exact L.prior g hn hs ha (fun i => ⟨t, j i-t, rfl⟩) he (by positivity) hw
end Shannon
end
end

/- MakeWorld -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {S A j : ℕ → ℕ} {H : Set ℝ} {x w : ℝ}

lemma CycleData.step (C : CycleData H) (h : Gap H x w) : XP H w := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (x/w) (by norm_num : (1:ℝ)<10)
  obtain ⟨v,hv,_⟩ := (C.preserve r x w h).mp ⟨w,h,(div_lt_iff₀ h.2.1).mp hr⟩
  exact ⟨v,hv⟩

lemma XP.mem (h : XP H x) : x ∈ H := h.choose_spec.2.2.1

lemma XP.scale (h : XP H x) (s : Scales H) (k : ℤ) : XP H (x*10^k) :=
  ⟨_,h.choose_spec.scale s k⟩

lemma LocalLim.earlier (L : LocalLim S j H) (g : Greedy S A) (sc : Scales H) :
    Earlier H := by
  intro x w h k c t lo hi hw
  have p : (0:ℝ) < 10^k := by positivity
  have e : x * 10^(-k) - c = (x - c * 10^k)/10^k := by
    rw [zpow_neg]; field_simp
  have H₁ : 0 < x * 10^(-k) - c := by rw [e]; exact div_pos lo p
  have H₂ : x * 10^(-k) - c < 1 := by rw [e]; exact (div_lt_one p).mpr hi
  have H₃ : (x * 10^(-k) - c)/10^t < w * 10^(-k) := by
    rw [e, div_right_comm, zpow_neg, ← div_eq_mul_inv]
    exact div_lt_div_of_pos_right hw p
  obtain ⟨z,hz,le⟩ := L.int_tail g (h.scale sc (-k)) c t H₁ H₂ H₃
  refine ⟨z*10^k, ?_, ?_⟩
  · have hh := hz.scale sc k
    rw [e,div_right_comm,div_mul_cancel₀ _ p.ne'] at hh
    exact hh
  · rw [e,div_right_comm,zpow_neg,← div_eq_mul_inv] at le
    have hl := mul_le_mul_of_nonneg_right le p.le
    rwa [add_mul, div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ p.ne'] at hl

lemma CycleData.tail (C : CycleData H) (E : Earlier H) (h : XP H x)
    {k : ℤ} {c : ℕ} (l : 0 < x-c*(10:ℝ)^k) (u : x-c*(10:ℝ)^k < 10^k) :
    XP H (x-c*(10:ℝ)^k) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt ((x-c*(10:ℝ)^k)/v) (by norm_num : (1:ℝ)<10)
  rw [div_lt_iff₀ hv.2.1, mul_comm ((10:ℝ)^t) v] at ht
  obtain ⟨z,hz,_⟩ := E x v hv k c t l u ((div_lt_iff₀ (by positivity)).mpr ht)
  have a := (C.step hz).scale C.scales (t:ℤ)
  rwa [zpow_natCast,div_mul_cancel₀ _ (by positivity)] at a

theorem LocalLim.world (L : LocalLim S j H) (g : Greedy S A)
    (av : Avoid S) (sc : Scales H) : World H := by
  have D : CycleData H := by
    refine ⟨sc, ?_, L.short g, finiteMarks H, L.preserve g g.links sc,
      L.unique g g.links⟩
    intro u v huv
    obtain ⟨n,hn,hs,ha⟩ := L.realize g huv
    exact (g.cuts L.top hn hs ha huv.2.1).1
  have e := L.earlier g sc
  refine ⟨D,L.closed,fun hx => L.meets g hx,fun ha hb => L.hole av ha hb,
    fun h m ep => L.near g av h m ep,?_,e⟩
  intro u hu k c hl hr
  have h₀ : 0 < u := by linarith [show 0 ≤ c*(10:ℝ)^k by positivity]
  rw [← L.closed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have he' : 0 < min ε (10^k - (u-c*(10:ℝ)^k)) := lt_min he (by linarith)
  obtain ⟨v,hv,h₁,h₂⟩ := L.near g av h₀ hu he'
  rw [← sub_lt_iff_lt_add',lt_min_iff] at h₂
  have ht := D.tail e hv (k:=k) (c:=c) (by linarith) (by linarith)
  exact ⟨_,ht.mem,by rw [Real.dist_eq,abs_lt];constructor <;> linarith⟩

end Shannon
end
end

/- Escape -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {H : Set ℝ} {x y : ℝ}

lemma xp_fract (W : World H) (hx : XP H x) (hf : 0 < Int.fract x) : XP H (Int.fract x) := by
  have he : x-⌊x⌋₊*(10:ℝ)^(0:ℤ) = Int.fract x := by
    rw [zpow_zero,mul_one,natCast_floor_eq_intCast_floor hx.choose_spec.1.le]; rfl
  rw [← he]
  exact W.toCycleData.tail W.earlier hx (by rwa [he]) (by rw [he,zpow_zero]; exact Int.fract_lt_one _)

lemma fract_shift (x : ℝ) (m : ℕ) :
    Int.fract (Int.fract x * m) = Int.fract (x*m) := by
  rw [Int.fract_eq_fract]
  exact ⟨-⌊x⌋*m,by unfold Int.fract; push_cast; ring⟩

namespace Escape

lemma irr10 (h : Irrational x) (n : ℕ) : Irrational (x*10^n) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.mul_natCast (by positivity : (10:ℕ)^n ≠ 0)

lemma fract_pos (h : Irrational x) : 0 < Int.fract x :=
  lt_of_le_of_ne (Int.fract_nonneg _) (fun e => h.ne_int ⌊x⌋ (sub_eq_zero.mp e.symm))

lemma irr_pure (W : World H) (h : Irrational x) (g : Gap H x y) : PureAt x y := by
  refine (W.toCycleData.pure_or_cyclic g).resolve_right ?_
  rintro ⟨p,hp,k,u,he,_⟩
  apply h.ne_rat ((u:ℚ)/((10:ℚ)^k*(10^p-1)))
  have : (1:ℝ) < 10^p := one_lt_pow₀ (by norm_num) hp.ne'
  push_cast
  rw [eq_div_iff (by positivity), ← mul_assoc,he]

lemma inheritMark (W : World H) {r : ℕ} (h : Irrational x) (hx : Mark H r x)
    (hu : x ≤ 10) (hl : 10 ≤ 10^r * Int.fract x) : Mark H r (Int.fract x) := by
  obtain ⟨w,g,m⟩ := hx
  have hw := g.2.1
  have hf := fract_pos h
  have h10 : x*10 ≤ 10^r*w := by
    obtain ⟨t,_,e⟩ := irr_pure W h g
    have q : x = 10^t*w := (mul_div_cancel₀ x (by positivity : (10:ℝ)^t ≠ 0)).symm.trans
      (by rw [e])
    have ht : t < r := by
      by_contra! ht
      exact m.not_ge (q ▸ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) hw.le)
    rw [q,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) ht) hw.le
  have ex : ∃ i : ℕ, Int.fract x / 10^i < w := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (Int.fract x / w) (by norm_num : (1:ℝ)<10)
    rw [div_lt_iff₀ hw, mul_comm _ w] at hi
    exact ⟨i,(div_lt_iff₀ (by positivity)).mpr hi⟩
  let k := Nat.find ex
  have hk : Int.fract x / 10^k < w := Nat.find_spec ex
  have hb : x ≤ 10^r * (Int.fract x / 10^k) := by
    by_cases hz : k = 0
    · simpa [hz] using hu.trans hl
    have hh := le_of_not_gt (Nat.find_min ex (show k-1 < Nat.find ex by change k-1<k; omega))
    change w ≤ Int.fract x/10^(k-1) at hh
    have hh' := h10.trans (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 10^r))
    rw [show k = k-1+1 by omega, pow_succ,← div_div,← mul_div_assoc]
    exact (le_div_iff₀ (by norm_num)).mpr hh'
  have e : x-⌊x⌋₊*(10:ℝ)^(0:ℤ) = Int.fract x := by
    rw [zpow_zero,mul_one,natCast_floor_eq_intCast_floor g.1.le]; rfl
  have ha := W.earlier x w g 0 ⌊x⌋₊ k (by rwa [e]) (by rw [e,zpow_zero]; exact Int.fract_lt_one _)
    (by rwa [e])
  rw [e] at ha
  obtain ⟨s,gs,le⟩ := ha
  have ms := (W.preserve r _ _ gs).mp ⟨_,gs,by linarith [gs.2.1]⟩
  have hms := ms.scale W.scales (k:ℤ)
  rwa [zpow_natCast,div_mul_cancel₀ _ (by positivity)] at hms


lemma irr_distinct (h : Irrational x) {i j : ℕ} (e : Int.fract (x*10^i) = Int.fract (x*10^j)) :
    i = j := by
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp e
  by_contra hn
  have hp : (10:ℝ)^i ≠ 10^j := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<10)).injective.ne hn
  apply h.ne_rat ((z:ℚ)/(10^i-10^j))
  push_cast
  rwa [eq_div_iff (sub_ne_zero.mpr hp), mul_sub]

theorem small (W : World H) (hx : XP H x) (hi : Irrational x) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, Int.fract (x*10^n) < ε := by
  let f := fun n : ℕ => Int.fract (x*10^n)
  have ir (n : ℕ) : Irrational (f n) := (irr10 hi n).sub_intCast _
  have h0 : XP H (f 0) := by
    simpa [f] using xp_fract W hx (fract_pos hi)
  obtain ⟨w,gw⟩ := h0
  have hw := gw.2.1
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (max (f 0 / w) (10/ε)) (by norm_num : (1:ℝ)<10)
  rw [max_lt_iff,div_lt_iff₀ hw,div_lt_iff₀ he] at hr
  by_contra! hf
  have big (n : ℕ) : 10 ≤ 10^r * f n :=
    hr.2.le.trans (mul_le_mul_of_nonneg_left (hf n) (by positivity))
  have mark (n : ℕ) : Mark H r (f n) := by
    induction n with
    | zero => exact ⟨w,gw,hr.1⟩
    | succ n ih =>
      have e : f (n+1) = Int.fract (f n*10) := by
        simpa only [Nat.cast_ofNat, f,pow_succ,← mul_assoc] using (fract_shift (x*10^n) 10).symm
      have h := ih.scale W.scales 1
      rw [zpow_one] at h
      rw [e]
      exact inheritMark W (by simpa using irr10 (ir n) 1) h
        (by linarith [show f n < 1 from Int.fract_lt_one _]) (by rw [← e]; exact big _)
  let B := (10:ℝ)^r
  have bp : 0 < B := by unfold B; positivity
  let F := fun n : ℕ => B * (B * f n)
  have upper (n : ℕ) : F n ≤ B * B := by
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right bp.le (Int.fract_lt_one _).le) bp.le
  let R (n : ℕ) : Set.Iic ⌊B*B⌋₊ := ⟨⌊F n⌋₊,Nat.floor_mono (upper n)⟩
  have mon {i j} (lt : f i < f j) : (R i).val < (R j).val := by
    obtain ⟨a,ga,ha⟩ := mark i
    have le := ga.2.2.2.2 _ (mark j).choose_spec.1.2.2.1 lt
    have l₁ : B*(B*f i)+B*(B*a) ≤ B*(B*f j) := by
      rw [← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le bp.le) bp.le
    have l₂ : 10 ≤ B*(B*a) := (big i).trans (mul_le_mul_of_nonneg_left ha.le bp.le)
    have l₃ : ((R i).val:ℝ) ≤ B*(B*f i) :=
      Nat.floor_le (mul_nonneg bp.le (mul_nonneg bp.le ga.1.le))
    exact Nat.lt_of_succ_le (Nat.le_floor (show ((R i).val.succ:ℝ) ≤ B*(B*f j) by
      push_cast; linarith))
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite R
  rcases lt_trichotomy (f i) (f j) with lt|e|gt
  · exact (mon lt).ne (congrArg Subtype.val eq)
  · exact ne (irr_distinct hi e)
  · exact (mon gt).ne (congrArg Subtype.val eq.symm)

end Escape

open Escape

lemma irr_z10 (h : Irrational x) (k : ℤ) : Irrational (x*10^k) := by
  simpa only [Rat.cast_zpow,Rat.cast_ofNat] using h.mul_ratCast (by positivity : (10:ℚ)^k ≠ 0)

theorem World.small_fract (W : World H) (hx : XP H x) (hi : Irrational x)
    (p : ℕ) (hp : 0 < p) (k : ℤ) (ε : ℝ) (he : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, Int.fract (x*10^(((p*n:ℕ):ℤ)+k)) < ε := by
  rw [frequently_atTop]
  intro N
  let j := ((p*N:ℕ):ℤ)+k
  obtain ⟨m,hm⟩ := small W (hx.scale W.scales j) (irr_z10 hi j)
    (div_pos he (by positivity : (0:ℝ)<10^p))
  let t := p - m%p
  have et : m+t = p*(m/p+1) := by
    rw [Nat.mul_succ]
    unfold t
    have := Nat.mod_add_div m p
    have := Nat.mod_lt m hp
    omega
  refine ⟨N+(m/p+1),Nat.le_add_right _ _,?_⟩
  have ep : ((p * (N + (m/p+1)):ℕ):ℤ)+k = j + (m:ℤ) + (t:ℤ) := by
    rw [Nat.mul_add,← et]
    unfold j
    push_cast
    ring
  rw [ep,zpow_add₀ (by norm_num : (10:ℝ)≠0),zpow_add₀ (by norm_num : (10:ℝ)≠0),
    zpow_natCast,zpow_natCast,← mul_assoc,← mul_assoc]
  let y := x * 10^j * 10^m
  have l : Int.fract y * 10^t < ε :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (show t ≤ p from
      Nat.sub_le ..)) (Int.fract_nonneg y)).trans_lt ((lt_div_iff₀ (by positivity)).mp hm)
  have sh := fract_shift y (10^t)
  push_cast at sh
  change Int.fract (y * 10^t) < ε
  rw [← sh]
  have nn := Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg y) (by positivity : (0:ℝ) ≤ 10^t))
  have hnn : (0:ℝ) ≤ ⌊Int.fract y * 10^t⌋ := by exact_mod_cast nn
  exact lt_of_le_of_lt (sub_le_self _ hnn) l

theorem World.rational (W : World H) : ∃ x ∈ H, 0 < x ∧ ¬Irrational x := by
  by_contra! ir
  obtain ⟨z,hz,hz0,_⟩ := W.meets (show (0:ℝ)<1 by norm_num)
  obtain ⟨x,hx,hx₀,_⟩ := W.near (by linarith : 0 < z) hz (show (0:ℝ)<1 by norm_num)
  have hi := ir x hx.mem hx.choose_spec.1
  have far (b : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 0 < d → d ≤ b →
      ∀ y ∈ H, ε ≤ dist y (d:ℝ) := by
    induction b with
    | zero => exact ⟨1,one_pos,fun d hd hb => by omega⟩
    | succ b ih =>
      have ne : ((b.succ:ℕ):ℝ) ∉ H := fun hd => Nat.not_irrational _ (ir _ hd (by positivity))
      obtain ⟨δ,hδ,e⟩ := Metric.isOpen_iff.mp W.closed.isOpen_compl _ ne
      obtain ⟨ε,he,h⟩ := ih
      refine ⟨min ε δ,lt_min he hδ,?_⟩
      intro d hd hb y hy
      rcases Nat.eq_or_lt_of_le hb with rfl|lt
      · exact (min_le_right _ _).trans (le_of_not_gt fun f => e (Metric.mem_ball.mpr f) hy)
      exact (min_le_left _ _).trans (h d hd (by omega) y hy)
  obtain ⟨ε,he,F⟩ := far 10
  let δ := min ε (Int.fract x)
  have hδ : 0 < δ := lt_min he (fract_pos hi)
  have ex := small W hx hi hδ
  let n := Nat.find ex
  have hn : Int.fract (x*10^n) < δ := Nat.find_spec ex
  have nz : n ≠ 0 := by
    intro e
    rw [e,pow_zero,mul_one] at hn
    exact hn.not_ge (min_le_right ..)
  let a := x * 10^(n-1)
  let y := Int.fract a * 10
  have ha : δ ≤ Int.fract a :=
    le_of_not_gt (Nat.find_min ex (show n-1 < Nat.find ex by change n-1<n; omega))
  have hy : y ∈ H := by
    have h := hx.scale W.scales ((n-1:ℕ):ℤ)
    rw [zpow_natCast] at h
    simpa only [y,zpow_one] using ((xp_fract W h (fract_pos (irr10 hi (n-1)))).scale W.scales 1).mem
  have ht : Int.fract y < δ := by
    have e := fract_shift a 10
    rw [Nat.cast_ofNat] at e
    unfold y
    rw [e,show a*10 = x*10^n from by unfold a; rw [mul_assoc,← pow_succ, Nat.sub_add_cancel (by omega)]]
    exact hn
  have h0 : 0 < y := by unfold y; linarith
  have h1 : y ≤ 10 := by unfold y; linarith [Int.fract_lt_one a]
  have h2 : y - ⌊y⌋₊ = Int.fract y := by rw [natCast_floor_eq_intCast_floor h0.le]; rfl
  have hd : 0 < ⌊y⌋₊ := by
    have : (0:ℝ) < ⌊y⌋₊ := by unfold y at *; linarith
    exact_mod_cast this
  have hh := F _ hd (show ⌊y⌋₊ ≤ 10 by exact_mod_cast (Nat.floor_le h0.le).trans h1) y hy
  rw [Real.dist_eq,h2,abs_of_nonneg (Int.fract_nonneg _)] at hh
  exact ht.not_ge ((min_le_left _ _).trans hh)

end Shannon
end
end

/- machine.Ray -/
section
open Filter Topology
noncomputable section
namespace Shannon

lemma fract_repeat {x : ℝ} (hx : ¬Irrational x) :
    ∃ k p : ℕ, 0 < p ∧ Int.fract (x*10^(k+p)) = Int.fract (x*10^k) := by
  obtain ⟨q,rfl⟩ := exists_rat_of_not_irrational hx
  have hd : (0:ℤ) < q.den := by exact_mod_cast q.den_pos
  let f (n : ℕ) : Set.Ico (0:ℤ) q.den :=
    ⟨q.num * 10^n % (q.den:ℤ), Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩
  have eq (n : ℕ) : Int.fract ((q : ℝ) * 10^n) = ((f n).val : ℝ) / q.den := by
    rw [Rat.cast_def, div_mul_eq_mul_div, show (q.num:ℝ)*10^n =
      ((q.num * 10^n : ℤ) : ℝ) by push_cast; rfl, Int.fract_div_intCast_eq_div_intCast_mod]
  obtain ⟨i,j,hn,hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog h : i < j generalizing i j
  · exact this j i hn.symm hf.symm (lt_of_le_of_ne (le_of_not_gt h) hn.symm)
  refine ⟨i,j-i,by omega,?_⟩
  rw [Nat.add_sub_of_le h.le, eq, eq, hf]

namespace Zoom

def Period (r : ℝ) (p : ℕ) := 0 < p ∧ ∃ m : ℕ, r*10^p = r + m

theorem period_exists {x : ℝ} (hx : ¬Irrational x) :
    ∃ k p : ℕ, Period (Int.fract (x*10^k)) p := by
  obtain ⟨k,p,hp,h⟩ := fract_repeat hx
  rw [pow_add, ← mul_assoc, Int.fract_eq_fract] at h
  obtain ⟨z,hz⟩ := h
  let y := x*10^k
  let w : ℤ := z - ⌊y⌋ * (10^p-1)
  have hw : Int.fract y * 10^p = Int.fract y + (w : ℝ) := by
    change y*10^p-y = (z:ℝ) at hz
    unfold w Int.fract
    push_cast
    rw [← hz]
    ring
  have hw' : 0 ≤ (w : ℝ) := by
    have : (1:ℝ) ≤ 10^p := one_le_pow₀ (by norm_num)
    nlinarith [Int.fract_nonneg y]
  exact ⟨k,p,hp,w.toNat,by rw [← Int.cast_natCast, Int.toNat_of_nonneg (show 0 ≤ w by exact_mod_cast hw')]; exact hw⟩

end Zoom
end Shannon
end
end

/- Rotation -/
section
open Filter Topology
noncomputable section
namespace Shannon

theorem World.start_isolated {H : Set ℝ} (W : World H) {x : ℝ} (hx : x ∈ H)
    (hp : 0 < x) (hn : ¬ FromR H x) : XP H x := by
  unfold FromR at hn
  push Not at hn
  obtain ⟨ε,hε,h⟩ := hn
  obtain ⟨y,f,l,r⟩ := W.near hp hx hε
  rwa [l.eq_or_lt.resolve_right fun lt => r.not_ge (h _ f.mem lt)]

namespace Rot

variable {x w : ℝ} {k p t : ℕ}

def D (x : ℝ) (i : ℕ) := Int.fract (x*10^i)

def Rep (x : ℝ) (p : ℕ) : Prop := ∀ᶠ n : ℕ in atTop, D x (n+p) = D x n

theorem trans_add {P : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, P n) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, P (n+t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨N,fun n h => hN _ (by omega)⟩

theorem trans_sub {P : ℕ → Prop} (t : ℕ) (h : ∀ᶠ n : ℕ in atTop, P (n+t)) :
    ∀ᶠ n : ℕ in atTop, P n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N+t,?_⟩
  intro n h
  simpa [Nat.sub_add_cancel (by omega : t≤n)] using hN (n-t) (by omega)

theorem frac_add (x : ℝ) (k t : ℕ) : D x (k+t) = Int.fract (D x k*10^t) := by
  unfold D
  rw [pow_add,← mul_assoc]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (fract_shift (x*10^k) (10^t)).symm

theorem cycle_eq (h : D x (k+p) = D x k) (n : ℕ) (hn : k ≤ n) : D x (n+p) = D x n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_right_comm,frac_add _ (k+p),h,← frac_add]

theorem period_eq (h : ∃ a : ℕ, D x k*(10^p-1)=a) : D x (k+p) = D x k := by
  obtain ⟨a,ha⟩ := h
  rw [frac_add,show D x k *10^p = D x k + a by linarith,Int.fract_add_natCast]
  exact Int.fract_eq_self.mpr ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem stream (hx : 0 < x) (hr : ¬Irrational x) :
    ∃ u p : ℕ, 0 < p ∧ ∃ b : ℕ, x*10^u*(10^p-1)=b := by
  obtain ⟨u,p,hp,h⟩ := fract_repeat hr
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp h
  rw [pow_add,← mul_assoc,← mul_sub_one] at hz
  have hb : (0:ℝ) ≤ z := by
    rw [← hz]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  exact ⟨u,p,hp,z.toNat,by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg (by exact_mod_cast hb)]⟩

theorem term_zero (ht : TermD x) : ∀ᶠ n in atTop, D x n = 0 := by
  obtain ⟨c,q,rfl⟩ := ht
  filter_upwards [eventually_ge_atTop (-q).toNat] with n hn
  have he : q+(n:ℤ) ≥ 0 := by omega
  rw [D,mul_assoc,← zpow_natCast,← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),
    ← Int.toNat_of_nonneg he,zpow_natCast]
  exact_mod_cast Int.fract_natCast (R:=ℝ) (c*10^(q+n).toNat)

theorem displacement (h : DigCut x w) : ∃ t, ∀ᶠ n in atTop, D w (n+t) = D x n := by
  obtain ⟨t,q,c,rfl,_⟩ := h
  refine ⟨t,?_⟩
  filter_upwards [eventually_ge_atTop (-q).toNat] with n hn
  have he : q+(n:ℤ) ≥ 0 := by omega
  rw [D,D,Nat.add_comm,pow_add,← mul_assoc,div_mul_cancel₀ _ (by positivity),sub_mul,
    mul_assoc (c:ℝ),← zpow_natCast (n:=n),← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),
    ← Int.toNat_of_nonneg he,zpow_natCast]
  simpa only [zpow_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    Int.fract_sub_natCast (x*10^n) (c*10^(q+n).toNat)

theorem rational_cut (h : DigCut x w) (hr : ¬Irrational x) : ¬Irrational w := by
  obtain ⟨t,q,c,rfl,_⟩ := h
  obtain ⟨b,rfl⟩ := exists_rat_of_not_irrational hr
  intro hi
  apply hi.ne_rat ((b-c*(10:ℚ)^q)/10^t)
  push_cast
  rfl

theorem rational_start (h : DigCut x w) (hr : ¬Irrational w) : ¬Irrational x := by
  obtain ⟨t,q,c,h,_⟩ := h
  obtain ⟨b,rfl⟩ := exists_rat_of_not_irrational hr
  intro hi
  apply hi.ne_rat (b*10^t+c*(10:ℚ)^q)
  push_cast
  rw [eq_div_iff (by positivity)] at h
  linarith

theorem same_period (h : DigCut x w) (hp : Rep x p) : Rep w p := by
  obtain ⟨t,ht⟩ := displacement h
  apply trans_sub t
  filter_upwards [ht,trans_add ht p,hp] with n hn hn' he
  rw [Nat.add_right_comm n t p,hn',he,hn]

end Rot
end Shannon
end
end

/- machine.Window -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

structure Ray (r : ℝ) (p : ℕ) : Prop where
  pos : 0 < r
  le : r ≤ 1
  period : Period r p

def C (r : ℝ) (p n : ℕ) := r * 10^(p*n)

def Fixed (H : Set ℝ) (r : ℝ) (p : ℕ) (z : ℝ) :=
  ∀ᶠ n : ℕ in atTop, C r p n + z ∈ H

theorem Ray.big (R : Ray r p) : (1:ℝ) < 10^p :=
  one_lt_pow₀ (by norm_num) R.period.1.ne'

theorem Ray.pow (R : Ray r p) :
    Tendsto (fun n : ℕ => (10:ℝ)^(p*n)) atTop atTop := by
  simpa only [pow_mul] using tendsto_pow_atTop_atTop_of_one_lt R.big

theorem Ray.grow (R : Ray r p) : Tendsto (C r p) atTop atTop :=
  R.pow.const_mul_atTop R.pos

theorem Ray.jump (R : Ray r p) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, C r p n + d < C r p (n+1) := by
  filter_upwards [(R.grow.atTop_mul_const (sub_pos.mpr R.big)).eventually
    (eventually_gt_atTop d)] with n h
  simp only [C,Nat.mul_succ,pow_add] at *
  linarith

theorem Ray.valid (R : Ray r p) (a : ℝ) (b : ℝ) (hb : r < 1 ∨ b < 0) :
    ∀ᶠ n : ℕ in atTop, 0 < C r p n + a ∧ C r p n + b < 10^(p*n) := by
  have h : ∀ᶠ n : ℕ in atTop, b < (1-r)*10^(p*n) := by
    rcases hb with hr|hb
    · exact (R.pow.const_mul_atTop (sub_pos.mpr hr)).eventually (eventually_gt_atTop _)
    · exact Eventually.of_forall fun n => hb.trans_le
        (mul_nonneg (sub_nonneg.mpr R.le) (by positivity))
  filter_upwards [h,R.grow.eventually (eventually_gt_atTop (-a))] with n h₁ h₂
  simp only [C] at *
  constructor <;> linarith

theorem take_tail (W : World H) {x y : ℝ} (k c : ℕ)
    (he : y = x + c * (10:ℝ)^k) (hx : 0 < x) (hl : x < 10^k) (hy : y ∈ H) :
    x ∈ H := by
  have h : y - c * (10:ℝ)^(k:ℤ) = x := by rw [zpow_natCast,he,add_sub_cancel_right]
  simpa only [h] using W.tails y hy (k:ℤ) c (by rwa [h]) (by rwa [h,zpow_natCast])

theorem Ray.drop (R : Ray r p) (W : World H) (a b : ℝ) (hb : r < 1 ∨ b < 0) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ∀ z ∈ Set.Icc a b,
      C r p m + z ∈ H → C r p n + z ∈ H := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (R.valid a b hb)
  obtain ⟨c,hc⟩ := R.period.2
  filter_upwards [eventually_ge_atTop N] with n hn
  intro m hm z hz
  induction m,hm using Nat.le_induction with
  | base => exact id
  | succ m hm ih =>
    intro h
    apply ih
    have val := hN m (hn.trans hm)
    apply take_tail W (p*m) c _ _ _ h
    · unfold C
      rw [Nat.mul_succ,pow_add,mul_comm ((10:ℝ)^(p*m)),← mul_assoc,hc]
      ring
    · exact val.1.trans_le (add_le_add_right hz.1 _)
    · exact (add_le_add_right hz.2 _).trans_lt val.2

theorem Fixed.mul (h : Fixed H r p z) (W : World H) :
    Fixed H r p (z * 10^p) := by
  have e : ∀ᶠ n in atTop, C r p (n+1) + z * 10^p ∈ H := by
    filter_upwards [h] with n hn
    simpa only [C,Nat.mul_succ,pow_add,zpow_natCast,add_mul,mul_assoc] using
      (W.scales _ (p:ℤ)).mp hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp e
  filter_upwards [eventually_ge_atTop (N+1)] with m hm
  simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using hN (m-1) (by omega)

theorem Ray.extract (R : Ray r p) (W : World H) (a b : ℝ) (hb : r < 1 ∨ b < 0)
    (h : ∀ N : ℕ, ∃ m ≥ N, ∃ x ∈ Set.Icc a b, C r p m + x ∈ H) :
    ∃ x ∈ Set.Icc a b, Fixed H r p x := by
  choose m hm x hx hh using h
  obtain ⟨y,hy,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hx
  refine ⟨y,hy,?_⟩
  filter_upwards [R.drop W a b hb] with n hn
  apply W.closed.mem_of_tendsto (ht.const_add _)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with i hi
  exact hn _ (hi.trans (hm (φ i))) _ (hx (φ i)) (hh _)

theorem Ray.shift (R : Ray r p) (N : ℕ) {d : ℝ}
    (hd : 0 < d) (he : d < 1 / (10:ℝ)^(p*N)) :
    ∃ m ≥ N, 1 ≤ d * (10:ℝ)^(p*m) ∧ d * (10:ℝ)^(p*m) ≤ 10^p := by
  have he' := (lt_div_iff₀ (by positivity)).mp he
  rw [pow_mul] at he'
  have he'' : ((10:ℝ)^p)^N ≤ 1/d := (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact he'.le)
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near ((one_le_pow₀ R.big.le).trans he'') R.big
  have hn : N ≤ n+1 := ((pow_lt_pow_iff_right₀ R.big).mp (he''.trans_lt h₂)).le
  refine ⟨n+1,hn,?_⟩
  rw [pow_mul]
  constructor
  · rw [mul_comm]
    exact ((div_lt_iff₀ hd).mp h₂).le
  · rw [pow_succ,← mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    rw [mul_comm]
    exact (le_div_iff₀ hd).mp h₁

theorem Ray.right (R : Ray r p) (W : World H) (hr : r < 1) (h : FromR H r) :
    ∃ x > (0:ℝ), Fixed H r p x := by
  suffices ∃ x ∈ Set.Icc 1 ((10:ℝ)^p), Fixed H r p x by
    obtain ⟨x,hx,hf⟩ := this
    exact ⟨x,zero_lt_one.trans_le hx.1,hf⟩
  apply R.extract W _ _ (.inl hr)
  intro N
  obtain ⟨y,hy,h₁,h₂⟩ := h (1 / (10:ℝ)^(p*N)) (by positivity)
  obtain ⟨m,hm,hx⟩ := R.shift N (sub_pos.mpr h₁) (by linarith)
  refine ⟨m,hm,_,hx,?_⟩
  unfold C
  rw [← add_mul,add_sub_cancel]
  simpa only [zpow_natCast] using (W.scales _ ((p*m:ℕ):ℤ)).mp hy

theorem Ray.left (R : Ray r p) (W : World H) (h : FromL H r) :
    ∃ x < (0:ℝ), Fixed H r p x := by
  suffices ∃ x ∈ Set.Icc (-(10:ℝ)^p) (-1), Fixed H r p x by
    obtain ⟨x,hx,hf⟩ := this
    exact ⟨x,hx.2.trans_lt (by norm_num),hf⟩
  apply R.extract W _ _ (.inr (by norm_num))
  intro N
  obtain ⟨y,hy,h₁,h₂⟩ := h (1 / (10:ℝ)^(p*N)) (by positivity)
  obtain ⟨m,hm,hx⟩ := R.shift N (sub_pos.mpr h₂) (by linarith)
  refine ⟨m,hm,-((r-y)*10^(p*m)),⟨neg_le_neg hx.2,neg_le_neg hx.1⟩,?_⟩
  unfold C
  rw [← sub_eq_add_neg,← sub_mul,sub_sub_cancel]
  simpa only [zpow_natCast] using (W.scales _ ((p*m:ℕ):ℤ)).mp hy

end Zoom
end Shannon
end
end

/- machine.Tail -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

variable {x : ℝ}

theorem tail_form (hp : 0 < x) (hn : ¬TermD x) (k : ℕ) :
    0 < Int.fract (x * 10^k) ∧ ∃ c : ℕ, x * 10^k = Int.fract (x * 10^k) + c := by
  let y := x * 10^k
  let c := ⌊y⌋.toNat
  have e : y = Int.fract y + c := by
    have h : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr (by unfold y; positivity)
    rw [show (c:ℝ) = (⌊y⌋:ℝ) by unfold c; rw [← Int.cast_natCast,Int.toNat_of_nonneg h]]
    unfold Int.fract
    ring
  refine ⟨lt_of_le_of_ne (Int.fract_nonneg y) ?_,c,e⟩
  intro h
  apply hn
  refine ⟨c,-(k:ℤ),?_⟩
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,eq_div_iff (by positivity)]
  change 0 = Int.fract y at h
  simpa only [← h,zero_add] using e

theorem shift_r (W : World H) (hp : 0 < x) (hn : ¬TermD x) (k : ℕ)
    (hr : FromR H x) : FromR H (Int.fract (x*10^k)) := by
  obtain ⟨hf,c,hc⟩ := tail_form hp hn k
  intro ε hε
  obtain ⟨y,hy,hy₁,hy₂⟩ := hr (min ε (1-Int.fract (x*10^k)) / 10^k)
    (div_pos (lt_min hε (sub_pos.mpr (Int.fract_lt_one _))) (by positivity))
  have h₁ := mul_lt_mul_of_pos_right hy₁ (by positivity : (0:ℝ) < 10^k)
  have h₂ := lt_min_iff.mp ((lt_div_iff₀ (by positivity)).mp
    (show y-x < min ε (1-Int.fract (x*10^k)) / 10^k by linarith))
  have hm := (W.scales _ (k:ℤ)).mp hy
  rw [zpow_natCast] at hm
  refine ⟨y*10^k-c,?_,by linarith,by linarith⟩
  apply take_tail W 0 c _ _ _ hm <;> try rw [pow_zero]
  all_goals linarith

theorem shift_l (W : World H) (hp : 0 < x) (hn : ¬TermD x) (k : ℕ)
    (hl : FromL H x) : FromL H (Int.fract (x*10^k)) := by
  obtain ⟨hf,c,hc⟩ := tail_form hp hn k
  intro ε hε
  obtain ⟨y,hy,hy₁,hy₂⟩ := hl (min ε (Int.fract (x*10^k)) / 10^k)
    (div_pos (lt_min hε hf) (by positivity))
  have h₁ := mul_lt_mul_of_pos_right hy₂ (by positivity : (0:ℝ) < 10^k)
  have h₂ := lt_min_iff.mp ((lt_div_iff₀ (by positivity)).mp
    (show x-y < min ε (Int.fract (x*10^k)) / 10^k by linarith))
  have hm := (W.scales _ (k:ℤ)).mp hy
  rw [zpow_natCast] at hm
  refine ⟨y*10^k-c,?_,by linarith,by linarith⟩
  apply take_tail W 0 c _ _ _ hm <;> try rw [pow_zero]
  all_goals linarith [Int.fract_lt_one (x*10^k)]

end Zoom
end Shannon
end
end

/- Offset -/
section
open Filter Topology
noncomputable section
namespace Shannon
variable {H : Set ℝ} {x y : ℝ}

lemma fract_sum (x y : ℝ) : Int.fract (x+y) = Int.fract (Int.fract x + Int.fract y) := by
  rw [Int.fract_eq_fract]
  exact ⟨⌊x⌋+⌊y⌋,by unfold Int.fract; push_cast; ring⟩

theorem World.rational_offset {b r : ℝ} {p : ℕ} (W : World H) (hr : Zoom.Ray r p) (k : ℤ)
    (hg : ∀ᶠ n in atTop, Gap H (Zoom.C r p n - b) ((Zoom.C r p n - b)*10^k / 10^(p*n))) :
    ¬ Irrational b := by
  intro hb
  obtain ⟨m,hm⟩ := hr.period.2
  have hrq : r = (((m:ℚ)/(10^p-1)):ℚ) := by
    have := hr.big
    push_cast
    rw [eq_div_iff (by positivity)]
    linarith
  let u := Int.fract (r-b)
  have hi : Irrational u := by
    unfold u
    rw [hrq]
    exact (hb.ratCast_sub _).sub_intCast _
  have hu : 0 < u := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hi.ne_zero)
  have hu1 : u < 1 := Int.fract_lt_one _
  have fe (n : ℕ) : Int.fract (Zoom.C r p n - b) = u := by
    induction n with
    | zero => simp [Zoom.C,u]
    | succ n ih =>
      rw [show Zoom.C r p (n+1)-b = (Zoom.C r p n-b) + ((m*10^(p*n):ℕ):ℝ) by
        unfold Zoom.C
        rw [Nat.mul_succ,add_comm,pow_add,← mul_assoc,hm]
        push_cast
        ring,Int.fract_add_natCast, ih]
  obtain ⟨i,gi⟩ := hg.exists
  have xu := xp_fract W ⟨_,gi⟩ (by rw [fe]; exact hu)
  rw [fe] at xu
  obtain ⟨w,gw⟩ := xu
  have fr := W.small_fract ⟨w,gw⟩ hi p hr.period.1 (-k) (min w (1-u))
    (lt_min gw.2.1 (sub_pos.mpr hu1))
  obtain ⟨n,hs,g,hn⟩ := (fr.and_eventually (hg.and (eventually_ge_atTop k.toNat))).exists
  let v := Zoom.C r p n - b
  let j := ((p*n:ℕ):ℤ) + -k
  have j0 : 0 ≤ j := by
    have := Nat.le_mul_of_pos_left n hr.period.1
    unfold j; omega
  let a := Int.fract (u*10^j)
  have ha : 0 < a := Escape.fract_pos (irr_z10 hi j)
  have hw : a < w := (lt_min_iff.mp hs).1
  have hlu : a + u < 1 := by linarith [show a < 1-u from (lt_min_iff.mp hs).2]
  have hh : v*10^j + v ∈ H := by
    have h := (W.scales _ j).mp g.2.2.2.1
    rw [add_mul] at h
    convert h using 2
    unfold v j
    rw [zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),zpow_natCast,zpow_neg]
    field_simp
  have fx : Int.fract (v*10^j) = a := by
    have sh := fract_shift v (10^j.toNat)
    push_cast at sh
    rw [← zpow_natCast,Int.toNat_of_nonneg j0,show Int.fract v = u from fe n] at sh
    exact sh.symm
  have e : (v*10^j+v) - ⌊v*10^j+v⌋₊ * (10:ℝ)^(0:ℤ) = a+u := by
    have hv : 0 < v := g.1
    rw [zpow_zero,mul_one,natCast_floor_eq_intCast_floor (by positivity),← Int.fract,
      fract_sum,fx,show Int.fract v = u from fe n,Int.fract_eq_self.mpr ⟨by positivity,hlu⟩]
  have ht := W.tails _ hh 0 ⌊v*10^j+v⌋₊ (by rw [e]; positivity) (by rwa [e,zpow_zero])
  rw [e] at ht
  linarith [gw.2.2.2.2 _ ht (by linarith)]
end Shannon
end
end

/- Carry -/
section
open Filter Topology
noncomputable section
namespace Shannon
namespace Rot
variable {S A j : ℕ → ℕ} {H : Set ℝ} {x y w : ℝ} {n p : ℕ}

theorem decomp (hp : 0 < x) (i : ℕ) :
    D x i = x * 10^i - ⌊x * 10^i⌋₊ := by
  rw [natCast_floor_eq_intCast_floor (by positivity)]
  rfl

theorem endpoint (g : Greedy S A) (L : LocalLim S j H) (h : Gap H x w)
    (hr : ¬Irrational x) (ht : ¬TermD x)
    (hy : XP H (x+w)) (hyr : ¬Irrational (x+w)) (hyt : ¬TermD (x+w)) :
    ∀ᶠ i in atTop, D x (j i) + D w (j i) < 1 := by
  obtain ⟨n,hn,hs,ha⟩ := L.realize g h
  have h₁ := g.exactStart L.top hn hs ha h.1 h.2.1 ht (stream h.1 hr)
  have h₂ := g.exactTerm L.top hn hs ha h.2.1 h₁
  obtain ⟨u,gy⟩ := hy
  obtain ⟨m,hm,hs',ha'⟩ := L.realize g gy
  have h₃ := g.exactStart L.top hm hs' ha' gy.1 gy.2.1 hyt (stream gy.1 hyr)
  have ht₂ : ∀ᶠ i in atTop, 2 ≤ A (n i+1) := by
    have h := g.inj.nat_tendsto_atTop.eventually (eventually_ge_atTop 2)
    exact hn.eventually (trans_add h 1)
  filter_upwards [h₁,h₂,h₃,ht₂] with i si ai mi ti
  have bd : (S (m i):ℝ) < (S (n i+1):ℝ) + 2 := by
    rw [g.succ,Nat.cast_add,si,ai,mi]
    have h₄ := Nat.floor_le (show 0 ≤ (x+w) * 10^j i from mul_nonneg gy.1.le (by positivity))
    linarith [Nat.lt_floor_add_one (x*10^j i),Nat.lt_floor_add_one (w*10^j i)]
  have le : m i ≤ n i+1 := by
    by_contra! e
    have hh := g.linkMono.monotone e
    rw [g.succ] at hh
    have b : S (m i) < S (n i+1) + 2 := by exact_mod_cast bd
    omega
  have h₄ : (S (m i):ℝ) ≤ (S (n i+1):ℝ) := by exact_mod_cast g.linkMono.monotone le
  rw [g.succ,Nat.cast_add,si,ai,mi] at h₄
  rw [decomp h.1,decomp h.2.1]
  linarith [Nat.lt_floor_add_one ((x+w)*10^j i)]

theorem nt_scale (hnt : ¬TermD x) (d : ℕ) : ¬TermD (x*10^d) := by
  rintro ⟨a,k,h⟩
  apply hnt
  refine ⟨a,k-d,?_⟩
  rw [zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0),zpow_natCast,← mul_div_assoc,← h,mul_div_cancel_right₀ _ (by positivity)]

theorem rat_scale (hr : ¬Irrational x) (d : ℕ) : ¬Irrational (x*10^d) := by
  obtain ⟨b,rfl⟩ := exists_rat_of_not_irrational hr
  intro i
  exact i.ne_rat (b*10^d) (by push_cast; rfl)

theorem every (g : Greedy S A) (L : LocalLim S j H) (h : Gap H x w)
    (hr : ¬Irrational x) (ht : ¬TermD x)
    (hy : XP H (x+w)) (hyr : ¬Irrational (x+w)) (hyt : ¬TermD (x+w)) (W : World H) :
    ∀ᶠ n in atTop, D x n + D w n < 1 := by
  obtain ⟨k,p,hp,e⟩ := fract_repeat hr
  have cx : Rep x p := eventually_atTop.mpr ⟨k,cycle_eq e⟩
  have cw := same_period (W.form _ _ h) cx
  have first : ∀ᶠ i in atTop, ∀ d ∈ Finset.range p, D x (j i + d) + D w (j i+d) < 1 := by
    apply (eventually_all_finset _).mpr
    intro d _
    have hd := h.scale W.scales (d:ℤ)
    have hy' := hy.scale W.scales (d:ℤ)
    rw [zpow_natCast] at hd hy'
    have h₀ := nt_scale hyt d
    have h₁ := rat_scale hyr d
    rw [add_mul] at hy' h₀ h₁
    filter_upwards [endpoint g L hd (rat_scale hr d) (nt_scale ht d) hy' h₁ h₀] with i hi
    simpa only [D,Nat.add_comm (j i),pow_add,← mul_assoc] using hi
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cx.and cw)
  obtain ⟨i,hi,hi'⟩ := (first.and (L.top.eventually_ge_atTop N)).exists
  refine eventually_atTop.mpr ⟨j i,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases b : n-j i < p
    · simpa [Nat.add_sub_of_le hn] using hi (n-j i) (Finset.mem_range.mpr b)
    have hnp : j i ≤ n-p := by omega
    obtain ⟨h₁,h₂⟩ := hN (n-p) (hi'.trans hnp)
    rw [Nat.sub_add_cancel (by omega)] at h₁ h₂
    rw [h₁,h₂]
    exact ih _ (by omega) hnp

theorem rat_sum (h : DigCut x w) (hr : ¬Irrational x) : ¬Irrational (x+w) :=
  fun hs => (rational_cut h hr) ((Irrational.add_cases hs).resolve_left hr)

theorem fall (hp : 0 < x) (ht : ¬TermD x) (hs : TermD (x+w)) :
    ∀ᶠ n in atTop, D x n + D w n = 1 := by
  filter_upwards [term_zero hs] with n hn
  have hx := (Zoom.tail_form hp ht n).1
  rw [D,add_mul,fract_sum,Int.fract_eq_iff] at hn
  obtain ⟨z,hz⟩ := hn.2.2
  rw [sub_zero] at hz
  have h0 : (0:ℝ) < z := by rw [← hz]; exact add_pos_of_pos_of_nonneg hx (Int.fract_nonneg _)
  have h2 : (z:ℝ) < 2 := by
    linarith [Int.fract_lt_one (x*10^n),Int.fract_lt_one (w*10^n)]
  have a : 0 < z := by exact_mod_cast h0
  have b : z < 2 := by exact_mod_cast h2
  simpa only [D,show z=1 by omega,Int.cast_one] using hz

def Starts (H : Set ℝ) : Prop := ∀ x∈H, 0<x → ¬Irrational x → ¬TermD x → XP H x

theorem rise (g : Greedy S A) (L : LocalLim S j H) (W : World H) (I : Starts H)
    (h : Gap H x w) (hr : ¬Irrational x) (ht : ¬TermD x) (hs : ¬TermD (x+w)) :
    ∀ᶠ n in atTop, D x n + D w n = D (x+w) n := by
  have hyr := rat_sum (W.form _ _ h) hr
  have hy := I _ h.2.2.2.1 (add_pos h.1 h.2.1) hyr hs
  filter_upwards [every g L h hr ht hy hyr hs W] with n hn
  unfold D at hn ⊢
  rw [add_mul,fract_sum,Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _),hn⟩]

theorem noCarry (g : Greedy S A) (L : LocalLim S j H) (W : World H) (I : Starts H)
    (x w : ℝ) (h : Gap H x w) (hr : ¬Irrational x) (ht : ¬TermD x) :
    ∀ᶠ n : ℕ in atTop, Int.fract (x*10^n) + Int.fract (w*10^n) ≤ 1 := by
  by_cases hs : TermD (x+w)
  · exact (fall h.1 ht hs).mono fun _ e => e.le
  exact (rise g L W I h hr ht hs).mono fun _ e => e.le.trans (Int.fract_lt_one _).le

end Rot
end Shannon
end
end

/- Mean -/
section
open Filter Topology
noncomputable section
namespace Shannon.Rot
variable {S A j : ℕ → ℕ} {H : Set ℝ} {x w μ : ℝ} {k p : ℕ}

def Sum (x : ℝ) (p n : ℕ) : ℝ := ∑ i ∈ Finset.range p, D x (n+i)

def Avg (x : ℝ) (p : ℕ) (μ : ℝ) : Prop := ∀ᶠ n in atTop, Sum x p n = μ

lemma const_sum (h : D x (k+p) = D x k) : Avg x p (Sum x p k) := by
  apply eventually_atTop.2
  refine ⟨k,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    have e := Finset.sum_range_succ' (fun i => D x (n+i)) p
    rw [Finset.sum_range_succ,cycle_eq h n hn,Nat.add_zero] at e
    unfold Sum
    simp_rw [show ∀ i : ℕ, n+1+i=n+(i+1) from fun i => by omega]
    exact (add_right_cancel e).symm

lemma follow (h : DigCut x w) (ha : Avg x p μ) : Avg w p μ := by
  obtain ⟨t,ht⟩ := displacement h
  apply trans_sub t
  have e : ∀ᶠ n in atTop, ∀ i ∈ Finset.range p, D w (n+i+t)=D x (n+i) :=
    (eventually_all_finset _).mpr (fun i _ => trans_add ht i)
  filter_upwards [e,ha] with n en hn
  rw [← hn]
  exact Finset.sum_congr rfl fun i hi => by rw [Nat.add_right_comm]; exact en i hi

lemma doubling {f : ℕ → ℝ} (h : DigCut x w) (ha : Avg x p μ)
    (he : ∀ᶠ n in atTop, D x n + D w n = f n) :
    ∀ᶠ n in atTop, (∑ i ∈ Finset.range p, f (n+i)) = 2*μ := by
  have e : ∀ᶠ n in atTop, ∀ i ∈ Finset.range p, D x (n+i)+D w (n+i)=f (n+i) :=
    (eventually_all_finset _).mpr (fun i _ => trans_add he i)
  filter_upwards [ha,follow h ha,e] with n h₁ h₂ en
  rw [two_mul,Finset.sum_congr rfl (fun i hi => (en i hi).symm),Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) h₁ h₂

lemma sum_lt (x : ℝ) (hp : 0 < p) (n : ℕ) : Sum x p n < p := by
  have e : (∑ i ∈ Finset.range p, D x (n+i)) < ∑ _ ∈ Finset.range p, (1:ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hp⟩
      (fun i _ => Int.fract_lt_one _)
  simpa [Sum] using e

lemma finite_chain (g : Greedy S A) (L : LocalLim S j H) (W : World H) (I : Starts H)
    (hp : 0 < p) (b : ℕ) (hx : x ∈ H) (hx0 : 0 < x) (hr : ¬Irrational x)
    (ht : ¬TermD x) (ha : Avg x p μ) (hb : (p:ℝ) ≤ 2^b * μ) :
    ∃ h : ℕ, 2^h * μ = (p:ℝ) := by
  induction b generalizing x μ with
  | zero =>
    obtain ⟨n,hn⟩ := ha.exists
    simp only [pow_zero,one_mul] at hb
    exact ((sum_lt x hp n).not_ge (by rwa [hn])).elim
  | succ b ih =>
    obtain ⟨w,h⟩ := I _ hx hx0 hr ht
    have hd := W.form _ _ h
    by_cases hs : TermD (x+w)
    · obtain ⟨n,e⟩ := (doubling (f:=fun _ => 1) hd ha (fall hx0 ht hs)).exists
      exact ⟨1,by simpa using e.symm⟩
    have ha' : Avg (x+w) p (2*μ) := doubling hd ha (rise g L W I h hr ht hs)
    rw [pow_succ,mul_assoc] at hb
    obtain ⟨l,hl⟩ := ih h.2.2.2.1 (add_pos hx0 h.2.1) (rat_sum hd hr) hs ha' hb
    exact ⟨l+1,by rwa [pow_succ,mul_assoc]⟩

theorem dyadic (g : Greedy S A) (L : LocalLim S j H) (W : World H) (I : Starts H)
    (x : ℝ) (hx : x ∈ H) (hx0 : 0 < x) (hr : ¬Irrational x) (ht : ¬TermD x)
    (k p : ℕ) (hp : 0 < p) (he : ∃ a : ℕ, Int.fract (x*10^k) * (10^p-1) = a) :
    ∃ h : ℕ, 2^h * (∑ i ∈ Finset.range p, Int.fract (x*10^(k+i))) = p := by
  have hμ : 0 < Sum x p k := Finset.sum_pos (fun i _ => (Zoom.tail_form hx0 ht _).1)
    ⟨0,Finset.mem_range.mpr hp⟩
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (p / Sum x p k) (by norm_num : (1:ℝ)<2)
  exact finite_chain g L W I hp b hx hx0 hr ht (const_sum (period_eq he))
    ((div_lt_iff₀ hμ).mp hb).le

end Shannon.Rot
end
end

/- tsp.Sparse -/
section
noncomputable section
namespace Shannon
namespace SparseTail

private def peak (p : ℕ) := 9 * (10:ℝ)^p / (10 * (10^p-1))

variable {p q r i n : ℕ} {x : ℝ}

private lemma big (hp : 1 < p) : 100 ≤ (10:ℝ)^p := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (show 2 ≤ p by omega)
  norm_num at h
  exact h

private lemma bounds (hp : 1 < p) : 9/10 ≤ peak p ∧ peak p ≤ 10/11 := by
  have h : 0 < (10:ℝ) * (10^p-1) := by linarith [big hp]
  unfold peak
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith [big hp]

private lemma decreasing (hp : 1 < p) (hq : p ≤ q) : peak q ≤ peak p := by
  have h : 0 < (10:ℝ) * (10^p-1) := by linarith [big hp]
  have h' : 0 < (10:ℝ) * (10^q-1) := by linarith [big (hp.trans_le hq)]
  unfold peak
  rw [div_le_div_iff₀ h' h]
  linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hq]

private def Range (p : ℕ) (y : ℝ) : Prop :=
  0 < y ∧ y ≤ peak p ∧ (y ≤ 1/11 ∨ y = peak p)

private lemma rank (hp : 1 < p) (hx : x * (10^p-1) = 9) (hr : r < p) :
    Range p (x*10^r) ∧ (r+1=p → x*10^r = peak p) := by
  have hd : 0 < (10:ℝ) * (10^p-1) := by linarith [big hp]
  have px : 0 < x := pos_of_mul_pos_left (by rw [hx]; norm_num : 0 < x*(10^p-1))
    (by linarith [big hp])
  have e (u : ℕ) : x*10^u * (10 * (10^p-1)) = 9*10^(u+1) := by
    rw [pow_succ]
    linear_combination 10^u * 10 * hx
  have hh (u : ℕ) (h : u < p) : x*10^u ≤ peak p := by
    rw [peak,le_div_iff₀ hd,e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)
  have h : r+1=p → x*10^r = peak p := by
    intro he
    rw [peak,eq_div_iff hd.ne',e,he]
  refine ⟨⟨by positivity,hh r hr,?_⟩,h⟩
  by_cases he : r+1=p
  · exact .inr (h he)
  have hu := hh (r+1) (by omega)
  rw [pow_succ] at hu
  left
  linarith [(bounds hp).2]

private lemma shift (x : ℝ) (n : ℕ) :
    Int.fract (x*10^n) = Int.fract (Int.fract x*10^n) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨⌊x⌋*10^n,?_⟩
  unfold Int.fract
  push_cast
  ring

private lemma rotate (hp : 1 < p) (hx : Int.fract x*(10^p-1) = 9)
    (k : ℕ) (hr : r < p) :
    Int.fract (x*10^(p*k+r)) = Int.fract x*10^r := by
  have period (m : ℕ) : Int.fract (x*10^(p*m)) = Int.fract x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,pow_add,← mul_assoc,shift,ih]
      have e : Int.fract x*10^p = x + (↑(9-⌊x⌋:ℤ) : ℝ) := by
        push_cast
        linarith [Int.fract_add_floor x]
      rw [e,Int.fract_add_intCast]
  rw [pow_add,← mul_assoc,shift,period]
  obtain ⟨⟨h,h',_⟩,_⟩ := rank hp hx hr
  exact Int.fract_eq_self.mpr ⟨h.le,by linarith [(bounds hp).2]⟩

private lemma tail (hp : 1 < p) (hx : Int.fract (x*10^i)*(10^p-1) = 9)
    (hn : i ≤ n) : Range p (Int.fract (x*10^n)) := by
  have hr := Nat.mod_lt (n-i) (Nat.zero_lt_of_lt hp)
  have h := rotate hp hx ((n-i)/p) hr
  rw [Nat.div_add_mod,mul_assoc x,← pow_add,Nat.add_sub_of_le hn] at h
  rw [h]
  exact (rank hp hx hr).1

private lemma high (hp : 1 < p) (l : ℤ) (b : ℕ) :
    ∃ n : ℕ, b ≤ n ∧ Int.fract (10^l*(9/((10:ℝ)^p-1))*10^n) = peak p := by
  let k := b + l.natAbs + 1
  let m := p*k+(p-1)
  let n := ((m:ℤ)-l).toNat
  have hmk : k ≤ m := (Nat.le_mul_of_pos_left _ (by omega : 0 < p)).trans (Nat.le_add_right _ _)
  have hl : (n:ℤ)+l=m := by unfold k at hmk; unfold n; omega
  refine ⟨n,by unfold k at hmk; unfold n; omega,?_⟩
  have e : (10:ℝ)^l*10^n = (10:ℝ)^m := by
    rw [← zpow_natCast,← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),add_comm,hl,zpow_natCast]
  let w := 9/((10:ℝ)^p-1)
  have hw : w*(10^p-1) = 9 := div_mul_cancel₀ _ (by linarith [big hp])
  have h0 : Int.fract w = w := Int.fract_eq_self.mpr (by
    unfold w
    have : 0 < (10:ℝ)^p-1 := by linarith [big hp]
    exact ⟨by positivity,(div_lt_iff₀ this).mpr (by linarith [big hp])⟩)
  have hr : p-1 < p := by omega
  rw [mul_comm ((10:ℝ)^l),mul_assoc,e]
  change Int.fract (w*10^(p*k+(p-1))) = _
  rw [rotate hp (x:=w) (by rw [h0,hw]) k hr,h0]
  exact (rank hp hw hr).2 (by omega)

end SparseTail
open SparseTail

theorem impossible_sparse {U V : ℝ} {i j p q s : ℕ} {l : ℤ}
    (hp : 1 < p) (hq : p ≤ q) (hs : p ≤ s)
    (hu : Int.fract (U*10^i) * (10^q-1) = 9)
    (hv : Int.fract (V*10^j) * (10^s-1) = 9)
    (he : V = U+10^l*(9/(10^p-1))) : False := by
  obtain ⟨n,hn,hw⟩ := high hp l (i+j)
  obtain ⟨up,ul,ud⟩ := tail (hp.trans_le hq) hu (show i ≤ n by omega)
  obtain ⟨vp,vl,vd⟩ := tail (hp.trans_le hs) hv (show j ≤ n by omega)
  obtain ⟨z,hz⟩ := Int.fract_add (U*10^n) (10^l*(9/((10:ℝ)^p-1))*10^n)
  rw [← add_mul,← he,hw] at hz
  have hn' : z < 0 := by
    have : (z:ℝ) < 0 := by linarith [decreasing hp hs]
    exact_mod_cast this
  have hm : -2 < z := by
    have : (-2:ℝ) < z := by linarith [(bounds hp).2,(bounds (hp.trans_le hq)).2]
    exact_mod_cast this
  rw [show z = -1 by omega] at hz
  push_cast at hz
  rcases ud with u|u
  · linarith [(bounds hp).2]
  rcases vd with v|v
  · linarith [(bounds hp).1,(bounds (hp.trans_le hq)).1]
  · linarith [(bounds hp).2,(bounds (hp.trans_le hq)).2,(bounds (hp.trans_le hs)).1]

end Shannon
end
end

/- Descend -/
section
open Filter Topology
noncomputable section
namespace Shannon
variable {H : Set ℝ}

lemma World.left_mem (W : World H) {x : ℝ} (h : FromL H x) : x ∈ H := by
  rw [← W.closed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨y,hy,hl,hu⟩ := h ε he
  exact ⟨_,hy,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩

theorem World.no_left (W : World H)
    (ter : ∀ {x : ℝ}, 0 < x → TermD x → ¬ FromL H x)
    (sp : ∀ x∈H, 0<x → ¬Irrational x → ¬TermD x → FromL H x →
      ∃ k p : ℕ, 0<p ∧ Int.fract (x*10^k)*(10^p-1)=9)
    (pair : ∀ {r : ℝ} {p : ℕ}, Zoom.Ray r p → r*(10^p - 1) = 9 → FromL H r →
      ∃ (b : ℝ) (k : ℤ), 0 < b ∧ ∀ᶠ n in atTop,
        Gap H (Zoom.C r p n - b) ((Zoom.C r p n-b)*10^k / 10^(p*n)) ∧
        FromL H (Zoom.C r p n-b) ∧ FromL H (Zoom.C r p n-b+r*10^k)) :
    ∀ x∈H, 0 < x → ¬Irrational x → ¬ FromL H x := by
  classical
  intro z _ hz hq hl
  let P (p : ℕ) : Prop := 0 < p ∧ ∃ (x : ℝ) (k : ℕ), 0<x ∧ ¬Irrational x ∧
    FromL H x ∧ Int.fract (x*10^k)*(10^p-1)=9
  have nz {x : ℝ} (h : 0<x) (hf : FromL H x) : ¬TermD x := fun e => ter h e hf
  have witness {x : ℝ} (hp : 0 < x) (hr : ¬Irrational x) (hf : FromL H x) :
      ∃ (p k : ℕ), P p ∧ Int.fract (x*10^k)*(10^p-1)=9 := by
    obtain ⟨k,p,hp',e⟩ := sp x (W.left_mem hf) hp hr (nz hp hf) hf
    exact ⟨p,k,⟨hp',x,k,hp,hr,hf,e⟩,e⟩
  have ex : ∃ p, P p := by
    obtain ⟨p,_,h,_⟩ := witness hz hq hl
    exact ⟨p,h⟩
  let p := Nat.find ex
  obtain ⟨hp,x,i,hx,_,hxL,he⟩ := (show P p from Nat.find_spec ex)
  let r := Int.fract (x*10^i)
  have ht := nz hx hxL
  have hr : 0 < r := (Zoom.tail_form hx ht i).1
  have hu : r < 1 := Int.fract_lt_one _
  change r*(10^p-1) = 9 at he
  have hp' : 1 < p := by
    by_contra! h
    rw [show p=1 by omega,pow_one] at he
    linarith
  have R : Zoom.Ray r p := ⟨hr,hu.le,hp,9,by push_cast; linarith⟩
  have eq : r = 9 / (10^p-1) := (eq_div_iff (sub_pos.mpr R.big).ne').mpr he
  have rq : r = ((9 / (10^p-1):ℚ):ℝ) := by push_cast; exact eq
  obtain ⟨b,l,_,h⟩ := pair R he (Zoom.shift_l W hx ht i hxL)
  have rb := W.rational_offset R l (h.mono fun _ e => e.1)
  obtain ⟨n,g,h1,h2⟩ := h.exists
  let u := Zoom.C r p n - b
  let v := u + r*10^l
  have hu0 : 0 < u := g.1
  have hv0 : 0 < v := add_pos hu0 (mul_pos hr (by positivity))
  have ur : ¬Irrational u := by
    obtain ⟨q,rfl⟩ := exists_rat_of_not_irrational rb
    intro irr
    apply irr.ne_rat ((9 / (10^p-1):ℚ) * 10^(p*n) - q)
    unfold u Zoom.C
    rw [rq]
    push_cast
    rfl
  have vr : ¬Irrational v := by
    intro irr
    apply ((Irrational.add_cases irr).resolve_left ur).ne_rat ((9 / (10^p-1):ℚ) * 10^l)
    rw [rq]
    push_cast
    rfl
  obtain ⟨q,a,hq,eu⟩ := witness hu0 ur h1
  obtain ⟨s,c,hs,ev⟩ := witness hv0 vr h2
  exact impossible_sparse (l:=l) hp' (Nat.find_min' ex hq) (Nat.find_min' ex hs)
    eu ev (by unfold v; rw [mul_comm r,eq])
end Shannon
end
end

/- machine.Track -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

structure Slot (H : Set ℝ) (a b z c u h : ℝ) : Prop where
  au : a ≤ u
  uz : u < z
  zv : z < u+h
  vb : u+h ≤ b
  gap : Gap H (c+u) h

theorem make_slot (W : World H) {c : ℝ} (hp : 0 < c+a)
    (ha : c+a ∈ H) (hb : c+b ∈ H) (h₁ : a < z) (h₂ : z < b) (hz : c+z ∉ H) :
    ∃ u h, Slot H a b z c u h := by
  let A := H ∩ Set.Iic (c+z)
  let B := H ∩ Set.Ici (c+z)
  have ha' : c+a ∈ A := ⟨ha,by show c+a ≤ c+z; linarith⟩
  have hb' : c+b ∈ B := ⟨hb,by show c+z ≤ c+b; linarith⟩
  have hA : BddAbove A := ⟨c+z,fun _ hx => hx.2⟩
  have hB : BddBelow B := ⟨c+z,fun _ hx => hx.2⟩
  have hU : sSup A ∈ A := (W.closed.inter isClosed_Iic).csSup_mem ⟨_,ha'⟩ hA
  have hV : sInf B ∈ B := (W.closed.inter isClosed_Ici).csInf_mem ⟨_,hb'⟩ hB
  have hU' : sSup A < c+z := lt_of_le_of_ne hU.2 fun he => hz (he ▸ hU.1)
  have hV' : c+z < sInf B := lt_of_le_of_ne hV.2 fun he => hz (he.symm ▸ hV.1)
  have hlo := le_csSup hA ha'
  have hhi := csInf_le hB hb'
  refine ⟨sSup A-c,sInf B-sSup A,by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [add_sub_cancel]
  refine ⟨hp.trans_le hlo,by linarith,hU.1,by simpa using hV.1,?_⟩
  intro y hy hl
  rw [add_sub_cancel]
  exact csInf_le hB ⟨hy,(show c+z ≤ y from (lt_of_not_ge fun h => hl.not_ge (le_csSup hA ⟨hy,h⟩)).le)⟩

theorem Slot.cmp {c d i j h k : ℝ} (X : Slot H a b z c i h) (Y : Slot H a b z d j k)
    (W : World H) (hb : c+b < d+a)
    (ht : ∀ x ∈ Set.Icc a b, d+x ∈ H → c+x ∈ H) : j ≤ i ∧ h < k := by
  have hj := ht j ⟨Y.au,Y.uz.le.trans (Y.zv.le.trans Y.vb)⟩ Y.gap.2.2.1
  have hk := ht (j+k) ⟨Y.au.trans (Y.uz.le.trans Y.zv.le),Y.vb⟩
    (by rw [← add_assoc]; exact Y.gap.2.2.2.1)
  have h₁ : j ≤ i := le_of_not_gt fun h => by
    have := X.gap.2.2.2.2 _ hj (by linarith)
    linarith [Y.uz,X.zv]
  have h₂ : i+h ≤ j+k := by
    have := X.gap.2.2.2.2 _ hk (by linarith [Y.zv,X.uz])
    linarith
  have hne : h ≠ k := by
    rintro rfl
    have := W.unique _ _ _ X.gap Y.gap
    linarith [X.vb,Y.au,X.gap.2.1]
  exact ⟨h₁,lt_of_le_of_ne (by linarith) hne⟩

structure Track (H : Set ℝ) (r : ℝ) (p : ℕ) (a b z : ℝ) (u h : ℕ → ℝ) : Prop where
  good : r < 1 ∨ b < 0
  slot : ∀ᶠ n in atTop, Slot H a b z (C r p n) (u n) (h n)

theorem Ray.track (R : Ray r p) (W : World H) (hb : r < 1 ∨ b < 0)
    (ha : Fixed H r p a) (hb' : Fixed H r p b) (h₁ : a < v) (h₂ : v ≤ b) :
    ∃ z u h, z < v ∧ Track H r p a b z u h := by
  obtain ⟨N,hD,hP⟩ := ((R.drop W a b hb).and (R.valid a b hb)).exists
  obtain ⟨x,hx,hy,hh⟩ := W.hole hP.1 (show C r p N+a < C r p N+v by linarith)
  let z := x-C r p N
  have hz : C r p N + z ∉ H := by simpa [z]
  have h₀ : a < z := by unfold z; linarith
  have h₃ : z < v := by unfold z; linarith
  have h₄ := h₃.trans_le h₂
  have e : ∀ᶠ n in atTop, ∃ i j, Slot H a b z (C r p n) i j := by
    filter_upwards [R.valid a b hb,ha,hb',eventually_ge_atTop N] with n hp hn hm hN
    exact make_slot W hp.1 hn hm h₀ h₄ (fun h => hz (hD _ hN _ ⟨h₀.le,h₄.le⟩ h))
  obtain ⟨M,hM⟩ := eventually_atTop.mp e
  choose! u h ht using hM
  exact ⟨z,u,h,h₃,hb,(eventually_ge_atTop M).mono ht⟩

variable {i h : ℕ → ℝ}

theorem Track.cmp (T : Track H r p a b z i h) (W : World H) (R : Ray r p) :
    ∀ᶠ n in atTop, i (n+1) ≤ i n ∧ h n < h (n+1) := by
  filter_upwards [T.slot,(tendsto_add_atTop_nat 1).eventually T.slot,
    R.drop W a b T.good,R.jump (b-a)] with n h₁ h₂ hd hj
  exact h₁.cmp h₂ W (by linarith) (hd _ (Nat.le_succ _))


theorem limit_mono {f : ℕ → ℝ} (k : ℝ) (h : ∀ᶠ n in atTop, f n ≤ f (n+1) ∧ f n ≤ k) :
    ∃ x, Tendsto f atTop (𝓝 x) ∧ ∀ᶠ n in atTop, f n ≤ x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hm := monotoneOn_nat_Ici_of_le_succ (f := f) fun n hn => (hN n hn).1
  have hb : BddAbove (f '' Set.Ici N) := ⟨k,by
    rintro _ ⟨i,hi,rfl⟩
    exact (hN i hi).2⟩
  exact ⟨_,Real.tendsto_atTop_csSup_of_monotoneOn_bddAbove_nat_Ici hm hb,
    (eventually_ge_atTop N).mono fun n hn => le_csSup hb ⟨n,hn,rfl⟩⟩

theorem Track.limits (T : Track H r p a b z i h) (W : World H) (R : Ray r p) :
    ∃ u L, 0 < L ∧ Tendsto i atTop (𝓝 u) ∧ Tendsto h atTop (𝓝 L) ∧
      (∀ᶠ n in atTop, u ≤ i n ∧ h n ≤ L) := by
  have e := T.cmp W R
  obtain ⟨x,hx,hx'⟩ := limit_mono (f:=fun n => -i n) (-a)
    ((e.and T.slot).mono fun n hn => ⟨neg_le_neg hn.1.1,neg_le_neg hn.2.au⟩)
  obtain ⟨L,hL,hL'⟩ := limit_mono (f:=h) (b-a) ((e.and T.slot).mono
    fun n hn => ⟨hn.1.2.le,by linarith [hn.2.vb,hn.2.au]⟩)
  obtain ⟨n,hn,hp⟩ := (T.slot.and hL').exists
  exact ⟨-x,L,hn.gap.2.1.trans_le hp,by simpa using hx.neg,hL,
    (hx'.and hL').mono fun n hh => ⟨by simpa using neg_le_neg hh.1,hh.2⟩⟩

end Zoom
end Shannon
end
end

/- machine.Grid -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

def Mesh (M y : ℝ) := ∃ j : ℤ, M*y = j

theorem close_mesh {f : ℕ → ℝ} {x M : ℝ} (hM : 0 < M) (hf : Tendsto f atTop (𝓝 x)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, Mesh M (f n) → Mesh M (f m) → f n = f m := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hf.const_mul M) (1/3) (by norm_num)
  refine ⟨N,?_⟩
  rintro n hn m hm ⟨j,hj⟩ ⟨k,hk⟩
  have h₁ := hN n hn
  have h₂ := hN m hm
  rw [Real.dist_eq,hj,abs_lt] at h₁
  rw [Real.dist_eq,hk,abs_lt] at h₂
  have a : j < k + 1 := by exact_mod_cast (show (j:ℝ) < k + 1 by linarith)
  have b : k < j + 1 := by exact_mod_cast (show (k:ℝ) < j + 1 by linarith)
  exact mul_left_cancel₀ hM.ne' (hj.trans ((congrArg Int.cast (by omega : j = k)).trans hk.symm))

theorem mesh_limit {i h : ℕ → ℝ} {T : ℕ → ℕ} {M L : ℝ}
    (hM : 0 < M) (hi : Tendsto i atTop (𝓝 u)) (hh : Tendsto h atTop (𝓝 L))
    (hc : ∀ᶠ n in atTop, i (n+1) ≤ i n ∧ h n < h (n+1))
    (he : ∀ᶠ n in atTop, Mesh M (h n - i n/10^T n)) :
    Tendsto T atTop atTop ∧ ∀ᶠ n in atTop, h n - i n/10^T n = L := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp hc
  have hi' := antitoneOn_nat_Ici_of_succ_le (f:=i) fun n hn => (hK n hn).1
  have hh' := monotoneOn_nat_Ici_of_le_succ (f:=h) fun n hn => (hK n hn).2.le
  have ht : Tendsto T atTop atTop := by
    apply tendsto_atTop.2
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
    | succ k ih =>
      obtain ⟨N,hN⟩ := close_mesh hM (hh.sub (hi.div_const (10^k)))
      by_contra! hfre
      obtain ⟨n,hn,hn₁,hn₂,hn₃,hne⟩ :=
        (hfre.and_eventually ((eventually_ge_atTop N).and
          ((eventually_ge_atTop K).and (ih.and he)))).exists
      obtain ⟨m,hm,hm₁,hm₂,hme⟩ :=
        (hfre.and_eventually ((eventually_ge_atTop (n+1)).and (ih.and he))).exists
      rw [show T n = k by omega] at hne
      rw [show T m = k by omega] at hme
      have e := hN n hn₁ m (by omega) hne hme
      have e₁ := div_le_div_of_nonneg_right (hi' (show K ≤ n from hn₂)
        (show K ≤ m by omega) (by omega)) (by positivity : 0 ≤ (10:ℝ)^k)
      have e₂ := (hK n hn₂).2.trans_le
        (hh' (show K ≤ n+1 by omega) (show K ≤ m by omega) hm₁)
      linarith
  have hf := hh.sub (hi.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<10)).comp ht))
  simp only [sub_zero,Function.comp_apply] at hf
  obtain ⟨N,hN⟩ := close_mesh hM hf
  obtain ⟨k,hk,hke⟩ := ((eventually_ge_atTop N).and he).exists
  have hf' : ∀ᶠ n in atTop, h n - i n/10^T n = h k - i k/10^T k :=
    ((eventually_ge_atTop N).and he).mono fun n hn => hN n hn.1 k hk hn.2 hke
  refine ⟨ht,?_⟩
  have heq := tendsto_nhds_unique hf (tendsto_const_nhds.congr' (hf'.mono fun _ h => h.symm))
  exact hf'.mono fun _ h => h.trans heq.symm

end Zoom
end Shannon
end
end

/- machine.Exact -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

theorem pow_count (k : ℤ) (D t : ℕ) (h : (10:ℝ)^t ≤ 10^k * 10^D) :
    (t:ℤ) ≤ k+D ∧ ∃ j : ℕ, (10:ℝ)^k * 10^D / 10^t = j := by
  have hl : (t:ℤ) ≤ k + D := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<10)).mp
    (by rw [zpow_natCast,zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),zpow_natCast]; exact h)
  refine ⟨hl,10^(k+D-t).toNat,?_⟩
  push_cast
  rw [← zpow_natCast (10:ℝ) (k+D-t).toNat,Int.toNat_of_nonneg (by omega),
    zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0),zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),
    zpow_natCast,zpow_natCast]

theorem pow_mesh {d x y L : ℝ} {n t c D : ℕ} {q : ℤ}
    (hd : Mesh ((10:ℝ)^p-1) d)
    (h : y = (C d p n+x-c*10^q)/10^t)
    (hq : C d p n+x-c*10^q ≤ 10^q) (hy : L/2 < y)
    (hx : C d p n+x ≤ (d+1)*10^(p*n))
    (hD : max (d+1) 1 < L/2 * 10^D) :
    t ≤ p*n + D ∧ (t:ℤ) ≤ q+D ∧ Mesh (((10:ℝ)^p-1)*10^D) (y-x/10^t) := by
  have e := (max_lt_iff.mp hD)
  have hj : (10:ℝ)^t < 10^q * 10^D := by
    have a := (eq_div_iff (by positivity)).mp h
    have b : L/2*10^t ≤ (10:ℝ)^q :=
      (mul_le_mul_of_nonneg_right hy.le (by positivity)).trans (a.le.trans hq)
    linarith [mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ 10^D),
      mul_lt_mul_of_pos_right e.2 (by positivity : (0:ℝ) < 10^t)]
  have hk : (10:ℝ)^t ≤ 10^(p*n) * 10^D := by
    have a := (eq_div_iff (by positivity)).mp h
    have b : L/2*10^t ≤ (d+1)*10^(p*n) := by
      have g := (mul_le_mul_of_nonneg_right hy.le (by positivity : (0:ℝ) ≤ 10^t)).trans a.le
      linarith [show (0:ℝ) ≤ c*10^q by positivity]
    have hd' : 0 < L/2*10^D := zero_lt_one.trans e.2
    apply le_of_mul_le_mul_left _ (pos_of_mul_pos_left hd' (by positivity))
    linarith [mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ 10^D),
      mul_lt_mul_of_pos_right e.1 (by positivity : (0:ℝ) < 10^(p*n))]
  obtain ⟨h₁, i, hi⟩ := pow_count q D t hj.le
  obtain ⟨h₂, j, hj'⟩ := pow_count ((p*n:ℕ):ℤ) D t (by simpa only [zpow_natCast] using hk)
  rw [zpow_natCast] at hj'
  obtain ⟨m,hm⟩ := hd
  refine ⟨by exact_mod_cast h₂,h₁,m*j - (10^p-1)*c*i,?_⟩
  push_cast
  rw [← hm,← hi,← hj',h,C]
  ring

structure ExactCut (d : ℝ) (p n t : ℕ) (x y L : ℝ) : Prop where
  ratio : y = L + x/10^t
  cut : ∃ q c : ℕ, L*10^t = C d p n - c*10^q ∧ L*10^t+x ≤ 10^q

theorem track_cuts {d L : ℝ} {i h : ℕ → ℝ}
    (W : World H) (R : Ray r p) (hd : Mesh ((10:ℝ)^p-1) d)
    (hl : 0 < L) (hi : Tendsto i atTop (𝓝 u)) (hh : Tendsto h atTop (𝓝 L))
    (hc : ∀ᶠ n in atTop, i (n+1) ≤ i n ∧ h n < h (n+1))
    (hg : ∀ᶠ n in atTop, Gap H (C d p n + i n) (h n)) :
    ∃ (T : ℕ → ℕ) (D : ℕ), Tendsto T atTop atTop ∧
      ∀ᶠ n in atTop, T n ≤ p*n+D ∧ ExactCut d p n (T n) (i n) (h n) L := by
  obtain ⟨D,hD⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<10)).const_mul_atTop (half_pos hl)).eventually
      (eventually_gt_atTop (max (d+1) 1)) |>.exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  choose! T Q J hj using fun n hn => W.form _ _ (hN n hn)
  have e : ∀ᶠ n in atTop, T n ≤ p*n+D ∧ (T n:ℤ) ≤ Q n+D ∧
      Mesh (((10:ℝ)^p-1)*10^D) (h n-i n/10^T n) := by
    filter_upwards [eventually_ge_atTop N,hh.eventually (lt_mem_nhds (half_lt_self hl)),
      hi.eventually (gt_mem_nhds (lt_add_one u)),R.pow.eventually (eventually_gt_atTop (u+1))]
      with n hn hn₁ hn₂ hn₃
    apply pow_mesh hd (hj n hn).1 (hj n hn).2 hn₁ _ hD
    unfold C
    linarith
  have ht : 0 < ((10:ℝ)^p-1)*10^D := mul_pos (sub_pos.mpr R.big) (by positivity)
  obtain ⟨ht',he⟩ := mesh_limit ht hi hh hc (e.mono fun n hn => hn.2.2)
  refine ⟨T,D,ht',?_⟩
  filter_upwards [e,he,eventually_ge_atTop N,ht'.eventually (eventually_ge_atTop D)]
    with n hn h₁ h₂ h₃
  have hq : (10:ℝ)^Q n = 10^(Q n).toNat := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (by have := hn.2.1; omega)]
  obtain ⟨ha,hb⟩ := hj n h₂
  rw [hq] at ha hb
  refine ⟨hn.1,by linarith,(Q n).toNat,J n,?_⟩
  have hx := (eq_div_iff (by positivity)).mp ha
  have hy := (eq_div_iff (by positivity)).mp (show h n-L = i n/10^T n by linarith)
  constructor <;> linarith

theorem Ray.mesh (R : Ray r p) : Mesh ((10:ℝ)^p-1) r := by
  obtain ⟨m,hm⟩ := R.period.2
  exact ⟨m,by push_cast; linarith⟩

end Zoom
end Shannon
end
end

/- machine.Right -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

theorem Ray.no_right (R : Ray r p) (W : World H) (hr : r < 1) : ¬ FromR H r := by
  intro h
  obtain ⟨x,hx,hf⟩ := R.right W hr h
  have h₁ : x < x*10^p := lt_mul_of_one_lt_right hx R.big
  obtain ⟨z,i,g,_,T⟩ := R.track W (.inl hr) hf (hf.mul W) h₁ le_rfl
  obtain ⟨u,L,hL,hi,hg,hb⟩ := T.limits W R
  obtain ⟨t,D,_,he⟩ := track_cuts W R R.mesh hL hi hg (T.cmp W R)
    (T.slot.mono fun _ h => h.gap)
  obtain ⟨n,hn,h₁,h₂⟩ := (he.and (T.slot.and hb)).exists
  apply h₂.2.not_gt
  rw [hn.2.ratio]
  exact lt_add_of_pos_right _
    (div_pos (hx.trans_le h₁.au) (by positivity))

end Zoom

theorem World.no_fromR {H : Set ℝ} (W : World H) :
    ∀ x ∈ H, 0 < x → ¬Irrational x → ¬TermD x → ¬FromR H x := by
  intro x _ hp hx hn ha
  obtain ⟨k,p,hr⟩ := Zoom.period_exists hx
  have R : Zoom.Ray (Int.fract (x*10^k)) p :=
    ⟨(Zoom.tail_form hp hn k).1,(Int.fract_lt_one _).le,hr⟩
  exact R.no_right W (Int.fract_lt_one _) (Zoom.shift_r W hp hn k ha)

end Shannon
end
end

/- machine.Spacing -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

variable {d L x y x' y' : ℝ} {n k t t' : ℕ}

theorem Ray.inc (R : Ray r p) (B n : ℕ) : ∃ j : ℕ, C (r+B) p n = r+j := by
  obtain ⟨m,hm⟩ := R.period.2
  have hi : ∃ j : ℕ, C r p n = r+j := by
    induction n with
    | zero => exact ⟨0,by simp [C]⟩
    | succ n ih =>
      obtain ⟨j,hj⟩ := ih
      refine ⟨m+j*10^p,?_⟩
      unfold C at *
      rw [Nat.mul_succ,pow_add,← mul_assoc,hj,add_mul,hm]
      push_cast
      ring
  obtain ⟨j,hj⟩ := hi
  refine ⟨j+B*10^(p*n),?_⟩
  unfold C at *
  rw [add_mul,hj]
  push_cast
  ring

theorem ExactCut.offset (h : ExactCut d p n t x y L)
    (hd : ∃ j : ℕ, C d p n = r+j) : ∃ k : ℤ, L*10^t = r+k := by
  obtain ⟨q,c,hq,_⟩ := h.cut
  obtain ⟨j,hj⟩ := hd
  exact ⟨(j:ℤ)-c*10^q,by rw [hq,hj]; push_cast; ring⟩

theorem tick (h : ExactCut d p n t x y L) (h' : ExactCut r p k t' x' y' L)
    (hx : x < 0) (hx' : x' ≤ x) (hy : y < y') : t < t' := by
  by_contra! ht
  rw [h.ratio,h'.ratio] at hy
  have he : x'/10^t' ≤ x/10^t := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right hx' (by positivity)).trans
      (mul_le_mul_of_nonpos_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) ht) hx.le)
  linarith

theorem spaced (R : Ray r p) (hm : ∀ k, Period r k → p ≤ k)
    (h : ∃ j : ℤ, L*10^t = r+j) (h' : ∃ j : ℤ, L*10^t' = r+j)
    (ht : t < t') : t + p ≤ t' := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  let z := j-i*10^(t'-t)
  have he : r*10^(t'-t) = r+z := by
    rw [show t' = t+(t'-t) by omega,pow_add,← mul_assoc,hi] at hj
    unfold z
    push_cast
    linarith
  have hz : 0 ≤ (z:ℝ) := by
    have hl := le_mul_of_one_le_right R.pos.le (one_le_pow₀ (by norm_num : (1:ℝ)≤10) (n:=t'-t))
    linarith
  have h := hm (t'-t) ⟨by omega,z.toNat,by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast hz)]
    exact he⟩
  omega

theorem align {T : ℕ → ℕ} {D : ℕ}
    (h : ∀ᶠ n in atTop, T n ≤ p*n+D ∧ T n + p ≤ T (n+1)) :
    ∃ k : ℤ, ∀ᶠ n in atTop, (T n : ℤ) = (p:ℤ)*n+k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let f (n : ℕ) := p*n+D-T n
  have ha : AntitoneOn f (Set.Ici N) := antitoneOn_nat_Ici_of_succ_le fun n hn => by
    have := (hN n hn).2
    unfold f
    rw [Nat.mul_succ]
    omega
  classical
  have hmin : ∃ i, ∃ n ≥ N, f n = i := ⟨_,N,le_rfl,rfl⟩
  let m := Nat.find hmin
  obtain ⟨n,hn,hf⟩ := Nat.find_spec hmin
  refine ⟨(D:ℤ)-m,?_⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  have h₁ := (ha hn (hn.trans hi) hi).trans hf.le
  have h₂ := Nat.find_min' hmin (m:=f i) ⟨i,hn.trans hi,rfl⟩
  unfold m
  have := (hN i (hn.trans hi)).1
  unfold f at h₁ h₂
  rw [← Nat.cast_mul]
  omega

end Zoom
end Shannon
end
end

/- machine.Insert -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

variable {i h : ℕ → ℝ}

theorem insert (W : World H) (R : Ray r p) (hb : b < 0)
    (ha : Fixed H r p a) (hb' : Fixed H r p b) (T : Track H r p a b z i h)
    {A B j : ℕ} (hA : 0 < A) (hB : 0 < B) (hu : B < 10^j)
    (he : r*10^p = r+B+A*10^j) :
    ∃ i' h' : ℕ → ℝ, ∀ᶠ n in atTop, Slot H a b z (C (r+B) p n) (i' n) (h' n) ∧
      i' n ≤ i n ∧ i (n+1) ≤ i' n ∧ h n < h' n ∧ h' n < h (n+1) := by
  let d := r+(B:ℝ)
  have hm : 0 < d-r := by unfold d; simpa using (show (0:ℝ)<B by exact_mod_cast hB)
  have hn : 0 < (A:ℝ)*10^j := by positivity
  have hh : ∀ᶠ n in atTop, ∃ u v, Slot H a b z (C d p n) u v ∧
      u ≤ i n ∧ i (n+1) ≤ u ∧ h n < v ∧ v < h (n+1) := by
    filter_upwards [T.slot,(tendsto_add_atTop_nat 1).eventually T.slot,
      (tendsto_add_atTop_nat 1).eventually ha,(tendsto_add_atTop_nat 1).eventually hb',
      R.valid a b T.good,
      (R.pow.const_mul_atTop hm).eventually (eventually_gt_atTop (b-a)),
      (R.pow.const_mul_atTop hn).eventually (eventually_gt_atTop (b-a))] with n x y h₁ h₂ hv hm' hn'
    have hmid : C d p n = C r p n + B*10^(p*n) := by simp [C,d,add_mul]
    have hbig : C r p (n+1) = C d p n + A*10^(j+p*n) := by
      unfold C
      rw [Nat.mul_succ,pow_add,mul_comm ((10:ℝ)^(p*n)),← mul_assoc,he,pow_add]
      unfold d
      ring
    have h₃ : C r p n + b < C d p n + a := by unfold C; linarith
    have h₄ : C d p n + b < C r p (n+1) + a := by rw [hbig,pow_add]; linarith
    have hab : a < b := x.au.trans_lt (x.uz.trans (x.zv.trans_le x.vb))
    have hpos : 0 < C d p n + a := by linarith [hv.1]
    have d₁ (s : ℝ) (hs : s ∈ Set.Icc a b) :
        C d p n + s ∈ H → C r p n + s ∈ H := by
      intro h
      apply take_tail W (p*n) B _ _ _ h
      · linarith
      · linarith [hv.1,hs.1]
      · linarith [hv.2,hs.2]
    have d₂ (s : ℝ) (hs : s ∈ Set.Icc a b) :
        C r p (n+1) + s ∈ H → C d p n + s ∈ H := by
      intro h
      apply take_tail W (j+p*n) A _ _ _ h
      · linarith
      · linarith [hs.1]
      · have hd : d ≤ 10^j := by
          unfold d
          linarith [R.le, show (B:ℝ)+1 ≤ 10^j by exact_mod_cast hu]
        unfold C
        rw [pow_add]
        linarith [mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ 10^(p*n)),hs.2]
    have hz : z ∈ Set.Icc a b := ⟨x.au.trans x.uz.le,x.zv.le.trans x.vb⟩
    have hl : C d p n + z ∉ H := fun hm => by
      have hlt := x.gap.2.2.2.2 _ (d₁ _ hz hm) (by linarith [x.uz])
      linarith [x.zv]
    obtain ⟨u,v,hv⟩ := make_slot W hpos (d₂ _ ⟨le_rfl,hab.le⟩ h₁)
      (d₂ _ ⟨hab.le,le_rfl⟩ h₂) (x.au.trans_lt x.uz) (x.zv.trans_le x.vb) hl
    obtain ⟨h₅,h₆⟩ := x.cmp hv W h₃ d₁
    obtain ⟨h₇,h₈⟩ := hv.cmp y W h₄ d₂
    exact ⟨u,v,hv,h₅,h₇,h₆,h₈⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  choose! u v h using hM
  exact ⟨u,v,(eventually_ge_atTop M).mono h⟩

end Zoom
end Shannon
end
end

/- machine.Clock -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

variable {i h : ℕ → ℝ} {L : ℝ}

theorem Ray.whole (R : Ray r p) (n : ℕ) : ∃ j : ℕ, C r p n = r+j := by
  simpa using R.inc 0 n

theorem Track.clock (T : Track H r p a b z i h) (W : World H) (R : Ray r p)
    (hm : ∀ k, Period r k → p ≤ k) (hb : b < 0) (hl : 0 < L)
    (hi : Tendsto i atTop (𝓝 u)) (hh : Tendsto h atTop (𝓝 L)) :
    ∃ (t : ℕ → ℕ) (k : ℤ), Tendsto t atTop atTop ∧
      ∀ᶠ n in atTop, (t n:ℤ) = (p:ℤ)*n+k ∧ ExactCut r p n (t n) (i n) (h n) L := by
  obtain ⟨t,D,ht,he⟩ := track_cuts W R R.mesh hl hi hh (T.cmp W R)
    (T.slot.mono fun _ h => h.gap)
  have h₁ : ∀ᶠ n in atTop, t n ≤ p*n+D ∧ t n + p ≤ t (n+1) := by
    filter_upwards [he,(tendsto_add_atTop_nat 1).eventually he,T.slot,T.cmp W R]
      with n x y g c
    refine ⟨x.1,spaced R hm (x.2.offset (R.whole n)) (y.2.offset (R.whole (n+1))) ?_⟩
    exact tick x.2 y.2 (by linarith [g.vb,g.gap.2.1]) c.1 c.2
  obtain ⟨k,hk⟩ := align h₁
  exact ⟨t,k,ht,(hk.and he).mono fun _ h => ⟨h.1,h.2.2⟩⟩

theorem no_insert (W : World H) (R : Ray r p) (hm : ∀ k, Period r k → p ≤ k) (hf : FromL H r)
    {A B j : ℕ} (hA : 0 < A) (hB : 0 < B) (hu : B < 10^j)
    (he : r*10^p = r+B+A*10^j) : False := by
  obtain ⟨x,hx,hf⟩ := R.left W hf
  have ha := hf.mul W
  have h₁ : x * 10^p < x := by nlinarith [R.big]
  obtain ⟨z,i,h,_,T⟩ := R.track W (.inr hx) ha hf h₁ le_rfl
  obtain ⟨u,L,hl,hi,hh,_⟩ := T.limits W R
  obtain ⟨t,k,_,hclock⟩ := T.clock W R hm hx hl hi hh
  obtain ⟨i',h',hs⟩ := insert W R hx ha hf T hA hB hu he
  have hu' : Tendsto i' atTop (𝓝 u) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hi.comp (tendsto_add_atTop_nat 1)) hi
      (hs.mono fun _ h => h.2.2.1) (hs.mono fun _ h => h.2.1)
  have hL' : Tendsto h' atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hh (hh.comp (tendsto_add_atTop_nat 1))
      (hs.mono fun _ h => h.2.2.2.1.le) (hs.mono fun _ h => h.2.2.2.2.le)
  have hd : Mesh ((10:ℝ)^p-1) (r+B) := by
    obtain ⟨j,hj⟩ := R.mesh
    exact ⟨j + (10^p-1)*B,by push_cast; rw [mul_add,hj]⟩
  have hc : ∀ᶠ n in atTop, i' (n+1) ≤ i' n ∧ h' n < h' (n+1) := by
    filter_upwards [hs,(tendsto_add_atTop_nat 1).eventually hs] with n x y
    exact ⟨y.2.1.trans x.2.2.1,x.2.2.2.2.trans y.2.2.2.1⟩
  obtain ⟨s,_,_,hs'⟩ := track_cuts W R hd hl hu' hL' hc (hs.mono fun _ h => h.1.gap)
  obtain ⟨n,hn,h₁,h₂,h₃,h₄⟩ := (hs.and (hclock.and
    (((tendsto_add_atTop_nat 1).eventually hclock).and (hs'.and T.slot)))).exists
  have h₅ := h₃.2.offset (R.inc B n)
  have a₁ := spaced R hm (h₁.2.offset (R.whole n)) h₅
    (tick h₁.2 h₃.2 (by linarith [h₄.vb,h₄.gap.2.1]) hn.2.1 hn.2.2.2.1)
  have a₂ := tick h₃.2 h₂.2 (by linarith [hn.1.vb,hn.1.gap.2.1]) hn.2.2.1 hn.2.2.2.2
  have a₃ : ((t (n+1)):ℤ) = (t n:ℤ)+p := by
    rw [h₁.1,h₂.1]
    push_cast
    ring
  omega

end Zoom
end Shannon
end
end

/- machine.SparseLeft -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

theorem Ray.minimal (R : Ray r p) (h9 : r*(10^p-1) = 9) :
    ∀ k, Period r k → p ≤ k := by
  rintro k ⟨hk,m,hm⟩
  by_contra! h
  have h₁ : (0:ℝ) < m := by linarith [lt_mul_of_one_lt_right R.pos (one_lt_pow₀ (by norm_num : (1:ℝ)<10) hk.ne')]
  have h₂ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by exact_mod_cast h₁)
  have h₃ := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (show k+1 ≤ p from h)) R.pos.le
  rw [pow_succ,← mul_assoc,hm] at h₃
  linarith [R.pos]

theorem sparse_form (W : World H) (R : Ray r p) (hm : ∀ k, Period r k → p ≤ k)
    (hf : FromL H r) (hr : r < 1) :
    ∃ j δ : ℕ, 0 < δ ∧ δ < 10 ∧ j < p ∧ r * 10^p = r + 10^j * δ := by
  obtain ⟨m,h⟩ := R.period.2
  have h₁ : (0:ℝ) < m := by linarith [lt_mul_of_one_lt_right R.pos R.big]
  obtain ⟨j,δ,hd,hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show m ≠ 0 by exact_mod_cast h₁.ne') 10 (by norm_num)
  have h₂ : 0 < δ := Nat.pos_of_ne_zero fun h => hd (h ▸ dvd_zero 10)
  have h₃ : (δ:ℝ) ≥ 1 := by exact_mod_cast h₂
  rw [hj] at h
  push_cast at h
  have hj' : j < p := by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<10)).mp
    linarith [mul_lt_mul_of_pos_right hr (by positivity : (0:ℝ)<10^p),
      le_mul_of_one_le_right (by positivity : (0:ℝ)≤10^j) h₃,R.pos]
  refine ⟨j,δ,h₂,?_,hj',h⟩
  by_contra! hle
  have hpos : 0 < δ%10 := Nat.pos_of_ne_zero fun h => hd (Nat.dvd_of_mod_eq_zero h)
  apply no_insert W R hm hf (show 0 < δ/10 by omega)
    (show 0 < 10^j * (δ%10) by positivity) (j:=j+1)
  · rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by norm_num)) (by positivity)
  · have eq : (10:ℝ)^j*δ = ↑(10^j*(δ%10)) + ↑(δ/10)*(10:ℝ)^(j+1) := by
      have e : ((δ%10:ℕ):ℝ)+10*↑(δ/10:ℕ) = δ := by exact_mod_cast Nat.mod_add_div δ 10
      push_cast
      rw [pow_succ]
      linear_combination -(10:ℝ)^j * e
    linarith

end Zoom

theorem World.sparse_left {H : Set ℝ} (W : World H) {x : ℝ} (hx : 0<x)
    (hr : ¬Irrational x) (hn : ¬TermD x) (hl : FromL H x) :
    ∃ k p δ : ℕ, 0<p ∧ 0<δ ∧ δ<10 ∧ Int.fract (x*10^k) * (10^p - 1) = δ := by
  classical
  obtain ⟨k,hk⟩ := Zoom.period_exists hr
  let r := Int.fract (x*10^k)
  let p := Nat.find hk
  obtain ⟨hp,c,hc⟩ := Zoom.tail_form hx hn k
  have R : Zoom.Ray r p := ⟨hp,(Int.fract_lt_one _).le,Nat.find_spec hk⟩
  have hm (j : ℕ) (h : Zoom.Period r j) : p ≤ j := Nat.find_min' hk h
  obtain ⟨j,δ,hδ,hd,hj,he⟩ := Zoom.sparse_form W R hm
    (Zoom.shift_l W hx hn k hl) (Int.fract_lt_one _)
  refine ⟨k+(p-j),p,δ,R.period.1,hδ,hd,?_⟩
  have e : r * 10^(p-j) = r / 10^j + δ := by
    have h := he
    rw [show p = (p-j)+j by omega,pow_add,← mul_assoc] at h
    field_simp
    linarith
  have h₁ : r/10^j < 1 :=
    (div_lt_one (by positivity)).mpr ((Int.fract_lt_one _).trans_le (one_le_pow₀ (by norm_num)))
  have h₂ : Int.fract (x*10^(k+(p-j))) = r/10^j := by
    apply Int.fract_eq_iff.mpr
    refine ⟨div_nonneg R.pos.le (by positivity),h₁,δ+c*10^(p-j),?_⟩
    rw [pow_add,← mul_assoc,hc,add_mul]
    push_cast
    change r*10^(p-j) + c*10^(p-j) - r/10^j = _
    rw [e]
    ring
  rw [h₂]
  field_simp
  linarith

end Shannon
end
end

/- switch.TermLeft -/
section
noncomputable section
namespace Shannon

lemma World.not_term_left {H : Set ℝ} (W : World H) (one : ¬FromL H 1) {x : ℝ}
    (hx : 0 < x) (ht : TermD x) : ¬ FromL H x := by
  obtain ⟨a,k,rfl⟩ := ht
  have hp : 1 ≤ a := Nat.pos_of_ne_zero (by intro e; simp [e] at hx)
  have he : ((a-1:ℕ):ℝ) = (a:ℝ)-1 := by rw [Nat.cast_sub hp,Nat.cast_one]
  intro h
  apply one
  intro ε hε
  have hk : (0:ℝ) < 10^k := by positivity
  obtain ⟨y,hy,hl,hu⟩ := h (min ε 1 * 10^k) (mul_pos (lt_min hε one_pos) hk)
  have hs := (W.scales _ (-k)).mp hy
  rw [zpow_neg,← div_eq_mul_inv] at hs
  have h₁ : a-min ε 1 < y/10^k := by rw [lt_div_iff₀ hk,sub_mul]; exact hl
  have h₂ : y/10^k < a := (div_lt_iff₀ hk).mpr hu
  have h₃ : 0 < y/10^k-(↑(a-1:ℕ):ℝ)*10^(0:ℤ) := by
    rw [zpow_zero,he]
    linarith [min_le_right ε 1]
  have h₄ : y/10^k-(↑(a-1:ℕ):ℝ)*10^(0:ℤ) < 10^(0:ℤ) := by
    rw [zpow_zero,he]
    linarith
  refine ⟨_,W.tails _ hs 0 (a-1) h₃ h₄,?_,by simpa only [zpow_zero] using h₄⟩
  rw [zpow_zero,he]
  linarith [min_le_left ε 1]

end Shannon
end
end

/- tsp.Terminal -/
section
open Filter Topology
noncomputable section
namespace Shannon
namespace TZoom

private abbrev U := Ultrafilter.of (atTop : Filter ℕ)

private def pts (B c k m : ℕ) : ℝ := 10^k - (c : ℝ) - B / 10^m

private def Good (c k : ℕ) : Prop := (2:ℝ) * (c + 1) < 10^k

private def Av (H : Set ℝ) (B c : ℕ) : Prop :=
  ∀ k, Good c k → ∀ᶠ m in U, pts B c k m ∈ H

private def Barrier (H : Set ℝ) (x w : ℝ) : Prop :=
  ∀ y ∈ H, x < y → x + w ≤ y

private def Hold (H : Set ℝ) (B c k j : ℕ) : Prop :=
  ∀ᶠ m in U, Barrier H (pts B c k m) (10^j / (2*10^m))

private def Reach (H : Set ℝ) (B j : ℕ) : Prop :=
  ∃ c k, Av H B c ∧ Good c k ∧ Hold H B c k j

variable {H : Set ℝ} {B c k l j m : ℕ}

private lemma high (k : ℕ) : ∀ᶠ m in U, k ≤ m :=
  (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)

private lemma decays (B : ℕ) : Tendsto (fun m : ℕ => (B : ℝ) / 10^m) U (𝓝 0) :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 10 by norm_num))).mono_left (Ultrafilter.of_le _)

private lemma pct (B : ℕ) : ∀ᶠ m in U, (B : ℝ) / 10^m < 1 :=
  (decays B).eventually (gt_mem_nhds zero_lt_one)

private lemma good_top (c : ℕ) : ∀ᶠ k in atTop, Good c k :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 10 by norm_num)).eventually
    (eventually_gt_atTop _)

private lemma pts_range (hB : 0 < B) (hk : Good c k)
    (hm : (B : ℝ) / 10^m < 1) :
    (10:ℝ)^k/2 < pts B c k m ∧ pts B c k m < (10:ℝ)^k := by
  unfold Good at hk
  unfold pts
  constructor <;> linarith [show 0 < (B:ℝ)/10^m by positivity, Nat.cast_nonneg (α := ℝ) c]

private lemma closed (hc : IsClosed H) (ha : Av H B c) (hk : Good c k) :
    (10:ℝ)^k - c ∈ H := by
  apply hc.mem_of_tendsto _ (ha k hk)
  unfold pts
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (10:ℝ)^k - c)).sub (decays B)

private lemma hold_bound (hc : IsClosed H) (hB : 0 < B)
    (ha : Av H B c) (hk : Good c k) (hw : Hold H B c k j) :
    (10:ℝ)^j ≤ 2 * B := by
  obtain ⟨m,hm⟩ := Filter.Eventually.exists hw
  have h := hm _ (closed hc ha hk) (by unfold pts; exact sub_lt_self _ (by positivity))
  unfold pts at h
  have h' : (10:ℝ)^j / (2*10^m) ≤ B / (10:ℝ)^m := by linarith
  field_simp at h'
  linarith

private lemma barrier_transfer (ht : Tails H) {x y w : ℝ} (k n : ℕ)
    (he : y = x + n * (10:ℝ)^k) (hx : 0 < x) (hw : x + w ≤ 10^k)
    (hb : Barrier H x w) : Barrier H y w := by
  intro z hz yz
  by_contra! h
  have hp : 0 < z - n * (10:ℝ)^k := by linarith
  have hq : z - n * (10:ℝ)^k < 10^k := by linarith
  have hz' := ht z hz (k:ℤ) n (by simpa using hp) (by simpa using hq)
  simp only [zpow_natCast] at hz'
  linarith [hb _ hz' (by linarith)]

private lemma extend (ht : Tails H) (hB : 0 < B) (hk : Good c k)
    (hjl : (10:ℝ)^j ≤ 2 * B) (hw : Hold H B c k j) (hkl : k ≤ l) :
    Hold H B c l j := by
  unfold Hold at *
  filter_upwards [hw,pct B] with m hm hsm
  have hx := (pts_range hB hk hsm).1
  apply barrier_transfer ht k (10^(l-k) - 1) _ (by linarith [show 0 < (10:ℝ)^k by positivity]) _ hm
  · unfold pts
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide : 0 < (10:ℕ)))]
    push_cast
    have hh : (10:ℝ)^l = 10^(l-k) * 10^k := by rw [← pow_add, Nat.sub_add_cancel hkl]
    linarith
  · unfold pts
    have ht' : (10:ℝ)^j/(2*10^m) ≤ B/(10:ℝ)^m := by
      field_simp
      linarith
    linarith [Nat.cast_nonneg (α := ℝ) c]

private lemma pts_term (hk : Good c k) (hm : (B : ℝ)/10^m < 1) :
    TermD (pts B c k m) := by
  unfold Good at hk
  have hlo : (c : ℝ) < 10^k := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hnat : c < 10^k := by exact_mod_cast hlo
  have hB : (B:ℝ) < (10:ℝ)^m := by
    simpa using (div_lt_iff₀ (by positivity : (0:ℝ) < 10^m)).mp hm
  have hl : B ≤ (10^k-c)*10^m := by
    have hh : B < 10^m := by exact_mod_cast hB
    exact hh.le.trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨(10^k-c)*10^m - B, -(m:ℤ), ?_⟩
  rw [zpow_neg, zpow_natCast, Nat.cast_sub hl, Nat.cast_mul, Nat.cast_sub hnat.le]
  unfold pts
  push_cast
  field_simp

private lemma barrier_gap (hc : IsClosed H) {x δ z : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hp : x ∈ H) (hz : z ∈ H) (hxz : x < z) (hh : Barrier H x δ) :
    ∃ w, Gap H x w := by
  let A := H ∩ Set.Ici (x+δ)
  have ha : A.Nonempty := ⟨z,hz,hh z hz hxz⟩
  have hb : BddBelow A := ⟨x+δ,fun y hy => hy.2⟩
  have hm : sInf A ∈ A := (hc.inter isClosed_Ici).csInf_mem ha hb
  have hu : x + δ ≤ sInf A := hm.2
  refine ⟨sInf A - x,hx,by linarith,hp,by simpa using hm.1,?_⟩
  intro y hy hxy
  linarith [csInf_le hb (show y ∈ A from ⟨hy,hh y hy hxy⟩)]

private def width (x : ℝ) (m k j : ℕ) : ℝ :=
  x * 10^j / (10^m * 10^k)

private lemma discrete {x : ℝ} (hx : (10:ℝ)^k/2 < x) (hy : x < 10^k)
    {n : ℕ} (hl : 10^j / (2*10^m) ≤ x / 10^n)
    (hu : x / 10^n < 10^(j+1) / (2*10^m)) :
    x / 10^n = width x m k j := by
  have h1 : (10:ℝ)^(j+n) < 10^(m+k+1) := by
    rw [pow_succ, pow_add, pow_add]
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hl
    linarith [mul_lt_mul_of_pos_left hy (by positivity : 0 < (10:ℝ)^m),
      show 0 < (10:ℝ)^m * 10^k by positivity]
  have h2 : (10:ℝ)^(m+k) < 10^(j+n+1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hu
    rw [pow_succ] at hu
    rw [pow_succ, pow_add, pow_add]
    linarith [mul_lt_mul_of_pos_left hx (by positivity : 0 < (10:ℝ)^m)]
  have ha := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp h1
  have hb := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp h2
  have he : (10:ℝ)^m * 10^k = 10^j * 10^n := by
    rw [← pow_add, ← pow_add, show m+k = j+n by omega]
  unfold width
  rw [he]
  field_simp

private lemma exact_gap (hc : IsClosed H)
    (hp : ∀ x w, Gap H x w → TermD x → PureAt x w) (hB : 0 < B)
    (ha : Av H B c) (hk : Good c k) (hw : Hold H B c k j)
    (hn : ¬ Reach H B (j+1)) :
    ∀ᶠ m in U, Gap H (pts B c k m) (width (pts B c k m) m k j) := by
  have hnh : ¬ Hold H B c k (j+1) := fun h => hn ⟨c,k,ha,hk,h⟩
  unfold Hold at *
  filter_upwards [hw, ha k hk,pct B,Ultrafilter.eventually_not.mpr hnh] with m hm hmem hsmall hnot
  obtain ⟨hx,hy⟩ := pts_range hB hk hsmall
  obtain ⟨w,g⟩ := barrier_gap hc (by linarith [show 0 < (10:ℝ)^k by positivity])
    (by positivity) hmem (closed hc ha hk)
    (by unfold pts; exact sub_lt_self _ (by positivity)) hm
  obtain ⟨n,_,rfl⟩ := hp _ _ g (pts_term hk hsmall)
  have hl := hm _ g.2.2.2.1 (by linarith [g.2.1])
  have hu : pts B c k m / 10^n < 10^(j+1) / (2*10^m) := by
    by_contra! hu
    exact hnot (fun y h hy' => by linarith [g.2.2.2.2 y h hy'])
  rwa [discrete hx hy (by linarith) hu] at g

private lemma high_offset (ht : Tails H) (hB : 0 < B)
    (h : ∀ᶠ m in U, ∃ n : ℕ, 0 < n ∧
      (n:ℝ) * 10^m - c - B / (10:ℝ)^m ∈ H) : Av H B c := by
  intro k hk
  filter_upwards [h,high k,pct B] with m hm hm' hs
  obtain ⟨n,hn,hm⟩ := hm
  have hx := pts_range hB hk hs
  let v := n * 10^(m-k) - 1
  have he : (n:ℝ) * 10^m - c - B / (10:ℝ)^m - (v:ℝ)*10^k = pts B c k m := by
    have hv : 1 ≤ n * (10:ℕ)^(m-k) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    unfold v pts
    rw [Nat.cast_sub hv]
    push_cast
    rw [show (10:ℝ)^m = 10^(m-k)*10^k by rw [← pow_add,Nat.sub_add_cancel hm']]
    ring
  have hh : 0 < pts B c k m := by linarith [show 0 < (10:ℝ)^k by positivity]
  have h' := ht _ hm (k : ℤ) v (by rw [zpow_natCast,he]; exact hh)
    (by rw [zpow_natCast,he]; exact hx.2)
  simpa only [zpow_natCast,he] using h'

private lemma rescale (hs : Scales H) {x : ℝ} (hx : x ∈ H) (n : ℕ) :
    x * 10^n ∈ H := by simpa using (hs _ (n : ℤ)).mp hx

private lemma make_offset (hs : Scales H) (ht : Tails H)
    (hB : 0 < B) {a : ℕ} (hc : Good c (a+j)) (hj : 10^j ≤ B)
    (hg : ∀ᶠ m in U, Gap H (pts B c (a+j) m)
      (width (pts B c (a+j) m) m (a+j) j)) :
    Av H B (c + (B-10^j)*10^a) := by
  apply high_offset ht hB
  filter_upwards [hg] with m hm
  have hr := rescale hs hm.2.2.2.1 (m+a)
  have hkc : c < (10:ℕ)^(a+j) := by
    unfold Good at hc
    exact_mod_cast (show (c : ℝ) < 10^(a+j) by linarith [Nat.cast_nonneg (α := ℝ) c])
  refine ⟨(10^(a+j)-c)*10^a,Nat.mul_pos (Nat.sub_pos_of_lt hkc) (by positivity),?_⟩
  convert hr using 1
  rw [Nat.cast_mul, Nat.cast_sub hkc.le, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj]
  unfold width pts
  push_cast
  simp only [pow_add]
  field_simp
  ring

private lemma upper (hc : IsClosed H) (hB : 0 < B)
    (ha : Av H B c) (hk : Good c k)
    (hbig : ((c:ℝ)+1) * 10^j < (10:ℝ)^k)
    (hg : ∀ᶠ m in U, Gap H (pts B c k m) (width (pts B c k m) m k j)) :
    (10:ℕ)^j ≤ B := by
  obtain ⟨m,gm,hm⟩ := (hg.and (pct B)).exists
  have hw := gm.2.2.2.2 _ (closed hc ha hk)
    (by unfold pts; exact sub_lt_self _ (by positivity))
  have hw' : width (pts B c k m) m k j ≤ (B:ℝ) / 10^m := by
    unfold pts at *
    linarith
  unfold width at hw'
  field_simp at hw'
  by_contra! h
  have ht : (B:ℝ)+1 ≤ 10^j := by exact_mod_cast h
  have hx : (10:ℝ)^k - ((c:ℝ)+1) < pts B c k m := by unfold pts; linarith
  linarith [mul_lt_mul_of_pos_right hx (by positivity : (0:ℝ) < 10^j),
    mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 10^k)]

private lemma plus_transfer {a r D : ℕ} (ht : Tails H)
    (hh : D+1 ≤ 10^r) {w : ℝ}
    (hp : 0 < pts B c a m) (hw : pts B c a m + w ≤ 10^a)
    (hb : Barrier H (pts B c a m) w) :
    Barrier H (pts B (c+D*10^a) (a+r) m) w := by
  apply barrier_transfer ht a (10^r-(D+1)) _ hp hw hb
  unfold pts
  rw [Nat.cast_sub hh, pow_add]
  push_cast
  ring

private lemma improve (hc : IsClosed H) (ht : Tails H)
    (hp : ∀ x w, Gap H x w → TermD x → PureAt x w) (hB : 0 < B)
    (hn : ¬ Reach H B (j+1)) {a r D : ℕ} (hD : 0 < D)
    (hr : D+1 ≤ 10^r) (ha : Good c a) (hbig : ((c:ℝ)+1)*10^r < (10:ℝ)^a)
    (he : Good (c+D*10^a) (a+r))
    (h1 : Av H B c) (h2 : Av H B (c+D*10^a)) (h3 : Hold H B c a j) : False := by
  have hwide : Hold H B (c+D*10^a) (a+r) j := by
    unfold Hold at *
    filter_upwards [h3,pct B] with m hm hs
    have hx := (pts_range hB ha hs).1
    refine plus_transfer ht hr (by linarith [show 0 < (10:ℝ)^a by positivity]) ?_ hm
    have hd := hm _ (closed hc h1 ha)
      (by unfold pts; exact sub_lt_self _ (by positivity))
    linarith [Nat.cast_nonneg (α := ℝ) c]
  have ga := exact_gap hc hp hB h1 ha h3 hn
  have gb := exact_gap hc hp hB h2 he hwide hn
  obtain ⟨m,gm,gn,hm⟩ := (ga.and (gb.and (pct B))).exists
  have hb' := gm.2.2.2.2 _ (closed hc h1 ha)
    (by unfold pts; exact sub_lt_self _ (by positivity))
  have hu : pts B c a m + width (pts B c a m) m a j ≤ 10^a := by
    linarith [Nat.cast_nonneg (α := ℝ) c]
  have hl := plus_transfer ht hr gm.1 hu gm.2.2.2.2 _ gn.2.2.2.1 (by linarith [gn.2.1])
  have hw := le_of_add_le_add_left hl
  unfold width at hw
  rw [pow_add] at hw
  field_simp at hw
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hlt : pts B (c+D*10^a) (a+r) m < pts B c a m * 10^r := by
    unfold pts
    push_cast
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_right hD' (by positivity : (0:ℝ) ≤ 10^a),
      mul_lt_mul_of_pos_right hm (by positivity : (0:ℝ) < 10^r),
      show 0 < (B:ℝ)/10^m by positivity, Nat.cast_nonneg (α := ℝ) c]
  linarith

private lemma ascend (hc : IsClosed H) (hs : Scales H) (ht : Tails H)
    (hp : ∀ x w, Gap H x w → TermD x → PureAt x w) (hB : 0 < B)
    (h : Reach H B j) (hne : (10:ℕ)^j ≠ B) : Reach H B (j+1) := by
  by_contra hn
  obtain ⟨c,k,h1,hk,h3⟩ := h
  let D : ℕ := B-10^j
  obtain ⟨r,hgr⟩ := (good_top D).exists
  have hr : D+1 ≤ 10^r := by
    unfold Good at hgr
    exact_mod_cast (show (D:ℝ)+1 ≤ 10^r by linarith [Nat.cast_nonneg (α := ℝ) D])
  have htend := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 10 by norm_num)
  obtain ⟨a,ha,hka,hbig,hbig'⟩ := ((good_top c).and ((eventually_ge_atTop k).and
    ((htend.eventually (eventually_gt_atTop (((c:ℝ)+1)*10^r))).and
      (htend.eventually (eventually_gt_atTop (((c:ℝ)+1)*10^j)))))).exists
  have hbd := hold_bound hc hB h1 hk h3
  have hld := extend ht hB hk hbd h3 hka
  have hj := upper hc hB h1 ha hbig' (exact_gap hc hp hB h1 ha hld hn)
  have hD : 0 < D := Nat.sub_pos_of_lt (lt_of_le_of_ne hj hne)
  have hg : Good c (a+j) := lt_of_lt_of_le ha
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (Nat.le_add_right a j))
  have hg' := exact_gap hc hp hB h1 hg (extend ht hB hk hbd h3 (by omega)) hn
  have h2 : Av H B (c+D*10^a) := make_offset hs ht hB hg hj hg'
  apply improve hc ht hp hB hn hD hr ha hbig _ h1 h2 hld
  unfold Good at *
  push_cast
  rw [pow_add]
  linarith [mul_lt_mul_of_pos_left hgr (show 0 < (10:ℝ)^a by positivity)]

private lemma initial (hs : Scales H) (ht : Tails H)
    {b : ℝ} {e : ℕ} (hbd : (B : ℝ) = b*10^e) (hB : 10^e < B)
    (hg : ∀ᶠ n : ℕ in atTop, Gap H (1-b/10^n) ((1-b/10^n)/10^n)) :
    Reach H B 0 := by
  have hB0 : 0 < B := lt_trans (by positivity) hB
  let c : ℕ := B - 10^e
  have h1 : Av H B c := by
    apply high_offset ht hB0
    filter_upwards [hg.filter_mono (Ultrafilter.of_le _)] with m hm
    refine ⟨10^e, by positivity, ?_⟩
    have hy := rescale hs hm.2.2.2.1 (m+e)
    convert hy using 1
    unfold c
    rw [Nat.cast_sub hB.le, hbd, Nat.cast_pow, pow_add]
    push_cast
    field_simp
    ring
  obtain ⟨k,hk⟩ := (good_top c).exists
  refine ⟨c,k,h1,hk,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 hg
  filter_upwards [high (M+e),(decays B).eventually (gt_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num))] with m hm hsmall
  have gm := hM (m-e) (by omega)
  have he : b / (10:ℝ)^(m-e) = B / (10:ℝ)^m := by
    rw [hbd,show (10:ℝ)^m = 10^(m-e)*10^e by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
    field_simp
  rw [he] at gm
  refine barrier_transfer ht 0 (10^k-(c+1)) ?_ gm.1 ?_ ?_
  · unfold Good at hk
    have hkc : c+1 ≤ 10^k := by
      exact_mod_cast (show (c:ℝ)+1 ≤ 10^k by linarith [Nat.cast_nonneg (α := ℝ) c])
    rw [Nat.cast_sub hkc]
    unfold pts
    push_cast
    ring
  · have hh : 1/(2*10^m) ≤ (B:ℝ)/10^m := by
      field_simp
      linarith [show (1:ℝ) ≤ B by exact_mod_cast hB0]
    simp only [pow_zero]
    linarith
  · intro y hy hxy
    have hh : 10^0/(2*10^m) ≤ (1 - (B:ℝ)/10^m)/10^(m-e) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_zero]
      linarith [mul_lt_mul_of_pos_right hsmall (by positivity : (0:ℝ) < 10^m),
        pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (Nat.sub_le m e)]
    linarith [gm.2.2.2.2 _ hy hxy]

private lemma repr {b : ℝ} (hd : TermD b) : ∃ e B : ℕ, (B : ℝ) = b * 10^e := by
  obtain ⟨n,k,rfl⟩ := hd
  cases k with
  | ofNat k => exact ⟨0,n*10^k,by push_cast; simp⟩
  | negSucc k =>
    refine ⟨k+1,n,?_⟩
    rw [Int.negSucc_eq, zpow_neg, ← Int.natCast_succ, zpow_natCast]
    field_simp

end TZoom
open TZoom

theorem terminal_zoom {H : Set ℝ} (hc : IsClosed H) (hs : Scales H) (ht : Tails H)
    (hp : ∀ x w, Gap H x w → TermD x → PureAt x w)
    {b : ℝ} (hb : 1 < b) (hd : TermD b)
    (hg : ∀ᶠ n : ℕ in atTop, Gap H (1-b/10^n) ((1-b/10^n)/10^n)) :
    ∃ k : ℤ, b = 10^k := by
  obtain ⟨e,B,hB⟩ := TZoom.repr hd
  have hlt : (10:ℕ)^e < B := by
    have h := mul_lt_mul_of_pos_right hb (show 0 < (10:ℝ)^e by positivity)
    exact_mod_cast (show (10:ℝ)^e < B by linarith)
  have hpos : 0 < B := lt_trans (by positivity) hlt
  by_contra hn
  have hall (j : ℕ) : Reach H B j := by
    induction j with
    | zero => exact initial hs ht hB hlt hg
    | succ j ih =>
      refine ascend hc hs ht hp hpos ih ?_
      intro he
      apply hn
      refine ⟨(j:ℤ)-e,?_⟩
      rw [zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0), zpow_natCast, zpow_natCast,
        eq_div_iff (by positivity), ← hB]
      exact_mod_cast he.symm
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 10 by norm_num)).eventually (eventually_gt_atTop (2*(B:ℝ)))).exists
  obtain ⟨_,_,ha,hk,hw⟩ := hall j
  exact (not_lt_of_ge (hold_bound hc hpos ha hk hw)) hj

end Shannon
end
end

/- switch.Offset -/
section
open Filter Topology
noncomputable section
namespace Shannon.LeftOne

variable {H : Set ℝ} {z : ℝ} {k : ℤ}

def Pattern (H : Set ℝ) (z : ℝ) (k : ℤ) :=
  ∀ᶠ n : ℕ in atTop, Gap H (10^n+z) ((10^n+z)*10^k/10^n)

def RationalOffsets (H : Set ℝ) :=
  ∀ z : ℝ, ∀ k : ℤ, z < 0 → Pattern H z k → ¬Irrational z

def Sparse (H : Set ℝ) := ∀ x∈H, 0 < x → ¬Irrational x → ¬TermD x → FromL H x →
  ∃ a p : ℕ, 0 < p ∧ Int.fract (x*10^a)*(10^p-1)=9

def NoCarry (H : Set ℝ) := ∀ x w, Gap H x w → ¬Irrational x → ¬TermD x →
  ∀ᶠ n : ℕ in atTop, Int.fract (x*10^n) + Int.fract (w*10^n) ≤ 1

private lemma shift (x : ℝ) (n : ℕ) :
    Int.fract (x*10^n) = Int.fract (Int.fract x*10^n) := by
  rw [eq_comm]
  refine Int.fract_eq_fract.mpr ⟨-⌊x⌋*(10:ℤ)^n,?_⟩
  unfold Int.fract
  push_cast
  ring

private lemma move (n j : ℕ) :
    Int.fract (((10:ℝ)^n+z)*10^j) = Int.fract (z*10^j) := by
  rw [add_mul,← pow_add,show (10:ℝ)^(n+j) = ((10^(n+j):ℕ):ℝ) by push_cast; rfl,
    Int.fract_natCast_add]

private lemma repeatHigh {a p : ℕ} (hp : 0 < p)
    (h : Int.fract (z*10^a)*(10^p-1)=9) (j : ℕ) :
    1/2 < Int.fract (z*10^(a+p*j+(p-1))) := by
  have hr : Int.fract (z*10^a)*10^p = Int.fract (z*10^a)+9 := by linarith
  have e (i : ℕ) : Int.fract (z*10^(a+p*i)) = Int.fract (z*10^a) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← add_assoc,pow_add _ (a+p*i),← mul_assoc,shift _ p,ih,hr,
        Int.fract_add_ofNat,Int.fract_fract]
  have e' : Int.fract (z*10^a)*10^(p-1)*10 = Int.fract (z*10^a)+9 := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hp,hr]
  rw [pow_add _ (a+p*j),← mul_assoc,shift _ (p-1),e]
  rw [Int.fract_eq_self.mpr ⟨by have := Int.fract_nonneg (z*10^a); positivity,
    by linarith [Int.fract_lt_one (z*10^a)]⟩]
  linarith [Int.fract_nonneg (z*10^a)]

private lemma offset_nt (hz : z < 0) (ht : ¬TermD (-z)) (n : ℕ) :
    ¬TermD ((10:ℝ)^n+z) := by
  rintro ⟨a,l,he⟩
  let u := (-l).toNat
  let v := l.toNat
  have h : ((10:ℝ)^n+z)*10^u = (a:ℝ)*10^v := by
    rw [he,mul_assoc,← zpow_natCast,← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),
      show l+(u:ℤ)=(v:ℤ) by unfold u v; omega,zpow_natCast]
  have e : -z*10^u = (10:ℝ)^(n+u)-a*10^v := by rw [pow_add]; linarith
  have h₁ : (a:ℝ)*10^v ≤ 10^(n+u) := by
    linarith [show 0 < -z*10^u by exact mul_pos (neg_pos.mpr hz) (by positivity)]
  apply ht
  refine ⟨10^(n+u)-a*10^v,-(u:ℤ),?_⟩
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,eq_div_iff (by positivity),
    Nat.cast_sub (show a*10^v ≤ 10^(n+u) by exact_mod_cast h₁)]
  push_cast
  exact e

private lemma offset_rat (hr : ¬Irrational z) (n : ℕ) : ¬Irrational ((10:ℝ)^n+z) := by
  obtain ⟨q,rfl⟩ := exists_rat_of_not_irrational hr
  intro irr
  exact irr ⟨10^n+q,by push_cast; rfl⟩

private lemma carryHit (hz : z < 0) (hr : ¬Irrational z) (ht : ¬TermD (-z))
    (hnc : NoCarry H) (hg : Pattern H z k)
    {a p : ℕ} (hp : 0 < p) (h : Int.fract (z*10^a)*(10^p-1)=9) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  let v := N+(-k).toNat
  let n := ((p*v:ℕ)+k).toNat
  have hv : v ≤ p*v := Nat.le_mul_of_pos_left v hp
  have hn : N ≤ n := by unfold n; unfold v at *; omega
  have e : (n:ℤ) = (p*v:ℕ)+k := by unfold n; unfold v at *; omega
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hnc _ _ (hN n hn) (offset_rat hr n) (offset_nt hz ht n))
  let b := a+p*M+(p-1)
  have hb : M ≤ b+p*v := by unfold b; have := Nat.le_mul_of_pos_left M hp; omega
  have hh := hM _ hb
  have eq : ((10:ℝ)^n+z)*10^k/10^n*10^(b+p*v) = (10^n+z)*10^b := by
    rw [pow_add _ b,← zpow_natCast (10:ℝ) (p*v)]
    have en : (10:ℝ)^n = 10^(p*v:ℕ) * 10^k := by
      rw [← zpow_natCast (10:ℝ) n,e,zpow_add₀ (by norm_num),zpow_natCast]
    rw [en,zpow_natCast]
    field_simp
  rw [eq,move,move,show b+p*v = a+p*(M+v)+(p-1) by unfold b; rw [Nat.mul_add p M v]; omega] at hh
  have h1 : 1/2 < Int.fract (z*10^b) := repeatHigh hp h M
  linarith [repeatHigh hp h (M+v)]

theorem term (rat : RationalOffsets H) (sparse : Sparse H) (nocarry : NoCarry H)
    (hz : z < 0) (hg : Pattern H z k)
    (hl : ∀ᶠ n : ℕ in atTop, FromL H (10^n+z)) : TermD (-z) := by
  by_contra ht
  have hr := rat z k hz hg
  obtain ⟨n,g,l⟩ := (hg.and hl).exists
  obtain ⟨a,p,hp,h⟩ := sparse _ g.2.2.1 g.1 (offset_rat hr n) (offset_nt hz ht n) l
  rw [move] at h
  exact carryHit hz hr ht nocarry hg hp h

end Shannon.LeftOne
end
end

/- switch.Boundaries -/
section
open Filter Topology
noncomputable section
namespace Shannon.Zoom

variable {H : Set ℝ} {r a b z u L : ℝ} {p : ℕ} {i h : ℕ → ℝ}

theorem Track.boundaries (T : Track H r p a b z i h) (W : World H) (R : Ray r p)
    (hi : Tendsto i atTop (𝓝 u)) (hh : Tendsto h atTop (𝓝 L)) :
    a ≤ u ∧ u ≤ z ∧ u+L ≤ b ∧ Fixed H r p u ∧ Fixed H r p (u+L) ∧
      ∀ x, u < x → x < u+L → ¬Fixed H r p x := by
  have hj := hi.add hh
  refine ⟨ge_of_tendsto hi (T.slot.mono fun _ h => h.au),
    le_of_tendsto hi (T.slot.mono fun _ h => h.uz.le),
    le_of_tendsto hj (T.slot.mono fun _ h => h.vb),?_,?_,?_⟩
  · filter_upwards [R.drop W a b T.good] with n hn
    apply W.closed.mem_of_tendsto (hi.const_add _)
    filter_upwards [T.slot,eventually_ge_atTop n] with m hm hnm
    exact hn m hnm _ ⟨hm.au,hm.uz.le.trans (hm.zv.le.trans hm.vb)⟩ hm.gap.2.2.1
  · filter_upwards [R.drop W a b T.good] with n hn
    apply W.closed.mem_of_tendsto (hj.const_add _)
    filter_upwards [T.slot,eventually_ge_atTop n] with m hm hnm
    exact hn m hnm _ ⟨hm.au.trans (hm.uz.le.trans hm.zv.le),hm.vb⟩
      (by rw [← add_assoc];exact hm.gap.2.2.2.1)
  · intro x hx hy hf
    obtain ⟨n,hn,hg,h₁,h₂⟩ := (hf.and (T.slot.and
      ((hi.eventually (gt_mem_nhds hx)).and (hj.eventually (lt_mem_nhds hy))))).exists
    have := hg.gap.2.2.2.2 _ hn (by linarith)
    linarith

def ExactFor (H : Set ℝ) (r : ℝ) (p : ℕ) : Prop :=
  ∀ {a b z u L : ℝ} {i h : ℕ → ℝ}, Track H r p a b z i h → b < 0 → 0 < L →
    Tendsto i atTop (𝓝 u) → Tendsto h atTop (𝓝 L) →
    ∃ k : ℤ, L = r * 10^k ∧ ∀ᶠ n in atTop,
      Gap H (C r p n+u) ((C r p n+u)*10^k / 10^(p*n))

theorem ExactFor.gap (E : ExactFor H r p) (W : World H) (R : Ray r p)
    {v : ℝ} (hb : b < 0) (ha : Fixed H r p a) (hb' : Fixed H r p b)
    (h₁ : a < v) (h₂ : v ≤ b) :
    ∃ x w : ℝ, a ≤ x ∧ x < v ∧ x+w ≤ b ∧ Fixed H r p (x+w) ∧
      (∀ y, x < y → y < x+w → ¬Fixed H r p y) ∧
      ∃ k : ℤ, w = r*10^k ∧ ∀ᶠ n in atTop,
        Gap H (C r p n+x) ((C r p n+x)*10^k / 10^(p*n)) := by
  obtain ⟨z,i,h,hz,T⟩ := R.track W (.inr hb) ha hb' h₁ h₂
  obtain ⟨u,L,hl,hi,hh,_⟩ := T.limits W R
  obtain ⟨hu,hz',hb'',_,hf,hex⟩ := T.boundaries W R hi hh
  exact ⟨u,L,hu,hz'.trans_lt hz,hb'',hf,hex,E T hb hl hi hh⟩

end Shannon.Zoom
end
end

/- switch.Accumulate -/
section
open Filter Topology
noncomputable section
namespace Shannon.Zoom

variable {H : Set ℝ} {r z : ℝ} {p : ℕ}

/-- A fixed negative offset can be approached from the left at each late scale. -/
theorem ExactFor.accum (E : ExactFor H r p) (W : World H) (R : Ray r p)
    (hz : z < 0) (hf : Fixed H r p z) :
    ∀ᶠ n in atTop, FromL H (C r p n+z) := by
  let a := z*10^p
  let T := {x | a ≤ x ∧ x < z ∧ Fixed H r p x}
  have hstart : a ∈ T := ⟨le_rfl,by unfold a; nlinarith [R.big],hf.mul W⟩
  have ht : T.Nonempty := ⟨_,hstart⟩
  have hb : BddAbove T := ⟨z,fun _ h => h.2.1.le⟩
  let b := sSup T
  have ha : a ≤ b := le_csSup hb hstart
  have drop := R.drop W a z (.inr hz)
  have proj : ∀ᶠ n in atTop, ∀ x ∈ T, C r p n+x ∈ H := by
    filter_upwards [drop] with n hn x hx
    obtain ⟨m,hm,he⟩ := (hx.2.2.and (eventually_ge_atTop n)).exists
    exact hn m he x ⟨hx.1,hx.2.1.le⟩ hm
  have active : Fixed H r p b := by
    filter_upwards [proj] with n hn
    have hc : IsClosed {x | C r p n+x ∈ H} :=
      W.closed.preimage (continuous_const.add continuous_id)
    exact closure_minimal (s := T) (fun x hx => hn x hx) hc (csSup_mem_closure ht hb)
  filter_upwards [proj,drop] with n hn hn' ε hε
  by_contra bad
  have hu : b ≤ z-ε := by
    apply csSup_le ht
    intro x hx
    by_contra! lt
    exact bad ⟨_,hn x hx,by linarith,by linarith [hx.2.1]⟩
  obtain ⟨x,w,hx,hl,hh,hf',_,k,hk,hg⟩ :=
    E.gap W R hz active hf (show b < z by linarith) le_rfl
  have hw : 0 < w := by rw [hk]; have := R.pos; positivity
  have eq : x+w = z := by
    by_contra hne
    have ht' : x+w ∈ T := ⟨by linarith,lt_of_le_of_ne hh hne,hf'⟩
    have := show x+w ≤ b from le_csSup hb ht'
    linarith
  have lim := R.pow.const_div_atTop (x*(10:ℝ)^k)
  obtain ⟨m,hgm,hm,hm'⟩ := (hg.and ((eventually_ge_atTop n).and
    (lim.eventually (lt_mem_nhds (show -ε < 0 by linarith))))).exists
  let y := x + (C r p m+x)*10^k/10^(p*m)
  have hy : y = z + x*10^k/10^(p*m) := by
    have e : C r p m * 10^k / 10^(p*m) = w := by
      rw [C,hk]
      field_simp
    unfold y
    rw [add_mul,add_div,e]
    linarith
  have hylo : a ≤ y := by
    have hh' := hgm.2.1
    unfold y
    linarith
  have hyhi : y < z := by
    rw [hy]
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (hl.trans hz) (by positivity)) (by positivity))
  have hyH : C r p m+y ∈ H := by
    unfold y
    rw [← add_assoc]
    exact hgm.2.2.2.1
  exact bad ⟨_,hn' _ hm y ⟨hylo,hyhi.le⟩ hyH,by linarith,by linarith⟩

theorem ExactFor.pair (E : ExactFor H r p) (W : World H) (R : Ray r p)
    (hf : FromL H r) : ∃ (b : ℝ) (k : ℤ), 0 < b ∧ ∀ᶠ n in atTop,
      Gap H (C r p n - b) ((C r p n-b)*10^k / 10^(p*n)) ∧
      FromL H (C r p n-b) ∧ FromL H (C r p n-b+r*10^k) := by
  obtain ⟨x,hx,hf⟩ := R.left W hf
  have hx' : x*10^p < x := by nlinarith [R.big]
  obtain ⟨u,w,_,hu,hw,hg,_,k,rfl,h⟩ := E.gap W R hx (hf.mul W) hf hx' le_rfl
  have h₁ : u < 0 := hu.trans hx
  have h₂ : Fixed H r p u := h.mono fun _ h' => h'.2.2.1
  refine ⟨-u,k,neg_pos.mpr h₁,?_⟩
  filter_upwards [h,E.accum W R h₁ h₂,E.accum W R (hw.trans_lt hx) hg] with n g l l'
  rw [sub_neg_eq_add,add_assoc (C r p n) u]
  exact ⟨g,l,l'⟩

end Shannon.Zoom
end
end

/- switch.Tower -/
section
open Filter Topology
noncomputable section
namespace Shannon.LeftOne
open Zoom

variable {H : Set ℝ} {z : ℝ} {k : ℤ}

abbrev Supply (H : Set ℝ) := ExactFor H 1 1

theorem one : Zoom.Ray 1 1 := ⟨by norm_num, le_rfl, by norm_num, 9, by norm_num⟩

theorem supply (W : World H) (s : Supply H)
    {a b v : ℝ} (hb : b < 0) (ha : Fixed H 1 1 a) (hb' : Fixed H 1 1 b)
    (h₁ : a < v) (h₂ : v ≤ b) :
    ∃ z w : ℝ, a ≤ z ∧ z < v ∧ z+w ≤ b ∧ Fixed H 1 1 (z+w) ∧
      (∀ x, z < x → x < z+w → ¬Fixed H 1 1 x) ∧
      ∃ k : ℤ, w = 10^k ∧ Pattern H z k := by
  simpa only [Pattern,C,one_mul] using s.gap W one hb ha hb' h₁ h₂

private theorem normalize (W : World H) (hg : Pattern H z k) :
    ∀ᶠ n : ℕ in atTop, Gap H (1-(-z / 10^k)/10^n) ((1-(-z / 10^k)/10^n)/10^n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop (N+(-k).toNat)] with n hn
  let m := ((n:ℤ)+k).toNat
  have hm : N ≤ m := by unfold m; omega
  have he : (10:ℝ)^m = 10^n*10^k := by
    rw [← zpow_natCast (10:ℝ) m,show (m:ℤ)=n+k by unfold m; omega,
      zpow_add₀ (by norm_num),zpow_natCast]
  have e : ((10:ℝ)^m+z)*10^(-(m:ℤ)) = 1-(-z / 10^k)/10^n := by
    rw [zpow_neg,zpow_natCast,he]
    field_simp
    ring
  have e' : ((10:ℝ)^m+z)*10^k/10^m*10^(-(m:ℤ)) = (1-(-z / 10^k)/10^n)/10^n := by
    rw [← e,he]
    field_simp
  have h := (hN _ hm).scale W.scales (-(m:ℤ))
  rwa [e,e'] at h

theorem power (W : World H) (s : Supply H)
    (rat : RationalOffsets H) (sparse : Sparse H) (nc : NoCarry H)
    (hz : z+10^k < 0) (hg : Pattern H z k) :
    ∃ l : ℤ, -z = 10^l := by
  have hp : 0 < (10:ℝ)^k := by positivity
  have h : z < 0 := by linarith
  have hf : Fixed H 1 1 z := by
    filter_upwards [hg] with n hn
    simpa only [C,one_mul] using hn.2.2.1
  obtain ⟨a,b,e⟩ := term rat sparse nc h hg (by simpa only [C,one_mul] using s.accum W one h hf)
  have ht : TermD (-z / 10^k) :=
    ⟨a,b-k,by rw [e,zpow_sub₀ (by norm_num : (10:ℝ)≠0),mul_div_assoc]⟩
  obtain ⟨l,hl⟩ := terminal_zoom W.closed W.scales W.tails
    (fun _ _ g => W.toCycleData.pure_term g)
    (by rw [lt_div_iff₀ hp]; linarith) ht (normalize W hg)
  exact ⟨l+k,by rw [zpow_add₀ (by norm_num : (10:ℝ)≠0)]; exact (div_eq_iff hp.ne').mp hl⟩

end Shannon.LeftOne
end
end

/- switch.Low -/
section
open Filter Topology
noncomputable section
namespace Shannon.LeftOne
open Zoom

variable {H : Set ℝ} {z : ℝ}

private lemma separation {x y : ℝ} (hx : ∃ k : ℤ, x = 10^k)
    (hy : ∃ k : ℤ, y = 10^k) (h : x < y) : x*10 ≤ y := by
  obtain ⟨k,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  have hkj : k+1 ≤ j := by
    have : k < j := by
      by_contra! bad
      exact h.not_ge (zpow_le_zpow_right₀ (by norm_num) bad)
    omega
  rw [← zpow_add_one₀ (by norm_num : (10:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) hkj

private theorem fixedDiv (W : World H) (hf : Fixed H 1 1 z) : Fixed H 1 1 (z/10) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := (W.scales _ (-1)).mp (hN (n+1) (by omega))
  simp only [C,one_mul,pow_succ,zpow_neg,zpow_one,add_div,mul_div_cancel_right₀ _
    (by norm_num : (10:ℝ)≠0),← div_eq_mul_inv] at h ⊢
  exact h

theorem fixedPower (W : World H) (s : Supply H)
    (rat : RationalOffsets H) (sparse : Sparse H) (nc : NoCarry H)
    (hz : z < 0) (hf : Fixed H 1 1 z) : ∃ k : ℤ, -z = 10^k := by
  have hl : z/10 < 0 := by linarith
  have hr := fixedDiv W hf
  obtain ⟨x,w,h₁,h₂,h₃,_,_,k,rfl,h₄⟩ := supply W s hl hf hr (show z < z/10 by linarith) le_rfl
  have hx := power W s rat sparse nc (h₃.trans_lt hl) h₄
  rcases h₁.eq_or_lt with h | h
  · exact h.symm ▸ hx
  obtain ⟨y,u,e₁,e₂,e₃,_,_,j,rfl,e₄⟩ := supply W s hl hf hr h h₂.le
  have hy := power W s rat sparse nc (e₃.trans_lt hl) e₄
  have hh := separation hx hy (neg_lt_neg e₂)
  linarith

theorem exclude (W : World H) (s : Supply H)
    (sparse : Sparse H) (nc : NoCarry H) : ¬ FromL H 1 := by
  have rat : RationalOffsets H := by
    intro z k _ ht irr
    exact W.rational_offset (b := -z) one k
      (by simpa only [C,one_mul,sub_neg_eq_add,Pattern] using ht) irr.neg
  intro h
  obtain ⟨x,hx,hf⟩ := one.left W h
  have hs : Fixed H 1 1 (x*10) := by simpa only [pow_one] using hf.mul W
  obtain ⟨z,w,_,hz,hu,hg,_,k,rfl,hk⟩ := supply W s hx hs hf (show x*10 < x by linarith) le_rfl
  have hn := hu.trans_lt hx
  have hp := power W s rat sparse nc hn hk
  have h₁ := separation (fixedPower W s rat sparse nc hn hg) hp
    (by linarith [show 0 < (10:ℝ)^k by positivity])
  have h₂ := separation ⟨k,rfl⟩ hp (show (10:ℝ)^k < -z by linarith)
  linarith

end Shannon.LeftOne
end
end

/- machine.Pin -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

variable {x y w d : ℝ} {t k : ℕ}

theorem pin (W : World H) (g : Gap H x w) (hw : w*10^t = z)
    (hx : x < 10^k*z) (hy : y ∈ H) (hle : z ≤ y) (hcl : 10^k*(y-z) < w) :
    z = y := by
  have m : Mark H (k+t) x := ⟨w,g,by rw [pow_add,mul_assoc,mul_comm ((10:ℝ)^t),hw]; exact hx⟩
  have h := ((W.preserve _ _ _ g).mp m).scale W.scales (t:ℤ)
  rw [zpow_natCast,hw] at h
  obtain ⟨d,hd,hz⟩ := h
  by_contra hne
  have h₁ := hd.2.2.2.2 _ hy (lt_of_le_of_ne hle hne)
  have h₂ : w < 10^k*d := by
    rw [← hw,pow_add,mul_right_comm] at hz
    exact lt_of_mul_lt_mul_right hz (by positivity : (0:ℝ) ≤ 10^t)
  linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 10^k)]

theorem reject (W : World H) (g : Gap H x w) (g' : Gap H z d) (hw : w*10^t = z)
    (hx : 10^k*z ≤ x) (hd : w < 10^k*d) : False := by
  have m : Mark H (k+t) z := ⟨d,g',by
    rw [← hw,pow_add,mul_right_comm]
    exact mul_lt_mul_of_pos_right hd (by positivity)⟩
  have m' := m.scale W.scales (-(t:ℤ))
  rw [← hw,zpow_neg,zpow_natCast,← div_eq_mul_inv,mul_div_cancel_right₀ _ (by positivity)] at m'
  obtain ⟨v,gv,hv⟩ := (W.preserve _ _ _ g).mpr m'
  rw [gv.unique g,pow_add,mul_assoc,mul_comm ((10:ℝ)^t),hw] at hv
  exact hv.not_ge hx

variable {i h : ℕ → ℝ} {L : ℝ}

theorem C_add (r : ℝ) (p n j : ℕ) :
    C r p (n+j) = C r p n * 10^(p*j) := by rw [C,C,Nat.mul_add,pow_add,mul_assoc]

theorem Track.closeTo (T : Track H r p a b z i h) (W : World H) (R : Ray r p)
    (hb : b < 0) (hi : Tendsto i atTop (𝓝 u)) (j : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, i (n+j) ≤ i n ∧ i (n+j) < 0 ∧ 0 < C r p n+i (n+j) ∧
      C r p (n+j)+i (n+j) < 10^(p*j+1)*(C r p n+i (n+j)) ∧
      10^(p*j+1)*(i n - i (n+j)) < d := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (T.cmp W R)
  have hA := antitoneOn_nat_Ici_of_succ_le (f:=i) fun n hn => (hK n hn).1
  have hB := (hi.sub (hi.comp (tendsto_add_atTop_nat j))).const_mul ((10:ℝ)^(p*j+1))
  rw [sub_self,mul_zero] at hB
  filter_upwards [(tendsto_add_atTop_nat j).eventually T.slot,
    R.grow.eventually (eventually_gt_atTop (-2*a)),hB.eventually (gt_mem_nhds hd),
    eventually_ge_atTop K] with n hn hg he hN
  have hi' : i (n+j) < 0 := by linarith [hn.vb,hn.gap.2.1]
  refine ⟨hA hN (hN.trans (Nat.le_add_right _ _)) (Nat.le_add_right _ _),hi',
    by linarith [hn.au],?_,he⟩
  rw [C_add,pow_succ]
  linarith [mul_lt_mul_of_pos_right (show C r p n < 10*(C r p n+i (n+j)) by
    linarith [hn.au]) (by positivity : (0:ℝ)<10^(p*j))]

theorem Track.no_delay (T : Track H r p a b z i h) (W : World H) (R : Ray r p)
    (hb : b < 0) (hl : 0 < L) (hi : Tendsto i atTop (𝓝 u)) (hh : Tendsto h atTop (𝓝 L))
    {t : ℕ → ℕ} (j : ℕ)
    (he : ∀ᶠ n in atTop, h (n+j)*10^t (n+j) = C r p n + i (n+j)) : j = 0 := by
  by_contra hn
  have hpow := one_lt_pow₀ (by norm_num : (1:ℝ) < 10) (Nat.mul_ne_zero R.period.1.ne' hn)
  have hv := (hh.comp (tendsto_add_atTop_nat j)).eventually_lt
    (hh.const_mul ((10:ℝ)^(p*j))) (by simpa [mul_comm] using lt_mul_of_one_lt_right hl hpow)
  obtain ⟨n,h₁,h₂,h₃,h₄,h₅,h₆⟩ := (he.and (T.slot.and
    (((tendsto_add_atTop_nat j).eventually T.slot).and (hv.and
      (((tendsto_add_atTop_nat j).eventually (hh.eventually (lt_mem_nhds (half_lt_self hl)))).and
        (T.closeTo W R hb hi j (half_pos hl))))))).exists
  obtain ⟨ha,hb,_,hc,hd⟩ := h₆
  have hfix := pin W h₃.gap h₁ hc h₂.gap.2.2.1 (by linarith) (by linarith)
  apply reject W h₃.gap h₂.gap (h₁.trans hfix) _ h₄
  rw [← hfix,C_add]
  linarith [mul_lt_mul_of_neg_right hpow hb]

end Zoom
end Shannon
end
end

/- machine.Freeze -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

variable {i h : ℕ → ℝ} {L : ℝ}

theorem Track.freeze (T : Track H r p a b z i h) (W : World H) (R : Ray r p)
    (h9 : r*(10^p-1)=9) (hb : b < 0) (hl : 0 < L)
    (hi : Tendsto i atTop (𝓝 u)) (hh : Tendsto h atTop (𝓝 L))
    {t : ℕ → ℕ} (he : ∀ᶠ n in atTop, h n*10^t n = C r p n + i n) :
    ∀ᶠ n in atTop, i n = u := by
  let d := L/2 / 10^(p*1+1)
  have hd : 0 < d := by unfold d; positivity
  have e : ∀ᶠ n in atTop, i (n+1) = i n := by
    filter_upwards [T.closeTo W R hb hi 1 hd,T.slot,
      (tendsto_add_atTop_nat 1).eventually T.slot,(tendsto_add_atTop_nat 1).eventually he,
      (tendsto_add_atTop_nat 1).eventually (hh.eventually (lt_mem_nhds (half_lt_self hl)))]
      with n h₀ g₁ g₂ h₁ h₂
    obtain ⟨ha,hi',hy,hh',hc⟩ := h₀
    let y := C r p n+i (n+1)
    let w := y/10^t (n+1)
    have he : w*10^t (n+1) = y := div_mul_cancel₀ _ (by positivity)
    have h₃ : C r p (n+1)+i (n+1) - ↑(9:ℕ)*(10:ℝ)^((p*n:ℕ):ℤ) = y := by
      rw [zpow_natCast,C_add,Nat.mul_one]
      unfold y C
      push_cast
      linear_combination (10:ℝ)^(p*n) * h9
    have hu : y < (10:ℝ)^((p*n:ℕ):ℤ) := by
      rw [zpow_natCast]
      exact (add_lt_of_neg_right _ hi').trans_le (mul_le_of_le_one_left (by positivity) R.le)
    have hw : w < h (n+1) := by
      apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 10^t (n+1))
      rw [he,h₁,← h₃]
      exact sub_lt_self _ (by positivity)
    have hL : d < w := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<10^(p*1+1))).mpr
      apply h₂.trans
      apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 10^t (n+1))
      rw [h₁,mul_right_comm,he,mul_comm y]
      exact hh'
    have hg := W.earlier _ _ g₂.gap ((p*n:ℕ):ℤ) 9 (t (n+1))
      (by rw [h₃]; exact hy) (by rw [h₃]; exact hu) (by rw [h₃]; exact hw)
    rw [h₃] at hg
    obtain ⟨x,gx,hx⟩ := hg
    have hx' : x < 10^(p*1+1)*y :=
      ((lt_add_of_pos_right x gx.2.1).trans_le hx).trans hh'
    have hf := pin W gx he hx' g₁.gap.2.2.1 (add_le_add_right ha _) (by
      unfold y
      rw [add_sub_add_left_eq_sub]
      exact hc.trans hL)
    exact add_left_cancel hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp e
  have he' : ∀ᶠ n in atTop, i n = i N := by
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hN n hn).trans ih
  have hu := tendsto_nhds_unique hi (tendsto_const_nhds.congr' (he'.mono fun _ h => h.symm))
  rw [hu]
  exact he'

end Zoom
end Shannon
end
end

/- switch.Trim -/
section
open Filter Topology
noncomputable section
namespace Shannon.Zoom

variable {r : ℝ} {p : ℕ}

private lemma rayPlus (h9 : r*(10^p-1)=9) (n : ℕ) :
    C r p (n+1) = C r p n + 9*10^(p*n) := by
  have eq : r*10^p = r+9 := by linarith
  rw [C,C,Nat.mul_succ,pow_add,mul_comm ((10:ℝ)^(p*n)),← mul_assoc,eq,add_mul]

private lemma rayRem (h9 : r*(10^p-1)=9) {q m n : ℕ} (h : q ≤ p*m) (hm : m ≤ n) :
    ∃ d : ℕ, C r p n = C r p m + d*10^q := by
  induction n, hm using Nat.le_induction with
  | base => exact ⟨0,by simp⟩
  | succ n hn ih =>
    obtain ⟨d,hd⟩ := ih
    have h' := h.trans (Nat.mul_le_mul_left p hn)
    have he : (10:ℝ)^(p*n-q)*10^q = 10^(p*n) := by rw [← pow_add,Nat.sub_add_cancel h']
    refine ⟨d+9*10^(p*n-q),?_⟩
    rw [rayPlus h9,hd]
    push_cast
    rw [add_mul,mul_assoc (9:ℝ),he,add_assoc]

private lemma firstUpper (R : Ray r p) (h9 : r*(10^p-1)=9) (q : ℕ)
    (he : ∃ m, q ≤ p*m) : C r p (Nat.find he) ≤ 10^q := by
  cases e : Nat.find he with
  | zero => simpa only [C,mul_zero,pow_zero,mul_one] using
      (R.le.trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n:=q)))
  | succ k =>
    have h : p*k < q := lt_of_not_ge (Nat.find_min he (show k < Nat.find he by omega))
    have hl : (10:ℝ)^(p*k+1) ≤ 10^q := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at hl
    rw [rayPlus h9,C]
    linarith [mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 10^(p*k)) R.le]

theorem ExactCut.trim {r a L x y : ℝ} {p n t : ℕ} (S : ExactCut r p n t x y L)
    (R : Ray r p) (h9 : r*(10^p-1)=9) (hx : a ≤ x) (hn : x < 0)
    (hbig : -a < r * (L*10^t + a)) : ∃ m ≤ n, L*10^t = C r p m := by
  obtain ⟨q,c,he,hu⟩ := S.cut
  have hp : 0 < L*10^t+a := pos_of_mul_pos_right
    ((show 0 < -a by linarith).trans hbig) R.pos.le
  have h₀ : 0 < L*10^t+x := by linarith
  by_cases hq : q ≤ p*n
  · have ex : ∃ m : ℕ, q ≤ p*m := ⟨n,hq⟩
    let m := Nat.find ex
    have hm : m ≤ n := Nat.find_min' ex hq
    have h : q ≤ p*m := Nat.find_spec ex
    obtain ⟨d,hd⟩ := rayRem h9 h hm
    have h₁ : C r p m ≤ 10^q := firstUpper R h9 q ex
    have h₂ : -a < C r p m := by
      apply hbig.trans_le
      exact mul_le_mul_of_nonneg_left
        ((show L*10^t+a ≤ 10^q by linarith).trans (pow_le_pow_right₀ (by norm_num) h))
        R.pos.le
    have hc : c = d := by
      rcases lt_trichotomy c d with hlt | hcd | hlt
      · have h' : (c:ℝ)+1 ≤ d := by exact_mod_cast hlt
        linarith [mul_le_mul_of_nonneg_right h' (show (0:ℝ) ≤ 10^q by positivity)]
      · exact hcd
      · have h' : (d:ℝ)+1 ≤ c := by exact_mod_cast hlt
        linarith [mul_le_mul_of_nonneg_right h' (show (0:ℝ) ≤ 10^q by positivity)]
    exact ⟨m,hm,by rw [he,hd,hc,add_sub_cancel_right]⟩
  · have h : C r p n ≤ 10^q := by
      exact (mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 10^(p*n)) R.le).trans
        (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hq))
    have hc : c=0 := by
      by_contra! bad
      have h' : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
      linarith [mul_le_mul_of_nonneg_right h' (show (0:ℝ) ≤ 10^q by positivity)]
    exact ⟨n,le_rfl,by simpa only [hc,Nat.cast_zero,zero_mul,sub_zero] using he⟩

end Shannon.Zoom
end
end

/- machine.Rigid -/
section
open Filter Topology
noncomputable section
namespace Shannon

namespace Zoom

variable {H : Set ℝ} {r a b u v z : ℝ} {p : ℕ}

variable {i h : ℕ → ℝ} {L : ℝ}

theorem Track.exact (T : Track H r p a b z i h) (W : World H) (R : Ray r p)
    (h9 : r*(10^p-1)=9) (hb : b<0) (hl : 0 < L)
    (hi : Tendsto i atTop (𝓝 u)) (hh : Tendsto h atTop (𝓝 L)) :
    ∃ k : ℤ, L = r*10^k ∧ ∀ᶠ n in atTop,
      Gap H (C r p n + u) ((C r p n + u) * 10^k / 10^(p*n)) := by
  obtain ⟨t,k,ht,he⟩ := T.clock W R (R.minimal h9) hb hl hi hh
  have hg := (((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 10 by norm_num)).comp
    ht).const_mul_atTop hl).const_mul_atTop R.pos
  obtain ⟨N,hN,hs,hg⟩ := (he.and (T.slot.and
    (hg.eventually (eventually_gt_atTop (-a-r*a))))).exists
  obtain ⟨m,hm,hm'⟩ := hN.2.trim R h9 hs.au
    (by linarith [hs.vb,hs.gap.2.1]) (by dsimp at hg; linarith)
  let j := N-m
  have hj : N = m+j := by unfold j; omega
  have hv : ∀ᶠ n in atTop, L*10^t (n+j) = C r p n := by
    filter_upwards [(tendsto_add_atTop_nat j).eventually he] with n hn
    have heq : t (n+j)+p*m=t N+p*n := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [hn.1,hN.1,hj]
      push_cast
      ring
    apply mul_right_cancel₀ (by positivity : (10:ℝ)^(p*m) ≠ 0)
    rw [mul_assoc,← pow_add,heq,pow_add,← mul_assoc,hm',C,C]
    ring
  have hw : ∀ᶠ n in atTop, h (n+j)*10^t (n+j) = C r p n+i (n+j) := by
    filter_upwards [hv,(tendsto_add_atTop_nat j).eventually he] with n hn he'
    rw [he'.2.ratio,add_mul,hn,div_mul_cancel₀ _ (by positivity)]
  have hj' := T.no_delay W R hb hl hi hh j hw
  simp only [hj',Nat.add_zero] at hv hw
  have hi' := T.freeze W R h9 hb hl hi hh hw
  have hs (n : ℕ) (h : (t n:ℤ) = (p:ℤ)*n+k) :
      (10:ℝ)^t n * 10^(-k) = 10^(p*n) := by
    rw [← zpow_natCast,← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),h,add_neg_cancel_right,
      ← Nat.cast_mul,zpow_natCast]
  refine ⟨-k,?_,?_⟩
  · obtain ⟨n,hn,he⟩ := (hv.and he).exists
    apply mul_right_cancel₀ (by positivity : (10:ℝ)^(p*n) ≠ 0)
    unfold C at hn
    rw [mul_right_comm r,← hn,mul_assoc,hs _ he.1]
  · filter_upwards [T.slot,hw,hi',he] with n gn hn hn' he'
    rw [← hn']
    have eq : h n = (C r p n+i n)*10^(-k)/10^(p*n) := by
      rw [eq_div_iff (by positivity),← hn,mul_assoc,hs n he'.1]
    rw [← eq]
    exact gn.gap

end Zoom
end Shannon
end
end

/- switch.FinalZoom -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {H : Set ℝ} {r : ℝ} {p : ℕ}

namespace Zoom

theorem exactFor (W : World H) (R : Ray r p) (h9 : r*(10^p-1)=9) :
    ExactFor H r p := by
  intro a b z u L i h T hb hl hi hh
  exact T.exact W R h9 hb hl hi hh

theorem exact_pair (W : World H) (R : Ray r p) (h9 : r*(10^p-1)=9)
    (hf : FromL H r) : ∃ (b : ℝ) (k : ℤ), 0 < b ∧ ∀ᶠ n in atTop,
      Gap H (C r p n - b) ((C r p n - b)*10^k / 10^(p*n)) ∧
      FromL H (C r p n - b) ∧ FromL H (C r p n - b + r*10^k) :=
  ExactFor.pair (exactFor W R h9) W R hf

end Zoom

theorem World.noLeftOne (W : World H)
    (sparse : ∀ x∈H, 0 < x → ¬Irrational x → ¬TermD x → FromL H x →
      ∃ a p : ℕ, 0 < p ∧ Int.fract (x*10^a)*(10^p-1)=9)
    (nocarry : ∀ x w, Gap H x w → ¬Irrational x → ¬TermD x →
      ∀ᶠ n : ℕ in atTop, Int.fract (x*10^n) + Int.fract (w*10^n) ≤ 1) :
    ¬ FromL H 1 :=
  LeftOne.exclude W (Zoom.exactFor W LeftOne.one (by norm_num)) sparse nocarry

end Shannon
end
end

/- switch.Rays -/
section
open Filter Topology
noncomputable section
namespace Shannon.Ray

def word (x : ℝ) (j : ℕ) := ⌊x*10^j⌋₊

def Normal (x : ℝ) := 1 ≤ x ∧ x < 10

def On (D : Set ℝ) (m : ℕ) := ∃ x ∈ D, ∃ j, m = word x j

structure Good (D : Set ℝ) : Prop where
  fin : D.Finite
  norm : ∀ x∈D, Normal x
  nt : ∀ x∈D, ¬TermD x
  rat : ∀ x∈D, ∃ p : ℕ, 0 < p ∧ ∃ b : ℕ, x*(10^p-1)=b
  closed : ∀ n m, On D n → 0 < m → Block m n → On D m

variable {D : Set ℝ} {x y : ℝ} {j k : ℕ}

theorem Normal.pos (hx : Normal x) : 0 < x := zero_lt_one.trans_le hx.1

theorem Normal.low (hx : Normal x) (j : ℕ) : 10^j ≤ word x j := by
  apply Nat.le_floor
  push_cast
  exact le_mul_of_one_le_left (by positivity) hx.1

theorem Normal.high (hx : Normal x) (j : ℕ) : word x j < 10^(j+1) := by
  have := hx.pos
  rw [word,Nat.floor_lt (by positivity)]
  push_cast
  rw [pow_succ,mul_comm _ (10:ℝ)]
  exact mul_lt_mul_of_pos_right hx.2 (by positivity)

theorem Normal.log (hx : Normal x) (j : ℕ) : Nat.log 10 (word x j) = j :=
  Nat.log_eq_of_pow_le_of_lt_pow (hx.low j) (hx.high j)

theorem Normal.inc (hx : Normal x) : StrictMono (word x) := by
  intro a b h
  exact (hx.high a).trans_le ((Nat.pow_le_pow_right (by decide) h).trans (hx.low b))

theorem trunc (x : ℝ) (j r : ℕ) : word x (j+r) / 10^r = word x j := by
  unfold word
  rw [← Nat.floor_div_natCast]
  push_cast
  rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]

theorem truncate (x : ℝ) (h : k ≤ j) : word x j / 10^k = word x (j-k) := by
  simpa only [Nat.sub_add_cancel h] using trunc x (j-k) k

theorem blockTrunc {m n : ℕ} (h : Block m n) (r : ℕ) :
    Block (m / 10^r) (n / 10^r) := by
  obtain ⟨t,v,rfl⟩ := h
  by_cases hv : r ≤ v
  · refine ⟨t,v-r,?_⟩
    have h₁ := Nat.mod_mul_right_div_self (n / 10^t) (10^r) (10^(v-r))
    rw [← pow_add,Nat.add_sub_of_le hv] at h₁
    rw [h₁,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm]
  · have ht := (Nat.mod_lt (n / 10^t) (show 0<10^v by positivity)).trans_le
      (Nat.pow_le_pow_right (by decide : 0<10) (le_of_not_ge hv))
    exact ⟨0,0,by rw [Nat.div_eq_of_lt ht,pow_zero,Nat.mod_one]⟩

theorem blockPrefix {m n : ℕ} (h : Block m n) (r : ℕ) :
    Block (m / 10^r) n := by
  obtain ⟨t,v,he⟩ := blockTrunc h r
  refine ⟨r+t,v,?_⟩
  rw [he,Nat.div_div_eq_div_mul,pow_add]

theorem vanish {J : ℕ → ℕ} (hj : Tendsto J atTop atTop) :
    Tendsto (fun i => 1 / (10:ℝ)^J i) atTop (𝓝 0) :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).comp hj).const_div_atTop 1

theorem wordLimit (hx : 0 < x) :
    Tendsto (fun j => (word x j:ℝ)/10^j) atTop (𝓝 x) := by
  have h : Tendsto (fun i => x - 1 / (10:ℝ)^i) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (vanish (J := id) tendsto_id)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  · intro i
    rw [sub_le_iff_le_add, ← add_div,le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  · intro i
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)

theorem apart (D : Set ℝ) (hf : D.Finite) (hp : ∀ x∈D, 0 < x) :
    ∀ᶠ j in atTop, ∀ x∈D, ∀ y∈D, word x j = word y j → x=y := by
  apply hf.eventually_all.mpr
  intro x hx
  apply hf.eventually_all.mpr
  intro y hy
  rcases lt_trichotomy x y with h | h | h
  · filter_upwards [(wordLimit (hp x hx)).eventually_lt (wordLimit (hp y hy)) h]
      with j hj he
    exact (hj.ne (by rw [he])).elim
  · exact Eventually.of_forall fun _ _ => h
  · filter_upwards [(wordLimit (hp y hy)).eventually_lt (wordLimit (hp x hx)) h]
      with j hj he
    exact (hj.ne (by rw [he])).elim

theorem Good.separate (d : Good D) :
    ∀ᶠ j in atTop, ∀ x∈D, ∀ y∈D, ∀ k, word x j = word y k → x=y ∧ j=k := by
  filter_upwards [apart D d.fin (fun x hx => (d.norm x hx).pos)] with j hj x hx y hy k he
  obtain rfl : j=k := by rw [← (d.norm x hx).log j,he,(d.norm y hy).log]
  exact ⟨hj x hx y hy he,rfl⟩

theorem blockForm (hx : Normal x) {m : ℕ} (hm : 0 < m) (h : Block m (word x j)) :
    ∃ (d c l : ℕ), 0 < x*10^d - (c:ℝ)*10^l ∧ x*10^d - (c:ℝ)*10^l < 10^l ∧
      Normal (x*10^d - (c:ℝ)*10^l) ∧ m = word (x*10^d - (c:ℝ)*10^l) (Nat.log 10 m) := by
  obtain ⟨t,r,he⟩ := h
  let k := Nat.log 10 m
  have hm₁ : 10^k ≤ m := Nat.pow_log_le_self 10 hm.ne'
  have hm₂ : m < 10^(k+1) := Nat.lt_pow_succ_log_self (by decide) m
  have hv : m ≤ word x j / 10^t := by rw [he]; exact Nat.mod_le _ _
  have hkt : k+t ≤ j := by
    have h₁ : 10^(k+t) ≤ word x j := by
      rw [pow_add]; exact (Nat.le_div_iff_mul_le (by positivity)).mp (hm₁.trans hv)
    by_contra! ht
    exact (hx.high j).not_ge ((Nat.pow_le_pow_right (by decide) ht).trans h₁)
  have hkr : k < r := by
    have hr : m < 10^r := by rw [he]; exact Nat.mod_lt _ (by positivity)
    by_contra! hk
    exact hr.not_ge ((Nat.pow_le_pow_right (by decide) hk).trans hm₁)
  let d := j-t-k
  let c := word x (j-t) / 10^r
  let l := r-k
  let y := x*10^d - (c:ℝ)*10^l
  rw [truncate x (show t≤j by omega)] at he
  have h' : word x (j-t) = c*10^r + m := by
    rw [he,Nat.mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have hy : y*10^k = x*10^(j-t) - (c:ℝ)*10^r := by
    unfold y
    rw [sub_mul,mul_assoc,mul_assoc (c:ℝ),← pow_add,← pow_add,
      show d+k=j-t by unfold d;omega,show l+k=r by unfold l;omega]
  have h₁ : (m:ℝ) ≤ y*10^k := by
    have hh : (word x (j-t):ℝ) ≤ x*10^(j-t) := Nat.floor_le (by have := hx.pos; positivity)
    rw [h'] at hh
    push_cast at hh
    rw [hy]
    linarith
  have h₂ : y*10^k < (m:ℝ)+1 := by
    have hh : x*10^(j-t) < (word x (j-t):ℝ)+1 := Nat.lt_floor_add_one _
    rw [h'] at hh
    push_cast at hh
    rw [hy]
    linarith
  have lo : 1 ≤ y := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<10^k)
    rw [one_mul]
    exact le_trans (by exact_mod_cast hm₁) h₁
  have hi : y < 10 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ)≤10^k)
    rw [mul_comm (10:ℝ), ← pow_succ]
    exact h₂.trans_le (by exact_mod_cast hm₂)
  exact ⟨d,c,l,zero_lt_one.trans_le lo,hi.trans_le (le_self_pow₀ (by norm_num)
      (show l≠0 by unfold l; omega)),⟨lo,hi⟩,
    ((Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h₁)).mpr ⟨h₁,h₂⟩).symm⟩

end Shannon.Ray
end
end

/- switch.Schedule -/
section
open Filter Topology
noncomputable section
namespace Shannon.Ray
variable {D : Set ℝ} {S A : ℕ → ℕ}

theorem before (g : Greedy S A) {x : ℝ} (hx : Normal x) {a b i j : ℕ}
    (h : a < b) (hj : 2 ≤ j) (hi : A i = word x a) (he : A j = word x b) : i < j := by
  have ht := blockPrefix (g.mem j hj) (b-a)
  rw [he,truncate x (by omega),show b-(b-a) = a by omega] at ht
  obtain ⟨k,hk,ek⟩ := g.small j hj _ (show 0 < word x a by rw [← hi]; exact g.pos i)
    ht ((hx.inc h).trans_eq he.symm)
  exact (g.inj (hi.trans ek.symm)).trans_lt hk

variable {f : D → D} {b i k : D → ℕ} {j : ℕ}

structure Ready (S A : ℕ → ℕ) (j : ℕ) (f : D → D) (b : D → ℕ) : Prop where
  late : ∀ n, 10^j ≤ S n → 2 ≤ n
  sep : ∀ x y : D, ∀ t, word (f x) (b x) = word (f y) t → x=y
  next : ∀ x y : D, word (f x) (b x+1) = word (f y) (b y+1) → x=y
  cover : ∀ (x : D) (n t : ℕ), S n < 10^(j+2) → b x ≤ t →
    A n = word (f x) t → 2 ≤ n ∧ On D (S n)
  fit : ∀ x : D, Block (word (f x) (b x+1)) (word x (j+1))

structure Visit (S A : ℕ → ℕ) (j : ℕ) (f : D → D) (b i k : D → ℕ) : Prop where
  old : ∀ x, S (i x) = word x j
  pick : ∀ x, A (i x) = word (f x) (b x)
  new : ∀ x, S (k x) = word x (j+1)

variable (g : Greedy S A) (d : Good D) (r : Ready S A j f b) (v : Visit S A j f b i k)
include g d v

theorem visitLt (x y : D) : i x < k y := by
  apply g.linkMono.lt_iff_lt.mp
  rw [v.old,v.new]
  exact (d.norm _ x.property).high j |>.trans_le ((d.norm _ y.property).low (j+1))

omit d in
theorem transferLt {x y : D} (h : i x < i y) : k x < k y := by
  have e (z : D) : S (k z) / 10^1 = S (i z) := by rw [v.new,v.old,trunc]
  by_contra! bad
  have h' := Nat.div_le_div_right (c := 10^1) (g.linkMono.monotone bad)
  rw [e,e] at h'
  exact (g.linkMono h).not_ge h'

include r

theorem classify {n t : ℕ} (x : D) (hn : S n < 10^(j+2)) (ht : b x ≤ t)
    (e : A n = word (f x) t) :
    (n = i x ∧ t = b x) ∨ ∃ y, n = k y := by
  obtain ⟨hn',z,hz,l,hz'⟩ := r.cover x n t hn ht e
  have lt : i x ≤ n := by
    rcases ht.eq_or_lt with he|hl
    · exact (g.inj ((v.pick x).trans (he.symm ▸ e.symm))).le
    · exact (before g (d.norm _ (f x).property) hl hn' (v.pick x) e).le
  have hl : j ≤ l := by
    have hv := g.linkMono.monotone lt
    rw [v.old,hz'] at hv
    by_contra! h
    exact (d.norm _ hz).high l |>.not_ge <|
      (Nat.pow_le_pow_right (by decide) h).trans (((d.norm _ x.property).low j).trans hv)
  have hu : l < j+2 := by
    rw [hz'] at hn
    by_contra! h
    exact hn.not_ge ((Nat.pow_le_pow_right (by decide) h).trans ((d.norm _ hz).low l))
  let y : D := ⟨z,hz⟩
  rcases hl.eq_or_lt with eq | lt'
  · rw [← eq] at hz'
    have en := g.linkMono.injective (hz'.trans (v.old y).symm)
    have h : word (f y) (b y) = word (f x) t := by rw [← v.pick,← en,e]
    have eq' := r.sep y x t h
    rw [eq'] at en h
    exact Or.inl ⟨en, ((d.norm _ (f x).property).inc.injective h).symm⟩
  · rw [show l=j+1 by omega] at hz'
    exact Or.inr ⟨y,g.linkMono.injective (hz'.trans (v.new y).symm)⟩

theorem reschedule (sur : Function.Surjective f) :
    ∀ x, A (k x) = word (f x) (b x+1) := by
  suffices h : ∀ n, ∀ x, k x = n → A (k x) = word (f x) (b x+1) from fun x => h _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x eq
    subst n
    have lk : 2 ≤ k x := r.late _ (by rw [v.new]; exact
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)).trans ((d.norm _ x.property).low _))
    have up : S (k x) < 10^(j+2) := by rw [v.new]; exact (d.norm _ x.property).high _
    have norm (z : D) := d.norm _ z.property
    have le : A (k x) ≤ word (f x) (b x+1) := by
      by_contra! lt
      obtain ⟨m,hm,em⟩ := g.small _ lk _ ((g.pos (i x)).trans_le
        (by rw [v.pick]; exact (norm (f x)).inc.monotone (Nat.le_succ _)))
        (by rw [v.new]; exact r.fit x) lt
      rcases classify g d r v x ((g.linkMono hm).trans up) (Nat.le_succ _) em with e|⟨y,ey⟩
      · omega
      · have eyx := r.next x y (em.symm.trans (ey.symm ▸ ih m hm y ey.symm))
        rw [ey,eyx] at hm
        exact (lt_irrefl _ hm)
    by_contra ne
    have lt := lt_of_le_of_ne le ne
    obtain ⟨z,hz,a,ez⟩ := d.closed _ _ ⟨_,x.property,_,v.new x⟩ (g.pos _) (g.mem _ lk)
    obtain ⟨y,hy⟩ := sur ⟨z,hz⟩
    have e : A (k x) = word (f y) a := by rw [hy]; exact ez
    have ly : 2 ≤ i y := r.late _ (by rw [v.old]; exact (norm y).low _)
    have gt : b y < a := by
      have hp := visitLt g d v y x
      rcases lt_trichotomy (b y) a with h | h | h
      · exact h
      · rw [← h] at e
        exact (hp.ne (g.inj ((v.pick y).trans e.symm))).elim
      · exact (hp.not_ge (before g (norm (f y)) h ly e (v.pick y)).le).elim
    let u := a-1
    have eu : a = u+1 := by unfold u; omega
    rw [eu] at e
    have hblock := blockTrunc (g.mem _ lk) 1
    rw [v.new,e,trunc,trunc,← v.old] at hblock
    have hp : word (f y) u ≤ A (i x) := by
      have h' := Nat.div_le_div_right (c := 10^1) lt.le
      rw [e,trunc,trunc,← v.pick] at h'
      exact h'
    have huse : ∃ m ≤ i x, A m = word (f y) u := by
      rcases hp.eq_or_lt with he | hl
      · exact ⟨_,le_rfl,he.symm⟩
      · have hi : 2 ≤ i x := r.late _ (by rw [v.old]; exact (norm x).low _)
        obtain ⟨m,hm,em⟩ := g.small _ hi _ (lt_of_lt_of_le (by positivity)
          ((norm (f y)).low _)) hblock hl
        exact ⟨_,hm.le,em⟩
    obtain ⟨m,hm,em⟩ := huse
    rcases classify g d r v y ((g.linkMono (hm.trans_lt (visitLt g d v x x))).trans up)
        (by omega) em with ⟨ey,et⟩ | ⟨z',ez'⟩
    · rw [ey] at hm
      rw [et] at e
      rcases hm.eq_or_lt with he | hl
      · have hyx : y=x := r.sep y x _ (by rw [← v.pick,← v.pick,he])
        exact ne (hyx ▸ e)
      · have h' := transferLt g v hl
        exact h'.ne (g.inj ((ih _ h' y rfl).trans e.symm))
    · rw [ez'] at hm
      exact (visitLt g d v x z').not_ge hm

end Shannon.Ray
end
end

/- switch.Flow -/
section
open Filter Topology
noncomputable section
namespace Shannon
open Ray

variable {S A : ℕ → ℕ} {D : Set ℝ} {x : ℝ}

private theorem flowBounds (hx : Normal x) {j r s : ℕ} (he : s / 10^r = word x j) :
    (word x j:ℝ) / 10^j ≤ (s:ℝ) / 10^(j+r) ∧
    (s:ℝ) / 10^(j+r) < x + 1/10^j := by
  have h : 0 < (10:ℝ)^j := by positivity
  rw [pow_add, mul_comm ((10:ℝ)^j),← div_div]
  constructor
  · apply div_le_div_of_nonneg_right _ h.le
    rw [le_div_iff₀ (by positivity)]
    rw [← he]
    exact_mod_cast Nat.div_mul_le_self s (10^r)
  · have h₁ : (s:ℝ) / 10^r < (word x j:ℝ)+1 := by
      rw [div_lt_iff₀ (by positivity),mul_comm, ← he]
      exact_mod_cast Nat.lt_mul_div_succ s (show 0<10^r by positivity)
    have h₂ : (word x j:ℝ) ≤ x*10^j := Nat.floor_le (by have := hx.pos; positivity)
    rw [div_lt_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne']
    exact h₁.trans_le (by linarith)

namespace Greedy

variable (g : Greedy S A)
include g

theorem follows (d : Good D) (r : ℕ) :
    ∀ᶠ n in atTop, ∀ x∈D, Large S A (10^r) n →
      ∀ j, S n / 10^r = word x j → S n = word x (j+r) := by
  suffices h : ∀ᶠ n in atTop, ∀ x∈D, 10*A n ≤ S n → Large S A (10^r) n →
      ∀ j, S n / 10^r = word x j → S n = word x (j+r) by
    filter_upwards [g.bound,h] with n hn hh x hx
    exact hh x hx hn
  apply d.fin.eventually_all.mpr
  intro x hx
  by_contra bad
  obtain ⟨n,hn,hs⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  push Not at hs
  have hh := d.norm x hx
  choose j he hne using fun i => (hs i).2.2
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hn.tendsto_atTop.eventually (eventually_ge_atTop (10^k*10^r))]
      with i hi
    have le := (Nat.le_div_iff_mul_le (show 0<10^r by positivity)).mpr
      (hi.trans (g.linkIndex (n i)))
    rw [he i] at le
    by_contra! lt
    exact (hh.high _).not_ge ((Nat.pow_le_pow_right (by decide) lt).trans le)
  let J := fun i => j i + r
  have hJ : Tendsto J atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hj
  have hsl : Tendsto (fun i => scaled S (J i) (n i)) atTop (𝓝 x) := by
    have lim : Tendsto (fun i => x + 1 / (10:ℝ)^j i) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (vanish hj)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le ((wordLimit hh.pos).comp hj) lim
    · exact fun i => (flowBounds hh (he i)).1
    · exact fun i => (flowBounds hh (he i)).2.le
  have lim : ∀ i, scaled A (J i) (n i) ∈ Set.Icc (x/(2*(10:ℝ)^r)) 11 := by
    intro i
    have hs' := (hs i).1
    have hv : S (n i) < A (n i)*10^r := by rw [mul_comm]; exact (hs i).2.1
    have he' := flowBounds hh (he i)
    have hp : 1 ≤ scaled S (J i) (n i) := by
      apply le_trans _ he'.1
      rw [le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast hh.low (j i)
    constructor
    · have lower : x < scaled S (J i) (n i) + 1/10^j i := by
        apply lt_of_lt_of_le _ (add_le_add_left he'.1 _)
        rw [← add_div,lt_div_iff₀ (by positivity)]
        exact Nat.lt_floor_add_one _
      have one : (1:ℝ)/10^j i ≤ 1 := (div_le_one (by positivity)).2
        (one_le_pow₀ (by norm_num))
      have hx' : x ≤ 2 * scaled S (J i) (n i) := by linarith
      have ha : scaled S (J i) (n i) < scaled A (J i) (n i) * 10^r := by
        unfold scaled
        rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right (by positivity)]
        exact_mod_cast hv
      rw [div_le_iff₀ (by positivity)]
      linarith
    · have up : scaled A (J i) (n i) ≤ (S (n i):ℝ)/10^(j i+r) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show A (n i) ≤ S (n i) by omega))
          (by positivity)
      have one : (1:ℝ)/10^j i ≤ 1 := (div_le_one (by positivity)).2
        (one_le_pow₀ (by norm_num))
      exact up.trans (he'.2.le.trans (by linarith [hh.2]))
  obtain ⟨w,hw,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq lim
  have hw' : 0<w := lt_of_lt_of_le (by have := hh.pos; positivity) hw.1
  obtain ⟨p,hp,b,hb⟩ := d.rat x hx
  have t := hφ.tendsto_atTop
  have done := g.exactStart (n := n ∘ φ) (j := J ∘ φ) (hJ.comp t)
    (hn.tendsto_atTop.comp t) (hsl.comp t) ha hh.pos hw' (d.nt x hx)
    ⟨0,p,hp,b,by simpa using hb⟩
  obtain ⟨i,hi⟩ := done.exists
  exact hne _ hi

theorem noEntry (d : Good D) (r : ℕ) :
    ∀ᶠ n in atTop, Large S A (10^r) n → On D (A n) → On D (S n) := by
  let P := fun n => Large S A (10^r) n ∧ ¬On D (S n)
  have hf : ∀ᶠ n in atTop, P n → ∃ k, n<k ∧ P k ∧ S k / 10^r = A n := by
    apply eventualLinks (R := fun n k => S k / 10^r = A n)
    filter_upwards [g.linkBack r,g.follows d r,
      eventually_ge_atTop ((S 2+1)*10^r)] with n h1 h2 hn h
    obtain ⟨⟨j,lt,hj,he⟩,hu⟩ := h1 h.1
    refine ⟨⟨j,lt,⟨hj,?_⟩,he⟩,fun m hm h' => hu m hm h'.1⟩
    intro h3
    have h4 : S 2+1 ≤ A j := by
      rw [← he, Nat.le_div_iff_mul_le (by positivity)]
      exact hn.trans (g.linkIndex n)
    have h5 : 2 ≤ j := by
      by_contra! lt
      have := g.linkMono.monotone (show j+1 ≤ 2 from lt)
      rw [g.succ] at this
      omega
    obtain ⟨x,hx,a,ea⟩ := d.closed _ _ h3 (g.pos _) (g.mem j h5)
    exact h.2 ⟨x,hx,_,h2 _ hx h.1 a (he.trans ea)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (g.follows d r)
  filter_upwards [hf,eventually_ge_atTop N] with n hn he h a
  by_contra b
  obtain ⟨k,hk,hk',eq⟩ := hn ⟨h,b⟩
  obtain ⟨x,hx,j,hj⟩ := a
  exact hk'.2 ⟨x,hx,_,hN k (he.trans hk.le) x hx hk'.1 j (eq.trans hj)⟩

end Greedy
end Shannon
end
end

/- switch.Advance -/
section
open Filter Topology
noncomputable section
namespace Shannon.Ray

variable {D : Set ℝ} {S A : ℕ → ℕ} {f : D → D} {t : D → ℕ}

def Match (S A : ℕ → ℕ) (f : D → D) (t : D → ℕ) (j : ℕ) :=
  ∀ x : D, ∃ n, S n = word x j ∧ A n = word (f x) (j-t x)

def Fits (f : D → D) (t : D → ℕ) :=
  ∀ x : D, ∀ j, t x ≤ j → Block (word (f x) (j-t x)) (word x j)

private theorem lagTop (t : ℕ) : Tendsto (fun j => j-t) atTop atTop :=
  tendsto_atTop.mpr fun m => (eventually_ge_atTop (m+t)).mono fun _ h => by omega

private theorem threshold (g : Greedy S A) (b : ℕ) {P : ℕ → Prop}
    (hp : ∀ᶠ n in atTop, P n) : ∀ᶠ j in atTop, ∀ n, 10^(j-b) ≤ A n ∨ 10^(j-b) ≤ S n → P n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  filter_upwards [(lagTop b).eventually (eventually_ge_atTop (S N))] with j hj n hn
  have lt : S N < 10^(j-b) := (hj.trans_lt Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left (by decide) _)
  apply hN
  by_contra! h
  have := g.linkMono.monotone (show n+1 ≤ N from h)
  rw [g.succ] at this
  omega

private theorem large (d : Good D) (x : D) {n j l b v : ℕ}
    (hs : S n < 10^(j+v)) (hb : b ≤ j) (hl : j-b ≤ l) (he : A n = word x l) :
    Large S A (10^(b+v)) n := by
  unfold Large
  rw [he]
  apply hs.trans_le
  have h : 10^(j-b) ≤ word x l := (Nat.pow_le_pow_right (by decide) hl).trans
    ((d.norm _ x.property).low l)
  rw [show j+v=b+v+(j-b) by omega,pow_add]
  exact Nat.mul_le_mul_left _ h

theorem prepare (g : Greedy S A) (d : Good D) (hinj : Function.Injective f) (fit : Fits f t) :
    ∀ᶠ j in atTop, Ready S A j f (fun x => j-t x) := by
  let := d.fin.to_subtype
  have hsep : ∀ᶠ j in atTop, ∀ x : D, ∀ l ≥ j-t x,
      ∀ y : D, ∀ u, word (f x) l = word (f y) u → x=y := by
    apply eventually_all.mpr
    intro x
    obtain ⟨N,hN⟩ := eventually_atTop.mp d.separate
    filter_upwards [(lagTop (t x)).eventually (eventually_ge_atTop N)]
      with j hj l hl y u he
    exact hinj (Subtype.ext (hN l (hj.trans hl) _ (f x).property _ (f y).property u he).1)
  have hcov : ∀ᶠ j in atTop, ∀ x : D, ∀ n l,
      S n < 10^(j+2) → j-t x ≤ l → A n = word (f x) l → 2 ≤ n ∧ On D (S n) := by
    apply eventually_all.mpr
    intro x
    have hh := threshold g (t x) ((eventually_ge_atTop 2).and (g.noEntry d (t x+2)))
    filter_upwards [hh,eventually_ge_atTop (t x)] with j hj hb n l hs hl he
    obtain ⟨h1,h2⟩ := hj n (Or.inl (by
      rw [he]
      exact (Nat.pow_le_pow_right (by decide) hl).trans ((d.norm _ (f x).property).low l)))
    exact ⟨h1,h2 (large d _ hs hb hl he) ⟨_,(f x).property,l,he⟩⟩
  have ht : ∀ᶠ j in atTop, ∀ x : D, t x ≤ j :=
    eventually_all.mpr fun x => eventually_ge_atTop _
  filter_upwards [hsep,hcov,ht,threshold g 0 (eventually_ge_atTop 2)] with j s c h a
  refine ⟨fun n hn => a n (Or.inr hn),fun x => s x _ le_rfl,
    fun x y => s x _ (Nat.le_succ _) y _,c,?_⟩
  intro x
  rw [show j-t x+1=j+1-t x by have := h x; omega]
  exact fit x _ ((h x).trans (Nat.le_succ _))

theorem produce (g : Greedy S A) (d : Good D) (f : D → D) (t : D → ℕ) :
    ∀ᶠ j in atTop, ∀ x : D, ∀ n, S n = word x j → A n = word (f x) (j-t x) →
      ∃ k, S k = word (f x) (j+1) := by
  let := d.fin.to_subtype
  apply eventually_all.mpr
  intro x
  obtain ⟨N,hN⟩ := eventually_atTop.mp (g.follows d (t x+1))
  have h := threshold g 0 ((eventually_ge_atTop N).and (g.links.fwd (t x+1) (by omega)))
  filter_upwards [h,eventually_ge_atTop (t x)] with j hj hb n hn he
  have hh := d.norm _ x.property
  obtain ⟨hn',hn''⟩ := hj n (Or.inr (by rw [hn]; exact hh.low j))
  have hs : S n < 10^(j+1) := hn.trans_lt (hh.high j)
  obtain ⟨k,hk,hk',ek⟩ := hn'' (large d (f x) hs hb le_rfl he)
  have out := hN k (hn'.trans hk.le) _ (f x).property hk' _ (ek.trans he)
  rw [show j-t x+(t x+1)=j+1 by omega] at out
  exact ⟨k,out⟩

theorem advance (g : Greedy S A) (d : Good D) (h : Function.Bijective f) (fit : Fits f t) :
    ∀ᶠ j in atTop, Match S A f t j → Match S A f t (j+1) := by
  let := d.fin.to_subtype
  have ht : ∀ᶠ j in atTop, ∀ x : D, t x ≤ j :=
    eventually_all.mpr fun x => eventually_ge_atTop _
  filter_upwards [prepare g d h.1 fit,produce g d f t,ht] with j r p hj m
  unfold Match at m
  choose i hi ha using m
  have new : ∀ x : D, ∃ k, S k = word x (j+1) := by
    intro x
    obtain ⟨y,rfl⟩ := h.2 x
    exact p y _ (hi y) (ha y)
  choose k hk using new
  have v : Visit S A j f (fun x => j-t x) i k := ⟨hi,ha,hk⟩
  intro x
  refine ⟨k x,hk x,?_⟩
  rw [show j+1-t x=j-t x+1 by have := hj x; omega]
  exact reschedule g d r v h.2 x

theorem permanent (g : Greedy S A) (d : Good D) (h : Function.Bijective f)
    {J : ℕ → ℕ} (hj : Tendsto J atTop atTop)
    (hi : ∀ᶠ i in atTop, Match S A f t (J i)) : ∀ᶠ j in atTop, Match S A f t j := by
  have fit : Fits f t := by
    intro x j hle
    have ht : ∀ᶠ j in atTop, ∀ n, 10^j ≤ S n → 2 ≤ n :=
      (threshold g 0 (eventually_ge_atTop 2)).mono fun _ hh n hn => hh n (Or.inr hn)
    obtain ⟨i,m,hl,hn⟩ := (hi.and (hj.eventually ((eventually_ge_atTop j).and ht))).exists
    obtain ⟨n,he,ha⟩ := m x
    have h₀ := hn n (by rw [he]; exact (d.norm _ x.property).low _)
    have hc := blockTrunc (g.mem n h₀) (J i-j)
    rw [ha,he,truncate _ (by omega),truncate _ (by omega),
      show J i-t x-(J i-j)=j-t x by omega,show J i-(J i-j)=j by omega] at hc
    exact hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (advance g d h fit)
  obtain ⟨i,m,he⟩ := (hi.and (hj.eventually (eventually_ge_atTop N))).exists
  filter_upwards [eventually_ge_atTop (J i)] with j hj'
  induction j, hj' using Nat.le_induction with
  | base => exact m
  | succ j h' ih => exact hN j (he.trans h') ih

end Shannon.Ray
end
end

/- switch.All -/
section
open Filter Topology
noncomputable section
namespace Shannon
namespace Ray

variable {H D : Set ℝ} {S A J : ℕ → ℕ} {x w : ℝ} {p : ℕ}

def groupSet (H : Set ℝ) (p : ℕ) := {x : ℝ |
  x ∈ H ∧ Normal x ∧ ¬TermD x ∧ ∃ a : ℕ, x * (10^p-1) = a}

private lemma ntShift (hx : ¬TermD x) (d c l : ℕ) :
    ¬TermD (x*10^d-(c:ℝ)*10^l) := by
  rintro ⟨a,k,he⟩
  let u := (-k).toNat
  let v := k.toNat
  have h : (x*10^d-(c:ℝ)*10^l) * 10^u = (a:ℝ)*10^v := by
    rw [he,mul_assoc,← zpow_natCast,← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),
      show k+(u:ℤ)=(v:ℤ) by unfold u v; omega,zpow_natCast]
  apply Greedy.lockStrict hx (d+u) (a*10^v + c*10^l*10^u)
  rw [pow_add]
  push_cast
  linarith

private lemma natDiff {u v : ℕ} (hx : 0 < x) (he : x = (u:ℝ)-v) :
    ∃ k : ℕ, x = k := by
  have hv : (v:ℝ) ≤ u := by linarith
  exact ⟨u-v,by rw [Nat.cast_sub (show v ≤ u by exact_mod_cast hv),he]⟩

theorem groupGood (hp : 0 < p) (hs : Scales H) (ht : Tails H) :
    Good (groupSet H p) := by
  have hr : 0 < (10:ℝ)^p-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hp.ne')
  refine ⟨?_, fun _ h => h.2.1, fun _ h => h.2.2.1, fun _ h => ⟨p,hp,h.2.2.2⟩,?_⟩
  · refine ((Set.finite_Iio (10*10^p:ℕ)).image (fun a : ℕ => (a:ℝ)/(10^p-1))).subset ?_
    rintro x ⟨_,hx,_,a,ha⟩
    have lt : (a:ℝ) < 10*10^p := by nlinarith [hx.2]
    exact ⟨a, show a < 10*10^p by exact_mod_cast lt, (div_eq_iff hr.ne').mpr ha.symm⟩
  · rintro _ m ⟨x,⟨hx,hn,hnt,a,ha⟩,j,rfl⟩ hm hb
    obtain ⟨d,c,l,hu,hl,hy,he⟩ := blockForm hn hm hb
    have hs' := (hs x (d:ℤ)).mp hx
    rw [zpow_natCast] at hs'
    have hmem := ht _ hs' (l:ℤ) c (by simpa only [zpow_natCast] using hu)
      (by simpa only [zpow_natCast] using hl)
    rw [zpow_natCast] at hmem
    refine ⟨_,⟨hmem,hy,ntShift hnt d c l,?_⟩,_,he⟩
    apply natDiff (u := a*10^d) (v := c*10^l*(10^p-1)) (mul_pos hu hr)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (one_le_pow₀ (by decide))]
    push_cast
    rw [← ha]
    ring

theorem normalize (hw : 0 < w) (hu : w < 1) : ∃ t : ℕ, Normal (w*10^t) := by
  have ex : ∃ t : ℕ, 1 ≤ w*10^t := by
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (1/w) (by norm_num : (1:ℝ)<10)
    exact ⟨t,by rw [div_lt_iff₀ hw] at ht; rw [mul_comm]; exact ht.le⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases he : Nat.find ex with
  | zero => rw [pow_zero,mul_one]; linarith
  | succ k =>
    have := Nat.find_min ex (show k < Nat.find ex by omega)
    rw [pow_succ,← mul_assoc]
    linarith

theorem recut {t j : ℕ} (h : t ≤ j) : word w j = word (w*10^t) (j-t) := by
  rw [word,word,mul_assoc,← pow_add,Nat.add_sub_of_le h]

theorem align (g : Greedy S A) (Lim : LocalLim S J H) (d : Good D)
    (hx : x∈D) (gap : Gap H x w) :
    ∀ᶠ i in atTop, ∃ n, 2 ≤ n ∧ S n = word x (J i) ∧ A n = word w (J i) := by
  obtain ⟨n,hn,hs,ha⟩ := Lim.realize g gap
  obtain ⟨p,hp,b,hb⟩ := d.rat _ hx
  have e := g.exactStart Lim.top hn hs ha gap.1 gap.2.1 (d.nt _ hx)
    ⟨0,p,hp,b,by simpa using hb⟩
  have f := g.exactTerm Lim.top hn hs ha gap.2.1 e
  filter_upwards [hn.eventually (eventually_ge_atTop 2),e,f] with i h h' h''
  exact ⟨_,h,h',h''⟩

theorem normalize_mem (g : Greedy S A) (Lim : LocalLim S J H) (d : Good D)
    (hx : x∈D) (gap : Gap H x w) {t : ℕ} (hy : Normal (w*10^t)) : w*10^t ∈ D := by
  let y := w*10^t
  have hp : ∀ z ∈ insert y D, 0 < z := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | a
    · exact hy.pos
    · exact (d.norm _ a).pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (apart _ (d.fin.insert y) hp)
  obtain ⟨i,⟨n,hn,he,ha⟩,hi⟩ :=
    ((align g Lim d hx gap).and (Lim.top.eventually (eventually_ge_atTop (N+t)))).exists
  obtain ⟨z,hz,k,hk⟩ := d.closed _ _ ⟨x,hx,_,he⟩ (g.pos _) (g.mem n hn)
  rw [recut (show t ≤ J i by omega)] at ha
  have eq : word y (J i-t) = word z k := ha.symm.trans hk
  have h : J i-t=k := by rw [← hy.log (J i-t),ha.symm,hk,(d.norm _ hz).log]
  rw [← h] at eq
  have e := hN (J i-t) (by omega) y (Set.mem_insert _ _) z (Set.mem_insert_of_mem _ hz) eq
  change y ∈ D
  rwa [e]

private theorem normalMul {y : ℝ} {s t : ℕ} (hx : Normal x) (hy : Normal y)
    (h : x*10^s = y*10^t) : s ≤ t := by
  by_contra! lt
  have h₁ : (10:ℝ)^(t+1) ≤ 10^s := pow_le_pow_right₀ (by norm_num) lt
  have h₂ : (10:ℝ)^s ≤ x*10^s := le_mul_of_one_le_left (by positivity) hx.1
  have h₃ := mul_lt_mul_of_pos_right hy.2 (by positivity : (0:ℝ)<10^t)
  rw [pow_succ] at h₁
  linarith

theorem matching (g : Greedy S A) (Lim : LocalLim S J H) (d : Good D)
    (c : CycleData H) (hg : ∀ x ∈ D, XP H x) :
    ∃ (f : D → D) (t : D → ℕ), Function.Bijective f ∧
      ∀ x : D, Gap H x ((f x:ℝ)/10^t x) := by
  have ex : ∀ x : D, ∃ (y : D) (t : ℕ), Gap H x ((y:ℝ)/10^t) := by
    intro x
    obtain ⟨w,hw⟩ := hg _ x.property
    have hu : w < 1 := by linarith [(d.norm _ x.property).2,c.short _ _ hw]
    obtain ⟨t,ht⟩ := normalize hw.2.1 hu
    refine ⟨⟨_,normalize_mem g Lim d x.property hw ht⟩,t,?_⟩
    change Gap H x (w*10^t/10^t)
    rwa [mul_div_cancel_right₀ _ (by positivity)]
  choose f t hf using ex
  have inj : Function.Injective f := by
    intro a b e
    have scale (z : D) : Gap H ((z:ℝ)*10^t z) (f z) := by
      have h := (hf z).scale c.scales (t z:ℤ)
      rwa [zpow_natCast,div_mul_cancel₀ _ (by positivity)] at h
    have hb := scale b
    rw [← e] at hb
    have h := c.unique _ _ _ (scale a) hb
    have eq := le_antisymm (normalMul (d.norm _ a.property) (d.norm _ b.property) h)
      (normalMul (d.norm _ b.property) (d.norm _ a.property) h.symm)
    rw [eq] at h
    exact Subtype.ext (mul_right_cancel₀ (by positivity) h)
  let := d.fin.to_subtype
  exact ⟨f,t,⟨inj,Finite.surjective_of_injective inj⟩,hf⟩

theorem lockMatch (g : Greedy S A) (Lim : LocalLim S J H) (d : Good D)
    (c : CycleData H) (hg : ∀ x ∈ D, XP H x) (hx : x∈D) (hw : Gap H x w) :
    ∀ᶠ j in atTop, ∃ n, S n = word x j ∧ A n = word w j := by
  obtain ⟨f,t,hf,hgap⟩ := matching g Lim d c hg
  let := d.fin.to_subtype
  have hm : ∀ᶠ i in atTop, Match S A f t (J i) := by
    unfold Match
    apply eventually_all.mpr
    intro z
    filter_upwards [align g Lim d z.property (hgap z),
      Lim.top.eventually (eventually_ge_atTop (t z))] with i h hi
    obtain ⟨n,_,hn,ha⟩ := h
    rw [recut hi,div_mul_cancel₀ _ (by positivity)] at ha
    exact ⟨n,hn,ha⟩
  let z : D := ⟨x,hx⟩
  filter_upwards [permanent g d hf Lim.top hm,eventually_ge_atTop (t z)] with j m hj
  rw [hw.unique (hgap z),recut (w := (f z:ℝ)/10^t z) hj,div_mul_cancel₀ _ (by positivity)]
  exact m z

end Ray

theorem Greedy.lockAll {S A j : ℕ → ℕ} {H : Set ℝ} {p : ℕ}
    (g : Greedy S A) (h : LocalLim S j H) (c : CycleData H) (ht : Tails H)
    (hp : 0 < p) (hr : ∀ x ∈ H, 1 ≤ x → x < 10 → ¬TermD x →
      (∃ a : ℕ, x * (10^p-1)=a) → XP H x)
    {x w : ℝ} (hx : 1 ≤ x) (hu : x < 10) (hn : ¬TermD x)
    (ha : ∃ a : ℕ, x * (10^p-1)=a) (hw : Gap H x w) :
    ∀ᶠ J : ℕ in atTop, ∃ n, S n = ⌊x * 10^J⌋₊ ∧ A n = ⌊w * 10^J⌋₊ :=
  Ray.lockMatch g h (Ray.groupGood hp c.scales ht) c
    (fun y h => hr y h.1 h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2)
    ⟨hw.2.2.1,⟨hx,hu⟩,hn,ha⟩ hw

end Shannon
end
end

/- switch.Nines -/
section
open Filter Topology
noncomputable section
namespace Shannon
namespace Nines

variable {S A J : ℕ → ℕ} {H : Set ℝ}

private theorem cutDiv (j t : ℕ) : (10^j-1)/10^t = 10^(j-t)-1 := by
  by_cases h : t ≤ j
  · apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul,Nat.pow_sub_mul_pow _ h,Nat.one_mul]
      exact Nat.sub_le_sub_left (one_le_pow₀ (by decide)) _
    · rw [Nat.sub_add_cancel (one_le_pow₀ (by decide)),Nat.pow_sub_mul_pow _ h]
      exact Nat.sub_lt (by positivity) (by decide)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),pow_zero,Nat.sub_self]
    exact Nat.div_eq_of_lt ((Nat.sub_lt (by positivity) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_ge h)))

private theorem cutMod (j r : ℕ) : (10^j-1)%10^r = 10^(min j r)-1 := by
  rcases le_total j r with h | h
  · rw [min_eq_left h,Nat.mod_eq_of_lt]
    exact (Nat.sub_lt (by positivity) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) h)
  · rw [min_eq_right h,Nat.mod_eq_sub_div_mul,cutDiv,Nat.sub_mul,
      Nat.pow_sub_mul_pow _ h,Nat.one_mul]
    have := Nat.pow_le_pow_right (by decide : 0<10) h
    omega

private theorem shape (g : Greedy S A) {n j : ℕ} (hn : 2 ≤ n) (he : S n+1=10^j) :
    ∃ k ≤ j, A n+1=10^k := by
  obtain ⟨t,r,h⟩ := g.mem n hn
  rw [show S n=10^j-1 by omega,cutDiv,cutMod] at h
  exact ⟨_,(min_le_left _ _).trans (Nat.sub_le j t), by
    rw [h]; exact Nat.sub_add_cancel (one_le_pow₀ (by decide))⟩

private theorem increase (g : Greedy S A) {n m j : ℕ}
    (hn : 2 ≤ n) (he : S n+1=10^j) (hm : S m+1=10^(j+1)) :
    (A n+1)*10 ≤ A m+1 := by
  have l : n < m := by
    apply g.linkMono.lt_iff_lt.mp
    have h : (10:ℕ)^j < 10^(j+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j)
    omega
  obtain ⟨k,hk,ek⟩ := shape g hn he
  obtain ⟨v,_,ev⟩ := shape g (hn.trans l.le) hm
  have h : k < v := by
    by_contra! bad
    have hv : v ≤ j := bad.trans hk
    have hb := Greedy.prefixBlock (S n) (j-v)
    rw [show S n=10^j-1 by omega,cutDiv,show j-(j-v)=v by omega,← ev,Nat.add_sub_cancel,
      show 10^j-1=S n by omega] at hb
    have lt : A m < A n := by
      have := Nat.pow_le_pow_right (by decide : 0<10) bad
      have : A m ≠ A n := fun h => l.ne (g.inj h.symm)
      omega
    obtain ⟨i,hi,ei⟩ := g.small n hn _ (g.pos m) hb lt
    exact ((hi.trans l).ne (g.inj ei))
  rw [ek,ev,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

theorem grow (g : Greedy S A) (h : ∀ᶠ j : ℕ in atTop, ∃ n, S n+1=10^j) :
    ∃ N, ∀ j ≥ N, ∃ n, S n+1=10^j ∧ 10^(j-N) ≤ A n+1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (S 2+1)))
  refine ⟨N,?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨n,hn⟩ := (hN _ le_rfl).1
    exact ⟨_,hn,by simp⟩
  | succ j hj ih =>
    obtain ⟨n,hn,ha⟩ := ih
    obtain ⟨m,hm⟩ := (hN (j+1) (hj.trans (Nat.le_succ _))).1
    have hn' : 2 ≤ n := by
      apply g.linkMono.le_iff_le.mp
      have h' := ((hN j hj).2.trans_lt Nat.lt_two_pow_self).trans_le
        (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _)
      omega
    refine ⟨_,hm,?_⟩
    rw [show j+1-N=j-N+1 by omega,pow_succ]
    exact (Nat.mul_le_mul_right _ ha).trans (increase g hn' hn hm)

theorem notRight (g : Greedy S A) (L : LocalLim S J H)
    (h : ∀ᶠ j : ℕ in atTop, ∃ n, S n+1=10^j) : ¬ FromR H 1 := by
  obtain ⟨N,hN⟩ := grow g h
  intro r
  obtain ⟨y,hy,hl,hu⟩ := r (1/10^N) (by positivity)
  obtain ⟨u,ht⟩ := L.approx y hy
  have lim : Tendsto (fun i => scaled S (J i) (u i) + (2:ℝ) / 10^J i) atTop (𝓝 y) := by
    simpa only [add_zero,Function.comp_apply] using ht.add (((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<10)).comp L.top).const_div_atTop 2)
  obtain ⟨i,hi,h₁,h₂⟩ := ((L.top.eventually (eventually_ge_atTop N)).and
    ((ht.eventually (lt_mem_nhds hl)).and (lim.eventually (gt_mem_nhds hu)))).exists
  obtain ⟨n,hn,ha⟩ := hN _ hi
  change 1 < (S (u i):ℝ)/10^J i at h₁
  rw [lt_div_iff₀ (by positivity),one_mul] at h₁
  have lt : n < u i := by
    have l : 10^J i < S (u i) := by exact_mod_cast h₁
    exact g.linkMono.lt_iff_lt.mp (by omega)
  have he := g.linkMono.monotone (show n+1 ≤ u i from lt)
  rw [g.succ] at he
  have hp : (10:ℝ)^J i + 10^(J i-N) ≤ S (u i)+2 := by
    exact_mod_cast (show 10^J i + 10^(J i-N) ≤ S (u i)+2 by omega)
  apply h₂.not_ge
  unfold scaled
  rw [← add_div,le_div_iff₀ (by positivity),add_mul,one_mul,one_div,
    ← div_eq_inv_mul,div_eq_mul_inv,← pow_sub₀ _ (by norm_num) hi]
  exact hp

end Nines
end Shannon
end
end

/- switch.Finish -/
section
open Filter Topology
noncomputable section
namespace Shannon

private theorem endNine {x w : ℝ} (hx : 0 < x) (hw : 0 < w) (hn : ¬TermD x)
    (he : x+w = 10) (j : ℕ) :
    ⌊x*10^j⌋₊ + ⌊w*10^j⌋₊ + 1 = 10^(j+1) := by
  let a := ⌊x*10^j⌋₊
  let b := ⌊w*10^j⌋₊
  have ha : (a:ℝ) < x*10^j :=
    lt_of_le_of_ne (Nat.floor_le (by positivity)) (Ne.symm (Greedy.lockStrict hn _ _))
  have hb : (b:ℝ) ≤ w*10^j := Nat.floor_le (by positivity)
  have hu : x*10^j < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hv : w*10^j < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have e : x*10^j + w*10^j = 10^(j+1) := by rw [← add_mul,he,pow_succ,mul_comm]
  have lo : a+b < 10^(j+1) := by
    exact_mod_cast (show (a:ℝ)+b < 10^(j+1) by linarith)
  have hi : 10^(j+1) < a+b+2 := by
    exact_mod_cast (show (10:ℝ)^(j+1) < a+b+2 by linarith)
  change a+b+1 = 10^(j+1)
  omega

theorem Greedy.finish {S A j : ℕ → ℕ} {H : Set ℝ}
    (g : Greedy S A) (h : LocalLim S j H) (W : World H)
    (hr : ∀ x ∈ H, 0 < x → ¬Irrational x → ¬TermD x → XP H x) (ha : FromR H 1)
    (hb : ∃ t : ℕ, 0 < t ∧ Gap H ((1:ℝ)*10^t/(10^t+1)) (1/(10^t+1))) : False := by
  obtain ⟨t,ht,gap⟩ := hb
  let x := (1:ℝ)*10^t/(10^t+1)
  let w := (1:ℝ)/(10^t+1)
  have hx : 0 < x := gap.1
  have hw : 0 < w := gap.2.1
  have he : x+w=1 := by unfold x w; field_simp
  have hl : 1 ≤ x*10 := by linarith [W.short x w gap]
  have hu : x*10 < 10 := by linarith
  have hs : Gap H (x*10) (w*10) := by
    simpa only [zpow_one] using gap.scale W.scales 1
  let p := t+t
  have hp : 0 < p := by unfold p;omega
  let b := (10:ℕ)^t*(10^t-1)
  have hx' : x*(10^p-1) = (b:ℝ) := by
    unfold x p b
    rw [pow_add,Nat.cast_mul,Nat.cast_sub (one_le_pow₀ (by decide))]
    push_cast
    field_simp
    ring
  have hn : ¬TermD (x*10) := by
    have hd : CyclicD (x*10) := by
      refine ⟨p,hp,-1,b,?_⟩
      rw [zpow_neg,zpow_one,mul_inv_cancel_right₀ (by norm_num : (10:ℝ) ≠ 0)]
      exact ⟨hx',hx,by linarith⟩
    exact hd.not_term
  have hq : ∃ a : ℕ, x*10*(10^p-1)=a := by
    refine ⟨b*10,?_⟩
    push_cast
    rw [← hx']
    ring
  have hg : ∀ z ∈ H, 1 ≤ z → z < 10 → ¬TermD z →
      (∃ a : ℕ, z * (10^p-1)=a) → XP H z := by
    rintro z hz h₁ _ h₂ ⟨a,h₃⟩
    refine hr _ hz (zero_lt_one.trans_le h₁) ?_ h₂
    intro hir
    apply hir
    refine ⟨(a:ℚ)/(10^p-1),?_⟩
    push_cast
    exact (div_eq_iff (sub_pos.mpr (one_lt_pow₀ (by norm_num) hp.ne')).ne').mpr h₃.symm
  have visits : ∀ᶠ J : ℕ in atTop, ∃ n, S n+1 = 10^(J+1) := by
    filter_upwards [g.lockAll h W.toCycleData W.tails hp hg hl hu hn hq hs]
      with J hJ
    obtain ⟨n,en,ea⟩ := hJ
    exact ⟨n+1,by rw [g.succ,en,ea]; exact endNine hs.1 hs.2.1 hn (by linarith) J⟩
  apply Nines.notRight g h _ ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp visits
  filter_upwards [eventually_ge_atTop (N+1)] with J hJ
  simpa only [Nat.sub_add_cancel (show 1 ≤ J by omega)] using hN (J-1) (by omega)

end Shannon
end
end

/- tsp.Nine -/
section
noncomputable section
namespace Shannon

theorem World.nine {H : Set ℝ} (_W : World H)
    (dy : ∀ x ∈ H, 0 < x → ¬Irrational x → ¬TermD x → ∀ (k p : ℕ), 0 < p →
      (∃ a : ℕ, Int.fract (x*10^k) * (10^p-1) = a) →
      ∃ h : ℕ, 2^h * (∑ i ∈ Finset.range p, Int.fract (x*10^(k+i))) = p)
    (x : ℝ) (hx : x ∈ H) (hx0 : 0 < x) (hr : ¬Irrational x) (ht : ¬TermD x)
    (k p δ : ℕ) (hp : 0 < p) (hd : 0 < δ) (hd' : δ < 10)
    (he : Int.fract (x*10^k) * (10^p-1) = δ) : δ = 9 := by
  obtain ⟨h,hh⟩ := dy x hx hx0 hr ht k p hp ⟨δ,he⟩
  let a := Int.fract (x*10^k)
  have ha : 0 ≤ a := Int.fract_nonneg _
  have hl : a < 1 := Int.fract_lt_one _
  change a*(10^p-1) = δ at he
  have hs : (∑ i ∈ Finset.range p, Int.fract (x*10^(k+i))) = a * ∑ i ∈ Finset.range p, 10^i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : a * 10^i < 1 := by
      have hi' : i+1 ≤ p := Finset.mem_range.mp hi
      have he' := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hi') ha
      rw [pow_succ] at he'
      linarith [show (δ:ℝ) ≤ 9 by exact_mod_cast (show δ ≤ 9 by omega)]
    rw [pow_add,← mul_assoc]
    refine Eq.trans (b:= Int.fract (a*10^i)) (Int.fract_eq_fract.mpr ?_)
      (Int.fract_eq_self.mpr ⟨by positivity,h⟩)
    exact ⟨⌊x*10^k⌋*10^i,by unfold a Int.fract; push_cast; ring⟩
  rw [hs] at hh
  have eq : (2:ℝ)^h * δ = p*9 := by
    rw [← he,← geom_sum_mul,← mul_assoc a,← mul_assoc,hh]
    ring
  have hn : (2:ℕ)^h * δ = p*9 := by exact_mod_cast eq
  have hu : 9 ∣ δ := ((by decide : Nat.Coprime 9 2).pow_right h).dvd_of_dvd_mul_left
    (by rw [hn]; exact dvd_mul_left _ _)
  omega

end Shannon
end
end

/- tsp.Anti -/
section
open Filter Topology
noncomputable section
namespace Shannon
namespace Rot

variable {x a v : ℝ} {t u n : ℕ}

theorem term_of_zero (hp : 0 < x) (h : D x n = 0) : TermD x := by
  refine ⟨⌊x*10^n⌋₊,-(n:ℤ),?_⟩
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,eq_div_iff (by positivity),
    natCast_floor_eq_intCast_floor (by positivity)]
  exact sub_eq_zero.mp h

private lemma complement (hp : 0 < v) (hv : ¬TermD v) (he : v*(10^t+1)=u) (n : ℕ) :
    D v n + D v (n+t) = 1 := by
  have pos : 0 < D v n := lt_of_le_of_ne (Int.fract_nonneg _) fun e => hv (term_of_zero hp e.symm)
  obtain ⟨z,hz⟩ := Int.fract_add (v*10^n) (v*10^(n+t))
  rw [show v*10^n+v*10^(n+t) = ↑(u*10^n) by push_cast; rw [← he,pow_add]; ring,
    Int.fract_natCast] at hz
  have h₁ : z < 0 := by
    unfold D at pos
    exact_mod_cast (by linarith [Int.fract_nonneg (v*10^(n+t))] : (z:ℝ)<0)
  have h₂ : -2 < z := by
    have hl := Int.fract_lt_one (v*10^n)
    exact_mod_cast (by linarith [Int.fract_lt_one (v*10^(n+t))] : (-2:ℝ)<z)
  rw [show z = -1 by omega] at hz
  push_cast at hz
  unfold D
  linarith

private lemma finish (hp : 0 < a+v) (h : D a n + D v n = 0 ∨ D a n + D v n = 1) :
    TermD (a+v) := by
  apply term_of_zero (n:=n) hp
  have e : D (a+v) n = Int.fract (D a n + D v n) := by
    apply Int.fract_eq_fract.mpr
    exact ⟨⌊a*10^n⌋+⌊v*10^n⌋,by unfold D Int.fract; push_cast; ring⟩
  rw [e]
  rcases h with h|h <;> rw [h] <;> simp

end Rot
open Rot

theorem World.anti {H : Set ℝ} (W : World H)
    (nc : ∀ x w, Gap H x w → ¬Irrational x → ¬TermD x →
      ∀ᶠ n : ℕ in atTop, Int.fract (x*10^n) + Int.fract (w*10^n) ≤ 1)
    (a v : ℝ) (g : Gap H a v) (t : ℕ) (_ht : 0<t) (u : ℕ) (he : v*(10^t+1)=u) :
    TermD (a+v) := by
  obtain ⟨m,hm⟩ := displacement (W.form _ _ g)
  have hp := add_pos g.1 g.2.1
  by_cases h : TermD v
  · obtain ⟨n,hn,hn',hn''⟩ :=
      (hm.and ((term_zero h).and (trans_add (term_zero h) m))).exists
    exact Rot.finish hp (.inl (by rw [← hn,hn',hn'',add_zero]))
  have hn : ¬TermD a := by
    intro h'
    obtain ⟨n,h₁,h₂⟩ := (hm.and (term_zero h')).exists
    exact h (term_of_zero g.2.1 (h₁.trans h₂))
  have hr : ¬Irrational v := by
    intro hi
    apply hi.ne_rat ((u:ℚ)/(10^t+1))
    push_cast
    exact (eq_div_iff (by positivity)).mpr he
  have hf : ∀ᶠ n : ℕ in atTop, D a n + D v n ≤ 1 :=
    nc _ _ g (rational_start (W.form _ _ g) hr) hn
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ :=
    (hm.and ((trans_add hm t).and (hf.and (trans_add hf t)))).exists
  have ha : D a n + D a (n+t) = 1 := by
    rw [← h₁,← h₂,Nat.add_right_comm n t m]
    exact Rot.complement g.2.1 h he (n+m)
  exact Rot.finish hp (.inr (by linarith [Rot.complement g.2.1 h he n]))

end Shannon
end
end

/- tsp.Predecessor -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {H : Set ℝ} {x a w : ℝ} {A B t d : ℕ}

lemma World.prev (W : World H) (hx : x ∈ H) (hp : 0 < x) (h : ¬ FromL H x) :
    ∃ a w, Gap H a w ∧ x = a+w := by
  unfold FromL at h
  push Not at h
  obtain ⟨ε,he,h⟩ := h
  let D := H ∩ Set.Iic (x-ε)
  obtain ⟨y,hy,h₁,h₂⟩ := W.meets (show 0 < x/3 by positivity)
  have hr : y ≤ x-ε := le_of_not_gt fun hg => by linarith [h y hy hg]
  have hs : BddAbove D := ⟨x-ε,fun _ hu => hu.2⟩
  have hy' : y ∈ D := ⟨hy,hr⟩
  have ha : sSup D ∈ D := (W.closed.inter isClosed_Iic).csSup_mem ⟨y,hy'⟩ hs
  have hl : 0 < sSup D := (show 0 < x/3 by positivity).trans_le (h₁.trans (le_csSup hs hy'))
  refine ⟨sSup D,x-sSup D,⟨hl,by linarith [show sSup D ≤ x-ε from ha.2],ha.1,by simpa,?_⟩,by ring⟩
  intro z hz hlt
  rw [add_sub_cancel]
  exact h z hz (lt_of_not_ge fun hle => hlt.not_ge (le_csSup hs ⟨hz,hle⟩))

namespace DecBack

def Reg (x : ℝ) : Prop := ∃ A B : ℕ, B%10 = 1 ∧ x*B = A

lemma mod_one (hp : 0 < t) : (10^t - 1) * 9 % 10 = 1 := by
  have h : 10 ∣ (10:ℕ)^t := dvd_pow_self _ hp.ne'
  have : 0 < (10:ℕ)^t := by positivity
  omega

lemma periodic (hb : B%10 = 1) (he : x*B = A) :
    ∃ p : ℕ, 0 < p ∧ ∃ u : ℕ, x*(10^p-1) = u := by
  have hu : Nat.Coprime 10 B := (Nat.coprime_of_mul_modEq_one 1
    (show B*1 ≡ 1 [MOD 10] by rw [mul_one]; exact hb)).symm
  let p := B.totient
  have hp : 0 < p := Nat.totient_pos.mpr (by omega)
  have hn : 1 ≤ (10:ℕ)^p := by exact Nat.one_le_pow _ _ (by decide)
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' hn).mp (Nat.ModEq.pow_totient hu).symm
  refine ⟨p,hp,A*c,?_⟩
  have h : (10:ℝ)^p-1 = B*c := by
    have h' := congrArg (Nat.cast : ℕ → ℝ) hc
    rw [Nat.cast_sub hn] at h'
    push_cast at h'
    exact h'
  rw [h,← mul_assoc,he,Nat.cast_mul]

lemma Reg.rat (hr : Reg x) : ¬ Irrational x := by
  obtain ⟨a,b,hb,h⟩ := hr
  have h0 : 0 < b := by omega
  exact fun hi => hi ⟨a/b,by push_cast; exact ((eq_div_iff (by positivity)).mpr h).symm⟩

lemma Reg.cyclic (hr : Reg x) (hp : 0 < x) (hl : x < 1) : CyclicD x := by
  obtain ⟨a,b,hb,h⟩ := hr
  obtain ⟨p,hp',u,hu⟩ := periodic hb h
  exact ⟨p,hp',0,u,by simpa,by simpa,by simpa⟩

lemma Reg.times (h : Reg x) (n : ℕ) : Reg (x * n) := by
  obtain ⟨a,b,hb,e⟩ := h
  exact ⟨a*n,b,hb,by rw [mul_right_comm,e,Nat.cast_mul]⟩

lemma Reg.shift (h : Reg x) {k : ℤ} (hk : 0 ≤ k) : Reg (x*10^k) := by
  have hh := h.times (10^k.toNat)
  rw [Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast,Int.toNat_of_nonneg hk] at hh
  exact hh

lemma Reg.sub (h : Reg x) (h' : Reg a) (hl : a < x) : Reg (x-a) := by
  obtain ⟨m,n,hn,e⟩ := h
  obtain ⟨r,s,hs,f⟩ := h'
  have hn' : 0 < n := by omega
  have hs' : 0 < s := by omega
  have hh : (x-a)*(n*s) = (↑(m*s):ℝ) - ↑(r*n) := by
    push_cast
    rw [← e,← f]
    ring
  have ho : r*n ≤ m*s := by
    have hp : (0:ℝ) ≤ x-a := by linarith
    have hle : (↑(r*n):ℝ) ≤ ↑(m*s) := sub_nonneg.mp (hh ▸ mul_nonneg hp (by positivity))
    exact_mod_cast hle
  refine ⟨m*s-r*n,n*s,by rw [Nat.mul_mod,hn,hs],?_⟩
  rw [Nat.cast_sub ho,Nat.cast_mul n s]
  exact hh

lemma reg_of_cycle {p u : ℕ} (hp : 0 < p) (h : x*(10^p-1) = u) : Reg x := by
  refine ⟨u*9,(10^p-1)*9,mod_one hp,?_⟩
  rw [Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow p 10 (by decide))]
  push_cast
  rw [← mul_assoc,h]

lemma pure_prev (W : World H) (hr : Reg x) (hs : x < 1 ∨ ∃ d : ℕ, x = d ∧ d < 10)
    (g : Gap H a w) (he : x = a+w) : PureAt a w := by
  by_contra hn
  have hc := (W.pure_or_cyclic g).resolve_left hn
  obtain ⟨t,q,c,hcut,_⟩ := W.form _ _ g
  have hw : w < a := by linarith [W.short _ _ g,g.2.1]
  have hc0 : c ≠ 0 := by
    intro hz
    simp only [hz,Nat.cast_zero,zero_mul,sub_zero] at hcut
    have ht : t ≠ 0 := by rintro rfl; simp at hcut; linarith
    exact hn ⟨t,Nat.pos_of_ne_zero ht,hcut⟩
  let C := c * (10:ℝ)^q
  have hp : 0 < C := by unfold C; positivity
  have hc' : C < a := by
    rw [eq_div_iff (by positivity)] at hcut
    unfold C
    linarith [show (0:ℝ) < w*10^t from mul_pos g.2.1 (by positivity)]
  have hx : C < 10^t := by
    rcases hs with hs|⟨d,rfl,hd⟩
    · linarith [g.2.1,one_le_pow₀ (show (1:ℝ) ≤ 10 by norm_num) (n:=t)]
    by_cases ht : t = 0
    · subst t
      have hd' : (d:ℝ) < 10 := by exact_mod_cast hd
      have hq : q ≤ 0 := by
        by_contra! h
        have h' : (10:ℝ)^1 ≤ 10^q := zpow_le_zpow_right₀ (by norm_num) h
        norm_num at h'
        have h'' : (1:ℝ) ≤ c := by exact_mod_cast Nat.pos_of_ne_zero hc0
        unfold C at hc'
        linarith [le_mul_of_one_le_left (by positivity : 0 ≤ (10:ℝ)^q) h'',g.2.1]
      apply False.elim
      apply hc.not_term
      refine ⟨5*(d*10^(-q).toNat+c),q-1,?_⟩
      simp only [pow_zero,div_one] at hcut
      push_cast
      rw [← zpow_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -q),zpow_neg,
        zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0),zpow_one]
      field_simp
      linarith
    · have hd' : (d:ℝ) < 10 := by exact_mod_cast hd
      have h10 : (10:ℝ) ≤ 10^t := by
        simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) (Nat.pos_of_ne_zero ht)
      linarith [g.2.1]
  obtain ⟨p,hp',k,u,hu,_,hl⟩ := hc
  let j := max k (-(t:ℤ))
  have hj : C*10^j < 1 := by
    unfold j
    rcases le_total k (-(t:ℤ)) with hk|hk
    · rw [max_eq_right hk,zpow_neg,zpow_natCast,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
      simpa
    rw [max_eq_left hk]
    exact (mul_lt_mul_of_pos_right hc' (by positivity)).trans hl
  have ha : Reg (a*10^j) := by
    have h := (reg_of_cycle hp' hu).shift (show 0 ≤ j-k by unfold j; omega)
    rw [mul_assoc,← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),show k+(j-k)=j by omega] at h
    exact h
  have hpos : 0 < C*10^j := by positivity
  have e : C*10^j = (a*10^j)*(↑(10^t+1:ℕ)) - x*10^((t:ℤ)+j) := by
    rw [zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),zpow_natCast,he]
    rw [eq_div_iff (by positivity)] at hcut
    push_cast
    unfold C
    linear_combination (10:ℝ)^j * hcut
  have hg : Reg (C*10^j) := by
    rw [e] at hpos ⊢
    exact (ha.times _).sub (hr.shift (by unfold j; omega)) (sub_pos.mp hpos)
  apply (hg.cyclic hpos hj).not_term
  exact ⟨c,q+j,by unfold C; rw [mul_assoc,zpow_add₀ (by norm_num : (10:ℝ) ≠ 0)]⟩


variable (W : World H)
  (L : ∀ x ∈ H, 0 < x → ¬ Irrational x → ¬ FromL H x)

include W L in
lemma pred (hr : Reg x) (hs : x < 1 ∨ ∃ d : ℕ, x = d ∧ d < 10) (hp : 0 < x) (hx : x ∈ H) :
    ∃ t : ℕ, 0 < t ∧ Gap H (x*10^t/(10^t+1)) (x/(10^t+1)) := by
  obtain ⟨a,w,g,he⟩ := W.prev hx hp (L _ hx hp hr.rat)
  obtain ⟨t,ht,hw⟩ := pure_prev W hr hs g he
  rw [eq_div_iff (by positivity)] at hw
  refine ⟨t,ht,?_⟩
  have e1 : x/(10^t+1) = w := by rw [div_eq_iff (by positivity)]; linarith
  have e2 : x*10^t/(10^t+1) = a := by rw [div_eq_iff (by positivity),he]; linarith
  rw [e1,e2]
  exact g

include W in
lemma next (ht : 0 < t) (g : Gap H (x*10^t/(10^t+1)) (x/(10^t+1)))
    (hb : B%10 = 1) (he : x*B = A) :
    ∃ y ∈ H, 0 < y ∧ 10*y ≤ x ∧ ∃ D : ℕ, D%10 = 1 ∧ y*D = A := by
  have hm := (W.scales _ (-(t:ℤ))).mp g.2.2.1
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,div_right_comm,mul_div_cancel_right₀ _ (by positivity)] at hm
  have hh : (10:ℝ) ≤ 10^t := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) ht
  have h : (10:ℕ) ∣ 10^t := dvd_pow_self _ ht.ne'
  refine ⟨_,hm,g.2.1,?_,B*(10^t+1),by rw [Nat.mul_mod,hb]; omega,?_⟩
  · have hu : x/(10^t+1)*(10^t+1) = x := div_mul_cancel₀ x (by positivity)
    linarith [mul_le_mul_of_nonneg_left hh g.2.1.le,g.2.1]
  push_cast
  field_simp
  exact he

include W in
lemma last (ht : 0 < A%10) (hx : (A:ℝ) ∈ H) : (↑(A%10):ℝ) ∈ H := by
  have e : (A:ℝ) - ↑(A/10)*(10:ℝ)^(1:ℤ) = ↑(A%10) := by
    have h : A%10 + A/10*10 = A := by omega
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    rw [zpow_one]
    linarith
  simpa only [e] using W.tails _ hx 1 (A/10) (by rw [e]; exact_mod_cast ht)
    (by rw [e,zpow_one]; exact_mod_cast Nat.mod_lt A (by decide : 0 < 10))

include W in
lemma invrot (hp : 0 < x) (hl : x < 1) (hx : x ∈ H) (hb : B%10 = 1) (he : x*B = A)
    (hr : 0 < A%10) : (↑(10-A%10):ℝ)+x ∈ H := by
  obtain ⟨p,hp',u,hu⟩ := periodic hb he
  have hu' : A * (10^p-1) = u*B := by
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    push_cast
    rw [← he,← hu]
    ring
  have hd : 10 ∣ (10:ℕ)^p := dvd_pow_self _ hp'.ne'
  have h9 : (10^p - 1) % 10 = 9 := by
    have : 0 < (10:ℕ)^p := by positivity
    omega
  have hh := congrArg (· % 10) hu'
  rw [Nat.mul_mod, Nat.mul_mod u B,hb,h9] at hh
  have hu10 : u = 10-A%10 + u/10*10 := by omega
  have h' := congrArg (Nat.cast : ℕ → ℝ) hu10
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h'
  have e : x*10^(p:ℤ) - ↑(u/10)*(10:ℝ)^(1:ℤ) = ↑(10-A%10)+x := by
    rw [zpow_one,zpow_natCast]; linarith
  have hl' : (↑(10-A%10):ℝ) ≤ 9 := by exact_mod_cast (show 10-A%10 ≤ 9 by omega)
  simpa only [e] using W.tails _ ((W.scales _ (p:ℤ)).mp hx) 1 (u/10)
    (by rw [e]; positivity) (by rw [e,zpow_one]; linarith)

include W L in
lemma tiny (hp : 0 < x) (hl : x < 1) (hx : x ∈ H) (hb : B%10 = 1) (he : x*B = A)
    (hr : 0 < A%10) :
    (↑(10-A%10):ℝ) ∈ H ∧ FromR H (↑(10-A%10):ℝ) := by
  have h (n : ℕ) : ∃ y ∈ H, 0 < y ∧ y < 1 ∧ y ≤ x/10^n ∧ ∃ D : ℕ, D%10 = 1 ∧ y*D = A := by
    induction n with
    | zero => exact ⟨x,hx,hp,hl,by simp,B,hb,he⟩
    | succ n ih =>
      obtain ⟨z,hz,hp',hl',hu,d,hd,he'⟩ := ih
      obtain ⟨t,ht,g⟩ := pred W L ⟨A,d,hd,he'⟩ (.inl hl') hp' hz
      obtain ⟨y,hy,p,q,u⟩ := next W ht g hd he'
      refine ⟨y,hy,p,by linarith,?_,u⟩
      rw [pow_succ,div_mul_eq_div_div,le_div_iff₀ (by positivity)]
      linarith
  have right : FromR H (↑(10-A%10):ℝ) := by
    intro ε hε
    have h0 : Tendsto (fun n : ℕ => x/(10:ℝ)^n) atTop (𝓝 0) :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).const_div_atTop x
    obtain ⟨n,hn⟩ := (h0.eventually (gt_mem_nhds hε)).exists
    obtain ⟨y,hy,py,ly,sy,D,hD,e⟩ := h n
    exact ⟨_,invrot W py ly hy hD e hr,lt_add_of_pos_right _ py,add_lt_add_right (sy.trans_lt hn) _⟩
  refine ⟨W.closed.closure_subset ?_,right⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,hy,hy',hy''⟩ := right ε hε
  exact ⟨y,hy,by rw [Real.dist_eq,abs_of_neg (by linarith)]; linarith⟩

end DecBack
open DecBack
variable (W : World H)
  (L : ∀ x ∈ H, 0 < x → ¬ Irrational x → ¬ FromL H x)

include W L in
theorem World.prev_digit (hp : 1 ≤ d) (hb : d ≤ 9) (hd : (d:ℝ) ∈ H) :
    ∃ t : ℕ, 0 < t ∧ Gap H ((d:ℝ)*10^t/(10^t+1)) (d/(10^t+1)) :=
  pred W L ⟨d,1,rfl,by simp⟩ (.inr ⟨d,rfl,by omega⟩) (by exact_mod_cast hp) hd

include W L in
theorem World.complement (hp : 1 ≤ d) (hb : d ≤ 9) (hd : (d:ℝ) ∈ H) :
    (↑(10-d):ℝ) ∈ H ∧ FromR H (↑(10-d):ℝ) := by
  obtain ⟨t,ht,g⟩ := W.prev_digit L hp hb hd
  obtain ⟨y,hy,p,q,B,hB,e⟩ := DecBack.next W ht g (B:=1) rfl (A:=d) (by simp)
  have hl : y < 1 := by linarith [show (d:ℝ) ≤ 9 by exact_mod_cast hb]
  simpa only [Nat.mod_eq_of_lt (show d < 10 by omega)] using
    tiny W L p hl hy hB e (by omega)

include W in
lemma DecBack.erase (hx : x ∈ H) (hp : 0 < x) (hb : 0 < B) (he : x*B = A) :
    ∃ y ∈ H, 0 < y ∧ y ≤ x ∧ ∃ m : ℕ, y*B = m ∧ 0 < m%10 := by
  have hm : 0 < A := by exact_mod_cast he ▸ (by positivity : (0:ℝ) < x*B)
  obtain ⟨k,m,hv,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 10 (by decide)
  have hy := (W.scales _ (-(k:ℤ))).mp hx
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv] at hy
  refine ⟨_,hy,by positivity,div_le_self hp.le (one_le_pow₀ (by norm_num)),m,?_,by omega⟩
  rw [div_mul_eq_mul_div,he,h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by positivity)]

include W L in
theorem World.digit (h : ∃ x ∈ H, 0 < x ∧ ¬ Irrational x) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ (d:ℝ) ∈ H := by
  obtain ⟨x,hx,hp,hr⟩ := h
  obtain ⟨k,p,hp',u,hu⟩ := Zoom.period_exists hr
  let y := x*10^k
  have hy : y ∈ H := by simpa [y] using (W.scales _ (k:ℤ)).mp hx
  have py : 0 < y := by unfold y; positivity
  have ef : y - (⌊y⌋.toNat : ℝ) = Int.fract y := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr py.le)]
    rfl
  rcases (Int.fract_nonneg y).eq_or_lt with hz | hz
  · obtain ⟨z,hz,_,_,m,hm,hm'⟩ :=
      erase W hy py (B:=1) (by decide) (A:=⌊y⌋.toNat) (by simp only [Nat.cast_one,mul_one]; linarith)
    simp only [Nat.cast_one,mul_one] at hm
    exact ⟨m%10,hm',by omega,last W hm' (hm ▸ hz)⟩
  have hf : Int.fract y ∈ H := by
    have hh := W.tails _ hy 0 ⌊y⌋.toNat
    simp only [zpow_zero,mul_one,ef] at hh
    exact hh hz (Int.fract_lt_one y)
  have he : Int.fract y*(10^p-1) = u := by
    change Int.fract y*10^p = Int.fract y + u at hu
    linarith
  obtain ⟨A,B,hB,hAB⟩ := reg_of_cycle hp' he
  obtain ⟨z,hz',pz,lz,m,em,hm⟩ := erase W hf hz (by omega : 0 < B) hAB
  exact ⟨10-m%10,by omega,by omega,
    (tiny W L pz (lz.trans_lt (Int.fract_lt_one y)) hz' hB em hm).1⟩

end Shannon
end
end

/- tsp.One -/
section
open Filter Topology
noncomputable section
namespace Shannon

variable {H : Set ℝ} {x a v w : ℝ} {A B : ℕ}

lemma DecBack.Reg.integer (h : Reg x) (ht : TermD x) : ∃ n : ℕ, x = n := by
  obtain ⟨n,k,rfl⟩ := ht
  by_cases hk : 0 ≤ k
  · exact ⟨n*10^k.toNat,by push_cast; rw [← zpow_natCast,Int.toNat_of_nonneg hk]⟩
  let m := (-k).toNat
  have he : k = -(m:ℤ) := by unfold m; omega
  obtain ⟨A,B,hB,h⟩ := h
  rw [he,zpow_neg,zpow_natCast,← div_eq_mul_inv] at h ⊢
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)] at h
  have hh : n*B = A*(10:ℕ)^m := by exact_mod_cast h
  have hu : Nat.Coprime 10 B := (Nat.coprime_of_mul_modEq_one 1
    (show B*1 ≡ 1 [MOD 10] by rw [mul_one]; exact hB)).symm
  obtain ⟨d,hd⟩ := (hu.pow_left m).dvd_of_dvd_mul_right (show 10^m ∣ n*B by rw [hh]; simp)
  exact ⟨d,by rw [hd]; push_cast; rw [mul_div_cancel_left₀ _ (by positivity)]⟩

variable (W : World H)
  (L : ∀ x ∈ H, 0 < x → ¬ Irrational x → ¬ FromL H x)

include W in
lemma World.tail_gap (g : Gap H x w) (k : ℤ) (c : ℕ)
    (hp : 0 < x-c*(10:ℝ)^k) (hl : x-c*(10:ℝ)^k < 10^k) :
    ∃ a, Gap H a (x-c*(10:ℝ)^k) := by
  have h : Tendsto (fun t : ℕ => (x-c*(10:ℝ)^k)/10^t) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).const_div_atTop _
  obtain ⟨t,ht⟩ := (h.eventually (gt_mem_nhds g.2.1)).exists
  obtain ⟨a,ha,_⟩ := W.earlier _ _ g k c t hp hl ht
  have hs := ha.scale W.scales (t:ℤ)
  rw [zpow_natCast,div_mul_cancel₀ _ (by positivity)] at hs
  exact ⟨_,hs⟩

open DecBack

include W in
lemma World.residue (g : Gap H a v) (ha : 1 ≤ a) (hb : B%10 = 1)
    (he : v*B = A) (hp : 0 < A%10) (ht : TermD (a+v)) : (↑(A%10):ℝ) ∈ H := by
  have hr : Reg (a/10) := by
    rcases W.pure_or_cyclic g with ⟨t,ht',eq⟩|⟨p,hp',k,u,h,_,hl⟩
    · have hu : Reg v := ⟨A,B,hb,he⟩
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht'.ne'
      rw [eq_div_iff (by positivity),pow_succ,← mul_assoc] at eq
      rw [← eq,mul_div_cancel_right₀ _ (by norm_num)]
      simpa using hu.times (10^s)
    have hk : k < 0 := by
      by_contra! hk
      have hh := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 10) hk
      rw [zpow_zero] at hh
      exact hl.not_ge (one_le_mul_of_one_le_of_one_le ha hh)
    have hs := (reg_of_cycle hp' h).shift (show 0 ≤ -1-k by omega)
    rw [mul_assoc,← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),show k+(-1-k) = -1 by omega,
      zpow_neg,zpow_one,← div_eq_mul_inv] at hs
    exact hs
  obtain ⟨u,D,hD,h⟩ := hr
  have hh : (a+v)*↑(B*D) = ↑(10*u*B+A*D) := by
    push_cast
    rw [← h,← he]
    ring
  have hBD : B*D%10 = 1 := by rw [Nat.mul_mod,hb,hD]
  obtain ⟨n,hn⟩ := Reg.integer ⟨_,_,hBD,hh⟩ ht
  have hn' : n*(B*D) = 10*u*B+A*D := by rw [hn] at hh; exact_mod_cast hh
  have hmod := congrArg (· % 10) hn'
  rw [Nat.mul_mod n,hBD,Nat.add_mod,Nat.mul_mod (10*u),Nat.mul_mod A,hD] at hmod
  simp at hmod
  rw [← hmod]
  exact last W (hmod.symm ▸ hp) (hn ▸ g.2.2.2.1)

include W L in
theorem World.one (h : ∃ x ∈ H, 0 < x ∧ ¬ Irrational x)
    (hm : ∀ a v : ℝ, Gap H a v → ∀ t : ℕ, 0 < t → ∀ u : ℕ, v*(10^t+1) = u → TermD (a+v)) :
    (1:ℝ) ∈ H := by
  obtain ⟨d,hp,hb,hd⟩ := W.digit L h
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · simpa [h1] using hd
    obtain ⟨t,ht,g⟩ := W.prev_digit L hp hb hd
    let Q := (10:ℕ)^t
    have hq : 10 ∣ Q := dvd_pow_self _ ht.ne'
    have hQ : 10 ≤ Q := Nat.le_of_dvd (show 0 < (10:ℕ)^t by positivity) hq
    let A := Q+1-d
    have hr : A%10 = 11-d := by unfold A; omega
    let v := (d:ℝ)*10^t/(10^t+1) - ↑(d-1)*(10:ℝ)^(0:ℤ)
    have he : v*↑(Q+1) = A := by
      unfold v A
      rw [Nat.cast_sub hp,Nat.cast_sub (by omega : d ≤ Q+1)]
      unfold Q
      push_cast
      rw [zpow_zero]
      field_simp
      ring
    have hl : 1 < 10*v := by
      have hh : (↑(Q+1):ℝ) < 10*A := by exact_mod_cast (show Q+1 < 10*A by unfold A; omega)
      rw [← he,← mul_assoc] at hh
      exact lt_of_mul_lt_mul_right (by simpa using hh : (1:ℝ)*↑(Q+1) < 10*v*↑(Q+1))
        (by positivity)
    have hu : v < 1 := by
      have hh : (A:ℝ) < ↑(Q+1) := by exact_mod_cast (show A < Q+1 by unfold A; omega)
      rw [← he] at hh
      exact lt_of_mul_lt_mul_right (by simpa using hh : v*↑(Q+1) < (1:ℝ)*↑(Q+1)) (by positivity)
    obtain ⟨a,ga⟩ := W.tail_gap g 0 (d-1) (show 0 < v by linarith) (by simpa only [v,zpow_zero] using hu)
    change Gap H a v at ga
    have hs := hm a v ga t ht A (by simpa [Q] using he)
    have hg := W.residue ga (hl.le.trans (W.short _ _ ga)) (by omega : (Q+1)%10=1)
      he (by omega) hs
    have hz := W.complement L (by omega) (by omega) hg
    rw [show 10-A%10=d-1 by omega] at hz
    exact ih (d-1) (by omega) (by omega) (by omega) hz.1

end Shannon
end
end

/- Avoid -/
section
open Filter Topology
noncomputable section
namespace Shannon

theorem window {a b : ℝ} (ha : 0 < a) (hab : a < b) (m : ℕ) :
    ∃ k r y : ℕ, y % 10^r = m ∧ a < (y:ℝ) / 10^k ∧ ((y:ℝ)+1) / 10^k < b := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt m (by decide : 1 < (10:ℕ))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (((10:ℝ)^r+m+1)/(b-a)) (by norm_num : (1:ℝ)<10)
  rw [div_lt_iff₀ (by linarith : 0 < b-a)] at hk
  let t := a * 10^k / 10^r
  have ht : 0 ≤ t := by unfold t; positivity
  have hu := (div_lt_iff₀ (by positivity : 0 < (10:ℝ)^r)).mp (Nat.lt_floor_add_one t)
  have hl := (le_div_iff₀ (by positivity : 0 < (10:ℝ)^r)).mp (Nat.floor_le ht)
  refine ⟨k,r, (⌊t⌋₊+1)*10^r + m, ?_, ?_, ?_⟩
  · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  · rw [lt_div_iff₀ (by positivity)]
    push_cast
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    push_cast
    linarith

theorem unit_block {x y j k : ℕ} (h : k ≤ j)
    (hx : (x:ℝ)/10^j ∈ Set.Ioo ((y:ℝ)/10^k) (((y:ℝ)+1)/10^k)) :
    x / 10^(j-k) = y := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  have e : (x:ℝ)/10^(k+l) = ((x:ℝ)/10^l)/10^k := by
    rw [pow_add]
    field_simp
  rw [e, Set.mem_Ioo, div_lt_div_iff_of_pos_right (by positivity),
    div_lt_div_iff_of_pos_right (by positivity)] at hx
  have e₁ := (lt_div_iff₀ (by positivity : (0:ℝ)<10^l)).mp hx.1
  have e₂ := (div_lt_iff₀ (by positivity : (0:ℝ)<10^l)).mp hx.2
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:ℕ)^l)).mpr
    exact_mod_cast e₂
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < (10:ℕ)^l)).mpr
    exact_mod_cast e₁.le

theorem Greedy.avoid {S A} (g : Greedy S A) {m : ℕ} (hm : 0 < m)
    (missing : ¬∃ i, A i = m) : Avoid S := by
  intro a b ha hab
  obtain ⟨k,r,y,hy,hay,hyb⟩ := window ha hab m
  refine ⟨(y:ℝ)/10^k, ((y:ℝ)+1)/10^k, hay, div_lt_div_of_pos_right (by linarith)
    (by positivity), hyb, ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((g.inj.nat_tendsto_atTop.eventually (eventually_gt_atTop m)).and (eventually_ge_atTop 2))
  filter_upwards [eventually_ge_atTop k,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).eventually
      (eventually_gt_atTop ((S N:ℝ)/a))] with j hj hlarge
  intro i hi
  have hn : N ≤ i := by
    by_contra! h
    have hl : (S i:ℝ) < S N := by exact_mod_cast g.linkMono h
    have ht := (div_lt_iff₀ ha).mp hlarge
    have hu := (lt_div_iff₀ (by positivity : (0:ℝ)<10^j)).mp (hay.trans hi.1)
    linarith
  obtain ⟨u,_,hu⟩ := g.small i (hN i hn).2 m hm
    ⟨j-k,r, by rw [unit_block hj hi, hy]⟩ (hN i hn).1
  exact missing ⟨u,hu⟩

end Shannon
end
end

/- Digit -/
section
open OMA.S_oeis_a369899 Nat Filter Topology
noncomputable section
namespace Shannon

theorem block_value (x t r : ℕ) :
    x / 10^t % 10^r = ofDigits 10 (((digits 10 x).drop t).take r) := by
  rw [self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 10)]
  exact ofDigits_mod_pow_eq_ofDigits_take r (by decide) _ fun _ h =>
    digits_lt_base (by decide) (List.mem_of_mem_drop h)

theorem digitPref {l : List ℕ} (hl : ∀ x ∈ l, x < 10) :
    List.IsPrefix (digits 10 (ofDigits 10 l)) l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [ofDigits_cons]
    by_cases h : a = 0 ∧ ofDigits 10 l = 0
    · simp [h.1, h.2]
    rw [digits_add _ (by decide) _ _ (hl _ List.mem_cons_self) (by tauto)]
    obtain ⟨v, hv⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    exact ⟨v, by simp [hv]⟩

theorem block_iff {m x : ℕ} :
    Block m x ↔ List.IsInfix (dstr m) (dstr x) := by
  unfold dstr
  constructor
  · rintro ⟨t,r,rfl⟩
    rw [block_value]
    have h := digitPref (l := ((digits 10 x).drop t).take r)
      (fun _ hy => digits_lt_base (by decide)
        (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
    obtain ⟨v,hv⟩ := h
    refine ⟨(((digits 10 x).drop t).drop r).reverse ++ v.reverse,
      ((digits 10 x).take t).reverse, ?_⟩
    apply List.reverse_injective
    simp only [List.reverse_append, List.reverse_reverse]
    rw [← List.append_assoc _ v, hv, List.take_append_drop, List.take_append_drop]
  · rintro ⟨l,r,h⟩
    have h' := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_reverse, List.append_assoc] at h'
    refine ⟨r.reverse.length, (digits 10 m).length, ?_⟩
    rw [block_value, ← h']
    simp [ofDigits_digits]
end Shannon
end
end

/- Seq -/
section
open OMA.S_oeis_a369899 Filter Topology
noncomputable section
namespace Shannon

def hist : ℕ → List ℕ
| 0 => []
| 1 => [1]
| k+2 => terms k

def addn : ℕ → ℕ
| 0 => 1
| 1 => 2
| k+2 => OMA.S_oeis_a369899.next (terms k)

def pre (n : ℕ) := (hist n).sum

theorem hist_step (n : ℕ) : hist (n+1) = addn n :: hist n := by
  rcases n with _ | _ | n <;> rfl

theorem hist_len (n : ℕ) : (hist n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hist_step, ih]

theorem hist_mem (m n : ℕ) : m ∈ hist n ↔ ∃ j < n, addn j = m := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    rw [hist_step, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun e => ⟨n, by omega, e.symm⟩)
      (fun ⟨i,hi,he⟩ => ⟨i, by omega, he⟩), fun ⟨i,hi,he⟩ => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact .inl he.symm
      · exact .inr ⟨i, lt, he⟩⟩

theorem pre_step (n : ℕ) : pre (n+1) = pre n + addn n := by
  simp [pre, hist_step, Nat.add_comm]

theorem hist_lt (n : ℕ) (hn : 2 ≤ n) : 0 < pre n ∧ ∀ y ∈ hist n, y < pre n := by
  induction n, hn using Nat.le_induction with
  | base =>
    change 0 < 3 ∧ ∀ y ∈ [2,1], y < 3
    simp
  | succ n hn ih =>
    rw [pre_step, hist_step]
    refine ⟨by omega, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · omega
    · have := ih.2 y h
      omega

def cand (l : List ℕ) (m : ℕ) :=
  0 < m ∧ m ∉ l ∧ List.IsInfix (dstr m) (dstr l.sum)

theorem minstep (n : ℕ) (hn : 2 ≤ n) : IsLeast {m | cand (hist n) m} (addn n) := by
  have eq : addn n = sInf {m | cand (hist n) m} := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    rfl
  rw [eq]
  have h := hist_lt n hn
  refine ⟨Nat.sInf_mem ?_, fun _ hz => Nat.sInf_le hz⟩
  exact ⟨pre n,h.1,fun hh => lt_irrefl _ (h.2 _ hh),⟨[], [], by simp [pre]⟩⟩

theorem lookup (n : ℕ) : a (n+1) = addn n := by
  change (hist (n+3)).reverse.getD n 0 = _
  rw [hist_step, hist_step, hist_step]
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.getD]
  rw [List.getElem?_append_right (by simp [hist_len])]
  simp [hist_len]

theorem add_pos (n : ℕ) : 0 < addn n := by
  by_cases hn : 2 ≤ n
  · exact (minstep n hn).1.1
  interval_cases n <;> decide

theorem add_inj : Function.Injective addn := by
  have h : ∀ i j, i < j → addn i ≠ addn j := by
    intro i j hij
    by_cases hj : 2 ≤ j
    · exact fun e => (minstep j hj).1.2.1 ((hist_mem _ j).mpr ⟨i,hij,e⟩)
    have ei : i = 0 := by omega
    have ej : j = 1 := by omega
    rw [ei,ej]
    decide
  intro i j e
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (h i j lt e).elim
  · exact eq
  · exact (h j i gt e.symm).elim

theorem done (hs : ∀ m, 0 < m → ∃ i, addn i = m) :
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) hi
    · simp at hi
    change 1 ≤ a (i+1)
    rw [lookup]
    exact add_pos i
  · intro i hi j hj h
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [lookup,lookup] at h
    rw [add_inj h]
  · intro m hm
    obtain ⟨i,hi⟩ := hs m hm
    exact ⟨i+1, Nat.succ_pos _, (lookup i).trans hi⟩
end Shannon
end
end

/- Bound -/
section
open OMA.S_oeis_a369899 Filter Topology
noncomputable section
namespace Shannon

instance (l : List ℕ) (m : ℕ) : Decidable (cand l m) := by
  unfold cand
  infer_instance

def validate (l : List ℕ) : List ℕ → Bool
  | [] => decide (100 ≤ l.sum ∧ ∀ m ∈ l, 10 * (m+1) ≤ l.sum)
  | v :: rest =>
    decide (cand l v ∧ ∀ k ∈ List.range v, ¬cand l k) && validate (v::l) rest

def cert : List ℕ :=
  [3,6,12,4,8,36,7,9,88,17,19,21,23,5,26,28,15,30,60,20,40,48,52,58,38,67,43,78,64]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prefix_ok : validate [2,1] cert = true := by decide +kernel

def safe (n : ℕ) := 100 ≤ pre n ∧ ∀ m ∈ hist n, 10 * (m+1) ≤ pre n

theorem valid_safe {n} (hn : 2 ≤ n) {l} (hv : validate (hist n) l = true) :
    safe (n+l.length) := by
  induction l generalizing n with
  | nil =>
    simpa [safe, pre, validate] using hv
  | cons a l ih =>
    simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at hv
    have e : addn n = a := by
      have g := minstep n hn
      exact (g.2 hv.1.1).eq_or_lt.resolve_right fun lt =>
        hv.1.2 _ (List.mem_range.mpr lt) g.1
    have h := ih (n:=n+1) (by omega) (by rw [hist_step, e]; exact hv.2)
    rw [List.length_cons, show n+(l.length+1)=n+1+l.length by omega]
    exact h

theorem bound_step {n : ℕ} (hn : 2 ≤ n) (h : safe n) :
    10 * addn n ≤ pre n ∧ safe (n+1) := by
  have ha := minstep n hn
  obtain ⟨hs, hm⟩ := h
  have hq : pre n / 10 ∉ hist n := by
    intro mem
    have := hm _ mem
    omega
  have hv : Block (pre n / 10) (pre n) :=
    ⟨1,(Nat.digits 10 (pre n / 10)).length, by
      rw [pow_one,Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (by decide : 1 < 10))]⟩
  have hle : addn n ≤ pre n / 10 := ha.2 ⟨by omega, hq,block_iff.mp hv⟩
  refine ⟨by omega, ?_⟩
  unfold safe
  rw [pre_step,hist_step]
  refine ⟨by omega,fun m mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | p
  · omega
  · have := hm m p
    omega

theorem greedy : Greedy pre addn where
  start := rfl
  pos := add_pos
  succ := pre_step
  inj := add_inj
  mem n hn := block_iff.mpr (minstep n hn).1.2.2
  small n hn m hp hb hm := by
    rw [← hist_mem]
    by_contra h
    exact hm.not_ge ((minstep n hn).2 ⟨hp,h,block_iff.mp hb⟩)
  bound := by
    have h : safe 31 := valid_safe (n:=2) (l:=cert) (by decide) prefix_ok
    filter_upwards [eventually_ge_atTop 31] with n hn
    refine (bound_step (n:=n) (by omega) ?_).1
    induction n, hn using Nat.le_induction with
    | base => exact h
    | succ n _ ih => exact (bound_step (by omega) ih).2

end Shannon
end
end

/- Proof -/
section
open Filter Topology
noncomputable section
namespace Shannon

theorem exhausted {S A : ℕ → ℕ} (g : Greedy S A) : ∀ m, 0 < m → ∃ i, A i = m := by
  intro m hm
  by_contra missing
  have av := g.avoid hm missing
  obtain ⟨j,H,L,sc⟩ := exists_limit g g.links av
  have W := L.world g av sc
  have I : Rot.Starts H := fun x hx hp hr ht =>
    W.start_isolated hx hp (W.no_fromR x hx hp hr ht)
  have nc := Rot.noCarry g L W I
  have sp : ∀ x ∈ H, 0 < x → ¬Irrational x → ¬TermD x → FromL H x →
      ∃ k p : ℕ, 0 < p ∧ Int.fract (x*10^k)*(10^p-1)=9 := by
    intro x hx hp hr ht hl
    obtain ⟨k,p,d,hp',hd,hu,e⟩ := W.sparse_left hp hr ht hl
    have h := W.nine (Rot.dyadic g L W I) x hx hp hr ht k p d hp' hd hu e
    exact ⟨k,p,hp',by simpa only [h,Nat.cast_ofNat] using e⟩
  have left := W.no_left (W.not_term_left (W.noLeftOne sp nc)) sp (Zoom.exact_pair W)
  have one := W.one left W.rational (W.anti nc)
  have hd : ((1:ℕ):ℝ) ∈ H := by simpa using one
  have nine := (W.complement left (d:=1) (by decide) (by decide) hd).1
  have ha : FromR H 1 := by
    simpa using (W.complement left (d:=9) (by decide) (by decide) nine).2
  exact g.finish L W I ha (by simpa using W.prev_digit left (by decide) (by decide) hd)

end Shannon
end

theorem OMA.solution : type_of% @OMA.S_oeis_a369899.main := by
  exact Shannon.done (Shannon.exhausted Shannon.greedy)
end
