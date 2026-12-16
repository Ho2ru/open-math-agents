import OMAStatements.S_oeis_a281256

-- OEIS A281256, the conjecture of Peter Munn on runs in Sean A. Irvine's A270877.
-- Credit: @Ho2ru. Statement formalized by @max-otc.
-- The survivor recursion and the use of Nat.nth build on @saphitv's singleton
-- argument (desk notes 671993 and 671995). See also notes 959135 and 2449000
-- on parent divisors and runs. Full proof outline in notes 2748000 to 2748046.
--
-- We first prove logarithmic sparsity by a Hilbert space argument using
-- multipliers free of small prime factors. A sieve in three variables then
-- bounds simultaneous collisions from large divisors. Finally we choose
-- progressions on which the two ends are struck and every interior term
-- survives, and enumerate the resulting maximal runs.

-- Log281Mean
section

open Finset Real Filter Topology
namespace Log281

def Bdd (f : ℕ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C

lemma Bdd.add {f g : ℕ → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun n => f n + g n) := by
  obtain ⟨c,hc,h⟩ := hf
  obtain ⟨d,hd,k⟩ := hg
  exact ⟨c+d,add_nonneg hc hd,fun i => (abs_add_le ..).trans (add_le_add (h i) (k i))⟩

lemma Bdd.mul {f g : ℕ → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun n => f n * g n) := by
  obtain ⟨c,hc,h⟩ := hf
  obtain ⟨d,hd,k⟩ := hg
  exact ⟨c*d,mul_nonneg hc hd,fun i => by
    rw [abs_mul];exact mul_le_mul (h i) (k i) (abs_nonneg _) hc⟩

lemma bdd_const (a : ℝ) : Bdd (fun _ => a) := ⟨|a|,abs_nonneg _,fun _ => le_rfl⟩

noncomputable def space : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | Bdd f}
  add_mem' := fun hf hg => Bdd.add hf hg
  zero_mem' := bdd_const 0
  smul_mem' := fun r _ h => (bdd_const r).mul h

noncomputable def wt (N : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ Icc 1 N, f k / k

noncomputable def av (N : ℕ) (f : ℕ → ℝ) :=
  wt N f / (harmonic N:ℝ)

lemma av_bound (N : ℕ) {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ n, |f n| ≤ c) : |av N f| ≤ c := by
  by_cases hN : N = 0
  · simpa [hN,av,wt] using hc
  have hn : 0 < (harmonic N:ℝ) := by
    have h := log_add_one_le_harmonic N
    exact (log_pos (by exact_mod_cast (by omega : 1 < N+1))).trans_le h
  rw [av,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  simp only [wt,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,mul_sum]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply sum_le_sum
  intro i _
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hf i) (by positivity)

noncomputable def mean (l : Ultrafilter ℕ) (f : ℕ → ℝ) :=
  limUnder (l:Filter ℕ) (fun N => av N f)

lemma av_lim (l : Ultrafilter ℕ) {f : ℕ → ℝ} (hf : Bdd f) :
    Tendsto (fun N => av N f) (l:Filter ℕ) (𝓝 (mean l f)) := by
  obtain ⟨c,hc,h⟩ := hf
  obtain ⟨b,_,hb⟩ := (isCompact_Icc (a:=-c) (b:=c)).ultrafilter_le_nhds'
    (l.map (fun N => av N f)) (by
      change {n | av n f ∈ Set.Icc (-c) c} ∈ (l:Filter ℕ)
      exact Eventually.of_forall fun n => abs_le.mp (av_bound n hc h))
  have hx : Tendsto (fun N => av N f) (l:Filter ℕ) (𝓝 b) := hb
  rwa [mean,hx.limUnder_eq]

lemma mean_add (l : Ultrafilter ℕ) {f g : ℕ → ℝ} (hf : Bdd f) (hg : Bdd g) :
    mean l (fun n => f n + g n) = mean l f + mean l g := by
  apply tendsto_nhds_unique (av_lim _ (hf.add hg))
  simpa only [av,wt,add_div,sum_add_distrib] using (av_lim l hf).add (av_lim l hg)

lemma mean_mul (l : Ultrafilter ℕ) (a : ℝ) {f : ℕ → ℝ} (hf : Bdd f) :
    mean l (fun n => a * f n) = a * mean l f := by
  apply tendsto_nhds_unique (av_lim _ ((bdd_const a).mul hf))
  simpa only [av,wt,mul_div_assoc,← mul_sum] using (av_lim l hf).const_mul a

lemma mean_mono (l : Ultrafilter ℕ) {f g : ℕ → ℝ} (hf : Bdd f) (hg : Bdd g)
    (h : ∀ n, f n ≤ g n) : mean l f ≤ mean l g := by
  apply le_of_tendsto_of_tendsto' (av_lim l hf) (av_lim l hg)
  intro N
  apply div_le_div_of_nonneg_right _ (by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]; positivity)
  exact sum_le_sum fun i _ => div_le_div_of_nonneg_right (h i) (by positivity)

lemma mean_const {l : Ultrafilter ℕ} (hl : (l:Filter ℕ) ≤ atTop) (c : ℝ) :
    mean l (fun _ => c) = c := by
  apply tendsto_nhds_unique (av_lim _ (bdd_const c))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_ge_atTop 1).filter_mono hl] with N hN
  have hn : 0 < (harmonic N : ℝ) :=
    (log_pos (by exact_mod_cast (by omega : 1 < N+1))).trans_le (log_add_one_le_harmonic N)
  change c = av N (fun _ => c)
  rw [av,eq_div_iff hn.ne']
  simp only [wt,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    mul_sum,div_eq_mul_inv]

end Log281

end

-- Log281Shift
section

open Real Filter Finset Topology
namespace Log281

lemma mean_approx {l : Ultrafilter ℕ} (hl : (l:Filter ℕ) ≤ atTop)
    {f g : ℕ → ℝ} (hf : Bdd f) (hg : Bdd g) (C : ℝ)
    (hc : ∀ᶠ N : ℕ in atTop, |wt N f - wt N g| ≤ C) :
    mean l f = mean l g := by
  have ht : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun n => log_add_one_le_harmonic n)
    simp only [Nat.cast_succ]
    apply Real.tendsto_log_atTop.comp (f:=fun n : ℕ => (n:ℝ)+1)
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h0 := (tendsto_const_nhds (x:=C)).div_atTop (ht.mono_left hl)
  have h₁ := ((av_lim l hf).sub (av_lim l hg)).abs
  have h₂ : |mean l f - mean l g| ≤ 0 := by
    apply le_of_tendsto_of_tendsto h₁ h0
    filter_upwards [hc.filter_mono hl, (ht.eventually (eventually_gt_atTop 0)).filter_mono hl]
      with N hn h
    change |av N f - av N g| ≤ C / _
    rw [av,av,← sub_div,abs_div,abs_of_pos h]
    exact div_le_div_of_nonneg_right hn h.le
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h₂)

lemma wt_succ (N : ℕ) (f : ℕ → ℝ) :
    wt (N+1) f = wt N f + f (N+1) / ((N:ℝ)+1) := by
  simp only [wt,sum_Icc_succ_top (by omega : 1 ≤ N+1),Nat.cast_add,Nat.cast_one]

lemma mean_event {l : Ultrafilter ℕ} (hl : (l:Filter ℕ) ≤ atTop)
    {f g : ℕ → ℝ} (hf : Bdd f) (hg : Bdd g) (h : ∀ᶠ i in atTop, f i = g i) :
    mean l f = mean l g := by
  obtain ⟨N,hn⟩ := eventually_atTop.1 h
  apply mean_approx hl hf hg |wt N f - wt N g|
  filter_upwards [eventually_ge_atTop N] with M hM
  induction M, hM using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rwa [wt_succ,wt_succ,hn _ (by omega),add_sub_add_right_eq_sub]

lemma mean_shift {l : Ultrafilter ℕ} (hl : (l:Filter ℕ) ≤ atTop)
    {f : ℕ → ℝ} (hf : Bdd f) :
    mean l (fun n => f (n+1)) = mean l f := by
  obtain ⟨C,hC,H⟩ := hf
  have aux (N : ℕ) : |wt N (fun n => f (n+1)) - wt (N+1) f| ≤
      2*C - C/((N:ℝ)+1) := by
    induction N with
    | zero =>
      rw [wt_succ]
      simpa [wt,two_mul] using H 1
    | succ i ih =>
      rw [wt_succ, wt_succ (i+1),add_sub_add_comm]
      apply le_trans (abs_add_le ..)
      simp only [Nat.cast_succ]
      rw [← mul_one_div (f (i+1+1)) ((i:ℝ)+1), ← mul_one_div (f (i+1+1)) ((i:ℝ)+1+1),
        ← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr
          (one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1) (by linarith :
           (i:ℝ)+1 ≤ (i:ℝ)+1+1)))]
      refine (add_le_add ih (mul_le_mul_of_nonneg_right (H _) (sub_nonneg.mpr
        (one_div_le_one_div_of_le (by positivity) (by linarith))))).trans ?_
      exact le_of_eq (by ring)
  refine mean_approx hl ⟨C,hC,fun i => H _⟩ ⟨C,hC,H⟩ (2*C) (Eventually.of_forall fun n => ?_)
  have h := aux n
  rw [wt_succ n f,sub_add_eq_sub_sub] at h
  have h' := abs_sub_le (wt n (fun i => f (i+1)) - wt n f) (f (n+1) / ((n:ℝ)+1)) 0
  rw [sub_zero,sub_zero,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)] at h'
  linarith [div_le_div_of_nonneg_right (H (n+1)) (by positivity : 0 ≤ (n:ℝ)+1)]

end Log281

end

-- Log281Scale
section

open Real Filter Finset Topology
namespace Log281

noncomputable def divpart (r : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  if r ∣ n then (r:ℝ)* f n else 0

lemma Bdd.divpart {f : ℕ → ℝ} (hf : Bdd f) (r : ℕ) : Bdd (Log281.divpart r f) := by
  obtain ⟨C,hc,h⟩ := hf
  refine ⟨r*C,by positivity,fun n => ?_⟩
  rw [Log281.divpart]
  split
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h n) (by positivity)
  · rw [abs_zero];positivity

lemma wt_scale (f : ℕ → ℝ) {r : ℕ} (hr : 0 < r) (N : ℕ) :
    wt (r*N) (divpart r f) = wt N (fun n => f (r*n)) := by
  simp only [wt,divpart,ite_div,zero_div,← sum_filter]
  symm
  apply sum_bij (fun n _ => r*n)
  · intro n hn
    obtain ⟨h,k⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr h, Nat.mul_le_mul_left r k⟩,dvd_mul_right r _⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hr h
  · intro n hn
    obtain ⟨h,k⟩ := mem_filter.mp hn
    obtain ⟨b,rfl⟩ := k
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact ⟨b,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,le_of_mul_le_mul_left hu hr⟩,rfl⟩
  · intro n _
    rw [Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (r:ℝ) ≠ 0)]

lemma wt_tail {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ n, |f n| ≤ C)
    {r N : ℕ} (hr : 0 < r) (hn : 0 < N) :
    |wt (r*N) f - wt N f| ≤ r*C := by
  have he : Icc 1 N ⊆ Icc 1 (r*N) := Icc_subset_Icc_right (Nat.le_mul_of_pos_left N hr)
  let D := Icc 1 (r*N) \ Icc 1 N
  have hd : D.card ≤ r*N := by
    apply le_trans (card_le_card (sdiff_subset : D ⊆ Icc 1 (r*N)))
    simp
  have ha : 0 < (N:ℝ) := by positivity
  rw [wt,wt,← sum_sdiff_eq_sub he]
  apply le_trans (abs_sum_le_sum_abs ..)
  calc
    _ ≤ ∑ _i ∈ D, C/N := by
      refine sum_le_sum (fun i hi => ?_)
      have hx := (mem_Icc.mp (mem_sdiff.mp hi).1).1
      have hle : N ≤ i := le_of_not_ge
        (fun h => (mem_sdiff.mp hi).2 (mem_Icc.mpr ⟨hx,h⟩))
      rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ i)]
      exact (div_le_div_of_nonneg_right (hf i) (by positivity : (0:ℝ) ≤ i)).trans
        (div_le_div_of_nonneg_left hc ha (by exact_mod_cast hle))
    _ ≤ r*C := by
      rw [sum_const,nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right
        (show (D.card:ℝ) ≤ (r:ℝ)*N by exact_mod_cast hd) (by positivity : 0 ≤ C/N))
      exact le_of_eq (by field_simp)

lemma mean_scale {l : Ultrafilter ℕ} (hl : (l:Filter ℕ) ≤ atTop)
    {f : ℕ → ℝ} (hf : Bdd f) {r : ℕ} (hr : 0 < r) :
    mean l (divpart r f) = mean l (fun n => f (r*n)) := by
  have h := hf.divpart r
  obtain ⟨C,hc,h'⟩ := h
  obtain ⟨B,hb,hf'⟩ := hf
  apply mean_approx hl ⟨C,hc,h'⟩ ⟨B,hb,fun n => hf' _⟩ (r*C)
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [← wt_scale f hr N,abs_sub_comm]
  exact wt_tail hc h' hr hn

end Log281

end

-- Log281Hub
section

open UniformSpace
open scoped RealInnerProductSpace
namespace Log281

lemma realize {F : Type} [AddCommGroup F] [Module ℝ F]
    (ip : PreInnerProductSpace.Core ℝ F) (shift : F →ₗ[ℝ] F)
    (hi : ∀ x, ip.inner (shift x) (shift x) = ip.inner x x) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (f : F →ₗ[ℝ] E) (U : E →ₗᵢ[ℝ] E),
      (∀ x y, ⟪f x,f y⟫ = ip.inner x y) ∧ (∀ x, U (f x) = f (shift x)) := by
  let _ : PreInnerProductSpace.Core ℝ F := ip
  let _ : SeminormedAddCommGroup F := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℝ)
  let _ : InnerProductSpace ℝ F := InnerProductSpace.ofCore ip
  have norm_eq (x : F) : ‖shift x‖ = ‖x‖ := by
    change Real.sqrt (ip.inner (shift x) (shift x)) = Real.sqrt (ip.inner x x)
    rw [hi]
  let A : F →ₗᵢ[ℝ] F := ⟨shift, norm_eq⟩
  let T : Completion F →L[ℝ] Completion F := A.toContinuousLinearMap.completion
  have ht (x : F) : T x = (shift x : Completion F) :=
    ContinuousLinearMap.completion_apply_coe A.toContinuousLinearMap x
  have ht' (v : Completion F) : ‖T v‖ = ‖v‖ := by
    refine Completion.induction_on v ?_ ?_
    · exact isClosed_eq T.continuous.norm continuous_norm
    · intro x
      rw [ht,Completion.norm_coe,Completion.norm_coe,norm_eq]
  let U : Completion F →ₗᵢ[ℝ] Completion F := ⟨T.toLinearMap,ht'⟩
  refine ⟨Completion F,inferInstance,inferInstance,inferInstance,
    (Completion.toComplₗᵢ : F →ₗᵢ[ℝ] Completion F).toLinearMap,U,?_,ht⟩
  exact fun x y => Completion.inner_coe x y

end Log281

end

-- Log281Defs
section

open Finset Filter Topology
open scoped RealInnerProductSpace Classical
namespace Log281

noncomputable def ks (L z Y : ℕ) := (Ico Y (Y+Y)).filter fun k =>
  ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ 1+L*k

def Decay {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E →ₗᵢ[ℝ] E) (G : E) : Prop :=
  ∀ d : ℕ, 0 < d → Tendsto
    (fun n : ℕ => (n:ℝ)⁻¹ • ∑ i ∈ range n, (U^(d*i)) G) atTop (𝓝 0)

def Disp : Prop :=
  ∀ L : ℕ, 0 < L → 2 ∣ L → ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, 1 ≤ A ∧
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (U : E →ₗᵢ[ℝ] E) (G : E) (c : ℕ), ‖G‖ ≤ 1 → Decay U G → 0 < c →
      ∀ᶠ z : ℕ in atTop, ∀ Y : ℕ, z^A ≤ Y →
        (Y:ℝ) ≤ 32 * Real.log z * (ks L z Y).card ∧
        ‖∑ k ∈ ks L z Y, (U^(c*k)) G‖ ≤ ε * (ks L z Y).card

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Data (U : E →ₗᵢ[ℝ] E) (one : E) (A : ℕ → E) : Prop where
  unit : ‖one‖ = 1
  fixed : U one = one
  bound : ∀ a, ‖A a‖ ≤ 1
  pos : 0 < ⟪A 1, one⟫
  excl : ∀ a k w : ℕ, 0 < a → 1 < k → k = 1+2*a*w →
    ⟪A (a*k), (U^w) (A a)⟫ = 0

def Mix (U : E →ₗᵢ[ℝ] E) (one : E) (A : ℕ → E) : Prop :=
  ∀ a L : ℕ, 0 < a → 0 < L → 2 ∣ L → ∀ ε : ℝ, 0 < ε →
    ∀ B : Finset (ℕ × E), (∀ b ∈ B, 0 < b.1 ∧ ‖b.2‖ ≤ 1 ∧ Decay U b.2) →
    ∃ (K : Finset ℕ) (w : ℕ → ℝ),
      (∀ k ∈ K, 0 < k ∧ 0 ≤ w k) ∧ (∑ k ∈ K, w k) = 1 ∧
      (∑ k ∈ K, w k * |⟪A (a*(1+L*k)),one⟫ - ⟪A a,one⟫|) ≤ ε ∧
      ∀ b ∈ B, ‖∑ k ∈ K, w k • ((U^(b.1*k)) b.2)‖ ≤ ε

structure Cov (one : E) (A D : ℕ → E) : Prop where
  gram : ∀ r s : ℕ, 0 < r → 0 < s → ⟪D r,D s⟫ = (r.gcd s : ℝ) - 1
  diff : ∀ a r : ℕ, 0 < r → ⟪A a,D r⟫ = ⟪A (a*r),one⟫ - ⟪A a,one⟫

end Log281

end

-- Log281Core
section

open Filter Finset Topology
open scoped RealInnerProductSpace Classical
namespace Log281

noncomputable abbrev form {l : Ultrafilter ℕ} (hl : (l:Filter ℕ) ≤ atTop) :
    PreInnerProductSpace.Core ℝ space where
  inner x y := mean l (fun n => x.val n * y.val n)
  conj_inner_symm x y := by
    change mean l (fun n => y.val n*x.val n) = _
    exact congrArg (mean l) (funext fun _ => mul_comm ..)
  re_inner_nonneg x := by
    change 0 ≤ mean l (fun n => x.val n * x.val n)
    have hx : Bdd x.val := x.property
    rw [← mean_const hl 0]
    exact mean_mono l (bdd_const _) (hx.mul hx) fun _ => mul_self_nonneg _
  add_left x y z := by
    have hx : Bdd x.val := x.property
    have hy : Bdd y.val := y.property
    have hz : Bdd z.val := z.property
    change mean l (fun n => (x.val n+y.val n)*z.val n) = _
    simp only [add_mul]
    exact mean_add l (hx.mul hz) (hy.mul hz)
  smul_left x y r := by
    have hx : Bdd x.val := x.property
    have hy : Bdd y.val := y.property
    change mean l (fun n => r*x.val n*y.val n) = _
    simp only [mul_assoc]
    exact mean_mul l r (hx.mul hy)

noncomputable def shift : space →ₗ[ℝ] space where
  toFun x := ⟨fun n => x.val (n+1),by
    obtain ⟨C,hc,h⟩ := (show Bdd x.val from x.property)
    exact ⟨C,hc,fun i => h _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma form_eq {l : Ultrafilter ℕ} (hl : (l:Filter ℕ) ≤ atTop) (x y : space) :
    (form hl).inner x y = mean l (fun n => x.val n * y.val n) := rfl

lemma form_shift {l : Ultrafilter ℕ} (hl : (l:Filter ℕ) ≤ atTop) (x : space) :
    (form hl).inner (shift x) (shift x) = (form hl).inner x x := by
  let f : ℕ → ℝ := fun n => x.val n * x.val n
  have hx : Bdd x.val := x.property
  have hd : Bdd f := hx.mul hx
  have h : (fun n => (shift x).val n * (shift x).val n) = (fun n => f (n+1)) :=
    funext (fun n => rfl)
  exact (form_eq hl (shift x) (shift x)).trans
    ((congrArg (mean l) h).trans ((mean_shift hl hd).trans (form_eq hl x x).symm))

lemma model {l : Ultrafilter ℕ} (hl : (l:Filter ℕ) ≤ atTop) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (f : space →ₗ[ℝ] E) (U : E →ₗᵢ[ℝ] E),
      (∀ x y : space, ⟪f x,f y⟫ = mean l (fun n => x.val n * y.val n)) ∧
      (∀ x, U (f x) = f (shift x)) := by
  obtain ⟨E,n,i,c,f,U,h,k⟩ := realize (form hl) shift (form_shift hl)
  exact ⟨E,n,i,c,f,U,fun x y => (h x y).trans (form_eq hl x y),k⟩

lemma iter {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : space →ₗ[ℝ] E} {U : E →ₗᵢ[ℝ] E}
    (hu : ∀ x, U (f x) = f (shift x)) (x : space) (w : ℕ) :
    ∃ y : space, (U^w) (f x) = f y ∧ ∀ n, y.val n = x.val (n+w) := by
  induction w with
  | zero => exact ⟨x,rfl,fun _ => rfl⟩
  | succ w ih =>
    obtain ⟨y,h,k⟩ := ih
    refine ⟨shift y,?_,fun n => ?_⟩
    · rw [pow_succ']
      change U ((U^w) (f x)) = _
      rw [h,hu]
    · change y.val (n+1) = _
      rw [k,show n+1+w = n+(w+1) by omega]

noncomputable def one : space := ⟨fun _ => 1,bdd_const 1⟩
noncomputable def ind (S : ℕ → Prop) (a : ℕ) : space :=
  ⟨fun n => if S (a*n) then 1 else 0,⟨1,zero_le_one,fun n => by dsimp only; split <;> norm_num⟩⟩

end Log281

end

-- Log281Cov
section

open Filter Finset Topology
open scoped RealInnerProductSpace Classical
namespace Log281

noncomputable def dv (r : ℕ) : space :=
  ⟨divpart r (fun _ => 1),(bdd_const 1).divpart r⟩

lemma dv_val (r n : ℕ) : (dv r).val n = if r ∣ n then (r:ℝ) else 0 := by
  simp [dv,divpart]

lemma dv_mul (r s n : ℕ) : (dv r).val n * (dv s).val n =
    divpart (r.lcm s) (fun _ => (r.gcd s:ℝ)) n := by
  simp only [dv_val,divpart,Nat.lcm_dvd_iff]
  by_cases hr : r ∣ n
  · by_cases hs : s ∣ n
    · simp only [hr,hs,if_true,and_self]
      rw [mul_comm (r.lcm s:ℝ)]
      exact_mod_cast (Nat.gcd_mul_lcm r s).symm
    · simp [hs]
  · simp [hr]

variable {l : Ultrafilter ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : space →ₗ[ℝ] E}

lemma i_one (hf : ∀ x y : space, ⟪f x,f y⟫ = mean l (fun n => x.val n * y.val n))
    (x : space) : ⟪f x,f one⟫ = mean l x.val := by
  rw [hf]
  exact congrArg (mean l) (funext fun _ => mul_one _)

lemma i_dv (hf : ∀ x y : space, ⟪f x,f y⟫ = mean l (fun n => x.val n * y.val n))
    (hl : (l:Filter ℕ) ≤ atTop) (x : space) {r : ℕ} (hr : 0 < r) :
    ⟪f x,f (dv r)⟫ = mean l (fun n => x.val (r*n)) := by
  rw [hf,← mean_scale hl (show Bdd x.val from x.property) hr]
  apply congrArg (mean l)
  funext n
  rw [dv_val,divpart]
  split <;> simp [mul_comm]

lemma i_unit (hf : ∀ x y : space, ⟪f x,f y⟫ = mean l (fun n => x.val n * y.val n))
    (hl : (l:Filter ℕ) ≤ atTop) : ⟪f one,f one⟫ = 1 :=
  (i_one hf one).trans (mean_const hl 1)

lemma covariance (hf : ∀ x y : space, ⟪f x,f y⟫ = mean l (fun n => x.val n * y.val n))
    (hl : (l:Filter ℕ) ≤ atTop) (S : ℕ → Prop) :
    Cov (f one) (fun a => f (ind S a)) (fun r => f (dv r) - f one) := by
  have h₁ {r : ℕ} (hr : 0 < r) : ⟪f one,f (dv r)⟫ = 1 :=
    (i_dv hf hl one hr).trans (mean_const hl 1)
  constructor
  · intro r s hr hs
    have h₂ : ⟪f (dv r),f (dv s)⟫ = (r.gcd s:ℝ) := by
      rw [hf]
      have h := mean_scale hl (bdd_const (r.gcd s:ℝ)) (Nat.lcm_pos hr hs)
      exact (congrArg (mean l) (funext (dv_mul r s))).trans (h.trans (mean_const hl _))
    rw [inner_sub_left,inner_sub_right,inner_sub_right,h₂,h₁ hs,i_unit hf hl,
      real_inner_comm (f one),h₁ hr]
    ring
  · intro a r hr
    rw [inner_sub_right,i_dv hf hl _ hr,i_one hf (ind S (a*r))]
    congr 1
    apply congrArg (mean l)
    funext n
    simp [ind,mul_assoc]

end Log281

end

-- Local281Defs
section

namespace Local281

def H (h : ℤ) : ℤ := 1047808*h - 141969798

def V (a : ℕ) (h : ℤ) : ℤ :=
  2^(4*a+2)*H h - (2^(4*a+2)*(2^(4*a+2)-1))/2

def D (a : ℕ) : ℤ := 2^(8+(4*a+2))*4093

def num (y : ℤ) (a J : ℕ) : ℤ :=
  y + (J:ℤ)*((J:ℤ)-1)/2 - (J:ℤ)*V a 0

def ok (p a : ℕ) (h : ℤ) : Prop :=
  ¬ (p:ℤ) ∣ 2*h-255 ∧ ¬ (p:ℤ) ∣ 2*h-15 ∧ ¬ (p:ℤ) ∣ 32*h-243 ∧
  ¬ (p:ℤ) ∣ 2*H h-2^(4*a+2)+1

theorem V_affine (a : ℕ) (h : ℤ) : V a h = V a 0 + D a * h := by
  unfold V H D
  rw [pow_add 2 8]
  ring

end Local281

end

-- Joint281Defs
section

namespace Joint281
open Local281

def ev (f : ℤ × ℤ) (t : ℤ) : ℤ := f.1 * t + f.2

def Represented (S : Finset (ℤ × ℤ)) (f : ℤ → ℤ) : Prop :=
  ∃ g ∈ S, ∀ t : ℤ, ev g t = f t

def C (k : ℕ) : ℤ := (k : ℤ) * ((k : ℤ) - 1) / 2

def HasStrike (S : Finset (ℤ × ℤ)) (N : ℤ × ℤ) (k : ℕ) (l : ℤ) : Prop :=
  ∃ a J : ℕ, 2 ≤ J ∧ ∃ h : ℤ × ℤ, 0 < h.1 ∧
    (∀ t : ℤ, ev N t + l = (k : ℤ) * ((J : ℤ) * V a (ev h t) - C J)) ∧
    Represented S (fun t => 2 * ev h t - 255) ∧
    Represented S (fun t => 2 * ev h t - 15) ∧
    Represented S (fun t => 32 * ev h t - 243) ∧
    Represented S (fun t => 2 * H (ev h t) - 2^(4*a+2) + 1)

structure Cert (m : ℕ) where
  N : ℤ × ℤ
  c : Fin m → ℕ
  S : Finset (ℤ × ℤ)
  hN : 0 < N.1
  hc : ∀ i, 0 < c i
  hS : ∀ f ∈ S, 0 < f.1
  adm : ∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ f ∈ S, ¬ (p : ℤ) ∣ ev f t
  targets : ∀ i : Fin m, ∃ f ∈ S, ∀ t : ℤ, ev N t + i.val = (c i : ℤ) * ev f t
  left : HasStrike S N 1 (-1)
  right : HasStrike S N 1 m
  period : ∀ (i : Fin m) (k : ℕ), k ∣ 2 * c i → (k : ℤ) ∣ N.1
  hit : ∀ (i : Fin m) (k : ℕ), 2 ≤ k → k ∣ 2 * c i →
    (k : ℤ) ∣ ev N 0 + (i.val + C k) → HasStrike S N k (i.val + C k)

end Joint281

end

-- Large281Defs
section

namespace Large281
open Joint281

def Banned (S : ℕ → Prop) : Prop :=
  ∀ u j : ℕ, 2 ≤ j → j ≤ u → S u → ¬ S (j*u - j*(j-1)/2)

def Sparse (S : ℕ → Prop) : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
    (∑ u ∈ (Finset.Icc 1 x).filter S, (u:ℝ)⁻¹) ≤ ε * Real.log x

def Large (S : ℕ → Prop) : Prop :=
  ∀ F : Finset (ℤ × ℤ), (∀ f ∈ F, 0 < f.1) →
    (∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ f ∈ F, ¬ (p : ℤ) ∣ ev f t) →
    ∀ B T : ℕ, ∃ t : ℕ, T ≤ t ∧
      ∀ f ∈ F, ∀ c : ℕ, 0 < c → c ≤ B → ∀ u j : ℕ, 2 ≤ j → j ≤ u → S u →
      2 * (c:ℤ) * ev f t = (j:ℤ) * (2 * (u:ℤ) + 1 - j) → j ∣ 2*c

end Large281

end

-- Log281Positive
section

open Real Filter Finset Topology
open scoped Classical
namespace Log281

lemma positive {S : ℕ → Prop} (hs : ¬ Large281.Sparse S) :
    ∃ l : Ultrafilter ℕ, (l:Filter ℕ) ≤ atTop ∧ 0 < mean l (ind S 1).val := by
  unfold Large281.Sparse at hs
  obtain ⟨e,h⟩ := not_forall.mp hs
  obtain ⟨he,h⟩ := Classical.not_imp.mp h
  let P (x : ℕ) := e * log x < ∑ u ∈ (Icc 1 x).filter S, (u:ℝ)⁻¹
  have hf : ∃ᶠ x in atTop, P x := by
    intro hk
    exact h (hk.mono fun _ hx => le_of_not_gt hx)
  have hn := frequently_iff_neBot.mp hf
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {n | P n})
  have ha : (l:Filter ℕ) ≤ atTop := hl.trans inf_le_left
  have hb : ∀ᶠ n in (l:Filter ℕ), P n := le_principal_iff.mp (hl.trans inf_le_right)
  refine ⟨l,ha,lt_of_lt_of_le (half_pos he) ?_⟩
  have hx : Bdd (ind S 1).val := (ind S 1).property
  apply ge_of_tendsto (av_lim l hx)
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hb,(ht.eventually (eventually_ge_atTop 1)).filter_mono ha,
    (eventually_gt_atTop 0).filter_mono ha] with n hp hk hn
  have hz : 0 < (harmonic n : ℝ) :=
    (log_pos (by exact_mod_cast (by omega : 1 < n+1))).trans_le (log_add_one_le_harmonic n)
  rw [av,le_div_iff₀ hz]
  have hh : wt n (ind S 1).val = ∑ u ∈ (Icc 1 n).filter S, (u:ℝ)⁻¹ := by
    simp [wt,ind,sum_filter,ite_div]
  rw [hh]
  apply le_trans _ (show e * log n < _ from hp).le
  nlinarith [harmonic_le_one_add_log n]

end Log281

end

-- Log281Data
section

open Filter Finset Topology Large281
open scoped RealInnerProductSpace Classical
namespace Log281

lemma exclude_pair {S : ℕ → Prop} (hs : Banned S)
    {a k w : ℕ} (ha : 0 < a) (hk : 1 < k) (hw : k = 1+2*a*w)
    (n : ℕ) (hn : k ≤ n) (h : S (a*(n+w))) : ¬ S (a*k*n) := by
  have hlo : k ≤ a*(n+w) := (hn.trans (Nat.le_add_right n w)).trans
    (Nat.le_mul_of_pos_left _ ha)
  have he : k*(k-1)/2 = k*a*w := by
    have hh : k-1 = 2*a*w := by omega
    rw [hh, show k*(2*a*w) = k*a*w*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have he' : k*(a*(n+w)) - k*(k-1)/2 = a*k*n := by
    rw [he,show k*(a*(n+w)) = a*k*n+k*a*w by ring,Nat.add_sub_cancel]
  rw [← he']
  exact hs _ _ hk hlo h

lemma ind_val (S : ℕ → Prop) (a n : ℕ) : (ind S a).val n = if S (a*n) then 1 else 0 := rfl

lemma data {l : Ultrafilter ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : space →ₗ[ℝ] E} {U : E →ₗᵢ[ℝ] E}
    (hl : (l:Filter ℕ) ≤ atTop)
    (hf : ∀ x y : space, ⟪f x,f y⟫ = mean l (fun n => x.val n * y.val n))
    (hu : ∀ x, U (f x) = f (shift x))
    {S : ℕ → Prop} (hs : Banned S) (hp : 0 < mean l (ind S 1).val) :
    Data U (f one) (fun a => f (ind S a)) := by
  constructor
  · have ht := i_unit hf hl
    rw [real_inner_self_eq_norm_sq] at ht
    nlinarith [norm_nonneg (f one)]
  · exact hu one
  · intro a
    have h : Bdd (ind S a).val := (ind S a).property
    have hl' : ⟪f (ind S a),f (ind S a)⟫ ≤ 1 := by
      rw [hf,← mean_const hl 1]
      apply mean_mono l (h.mul h) (bdd_const _)
      intro n
      rw [ind_val]
      split <;> norm_num
    rw [real_inner_self_eq_norm_sq] at hl'
    nlinarith
  · rw [i_one hf]; exact hp
  · intro a k w ha hk hw
    obtain ⟨y,he,hy⟩ := iter hu (ind S a) w
    rw [he,hf,← mean_const hl 0]
    have h₁ : Bdd (ind S (a*k)).val := (ind S (a*k)).property
    have h₂ : Bdd y.val := y.property
    apply mean_event hl (h₁.mul h₂) (bdd_const _)
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [hy,ind_val,ind_val]
    by_cases h : S (a*(n+w))
    · rw [if_neg (exclude_pair hs ha hk hw n hn h),zero_mul]
    · rw [if_neg h,mul_zero]

lemma model_of_not_sparse {S : ℕ → Prop} (hs : Banned S) (hn : ¬ Sparse S) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (U : E →ₗᵢ[ℝ] E) (v : E) (A D : ℕ → E),
      Data U v A ∧ Cov v A D := by
  obtain ⟨l,hl,h⟩ := positive hn
  obtain ⟨E,n,i,c,f,U,hf,hu⟩ := model hl
  exact ⟨E,n,i,c,U,_,_,_,data hl hf hu hs h,covariance hf hl S⟩

end Log281

end

-- Log281BandDefs
section

open Finset
open scoped RealInnerProductSpace Classical
namespace Log281

def Rough (z R r : ℕ) : Prop :=
  0 < r ∧ r ≤ z^R ∧ ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ r

def Dyadic : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E →ₗᵢ[ℝ] E) (L : ℕ), 0 < L → 2 ∣ L → ∀ ε : ℝ, 0 < ε →
    ∀ B : Finset (ℕ × E), (∀ b ∈ B, 0 < b.1 ∧ ‖b.2‖ ≤ 1 ∧ Decay U b.2) →
    ∃ (R : ℕ) (C : ℝ), 1 ≤ R ∧ 0 ≤ C ∧
      ∀ Z : ℕ, ∃ (z : ℕ) (K : Finset ℕ) (w : ℕ → ℝ), Z ≤ z ∧
        (∀ k ∈ K, 0 < k ∧ 0 ≤ w k ∧ Rough z R (1+L*k) ∧ w k * (↑(1+L*k : ℕ) : ℝ) ≤ C) ∧
        (∑ k ∈ K, w k) = 1 ∧
        ∀ b ∈ B, ‖∑ k ∈ K, w k • ((U^(b.1*k)) b.2)‖ ≤ ε

end Log281

end

-- Mert281A
section

open Finset Real
namespace Mert281

theorem lsum (x : ℕ) (hx : 2 ≤ x) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ x) :
    ∑ p ∈ P, log (p:ℝ) / p ≤ 2 * log x := by
  let L := Icc 1 x
  have hp : ∀ p ∈ P, (0:ℝ) < p := fun p h => by exact_mod_cast (hP p h).1.pos
  have local1 (m : ℕ) (hm : m ∈ L) :
      ∑ p ∈ P, (if p ∣ m then log (p:ℝ) else 0) ≤ log x := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    rw [← sum_filter]
    have hs : P.filter (· ∣ m) ⊆ m.primeFactors := by
      intro p h
      obtain ⟨h₀,h₁⟩ := mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨(hP p h₀).1, h₁, by omega⟩
    calc
      _ ≤ ∑ p ∈ m.primeFactors, log (p:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hs (fun p h _ =>
          log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp h).1.one_le))
      _ = log (↑(∏ p ∈ m.primeFactors, p) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        exact fun p h => by exact_mod_cast (Nat.mem_primeFactors.mp h).1.ne_zero
      _ ≤ _ := by
        apply Real.log_le_log
        · exact_mod_cast (prod_pos fun p h => (Nat.mem_primeFactors.mp h).1.pos)
        · exact_mod_cast (Nat.le_of_dvd (by omega : 0 < m) (Nat.prod_primeFactors_dvd m)).trans hu
  have local2 (p : ℕ) (h : p ∈ P) :
      (x:ℝ) * (log (p:ℝ) / p) ≤ 2 * ∑ m ∈ L, (if p ∣ m then log (p:ℝ) else 0) := by
    obtain ⟨hp',hpx⟩ := hP p h
    have hpos := hp'.pos
    have hi : (Icc 1 (x / p)).image (p * ·) ⊆ L.filter (p ∣ ·) := by
      intro m hm
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
      obtain ⟨hkl,hku⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hpos hkl, by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hpos).mp hku⟩, dvd_mul_right p k⟩
    have hcard := card_le_card hi
    rw [card_image_of_injective _ (mul_right_injective₀ hp'.ne_zero), Nat.card_Icc] at hcard
    have hd : x ≤ 2 * (L.filter (p ∣ ·)).card * p := by
      have hq := Nat.div_add_mod x p
      have hh := Nat.mod_lt x hpos
      have h1 : 1 ≤ x / p := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hpx)
      have he : 2 * (x / p) ≤ 2 * (L.filter (p ∣ ·)).card := by omega
      have hf := Nat.mul_le_mul_right p he
      nlinarith
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (hp p h)]
    have hf : (x:ℝ) ≤ 2 * ((L.filter (p ∣ ·)).card:ℝ) * p := by exact_mod_cast hd
    have hnon := Real.log_nonneg (by exact_mod_cast hp'.one_le : (1:ℝ) ≤ p)
    nlinarith [mul_le_mul_of_nonneg_right hf hnon]
  have bound := sum_le_sum local1
  have bd := sum_le_sum local2
  rw [← mul_sum,← mul_sum,sum_comm (s:=P) (t:=L)] at bd
  rw [sum_const,nsmul_eq_mul,show L.card = x by simp [L]] at bound
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<x by positivity)
  nlinarith

theorem blocks (y : ℕ) (T : Finset ℕ)
    (h : ∀ p ∈ T, p.Prime ∧ p ≤ y ∧ y < p*p) :
    ∑ p ∈ T, (1:ℝ)/p ≤ 4 := by
  by_cases hx : 2 ≤ y
  · have hy : (0:ℝ) < log y := log_pos (by exact_mod_cast (show 1 < y from hx))
    apply le_of_mul_le_mul_left _ hy
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ T, 2 * (log (p:ℝ) / p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpr,_,hgt⟩ := h p hp
        have h₁ := log_le_log (by positivity : (0:ℝ) < y)
          (show (y:ℝ) ≤ (p:ℝ)^2 by rw [sq];exact_mod_cast hgt.le)
        rw [log_pow] at h₁
        norm_num at h₁
        rw [← mul_div_assoc, mul_one,← mul_div_assoc]
        exact div_le_div_of_nonneg_right h₁ (by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        linarith [lsum y hx T (fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩)]
  · have : T = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
      hx ((h p hp).1.two_le.trans (h p hp).2.1))
    simp [this]

end Mert281

end

-- Mert281B
section

open Finset Real

namespace Mert281

noncomputable def V (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - (p:ℝ)⁻¹)

lemma vpos {P : Finset ℕ} (h : ∀ p ∈ P, p.Prime) : 0 < V P := by
  apply prod_pos
  intro p hp
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (h p hp).one_lt))

lemma vle {P : Finset ℕ} (h : ∀ p ∈ P, p.Prime) : V P ≤ 1 := by
  apply prod_le_one
  · intro p hp
    exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (h p hp).one_lt)).le
  · intro p hp
    exact sub_le_self _ (by positivity)

lemma v_sdiff {P Q : Finset ℕ} (h : Q ⊆ P) : V (P \ Q) * V Q = V P := prod_sdiff h

lemma finite_euler {P D : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hd : ∀ d ∈ D, d ≠ 0 ∧ d.primeFactors ⊆ P) :
    (∑ d ∈ D, (d:ℝ)⁻¹) ≤ (V P)⁻¹ := by
  have he (p : ℕ) (hpp : p.Prime) :
      HasSum (fun n : ℕ => ((p^n:ℕ):ℝ)⁻¹) (1-(p:ℝ)⁻¹)⁻¹ := by
    simpa only [Nat.cast_pow,inv_pow] using
      hasSum_geometric_of_lt_one (by positivity : 0 ≤ (p:ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hpp.one_lt))
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f:=fun n => (n:ℝ)⁻¹) (by simp)
    (fun {m n} _ => by simp [mul_comm]) (fun {p} h => (he p h).summable.norm) P).2
  rw [filter_true_of_mem hp] at hs
  have hv : (∏ p ∈ P, ∑' n : ℕ, ((p^n:ℕ):ℝ)⁻¹) = (V P)⁻¹ := by
    unfold V
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun p h => (he p (hp p h)).tsum_eq
  rw [hv] at hs
  let f : D → Nat.factoredNumbers P := fun d =>
    ⟨d.val,Nat.mem_factoredNumbers_of_primeFactors_subset
      (hd d d.property).1 (hd d d.property).2⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun d : Nat.factoredNumbers P => d.val) he)
  rw [← hs.tsum_eq]
  calc
    _ = ∑ d ∈ (D.attach.image f), ((d.val:ℕ):ℝ)⁻¹ := by
      rw [sum_image hf.injOn]
      exact (sum_attach D (fun d : ℕ => (d:ℝ)⁻¹)).symm
    _ ≤ _ := hs.summable.sum_le_tsum _ (by intros; positivity)

lemma v_log_upper (x : ℕ) : log x * V x.primesLE ≤ 1 := by
  have hp (p) (h : p ∈ x.primesLE) := (Nat.mem_primesLE.mp h).2
  have hd (d) (h : d ∈ Icc 1 x) : d ≠ 0 ∧ d.primeFactors ⊆ x.primesLE := by
    obtain ⟨hl,hx⟩ := mem_Icc.mp h
    refine ⟨by omega,fun p hpp => ?_⟩
    obtain ⟨hp',hdv,_⟩ := Nat.mem_primeFactors.mp hpp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hl hdv).trans hx,hp'⟩
  have h := finite_euler hp hd
  have hh := log_add_one_le_harmonic x
  rw [harmonic_eq_sum_Icc] at hh
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  rw [← le_div_iff₀ (vpos hp),one_div]
  by_cases hx : x = 0
  · subst x
    simpa using inv_nonneg.mpr (vpos hp).le
  exact (log_le_log (by positivity : 0 < (x:ℝ)) (by exact_mod_cast Nat.le_succ x)).trans
    (hh.trans h)

lemma band {z x : ℕ} (_hz : 2 ≤ z) (hx : z ≤ x)
    (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d ∧ d ≤ x ∧ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d) :
    (∑ d ∈ D, (d:ℝ)⁻¹) ≤ V z.primesLE / V x.primesLE := by
  have hp (p) (h : p ∈ x.primesLE \ z.primesLE) :=
    (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have sub : z.primesLE ⊆ x.primesLE := by
    intro p h
    obtain ⟨hl,hq⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨hl.trans hx,hq⟩
  rw [← v_sdiff sub]
  have hv := vpos hp
  have hw : 0 < V z.primesLE := vpos (fun p h => (Nat.mem_primesLE.mp h).2)
  rw [show V z.primesLE / (V (x.primesLE \ z.primesLE) * V z.primesLE) =
      (V (x.primesLE \ z.primesLE))⁻¹ by field_simp]
  apply finite_euler hp
  intro d h
  obtain ⟨hl,hu,hq⟩ := hd d h
  refine ⟨hl.ne',fun p hh => ?_⟩
  obtain ⟨hp',hdv,_⟩ := Nat.mem_primeFactors.mp hh
  exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hl hdv).trans hu,hp'⟩,
    fun hc => hq p hp' (Nat.mem_primesLE.mp hc).1 hdv⟩

end Mert281

end

-- Mert281C
section

open Finset Real
namespace Mert281

def rad (s : Finset ℕ) := ∏ i ∈ s, i
noncomputable def W (s : Finset ℕ) := ∏ i ∈ s, (1 + (i:ℝ)⁻¹)

lemma w_equal (P : Finset ℕ) : W P = ∑ s ∈ P.powerset, (rad s : ℝ)⁻¹ := by
  unfold W rad
  rw [prod_one_add]
  simp only [prod_inv_distrib, Nat.cast_prod]

lemma w_moment (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∑ s ∈ P.powerset, (rad s : ℝ)⁻¹ * log (rad s) ≤
      W P * ∑ p ∈ P, log p / p := by
  induction P using Finset.induction with
  | empty => simp [rad]
  | @insert p s hn ih =>
    have hh := hp p (mem_insert_self ..)
    have hs : ∀ r ∈ s, Nat.Prime r := fun r h => hp r (mem_insert_of_mem h)
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hh.pos
    have el (t : Finset ℕ) (ht : t ∈ s.powerset) :
        ((rad (insert p t):ℕ) : ℝ)⁻¹ * log (rad (insert p t)) =
        (p:ℝ)⁻¹ * ((rad t:ℝ)⁻¹ * log (rad t)) + log p / p * (rad t : ℝ)⁻¹ := by
      have hst := mem_powerset.mp ht
      have hnt : p ∉ t := fun h => hn (hst h)
      have he : rad (insert p t) = p * rad t := prod_insert hnt
      have hpos : 0 < rad t := prod_pos (fun r h => (hs r (hst h)).pos)
      rw [he,Nat.cast_mul,log_mul hp0.ne' (by positivity),mul_inv]
      ring
    rw [sum_powerset_insert hn, sum_congr rfl el,sum_add_distrib,← mul_sum,← mul_sum,
      ← w_equal, sum_insert hn]
    have ew : W (insert p s) = (1+(p:ℝ)⁻¹)*W s := prod_insert hn
    rw [ew]
    have hn1 : 0 ≤ W s := prod_nonneg (fun _ _ => by positivity)
    have hr : 0 ≤ log (p:ℝ) / p := div_nonneg (log_natCast_nonneg _) hp0.le
    have h₁ := ih hs
    have h₂ := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hp0.le)
    have h₃ : 0 ≤ (p:ℝ)⁻¹ * W s * (log (p:ℝ)/p) := by positivity
    linarith

lemma w_bound {x : ℕ} (hx : 2 ≤ x) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ x) :
    W P ≤ 2 * (1 + 4 * log x) := by
  let A := P.powerset.filter (fun s => rad s ≤ x^4)
  have h₁ (s) (h : s ∈ P.powerset) : ∀ i ∈ s, Nat.Prime i :=
    fun i hi => (hp i (mem_powerset.mp h hi)).1
  have h₂ (s) (h : s ∈ P.powerset) : 0 < rad s :=
    prod_pos (fun i hi => (h₁ s h i hi).pos)
  have hinj : Set.InjOn rad A := by
    intro s hs t ht e
    have e₁ := Nat.primeFactors_prod (h₁ s (mem_filter.mp hs).1)
    have e₂ := Nat.primeFactors_prod (h₁ t (mem_filter.mp ht).1)
    exact e₁.symm.trans ((congrArg Nat.primeFactors e).trans e₂)
  have hs : A.image rad ⊆ Icc 1 (x^4) := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨h₂ s (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩
  have hsum : ∑ s ∈ A, (rad s : ℝ)⁻¹ ≤ 1 + 4 * log x := by
    have h := harmonic_le_one_add_log (x^4)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_pow, log_pow, Nat.cast_ofNat] at h
    rw [← sum_image (f:=fun n : ℕ => (n:ℝ)⁻¹) hinj]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans h
  have htail : 4 * log x * ∑ s ∈ P.powerset \ A, (rad s : ℝ)⁻¹ ≤ W P * (2 * log x) := by
    rw [mul_sum]
    refine le_trans ?_ ((w_moment P (fun p h => (hp p h).1)).trans
      (mul_le_mul_of_nonneg_left (lsum x hx P hp) (by unfold W; positivity)))
    refine le_trans (b:=∑ s ∈ P.powerset \ A, (rad s : ℝ)⁻¹ * log (rad s)) ?_
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun s _ _ =>
        mul_nonneg (by positivity) (log_natCast_nonneg (rad s))))
    apply sum_le_sum
    intro s h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    have hgt : x^4 < rad s := lt_of_not_ge fun he => h₂ (mem_filter.mpr ⟨h₁,he⟩)
    have hl := log_le_log (by positivity : 0 < ((x^4:ℕ):ℝ)) (by exact_mod_cast hgt.le :
      ((x^4:ℕ):ℝ) ≤ rad s)
    rw [Nat.cast_pow, log_pow,Nat.cast_ofNat] at hl
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have he : (∑ s ∈ P.powerset \ A, (rad s : ℝ)⁻¹) + ∑ s ∈ A, (rad s : ℝ)⁻¹ = W P := by
    rw [sum_sdiff (filter_subset _ _), ← w_equal]
  have hy : 0 < log x := log_pos (by exact_mod_cast (show 1 < x from hx))
  apply le_of_mul_le_mul_left _ hy
  linarith [mul_le_mul_of_nonneg_left hsum hy.le,congrArg (fun r => log x * r) he]

end Mert281

end

-- Mert281D
section

open Finset Real
namespace Mert281

lemma prod_tel (n : ℕ) (hn : 1 ≤ n) :
    ∏ k ∈ Icc 2 n, (1 - (k:ℝ)⁻¹^2) = ((n:ℝ)+1)/(2*n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have he : Icc 2 (n+1) = insert (n+1) (Icc 2 n) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,prod_insert (by simp),ih,Nat.cast_add,Nat.cast_one]
    have hp : (0:ℝ) < n := by positivity
    field_simp
    ring

lemma v_w {x : ℕ} (hx : 2 ≤ x) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ x) :
    1 / 2 ≤ V P * W P := by
  unfold V W
  rw [← prod_mul_distrib]
  have hed : P ⊆ Icc 2 x := fun p h => mem_Icc.mpr ⟨(hp p h).1.two_le,(hp p h).2⟩
  calc
    (1:ℝ) / 2 ≤ ((x:ℝ)+1)/(2*x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    _ = ∏ p ∈ Icc 2 x, (1-(p:ℝ)⁻¹^2) := (prod_tel x (by omega)).symm
    _ ≤ ∏ p ∈ P, (1-(p:ℝ)⁻¹^2) := by
      apply prod_le_prod_of_subset_of_le_one hed
      · intro p h
        have ht : (1:ℝ) < p := by exact_mod_cast (mem_Icc.mp h).1
        have hy := inv_lt_one_of_one_lt₀ ht
        nlinarith [inv_nonneg.mpr (by positivity : (0:ℝ) ≤ p)]
      · exact fun p _ _ => sub_le_self _ (sq_nonneg _)
    _ = _ := prod_congr rfl fun p _ => by ring

lemma v_log_lower {x : ℕ} (hx : 2 ≤ x) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ x) :
    1 ≤ V P * (4 + 16 * log x) := by
  have h := mul_le_mul_of_nonneg_left (w_bound hx P hp)
    (vpos (fun p h => (hp p h).1)).le
  linarith [v_w hx hp]

lemma band_pow {z n : ℕ} (hz : 2 ≤ z) (hn : 1 ≤ n)
    (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d ∧ d ≤ z^n ∧ ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d) :
    (∑ d ∈ D, (d:ℝ)⁻¹) ≤ 4 + 16 * n := by
  have hx : z ≤ z^n := Nat.le_self_pow (by omega) _
  have hp (y : ℕ) (p) (h : p ∈ y.primesLE) := (Nat.mem_primesLE.mp h).2
  have h₁ := v_log_lower (hz.trans hx)
    (P:=(z^n).primesLE) (fun p h => (Nat.mem_primesLE.mp h).symm)
  have h₂ := v_log_upper z
  have h₃ := vle (hp z)
  rw [Nat.cast_pow, log_pow] at h₁
  apply le_trans (band hz hx D hd)
  rw [div_le_iff₀ (vpos (hp _))]
  have ha := mul_le_mul_of_nonneg_left h₁ (vpos (hp z)).le
  have hb := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (n:ℝ))
  have hc := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h₃
    (by norm_num : (0:ℝ) ≤ 4)) (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0:ℝ) ≤ 16))) (vpos (hp (z^n))).le
  linarith

end Mert281

end

-- Log281Gcd
section

open Finset
open scoped Classical
namespace Log281

noncomputable def rd (z R : ℕ) := (Icc 1 (z^R)).filter (Rough z R)

lemma rd_in {z R n m : ℕ} (hr : Rough z R n) (h : m ∣ n) : m ∈ rd z R := by
  have hp := Nat.pos_of_dvd_of_pos h hr.1
  have hm := (Nat.le_of_dvd hr.1 h).trans hr.2.1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hm⟩,hp,hm,
    fun p a b d => hr.2.2 p a b (d.trans h)⟩

def enc (L : ℕ) (k : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let a := 1+L*k.1
  let b := 1+L*k.2
  let d := a.gcd b
  (d,a/d,b/d)

lemma enc_inj {L : ℕ} (hL : 0 < L) : Function.Injective (enc L) := by
  let F (t : ℕ × ℕ × ℕ) := (t.1*t.2.1,t.1*t.2.2)
  have he (k) : F (enc L k) = (1+L*k.1,1+L*k.2) := by
    simp only [F,enc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  intro x y h
  have hh := congrArg F h
  rw [he,he,Prod.mk.injEq] at hh
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hL (Nat.add_left_cancel hh.1))
    (Nat.eq_of_mul_eq_mul_left hL (Nat.add_left_cancel hh.2))

lemma enc_mem {z R L i j : ℕ} (hi : Rough z R (1+L*i)) (hj : Rough z R (1+L*j)) :
    enc L (i,j) ∈ rd z R ×ˢ rd z R ×ˢ rd z R := by
  have ha := Nat.gcd_dvd_left (1+L*i) (1+L*j)
  have hb := Nat.gcd_dvd_right (1+L*i) (1+L*j)
  exact mem_product.mpr ⟨rd_in hi ha,mem_product.mpr
    ⟨rd_in hi (Nat.div_dvd_of_dvd ha),rd_in hj (Nat.div_dvd_of_dvd hb)⟩⟩

noncomputable def val3 (t : ℕ × ℕ × ℕ) : ℝ := (t.1:ℝ)⁻¹ * ((t.2.1:ℝ)⁻¹ * (t.2.2:ℝ)⁻¹)

lemma val3_pos (t : ℕ × ℕ × ℕ) : 0 ≤ val3 t := by unfold val3; positivity

lemma val3_eq (L i j : ℕ) :
    val3 (enc L (i,j)) =
      (↑((1+L*i).gcd (1+L*j)) : ℝ) / (↑(1+L*i:ℕ)*↑(1+L*j:ℕ)) := by
  suffices ∀ a b : ℕ, 0 < a → 0 < b →
      val3 (a.gcd b,a/a.gcd b,b/a.gcd b) = (a.gcd b : ℝ) / (a*b : ℝ) from
    this _ _ (by positivity) (by positivity)
  intro a b ha hb
  have hd := Nat.gcd_pos_of_pos_left b ha
  simp only [val3,Nat.cast_div (Nat.gcd_dvd_left a b) (by positivity : (a.gcd b:ℝ) ≠ 0),
    Nat.cast_div (Nat.gcd_dvd_right a b) (by positivity : (a.gcd b:ℝ) ≠ 0)]
  field_simp

lemma val3_sum {R z : ℕ} (hR : 1 ≤ R) (hz : 2 ≤ z) :
    ∑ t ∈ rd z R ×ˢ rd z R ×ˢ rd z R, val3 t ≤ (4+16*(R:ℝ))^3 := by
  have h := Mert281.band_pow hz hR (rd z R) (fun _ hk => (mem_filter.mp hk).2)
  simp only [sum_product,val3,← mul_sum,← sum_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h 3)
  exact le_of_eq (by ring)

end Log281

end

-- Log281Norm
section

open Finset
open scoped RealInnerProductSpace Classical
namespace Log281

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {A D : ℕ → E}

lemma gram_entry (h : Cov v A D) {u w C : ℝ} {i j L : ℕ}
    (hi : |u| * (↑(1+L*i:ℕ) : ℝ) ≤ C) (hj : |w| * (↑(1+L*j:ℕ) : ℝ) ≤ C) :
    ⟪u • D (1+L*i),w • D (1+L*j)⟫ ≤ C^2 * val3 (enc L (i,j)) := by
  rw [real_inner_smul_left,real_inner_smul_right,
    h.gram _ _ (by positivity) (by positivity),val3_eq]
  let a := 1+L*i
  let b := 1+L*j
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hd : 1 ≤ (a.gcd b:ℝ) := by exact_mod_cast (Nat.gcd_pos_of_pos_left b ha)
  have hc : 0 ≤ C := le_trans (by positivity) hi
  calc
    _ ≤ |u| * (|w| * (↑(a.gcd b) - 1 : ℝ)) := by
      simpa only [abs_mul,abs_of_nonneg (sub_nonneg.mpr hd)]
        using le_abs_self (u * (w * ((a.gcd b:ℝ)-1)))
    _ ≤ |u| * (|w| * (a.gcd b:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
        (abs_nonneg _)) (abs_nonneg _)
    _ ≤ C^2 * ((a.gcd b:ℝ) / ((a:ℝ)*b)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      have he := mul_le_mul_of_nonneg_right
        (mul_le_mul hi hj (by positivity) hc) (by positivity : 0 ≤ (a.gcd b:ℝ))
      change |u| * (a:ℝ) * (|w| * b) * ↑(a.gcd b) ≤ _ at he
      linarith

lemma gram_bound (h : Cov v A D) {K : Finset ℕ} {w : ℕ → ℝ} {C : ℝ} {R z L : ℕ}
    (hR : 1 ≤ R) (hz : 2 ≤ z) (hL : 0 < L)
    (hw : ∀ k ∈ K, Rough z R (1+L*k) ∧ |w k| * (↑(1+L*k:ℕ) : ℝ) ≤ C) :
    ‖∑ k ∈ K, w k • D (1+L*k)‖^2 ≤ C^2 * (4+16*(R:ℝ))^3 := by
  have hs : (K ×ˢ K).image (enc L) ⊆ rd z R ×ˢ rd z R ×ˢ rd z R := by
    intro t ht
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp ht
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    exact enc_mem (hw i hi).1 (hw j hj).1
  have hb := sum_le_sum_of_subset_of_nonneg hs (f:=val3) (fun i _ _ => val3_pos i)
  rw [sum_image (enc_inj hL).injOn,sum_product] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb.trans (val3_sum hR hz)) (sq_nonneg C))
  rw [← real_inner_self_eq_norm_sq,sum_inner,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [inner_sum,mul_sum]
  exact sum_le_sum (fun j hj => gram_entry h (hw i hi).2 (hw j hj).2)

end Log281

end

-- Log281Bessel
section

namespace Log281
open scoped RealInnerProductSpace

theorem bessel {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (W : ℕ → E → Prop) (C ε : ℝ) (hv : ‖v‖ ≤ 1) (he : 0 < ε)
    (hm : ∀ z z' : ℕ, z ≤ z' → ∀ x, W z' x → W z x)
    (hw : ∀ z : ℕ, ∃ (z' : ℕ) (x : E), W z x ∧ ‖x‖^2 ≤ C ∧ ε ≤ ⟪v,x⟫ ∧
      ∀ y : E, W z' y → ⟪x,y⟫ = 0) : False := by
  have many (n : ℕ) : ∃ (Z : ℕ) (x : E), ‖x‖^2 ≤ n*C ∧ n*ε ≤ ⟪v,x⟫ ∧
      ∀ y : E, W Z y → ⟪x,y⟫ = 0 := by
    induction n with
    | zero => exact ⟨0,0,by simp⟩
    | succ n ih =>
      obtain ⟨z,x,hx,hv',ho⟩ := ih
      obtain ⟨z',y,hy,hy',hv'',ho'⟩ := hw z
      refine ⟨max z z',x+y,?_,?_,?_⟩
      · rw [norm_add_sq_real,ho y hy,Nat.cast_succ]
        linarith
      · rw [inner_add_right,Nat.cast_succ]
        linarith
      intro t ht
      rw [inner_add_left,ho t (hm z _ (le_max_left _ _) t ht),
        ho' t (hm z' _ (le_max_right _ _) t ht),add_zero]
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C/ε^2))
  have hn' := lt_of_le_of_lt (le_max_left _ _) hn
  have h := (div_lt_iff₀ (sq_pos_of_pos he)).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  obtain ⟨_,x,hx,hv',_⟩ := many n
  have hb := hv'.trans ((real_inner_le_norm v x).trans (mul_le_of_le_one_left (norm_nonneg _) hv))
  have hl := pow_le_pow_left₀ (mul_nonneg hn'.le he.le) hb 2
  linarith [mul_lt_mul_of_pos_left h hn']

end Log281

end

-- Log281Mix
section

open Finset
open scoped RealInnerProductSpace Classical
namespace Log281

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {A D : ℕ → E}

def spanR (D : ℕ → E) (L Z : ℕ) (x : E) : Prop :=
  ∃ (K : Finset ℕ) (w : ℕ → ℝ), x = ∑ k ∈ K, w k • D (1+L*k) ∧
    ∀ k ∈ K, ∀ p : ℕ, p.Prime → p ≤ Z → ¬ p ∣ 1+L*k

lemma spanR_mono (D : ℕ → E) (L z z' : ℕ) (hz : z ≤ z') (x : E)
    (hx : spanR D L z' x) : spanR D L z x := by
  obtain ⟨K,w,rfl,h⟩ := hx
  exact ⟨K,w,rfl,fun k hk p hp hle => h k hk p hp (hle.trans hz)⟩

lemma orth (h : Cov v A D) (K : Finset ℕ) (w : ℕ → ℝ) {L Z : ℕ}
    (hw : ∀ k ∈ K, 1+L*k ≤ Z) (y : E) (hy : spanR D L Z y) :
    ⟪∑ k ∈ K, w k • D (1+L*k),y⟫ = 0 := by
  obtain ⟨T,u,rfl,hu⟩ := hy
  rw [sum_inner]
  refine sum_eq_zero fun i hi => ?_
  rw [inner_sum]
  refine sum_eq_zero fun j hj => ?_
  have hc : Nat.Coprime (1+L*i) (1+L*j) :=
    Nat.coprime_of_dvd fun p hp hd =>
      hu j hj p hp ((Nat.le_of_dvd (by positivity) hd).trans (hw _ hi))
  rw [real_inner_smul_left,real_inner_smul_right,h.gram _ _ (by positivity)
    (by positivity),hc.gcd_eq_one,Nat.cast_one,sub_self,mul_zero,mul_zero]

lemma mix (hd : Dyadic) {U : E →ₗᵢ[ℝ] E} (ht : Data U v A)
    (h : Cov v A D) : Mix U v A := by
  intro a L _ hL he ε hε B hB
  obtain ⟨R,C,hR,_,h'⟩ := hd U L hL he ε hε B hB
  by_contra hf
  refine bessel (A a) (spanR D L) (C^2 * (4+16*(R:ℝ))^3) ε
    (ht.bound a) hε (spanR_mono D L) ?_
  intro Z
  obtain ⟨z,K,w,hz,hw,hm,hb⟩ := h' (max 2 Z)
  let t (k : ℕ) := if 0 ≤ ⟪A a,D (1+L*k)⟫ then w k else -w k
  refine ⟨z^R,∑ k ∈ K, t k • D (1+L*k),⟨K,t,rfl,?_⟩,?_,?_,?_⟩
  · exact fun k hk p hp hle =>
      (hw k hk).2.2.1.2.2 p hp (by omega)
  · apply gram_bound h hR (by omega : 2 ≤ z) hL
    intro k hk
    obtain ⟨_,hw₀,hh,hc⟩ := hw k hk
    refine ⟨hh,?_⟩
    have hs : |t k| = w k := by
      unfold t
      split <;> simp [abs_of_nonneg hw₀]
    rwa [hs]
  · by_contra! hbad
    apply hf
    refine ⟨K,w,fun k hk => ⟨(hw _ hk).1,(hw _ hk).2.1⟩,hm,?_,hb⟩
    apply le_trans _ hbad.le
    rw [inner_sum]
    exact le_of_eq (sum_congr rfl (fun k _ => by
      rw [real_inner_smul_right,← h.diff a (1+L*k) (by positivity)]
      unfold t
      split
      · rename_i hk
        rw [abs_of_nonneg hk]
      · rename_i hk
        rw [abs_of_neg (lt_of_not_ge hk),neg_mul,mul_neg]))
  · exact orth h K t (fun k hk => (hw k hk).2.2.1.2.1)

end Log281

end

-- Hil281Proj
section

namespace Log281.Hil
open Finset Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma pw_add (U : E →ₗᵢ[ℝ] E) (a b : ℕ) (x : E) :
    (U^(a+b)) x = (U^a) ((U^b) x) := by rw [pow_add]; rfl

lemma fix_power {U : E →ₗᵢ[ℝ] E} {x : E} {a : ℕ} (h : (U^a) x = x)
    {w : ℕ} (hd : a ∣ w) : (U^w) x = x := by
  obtain ⟨r,rfl⟩ := hd
  induction r with
  | zero => rw [mul_zero,pow_zero]; rfl
  | succ r ih => rw [Nat.mul_succ,pw_add,h,ih]

def periodic (U : E →ₗᵢ[ℝ] E) : Submodule ℝ E where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ (U^d) x = x}
  add_mem' := by
    rintro x y ⟨d,hd,hx⟩ ⟨e,he,hy⟩
    exact ⟨d*e,mul_pos hd he,by rw [map_add,fix_power hx (dvd_mul_right _ e),
      fix_power hy (dvd_mul_left _ d)]⟩
  zero_mem' := ⟨1,by decide,map_zero _⟩
  smul_mem' := by
    rintro t x ⟨d,hd,hx⟩
    exact ⟨d,hd,by rw [map_smul,hx]⟩

noncomputable def space (U : E →ₗᵢ[ℝ] E) : Submodule ℝ E :=
  (periodic U).topologicalClosure

lemma mem_space {U : E →ₗᵢ[ℝ] E} {x : E} {d : ℕ} (hd : 0 < d)
    (h : (U^d) x = x) : x ∈ space U :=
  (periodic U).le_topologicalClosure (show x ∈ periodic U from ⟨d,hd,h⟩)

lemma approx {U : E →ₗᵢ[ℝ] E} {x : E} (hx : x ∈ space U) {ε : ℝ}
    (he : 0 < ε) : ∃ d : ℕ, 0 < d ∧ ∀ w, d ∣ w → ‖x - (U^w) x‖ ≤ ε := by
  change x ∈ closure (↑(periodic U) : Set E) at hx
  obtain ⟨y,⟨d,hd,hy⟩,he'⟩ := Metric.mem_closure_iff.mp hx (ε/2) (half_pos he)
  refine ⟨d,hd,fun w hw => ?_⟩
  have : dist ((U^w) x) y = dist x y := by
    have h := (U^w).isometry.dist_eq x y
    rw [fix_power hy hw] at h
    exact h
  rw [← dist_eq_norm]
  linarith [dist_triangle_right x ((U^w) x) y]

variable [CompleteSpace E]

local instance space_proj (U : E →ₗᵢ[ℝ] E) : (space U).HasOrthogonalProjection := by
  unfold space
  infer_instance

noncomputable def pr (U : E →ₗᵢ[ℝ] E) (x : E) := (space U).starProjection x
noncomputable def rest (U : E →ₗᵢ[ℝ] E) (x : E) := x - pr U x

lemma pr_sub (U : E →ₗᵢ[ℝ] E) (x : E) : pr U x ∈ space U :=
  ((space U).orthogonalProjectionOnto x).2

lemma pr_norm (U : E →ₗᵢ[ℝ] E) (x : E) : ‖pr U x‖ ≤ ‖x‖ :=
  (space U).norm_starProjection_apply_le _

lemma rest_norm (U : E →ₗᵢ[ℝ] E) (x : E) : ‖rest U x‖ ≤ ‖x‖ := by
  have h := (space U)ᗮ.norm_starProjection_apply_le x
  rw [Submodule.starProjection_orthogonal_val] at h
  exact h

lemma pr_inner {U : E →ₗᵢ[ℝ] E} (x : E) {y : E} (hy : y ∈ space U) :
    ⟪pr U x, y⟫ = ⟪x,y⟫ := by
  have h := (space U).starProjection_inner_eq_zero x y hy
  rw [inner_sub_left] at h
  exact (sub_eq_zero.mp h).symm

lemma rest_decay (U : E →ₗᵢ[ℝ] E) (x : E) : Decay U (rest U x) := by
  intro d hd
  let T := (U^d).toContinuousLinearMap
  let H := T.eqLocus (1 : E →L[ℝ] E)
  have h : H ≤ space U := by
    intro y hy
    exact mem_space hd (show (U^d) y = y from hy)
  have hx : rest U x ∈ Hᗮ :=
    Submodule.orthogonal_le h ((space U).sub_starProjection_mem_orthogonal x)
  have hT : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro y
    change ‖(U^d) y‖ ≤ 1 * ‖y‖
    rw [LinearIsometry.norm_map,one_mul]
  have ht := T.tendsto_birkhoffAverage_orthogonalProjection hT (rest U x)
  rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx] at ht
  have ht' : (fun i : ℕ => (T : E → E)^[i]) = (fun i => ⇑(U^(d*i))) := by
    funext i
    rw [pow_mul,LinearIsometry.coe_pow]
    rfl
  simpa only [birkhoffAverage,birkhoffSum,id_eq,show ∀ i, (T : E → E)^[i] = ⇑(U^(d*i))
    from fun i => congrFun ht' i,ZeroMemClass.coe_zero] using ht

end Log281.Hil

end

-- Hil281Mix
section

namespace Log281.Hil
open Finset Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma decay_shift (U : E →ₗᵢ[ℝ] E) {x : E} (h : Decay U x) (a : ℕ) :
    Decay U ((U^a) x) := by
  intro d hd
  have eq (i : ℕ) : (U^(d*i)) ((U^a) x) = (U^a) ((U^(d*i)) x) := by
    rw [← pw_add,add_comm,pw_add]
  simpa only [eq,← map_sum,← map_smul,map_zero,Function.comp_def] using
    ((U^a).continuous.tendsto _).comp (h d hd)

lemma pair (U : E →ₗᵢ[ℝ] E) {K : Finset ℕ} {w : ℕ → ℝ} {x y : E}
    {d e : ℕ} (h : e < d) {ε : ℝ}
    (hb : ‖∑ k ∈ K, w k • (U^((d-e)*k)) x‖ ≤ ε) (hy : ‖y‖ ≤ 1) :
    (∑ k ∈ K, w k * ⟪(U^(d*k)) x,(U^(e*k)) y⟫) ≤ ε := by
  have he (k : ℕ) : ⟪(U^(d*k)) x,(U^(e*k)) y⟫ = ⟪(U^((d-e)*k)) x,y⟫ := by
    have hh : d*k = e*k + (d-e)*k := by rw [← add_mul,Nat.add_sub_of_le h.le]
    rw [hh,pw_add,LinearIsometry.inner_map_map]
  simp only [he,← real_inner_smul_left,← sum_inner]
  exact (real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hb)

lemma avg_sq (U : E →ₗᵢ[ℝ] E) (S : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → E)
    (hd : Set.InjOn d S) (hx : ∀ i ∈ S, ‖x i‖ ≤ 1)
    {K : Finset ℕ} {w : ℕ → ℝ} (hw : ∑ k ∈ K, w k = 1)
    {ε : ℝ} (he : 0 < ε)
    (hb : ∀ i ∈ S, ∀ j ∈ S, d j < d i →
      ‖∑ k ∈ K, w k • (U^((d i-d j)*k)) (x i)‖ ≤ ε) :
    (∑ k ∈ K, w k * ‖∑ i ∈ S, (U^(d i*k)) (x i)‖^2) ≤
      S.card + (S.card:ℝ)^2 * ε := by
  let X (i k : ℕ) := (U^(d i*k)) (x i)
  have hor (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      (∑ k ∈ K, w k * ⟪X i k, X j k⟫) ≤ (if i=j then 1 else 0) + ε := by
    by_cases h : i=j
    · subst j
      simp only [X, real_inner_self_eq_norm_sq, LinearIsometry.norm_map, ← sum_mul, hw,
        one_mul, if_true]
      nlinarith [hx i hi,norm_nonneg (x i)]
    rw [if_neg h, zero_add]
    have hd' : d i ≠ d j := fun h' => h (hd hi hj h')
    rcases lt_or_gt_of_ne hd' with h'|h'
    · simp_rw [real_inner_comm (X j _) (X i _)]
      exact pair U h' (hb j hj i hi h') (hx i hi)
    exact pair U h' (hb i hi j hj h') (hx j hj)
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ K, w k * ⟪X i k, X j k⟫ := by
      simp_rw [← real_inner_self_eq_norm_sq, sum_inner,inner_sum,Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ((if i=j then 1 else 0) + ε) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => hor i hi j hj
    _ = _ := by
      simp [sum_add_distrib,sum_ite_eq,nsmul_eq_mul]
      ring

lemma avg_pick {K : Finset ℕ} {w : ℕ → ℝ} (hw : ∑ k ∈ K, w k = 1)
    (hp : ∀ k ∈ K, 0 < k ∧ 0 ≤ w k) (f g : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) {n δ ε : ℝ}
    (hn : 0 ≤ n) (hd : 0 < δ)
    (he : (n^2+(n+1)/δ)*ε ≤ 1)
    (h₁ : (∑ k ∈ K, w k * f k) ≤ n + n^2 * ε)
    (h₂ : (∑ k ∈ K, w k * g k) ≤ ε) :
    ∃ k, 0 < k ∧ f k ≤ n+1 ∧ g k ≤ δ := by
  let M := (n+1)/δ
  have hm : 0 < M := by unfold M; positivity
  have hb : (∑ k ∈ K, w k * (f k + M*g k)) ≤ n+1 := by
    simp only [mul_add, sum_add_distrib, ← mul_assoc]
    have h : (∑ k ∈ K, w k * M * g k) = M * ∑ k ∈ K, w k * g k := by
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
    rw [h]
    change (n^2+M)*ε ≤ 1 at he
    linarith [mul_le_mul_of_nonneg_left h₂ hm.le]
  have he' : ∃ k ∈ K, 0 < w k := by
    by_contra! h
    linarith [sum_nonpos h]
  obtain ⟨j,hj,hj'⟩ := he'
  by_contra! h
  have hl (k : ℕ) (hk : k ∈ K) : n+1 < f k + M*g k := by
    by_cases hh : f k ≤ n+1
    · have hh' := mul_lt_mul_of_pos_left (h k (hp k hk).1 hh) hm
      have hml : M*δ = n+1 := div_mul_cancel₀ _ hd.ne'
      linarith [hf k]
    linarith [mul_nonneg hm.le (hg k)]
  have hc : (∑ k ∈ K, w k * (n+1)) < ∑ k ∈ K, w k * (f k + M*g k) :=
    sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (hl k hk).le (hp k hk).2)
      ⟨j,hj,mul_lt_mul_of_pos_left (hl j hj) hj'⟩
  rw [← sum_mul, hw, one_mul] at hc
  exact (not_lt_of_ge hb) hc

lemma mix_pick {U : E →ₗᵢ[ℝ] E} {one : E} {A : ℕ → E}
    (mix : Mix U one A) (S : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → E)
    (hd : Set.InjOn d S) (hx : ∀ i ∈ S, ‖x i‖ ≤ 1 ∧ Decay U (x i))
    (a L : ℕ) (ha : 0 < a) (hL : 0 < L) (hr : 2 ∣ L) (δ : ℝ) (hp : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ‖∑ i ∈ S, (U^(d i*k)) (x i)‖^2 ≤ S.card + (1:ℝ) ∧
      |⟪A (a*(1+L*k)),one⟫ - ⟪A a,one⟫| ≤ δ := by
  let n := (S.card : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let ε := (n^2+(n+1)/δ)⁻¹
  have he : 0 < ε := by unfold ε; positivity
  classical
  let B := (S ×ˢ S).image fun ij => (max 1 (d ij.1 - d ij.2),x ij.1)
  have hB : ∀ b ∈ B, 0 < b.1 ∧ ‖b.2‖ ≤ 1 ∧ Decay U b.2 := by
    intro b hb
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hb
    exact ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),hx i (mem_product.mp hij).1⟩
  obtain ⟨K,w,hw,hw',h₁,h₂⟩ := mix a L ha hL hr ε he B hB
  refine avg_pick hw' hw (fun k => ‖∑ i ∈ S, (U^(d i*k)) (x i)‖^2)
    (fun k => |⟪A (a*(1+L*k)),one⟫ - ⟪A a,one⟫|) (fun _ => sq_nonneg _)
    (fun _ => abs_nonneg _) hn hp (by unfold ε; exact (mul_inv_cancel₀ (by positivity)).le)
    ?_ h₁
  apply avg_sq U S d x hd (fun i hi => (hx i hi).1) hw' he
  intro i hi j hj h
  apply h₂ (d i-d j,x i)
  exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,
    Prod.ext (max_eq_right (by omega : 1 ≤ d i-d j)) rfl⟩

end Log281.Hil

end

-- Hil281Step
section

namespace Log281.Hil
open Finset Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma launch (S : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (q : ℕ → ℕ) (hq : ∀ i, 0 < q i) (hs : ∀ i ∈ S, 0 < i) :
    ∃ L : ℕ, 0 < L ∧ 2 ∣ L ∧ ∃ d : ℕ → ℕ, Set.InjOn d S ∧
      ∀ i ∈ S, q i ∣ d i ∧ a*L = 2*i*i*d i := by
  let M := ∏ i ∈ S, i*i*q i
  have hm : 0 < M := prod_pos (fun i hi => Nat.mul_pos (Nat.mul_pos (hs i hi) (hs i hi)) (hq i))
  let d (i : ℕ) := a*M / (i*i)
  have hh (i : ℕ) (hi : i ∈ S) : q i ∣ d i ∧ a*(2*M) = 2*i*i*d i := by
    obtain ⟨v,hv⟩ := (show i*i*q i ∣ M from dvd_prod_of_mem (fun i => i*i*q i) hi)
    have hd : d i = q i * (a*v) := by
      unfold d
      rw [show a*M = i*i*(q i*(a*v)) by rw [hv]; ring]
      exact Nat.mul_div_cancel_left _ (Nat.mul_pos (hs i hi) (hs i hi))
    rw [hd,hv]
    exact ⟨dvd_mul_right _ _,by ring⟩
  refine ⟨2*M,by positivity,dvd_mul_right _ _,d,?_,hh⟩
  intro i hi j hj hij
  have hi' := (hh i hi).2
  have hj' := (hh j hj).2
  rw [hij] at hi'
  have h0 : d j ≠ 0 := by
    intro h
    rw [h,mul_zero] at hj'
    exact (show 0 < a*(2*M) by positivity).ne' hj'
  have he := mul_right_cancel₀ h0 (hi'.symm.trans hj')
  nlinarith

def linked (q : ℕ → ℕ) (S : Finset ℕ) (a : ℕ) :=
  ∀ i ∈ S, 0 < i ∧ ∃ b : ℕ, q i ∣ b ∧ a=i+2*i*i*b

lemma le_of_linked {q : ℕ → ℕ} {S : Finset ℕ} {a : ℕ} (hl : linked q S a)
    (i : ℕ) (hi : i ∈ S) : i ≤ a := by
  obtain ⟨_,b,_,he⟩ := hl i hi
  omega

variable [CompleteSpace E] {U : E →ₗᵢ[ℝ] E} {one : E} {A : ℕ → E}

lemma next_y (data : Data U one A) (mix : Mix U one A) (S : Finset ℕ) (a : ℕ)
    (q : ℕ → ℕ) (hq : ∀ i, 0 < q i) (hl : linked q S a) (ha : 0 < a)
    {ε : ℝ} (he : 0 < ε) :
    ∃ y : ℕ, a < y ∧ |⟪A y,one⟫ - ⟪A a,one⟫| ≤ ε ∧ ∃ f : ℕ → ℕ,
      (∀ i ∈ S, q i ∣ f i ∧ y=i+2*i*i*f i) ∧
      ‖∑ i ∈ S, (U^(f i)) (rest U (A i))‖^2 ≤ S.card + (1:ℝ) := by
  choose! b hb hb' using (show ∀ i ∈ S, ∃ b : ℕ, q i ∣ b ∧ a=i+2*i*i*b from fun i hi => (hl i hi).2)
  obtain ⟨L,hL,hr,d,hd,hc⟩ := launch S a ha q hq (fun i hi => (hl i hi).1)
  let x (i : ℕ) := (U^(b i)) (rest U (A i))
  have hx : ∀ i ∈ S, ‖x i‖ ≤ 1 ∧ Decay U (x i) := by
    intro i _
    refine ⟨?_, decay_shift U (rest_decay U (A i)) (b i)⟩
    unfold x
    rw [LinearIsometry.norm_map]
    exact (rest_norm U _).trans (data.bound _)
  obtain ⟨k,hk,hn,hk'⟩ := mix_pick mix S d x hd hx a L ha hL hr ε he
  refine ⟨a*(1+L*k),?_,hk',fun i => d i*k+b i,?_,?_⟩
  · rw [mul_add,mul_one]
    exact Nat.lt_add_of_pos_right (by positivity)
  · intro i hi
    obtain ⟨hu,hv⟩ := hc i hi
    refine ⟨dvd_add (dvd_mul_of_dvd_left hu k) (hb i hi),?_⟩
    calc
      a*(1+L*k) = a + a*L*k := by ring
      _ = (i + 2*i*i*b i) + (2*i*i*d i)*k := by rw [hv, hb' i hi]
      _ = _ := by ring
  simp only [pw_add]
  exact hn

lemma cross (data : Data U one A) (S : Finset ℕ) (a y : ℕ)
    (q : ℕ → ℕ) (hl : linked q S a) (hy : a < y) (f : ℕ → ℕ)
    (hf : ∀ i ∈ S, q i ∣ f i ∧ y = i + 2*i*i*f i)
    {R : ℝ} (hr : 0 < R) (hc : (S.card:ℝ) + 1 ≤ R^2)
    (hp : ∀ i, ∀ t, q i ∣ t → ‖pr U (A i) - (U^t) (pr U (A i))‖ ≤ R⁻¹)
    (hn : ‖∑ i ∈ S, (U^(f i)) (rest U (A i))‖^2 ≤ S.card + (1:ℝ)) :
    ⟪pr U (A y),∑ i ∈ S, pr U (A i)⟫ ≤ 2*R := by
  have hc' : ‖∑ i ∈ S, (U^(f i)) (rest U (A i))‖ ≤ R := by
    nlinarith
  let F (i : ℕ) := pr U (A i) - (U^(f i)) (pr U (A i))
  have hf' : ‖∑ i ∈ S, F i‖ ≤ R := by
    apply le_trans (norm_sum_le _ _)
    apply le_trans (sum_le_sum (fun i hi => hp i _ (hf i hi).1))
    rw [sum_const, nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ hr]
    nlinarith
  have hi (i : ℕ) (hi : i ∈ S) : ⟪A y, (U^(f i)) (A i)⟫ = 0 := by
    have h := le_of_linked hl i hi
    have hi' := (hl i hi).1
    have hk := (hf i hi).2
    have hh : y = i*(1+2*i*f i) := by rw [hk]; ring
    have hk' : 1 < 1+2*i*f i := by
      by_contra! hg
      have := Nat.mul_le_mul_left i hg
      omega
    rw [hh]
    exact data.excl i _ _ hi' hk' rfl
  let W := ∑ i ∈ S, (U^(f i)) (rest U (A i))
  have eq :
      ⟪pr U (A y),∑ i ∈ S, pr U (A i)⟫ = ⟪A y, (∑ i ∈ S, F i) - W⟫ := by
    dsimp only [W]
    rw [← sum_sub_distrib,inner_sum,inner_sum]
    refine sum_congr rfl fun i hi' => ?_
    rw [pr_inner _ (pr_sub _ _)]
    unfold F rest
    rw [map_sub,inner_sub_right,inner_sub_right,inner_sub_right,hi i hi']
    ring
  rw [eq]
  apply (real_inner_le_norm _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (data.bound y)).trans
  apply (norm_sub_le _ _).trans
  exact (add_le_add hf' hc').trans_eq (two_mul R).symm

end Log281.Hil

end

-- Hil281
section

namespace Log281.Hil
open Finset Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E] {U : E →ₗᵢ[ℝ] E} {one : E} {A : ℕ → E}

lemma run (data : Data U one A) (mix : Mix U one A) {R ε : ℝ}
    (hr : 0 < R) (he : 0 < ε) (n : ℕ) (hn : (n:ℝ) ≤ R^2) :
    ∃ (S : Finset ℕ), S.card = n ∧
      ‖∑ i ∈ S, pr U (A i)‖^2 ≤ n * (4*R+1) ∧
      ∀ i ∈ S, ⟪A 1,one⟫ - n*ε ≤ ⟪A i,one⟫ := by
  choose q hq hp using (fun i => approx (pr_sub U (A i)) (inv_pos.mpr hr))
  suffices ∃ (S : Finset ℕ) (a : ℕ), 0 < a ∧ linked q S a ∧ S.card = n ∧
      ‖∑ i ∈ S, pr U (A i)‖^2 ≤ n * (4*R+1) ∧
      (∀ i ∈ S, ⟪A 1,one⟫ - n*ε ≤ ⟪A i,one⟫) ∧
      ⟪A 1,one⟫ - n*ε ≤ ⟪A a,one⟫ by
    obtain ⟨S,a,_,_,h₁,h₂,h₃,_⟩ := this
    exact ⟨S,h₁,h₂,h₃⟩
  induction n with
  | zero => exact ⟨∅,1,by decide,by simp [linked],by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    obtain ⟨S,a,ha,hl,hs,hnorm,hlow,ha'⟩ := ih (by linarith)
    obtain ⟨y,hy,hm,f,hf,hg⟩ := next_y data mix S a q hq hl ha he
    have hcross := cross data S a y q hl hy f hf hr (by rw [hs]; exact hn) hp hg
    have hy' : y ∉ S := fun h => (not_le_of_gt hy) (le_of_linked hl _ h)
    have hhigh : ⟪A 1,one⟫ - ((n+1:ℕ):ℝ)*ε ≤ ⟪A y,one⟫ := by
      rw [Nat.cast_succ]
      linarith [(abs_le.mp hm).1]
    refine ⟨insert y S,y,ha.trans hy,?_,by rw [card_insert_of_notMem hy',hs],?_,?_,hhigh⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨ha.trans hy,0,dvd_zero _,by simp⟩
      exact ⟨(hl i hi).1,f i,hf i hi⟩
    · rw [sum_insert hy', norm_add_sq_real, Nat.cast_succ]
      have h₁ := (pr_norm U (A y)).trans (data.bound y)
      nlinarith [norm_nonneg (pr U (A y))]
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hhigh
    rw [Nat.cast_succ]
    linarith [hlow i hi]

end Log281.Hil

namespace Log281
open Hil Finset
open scoped RealInnerProductSpace

theorem impossible {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →ₗᵢ[ℝ] E) (one : E) (A : ℕ → E) (data : Data U one A) (mix : Mix U one A) :
    False := by
  let δ := ⟪A 1,one⟫ / 2
  have hδ : 0 < δ := half_pos data.pos
  obtain ⟨r,hr⟩ := exists_nat_gt (5/δ^2)
  have hr0 : 0 < (r:ℝ) := lt_trans (by positivity) hr
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hr0.ne')
  have hbig : 4*(r:ℝ)+1 < (r:ℝ)^2*δ^2 := by
    have a := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hr
    linarith [mul_lt_mul_of_pos_left a hr0]
  obtain ⟨S,hs,h₁,h₂⟩ := run data mix hr0
    (show 0 < δ/(r:ℝ)^2 by positivity) (r^2) (by push_cast; exact le_rfl)
  push_cast at h₁ h₂
  have hh : (r:ℝ)^2*δ ≤ ⟪∑ i ∈ S, pr U (A i),one⟫ := by
    have hone : one ∈ Hil.space U := mem_space (d:=1) (by decide) (by rw [pow_one,data.fixed])
    rw [sum_inner]
    have hz : (r:ℝ)^2 * (δ/(r:ℝ)^2) = δ := mul_div_cancel₀ _ (by positivity)
    calc
      _ = ∑ _ ∈ S, δ := by rw [sum_const,nsmul_eq_mul,hs,Nat.cast_pow]
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        rw [pr_inner _ hone]
        have h := h₂ i hi
        rw [hz] at h
        unfold δ at *
        linarith
  have h3 := hh.trans (real_inner_le_norm _ _)
  rw [data.unit,mul_one] at h3
  have h4 := pow_le_pow_left₀ (show 0 ≤ (r:ℝ)^2*δ by positivity) h3 2
  have h5 := mul_lt_mul_of_pos_left hbig (sq_pos_of_pos hr0)
  linarith

end Log281

end

-- Brun281Defs
section

namespace Brun281

noncomputable def hits {α : Type*} (Ω : Finset α) (T : Finset ℕ)
    (A : ℕ → α → Prop) : ℝ := by
  classical
  exact ((Ω.filter fun x => ∀ p ∈ T, A p x).card : ℝ)

noncomputable def avoid {α : Type*} (Ω : Finset α) (P : Finset ℕ)
    (A : ℕ → α → Prop) : ℝ := by
  classical
  exact ((Ω.filter fun x => ∀ p ∈ P, ¬ A p x).card : ℝ)

def Sieve : Prop :=
  ∀ (R C : ℕ) (M ε : ℝ), 0 < ε →
    (∀ y : ℕ, ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≤ y ∧ y < p * p) →
      (∑ p ∈ T, (1 : ℝ) / p) ≤ M) →
    ∃ B : ℕ, ∀ {α : Type*} (z : ℕ) (Ω : Finset α) (P : Finset ℕ)
      (A : ℕ → α → Prop) (ρ : ℕ → ℝ) (N E : ℝ),
      2 ≤ z → 0 ≤ N → 0 ≤ E →
      (∀ p ∈ P, p.Prime ∧ p ≤ z) →
      (∀ p ∈ P, 0 ≤ ρ p ∧ ρ p ≤ (R : ℝ) / p ∧ ρ p ≤ 1 - 1 / (p : ℝ)^3) →
      (∀ T ⊆ P, |hits Ω T A - N * ∏ p ∈ T, ρ p| ≤
        ((∏ p ∈ T, p : ℕ) : ℝ)^C * E) →
      |avoid Ω P A - N * ∏ p ∈ P, (1 - ρ p)| ≤
        ε * N * ∏ p ∈ P, (1 - ρ p) + (z : ℝ)^B * E

end Brun281

end

-- Brun281Comb
section

namespace Brun281.Core
open Finset

private noncomputable def coeff (k : ℕ) (S : Finset ℕ) : ℝ :=
  if S.card < k then (-1 : ℝ) ^ S.card else 0

private noncomputable def edge (k : ℕ) (S : Finset ℕ) : ℝ :=
  if S.card = k then 1 else 0

private theorem bonf (T : Finset ℕ) (ρ : ℕ → ℝ)
    (hρ : ∀ p ∈ T, 0 ≤ ρ p ∧ ρ p ≤ 1) (k : ℕ) :
    |∏ p ∈ T, (1 - ρ p) - ∑ S ∈ T.powerset, coeff k S * ∏ p ∈ S, ρ p| ≤
      ∑ S ∈ T.powerset, edge k S * ∏ p ∈ S, ρ p := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [coeff, edge]
  | @insert a T ha ih =>
    have hT : ∀ p ∈ T, 0 ≤ ρ p ∧ ρ p ≤ 1 := fun p hp => hρ p (mem_insert_of_mem hp)
    have ha' := (hρ a (mem_insert_self ..)).1
    cases k with
    | zero =>
      simp only [coeff, Nat.not_lt_zero, ↓reduceIte, zero_mul, sum_const_zero, sub_zero]
      rw [abs_of_nonneg (prod_nonneg fun p hp => sub_nonneg.mpr (hρ p hp).2)]
      refine (prod_le_one (fun p hp => sub_nonneg.mpr (hρ p hp).2)
        (fun p hp => sub_le_self _ (hρ p hp).1)).trans ?_
      rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
      · simp [edge]
      · intro S _ hS
        simp [edge, hS]
    | succ k =>
      rw [prod_insert ha, sum_powerset_insert ha, sum_powerset_insert ha]
      have sub (S : Finset ℕ) (hS : S ∈ T.powerset) : a ∉ S :=
        fun h => ha (mem_powerset.mp hS h)
      have hc : (∑ S ∈ T.powerset, coeff (k+1) (insert a S) * ∏ p ∈ insert a S, ρ p) =
          -ρ a * ∑ S ∈ T.powerset, coeff k S * ∏ p ∈ S, ρ p := by
        rw [mul_sum]
        apply sum_congr rfl
        intro S hS
        simp only [coeff, card_insert_of_notMem (sub S hS), prod_insert (sub S hS),
          Nat.add_lt_add_iff_right, pow_succ]
        split <;> ring
      have he : (∑ S ∈ T.powerset, edge (k+1) (insert a S) * ∏ p ∈ insert a S, ρ p) =
          ρ a * ∑ S ∈ T.powerset, edge k S * ∏ p ∈ S, ρ p := by
        rw [mul_sum]
        apply sum_congr rfl
        intro S hS
        simp only [edge, card_insert_of_notMem (sub S hS), prod_insert (sub S hS),
          Nat.add_right_cancel_iff]
        ring
      rw [hc, he, show ∀ x y z : ℝ, (1 - ρ a) * x - (y + -ρ a * z) =
        (x-y) - ρ a * (x-z) by intros; ring]
      refine (abs_sub ..).trans (add_le_add (ih hT (k+1)) ?_)
      rw [abs_mul, abs_of_nonneg ha']
      exact mul_le_mul_of_nonneg_left (ih hT k) ha'

private theorem bonf_hits {α : Type*} (Ω : Finset α) (T : Finset ℕ)
    (A : ℕ → α → Prop) (k : ℕ) :
    |avoid Ω T A - ∑ S ∈ T.powerset, coeff k S * hits Ω S A| ≤
      ∑ S ∈ T.powerset, edge k S * hits Ω S A := by
  classical
  let f (x : α) (p : ℕ) : ℝ := if A p x then 1 else 0
  have eh (S) : hits Ω S A = ∑ x ∈ Ω, ∏ p ∈ S, f x p := by
    simp only [hits, f, prod_boole, sum_boole]
  have ea : avoid Ω T A = ∑ x ∈ Ω, ∏ p ∈ T, (1 - f x p) := by
    have e (x p) : 1 - f x p = if ¬A p x then 1 else 0 := by
      simp only [f]; split <;> simp_all
    simp only [avoid, e, prod_boole, sum_boole]
  rw [ea]
  simp_rw [eh, mul_sum]
  rw [sum_comm (s := T.powerset), sum_comm (s := T.powerset), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => bonf T (f x) ?_ k)
  intro p _
  unfold f
  split <;> norm_num

theorem bonferroni {α : Type*} (Ω : Finset α) (T : Finset ℕ)
    (A : ℕ → α → Prop) (k : ℕ) (ρ : ℕ → ℝ) (G : ℝ) (D : Finset ℕ → ℝ)
    (hρ : ∀ p ∈ T, 0 ≤ ρ p ∧ ρ p ≤ 1) (hG : 0 ≤ G)
    (hD : ∀ S ⊆ T, 0 ≤ D S ∧ (S.card ≤ k →
      |hits Ω S A - G * ∏ p ∈ S, ρ p| ≤ D S)) :
    |avoid Ω T A - G * ∏ p ∈ T, (1 - ρ p)| ≤
      ∑ S ∈ T.powerset, ((if S.card = k then 2 * G * ∏ p ∈ S, ρ p else 0) + D S) := by
  let b (S : Finset ℕ) := G * ∏ p ∈ S, ρ p
  have e : |G * ∏ p ∈ T, (1 - ρ p) - ∑ S ∈ T.powerset, coeff k S * b S| ≤
      ∑ S ∈ T.powerset, edge k S * b S := by
    have e := mul_le_mul_of_nonneg_left (bonf T ρ hρ k) hG
    rw [← abs_of_nonneg hG, ← abs_mul, abs_of_nonneg hG, mul_sub, mul_sum, mul_sum] at e
    simpa only [b, mul_left_comm G] using e
  let c := ∑ S ∈ T.powerset, coeff k S * hits Ω S A
  let d := ∑ S ∈ T.powerset, coeff k S * b S
  refine (abs_sub_le _ c _).trans ?_
  refine (add_le_add (bonf_hits Ω T A k) ((abs_sub_le _ d _).trans
    (add_le_add le_rfl ((abs_sub_comm ..).le.trans e)))).trans ?_
  dsimp only [c, d]
  rw [← sum_sub_distrib]
  refine (add_le_add le_rfl (add_le_add (abs_sum_le_sum_abs ..) le_rfl)).trans ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  obtain ⟨hd, he⟩ := hD S (mem_powerset.mp hS)
  rw [← mul_sub, abs_mul]
  rcases lt_trichotomy S.card k with h|h|h
  · simpa [edge, coeff, h, h.ne] using he h.le
  · have hle : hits Ω S A - b S ≤ D S := (le_abs_self _).trans (he h.le)
    simp only [edge, coeff, h, lt_self_iff_false, ↓reduceIte, abs_zero, one_mul, zero_mul,
      zero_add]
    unfold b at *
    linarith
  · simpa [edge, coeff, h.not_ge, h.ne', h.not_gt] using hd

end Brun281.Core

end

-- Brun281Step
section

namespace Brun281.Core
open Finset

private theorem norm_prod (T : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ T, 0 ≤ f p) (X : ℝ) (hs : ∑ p ∈ T, f p ≤ X) :
    ∏ p ∈ T, (1 + f p) ≤ Real.exp X := by
  refine le_trans ?_ (Real.exp_le_exp.mpr hs)
  rw [Real.exp_sum]
  exact prod_le_prod (fun p hp => add_nonneg zero_le_one (hf p hp))
    (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)

private theorem norm_scaled (T : Finset ℕ) (ρ : ℕ → ℝ) (X : ℝ)
    (hρ : ∀ p ∈ T, 0 ≤ ρ p) (hs : ∑ p ∈ T, ρ p ≤ X)
    (B : ℝ) (hB : 0 ≤ B) :
    ∏ p ∈ T, (1 + B * ρ p) ≤ Real.exp (B*X) := by
  refine norm_prod T _ (fun p hp => mul_nonneg hB (hρ p hp)) _ ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hs hB

theorem norm_lower (T : Finset ℕ) (ρ : ℕ → ℝ) (X Q : ℝ)
    (hρ : ∀ p ∈ T, 0 ≤ ρ p ∧ ρ p ≤ 1 ∧ 1 ≤ (1 - ρ p)*Q)
    (hs : ∑ p ∈ T, ρ p ≤ X) (hQ : 0 ≤ Q) :
    1 ≤ (∏ p ∈ T, (1 - ρ p)) * Real.exp (Q*X) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (norm_scaled T ρ X (fun p hp => (hρ p hp).1) hs Q hQ)
    (prod_nonneg fun p hp => sub_nonneg.mpr (hρ p hp).2.1))
  rw [← prod_mul_distrib]
  apply one_le_prod
  intro p hp
  nlinarith [mul_le_mul_of_nonneg_right (hρ p hp).2.2 (hρ p hp).1]

private theorem tail_bound (T : Finset ℕ) (ρ : ℕ → ℝ) (X G B : ℝ) (k : ℕ)
    (hρ : ∀ p ∈ T, 0 ≤ ρ p) (hs : ∑ p ∈ T, ρ p ≤ X)
    (hG : 0 ≤ G) (hB : 0 < B) :
    (∑ S ∈ T.powerset, if S.card = k then 2 * G * ∏ p ∈ S, ρ p else 0) ≤
      2 * G / B^k * Real.exp (B*X) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (norm_scaled T ρ X hρ hs B hB.le) (by positivity))
  rw [prod_one_add, mul_sum]
  apply sum_le_sum
  intro S hS
  rw [prod_mul_distrib, prod_const]
  split
  · rename_i h
    rw [h, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  · have hh := prod_nonneg fun p hp => hρ p (mem_powerset.mp hS hp)
    positivity

private theorem count_bound (T : Finset ℕ) (z e : ℝ) (k : ℕ)
    (hz : 2 ≤ z) (ht : (T.card : ℝ) ≤ z) (he : 0 ≤ e) :
    (∑ S ∈ T.powerset, e * z^k * ∏ _p ∈ S, z⁻¹) ≤ e * z^(k+2) := by
  have h : 0 < z := by linarith
  have hn := norm_prod T (fun _ => z⁻¹) (fun _ _ => by positivity) 1 (by
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact (div_le_one h).mpr ht)
  have h4 : Real.exp 1 ≤ z^2 := by
    nlinarith [Real.exp_one_lt_d9]
  rw [← mul_sum, ← prod_one_add, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn.trans h4) (by positivity)

theorem step {α : Type*} (Ω : Finset α) (T : Finset ℕ) (A : ℕ → α → Prop)
    (k : ℕ) (ρ : ℕ → ℝ) (X z G B τ e : ℝ) (hz : 2 ≤ z) (ht : (T.card : ℝ) ≤ z)
    (hρ : ∀ p ∈ T, 0 ≤ ρ p ∧ ρ p ≤ 1) (hs : ∑ p ∈ T, ρ p ≤ X)
    (hG : 0 ≤ G) (hB : 0 < B) (hτ : 0 ≤ τ) (he : 0 ≤ e)
    (hD : ∀ S ⊆ T, S.card ≤ k →
      |hits Ω S A - G * ∏ p ∈ S, ρ p| ≤ τ * G * (∏ p ∈ S, ρ p) + e) :
    |avoid Ω T A - G * ∏ p ∈ T, (1 - ρ p)| ≤
      2 * G / B^k * Real.exp (B*X) + τ * G * Real.exp X + e * z^(k+2) := by
  have hz' : 0 < z := by linarith
  let D (S : Finset ℕ) := τ * G * (∏ p ∈ S, ρ p) + e * z^k * ∏ _p ∈ S, z⁻¹
  have hn : ∀ p ∈ T, 0 ≤ ρ p := fun p hp => (hρ p hp).1
  refine (bonferroni Ω T A k ρ G D hρ hG ?_).trans ?_
  swap
  · dsimp only [D]
    rw [sum_add_distrib, sum_add_distrib, ← add_assoc]
    refine add_le_add (add_le_add (tail_bound T ρ X G B k hn hs hG hB) ?_)
      (count_bound T z e k hz ht he)
    rw [← mul_sum, ← prod_one_add]
    exact mul_le_mul_of_nonneg_left (norm_prod T ρ hn X hs) (by positivity)
  · intro S hS
    have hh := prod_nonneg fun p hp => hn p (hS hp)
    unfold D
    rw [prod_const, inv_pow, ← div_eq_mul_inv]
    refine ⟨by positivity, fun hk => (hD S hS hk).trans (add_le_add le_rfl ?_)⟩
    exact (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) hk) he)

theorem scale (X M G B D V : ℝ) (k : ℕ)
    (hM : 0 < M) (hG : 0 ≤ G)
    (hb : B = 2 * Real.exp X * M) (hd : D = 4 * Real.exp (B*X) * M)
    (hv : 1 ≤ V * M) :
    2 * G / B^k * Real.exp (B*X) + D / B^(k+1) * G * Real.exp X ≤ D / B^k * G * V := by
  have hp : 0 < B := by rw [hb]; positivity
  rw [hd, pow_succ]
  calc
    _ = (4 * Real.exp (B*X) / B^k * G) * 1 := by
      field_simp
      rw [hb]
      ring
    _ ≤ (4 * Real.exp (B*X) / B^k * G) * (V*M) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

end Brun281.Core

end

-- Brun281
section

namespace Brun281
open Finset Brun281.Core
open scoped Classical

private def power (C k : ℕ) := 2 * ((C + 1) * k + C + 3)

private theorem grow (C k z : ℕ) (E : ℝ) (hE : 0 ≤ E) :
    (z.sqrt : ℝ)^power C (k+1) * (z : ℝ)^(k*C) * E * (z : ℝ)^(k+2) ≤
      (z : ℝ)^power C k * E := by
  have h : (z.sqrt : ℝ)^2 ≤ (z : ℝ) := by
    exact_mod_cast Nat.le_sqrt'.mp (le_refl z.sqrt)
  unfold power
  rw [pow_mul, mul_right_comm _ E, mul_assoc _ ((z : ℝ)^(k*C)), ← pow_add]
  refine mul_le_mul_of_nonneg_right ?_ hE
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h ((C+1)*(k+1)+C+3)) (by positivity)).trans_eq ?_
  rw [← pow_add]
  ring

private theorem boundρ (R p : ℕ) (r : ℝ) (hp : 0 < p)
    (hr : r ≤ (R : ℝ) / p) (hr' : r ≤ 1 - 1 / (p : ℝ)^3) :
    1 ≤ (1-r) * (2 * ((R : ℝ)+1))^3 := by
  have pos : (0 : ℝ) < p := by exact_mod_cast hp
  have zero : (0 : ℝ) ≤ R := by positivity
  rcases le_total (p : ℝ) (2*((R : ℝ)+1)) with h|h
  · calc
      _ = (1 / (p : ℝ)^3) * (p : ℝ)^3 := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul (by linarith) (pow_le_pow_left₀ pos.le h _) (by positivity)
        (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ)^3 by positivity])
  · have hm : r ≤ 1/2 := hr.trans ((div_le_iff₀ pos).mpr (by linarith))
    have hq : (2 : ℝ)^3 ≤ (2 * ((R : ℝ)+1))^3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    nlinarith

private theorem abs_cost (S : Finset ℕ) (k C z : ℕ) (hS : S.card ≤ k)
    (hz : 1 ≤ z) (hle : ∀ p ∈ S, p ≤ z) :
    ((∏ p ∈ S, p : ℕ) : ℝ)^C ≤ (z : ℝ)^(k*C) := by
  rw [pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h : (∏ p ∈ S, p) ≤ ∏ _p ∈ S, z :=
    prod_le_prod (fun _ _ => Nat.zero_le _) hle
  rw [prod_const] at h
  exact_mod_cast h.trans (Nat.pow_le_pow_right hz hS)

private theorem prefilt {α : Type*} (Ω : Finset α) (P S U : Finset ℕ)
    (hS : S ⊆ P) (hU : U ⊆ P) (hd : Disjoint S U)
    (A : ℕ → α → Prop) (ρ : ℕ → ℝ) (N E : ℝ) (C : ℕ)
    (hc : ∀ T ⊆ P, |hits Ω T A - N * ∏ p ∈ T, ρ p| ≤
        ((∏ p ∈ T, p : ℕ) : ℝ)^C * E) :
    ∀ T ⊆ U, |hits (Ω.filter (fun x => ∀ p ∈ S, A p x)) T A -
      (N * ∏ p ∈ S, ρ p) * ∏ p ∈ T, ρ p| ≤
      ((∏ p ∈ T, p : ℕ) : ℝ)^C * (((∏ p ∈ S, p : ℕ) : ℝ)^C * E) := by
  classical
  intro T hT
  have hd' := hd.mono_right hT
  have q := hc (S ∪ T) (union_subset hS (hT.trans hU))
  rw [prod_union hd', prod_union hd', Nat.cast_mul, mul_pow, ← mul_assoc N,
    mul_comm (((∏ p ∈ S, p : ℕ) : ℝ)^C), mul_assoc _ _ E] at q
  simpa only [hits, filter_filter, Finset.forall_mem_union] using q

private theorem sieve_aux {α : Type*} (R C : ℕ) (X B D W : ℝ)
    (hM : ∀ y : ℕ, ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≤ y ∧ y < p * p) →
      (R : ℝ) * (∑ p ∈ T, (1 : ℝ) / p) ≤ X)
    (hw : W = Real.exp ((2 * ((R : ℝ)+1))^3 * X))
    (hb : B = 2 * Real.exp X * W) (hd : D = 4 * Real.exp (B*X) * W)
    (A : ℕ → α → Prop) (ρ : ℕ → ℝ) (z k : ℕ) (Ω : Finset α) (P : Finset ℕ)
    (N E : ℝ) (hz : 1 ≤ z) (hn : 0 ≤ N) (he : 0 ≤ E)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ z)
    (hr : ∀ p ∈ P, 0 ≤ ρ p ∧ ρ p ≤ (R : ℝ) / p ∧ ρ p ≤ 1 - 1 / (p : ℝ)^3)
    (hc : ∀ T ⊆ P, |hits Ω T A - N * ∏ p ∈ T, ρ p| ≤
        ((∏ p ∈ T, p : ℕ) : ℝ)^C * E) :
    |avoid Ω P A - N * ∏ p ∈ P, (1 - ρ p)| ≤
      D / B^k * N * (∏ p ∈ P, (1 - ρ p)) + (z : ℝ)^power C k * E := by
  have hW : 0 < W := by rw [hw]; positivity
  have hB : 0 < B := by rw [hb]; positivity
  have hD : 0 < D := by rw [hd]; positivity
  induction z using Nat.strong_induction_on generalizing k Ω P N E with
  | h z ih =>
    by_cases h : z = 1
    · subst z
      have p0 : P = ∅ := eq_empty_of_forall_notMem fun p h =>
        (by have := (hp p h).1.two_le; have := (hp p h).2; omega)
      subst P
      have t := hc ∅ (empty_subset _)
      simp only [hits, avoid, notMem_empty, IsEmpty.forall_iff,
        implies_true, filter_true, prod_empty, mul_one, Nat.cast_one, one_pow, one_mul] at t ⊢
      exact t.trans (le_add_of_nonneg_left (by positivity))
    have hz2 : 2 ≤ z := by omega
    let U := P.filter (fun p => p ≤ z.sqrt)
    let T := P \ U
    have hu : U ⊆ P := filter_subset ..
    have ht : T ⊆ P := sdiff_subset
    have dis : Disjoint U T := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    have un : U ∪ T = P := union_sdiff_of_subset hu
    have lo (p) (h : p ∈ U) : p.Prime ∧ p ≤ z.sqrt :=
      ⟨(hp p (hu h)).1, (mem_filter.mp h).2⟩
    have up (p) (h : p ∈ T) : p.Prime ∧ p ≤ z ∧ z < p*p := by
      obtain ⟨a,b⟩ := hp p (ht h)
      exact ⟨a,b,Nat.sqrt_lt.mp (lt_of_not_ge
        fun c => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨ht h,c⟩))⟩
    have hsize : (T.card : ℝ) ≤ (z : ℝ) := by
      have hs : T ⊆ Icc 1 z := fun p h => mem_Icc.mpr ⟨(up p h).1.pos, (up p h).2.1⟩
      exact_mod_cast (show T.card ≤ z by simpa using card_le_card hs)
    have hs : ∑ p ∈ T, ρ p ≤ X := by
      refine le_trans ?_ (hM z T up)
      rw [mul_sum]
      exact sum_le_sum fun p h => by simpa only [mul_one_div] using (hr p (ht h)).2.1
    have rh (p) (h : p ∈ P) : 0 ≤ ρ p ∧ ρ p ≤ 1 :=
      ⟨(hr p h).1, (hr p h).2.2.trans (sub_le_self _ (by positivity))⟩
    have weight : 1 ≤ (∏ p ∈ T, (1 - ρ p)) * W := by
      rw [hw]
      refine norm_lower T ρ X _ ?_ hs (by positivity)
      intro p h
      obtain ⟨_,a,b⟩ := hr p (ht h)
      exact ⟨(rh p (ht h)).1, (rh p (ht h)).2, boundρ R p (ρ p) (up p h).1.pos a b⟩
    let G := N * ∏ p ∈ U, (1 - ρ p)
    let Ω' := Ω.filter fun x => ∀ p ∈ U, ¬ A p x
    have hG : 0 ≤ G := mul_nonneg hn (prod_nonneg fun p h => sub_nonneg.mpr (rh p (hu h)).2)
    have av : avoid Ω P A = avoid Ω' T A := by
      simp only [avoid, Ω', filter_filter, ← forall_mem_union, un]
    rw [av, ← un, prod_union dis, ← mul_assoc N, mul_assoc _ N, ← mul_assoc N, ← mul_assoc (D / B^k)]
    change |avoid Ω' T A - G * ∏ p ∈ T, (1 - ρ p)| ≤
      D / B^k * G * (∏ p ∈ T, (1 - ρ p)) + _
    refine (step Ω' T A k ρ X z G B (D / B^(k+1))
      ((z.sqrt : ℝ)^power C (k+1) * (z : ℝ)^(k*C) * E)
      (by exact_mod_cast hz2) hsize (fun p h => rh p (ht h)) hs hG hB
      (by positivity) (by positivity) ?_).trans (add_le_add
        (scale X W G B D _ k hW hG hb hd weight) (grow C k z E he))
    intro S hS hcard
    let d : ℝ := (↑(∏ p ∈ S, p : ℕ) : ℝ)
    have hsp : S ⊆ P := hS.trans ht
    have hh := ih z.sqrt (Nat.sqrt_lt_self hz2) (k+1)
      (Ω.filter fun x => ∀ p ∈ S, A p x) U (N * ∏ p ∈ S, ρ p) (d^C * E)
      (Nat.sqrt_pos.mpr hz)
      (mul_nonneg hn (prod_nonneg fun p h => (hr p (hsp h)).1)) (by unfold d; positivity)
      lo (fun p h => hr p (hu h))
      (prefilt Ω P S U hsp hu (dis.symm.mono_left hS) A ρ N E C hc)
    have eq : hits Ω' S A = avoid (Ω.filter fun x => ∀ p ∈ S, A p x) U A := by
      simp only [Ω', hits, avoid, filter_filter, and_comm]
    rw [eq]
    have dc : d^C ≤ (z : ℝ)^(k*C) := abs_cost S k C z hcard hz fun p h => (hp p (hsp h)).2
    unfold G
    rw [mul_right_comm N]
    refine hh.trans (add_le_add (le_of_eq (by ring)) ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dc (by positivity)) he

theorem sieve : Sieve := by
  intro R C M ε hε hm
  let X := (R : ℝ) * M
  let W := Real.exp ((2 * ((R : ℝ)+1))^3 * X)
  let B := 2 * Real.exp X * W
  let D := 4 * Real.exp (B*X) * W
  have hM : 0 ≤ M := by simpa using hm 0 ∅ (by simp)
  have hX : 0 ≤ X := by unfold X; positivity
  have hW : 1 ≤ W := Real.one_le_exp_iff.mpr (by positivity)
  have hB : 1 < B := by
    have hx := Real.one_le_exp_iff.mpr hX
    unfold B
    nlinarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (D/ε) hB
  refine ⟨power C k, ?_⟩
  intro α z Ω P A ρ N E hz hn he hp hr hc
  have ht : D / B^k ≤ ε := by
    rw [div_le_iff₀ (pow_pos (by linarith) k), mul_comm]
    exact ((div_lt_iff₀ hε).mp hk).le
  have hu : 0 ≤ ∏ p ∈ P, (1 - ρ p) :=
    prod_nonneg fun p h => sub_nonneg.mpr ((hr p h).2.2.trans (sub_le_self _ (by positivity)))
  exact (sieve_aux R C X B D W (fun y T h =>
    mul_le_mul_of_nonneg_left (hm y T h) (by positivity)) rfl rfl rfl
    A ρ z k Ω P N E (by omega) hn he hp hr hc).trans
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hn) hu) le_rfl)

end Brun281

end

-- Brun281BoxDefs
section

namespace Brun281
open Finset
open scoped Classical

def box {n : ℕ} (a H : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i => Ico (a i) (a i + H i)

noncomputable def res {n : ℕ} (A : ℕ → (Fin n → ℕ) → Prop) (p : ℕ) : ℝ :=
  hits (box 0 (fun _ => p)) {p} A / (p : ℝ)^n

noncomputable def res1 (A : ℕ → ℕ → Prop) (p : ℕ) : ℝ :=
  hits (range p) {p} A / (p : ℝ)

def BoxError : Prop :=
  ∀ {n : ℕ} (a H : Fin n → ℕ) (A : ℕ → (Fin n → ℕ) → Prop) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime) → (∀ i, 1 ≤ H i) →
    (∀ p ∈ P, ∀ x y, (∀ i, Nat.ModEq p (x i) (y i)) → (A p x ↔ A p y)) →
    |hits (box a H) P A - (∏ i, (H i : ℝ)) * ∏ p ∈ P, res A p| ≤
      ((∏ p ∈ P, p : ℕ) : ℝ)^(2*n+1) * ((∏ i, (H i : ℝ)) * ∑ i, 1 / (H i : ℝ))

def IntervalError : Prop :=
  ∀ (a H : ℕ) (A : ℕ → ℕ → Prop) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime) →
    (∀ p ∈ P, ∀ x y, Nat.ModEq p x y → (A p x ↔ A p y)) →
    |hits (Ico a (a+H)) P A - (H : ℝ) * ∏ p ∈ P, res1 A p| ≤
      ((∏ p ∈ P, p : ℕ) : ℝ)^3 * 1

end Brun281

end

-- Brun281CRT
section

namespace Brun281
open Finset
open scoped Classical

theorem mem_box {n : ℕ} {x a H : Fin n → ℕ} :
    x ∈ box a H ↔ ∀ i, a i ≤ x i ∧ x i < a i + H i := by
  simp only [box, Fintype.mem_piFinset, mem_Ico]

theorem card_box {n : ℕ} (a H : Fin n → ℕ) : (box a H).card = ∏ i, H i := by
  simp [box, Fintype.card_piFinset]

private theorem combine (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (x y : ℕ)
    (h : ∀ p ∈ P, Nat.ModEq p x y) : Nat.ModEq (∏ p ∈ P, p) x y := by
  induction P using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert p P h0 ih =>
    have hs (q) (hq : q ∈ P) := hp q (mem_insert_of_mem hq)
    have co : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr
      fun q hq => (Nat.coprime_primes (hp p (mem_insert_self ..)) (hs q hq)).mpr
        fun e => h0 (e ▸ hq)
    rw [prod_insert h0, ← Nat.modEq_and_modEq_iff_modEq_mul co]
    exact ⟨h p (mem_insert_self ..), ih hs (fun q hq => h q (mem_insert_of_mem hq))⟩

namespace Crt

theorem exact_box {n : ℕ} (a : Fin n → ℕ) (A : ℕ → (Fin n → ℕ) → Prop) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, ∀ x y, (∀ i, Nat.ModEq p (x i) (y i)) → (A p x ↔ A p y)) :
    hits (box a (fun _ => ∏ p ∈ P, p)) P A =
      (↑(∏ p ∈ P, p : ℕ) : ℝ)^n * ∏ p ∈ P, res A p := by
  let d := ∏ p ∈ P, p
  let U := box a (fun _ => d)
  let Z (p : ℕ) : Finset (Fin n → ℕ) := box 0 (fun _ => p)
  let f (x : Fin n → ℕ) (p : P) (i : Fin n) := x i % p.val
  have hf (x : Fin n → ℕ) (p : P) : f x p ∈ Z p := by
    simp only [Z, mem_box, Pi.zero_apply, zero_add]
    exact fun i => ⟨Nat.zero_le _, Nat.mod_lt _ (hp p p.property).pos⟩
  have inj : Set.InjOn f U := by
    intro x hx y hy eq
    funext i
    have h := combine P hp (x i) (y i)
      fun p hp => congrFun (congrFun eq ⟨p,hp⟩) i
    obtain ⟨x1,x2⟩ := mem_box.mp hx i
    obtain ⟨y1,y2⟩ := mem_box.mp hy i
    change Nat.ModEq d (x i) (y i) at h
    have h' : Nat.ModEq d (x i-a i) (y i-a i) := Nat.ModEq.add_left_cancel' (a i)
      (by rwa [Nat.add_sub_of_le x1, Nat.add_sub_of_le y1])
    have := h'.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have all : U.image f = Fintype.piFinset (fun p : P => Z p) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact Fintype.mem_piFinset.mpr (hf x)
    · rw [card_image_of_injOn inj, Fintype.card_piFinset]
      simp only [U, Z, card_box, prod_const, card_univ, Fintype.card_fin, d]
      rw [prod_pow, prod_coe_sort (f := fun x : ℕ => x)]
  let W (p : ℕ) := (Z p).filter (A p)
  have eq : (U.filter fun x => ∀ p ∈ P, A p x).card = ∏ p ∈ P, (W p).card := by
    have pair (x : Fin n → ℕ) (p : P) : A p x ↔ A p (f x p) :=
      ha p p.property x (f x p) fun i => by
        change x i % p.val = (x i % p.val) % p.val
        rw [Nat.mod_mod]
    suffices eq : (U.filter fun x => ∀ p ∈ P, A p x).image f =
        Fintype.piFinset (fun p : P => W p) by
      have hi : Set.InjOn f (U.filter fun x => ∀ p ∈ P, A p x) := by
        apply inj.mono
        exact coe_subset.mpr (filter_subset ..)
      rw [← card_image_of_injOn hi, eq, Fintype.card_piFinset, prod_coe_sort (f := fun p => (W p).card)]
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact Fintype.mem_piFinset.mpr fun p => mem_filter.mpr
        ⟨hf x p, (pair x p).mp ((mem_filter.mp hx).2 p p.property)⟩
    · intro hy
      have m := Fintype.mem_piFinset.mp hy
      have m' : y ∈ U.image f := all.symm ▸ (Fintype.mem_piFinset.mpr fun p =>
        (mem_filter.mp (m p)).1)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m'
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,fun p h =>
        (pair x ⟨p,h⟩).mpr (mem_filter.mp (m ⟨p,h⟩)).2⟩,rfl⟩
  have hd : 0 < d := prod_pos fun p h => (hp p h).pos
  have nr (p : ℕ) : res A p = ((W p).card : ℝ)/(p : ℝ)^n := by
    simp [res, hits, W, Z]
  change ((U.filter fun x => ∀ p ∈ P, A p x).card : ℝ) = _
  rw [eq, Nat.cast_prod]
  simp_rw [nr]
  unfold d at hd
  rw [prod_div_distrib, prod_pow, Nat.cast_prod, mul_div_cancel₀ _ (by exact pow_ne_zero n (by rw [← Nat.cast_prod]; positivity))]

end Crt
end Brun281

end

-- Brun281Box
section

namespace Brun281
open Finset
open scoped Classical

private theorem move_bound {n : ℕ} (H : Fin n → ℕ) (hh : ∀ i, 1 ≤ H i) (d : ℕ)
    (S : Finset (Fin n)) :
    (∏ i ∈ S, (H i : ℝ)) - (∏ i ∈ S, ((H i - d : ℕ) : ℝ)) ≤
      (d : ℝ) * ((∏ i ∈ S, (H i : ℝ)) * ∑ i ∈ S, 1 / (H i : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have hpos : (0 : ℝ) < H i := by exact_mod_cast (show 0 < H i from hh i)
    have hle : (H i : ℝ) ≤ d + ((H i - d : ℕ) : ℝ) := by
      exact_mod_cast (show H i ≤ d + (H i - d) by omega)
    have hpl : (∏ j ∈ S, ((H j - d : ℕ) : ℝ)) ≤ ∏ j ∈ S, (H j : ℝ) :=
      prod_le_prod (fun _ _ => by positivity) fun j _ => by exact_mod_cast Nat.sub_le (H j) d
    have hp : ∀ a b : ℝ, (d : ℝ) * ((H i : ℝ) * a * (1/(H i : ℝ) + b)) =
        d * a + (H i : ℝ) * (d * (a * b)) := by
      intro a b; field_simp
    rw [hp]
    linarith only [mul_le_mul_of_nonneg_left ih hpos.le,
      mul_le_mul_of_nonneg_left hpl (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_right hle
        (show (0 : ℝ) ≤ ∏ j ∈ S, ((H j - d : ℕ) : ℝ) by positivity)]

private theorem crop {α : Type*} (U V W : Finset α) (P : Finset ℕ) (A : ℕ → α → Prop)
    (hu : W ⊆ U) (hv : W ⊆ V) :
    hits U P A - hits V P A ≤ (U.card : ℝ) - W.card := by
  let f := fun x => ∀ p ∈ P, A p x
  have hs : U.filter f ⊆ (V.filter f) ∪ (U \ W) := by
    intro x hx
    obtain ⟨m,r⟩ := mem_filter.mp hx
    by_cases k : x ∈ W
    · exact mem_union_left _ (mem_filter.mpr ⟨hv k,r⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨m,k⟩)
  have hh := (card_le_card hs).trans (card_union_le ..)
  have hi := card_sdiff_add_card_eq_card hu
  unfold hits
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  exact_mod_cast (show (U.filter f).card + W.card ≤ U.card + (V.filter f).card by omega)

private theorem hits_move {n : ℕ} (a H v : Fin n → ℕ) (hh : ∀ i, 1 ≤ H i)
    (P : Finset ℕ) (A : ℕ → (Fin n → ℕ) → Prop) (d : ℕ) (hv : ∀ i, v i ≤ d) :
    |hits (box a H) P A - hits (box (a+v) H) P A| ≤
      (d : ℝ) * ((∏ i, (H i : ℝ)) * ∑ i, 1 / (H i : ℝ)) := by
  let U := box (a+v) (fun i => H i - d)
  have hs : U ⊆ box a H := by
    intro x hx
    exact mem_box.mpr fun i => by
      have := mem_box.mp hx i
      have := hv i
      simp only [Pi.add_apply] at *
      omega
  have ht : U ⊆ box (a+v) H := by
    intro x hx
    exact mem_box.mpr fun i => by
      have := mem_box.mp hx i
      omega
  apply abs_sub_le_iff.mpr
  constructor
  · refine (crop _ _ _ P A hs ht).trans ?_
    simpa only [U, card_box, Nat.cast_prod] using move_bound H hh d univ
  · refine (crop _ _ _ P A ht hs).trans ?_
    simpa only [U, card_box, Nat.cast_prod] using move_bound H hh d univ

private theorem shift_box {n : ℕ} (a H v : Fin n → ℕ) (P : Finset ℕ)
    (A : ℕ → (Fin n → ℕ) → Prop) :
    hits (box (a+v) H) P A = ∑ x ∈ box a H, if ∀ p ∈ P, A p (x+v) then 1 else 0 := by
  have hb : box (a+v) H = (box a H).image fun x => x+v := by
    ext y
    rw [mem_image]
    constructor
    · intro h
      refine ⟨y-v, mem_box.mpr (fun i => ?_), ?_⟩
      · have := mem_box.mp h i
        simp only [Pi.add_apply, Pi.sub_apply] at *
        omega
      · funext i
        have := mem_box.mp h i
        simp only [Pi.add_apply, Pi.sub_apply] at *
        omega
    · rintro ⟨x,h,rfl⟩
      apply mem_box.mpr
      intro i
      have := mem_box.mp h i
      simp only [Pi.add_apply]
      omega
  unfold hits
  rw [hb, filter_image, card_image_of_injective _ (fun _ _ eq => add_right_cancel eq), sum_boole]


private theorem average {α : Type*} (s : Finset α) (f : α → ℝ) (x y e : ℝ)
    (hs : 0 < s.card) (h : ∑ v ∈ s, f v = (s.card : ℝ) * y)
    (h' : ∀ v ∈ s, |x - f v| ≤ e) : |x - y| ≤ e := by
  have t : |∑ v ∈ s, (x - f v)| ≤ ∑ _ ∈ s, e :=
    (abs_sum_le_sum_abs ..).trans (sum_le_sum h')
  have p : (0 : ℝ) < s.card := by exact_mod_cast hs
  rw [sum_sub_distrib, h, sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul,
    ← mul_sub, abs_mul, abs_of_pos p] at t
  exact (mul_le_mul_iff_right₀ p).mp t

theorem box_error_strong {n : ℕ} (a H : Fin n → ℕ) (A : ℕ → (Fin n → ℕ) → Prop)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hH : ∀ i, 1 ≤ H i)
    (hA : ∀ p ∈ P, ∀ x y, (∀ i, Nat.ModEq p (x i) (y i)) → (A p x ↔ A p y)) :
    |hits (box a H) P A - (∏ i, (H i : ℝ)) * ∏ p ∈ P, res A p| ≤
      ((∏ p ∈ P, p : ℕ) : ℝ) * ((∏ i, (H i : ℝ)) * ∑ i, 1 / (H i : ℝ)) := by
  let d := ∏ p ∈ P, p
  let V := box (0 : Fin n → ℕ) (fun _ => d)
  have hd : 0 < d := prod_pos fun p h => (hP p h).pos
  have hc : V.card = d^n := by simp [V, card_box]
  refine average V (fun v => hits (box (a+v) H) P A) _ _ _ (by rw [hc]; positivity) ?_ ?_
  · simp_rw [shift_box a H]
    rw [sum_comm]
    have ex (x : Fin n → ℕ) :
        (∑ v ∈ V, if ∀ p ∈ P, A p (x+v) then (1 : ℝ) else 0) =
          (d : ℝ)^n * ∏ p ∈ P, res A p := by
      have t := shift_box 0 (fun _ => d) x P A
      rw [zero_add, Crt.exact_box x A P hP hA] at t
      simpa only [V, add_comm x] using t.symm
    simp_rw [ex]
    rw [sum_const, nsmul_eq_mul, hc, card_box, Nat.cast_pow, Nat.cast_prod]
    ring
  · intro v hv
    exact hits_move a H v hH P A d fun i =>
      le_of_lt (by simpa using (mem_box.mp hv i).2)

theorem box_error : BoxError := by
  intro n a H A P hp hh ha
  have hd : 0 < ∏ p ∈ P, p := prod_pos fun p h => (hp p h).pos
  refine (box_error_strong a H A P hp hh ha).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact le_self_pow₀ (by exact_mod_cast hd) (by omega)



private theorem hits_one (a H : ℕ) (A : ℕ → ℕ → Prop) (P : Finset ℕ) :
    hits (box (n:=1) (fun _ => a) (fun _ => H)) P (fun p x => A p (x 0)) =
      hits (Ico a (a+H)) P A := by
  let f (x : ℕ) (_ : Fin 1) := x
  have hi : Function.Injective f := fun _ _ e => congrFun e 0
  have hb : box (n:=1) (fun _ => a) (fun _ => H) = (Ico a (a+H)).image f := by
    ext y
    rw [mem_image]
    constructor
    · intro hy
      exact ⟨y 0, mem_Ico.mpr (mem_box.mp hy 0), funext fun i => congrArg y (Subsingleton.elim 0 i)⟩
    · rintro ⟨x,hx,rfl⟩
      exact mem_box.mpr fun _ => mem_Ico.mp hx
  unfold hits
  rw [hb, filter_image, card_image_of_injective _ hi]

theorem interval_error : IntervalError := by
  intro a H A P hp ha
  by_cases h : H = 0
  · subst H
    simp [hits]
    positivity
  let A' (p : ℕ) (x : Fin 1 → ℕ) := A p (x 0)
  have t := box_error (n:=1) (fun _ => a) (fun _ => H) A' P hp (fun _ => by omega)
    (fun p h x y e => ha p h (x 0) (y 0) (e 0))
  have eq (p : ℕ) : res A' p = res1 A p := by
    unfold res res1 A'
    change hits (box (n:=1) (fun _ => 0) (fun _ => p)) _ _ / _ = _
    rw [hits_one, pow_one, zero_add, Nat.Ico_zero_eq_range]
  simp_rw [eq] at t
  rw [hits_one] at t
  simpa [Fin.sum_univ_one, Fin.prod_univ_one, h] using t

end Brun281

end

-- Disp281Sieve
section

open Finset
open scoped Classical
namespace Log281.Dyad

noncomputable def qs (L z : ℕ) := (range (z+1)).filter fun p => p.Prime ∧ ¬ p ∣ L

theorem mem_qs {L z p : ℕ} : p ∈ qs L z ↔ p.Prime ∧ p ≤ z ∧ ¬ p ∣ L := by
  simp [qs, and_left_comm]

theorem odd_qs {L z p : ℕ} (hl : 2 ∣ L) (hp : p ∈ qs L z) : 3 ≤ p := by
  have h := (mem_qs.mp hp).1.two_le
  have n : p ≠ 2 := fun e => (mem_qs.mp hp).2.2 (e.symm ▸ hl)
  omega

theorem mem_ks {L z Y k : ℕ} : k ∈ ks L z Y ↔
    (Y ≤ k ∧ k < Y+Y) ∧ ∀ p ∈ qs L z, ¬ p ∣ 1+L*k := by
  simp only [ks, mem_filter, mem_Ico]
  refine and_congr_right fun _ => ⟨fun h p hp => h p (mem_qs.mp hp).1 (mem_qs.mp hp).2.1, ?_⟩
  intro h p hp hz
  by_cases hx : p ∣ L
  · rw [Nat.dvd_add_left (dvd_mul_of_dvd_left hx k)]
    exact hp.not_dvd_one
  exact h p (mem_qs.mpr ⟨hp,hz,hx⟩)

noncomputable def pairs (L z Y h : ℕ) : ℝ :=
  (((ks L z Y).filter fun k => k+h ∈ ks L z Y).card : ℝ)

def forbid (L h p k : ℕ) := p ∣ 1+L*k ∨ p ∣ 1+L*(k+h)

theorem avoids (L z Y h : ℕ) (hy : h ≤ Y) :
    pairs L z Y h = Brun281.avoid (Ico Y (Y+(Y-h))) (qs L z) (forbid L h) := by
  unfold pairs Brun281.avoid
  congr 2
  ext k
  simp only [mem_filter, mem_ks, mem_Ico, forbid, not_or, forall_and]
  grind

private theorem one_root (p L h : ℕ) (hp : p.Prime) (hn : ¬ p ∣ L) :
    ((range p).filter (fun k => p ∣ 1+L*(k+h))).card = 1 := by
  let f (k : ℕ) := (1+L*(k+h)) % p
  have hi : Set.InjOn f (range p) := by
    intro x hx y hy eq
    have m : Nat.ModEq p (1+L*(x+h)) (1+L*(y+h)) := eq
    have hc := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hn)
      (Nat.ModEq.add_left_cancel' 1 m)
    exact (Nat.ModEq.add_right_cancel' h hc).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have all : (range p).image f = range p := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.mod_lt _ hp.pos)
    · exact (card_image_of_injOn hi).symm.le
  have hz : 0 ∈ (range p).image f := all.symm ▸ mem_range.mpr hp.pos
  obtain ⟨k,hk,h0⟩ := mem_image.mp hz
  suffices e : (range p).filter (fun x => p ∣ 1+L*(x+h)) = {k} by simp [e]
  ext x
  simp only [mem_filter, mem_singleton, Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun ⟨hx,he⟩ => hi hx hk (he.trans h0.symm), fun e => e.symm ▸ ⟨hk,h0⟩⟩

noncomputable def roots (h p : ℕ) : ℝ := if p ∣ h then 1 else 2

private theorem residue {L z p : ℕ} (hp : p ∈ qs L z) (h : ℕ) :
    Brun281.res1 (forbid L h) p = roots h p / (p : ℝ) := by
  obtain ⟨pp,_,hn⟩ := mem_qs.mp hp
  have a := one_root p L 0 pp hn
  simp only [add_zero] at a
  have b := one_root p L h pp hn
  unfold Brun281.res1 Brun281.hits
  simp only [mem_singleton, forall_eq, forbid, roots]
  split
  · rename_i hd
    simp_rw [Nat.mul_add L _ h, ← add_assoc, Nat.dvd_add_left (dvd_mul_of_dvd_right hd L), or_self]
    rw [a, Nat.cast_one]
  · rename_i hd
    let u := (range p).filter fun k => p ∣ 1+L*k
    let v := (range p).filter fun k => p ∣ 1+L*(k+h)
    have hu : Disjoint u v := by
      apply disjoint_left.mpr
      intro k hk hv
      have m := (mem_filter.mp hv).2
      rw [Nat.mul_add, ← add_assoc, Nat.dvd_add_right (mem_filter.mp hk).2] at m
      exact (pp.dvd_mul.mp m).elim hn hd
    rw [filter_or, card_union_of_disjoint hu, a, b]
    norm_num

noncomputable def factor (h p : ℕ) := 1 - roots h p / (p : ℝ)
noncomputable def dens (L z h : ℕ) := ∏ p ∈ qs L z, factor h p

theorem roots_le (h p : ℕ) : 0 ≤ roots h p ∧ roots h p ≤ 2 := by
  unfold roots
  split <;> norm_num

private theorem density_cond {L z p : ℕ} (hl : 2 ∣ L) (hp : p ∈ qs L z) (h : ℕ) :
    0 ≤ Brun281.res1 (forbid L h) p ∧ Brun281.res1 (forbid L h) p ≤ (2 : ℝ) / p ∧
      Brun281.res1 (forbid L h) p ≤ 1 - 1/(p : ℝ)^3 := by
  rw [residue hp]
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast odd_qs hl hp
  have h0 : (0 : ℝ) < p := by linarith
  have r := roots_le h p
  refine ⟨div_nonneg r.1 h0.le, div_le_div_of_nonneg_right r.2 h0.le, ?_⟩
  have t : 1 / (p : ℝ)^3 ≤ 1 / (p : ℝ) :=
    one_div_le_one_div_of_le h0 (le_self_pow₀ (by linarith) (by norm_num))
  have c : roots h p / (p : ℝ) + 1 / (p : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one h0]
    linarith
  linarith

theorem sieve (δ : ℝ) (hd : 0 < δ) :
    ∃ B : ℕ, ∀ L z Y h : ℕ, 2 ∣ L → 2 ≤ z → h ≤ Y →
      |pairs L z Y h - ((Y-h : ℕ) : ℝ) * dens L z h| ≤
      δ * ((Y-h : ℕ) : ℝ) * dens L z h + (z : ℝ)^B := by
  obtain ⟨B,hB⟩ := Brun281.sieve 2 3 4 δ hd Mert281.blocks
  refine ⟨B, ?_⟩
  intro L z Y h hl hz hy
  have hp : ∀ p ∈ qs L z, p.Prime ∧ p ≤ z :=
    fun p t => ⟨(mem_qs.mp t).1, (mem_qs.mp t).2.1⟩
  have he : ∀ p ∈ qs L z, ∀ x y, Nat.ModEq p x y →
      (forbid L h p x ↔ forbid L h p y) := by
    intro p _ x y eq
    exact or_congr (((eq.mul_left L).add_left 1).dvd_iff (dvd_refl p))
      ((((eq.add_right h).mul_left L).add_left 1).dvd_iff (dvd_refl p))
  have t := hB z (Ico Y (Y+(Y-h))) (qs L z) (forbid L h) (Brun281.res1 (forbid L h))
    (↑(Y-h : ℕ)) 1 hz (by positivity) zero_le_one hp
    (fun p t => density_cond hl t h)
    (fun T ht => Brun281.interval_error Y (Y-h) _ T (fun p t => (hp p (ht t)).1)
      (fun p t => he p (ht t)))
  have eq : (∏ p ∈ qs L z, (1 - Brun281.res1 (forbid L h) p)) = dens L z h :=
    prod_congr rfl fun p hp => by rw [residue hp]; rfl
  rw [eq, mul_one] at t
  rwa [avoids L z Y h hy]

end Log281.Dyad

end

-- Disp281Kernel
section

open Finset
open scoped Classical RealInnerProductSpace
namespace Log281.Dyad

private theorem group_pairs (L z Y : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ range Y, pairs L z Y h * f h =
      ∑ i ∈ ks L z Y, ∑ j ∈ ks L z Y, if i ≤ j then f (j-i) else 0 := by
  let K := ks L z Y
  have q (h : ℕ) : pairs L z Y h * f h = ∑ i ∈ K, if i+h ∈ K then f h else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp_rw [q]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun h _ => i+h)
  · intro h hh
    exact mem_filter.mpr ⟨(mem_filter.mp hh).2, Nat.le_add_right ..⟩
  · intro a _ b _ he
    omega
  · intro j hj
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    have eq : i+(j-i)=j := by omega
    have a := (mem_ks.mp hi).1
    have b := (mem_ks.mp hj).1
    exact ⟨j-i, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [eq]⟩, eq⟩
  · intro h _
    simp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma power_add (U : E →ₗᵢ[ℝ] E) (a b : ℕ) (x : E) :
    (U^(a+b)) x = (U^a) ((U^b) x) := by rw [pow_add]; rfl

noncomputable def cost (U : E →ₗᵢ[ℝ] E) (G : E) (c h : ℕ) :=
  (if h = 0 then 1 else 2) * (1 - ⟪G,(U^(c*h)) G⟫)

theorem cost_bound (U : E →ₗᵢ[ℝ] E) (G : E) (c h : ℕ) (hb : ‖G‖ ≤ 1) :
    0 ≤ cost U G c h ∧ cost U G c h ≤ 4 := by
  have a : ⟪G,(U^(c*h)) G⟫ ≤ 1 := by
    apply (real_inner_le_norm _ _).trans
    rw [LinearIsometry.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans hb
  have b : ⟪-G,(U^(c*h)) G⟫ ≤ 1 := by
    apply (real_inner_le_norm _ _).trans
    rw [norm_neg, LinearIsometry.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans hb
  rw [inner_neg_left] at b
  unfold cost
  split <;> constructor <;> linarith

theorem kernel (L z Y : ℕ) (U : E →ₗᵢ[ℝ] E) (G : E) (c : ℕ) :
    ∑ h ∈ range Y, pairs L z Y h * cost U G c h =
      ((ks L z Y).card : ℝ)^2 - ‖∑ k ∈ ks L z Y, (U^(c*k)) G‖^2 := by
  let F (i j : ℕ) := if i ≤ j then cost U G c (j-i) else 0
  have ex (i j : ℕ) : F i j + F j i = 2 * (1 - ⟪(U^(c*i)) G,(U^(c*j)) G⟫) := by
    have he (i j : ℕ) (h : i ≤ j) :
        ⟪(U^(c*i)) G,(U^(c*j)) G⟫ = ⟪G,(U^(c*(j-i))) G⟫ := by
      rw [show c*j=c*i+c*(j-i) by rw [← Nat.mul_add,Nat.add_sub_of_le h],
        power_add,LinearIsometry.inner_map_map]
    rcases lt_trichotomy i j with h|h|h
    · rw [he i j h.le]
      simp [F, cost, h.le, h.not_ge, Nat.sub_ne_zero_of_lt h]
    · subst j
      rw [he i i le_rfl]
      simp only [F, cost, le_refl, Nat.sub_self, ↓reduceIte]
      ring
    · rw [real_inner_comm,he j i h.le]
      simp [F, cost, h.le, h.not_ge, Nat.sub_ne_zero_of_lt h]
  rw [group_pairs]
  let K := ks L z Y
  change (∑ i ∈ K, ∑ j ∈ K, F i j) = _
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [sum_comm]
  simp_rw [← sum_add_distrib]
  simp only [ex, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq, K]
  ring

end Log281.Dyad

end

-- Disp281Periodic
section

open Finset Filter
open scoped Classical Topology RealInnerProductSpace
namespace Log281.Dyad

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem drift (F : ℕ → E) (hb : ∀ j, ‖F j‖ ≤ 1) (Y t : ℕ) :
    ‖(∑ k ∈ Ico Y (Y+Y), F k) - ∑ k ∈ Ico Y (Y+Y), F (k+t)‖ ≤ 2 * (t:ℝ) := by
  have h (a : ℕ) : ‖∑ k ∈ Ico a (a+t), F k‖ ≤ t := by
    refine (norm_sum_le ..).trans ((sum_le_sum fun k _ => hb k).trans ?_)
    simp
  have hu := sum_Ico_consecutive F (by omega : Y ≤ Y+Y) (by omega : Y+Y ≤ Y+Y+t)
  have hv := sum_Ico_consecutive F (by omega : Y ≤ Y+t) (by omega : Y+t ≤ Y+Y+t)
  rw [sum_Ico_add']
  rw [show (∑ k ∈ Ico Y (Y+Y), F k) - ∑ k ∈ Ico (Y+t) (Y+Y+t), F k =
      (∑ k ∈ Ico Y (Y+t), F k) - ∑ k ∈ Ico (Y+Y) (Y+Y+t), F k from
      sub_eq_sub_iff_add_eq_add.mpr (hu.trans hv.symm)]
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h Y) (h (Y+Y)))

private theorem drift_ks (L w Y t c : ℕ) (U : E →ₗᵢ[ℝ] E) (G : E) (hb : ‖G‖ ≤ 1)
    (ht : (∏ p ∈ qs L w, p) ∣ t) :
    ‖(∑ k ∈ ks L w Y, (U^(c*k)) G) -
      ∑ k ∈ ks L w Y, (U^(c*k)) ((U^(c*t)) G)‖ ≤ 2 * (t:ℝ) := by
  let P (k : ℕ) := ∀ p ∈ qs L w, ¬ p ∣ 1+L*k
  have per (k) : P (k+t) ↔ P k := by
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    have h := dvd_trans (dvd_prod_of_mem (fun p : ℕ => p) hp) ht
    rw [Nat.mul_add, ← add_assoc, Nat.dvd_add_left (dvd_mul_of_dvd_right h L)]
  let F (k : ℕ) := if P k then (U^(c*k)) G else 0
  have hf (k) : ‖F k‖ ≤ 1 := by unfold F; split <;> simp [hb]
  have h := drift F hf Y t
  have eq : ks L w Y = (Ico Y (Y+Y)).filter P := by
    ext i
    rw [mem_ks, mem_filter, mem_Ico]
  rw [eq, sum_filter, sum_filter]
  simpa only [F, per, Nat.mul_add, power_add] using h

theorem periodic (L w : ℕ) (U : E →ₗᵢ[ℝ] E) (G : E) (c : ℕ)
    (hb : ‖G‖ ≤ 1) (hd : Decay U G) (hc : 0 < c) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ Y : ℕ in atTop, ‖∑ k ∈ ks L w Y, (U^(c*k)) G‖ ≤ δ * Y := by
  let d := ∏ p ∈ qs L w, p
  have hdp : 0 < d := prod_pos fun p h => (mem_qs.mp h).1.pos
  obtain ⟨N,ha,hN⟩ := ((Metric.tendsto_nhds.mp (hd (c*d) (Nat.mul_pos hc hdp))
    (δ/2) (by positivity)).and (eventually_gt_atTop 0)).exists
  let W := ∑ i ∈ range N, (U^(c*d*i)) G
  have pn : (0:ℝ) < N := by exact_mod_cast hN
  have hn : ‖W‖ ≤ (N:ℝ) * (δ/2) := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at ha
    exact ((inv_mul_lt_iff₀ pn).mp ha).le
  obtain ⟨T,hT⟩ := exists_nat_gt ((2 * ((d*N : ℕ) : ℝ))/(δ/2))
  filter_upwards [eventually_ge_atTop T] with Y hy
  have hY : 2 * ((d*N : ℕ) : ℝ) ≤ Y * (δ/2) :=
    (div_le_iff₀ (by positivity)).mp (hT.le.trans (by exact_mod_cast hy))
  let K := ks L w Y
  let X := ∑ k ∈ K, (U^(c*k)) G
  let R (i : ℕ) := ∑ k ∈ K, (U^(c*k)) ((U^(c*d*i)) G)
  have hdif : ‖(N : ℝ) • X - ∑ k ∈ K, (U^(c*k)) W‖ ≤ (N : ℝ) * (Y * (δ/2)) := by
    have ae : (∑ k ∈ K, (U^(c*k)) W) = ∑ i ∈ range N, R i := by
      simp only [W, map_sum, R]
      exact sum_comm
    rw [ae, show (N:ℝ) • X = ∑ _ ∈ range N, X by simp [Nat.cast_smul_eq_nsmul], ← sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    have e : (N : ℝ) * (Y * (δ/2)) = ∑ _ ∈ range N, (Y : ℝ) * (δ/2) := by simp
    rw [e]
    apply sum_le_sum
    intro i hi
    have ht := drift_ks L w Y (d*i) c U G hb (dvd_mul_right d i)
    rw [← Nat.mul_assoc] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.mul_le_mul_left d (mem_range.mp hi).le : ((d*i : ℕ):ℝ) ≤ (d*N:ℕ))
      (by norm_num : (0:ℝ) ≤ 2)).trans hY)
  have hw : ‖∑ k ∈ K, (U^(c*k)) W‖ ≤ (Y : ℝ) * (N * (δ/2)) := by
    have hk : K.card ≤ Y := by
      simpa [K, ks] using card_filter_le (Ico Y (Y+Y))
        (fun k => ∀ p : ℕ, p.Prime → p ≤ w → ¬p ∣ 1+L*k)
    refine (norm_sum_le ..).trans ?_
    simp only [LinearIsometry.norm_map, sum_const, nsmul_eq_mul]
    exact mul_le_mul (by exact_mod_cast hk) hn (norm_nonneg _) (by positivity)
  have hx := (norm_le_norm_sub_add ((N : ℝ) • X)
    (∑ k ∈ K, (U^(c*k)) W)).trans (add_le_add hdif hw)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos pn] at hx
  refine (mul_le_mul_iff_right₀ pn).mp (hx.trans_eq ?_)
  ring

end Log281.Dyad

end

-- Disp281Dens
section

open Finset Mert281
open scoped Classical
namespace Log281.Dyad

noncomputable def v (L z : ℕ) : ℝ := V (qs L z)

lemma v_pos (L z : ℕ) : 0 < v L z := vpos fun _ hp => (mem_qs.mp hp).1

lemma v_le (L z : ℕ) : v L z ≤ 1 := vle fun _ hp => (mem_qs.mp hp).1

lemma dens_zero (L z : ℕ) : dens L z 0 = v L z := by simp [dens, factor, roots, v, V]

lemma pairs_zero (L z Y : ℕ) : pairs L z Y 0 = (ks L z Y).card := by simp [pairs]

private theorem nonneg_factor (p h : ℕ) (hp : 2 ≤ p) : 0 ≤ factor h p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold factor
  rw [sub_nonneg, div_le_one (by linarith : (0 : ℝ) < p)]
  exact (roots_le h p).2.trans h2

lemma dens_nonneg (L z h : ℕ) : 0 ≤ dens L z h :=
  prod_nonneg fun p hp => nonneg_factor p h (mem_qs.mp hp).1.two_le

private lemma vmono {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b) :
    1 - (a:ℝ)⁻¹ ≤ 1 - (b:ℝ)⁻¹ :=
  sub_le_sub_left (by
    simpa only [one_div] using (one_div_le_one_div_of_le
      (by exact_mod_cast (show 0 < a from ha) : (0:ℝ) < a) (by exact_mod_cast hb : (a:ℝ) ≤ b))) _

private theorem telescoping (p h : ℕ) (hp : 3 ≤ p) :
    (1 - (p:ℝ)⁻¹) * (1 - ((p-1 : ℕ):ℝ)⁻¹) ≤ factor h p := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  calc
    _ = 1 - 2/(p:ℝ) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right (roots_le h p).2 hp0.le) _

private theorem tail (S : Finset ℕ) (h w z : ℕ) (hw : 2 ≤ w)
    (hz : w ≤ z) (hs : ∀ p ∈ S, w < p ∧ p ≤ z) :
    (1 - (w:ℝ)⁻¹) * (V S)^2 ≤ (1 - (z:ℝ)⁻¹) * (∏ p ∈ S, factor h p) := by
  induction S using Finset.induction_on_max generalizing z with
  | empty => simpa [V] using vmono (by omega : 1 ≤ w) hz
  | insert p S hlt ih =>
    have np : p ∉ S := fun t => (hlt p t).false
    obtain ⟨wp,pz⟩ := hs p (mem_insert_self ..)
    have hp : 3 ≤ p := by omega
    have ps : ∀ q ∈ S, w < q ∧ q ≤ p-1 :=
      fun q t => ⟨(hs q (mem_insert_of_mem t)).1, Nat.le_sub_one_of_lt (hlt q t)⟩
    have h0 : 0 ≤ ∏ q ∈ S, factor h q :=
      prod_nonneg fun q t => nonneg_factor q h (by have := (ps q t).1; omega)
    have h1 : 0 ≤ 1 - (p:ℝ)⁻¹ := by simpa using vmono (a:=1) (b:=p) le_rfl (by omega)
    have h2 := nonneg_factor p h (by omega)
    have ei : V (insert p S) = (1 - (p:ℝ)⁻¹) * V S := prod_insert np
    rw [ei, prod_insert np]
    calc
      _ = (1 - (p:ℝ)⁻¹)^2 * ((1 - (w:ℝ)⁻¹) * (V S)^2) := by ring
      _ ≤ (1 - (p:ℝ)⁻¹)^2 * ((1 - ((p-1 : ℕ):ℝ)⁻¹) * ∏ q ∈ S, factor h q) :=
        mul_le_mul_of_nonneg_left (ih (p-1) (by omega) ps) (sq_nonneg _)
      _ = (1 - (p:ℝ)⁻¹) * ((1 - (p:ℝ)⁻¹) * (1 - ((p-1 : ℕ):ℝ)⁻¹)) *
          ∏ q ∈ S, factor h q := by ring
      _ ≤ (1 - (p:ℝ)⁻¹) * factor h p * ∏ q ∈ S, factor h q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (telescoping p h hp) h1) h0
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (vmono (by omega) pz) (mul_nonneg h2 h0)

theorem truncate (L w z : ℕ) (hw : 2 ≤ w) (hz : w ≤ z) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ v L z = r * v L w ∧
      ∀ h, (1 - (w:ℝ)⁻¹) * r^2 * dens L w h ≤ dens L z h := by
  have sub : qs L w ⊆ qs L z := by
    intro p hp
    obtain ⟨a,b,c⟩ := mem_qs.mp hp
    exact mem_qs.mpr ⟨a,b.trans hz,c⟩
  have pri : ∀ p ∈ qs L z \ qs L w, p.Prime :=
    fun p hp => (mem_qs.mp (mem_sdiff.mp hp).1).1
  refine ⟨V (qs L z \ qs L w), (vpos pri).le, vle pri, (v_sdiff sub).symm, ?_⟩
  intro h
  have t := tail (qs L z \ qs L w) h w z hw hz (by
    intro p hp
    obtain ⟨hp,hw'⟩ := mem_sdiff.mp hp
    obtain ⟨a,b,c⟩ := mem_qs.mp hp
    exact ⟨lt_of_not_ge (fun h => hw' (mem_qs.mpr ⟨a,h,c⟩)), b⟩)
  have hp : 0 ≤ ∏ p ∈ qs L z \ qs L w, factor h p :=
    prod_nonneg fun p u => nonneg_factor p h (pri p u).two_le
  have t' := t.trans (mul_le_of_le_one_left hp (sub_le_self _ (by positivity)))
  exact (mul_le_mul_of_nonneg_right t' (dens_nonneg L w h)).trans_eq (prod_sdiff sub)

end Log281.Dyad

end

-- Disp281Transfer
section

open Finset
open scoped Classical RealInnerProductSpace
namespace Log281.Dyad

def Estimates (L B : ℕ) (δ : ℝ) : Prop :=
  ∀ z Y h : ℕ, 2 ≤ z → h ≤ Y →
    |pairs L z Y h - ((Y-h : ℕ) : ℝ) * dens L z h| ≤
      δ * ((Y-h : ℕ) : ℝ) * dens L z h + (z : ℝ)^B

private theorem compare_aux (δ r A a X x Z z : ℝ) (hd : 0 ≤ δ) (hd1 : δ ≤ 1/16)
    (hr : r ≤ 1) (hr0 : 0 ≤ r) (hz : z ≤ Z) (hz0 : 0 ≤ z) (hx : 0 ≤ x)
    (hxX : (1-δ)*r^2*x ≤ X) (hu : |A-X| ≤ δ*X+Z) (hv : |a-x| ≤ δ*x+z) :
    (1-3*δ) * r^2 * a ≤ A + 2*Z := by
  have h : 0 ≤ 1-3*δ := by linarith
  calc
    _ ≤ (1-3*δ)*r^2*((1+δ)*x+z) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [(abs_le.mp hv).2]
    _ ≤ (1-δ)*((1-δ)*r^2*x) + z := by
      have he : (1-3*δ)*r^2 ≤ 1 :=
        (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans
          (pow_le_one₀ hr0 hr)
      linarith only [mul_le_mul_of_nonneg_right he hz0, show 0 ≤ δ^2*r^2*x by positivity]
    _ ≤ (1-δ)*X+Z := add_le_add (mul_le_mul_of_nonneg_left hxX (by linarith)) hz
    _ ≤ _ := by linarith [(abs_le.mp hu).1]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem transfer (U : E →ₗᵢ[ℝ] E) (G : E) (c : ℕ) (hb : ‖G‖ ≤ 1)
    {L B w z Y : ℕ} {δ r : ℝ} (h : Estimates L B δ) (hd : 0 ≤ δ) (hd1 : δ ≤ 1/16)
    (hw : 2 ≤ w) (hw' : (w:ℝ)⁻¹ ≤ δ) (hz : w ≤ z)
    (hr : r ≤ 1) (hr0 : 0 ≤ r)
    (he : ∀ j, (1 - (w:ℝ)⁻¹) * r^2 * dens L w j ≤ dens L z j) :
    (1-3*δ)*r^2*(((ks L w Y).card : ℝ)^2 - ‖∑ k ∈ ks L w Y, (U^(c*k)) G‖^2) ≤
      ((ks L z Y).card : ℝ)^2 - ‖∑ k ∈ ks L z Y, (U^(c*k)) G‖^2 + 8*Y*(z:ℝ)^B := by
  have eq : 8*(Y:ℝ)*(z:ℝ)^B = ∑ _ ∈ range Y, 8*(z:ℝ)^B := by
    rw [sum_const, nsmul_eq_mul, card_range]; ring
  rw [← kernel, ← kernel, mul_sum, eq, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hY := (mem_range.mp hj).le
  let X := ((Y-j : ℕ) : ℝ)
  have hn : 0 ≤ X := by unfold X; positivity
  have hp : (1-δ)*r^2*(X*dens L w j) ≤ X*dens L z j := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (he j)) hn
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hw' _) (sq_nonneg _)) (dens_nonneg ..)
  have ah := h z Y j (hw.trans hz) hY
  have bh := h w Y j hw hY
  rw [mul_assoc δ] at ah bh
  have cmp := compare_aux _ _ _ _ _ _ _ _ hd hd1 hr hr0
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hz) B) (by positivity)
    (mul_nonneg hn (dens_nonneg ..)) hp ah bh
  obtain ⟨a,b⟩ := cost_bound U G c j hb
  linarith only [mul_le_mul_of_nonneg_right cmp a, mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ (z:ℝ)^B)]

theorem card_est {L B w z Y : ℕ} {δ : ℝ} (h : Estimates L B δ) (hd : 0 ≤ δ)
    (hw : 2 ≤ w) (hz : w ≤ z) (hE : (z:ℝ)^B ≤ δ * Y * (v L z)^2) :
    (1-2*δ) * ((Y:ℝ)*v L w) ≤ (ks L w Y).card ∧
    ((ks L w Y).card : ℝ) ≤ (1+2*δ) * (Y*v L w) := by
  obtain ⟨r,hr,hr',eq,_⟩ := truncate L w z hw hz
  have hl : v L z ≤ v L w := eq.le.trans (mul_le_of_le_one_left (v_pos ..).le hr')
  have h1 : (v L z)^2 ≤ v L w := by
    rw [sq]
    exact (mul_le_of_le_one_left (v_pos ..).le (v_le ..)).trans hl
  have h2 : (w:ℝ)^B ≤ δ * Y * v L w :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hz) B).trans
      (hE.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
  have t := h w Y 0 hw (Nat.zero_le _)
  rw [pairs_zero, dens_zero, Nat.sub_zero, abs_le] at t
  constructor <;> linarith

end Log281.Dyad

end

-- Disp281
section

open Finset Filter
open scoped Classical RealInnerProductSpace
namespace Log281.Dyad

private theorem small_error {L z Y B : ℕ} {δ : ℝ} (hz : 3 ≤ z)
    (hd : 400 ≤ δ*(z:ℝ)) (hy : z^(B+3) ≤ Y) :
    (z:ℝ)^B ≤ δ * Y * (v L z)^2 ∧ 1 ≤ v L z * (20 * Real.log z) := by
  have hz' : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hl : 1 ≤ Real.log z := (Real.le_log_iff_exp_le hz0).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ δ*(z:ℝ)) hz0
  have hv : 0 < v L z := v_pos L z
  have hw : 1 ≤ v L z * (20 * Real.log z) :=
    (Mert281.v_log_lower (x:=z) (P:=qs L z) (by omega)
      (fun p h => ⟨(mem_qs.mp h).1, (mem_qs.mp h).2.1⟩)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hv.le)
  refine ⟨?_,hw⟩
  have tv : 1 ≤ (v L z * (20*z))^2 := one_le_pow₀
    (hw.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hz0]) hv.le))
  calc
    _ ≤ (z:ℝ)^B * (v L z * (20*z))^2 := le_mul_of_one_le_right (by positivity) tv
    _ = 400 * ((z:ℝ)^B * z^2 * (v L z)^2) := by ring
    _ ≤ δ*z * ((z:ℝ)^B * z^2 * (v L z)^2) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = δ * (z:ℝ)^(B+3) * (v L z)^2 := by rw [pow_add]; ring
    _ ≤ _ := by gcongr; exact_mod_cast hy

private theorem norm_est {δ ε r x y X Y t s : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1/16) (he : 80*δ ≤ ε^2) (hε : 0 < ε)
    (hx : 0 ≤ x) (_hy : 0 ≤ y) (hs : 0 ≤ s)
    (hXY : X = r * Y) (hY : 0 ≤ Y) (hX : 0 ≤ X)
    (kl : (1-2*δ) * X ≤ x) (ku : x ≤ (1+2*δ) * X)
    (j : (1-2*δ) * Y ≤ y) (hp : s ≤ δ * Y)
    (h : (1-3*δ)*r^2*(y^2-s^2) ≤ x^2-t^2 + 8*δ*X^2) :
    t ≤ ε*x := by
  have b : (1-5*δ) * Y^2 ≤ y^2-s^2 := by
    have yl := pow_le_pow_left₀ (mul_nonneg (by linarith) hY) j 2
    have su := pow_le_pow_left₀ hs hp 2
    linarith only [yl,su,show 0 ≤ δ^2*Y^2 by positivity,show 0 ≤ δ*Y^2 by positivity]
  have m : (1-8*δ)*X^2 ≤ (1-3*δ)*r^2*(y^2-s^2) := by
    rw [hXY]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b
      (mul_nonneg (by linarith) (sq_nonneg r)))
    linarith only [show 0 ≤ δ^2*r^2*Y^2 by positivity]
  have xu : x^2 ≤ (1+5*δ)*X^2 := by
    refine (pow_le_pow_left₀ hx ku 2).trans ?_
    linarith only [mul_le_mul_of_nonneg_right
      (show 4*δ^2 ≤ δ by nlinarith) (sq_nonneg X)]
  have xe : X^2 ≤ 3*x^2 := by
    have tx : X ≤ 3/2*x := by
      linarith only [kl,mul_le_mul_of_nonneg_right hd1 hX,hX]
    nlinarith [pow_le_pow_left₀ hX tx 2]
  have te : t^2 ≤ (ε*x)^2 := by
    rw [mul_pow]
    linarith only [m,h,xu,mul_le_mul_of_nonneg_left xe hd.le,
      mul_le_mul_of_nonneg_right he (sq_nonneg x),show 0 ≤ δ*x^2 by positivity]
  exact le_of_sq_le_sq te (by positivity)

end Log281.Dyad

open Log281.Dyad
namespace Log281

theorem disp : Disp := by
  intro L _ hl ε hε
  let δ := min (1/16 : ℝ) (ε^2/80)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd1 : δ ≤ 1/16 := min_le_left ..
  have he : 80*δ ≤ ε^2 := by linarith [show δ ≤ ε^2/80 from min_le_right ..]
  obtain ⟨B,hB⟩ := Dyad.sieve δ hd
  have H : Estimates L B δ := fun z Y h => hB L z Y h hl
  obtain ⟨w,hw'⟩ := exists_nat_gt (400/δ)
  have hw3 : (3:ℝ) ≤ w := by
    have : (3:ℝ) ≤ 400/δ := (le_div_iff₀ hd).mpr (by linarith)
    exact this.trans hw'.le
  have hw : 2 ≤ w := by
    have : 3 ≤ w := by exact_mod_cast hw3
    omega
  have hw1 : (w:ℝ)⁻¹ ≤ δ := by
    rw [← one_div, div_le_iff₀ (by linarith : (0:ℝ) < w)]
    linarith [(div_lt_iff₀ hd).mp hw']
  refine ⟨B+3, by omega, ?_⟩
  intro E _ _ U G c hb hg hc
  obtain ⟨T,ht⟩ := eventually_atTop.1
    (periodic L w U G c hb hg hc (δ*v L w) (mul_pos hd (v_pos ..)))
  filter_upwards [eventually_ge_atTop w,eventually_ge_atTop T] with z hz ht'
  intro Y hy
  have hz3 : 3 ≤ z := le_trans (by exact_mod_cast hw3 : 3 ≤ w) hz
  have hδ : 400 ≤ δ*(z:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hw'.le.trans (by exact_mod_cast hz))
  obtain ⟨E0,Log⟩ := small_error (L:=L) hz3 hδ hy
  obtain ⟨kl,ku⟩ := card_est H hd.le (by omega : 2 ≤ z) le_rfl E0
  constructor
  · have hv := v_pos L z
    have hlog : 0 ≤ Real.log z := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
    have t : (3/4) * (Y*v L z) ≤ ((ks L z Y).card : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans kl
    linarith only [mul_le_mul_of_nonneg_left t hlog,
      mul_le_mul_of_nonneg_left Log (Nat.cast_nonneg (α:=ℝ) Y), Nat.cast_nonneg (α:=ℝ) Y]
  · obtain ⟨r,hr,hr',er,ea⟩ := truncate L w z hw hz
    have hwk := (card_est H hd.le hw hz E0).1
    have htk := ht Y ((ht'.trans (Nat.le_self_pow (by omega : B+3 ≠ 0) z)).trans hy)
    have tr := transfer U G c hb H hd.le hd1 hw hw1 hz hr' hr ea (Y:=Y)
    refine Dyad.norm_est (r:=r) hd hd1 he hε (by positivity) (by positivity) (norm_nonneg _)
      (by rw [er]; ring) (by have := v_pos L w; positivity)
      (by have := v_pos L z; positivity) kl ku hwk (htk.trans_eq (by ring)) ?_
    refine tr.trans (add_le_add le_rfl ?_)
    linarith only [mul_le_mul_of_nonneg_left E0 (Nat.cast_nonneg (α:=ℝ) Y)]

end Log281

end

-- Dyad281
section

open Finset Filter
open scoped Classical
namespace Log281

private theorem spread {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : ℕ → Finset ℕ) (n : ℕ) (hn : 0 < n) (hS : ∀ i ∈ range n, 0 < (S i).card)
    (hdis : ∀ i j : ℕ, i < j → Disjoint (S i) (S j))
    (U : E →ₗᵢ[ℝ] E) (B : Finset (ℕ × E)) (ε : ℝ)
    (hb : ∀ b ∈ B, ∀ i ∈ range n,
        ‖∑ k ∈ S i, (U^(b.1*k)) b.2‖ ≤ ε * (S i).card) :
    ∃ w : ℕ → ℝ,
      (∀ i ∈ range n, ∀ k ∈ S i, w k = 1/((n:ℝ) * (S i).card)) ∧
      (∑ k ∈ (range n).biUnion S, w k) = 1 ∧
      ∀ b ∈ B, ‖∑ k ∈ (range n).biUnion S, w k • ((U^(b.1*k)) b.2)‖ ≤ ε := by
  have hd : (range n : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij
    exact (lt_or_gt_of_ne hij).elim (hdis i j) fun h => (hdis j i h).symm
  let w (k : ℕ) := ∑ i ∈ range n, if k ∈ S i then 1/((n:ℝ)*(S i).card) else 0
  have e (i) (hi : i ∈ range n) (k) (hk : k ∈ S i) : w k = 1/((n:ℝ)*(S i).card) := by
    unfold w
    rw [sum_eq_single_of_mem i hi, if_pos hk]
    intro j hj hji
    exact if_neg (disjoint_left.mp (hd hi hj hji.symm) hk)
  refine ⟨w,e,?_,?_⟩
  · rw [sum_biUnion hd]
    calc
      _ = ∑ _ ∈ range n, 1/(n:ℝ) := by
        apply sum_congr rfl
        intro i hi
        rw [sum_congr rfl (e i hi),sum_const,nsmul_eq_mul]
        have := hS i hi
        field_simp
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp
  · intro b h
    rw [sum_biUnion hd]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _ ∈ range n, ε/(n:ℝ) := by
        apply sum_le_sum
        intro i hi
        have p := hS i hi
        have t : (∑ k ∈ S i, w k • ((U^(b.1*k)) b.2)) =
            (1/((n:ℝ)*(S i).card)) • ∑ k ∈ S i, (U^(b.1*k)) b.2 := by
          rw [smul_sum]
          exact sum_congr rfl fun k hk => by rw [e i hi k hk]
        rw [t,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hb b h i hi) (by positivity)).trans_eq
          (by field_simp)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp

private theorem mass_bound (L n H K : ℕ) (hn : 0 < n) (hh : 0 < H) (hk : 0 < K)
    (hc : (H:ℝ) ≤ 32 * Real.log ((2^n : ℕ):ℝ) * K) (k : ℕ) (h : k < H+H) :
    1/((n:ℝ)*K) * (↑(1+L*k : ℕ):ℝ) ≤ 32*(1+2*(L:ℝ)) := by
  have h1 : (1+L*k:ℕ) ≤ (1+2*L)*H := by
    have := Nat.mul_le_mul_left L h.le
    nlinarith
  have h2 : (H:ℝ) ≤ 32 * n * K := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hc
    have b : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (by norm_num : (0:ℝ) ≤ 32)) (by positivity))
    exact mul_le_of_le_one_right (by positivity) b
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ (1+2*(L:ℝ)) * H := by exact_mod_cast h1
    _ ≤ (1+2*(L:ℝ)) * (32*n*K) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem dyadic : Disp → Dyadic := by
  intro disp E _ _ U L hl he ε hp B hb
  obtain ⟨A,_,hA⟩ := disp L hl he ε hp
  have h0 : Decay U (0 : E) := by intro d hd; simp
  have hg := hA U 0 1 (by simp) h0 one_pos
  have hall : ∀ᶠ z : ℕ in atTop, ∀ b ∈ B, ∀ Y : ℕ, z^A ≤ Y →
      ‖∑ k ∈ ks L z Y, (U^(b.1*k)) b.2‖ ≤ ε * (ks L z Y).card := by
    apply (eventually_all_finset B).mpr
    intro b h
    obtain ⟨h1,h2,h3⟩ := hb b h
    exact (hA U _ _ h2 h3 h1).mono fun _ f Y hy => (f Y hy).2
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hg.and hall)
  refine ⟨A+3,32*(1+2*(L:ℝ)),by omega,by positivity,?_⟩
  intro Z
  let n := 1 + Z + L + T
  have hn : 0 < n := by unfold n; omega
  let z := 2^n
  have hz : n < z := n.lt_two_pow_self
  have zz : Z ≤ z := by unfold n at hz; omega
  obtain ⟨hcard,hbound⟩ := hT z (by unfold n at hz; omega)
  let Y (i : ℕ) := z^A * 2^i
  have z0 : 0 < z := by omega
  have hy (i : ℕ) : 0 < Y i := by unfold Y; positivity
  have hay (i : ℕ) : z^A ≤ Y i := Nat.le_mul_of_pos_right _ (by positivity)
  let S := fun i => ks L z (Y i)
  have low (i : ℕ) : (Y i:ℝ) ≤ 32 * Real.log z * (S i).card := (hcard (Y i) (hay i)).1
  have hs (i : ℕ) (_ : i ∈ range n) : 0 < (S i).card := by
    by_contra! h
    have hh := low i
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hh
    exact (not_lt.mpr hh) (by exact_mod_cast hy i)
  have dp (i j : ℕ) (h : i < j) : Disjoint (S i) (S j) := by
    have a : Y i + Y i ≤ Y j := by
      dsimp [Y]
      rw [← mul_add, ← Nat.mul_two, ← pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
    apply disjoint_left.mpr
    intro k hi hj
    exact ((mem_Ico.mp (mem_filter.mp hi).1).2).not_ge
      (a.trans (mem_Ico.mp (mem_filter.mp hj).1).1)
  obtain ⟨w,hw,hu,hv⟩ := spread S n hn hs dp U B ε fun b h i _ =>
    hbound b h (Y i) (hay i)
  refine ⟨z,(range n).biUnion S,w,zz,?_,hu,hv⟩
  intro k hk
  obtain ⟨i,hi,hk⟩ := mem_biUnion.mp hk
  obtain ⟨hk',hr⟩ := mem_filter.mp hk
  obtain ⟨a,b⟩ := mem_Ico.mp hk'
  rw [hw i hi k hk]
  refine ⟨(hy i).trans_le a, by positivity, ⟨by omega, ?_,hr⟩,
    mass_bound L n (Y i) (S i).card hn (hy i) (hs i hi) (low i) k b⟩
  have ky : k ≤ z^(A+1) := by
    refine b.le.trans ?_
    dsimp only [Y]
    rw [← mul_add, ← Nat.mul_two, ← pow_succ, pow_succ z A]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (mem_range.mp hi))
  have hz' : 1 + L ≤ z := by unfold n at hz; omega
  calc
    _ ≤ (1+L)*z^(A+1) := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add (one_le_pow₀ z0) (Nat.mul_le_mul_left _ ky)
    _ ≤ z*z^(A+1) := Nat.mul_le_mul_right _ hz'
    _ = z^(A+2) := by rw [pow_succ z (A+1),Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right z0 (by omega)

end Log281

end

-- Large281WeightDefs
section

namespace Large281

open Real Filter

noncomputable def mass (r : ℕ → ℝ) (z : ℕ) : ℝ := ∏ p ∈ z.primesLE, (1 - r p)

def Weights : Prop :=
  ∀ (s m : ℕ) (r q : ℕ → ℝ),
    (∀ p : ℕ, p.Prime → 0 ≤ r p ∧ r p ≤ (s:ℝ)/p ∧ r p ≤ 1-1/(p:ℝ)^3) →
    (∀ p : ℕ, p.Prime → m < p →
      0 ≤ q p ∧ q p ≤ 4*(s:ℝ)/p ∧ q p ≤ 1-1/(p:ℝ)^3 ∧
      2*r p + 2/(p:ℝ) - (4*(s:ℝ)^2 + 2*s)/(p:ℝ)^2 ≤ q p) →
    ∃ D : ℕ, ∀ A : ℕ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop,
      0 < mass r (z^A) ∧
      log z ≤ (z:ℝ)^D * mass r (z^A) ∧
      (∏ p ∈ z.primesLE \ m.primesLE, (1-q p)) * (log z)^2 ≤ C * mass r (z^A)^2

end Large281

end

-- Large281ResDefs
section

namespace Large281

open Joint281 Brun281

def root (F : Finset (ℤ × ℤ)) (p t : ℕ) : Prop :=
  ∃ g ∈ F, (p:ℤ) ∣ ev g t

def Q (f g : ℤ × ℤ) (c u j : ℕ) : ℤ :=
  g.1 * ((j:ℤ)*(2*u+1-j)) + 2*c*(f.1*g.2-g.1*f.2)

def fail (F : Finset (ℤ × ℤ)) (f : ℤ × ℤ) (c p u j : ℕ) : Prop :=
  ∃ g ∈ F, (p:ℤ) ∣ Q f g c u j

def fail2 (F : Finset (ℤ × ℤ)) (f : ℤ × ℤ) (c p : ℕ) (x : Fin 3 → ℕ) : Prop :=
  fail F f c p (x 0) (x 1) ∨ fail F f c p (x 0) (x 2)

def Rates : Prop :=
  ∀ (F : Finset (ℤ × ℤ)), (∀ f ∈ F, 0 < f.1) →
    (∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ f ∈ F, ¬ (p : ℤ) ∣ ev f t) →
    let s := F.card
    let r := res1 (root F)
    (∀ p : ℕ, p.Prime → 0 ≤ r p ∧ r p ≤ (s:ℝ)/p ∧ r p ≤ 1-1/(p:ℝ)^3) ∧
    ∀ f ∈ F, ∀ c : ℕ, 0 < c → ∃ m : ℕ,
      let q := res (fail2 F f c)
      ∀ p : ℕ, p.Prime → m < p →
      0 ≤ q p ∧ q p ≤ 4*(s:ℝ)/p ∧ q p ≤ 1-1/(p:ℝ)^3 ∧
      2*r p + 2/(p:ℝ) - (4*(s:ℝ)^2 + 2*s)/(p:ℝ)^2 ≤ q p

end Large281

end

-- Large281Dyad
section

namespace Large281
open Finset Brun281
open scoped Classical

/-- A box estimate for recombining two independent candidate lengths over the same parent. -/
def Double (P : Finset ℕ) (A : ℕ → (Fin 3 → ℕ) → Prop) (Z : ℕ) (d : ℝ) : Prop :=
  ∀ U J : ℕ, Z ≤ U → Z ≤ J →
    avoid (box 0 ![U,J,J]) P A ≤ U * (J:ℝ)^2 * d

variable {P : Finset ℕ} {A : ℕ → (Fin 3 → ℕ) → Prop} {L X Z : ℕ} {d : ℝ}
  {G : ℕ → Finset ℕ}

/-- The possible lengths j above each u. -/
structure Pairs (P : Finset ℕ) (A : ℕ → (Fin 3 → ℕ) → Prop)
    (G : ℕ → Finset ℕ) (Z L X : ℕ) : Prop where
  size : ∀ u : ℕ, ∀ j ∈ G u, Z ≤ u ∧ Z ≤ j ∧ u*j ≤ L*X
  clean : ∀ u : ℕ, ∀ j ∈ G u, ∀ k ∈ G u, ∀ p ∈ P, ¬ A p ![u,j,k]

private theorem pack (hp : Pairs P A G Z L X) (I : Finset ℕ) (U J : ℕ)
    (hu : ∀ u ∈ I, u < U) (hj : ∀ u ∈ I, ∀ j ∈ G u, j < J) :
    (∑ u ∈ I, ((G u).card:ℝ)^2) ≤ avoid (box 0 ![U,J,J]) P A := by
  let Q := I.sigma fun u => G u ×ˢ G u
  have hs : (∑ u ∈ I, ((G u).card:ℝ)^2) = (Q.card:ℝ) := by
    simp [Q, card_sigma, sq]
  rw [hs]
  unfold avoid
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ × ℕ => ![x.1,x.2.1,x.2.2])
  · rintro ⟨u,j,k⟩ hh
    obtain ⟨hi,hj',hk'⟩ := (show u ∈ I ∧ j ∈ G u ∧ k ∈ G u by simpa [Q] using hh)
    refine mem_filter.mpr ⟨?_, hp.clean u j hj' k hk'⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    fin_cases i <;> simp [hu u hi,hj u hi j hj',hj u hi k hk']
  · rintro ⟨u,j,k⟩ _ ⟨v,a,b⟩ _ he
    have h0 : u = v := congrFun he 0
    have h1 : j = a := congrFun he 1
    have h2 : k = b := congrFun he 2
    rw [h0,h1,h2]

private theorem block (hp : Pairs P A G Z L X) (hd : 0 ≤ d) (hw : Double P A Z d)
    (hz : 1 ≤ Z) (I : Finset ℕ) (k : ℕ) (hi : ∀ u ∈ I, Nat.log 2 u = k ∧ 0 < u) :
    ∑ u ∈ I, (u:ℝ) * (G u).card^2 ≤ (4*(L:ℝ)*X)^2 * d := by
  by_cases he : ∃ u ∈ I, (G u).Nonempty
  · obtain ⟨v, hv, j, hj⟩ := he
    let U := 2^(k+1)
    let J := L*X / 2^k + 1
    have hu (u) (h : u ∈ I) : u < U := by
      unfold U
      rw [← (hi u h).1]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hj' (u) (h : u ∈ I) (i) (hh : i ∈ G u) : i < J := by
      unfold J
      apply Nat.lt_succ_of_le
      rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
      exact le_trans (Nat.mul_le_mul_right _ (by
        rw [← (hi u h).1]
        exact Nat.pow_log_le_self _ (hi u h).2.ne')) (hp.size u i hh).2.2
    obtain ⟨h1,h2,_⟩ := hp.size v j hj
    have h3 := hu v hv
    have h4 := hj' v hv j hj
    have h5 : (U:ℝ)*J ≤ 4*(L:ℝ)*X := by
      have h6 : 1 ≤ L*X / 2^k := by unfold J at h4; omega
      have h7 := Nat.mul_le_mul_left (2^k) h6
      have h8 := Nat.mul_div_le (L*X) (2^k)
      exact_mod_cast (show U*J ≤ 4*L*X by
        unfold U J
        rw [pow_succ']
        nlinarith)
    calc
      _ ≤ ∑ u ∈ I, (U:ℝ) * (G u).card^2 := by
        exact sum_le_sum fun u h => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (hu u h).le) (by positivity)
      _ ≤ (U:ℝ) * (U * (J:ℝ)^2 * d) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((pack hp I U J hu hj').trans
          (hw U J (by omega) (by omega))) (by positivity)
      _ = ((U:ℝ)*J)^2 * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h5 _) hd
  push Not at he
  rw [sum_eq_zero (fun u h => by simp [he u h])]
  positivity

theorem pair_cost (hp : Pairs P A G Z L X) (hd : 0 ≤ d) (hw : Double P A Z d)
    (hz : 1 ≤ Z) (I : Finset ℕ) (hi : ∀ u ∈ I, 1 ≤ u ∧ u ≤ X) :
    (∑ u ∈ I, ((G u).card : ℝ))^2 ≤
    (∑ u ∈ I, (u:ℝ)⁻¹) * ((Nat.log 2 X + 1:ℕ) * ((4*(L:ℝ)*X)^2 * d)) := by
  have hpos (u) (h : u ∈ I) : 0 < (u:ℝ) := by exact_mod_cast (hi u h).1
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul I (f := fun u => (u:ℝ)⁻¹)
    (g := fun u => (u:ℝ)*(G u).card^2) (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun u h => ?_)).trans ?_
  · rw [← mul_assoc, inv_mul_cancel₀ (hpos u h).ne', one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let K := range (Nat.log 2 X + 1)
  have hsum : ∀ u ∈ I, Nat.log 2 u ∈ K :=
    fun u h => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hi u h).2))
  rw [← sum_fiberwise_of_maps_to hsum]
  have h := sum_le_sum (s := K) fun k _ =>
    block hp hd hw hz (I.filter (fun u => Nat.log 2 u = k)) k
      (fun u hu => ⟨(mem_filter.mp hu).2, (hi u (mem_filter.mp hu).1).1⟩)
  simpa [K] using h

end Large281

end

-- Large281Cost
section

namespace Large281
open Finset Filter Real
open scoped Classical

private theorem dyad_count {X z a : ℕ} (he : X = (z^a)^a) (hz : 2 ≤ z)
    (hl : 1 ≤ log z) :
    ((Nat.log 2 X + 1:ℕ) : ℝ) ≤ ((a:ℝ)^2/log 2 + 1)*log z := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hlog : log (X:ℝ) = (a:ℝ)^2 * log z := by
    rw [he,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]; ring
  have hx : 0 < X := by rw [he]; positivity
  have hk := log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 X)
    (show (2:ℝ)^Nat.log 2 X ≤ X by exact_mod_cast Nat.pow_log_le_self 2 hx.ne')
  rw [log_pow, hlog] at hk
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  push_cast
  exact add_le_add ((le_div_iff₀ hp).mpr hk) hl

theorem cost_limit {S : ℕ → Prop} (hs : Sparse S) (L a : ℕ) (hL : 0 < L) (ha : 0 < a)
    (C ε : ℝ) (hc : 0 < C) (hε : 0 < ε) :
    ∀ᶠ z : ℕ in atTop, ∀ (P : Finset ℕ) (A : ℕ → (Fin 3 → ℕ) → Prop) (G : ℕ → Finset ℕ)
      (M : ℝ), 0 < M → Pairs P A G (z^a) L ((z^a)^a) →
      Double P A (z^a) (C * M^2 / log z ^ 2) →
      (∑ u ∈ (Icc 1 ((z^a)^a)).filter S, ((G u).card : ℝ)) ≤ ε * ((z^a)^a:ℕ) * M := by
  let K : ℝ := (a:ℝ)^2 / log 2 + 1
  have hK : 0 < K := by
    have : 0 < log 2 := log_pos (by norm_num)
    unfold K
    positivity
  let δ := ε^2 / ((a:ℝ)^2 * K * (4*(L:ℝ))^2 * C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hlog := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs δ hδ)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop N,hlog] with z hz hn hl
  intro P A G M hM hp hw
  change 1 ≤ log z at hl
  let X := (z^a)^a
  have hx : N ≤ X := le_trans hn ((Nat.le_self_pow ha.ne' _).trans (Nat.le_self_pow ha.ne' _))
  have hd : 0 ≤ C * M^2 / log z ^ 2 := by positivity
  have hZ : 1 ≤ z^a := by exact Nat.one_le_pow a z (by omega)
  have hI := pair_cost hp hd hw hZ ((Icc 1 X).filter S)
    (fun _ h => mem_Icc.mp (mem_filter.mp h).1)
  have h1 : (∑ u ∈ (Icc 1 X).filter S, (u:ℝ)⁻¹) ≤ δ * ((a:ℝ)^2 * log z) := by
    apply le_trans (hN X hx)
    unfold X
    rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]; exact le_of_eq (by ring)
  have hl' : 0 < log z := by linarith
  have h2 : ((Nat.log 2 X + 1:ℕ):ℝ) ≤ K*log z := dyad_count rfl hz hl
  apply le_of_sq_le_sq _ (by positivity)
  refine hI.trans ?_
  calc
    _ ≤ δ * ((a:ℝ)^2 * log z) * (K*log z * ((4*(L:ℝ)*X)^2 * (C * M^2/log z^2))) :=
      mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
        (by positivity)
    _ = (ε * (X:ℝ) * M)^2 := by
      unfold δ
      field_simp

end Large281

end

-- Large281Absorb
section

namespace Large281
open Real

theorem interval_err {a b D z : ℕ} {M : ℝ} (ha : b+D+1 ≤ a) (hz : 4 ≤ z)
    (hm : 0 < M) (hl : 1 ≤ log z) (hl' : log z ≤ (z:ℝ)^D * M) :
    (((z^a)^a:ℕ):ℝ) * M / 4 ≤ (((z^a)^a:ℕ):ℝ) * M / 2 - ((z^a:ℕ):ℝ)^b := by
  let Z := z^a
  have hZ : z ≤ Z := Nat.le_self_pow (by omega) z
  have h4 : 4 * Z^b * z^D ≤ Z^a := by
    have h4 : 4 ≤ Z := le_trans hz hZ
    apply le_trans _ (Nat.pow_le_pow_right (by omega) ha)
    rw [pow_succ', pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h4) (Nat.pow_le_pow_left hZ D)
  have hg : 4*(Z:ℝ)^b ≤ ((Z^a:ℕ):ℝ)*M := by
    calc
      _ ≤ 4*(Z:ℝ)^b * ((z:ℝ)^D * M) :=
        le_mul_of_one_le_right (by positivity) (hl.trans hl')
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) hm.le
  unfold Z at hg
  linarith only [hg]

theorem box_err {a b D z U J : ℕ} {M : ℝ} (ha : b + 2*D ≤ a) (hz : 2 ≤ z)
    (hu : z^a ≤ U) (hj : z^a ≤ J) (hl : log z ≤ (z:ℝ)^D * M) :
    (z:ℝ)^b * (1 / (U:ℝ) + 1 / (J:ℝ) + 1 / (J:ℝ)) * log z ^ 2 ≤ 3 * M^2 := by
  have hp : 0 < (z:ℝ) := by positivity
  have hp1 : 1 ≤ (z:ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hu' : 1/(U:ℝ) ≤ 1/(z:ℝ)^a :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)
  have hj' : 1/(J:ℝ) ≤ 1/(z:ℝ)^a :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj)
  have he : 1/(U:ℝ)+1/J+1/J ≤ 3/(z:ℝ)^a := by
    rw [div_eq_mul_one_div (3:ℝ)]
    linarith only [hu',hj']
  calc
    _ ≤ (z:ℝ)^b * (3/(z:ℝ)^a) * ((z:ℝ)^D*M)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
        (pow_le_pow_left₀ (log_nonneg hp1) hl _) (by positivity) (by positivity)
    _ = ((z:ℝ)^(b+2*D) / (z:ℝ)^a) * (3*M^2) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hp1 ha))

end Large281

end

-- Large281Brun
section

namespace Large281
open Finset Joint281 Brun281 Real

theorem interval (F : Finset (ℤ × ℤ))
    (hr : ∀ p : ℕ, p.Prime → 0 ≤ res1 (root F) p ∧ res1 (root F) p ≤ (F.card:ℝ)/p ∧
      res1 (root F) p ≤ 1-1/(p:ℝ)^3) :
    ∃ b : ℕ, ∀ X Z : ℕ, 2 ≤ Z →
      (X:ℝ) * mass (res1 (root F)) Z / 2 - (Z:ℝ)^b ≤
      avoid (Ico X (X+X)) Z.primesLE (root F) := by
  obtain ⟨b,hb⟩ := sieve F.card 3 4 (1/2) (by norm_num) Mert281.blocks
  refine ⟨b, fun X Z hz => ?_⟩
  have hs := hb Z (Ico X (X+X)) Z.primesLE (root F) (res1 (root F)) X 1 hz
    (by positivity) (by norm_num) (fun _ h => (Nat.mem_primesLE.mp h).symm)
    (fun _ h => hr _ (Nat.mem_primesLE.mp h).2) (by
      intro T ht
      apply interval_error X X (root F) T (fun _ h => (Nat.mem_primesLE.mp (ht h)).2)
      intro p _ x y h
      rw [← ZMod.natCast_eq_natCast_iff] at h
      simp only [root, ev, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h])
  unfold mass
  linarith only [(abs_le.mp hs).1]

theorem triple (F : Finset (ℤ × ℤ)) (f : ℤ × ℤ) (c m : ℕ)
    (hq : ∀ p : ℕ, p.Prime → m < p →
      0 ≤ res (fail2 F f c) p ∧ res (fail2 F f c) p ≤ 4*(F.card:ℝ)/p ∧
      res (fail2 F f c) p ≤ 1-1/(p:ℝ)^3) :
    ∃ b : ℕ, ∀ z U J : ℕ, 2 ≤ z → 1 ≤ U → 1 ≤ J →
      let P := z.primesLE \ m.primesLE
      let A := fail2 F f c
      avoid (box 0 ![U,J,J]) P A ≤
        U * (J:ℝ)^2 * (2 * ∏ p ∈ P, (1-res A p) +
          (z:ℝ)^b * (1 / U + 1 / J + 1 / J)) := by
  obtain ⟨b,hb⟩ := sieve (4*F.card) 7 4 1 (by norm_num) Mert281.blocks
  refine ⟨b, fun z U J hz hu hj => ?_⟩
  let P := z.primesLE \ m.primesLE
  let A := fail2 F f c
  let L : Fin 3 → ℕ := ![U,J,J]
  have hp (p) (h : p ∈ P) := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).symm
  have hl (i : Fin 3) : 1 ≤ L i := by fin_cases i <;> simp [L,hu,hj]
  have hs := hb z (box 0 L) P A (res A) (∏ i, (L i:ℝ))
    ((∏ i, (L i:ℝ)) * ∑ i, 1/(L i:ℝ)) hz (by positivity) (by positivity) hp
    (by
      intro p h
      have hm : m < p := lt_of_not_ge fun he =>
        (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨he,(hp p h).1⟩)
      push_cast
      exact hq p (hp p h).1 hm)
    (by
      intro T ht
      apply box_error 0 L A T (fun p h => (hp p (ht h)).1) hl
      intro p _ x y h
      have he (i : Fin 3) : (x i : ZMod p) = y i := (ZMod.natCast_eq_natCast_iff ..).mpr (h i)
      simp only [A,fail2,fail,Q,← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [he])
  have he : ∏ i, (L i:ℝ) = U * (J:ℝ)^2 := by
    rw [Fin.prod_univ_three]
    change (U:ℝ)*J*J = U*J^2
    ring
  have he' : (∑ i, 1/(L i:ℝ)) = 1/(U:ℝ) + 1/(J:ℝ) + 1/(J:ℝ) := by
    rw [Fin.sum_univ_three]
    rfl
  rw [he, he'] at hs
  change avoid (box 0 L) P A ≤ U * (J:ℝ)^2 *
    (2 * ∏ p ∈ P, (1-res A p) + (z:ℝ)^b * (1 / U + 1 / J + 1 / J))
  linarith only [(abs_le.mp hs).2]

end Large281

end

-- Large281Boxes
section

namespace Large281
open Filter Joint281 Finset Brun281 Real

theorem boxes (hw : Weights) (hr : Rates) (F : Finset (ℤ × ℤ)) (hs : ∀ f ∈ F, 0 < f.1)
    (had : ∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ f ∈ F, ¬ (p : ℤ) ∣ ev f t)
    (f : ℤ × ℤ) (hf : f ∈ F) (c : ℕ) (hc : 0 < c) :
    ∃ m : ℕ, 2*c*f.1.natAbs ≤ m ∧ ∀ᶠ a : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop,
      let Z := z^a
      let X := Z^a
      let M := mass (res1 (root F)) Z
      0 < M ∧
      (X:ℝ)*M/4 ≤ avoid (Ico X (X+X)) Z.primesLE (root F) ∧
      Double (z.primesLE \ m.primesLE) (fail2 F f c) Z (C * M^2 / log z ^ 2) := by
  obtain ⟨h1,h2⟩ := hr F hs had
  obtain ⟨m₀,hm₀⟩ := h2 f hf c hc
  let m := max m₀ (2*c*f.1.natAbs)
  have hm (p : ℕ) (hp : p.Prime) (hl : m < p) :=
    hm₀ p hp ((le_max_left m₀ (2*c*f.1.natAbs)).trans_lt hl)
  obtain ⟨D,hD⟩ := hw F.card m (res1 (root F)) (res (fail2 F f c)) h1 hm
  obtain ⟨b₁,hb₁⟩ := interval F h1
  obtain ⟨b₂,hb₂⟩ := triple F f c m (fun p hp hmp => by
    obtain ⟨u,v,w,_⟩ := hm p hp hmp
    exact ⟨u,v,w⟩)
  refine ⟨m, le_max_right .., ?_⟩
  filter_upwards [eventually_ge_atTop (b₁+D+1), eventually_ge_atTop (b₂+2*D)] with a ha hb
  obtain ⟨C,hC,hb'⟩ := hD a (by omega)
  refine ⟨2*C+3, by positivity, ?_⟩
  filter_upwards [hb', eventually_ge_atTop 4,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with z hz hz' hl
  change 1 ≤ log z at hl
  obtain ⟨hp,hl',hq⟩ := hz
  let Z := z^a
  let M := mass (res1 (root F)) Z
  have zle : z ≤ Z := Nat.le_self_pow (by omega) _
  refine ⟨hp, (interval_err ha hz' hp hl hl').trans (hb₁ _ Z (by omega)), ?_⟩
  intro U J hu hj
  apply le_trans (hb₂ z U J (by omega) (by omega) (by omega))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpz : 0 < log z := by linarith
  rw [le_div_iff₀ (by positivity)]
  have hE := box_err hb (by omega : 2 ≤ z) hu hj hl'
  linarith only [hq,hE]

end Large281

end

-- Large281Event
section

namespace Large281
open Finset Joint281
open scoped Classical

def scale (f : ℤ × ℤ) (c : ℕ) : ℕ := 2*c*(2*f.1.natAbs + f.2.natAbs)

theorem scale_pos {f : ℤ × ℤ} {c : ℕ} (hf : 0 < f.1) (hc : 0 < c) : 0 < scale f c := by
  apply Nat.mul_pos (by omega)
  omega

def Rep (f : ℤ × ℤ) (c t u j : ℕ) : Prop :=
  2 * (c:ℤ) * ev f t = (j:ℤ) * (2 * (u:ℤ) + 1 - j)

noncomputable def sample (F : Finset (ℤ × ℤ)) (X Z : ℕ) : Finset ℕ :=
  (Ico X (X+X)).filter fun t => ∀ p ∈ Z.primesLE, ¬ root F p t

noncomputable def exceptions (F : Finset (ℤ × ℤ)) (f : ℤ × ℤ) (c : ℕ)
    (S : ℕ → Prop) (X Z : ℕ) : Finset ℕ :=
  (sample F X Z).filter fun t => ∃ u j : ℕ, 2 ≤ j ∧ j ≤ u ∧ S u ∧ Rep f c t u j ∧ ¬ j ∣ 2*c

variable {F : Finset (ℤ × ℤ)} {f : ℤ × ℤ} {c t u j X Z m p : ℕ}

private theorem big (hf : f ∈ F) (ht : t ∈ sample F X Z) (he : Rep f c t u j)
    (hj : 2 ≤ j) (hu : j ≤ u) (hd : ¬ j ∣ 2*c) : Z < j := by
  unfold Rep at he
  by_contra! hz
  have hcop : Nat.Coprime j (ev f t).toNat := by
    apply Nat.coprime_of_dvd
    intro p hp hpj hpt
    have hP := Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) hpj).trans hz,hp⟩
    apply (mem_filter.mp ht).2 p hP
    refine ⟨f,hf,?_⟩
    have hv : 0 < ev f t := by
      have hpos : 0 < (j:ℤ)*(2*u+1-j) :=
        mul_pos (by omega) (by omega)
      rw [← he] at hpos
      exact pos_of_mul_pos_right hpos (by positivity)
    have := Int.natCast_dvd_natCast.mpr hpt
    rwa [Int.toNat_of_nonneg hv.le] at this
  apply hd
  apply hcop.dvd_of_dvd_mul_right
  have hv : 0 < ev f t := by
    have hpos : 0 < (j:ℤ)*(2*u+1-j) := mul_pos (by omega) (by omega)
    rw [← he] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_mul, Int.toNat_of_nonneg hv.le, Nat.cast_mul, Nat.cast_ofNat, he]
  exact dvd_mul_right ..

theorem shape (hf : f ∈ F) (ht : t ∈ sample F X Z) (hz : scale f c ≤ Z)
    (he : Rep f c t u j) (hj : 2 ≤ j) (hu : j ≤ u) (hd : ¬ j ∣ 2*c) :
    u ≤ X ∧ Z ≤ j ∧ u*j ≤ scale f c * X := by
  obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp (mem_filter.mp ht).1
  have hv : (1:ℤ) ≤ X := by omega
  have hscale : ev f t ≤ (2*(f.1.natAbs:ℤ)+f.2.natAbs)*X := by
    unfold ev
    nlinarith [mul_le_mul_of_nonneg_right (show f.1 ≤ (f.1.natAbs:ℤ) by omega)
      (Int.natCast_nonneg t), mul_le_mul_of_nonneg_left (show (t:ℤ) ≤ 2*X by omega)
      (Int.natCast_nonneg f.1.natAbs), mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg f.2.natAbs),
      show f.2 ≤ (f.2.natAbs:ℤ) by omega]
  have hbound : u*j ≤ scale f c * X := by
    apply Nat.cast_le (α:=ℤ) |>.mp
    unfold scale
    push_cast at hscale ⊢
    unfold Rep at he
    nlinarith [mul_le_mul_of_nonneg_left hscale (by positivity : (0:ℤ) ≤ 2*c),
      mul_le_mul_of_nonneg_left (show (u:ℤ) ≤ 2*u+1-j by omega) (Int.natCast_nonneg j)]
  have hZ := big hf ht he hj hu hd
  refine ⟨?_,hZ.le,hbound⟩
  apply le_of_mul_le_mul_right _ (by omega : 0 < j)
  rw [mul_comm X]
  exact hbound.trans (Nat.mul_le_mul_right X (by omega))

theorem clean_length (hf : 0 < f.1) (hc : 0 < c) (ht : t ∈ sample F X Z)
    (he : Rep f c t u j) (hp : p.Prime) (hsmall : p ≤ Z) (hbig : 2*c*f.1.natAbs < p) :
    ¬ fail F f c p u j := by
  unfold Rep at he
  rintro ⟨g,hg,hg'⟩
  have hq : Q f g c u j = 2 * (c:ℤ) * f.1 * ev g t := by
    unfold Q
    rw [← he]
    unfold ev
    ring
  rw [hq] at hg'
  have hn : ¬ (p:ℤ) ∣ 2*(c:ℤ)*f.1 := by
    intro h
    have hdiv : p ∣ 2*c*f.1.natAbs := by
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Int.natAbs_of_nonneg hf.le]
      exact h
    exact hbig.not_ge (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdiv)
  apply (mem_filter.mp ht).2 p (Nat.mem_primesLE.mpr ⟨hsmall,hp⟩)
  exact ⟨g,hg,((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hg').resolve_left hn⟩

end Large281

end

-- Large281Packing
section

namespace Large281
open Finset Joint281
open scoped Classical

private theorem rep_unique {f : ℤ × ℤ} {c t t' u j : ℕ} (hf : 0 < f.1) (hc : 0 < c)
    (h : Rep f c t u j) (h' : Rep f c t' u j) : t = t' := by
  have he := mul_left_cancel₀ (show 2*(c:ℤ) ≠ 0 by positivity) (Eq.trans h (Eq.symm h'))
  unfold ev at he
  exact Int.natCast_inj.mp (mul_left_cancel₀ hf.ne' (add_right_cancel he))

theorem packing (S : ℕ → Prop) {F : Finset (ℤ × ℤ)} {f : ℤ × ℤ} {c X Z m z : ℕ}
    (hf : f ∈ F) (ha : 0 < f.1) (hc : 0 < c) (hm : 2*c*f.1.natAbs ≤ m)
    (hz : z ≤ Z) (hZ : scale f c ≤ Z) :
    ∃ G : ℕ → Finset ℕ, Pairs (z.primesLE \ m.primesLE) (fail2 F f c) G Z (scale f c) X ∧
      ((exceptions F f c S X Z).card : ℝ) ≤
        ∑ u ∈ (Icc 1 X).filter S, ((G u).card:ℝ) := by
  let G (u : ℕ) := (range (u+1)).filter fun j =>
    2 ≤ j ∧ ¬ j ∣ 2*c ∧ ∃ t ∈ sample F X Z, Rep f c t u j
  have pass (u j : ℕ) (hj : j ∈ G u) (p : ℕ) (hp : p ∈ z.primesLE \ m.primesLE) :
      ¬ fail F f c p u j := by
    obtain ⟨_,_,t,ht,he⟩ := (mem_filter.mp hj).2
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    have hgt : m < p := lt_of_not_ge fun hh =>
      (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hh,hpr⟩)
    exact clean_length ha hc ht he hpr (hle.trans hz) (hm.trans_lt hgt)
  refine ⟨G, ⟨?_,fun u j hj k hk p hp =>
    not_or.mpr ⟨pass u j hj p hp,pass u k hk p hp⟩⟩, ?_⟩
  · intro u j hj
    obtain ⟨hu,hj',hd,t,ht,he⟩ := mem_filter.mp hj
    have hu' := Nat.le_of_lt_succ (mem_range.mp hu)
    obtain ⟨_,hb,hb'⟩ := shape hf ht hZ he hj' hu' hd
    exact ⟨hb.trans hu',hb,hb'⟩
  let E := exceptions F f c S X Z
  have hex (t : ℕ) (ht : t ∈ E) :
      ∃ u j : ℕ, 2 ≤ j ∧ j ≤ u ∧ S u ∧ Rep f c t u j ∧ ¬ j ∣ 2*c :=
    (mem_filter.mp ht).2
  choose! u j h2 hu hs he hd using hex
  let I := (Icc 1 X).filter S
  have hb : E.card ≤ (I.sigma G).card := by
    apply card_le_card_of_injOn (fun t => ⟨u t,j t⟩)
    · intro t ht
      have hm' : t ∈ sample F X Z := (mem_filter.mp (show t ∈ E from ht)).1
      have hu' := hu t ht
      have hj' := h2 t ht
      have hX := (shape hf hm' hZ (he t ht) hj' hu' (hd t ht)).1
      apply mem_sigma.mpr
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,hX⟩,hs t ht⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu'),hj',hd t ht,t,hm',he t ht⟩⟩
      change 1 ≤ u t
      omega
    · intro t ht v hv heq
      have h0 : u t = u v := congrArg Sigma.fst heq
      have h1 : j t = j v := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq
      exact rep_unique ha hc (he t ht) (by rw [h0,h1]; exact he v hv)
  rw [card_sigma] at hb
  exact_mod_cast hb

end Large281

end

-- Large281One
section

namespace Large281
open Filter Finset Joint281 Brun281 Real
open scoped Classical

/-- A fixed label contributes arbitrarily little to the exceptional set relative
to the number of simultaneously sifted parameters. -/
theorem one_label (hw : Weights) (hr : Rates) {S : ℕ → Prop} (hs : Sparse S)
    (F : Finset (ℤ × ℤ)) (hpos : ∀ f ∈ F, 0 < f.1)
    (had : ∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ f ∈ F, ¬ (p : ℤ) ∣ ev f t)
    (f : ℤ × ℤ) (hf : f ∈ F) (c : ℕ) (hc : 0 < c)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ᶠ z : ℕ in atTop,
      let Z := z^a
      let X := Z^a
      0 < (sample F X Z).card ∧
      ((exceptions F f c S X Z).card : ℝ) ≤ ε * (sample F X Z).card := by
  obtain ⟨m,hm,hb⟩ := boxes hw hr F hpos had f hf c hc
  filter_upwards [hb, eventually_ge_atTop 1] with a hba ha
  obtain ⟨C,hC,hb'⟩ := hba
  have hL := scale_pos (hpos f hf) hc
  filter_upwards [hb', cost_limit hs _ _ hL ha C (ε/4) hC (by positivity),
    eventually_ge_atTop (scale f c), eventually_ge_atTop 2] with z hz hcost hZ h2
  let Z := z^a
  let X := Z^a
  let M := mass (res1 (root F)) Z
  have hzl : z ≤ Z := Nat.le_self_pow (by omega) _
  obtain ⟨hM,hlo,hup⟩ := hz
  change (X:ℝ)*M/4 ≤ ((sample F X Z).card:ℝ) at hlo
  obtain ⟨G,hG,hcard⟩ := packing (X := X) S hf (hpos f hf) hc hm hzl (hZ.trans hzl)
  have hx : 0 < X := by unfold X Z; positivity
  have hm' : 0 < M := hM
  refine ⟨?_, hcard.trans ((hcost _ _ G M hM hG hup).trans ?_)⟩
  · exact_mod_cast lt_of_lt_of_le (by positivity : 0 < (X:ℝ)*M/4) hlo
  · have hbound := mul_le_mul_of_nonneg_left hlo he.le
    change ε/4*(X:ℝ)*M ≤ ε*(sample F X Z).card
    linarith only [hbound]

end Large281

end

-- Large281Final
section

namespace Large281

open Finset Filter Joint281
open scoped Classical

-- Union bound over all affine targets and admissible values of the fixed content.
private theorem select {α : Type*} (I : Finset α) (W : Finset ℕ) (E : α → Finset ℕ)
    (h : 0 < W.card) (he : ∀ i ∈ I, ((E i).card:ℝ) ≤ 1 / (I.card + (1:ℝ)) * W.card) :
    ∃ t ∈ W, ∀ i ∈ I, t ∉ E i := by
  have ht : ((I.biUnion E).card:ℝ) < W.card := by
    calc
      _ ≤ ∑ i ∈ I, ((E i).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _ ∈ I, 1/(I.card+(1:ℝ)) * W.card := sum_le_sum he
      _ < _ := by
        rw [sum_const, nsmul_eq_mul]
        have : 0 < (W.card:ℝ) := by positivity
        field_simp
        linarith
  have h' : ¬ W ⊆ I.biUnion E := fun he' => ht.not_ge (by exact_mod_cast card_le_card he')
  obtain ⟨t,ht',he'⟩ := not_subset.mp h'
  exact ⟨t,ht',fun i hi he'' => he' (mem_biUnion.mpr ⟨i,hi,he''⟩)⟩

theorem large_of_rates (hw : Weights) (hr : Rates) {S : ℕ → Prop} (h : Sparse S) : Large S := by
  intro F hf had B T
  let I := F ×ˢ Icc 1 B
  by_cases hi : I.Nonempty
  · let ε := 1 / (I.card + (1:ℝ))
    have hε : 0 < ε := by unfold ε; positivity
    have hu : ∀ᶠ a : ℕ in atTop, ∀ i ∈ I, ∀ᶠ z : ℕ in atTop,
        let Z := z^a
        let X := Z^a
        0 < (sample F X Z).card ∧
        ((exceptions F i.1 i.2 S X Z).card : ℝ) ≤ ε * (sample F X Z).card := by
      rw [eventually_all_finset]
      intro i hi'
      obtain ⟨hl,hh⟩ := mem_product.mp hi'
      exact one_label hw hr h F hf had _ hl _ (mem_Icc.mp hh).1 ε hε
    obtain ⟨a,ha,ha'⟩ := (hu.and (eventually_ge_atTop 1)).exists
    obtain ⟨z,hz,hz'⟩ := (((eventually_all_finset I).mpr ha).and (eventually_ge_atTop T)).exists
    let Z := z^a
    let X := Z^a
    obtain ⟨q,hq⟩ := hi
    obtain ⟨t,ht,hex⟩ := select I (sample F X Z)
      (fun i => exceptions F i.1 i.2 S X Z) (hz q hq).1 (fun i h => (hz i h).2)
    have hx : T ≤ X := hz'.trans ((Nat.le_self_pow (by omega : a ≠ 0) _).trans
      (Nat.le_self_pow (by omega : a ≠ 0) _))
    refine ⟨t,hx.trans (mem_Ico.mp (mem_filter.mp ht).1).1,?_⟩
    intro f hF c hc hc' u j hj hu hs he
    by_contra hd
    apply hex (f,c) (mem_product.mpr ⟨hF,mem_Icc.mpr ⟨hc,hc'⟩⟩)
    exact mem_filter.mpr ⟨ht,u,j,hj,hu,hs,he,hd⟩
  exact ⟨T,le_rfl,fun f hF c hc hc' => (hi ⟨(f,c),
    mem_product.mpr ⟨hF,mem_Icc.mpr ⟨hc,hc'⟩⟩⟩).elim⟩

end Large281

end

-- Large281WeightA
section

open Finset Real Filter Mert281
namespace Large281

def Rbd (s : ℕ) (r : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → 0 ≤ r p ∧ r p ≤ (s:ℝ)/p ∧ r p ≤ 1-1/(p:ℝ)^3

lemma Rbd.pos {s : ℕ} {r : ℕ → ℝ} (h : Rbd s r) {p : ℕ} (hp : p.Prime) :
    0 < 1 - r p := by
  have ha : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  linarith [(h p hp).2.2,show (0:ℝ) < 1/(p:ℝ)^3 by positivity]

lemma Rbd.mpos {s : ℕ} {r : ℕ → ℝ} (h : Rbd s r) (z : ℕ) : 0 < mass r z :=
  prod_pos (fun _ hp => h.pos (Nat.mem_primesLE.mp hp).2)

lemma subs {u v : ℕ} (h : u ≤ v) : u.primesLE ⊆ v.primesLE := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨h₁.trans h,h₂⟩

lemma vp (z : ℕ) : 0 < V z.primesLE :=
  vpos (fun _ hp => (Nat.mem_primesLE.mp hp).2)

lemma Rbd.wlow {s : ℕ} {r : ℕ → ℝ} (h : Rbd s r) {p : ℕ} (hp : p.Prime) (hs : 2*s ≤ p) :
    (1-(p:ℝ)⁻¹)^(2*s) ≤ 1-r p := by
  have h₁ : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h₂ : (0:ℝ) < p := by linarith
  have h₃ := inv_lt_one_of_one_lt₀ h₁
  have h₄ : (2:ℝ)*s/p ≤ 1 := by rw [div_le_iff₀ h₂,one_mul];exact_mod_cast hs
  have h₅ : 0 ≤ (s:ℝ)/p := by positivity
  have hl := one_add_mul_le_pow (show -(2:ℝ) ≤ (p:ℝ)⁻¹ by linarith [inv_pos.mpr h₂]) (2*s)
  have hl' : 1 + 2*((s:ℝ)/p) ≤ (1 + (p:ℝ)⁻¹)^(2*s) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,mul_assoc] using hl
  have he : (1 + 2*((s:ℝ)/p)) * (1-r p) ≥ 1 := by
    rw [mul_div_assoc] at h₄
    nlinarith [(h p hp).2.1]
  apply le_of_mul_le_mul_left _ (show 0 < (1+(p:ℝ)⁻¹)^(2*s) by positivity)
  rw [← mul_pow]
  exact (pow_le_one₀ (mul_nonneg (by positivity) (by linarith))
    (by nlinarith [sq_nonneg (p:ℝ)⁻¹])).trans
    (he.trans (mul_le_mul_of_nonneg_right hl' (h.pos hp).le))

lemma Rbd.mlow {s : ℕ} {r : ℕ → ℝ} (h : Rbd s r) {u v : ℕ}
    (hs : 2*s ≤ u) (hu : u ≤ v) :
    mass r u * V (v.primesLE \ u.primesLE)^(2*s) ≤ mass r v := by
  have he : mass r v = (∏ p ∈ v.primesLE \ u.primesLE, (1-r p)) * mass r u :=
    (prod_sdiff (subs hu)).symm
  rw [he,mul_comm,mass,V,← prod_pow]
  apply mul_le_mul_of_nonneg_right _ (h.mpos u).le
  apply Finset.prod_le_prod
  · intro p hp
    have hp' := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
    exact pow_nonneg (sub_nonneg.mpr (inv_lt_one_of_one_lt₀
      (by exact_mod_cast hp'.one_lt : 1 < (p:ℝ))).le) _
  · intro p hp
    have hp' := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
    exact h.wlow hp' (hs.trans (le_of_not_ge fun hc =>
      (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hc,hp'⟩)))

end Large281

end

-- Large281WeightB
section

open Finset Real Filter Mert281
namespace Large281

noncomputable def bcoef (s : ℕ) : ℝ := 16 * (4*(s:ℝ)^2 + 2*s)

lemma sumexp (s : ℕ) (P : Finset ℕ) :
    ∏ p ∈ P, (1 + bcoef s * ((p:ℝ)^2)⁻¹) ≤
      exp (bcoef s * ∑' p : ℕ, ((p:ℝ)^2)⁻¹) := by
  have hs : 0 ≤ bcoef s := by unfold bcoef; positivity
  calc
    _ ≤ ∏ p ∈ P, exp (bcoef s * ((p:ℝ)^2)⁻¹) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun _ _ => by rw [add_comm];exact add_one_le_exp _)
    _ ≤ _ := by
      rw [← exp_sum,← mul_sum]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum P
          (fun i _ => by positivity)) hs)

def Qbd (s m : ℕ) (r q : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → m < p →
    0 ≤ q p ∧ q p ≤ 4*(s:ℝ)/p ∧ q p ≤ 1-1/(p:ℝ)^3 ∧
    2*r p + 2/(p:ℝ) - (4*(s:ℝ)^2 + 2*s)/(p:ℝ)^2 ≤ q p

variable {s m : ℕ} {r q : ℕ → ℝ}

lemma Qbd.pos (h : Qbd s m r q) {p : ℕ} (hp : p.Prime) (hm : m < p) :
    0 ≤ 1-q p := by
  have ha : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  linarith [(h p hp hm).2.2.1,show (0:ℝ) < 1/(p:ℝ)^3 by positivity]

lemma Qbd.up (h : Qbd s m r q) (hr : Rbd s r)
    {p : ℕ} (hp : p.Prime) (hm : m < p) (hs : 2*s ≤ p) :
    1-q p ≤ (1 + bcoef s * ((p:ℝ)^2)⁻¹) * ((1-r p)*(1-(p:ℝ)⁻¹))^2 := by
  have h₁ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₂ : (0:ℝ) < p := by linarith
  have ha : (p:ℝ)⁻¹ ≤ 1/2 := by rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) h₁
  obtain ⟨hb,hc,_⟩ := hr p hp
  have hd : r p ≤ 1/2 := hc.trans (by
    rw [div_le_div_iff₀ h₂ (by norm_num),one_mul,mul_comm]
    exact_mod_cast hs)
  have hh := mul_le_mul_of_nonneg_left hb (inv_pos.mpr h₂).le
  have he : 1 / 4 ≤ (1-r p)*(1-(p:ℝ)⁻¹) := by nlinarith
  have hf : 1 ≤ 16 * ((1-r p)*(1-(p:ℝ)⁻¹))^2 := by nlinarith
  have hg : 1-2*r p-2*(p:ℝ)⁻¹ ≤ ((1-r p)*(1-(p:ℝ)⁻¹))^2 := by
    nlinarith [sq_nonneg ((1-r p)*(1-(p:ℝ)⁻¹)-1)]
  have hl := (h p hp hm).2.2.2
  rw [div_eq_mul_inv,div_eq_mul_inv] at hl
  unfold bcoef
  linarith [mul_le_mul_of_nonneg_right hf
    (by positivity : 0 ≤ (4*(s:ℝ)^2+2*s)*((p:ℝ)^2)⁻¹)]

lemma Qbd.all (h : Qbd s m r q) (hr : Rbd s r) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℕ, 2*s+m ≤ z →
      (∏ p ∈ z.primesLE \ m.primesLE, (1-q p)) * (log z)^2 ≤ K * mass r z^2 := by
  let T := 2*s+m
  let W := exp (bcoef s * ∑' p : ℕ, ((p:ℝ)^2)⁻¹)
  let c := mass r T * V T.primesLE
  have hw : 0 < W := exp_pos _
  have hc : 0 < c := mul_pos (hr.mpos T) (vp T)
  refine ⟨W/c^2,by positivity,fun z hz => ?_⟩
  let P := z.primesLE \ T.primesLE
  have hp {p y : ℕ} (ha : p ∈ z.primesLE \ y.primesLE) : p.Prime ∧ y < p := by
    have ht := (Nat.mem_primesLE.mp (mem_sdiff.mp ha).1).2
    exact ⟨ht,lt_of_not_ge fun he => (mem_sdiff.mp ha).2 (Nat.mem_primesLE.mpr ⟨he,ht⟩)⟩
  have hm : m ≤ T := by unfold T;omega
  have hv : (∏ p ∈ z.primesLE \ m.primesLE, (1-q p)) ≤ ∏ p ∈ P, (1-q p) := by
    apply prod_le_prod_of_subset_of_le_one (sdiff_subset_sdiff Subset.rfl (subs hm))
    · exact fun _ ha => h.pos (hp ha).1 (hp ha).2
    · exact fun p ha _ => sub_le_self _ (h p (hp ha).1 (hp ha).2).1
  let M := ∏ p ∈ P, (1-r p)
  have hb : (∏ p ∈ P, (1-q p)) ≤ W * (M * V P)^2 := by
    have tt {p : ℕ} (ha : p ∈ P) : m < p := lt_of_le_of_lt hm (hp ha).2
    calc
      _ ≤ ∏ p ∈ P, (1 + bcoef s * ((p:ℝ)^2)⁻¹) * ((1-r p)*(1-(p:ℝ)⁻¹))^2 := by
        apply Finset.prod_le_prod (fun p ha => h.pos (hp ha).1 (tt ha))
        intro p ha
        exact h.up hr (hp ha).1 (tt ha) ((Nat.le_add_right (2*s) m).trans (hp ha).2.le)
      _ ≤ _ := by
        rw [prod_mul_distrib,prod_pow,prod_mul_distrib]
        exact mul_le_mul_of_nonneg_right (sumexp s P) (sq_nonneg _)
  have hs : M * mass r T = mass r z := prod_sdiff (subs hz)
  have ht : V P * V T.primesLE = V z.primesLE := v_sdiff (subs hz)
  have hlog := v_log_upper z
  have hl : 0 ≤ log z * V z.primesLE := by
    by_cases h0 : z = 0
    · simp [h0]
    exact mul_nonneg (log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))) (vp z).le
  calc
    _ ≤ W * (M * V P)^2 * (log z)^2 :=
      mul_le_mul_of_nonneg_right (hv.trans hb) (sq_nonneg _)
    _ = W/c^2 * mass r z^2 * (log z * V z.primesLE)^2 := by
      rw [← hs,← ht]
      have ht' := vp T
      have hm' := hr.mpos T
      unfold c
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hl hlog)

end Large281

end

-- Large281WeightC
section

open Finset Real Filter Mert281
namespace Large281

lemma band_low {z A : ℕ} (hz : 2 ≤ z) (hA : 1 ≤ A) :
    1 ≤ V ((z^A).primesLE \ z.primesLE) * (4+16*A) := by
  have hx : z ≤ z^A := Nat.le_self_pow (by omega) _
  have h₁ := v_log_lower (hz.trans hx)
    (P:=(z^A).primesLE) (fun _ h => (Nat.mem_primesLE.mp h).symm)
  have h₂ := v_log_upper z
  have h₃ := vle (P:=z.primesLE) (fun _ h => (Nat.mem_primesLE.mp h).2)
  rw [Nat.cast_pow,log_pow,← v_sdiff (subs hx),mul_assoc] at h₁
  have hp := vpos (P:=(z^A).primesLE \ z.primesLE)
    (fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2)
  apply h₁.trans
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith [mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ A)]

variable {s : ℕ} {r : ℕ → ℝ}

lemma Rbd.bcmp (h : Rbd s r) {z A : ℕ} (hz : 2 ≤ z) (hs : 2*s ≤ z) (hA : 1 ≤ A) :
    mass r z ≤ mass r (z^A) * (4+16*A)^(2*s) := by
  have hx : z ≤ z^A := Nat.le_self_pow (by omega) _
  have hh := one_le_pow₀ (band_low hz hA) (n:=2*s)
  rw [mul_pow] at hh
  refine (le_mul_of_one_le_right (h.mpos z).le hh).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.mlow hs hx) (by positivity)

lemma Rbd.mass_low (h : Rbd s r) {z : ℕ} (hz : 2 ≤ z) (hs : 2*s ≤ z) :
    mass r (2*s) ≤ mass r z * (20*(z:ℝ))^(2*s) := by
  have h₁ := v_log_lower hz (P:=z.primesLE \ (2*s).primesLE)
    (fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).symm)
  have hp := vpos (P:=z.primesLE \ (2*s).primesLE)
    (fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2)
  have ht : 4+16*log z ≤ 20*(z:ℝ) := by linarith [log_le_sub_one_of_pos (show 0 < (z:ℝ) by positivity),show (2:ℝ) ≤ z by exact_mod_cast hz]
  have hh := one_le_pow₀ (h₁.trans (mul_le_mul_of_nonneg_left ht hp.le)) (n:=2*s)
  rw [mul_pow] at hh
  refine (le_mul_of_one_le_right (h.mpos (2*s)).le hh).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.mlow le_rfl hs) (by positivity)

lemma Rbd.technical (h : Rbd s r) {A : ℕ} (hA : 1 ≤ A) :
    ∀ᶠ z : ℕ in atTop, log z ≤ (z:ℝ)^(2*s+2) * mass r (z^A) := by
  let C := (4+16*(A:ℝ))^(2*s)*20^(2*s)
  have hc : 0 < C := by unfold C; positivity
  have hm := h.mpos (2*s)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2*s),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (C / mass r (2*s)))] with z hz hs hk
  have hl := (div_le_iff₀ hm).mp hk
  have hb := (h.mass_low hz hs).trans (mul_le_mul_of_nonneg_right
    (h.bcmp hz hs hA) (by positivity))
  have he : C ≤ C * ((z:ℝ)^(2*s+1) * mass r (z^A)) := by
    apply hl.trans
    apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (z:ℝ)))
    unfold C
    rw [mul_pow (20:ℝ),pow_succ]
    exact le_of_eq (by ring)
  have ht : 1 ≤ (z:ℝ)^(2*s+1) * mass r (z^A) := le_of_mul_le_mul_left (by rwa [mul_one]) hc
  have hp : 0 < (z:ℝ) := by positivity
  have hv : log z ≤ z := by linarith [log_le_sub_one_of_pos hp]
  apply hv.trans
  apply le_trans (le_mul_of_one_le_right hp.le ht)
  rw [show 2*s+2 = (2*s+1)+1 by rfl,pow_succ _ (2*s+1)]
  exact le_of_eq (by ring)

end Large281

end

-- Large281Weight
section

open Filter
namespace Large281

theorem weights : Weights := by
  intro s m r q hr hq
  change Rbd s r at hr
  change Qbd s m r q at hq
  obtain ⟨K,hK,H⟩ := hq.all hr
  refine ⟨2*s+2,fun A hA => ⟨K*((4+16*(A:ℝ))^(2*s))^2,by positivity,?_⟩⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2*s+m),
    hr.technical hA] with z hz hm hh
  refine ⟨hr.mpos _,hh,(H z hm).trans ?_⟩
  have hc := hr.bcmp hz (by omega) hA
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr.mpos z).le hc 2) hK.le)
  exact le_of_eq (by ring)

end Large281

end

-- Large281Rates
section

namespace Large281.RCount
open Joint281 Brun281 Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {F : Finset (ℤ × ℤ)} {f : ℤ × ℤ} {c : ℕ}

noncomputable def b (P : Prop) : ℝ := if P then 1 else 0

lemma b0 (P : Prop) : 0 ≤ b P := by unfold b; split <;> simp

lemma bsum {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ S, b (P x)) = ((S.filter P).card : ℝ) := by
  have hb (x : α) : b (P x) = (if P x then 1 else 0 : ℝ) := by by_cases h : P x <;> simp [b,h]
  simp only [hb,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

def evp (g : ℤ × ℤ) (t : ZMod p) := (g.1:ZMod p)*t+g.2

def rt (F : Finset (ℤ × ℤ)) (t : ZMod p) : Prop := ∃ g ∈ F, evp g t = 0

def quad (f g : ℤ × ℤ) (c : ℕ) (u j : ZMod p) :=
  (g.1:ZMod p) * (j*(2*u+1-j)) + 2*c*((f.1:ZMod p)*g.2-g.1*(f.2:ZMod p))

def ff (F : Finset (ℤ × ℤ)) (f : ℤ × ℤ) (c : ℕ) (u j : ZMod p) : Prop :=
  ∃ g ∈ F, quad f g c u j = 0

noncomputable def R (F : Finset (ℤ × ℤ)) (p : ℕ) [Fact p.Prime] :=
  ∑ t : ZMod p, b (rt F t)

noncomputable def W (F : Finset (ℤ × ℤ)) (f : ℤ × ℤ) (c : ℕ) (u : ZMod p) :=
  ∑ j : ZMod p, b (ff F f c u j)

lemma root_cast (t : ℕ) : root F p t ↔ rt F (t:ZMod p) := by
  simp only [root,rt,ev,evp,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul,Int.cast_natCast]

lemma fail_cast (u j : ℕ) : fail F f c p u j ↔ ff F f c (u:ZMod p) (j:ZMod p) := by
  simp only [fail,ff,Q,quad,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul,
    Int.cast_sub,Int.cast_ofNat,Int.cast_one,Int.cast_natCast]

lemma res1_eq : res1 (root F) p = R F p / (p:ℝ) := by
  unfold res1 hits R
  congr 1
  rw [← bsum]
  refine sum_nbij' (fun n => (n:ZMod p)) ZMod.val (by simp)
    (fun t _ => mem_range.mpr t.val_lt) (fun t ht => ZMod.val_natCast_of_lt (mem_range.mp ht))
    (fun t _ => ZMod.natCast_zmod_val _) ?_
  simp [root_cast]

lemma res_eq : res (fail2 F f c) p =
    (∑ u : ZMod p, ∑ j : ZMod p, ∑ k : ZMod p,
       b (ff F f c u j ∨ ff F f c u k)) / (p:ℝ)^3 := by
  unfold res hits
  congr 1
  rw [← bsum]
  let T := (univ : Finset (ZMod p)) ×ˢ ((univ : Finset (ZMod p)) ×ˢ (univ : Finset (ZMod p)))
  let G := fun y : ZMod p × ZMod p × ZMod p => b (ff F f c y.1 y.2.1 ∨ ff F f c y.1 y.2.2)
  have eq : (∑ y ∈ T, G y) =
      ∑ u : ZMod p, ∑ j : ZMod p, ∑ k : ZMod p, b (ff F f c u j ∨ ff F f c u k) := by
    simp only [T,G,sum_product]
  rw [← eq]
  have mem (x : Fin 3 → ℕ) : x ∈ Brun281.box 0 (fun _ => p) ↔ ∀ i, x i < p := by
    simp [Brun281.box,Fintype.mem_piFinset]
  refine sum_nbij' (fun x => ((x 0 : ZMod p),(x 1 : ZMod p),(x 2 : ZMod p)))
    (fun y => ![y.1.val,y.2.1.val,y.2.2.val]) (by simp [T]) ?_ ?_ ?_ ?_
  · intro y _
    rw [mem]
    intro i
    fin_cases i <;> exact ZMod.val_lt _
  · intro x hx
    rw [mem] at hx
    funext i
    fin_cases i <;> exact ZMod.val_natCast_of_lt (hx _)
  · intro y _
    simp
  intro x _
  simp [G,fail2,fail_cast]

lemma card_lt (h : ∃ t : ZMod p, ¬ rt F t) : R F p ≤ (p:ℝ)-1 := by
  obtain ⟨t,ht⟩ := h
  have he : (univ.filter (rt F) : Finset (ZMod p)) ⊂ univ :=
    ⟨subset_univ _, fun hh => ht (mem_filter.mp (hh (mem_univ t))).2⟩
  have hh := card_lt_card he
  rw [card_univ,ZMod.card] at hh
  unfold R
  rw [bsum,le_sub_iff_add_le]
  exact_mod_cast hh

lemma rbound (h : ∃ t : ZMod p, ¬ rt F t) : R F p ≤ F.card := by
  obtain ⟨t,ht⟩ := h
  have h1 (g : ℤ × ℤ) (hg : g ∈ F) :
      (univ.filter fun x : ZMod p => evp g x = 0).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha d hd
    have ha' := (mem_filter.mp ha).2
    have hd' := (mem_filter.mp hd).2
    unfold evp at ha' hd'
    by_cases hx : (g.1:ZMod p) = 0
    · apply False.elim
      apply ht
      exact ⟨g,hg,by simpa [evp,hx] using ha'⟩
    exact mul_left_cancel₀ hx (add_right_cancel (ha'.trans hd'.symm))
  unfold R
  rw [bsum]
  norm_cast
  have hsub : (univ.filter (rt F) : Finset (ZMod p)) ⊆
      F.biUnion (fun g => univ.filter fun x : ZMod p => evp g x = 0) := by
    intro x hx
    rcases (mem_filter.mp hx).2 with ⟨g,hg,he⟩
    exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum h1).trans (by simp)))
lemma row_bound (u : ZMod p) (hg : ∀ g ∈ F, (g.1:ZMod p) ≠ 0) :
    W F f c u ≤ 2*(F.card:ℝ) := by
  let S (g : ℤ × ℤ) := univ.filter (fun j : ZMod p => quad f g c u j = 0)
  have h₂ (g : ℤ × ℤ) (h : g ∈ F) : (S g).card ≤ 2 := by
    by_cases he : (S g).Nonempty
    · obtain ⟨x,hx⟩ := he
      have hsub : S g ⊆ {x,2*u+1-x} := by
        intro j hj
        have he : (g.1:ZMod p)*((j-x)*(2*u+1-x-j)) = 0 := by
          have hx' := (mem_filter.mp hx).2
          have hj' := (mem_filter.mp hj).2
          unfold quad at hx' hj'
          linear_combination hj' - hx'
        have h0 := (mul_eq_zero.mp he).resolve_left (hg g h)
        rcases mul_eq_zero.mp h0 with H|H
        · exact mem_insert.mpr (.inl (sub_eq_zero.mp H))
        · exact mem_insert.mpr (.inr (mem_singleton.mpr (sub_eq_zero.mp H).symm))
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
    rw [not_nonempty_iff_eq_empty.mp he]; simp
  have hsub : (univ.filter fun j => ff F f c u j) ⊆ F.biUnion S := by
    intro j hj
    rcases (mem_filter.mp hj).2 with ⟨g,hg,he⟩
    exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  unfold W
  rw [bsum]
  norm_cast
  exact (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum h₂).trans (by simp [mul_comm])))

lemma col_eq (j : ZMod p) (hj : j ≠ 0) (hp : (2:ZMod p) ≠ 0)
    (hc : (c:ZMod p) ≠ 0) (hf : (f.1:ZMod p) ≠ 0) :
    (∑ u : ZMod p, b (ff F f c u j)) = R F p := by
  let U (t : ZMod p) := ((2*c*evp f t)/j+j-1)/2
  have hU (t : ZMod p) : j*(2*U t+1-j) = 2*c*evp f t := by
    unfold U
    rw [mul_div_cancel₀ _ hp,sub_add_cancel,add_sub_cancel_right,mul_div_cancel₀ _ hj]
  have hu : Function.Injective U := by
    intro x y he
    have hh := hU x
    rw [he,hU] at hh
    have he' := mul_left_cancel₀ (mul_ne_zero hp hc) hh.symm
    exact mul_left_cancel₀ hf (add_right_cancel he')
  have hQ (g : ℤ × ℤ) (t : ZMod p) :
      quad f g c (U t) j = 2*c*(f.1:ZMod p)*evp g t := by
    unfold quad
    rw [hU]
    unfold evp; ring
  symm
  unfold R
  refine Fintype.sum_bijective U ⟨hu,Finite.surjective_of_injective hu⟩ _ _ ?_
  intro t
  simp only [ff,rt,hQ,mul_eq_zero,hp,hc,hf,false_or]

lemma total (hf : f ∈ F) (hp : (2:ZMod p) ≠ 0)
    (hc : (c:ZMod p) ≠ 0) (hf' : (f.1:ZMod p) ≠ 0) :
    (∑ u : ZMod p, W F f c u) = (p:ℝ) + ((p:ℝ)-1)*R F p := by
  unfold W
  rw [sum_comm]
  have hh (j : ZMod p) : (∑ u : ZMod p, b (ff F f c u j)) =
      R F p + (if j=0 then (p:ℝ)-R F p else 0) := by
    by_cases hj : j = 0
    · subst j
      have h (u : ZMod p) : ff F f c u 0 :=
        ⟨f,hf,by unfold quad; ring⟩
      simp [b,h,ZMod.card]
    rw [if_neg hj,add_zero]
    exact col_eq _ hj hp hc hf'
  simp_rw [hh]
  simp [sum_add_distrib,ZMod.card,nsmul_eq_mul]
  ring

lemma triple_eq : res (fail2 F f c) p =
    (2*(p:ℝ)*(∑ u : ZMod p, W F f c u) - (∑ u : ZMod p, (W F f c u)^2)) / (p:ℝ)^3 := by
  have bor (P Q : Prop) : b (P ∨ Q) = b P + b Q - b P * b Q := by
    by_cases h : P <;> by_cases t : Q <;> simp [b,h,t]
  rw [res_eq,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro u _
  simp only [bor,Finset.sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,W]
  ring

lemma risks (hp : p.Prime) (h : ∃ t : ZMod p, ¬ rt F t) :
    0 ≤ res1 (root F) p ∧ res1 (root F) p ≤ (F.card:ℝ)/p ∧
      res1 (root F) p ≤ 1-1/(p:ℝ)^3 := by
  rw [res1_eq]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hr : 0 ≤ R F p := sum_nonneg fun _ _ => b0 _
  refine ⟨by positivity, div_le_div_of_nonneg_right (rbound h) hp'.le,?_⟩
  have ha := card_lt h
  apply (div_le_div_of_nonneg_right ha hp'.le).trans
  field_simp
  nlinarith

lemma risks2 (hp : p.Prime) (h : ∃ t : ZMod p, ¬ rt F t) (hf : f ∈ F)
    (ht : (2:ZMod p) ≠ 0) (hc : (c:ZMod p) ≠ 0)
    (hg : ∀ g ∈ F, (g.1:ZMod p) ≠ 0) (hs : 4*F.card < p) :
    0 ≤ res (fail2 F f c) p ∧ res (fail2 F f c) p ≤ 4*(F.card:ℝ)/p ∧
    res (fail2 F f c) p ≤ 1-1/(p:ℝ)^3 ∧
    2*res1 (root F) p + 2/(p:ℝ) - (4*(F.card:ℝ)^2 + 2*F.card)/(p:ℝ)^2 ≤
      res (fail2 F f c) p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hs' : 4*(F.card:ℝ)+1 ≤ p := by exact_mod_cast hs
  have h0 : 0 ≤ res (fail2 F f c) p := by
    rw [res_eq]
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => b0 _) (by positivity)
  rw [triple_eq] at h0 ⊢
  have hu := sum_le_sum (s:=(univ:Finset (ZMod p)))
    (fun i _ => row_bound (f:=f) (c:=c) i hg)
  have hv := sum_le_sum (s:=(univ:Finset (ZMod p)))
    (fun i _ => pow_le_pow_left₀ (show 0 ≤ W F f c i from sum_nonneg fun _ _ => b0 _)
      (row_bound i hg) 2)
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hu hv
  have hn : 0 ≤ ∑ u : ZMod p, (W F f c u)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hq : (2*(p:ℝ)*(∑ u : ZMod p, W F f c u) - (∑ u : ZMod p, (W F f c u)^2)) /
      (p:ℝ)^3 ≤ 4*F.card/(p:ℝ) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left hu hp'.le]
  refine ⟨h0,hq,hq.trans ?_,?_⟩
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hs' (sq_nonneg (p:ℝ))]
  rw [res1_eq,total hf ht hc (hg _ hf)]
  field_simp
  linarith [mul_le_mul_of_nonneg_left (rbound h) hp'.le]

end Large281.RCount

namespace Large281
open RCount Joint281 Brun281 Finset

theorem rates : Rates := by
  intro F hF ha
  have ht (p : ℕ) [Fact p.Prime] (hp : p.Prime) : ∃ t : ZMod p, ¬ rt F t := by
    obtain ⟨x,hx⟩ := ha p hp
    refine ⟨(x:ZMod p),?_⟩
    rintro ⟨g,hg,he⟩
    exact hx g hg ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      simpa [ev,evp] using he))
  dsimp only
  constructor
  · intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    exact risks hp (ht p hp)
  intro f hf c hc
  let b := F.sup (fun g => g.1.natAbs)
  refine ⟨4*F.card+2+c+b, ?_⟩
  intro p hp hp'
  let _ : Fact p.Prime := ⟨hp⟩
  have hne (a : ℕ) (h : 0 < a) (h' : a < p) : (a:ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff a p).mp he
    exact (not_le.mpr h') (Nat.le_of_dvd h hd)
  have h2 : (2:ZMod p) ≠ 0 := by simpa using hne 2 (by decide) (by omega)
  refine risks2 hp (ht p hp) hf h2 (hne c hc (by omega)) ?_ (by omega)
  intro g hg he
  have hgb : g.1.natAbs ≤ b := le_sup (f:=fun g => g.1.natAbs) hg
  have h1 := hF g hg
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have hd' : p ∣ g.1.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact (not_le.mpr (by omega : g.1.natAbs < p)) (Nat.le_of_dvd (by omega) hd')

end Large281

end

-- Large281
section

namespace Large281

theorem large {S : ℕ → Prop} (h : Sparse S) : Large S := large_of_rates weights rates h

end Large281

end

-- Local281Avoid
section

namespace Local281

open Finset

theorem bprime : Nat.Prime 4093 := by norm_num

theorem two_ne {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have ht : ¬ p ∣ 2 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp ht)

theorem b_ne {p : ℕ} (hp : p.Prime) (hne : p ≠ 4093) : (4093 : ZMod p) ≠ 0 := by
  have ht : ¬ p ∣ 4093 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp bprime).mp h)
  simpa using (mt (ZMod.natCast_eq_zero_iff 4093 p).mp ht)

theorem D_ne {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (hb : p ≠ 4093) (a : ℕ) :
    (D a : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  simpa [D] using mul_ne_zero (pow_ne_zero (8+(4*a+2)) (two_ne hp h2)) (b_ne hp hb)

def bad (p a : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  {255/2, 15/2, 243/32, (2*141969798+2^(4*a+2)-1)/(2*1047808)}

theorem bad_card (p a : ℕ) [Fact p.Prime] : (bad p a).card ≤ 4 := card_le_four

theorem ok_of_away {p a : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (hb : p ≠ 4093)
    (h : ℤ) (hh : (h : ZMod p) ∉ bad p a) : ok p a h := by
  have hp : p.Prime := Fact.out
  have hn := two_ne hp h2
  have hm := b_ne hp hb
  have h32 : (32 : ZMod p) ≠ 0 := by
    rw [show (32 : ZMod p) = 2^5 by norm_num]
    exact pow_ne_zero _ hn
  have hk : (2 * 1047808 : ZMod p) ≠ 0 := by
    have he : (2 * 1047808 : ZMod p) = 2^9 * 4093 := by norm_num
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ hn) hm
  simp only [bad, mem_insert, mem_singleton] at hh
  unfold ok H
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  refine ⟨fun h₁ => hh (.inl ?_), fun h₁ => hh (.inr (.inl ?_)),
    fun h₁ => hh (.inr (.inr (.inl ?_))), fun h₁ => hh (.inr (.inr (.inr ?_)))⟩
  · rw [eq_div_iff hn]
    linear_combination h₁
  · rw [eq_div_iff hn]
    linear_combination h₁
  · rw [eq_div_iff h32]
    linear_combination h₁
  · rw [eq_div_iff hk]
    linear_combination h₁

theorem ok_lift (a J : ℕ) (hp : J.Prime) (hj : 4093 < J) :
    ∃ h : ℤ, ok J a h ∧ ¬(J:ℤ) ∣ V a h - ((J:ℤ)-1)/2 := by
  let : Fact J.Prime := ⟨hp⟩
  have h2 : J ≠ 2 := by omega
  have hb : J ≠ 4093 := by omega
  let e : ℤ := ((J:ℤ) - 1) / 2
  let u := ((e : ZMod J) - (V a 0 : ZMod J)) / D a
  have hc : (insert u (bad J a)).card < (univ : Finset (ZMod J)).card := by
    rw [card_univ, ZMod.card]
    exact (card_insert_le _ _).trans_lt (by have := bad_card J a; omega)
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [mem_insert, not_or] at hx
  refine ⟨x.val, ok_of_away h2 hb _ (by simpa using hx.2), ?_⟩
  change ¬ (J:ℤ) ∣ V a (x.val : ℤ) - e
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, V_affine]
  push_cast
  rw [ZMod.natCast_zmod_val]
  intro he
  apply hx.1
  unfold u
  rw [eq_div_iff (D_ne h2 hb a)]
  linear_combination he

end Local281

end

-- Joint281Roots
section

namespace Joint281

open Local281 Finset Filter

abbrev Job := ℕ × ℤ

structure Stamp where
  t : Job
  a : ℕ
  j : ℕ
  deriving DecidableEq

def rv (a : ℕ) (x : ℤ) := 2^(4*a+2) * x - (2^(4*a+2)*(2^(4*a+2)-1))/2

def holes (a : ℕ) : Finset ℤ :=
  {rv a (-8374278), rv a (-134111238), rv a (-134013006), 0}

def Stamp.root (w : Stamp) (z : ℤ) : ℤ :=
  w.t.2 + (w.t.1 : ℤ) * (C w.j - (w.j : ℤ) * z)

def avoids (w : Stamp) (l : ℤ) := ∀ z ∈ holes w.a, w.root z ≠ l

lemma holes_le (a : ℕ) (z : ℤ) (hz : z ∈ holes a) : z ≤ 0 := by
  have h : 1 ≤ (2:ℤ)^(4*a+2) := one_le_pow₀ (by decide)
  have hh := Int.ediv_nonneg (mul_nonneg (by omega : (0:ℤ) ≤ 2^(4*a+2))
    (by omega : (0:ℤ) ≤ 2^(4*a+2)-1)) (by decide : (0:ℤ) ≤ 2)
  simp only [holes, mem_insert, mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> first | omega | (unfold rv; omega)

lemma holes_cover (p a : ℕ) (h : ℤ) (hn : ¬ ok p a h) :
    ∃ z ∈ holes a, (p:ℤ) ∣ V a h - z := by
  let q := (2:ℤ)^(4*a+2)
  unfold ok at hn
  push Not at hn
  by_cases h1 : (p:ℤ) ∣ 2*h-255
  · refine ⟨rv a (-8374278), by simp [holes], ?_⟩
    convert dvd_mul_of_dvd_right h1 (q*523904) using 1 <;> try rfl
    unfold V H rv q
    ring
  by_cases h2 : (p:ℤ) ∣ 2*h-15
  · refine ⟨rv a (-134111238), by simp [holes], ?_⟩
    convert dvd_mul_of_dvd_right h2 (q*523904) using 1 <;> try rfl
    unfold V H rv q
    ring
  by_cases h3 : (p:ℤ) ∣ 32*h-243
  · refine ⟨rv a (-134013006), by simp [holes], ?_⟩
    convert dvd_mul_of_dvd_right h3 (q*32744) using 1 <;> try rfl
    unfold V H rv q
    ring
  refine ⟨0, by simp [holes], ?_⟩
  have hv := hn h1 h2 h3
  convert dvd_mul_of_dvd_right hv ((2:ℤ)^(4*a+1)) using 1 <;> try rfl
  unfold V
  rw [show 4*a+2=4*a+1+1 by omega, pow_succ 2 (4*a+1),
    mul_comm ((2:ℤ)^(4*a+1)) 2, mul_assoc 2, mul_assoc 2, Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0)]
  ring

lemma C_spec (j : ℕ) : 2 * C j = (j:ℤ) * ((j:ℤ)-1) := by
  unfold C
  have hj : (2:ℤ) ∣ (j:ℤ) * ((j:ℤ)-1) := by
    by_cases h : (2:ℤ) ∣ (j:ℤ)
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right (by omega) _
  exact Int.mul_ediv_cancel' hj

lemma old_ok {w : Stamp} {p : ℕ} {h n : ℤ}
    (he : n + w.t.2 = (w.t.1:ℤ) * ((w.j:ℤ) * V w.a h - C w.j))
    (hx : ∀ z ∈ holes w.a, ¬ (p:ℤ) ∣ n + w.root z) : ok p w.a h := by
  by_contra hn
  obtain ⟨z,hz,hd⟩ := holes_cover p w.a h hn
  apply hx z hz
  convert dvd_mul_of_dvd_right hd ((w.t.1:ℤ)*w.j) using 1 <;> try rfl
  unfold Stamp.root
  linear_combination he

lemma nodvd_abs {x : ℤ} (hx : x ≠ 0) {j : ℕ} (hj : x.natAbs < j) :
    ¬ (j:ℤ) ∣ x := by
  intro h
  have ht : j ∣ x.natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr h)
  exact (Nat.not_le.mpr hj) (Nat.le_of_dvd (by omega) ht)

lemma eventually_high (z : ℤ) : ∀ᶠ J : ℕ in atTop, ∀ j ≥ J, z < C j := by
  filter_upwards [eventually_gt_atTop (z.natAbs + 2)] with J hJ j hj
  have h : 2 ≤ (j:ℤ) := by omega
  have he := C_spec j
  have : z < (j:ℤ)-1 := by omega
  nlinarith

lemma diagonal (k u : ℕ) (hk : 2 ≤ k) (hu : 0 < u) (z : ℤ) (hz : z ≤ 0) :
    ∀ᶠ J : ℕ in atTop, (k:ℤ) * (C J - (J:ℤ) * z) ≠ C (u*J) := by
  let R : ℤ := u - (k:ℤ) - 2*k*z
  filter_upwards [eventually_gt_atTop R.natAbs] with J hJ he
  have Hj : (J:ℤ) ≠ 0 := by omega
  have eq : (J:ℤ)*((u:ℤ)^2-k) = R := by
    apply mul_left_cancel₀ Hj
    have hc := C_spec (u*J)
    push_cast at hc
    dsimp [R]
    linear_combination -2*he + (k:ℤ)*(C_spec J) - hc
  have hr : R = 0 := by
    by_contra hn
    exact nodvd_abs hn hJ ⟨_, eq.symm⟩
  rw [hr, mul_eq_zero] at eq
  have huu := eq.resolve_left Hj
  have hu' : (0:ℤ) < u := by omega
  have hk' : 2 ≤ (k:ℤ) := by omega
  dsimp [R] at hr
  by_cases h : z = 0
  · rw [h] at hr
    have : (u:ℤ) = k := by omega
    rw [this] at huu
    nlinarith
  have hn : z ≤ -1 := by omega
  nlinarith [mul_nonneg (show 0 ≤ (k:ℤ) by omega) (show 0 ≤ -z-1 by omega)]

lemma cast_prime {p : ℕ} (hp : p.Prime) : Prime (p:ℤ) := by
  simpa [Int.prime_iff_natAbs_prime] using hp

def updated {m : ℕ} (c : Fin m → ℕ) (t : Job) (J : ℕ) (i : Fin m) :=
  if (i.val : ℤ) = t.2 then c i * J else c i

def tasks {m : ℕ} (c : Fin m → ℕ) : Finset Job :=
  {(1,-1),(1,(m:ℤ))} ∪ univ.biUnion fun i : Fin m =>
    ((2*c i).divisors.filter (fun k => 2 ≤ k)).image fun k => (k, (i.val:ℤ) + C k)

lemma tasks_mem {m : ℕ} {c : Fin m → ℕ} (hc : ∀ i, 0 < c i) (t : Job) :
    t ∈ tasks c ↔ t = (1,-1) ∨ t = (1,(m:ℤ)) ∨
      ∃ i : Fin m, t.2 = (i.val:ℤ) + C t.1 ∧ 2 ≤ t.1 ∧ t.1 ∣ 2*c i := by
  obtain ⟨k,l⟩ := t
  simp only [tasks, mem_union, mem_insert, mem_singleton, mem_biUnion, mem_univ, true_and,
    mem_image, mem_filter, Nat.mem_divisors, Prod.mk.injEq]
  have hn : ∀ i, 2*c i ≠ 0 := fun i => by have := hc i; omega
  grind

lemma new_divisor {j d k : ℕ} (hp : j.Prime) (hk : k ∣ d*j) (hn : ¬ k ∣ d) :
    ∃ u, u ∣ d ∧ k = u*j := by
  by_cases hj : j ∣ k
  · obtain ⟨u,rfl⟩ := hj
    refine ⟨u,?_,mul_comm _ _⟩
    rw [mul_comm d j] at hk
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hk
  exact False.elim (hn ((hp.coprime_iff_not_dvd.mpr hj).symm.dvd_of_dvd_mul_right hk))

lemma updated_pos {m : ℕ} {c : Fin m → ℕ} (hc : ∀ i, 0 < c i) {J : ℕ}
    (hp : J.Prime) (t : Job) (i : Fin m) : 0 < updated c t J i := by
  unfold updated
  split
  · exact Nat.mul_pos (hc _) hp.pos
  exact hc _

lemma updated_dvd {m : ℕ} (c : Fin m → ℕ) (t : Job) (J : ℕ) (i : Fin m) :
    c i ∣ updated c t J i := by
  unfold updated
  split <;> simp

lemma new_tasks {m : ℕ} {c : Fin m → ℕ} (hc : ∀ i, 0 < c i) {J : ℕ}
    (hp : J.Prime) (t t' : Job) (h' : t' ∈ tasks (updated c t J)) (hold : t' ∉ tasks c) :
    ∃ i : Fin m, (i.val:ℤ) = t.2 ∧ ∃ u ∈ (2*c i).divisors, 0 < u ∧
      t'.1 = u*J ∧ t'.2 = t.2 + C (u*J) := by
  rw [tasks_mem (updated_pos hc hp t)] at h'
  rw [tasks_mem hc] at hold
  rcases h' with h|h|⟨i,he,hk,hd⟩
  · exact (hold (.inl h)).elim
  · exact (hold (.inr (.inl h))).elim
  have hn : ¬ t'.1 ∣ 2*c i := fun ht => hold (.inr (.inr ⟨i,he,hk,ht⟩))
  unfold updated at hd
  split at hd
  next h =>
    rw [← mul_assoc] at hd
    obtain ⟨u,hu,he'⟩ := new_divisor hp hd hn
    have hh : 0 < u := by
      by_contra! hu
      rw [show u=0 by omega,zero_mul] at he'
      omega
    exact ⟨i,h,u,Nat.mem_divisors.mpr ⟨hu,by have := hc i; omega⟩,hh,he',by rw [he,h,he']⟩
  next => exact (hn hd).elim

lemma tasks_mono {m : ℕ} {c : Fin m → ℕ} (hc : ∀ i, 0 < c i) {J : ℕ}
    (hp : J.Prime) (t : Job) : tasks c ⊆ tasks (updated c t J) := by
  intro x hx
  rw [tasks_mem hc] at hx
  rw [tasks_mem (updated_pos hc hp t)]
  exact hx.imp_right (fun h => h.imp_right (by
    rintro ⟨i,he,hk,hd⟩
    exact ⟨i,he,hk,hd.trans (mul_dvd_mul_left 2 (updated_dvd c t J i))⟩))

def safe {m : ℕ} (c : Fin m → ℕ) (W : Finset Stamp) :=
  ∀ w ∈ W, ∀ t ∈ tasks c, avoids w t.2

lemma ev_safe {m : ℕ} {c : Fin m → ℕ} {W : Finset Stamp}
    (hc : ∀ i, 0 < c i) (hs : safe c W) (t : Job) (ht : t ∈ tasks c) (a : ℕ) :
    ∀ᶠ J : ℕ in atTop, J.Prime → safe (updated c t J) (insert ⟨t,a,J⟩ W) := by
  have htk : 1 ≤ t.1 := by
    rcases (tasks_mem hc t).mp ht with rfl|rfl|⟨i,_,hk,_⟩ <;> first | exact le_rfl | omega
  have h1 : ∀ᶠ J : ℕ in atTop, ∀ t' ∈ tasks c, avoids ⟨t,a,J⟩ t'.2 := by
    apply (eventually_all_finset _).mpr
    intro t' _
    filter_upwards [eventually_high (t'.2-t.2)] with J hJ z hz
    have hz' := holes_le a z hz
    have hk : 1 ≤ (t.1:ℤ) := by omega
    have hn : 0 ≤ C J := by
      have h := C_spec J
      by_cases h0 : J=0
      · subst J; norm_num [C]
      nlinarith [show 1 ≤ (J:ℤ) by omega]
    have hj := hJ J le_rfl
    change t.2 + (t.1:ℤ) * (C J - (J:ℤ)*z) ≠ t'.2
    have hh : 0 ≤ -(J:ℤ)*z := mul_nonneg_of_nonpos_of_nonpos (by omega) hz'
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hn, mul_nonneg (Nat.cast_nonneg (α:=ℤ) t.1) hh]
  have h2 : ∀ᶠ J : ℕ in atTop, ∀ w ∈ W, ∀ z ∈ holes w.a, ∀ j ≥ J, w.root z - t.2 < C j := by
    simp only [eventually_all_finset]
    exact fun w _ z _ => eventually_high _
  have h3 : ∀ᶠ J : ℕ in atTop, ∀ i : Fin m, (i.val:ℤ)=t.2 →
      ∀ u ∈ (2*c i).divisors, 0 < u → avoids ⟨t,a,J⟩ (t.2 + C (u*J)) := by
    apply eventually_all.mpr
    intro i
    by_cases h : (i.val:ℤ)=t.2
    · have hk : 2 ≤ t.1 := by
        rcases (tasks_mem hc t).mp ht with hh|hh|⟨l,_,hl,_⟩
        · rw [hh] at h; simp at h
        · rw [hh] at h; simp at h; exact (i.isLt.ne h).elim
        · exact hl
      have hu : ∀ᶠ J : ℕ in atTop, ∀ u ∈ (2*c i).divisors, ∀ z ∈ holes a,
          (t.1:ℤ) * (C J - (J:ℤ)*z) ≠ C (u*J) := by
        simp only [eventually_all_finset]
        intro u hd z hz
        exact diagonal t.1 u hk (Nat.pos_of_mem_divisors hd) z (holes_le a z hz)
      filter_upwards [hu] with J hJ _ u hd _ z hz
      exact fun he => hJ u hd z hz (add_left_cancel he)
    · exact Eventually.of_forall (fun _ hh => (h hh).elim)
  filter_upwards [h1,h2,h3] with J hJ hW hv hp w hw t' ht'
  by_cases ht'' : t' ∈ tasks c
  · rcases mem_insert.mp hw with rfl|hw
    · exact hJ t' ht''
    · exact hs w hw t' ht''
  obtain ⟨i,hi,u,hu,hu',_,hl⟩ := new_tasks hc hp t t' ht' ht''
  rw [hl]
  rcases mem_insert.mp hw with rfl|hw
  · exact hv i hi u hu hu'
  intro z hz
  have := hW w hw z hz (u*J) (Nat.le_mul_of_pos_left J hu')
  omega

end Joint281

end

-- Adm281
section

open Finset
namespace Joint281

lemma adm_of_good {S : Finset (ℤ × ℤ)} {M : ℤ} (_hM : 0 < M)
    (hs : ∀ f ∈ S, 0 < f.1 ∧ f.1 ∣ M^2)
    (hc : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ M → ∀ f ∈ S, ¬ (p:ℤ) ∣ f.2)
    (hb : ∀ p : ℕ, p.Prime → p ≤ S.card → (p:ℤ) ∣ M) :
    ∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ f ∈ S, ¬ (p:ℤ) ∣ ev f t := by
  intro p hp
  by_cases hd : (p:ℤ) ∣ M
  · exact ⟨0, fun f hf => by simpa [ev] using hc p hp hd f hf⟩
  have hc' : S.card < p := lt_of_not_ge (fun h => hd (hb p hp h))
  by_contra! h
  have hbad (t : Fin p) : ∃ f : S, (p:ℤ) ∣ ev f.val (t.val:ℤ) := by
    obtain ⟨f,hf,he⟩ := h t.val
    exact ⟨⟨f,hf⟩,he⟩
  choose g hg using hbad
  have hprime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have inj : Function.Injective g := by
    intro i j he
    have hw := hg i
    rw [he] at hw
    have hprod : (p:ℤ) ∣ (g j).val.1 * ((i.val:ℤ)-j.val) := by
      rw [mul_sub]
      simpa only [ev,add_sub_add_right_eq_sub] using dvd_sub hw (hg j)
    have hnd : ¬ (p:ℤ) ∣ (g j).val.1 := fun hn =>
      hd (hprime.dvd_of_dvd_pow (dvd_trans hn (hs _ (g j).property).2))
    have heq := (hprime.dvd_or_dvd hprod).resolve_left hnd
    obtain ⟨k,hk⟩ := heq
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    rcases lt_trichotomy k 0 with hneg|hz|hpos
    · have hh : k ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℤ)≤p)
      omega
    · subst k; simp at hk; omega
    · have hh : 1 ≤ k := by omega
      have := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℤ)≤p)
      omega
  have bound := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin,Fintype.card_coe] at bound
  omega

end Joint281

end

-- Adm281B
section

namespace Joint281

lemma choose_multiple {j : ℕ} (hp : j.Prime) (m z : ℤ) (h : ¬(j:ℤ)∣m) :
    ∃ t w : ℤ, z + m*t = (j:ℤ)^2*w := by
  have hc : IsCoprime m (j:ℤ) :=
    (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h |>.symm
  obtain ⟨a,b,hab⟩ := (hc.pow_right : IsCoprime m ((j:ℤ)^2))
  exact ⟨-z*a,z*b,by linear_combination -z * hab⟩

end Joint281

end

-- Joint281State
section

namespace Joint281
open Local281 Finset Filter

def Stamp.base (w : Stamp) : ℤ := (w.t.1:ℤ) * w.j * D w.a

def UnitAt (M z : ℤ) := ∀ p : ℕ, p.Prime → (p:ℤ) ∣ M → ¬ (p:ℤ) ∣ z

def valid (M n : ℤ) (w : Stamp) :=
  0 < w.t.1 ∧ 2 ≤ w.j ∧ w.base ∣ M ∧
    ∃ h : ℤ, n + w.t.2 = (w.t.1:ℤ)*((w.j:ℤ)*V w.a h - C w.j) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ) ∣ M → ok p w.a h

structure State (m : ℕ) where
  n : ℤ
  M : ℤ
  c : Fin m → ℕ
  W : Finset Stamp

variable {m P : ℕ}

structure Good (P : ℕ) (s : State m) : Prop where
  pos : 0 < s.M
  small : ∀ p : ℕ, p.Prime → p ≤ P → (p:ℤ) ∣ s.M
  pc : ∀ i, 0 < s.c i
  dc : ∀ i, (2:ℤ)*s.c i ∣ s.M
  tc : ∀ i, ∃ z : ℤ, s.n + (i.val:ℤ) = (s.c i:ℤ)*z ∧ UnitAt s.M z
  vv : ∀ w ∈ s.W, valid s.M s.n w
  safe : Joint281.safe s.c s.W

def init (m P : ℕ) : State m := ⟨1,P.factorial,fun i => i.val+1,∅⟩

lemma init_good (h : 2*m ≤ P) : Good P (init m P) := by
  refine ⟨by simp [init,Nat.factorial_pos], fun p hp hle => ?_,
    fun _ => Nat.succ_pos _,fun i => ?_,fun i => ⟨1,?_,?_⟩,by simp [init],by simp [Joint281.safe,init]⟩
  · change (p:ℤ) ∣ (P.factorial:ℤ)
    exact_mod_cast Nat.dvd_factorial hp.pos hle
  · simp only [init]
    exact_mod_cast Nat.dvd_factorial (show 0 < 2*(i.val+1) by omega) (by omega : 2*(i.val+1) ≤ P)
  · simp [init,add_comm]
  · intro p hp _ h1
    exact (cast_prime hp).not_dvd_one h1

lemma dpos (a : ℕ) : 0 < D a := by unfold D; positivity

lemma base_pos {w : Stamp} {M n : ℤ} (hv : valid M n w) : 0 < w.base := by
  have h1 := hv.1
  have h2 := hv.2.1
  have hp := dpos w.a
  unfold Stamp.base
  positivity

lemma task_prop {s : State m} (gs : Good P s) (t : Job) (ht : t ∈ tasks s.c) :
    0 < t.1 ∧ (t.1:ℤ) ∣ s.M := by
  rcases (tasks_mem gs.pc t).mp ht with h|h|⟨i,_,hk,hd⟩
  · simp [h]
  · simp [h]
  exact ⟨by omega, (show (t.1:ℤ) ∣ 2*s.c i by exact_mod_cast hd).trans (gs.dc i)⟩

lemma ok_congr {a p : ℕ} {x y : ℤ} (hc : x ≡ y [ZMOD (p:ℤ)]) (hok : ok p a y) :
    ok p a x := by
  have hH := (hc.mul_left 1047808).sub_right 141969798
  exact ⟨fun h => hok.1 (((hc.mul_left 2).sub_right 255).dvd_iff.mp h),
    fun h => hok.2.1 (((hc.mul_left 2).sub_right 15).dvd_iff.mp h),
    fun h => hok.2.2.1 (((hc.mul_left 32).sub_right 243).dvd_iff.mp h),
    fun h => hok.2.2.2 ((((hH.mul_left 2).sub_right (2^(4*a+2))).add_right 1).dvd_iff.mp h)⟩

lemma unit_shift {M z a : ℤ} (hz : UnitAt M z) : UnitAt M (z+M*a) := by
  intro p hp hd hd'
  apply hz p hp hd
  simpa using dvd_sub hd' (dvd_mul_of_dvd_left hd a)

lemma vcongr {a p : ℕ} {x y : ℤ} (hc : x ≡ y [ZMOD (p:ℤ)]) :
    V a x ≡ V a y [ZMOD (p:ℤ)] := by
  rw [V_affine a x,V_affine a y]
  exact (hc.mul_left (D a)).add_left _

lemma eqJC {J : ℕ} (hp : J.Prime) (hj : 4093 < J) :
    C J = (J:ℤ)*(((J:ℤ)-1)/2) := by
  have h := hp.eq_two_or_odd
  have hd : (2:ℤ) ∣ (J:ℤ)-1 := by
    rcases h with h|h <;> omega
  exact Int.mul_ediv_assoc _ hd

lemma newD {s : State m} (gs : Good P s) (hP : 4093 ≤ P)
    {p a J : ℕ} (hp : p.Prime) (hJ : J.Prime) (hd : (p:ℤ) ∣ s.M * D a * J) :
    (p:ℤ) ∣ s.M ∨ p = J := by
  have hq := cast_prime hp
  rcases hq.dvd_or_dvd hd with h|h
  · left
    rcases hq.dvd_or_dvd h with h|h
    · exact h
    unfold D at h
    rcases hq.dvd_or_dvd h with h|h
    · exact (hq.dvd_of_dvd_pow h).trans (by exact_mod_cast gs.small 2 (by decide) (by omega))
    exact h.trans (by exact_mod_cast gs.small 4093 bprime hP)
  · right
    exact (Nat.prime_dvd_prime_iff_eq hp hJ).mp (by exact_mod_cast h)

def LocalStep : Prop := ∀ y : ℤ, ∀ N : ℕ, ∃ a < 14, ∀ B : ℕ,
  ∃ J : ℕ, J.Prime ∧ B < J ∧ N < J ∧ D a ∣ num y a J ∧
    ∀ p : ℕ, p.Prime → p ≤ N → ∀ h : ℤ,
      ((J:ℤ)*h ≡ num y a J / D a [ZMOD (p:ℤ)]) → ok p a h

variable {s : State m} {t : Job} {a J : ℕ}

lemma keep_targets (gs : Good P s) (hP : 4093 ≤ P) (pJ : J.Prime)
    (nb : ¬(J:ℤ) ∣ s.M) (n : ℤ) (hm : s.M^2 ∣ n-s.n)
    (hn : ∃ z, n+t.2=(J:ℤ)*z ∧ ¬ (J:ℤ) ∣ z)
    (hi : ∀ i : Fin m, (i.val:ℤ) ≠ t.2 → ¬(J:ℤ) ∣ (i.val:ℤ)-t.2)
    (i : Fin m) :
    ∃ z : ℤ, n + (i.val:ℤ) = (updated s.c t J i:ℤ)*z ∧ UnitAt (s.M*D a*J) z := by
  obtain ⟨x,hx,hux⟩ := gs.tc i
  have cd : (s.c i:ℤ) ∣ s.M := (dvd_mul_left _ _).trans (gs.dc i)
  obtain ⟨b,hb⟩ := cd
  obtain ⟨r,hr⟩ := hm
  let y := x + s.M*(b*r)
  have hy : n + (i.val:ℤ) = (s.c i:ℤ)*y := by
    unfold y
    linear_combination hr + hx + s.M * r * hb
  have huy : UnitAt s.M y := unit_shift hux
  obtain ⟨z,hz,hz'⟩ := hn
  unfold updated
  split
  next ie =>
    rw [ie] at hy
    have hJ : (J:ℤ) ∣ (s.c i:ℤ)*y := by rw [← hy,hz]; exact dvd_mul_right _ _
    have hnc : ¬ (J:ℤ) ∣ (s.c i:ℤ) := fun h => nb (h.trans ⟨b,hb⟩)
    obtain ⟨v,hv⟩ := ((cast_prime pJ).dvd_or_dvd hJ).resolve_left hnc
    refine ⟨v, ?_, ?_⟩
    · rw [ie,hy,hv,Nat.cast_mul,mul_assoc]
    intro p hp hd hdv
    rcases newD gs hP hp pJ hd with h|rfl
    · exact huy p hp h (by rw [hv]; exact dvd_mul_of_dvd_right hdv _)
    · have hze : z = (s.c i:ℤ)*v := by
        apply mul_left_cancel₀ (cast_prime pJ).ne_zero
        rw [← hz,hy,hv]
        ring
      exact hz' (by rw [hze]; exact dvd_mul_of_dvd_right hdv _)
  next ie =>
    refine ⟨y,hy,?_⟩
    intro p hp hd hdy
    rcases newD gs hP hp pJ hd with h|rfl
    · exact huy p hp h hdy
    · apply hi i ie
      rw [show (i.val:ℤ)-t.2 = (n+i.val)-(n+t.2) by ring,hy,hz]
      exact dvd_sub (dvd_mul_of_dvd_right hdy _) (dvd_mul_right _ _)

lemma keep_valid (gs : Good P s) (hP : 4093 ≤ P) (pJ : J.Prime)
    (n : ℤ) (hm : s.M^2 ∣ n-s.n) (hn : (J:ℤ) ∣ n+t.2)
    (ho : ∀ w ∈ s.W, ∀ z ∈ holes w.a, ¬ (J:ℤ) ∣ w.root z - t.2)
    (w : Stamp) (hw : w ∈ s.W) :
    valid (s.M * D a * J) n w := by
  obtain ⟨hp,hj,hd,x,hx,hux⟩ := gs.vv w hw
  obtain ⟨b,hb⟩ := hd
  obtain ⟨r,hr⟩ := hm
  let y := x + s.M*(b*r)
  have hy : n + w.t.2 = (w.t.1:ℤ)*((w.j:ℤ)*V w.a y - C w.j) := by
    rw [V_affine w.a y]
    rw [V_affine w.a x] at hx
    unfold Stamp.base at hb
    unfold y
    linear_combination hr + hx + s.M * r * hb
  refine ⟨hp,hj,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (show w.base ∣ s.M from ⟨b,hb⟩) _) _,y,hy,?_⟩
  intro p hp hd
  rcases newD gs hP hp pJ hd with h|rfl
  · apply ok_congr _ (hux p hp h)
    rw [Int.modEq_iff_dvd]
    exact h.trans ⟨-(b*r), by unfold y; ring⟩
  apply old_ok hy
  intro z hz hd
  exact ho w hw z hz (by simpa using dvd_sub hd hn)

lemma place (gs : Good P s) (hP : 4093 ≤ P) (pJ : J.Prime)
    (hj : 4093 < J) (hb : s.M.natAbs < J)
    (ht : t ∈ tasks s.c) (y : ℤ) (hy : s.n+t.2=(t.1:ℤ)*y)
    (hd : D a ∣ num y a J)
    (ho : ∀ p : ℕ, p.Prime → p ≤ s.M.natAbs → ∀ h : ℤ,
      ((J:ℤ)*h ≡ num y a J / D a [ZMOD (p:ℤ)]) → ok p a h) :
    ∃ n : ℤ, s.M^2 ∣ n-s.n ∧
      (∃ z, n+t.2=(J:ℤ)*z ∧ ¬ (J:ℤ) ∣ z) ∧ valid (s.M*D a*J) n ⟨t,a,J⟩ := by
  obtain ⟨hk,hkM⟩ := task_prop gs t ht
  have hJ := cast_prime pJ
  have nb := nodvd_abs gs.pos.ne' hb
  obtain ⟨r,hr⟩ := hkM
  have nmr : ¬ (J:ℤ) ∣ s.M*r := by
    intro h
    exact nb (by rw [hr]; exact dvd_mul_of_dvd_right ((hJ.dvd_or_dvd h).resolve_left nb) _)
  obtain ⟨b,hb'⟩ := hd
  obtain ⟨h0,hok,hv⟩ := ok_lift a J pJ hj
  obtain ⟨t0,u,he⟩ := choose_multiple pJ _ (b-J*h0) nmr
  let h := h0 + (J:ℤ)*u
  have heq : (J:ℤ)*h=b+s.M*r*t0 := by unfold h; linear_combination -he
  have ch : h ≡ h0 [ZMOD (J:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-u,by unfold h; ring⟩
  let n := s.n + s.M^2*(D a*t0)
  have eq : n+t.2=(t.1:ℤ)*((J:ℤ)*V a h-C J) := by
    change y + C J - J*V a 0 = D a*b at hb'
    unfold n
    rw [V_affine a h]
    linear_combination hy + (t.1:ℤ)*hb' - (t.1:ℤ)*D a*heq + s.M*D a*t0*hr
  refine ⟨n, ⟨D a*t0, by unfold n; ring⟩, ?_, hk,show 2 ≤ J by omega, ?_, h, eq, ?_⟩
  · refine ⟨(t.1:ℤ)*(V a h-((J:ℤ)-1)/2), ?_, ?_⟩
    · rw [eq,eqJC pJ hj]; ring
    intro hdiv
    exact hv (((vcongr (a:=a) ch).sub_right _).dvd_iff.mp
      ((hJ.dvd_or_dvd hdiv).resolve_left (fun h => nb (h.trans ⟨r,hr⟩))))
  · exact ⟨r,by simp only [Stamp.base]; rw [hr]; ring⟩
  intro p hp hpM
  rcases newD gs hP hp pJ hpM with hpM|rfl
  · have hle := Nat.le_of_dvd (show 0 < s.M.natAbs from Int.natAbs_pos.mpr gs.pos.ne')
      (show p ∣ s.M.natAbs by simpa using Int.natAbs_dvd_natAbs.mpr hpM)
    apply ho p hp hle h
    rw [hb',Int.mul_ediv_cancel_left _ (dpos a).ne',heq,Int.modEq_iff_dvd]
    exact hpM.trans ⟨-(r*t0), by ring⟩
  exact ok_congr ch hok

end Joint281

end

-- Joint281Batch
section

namespace Joint281
open Local281 Finset Filter

variable {m P : ℕ} {s u : State m}

lemma insert_new (L : LocalStep) (hP : 4093 ≤ P) (gs : Good P s) (t : Job)
    (ht : t ∈ tasks s.c) (hd : (t.1:ℤ) ∣ s.n+t.2) :
    ∃ u : State m, Good P u ∧ s.M ∣ u.n-s.n ∧
      ∃ a J, J.Prime ∧ (∀ j ≥ J, (m:ℤ) < C j) ∧ u.c = updated s.c t J ∧
        u.W = insert ⟨t,a,J⟩ s.W := by
  obtain ⟨y,hy⟩ := hd
  obtain ⟨a,_,ha⟩ := L y s.M.natAbs
  have hv : ∀ᶠ J : ℕ in atTop, ∀ i : Fin m,
      (i.val:ℤ) ≠ t.2 → ¬ (J:ℤ) ∣ (i.val:ℤ)-t.2 := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_gt_atTop ((i.val:ℤ)-t.2).natAbs] with j hj hi
    exact nodvd_abs (sub_ne_zero.mpr hi) hj
  have hw : ∀ᶠ J : ℕ in atTop, ∀ w ∈ s.W, ∀ z ∈ holes w.a,
      ¬ (J:ℤ) ∣ w.root z-t.2 := by
    simp only [eventually_all_finset]
    intro w hw z hz
    filter_upwards [eventually_gt_atTop (w.root z-t.2).natAbs] with j hj
    exact nodvd_abs (sub_ne_zero.mpr (gs.safe w hw t ht z hz)) hj
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((eventually_gt_atTop 4093).and ((eventually_high m).and (hv.and
      (hw.and (ev_safe gs.pc gs.safe t ht a)))))
  obtain ⟨J,pJ,hJB,hb,hd,ho⟩ := ha B
  obtain ⟨hj,hj',hv,hw,hsa⟩ := hB J hJB.le
  obtain ⟨n,hm,hn,hs⟩ := place gs hP pJ hj hb ht y hy hd ho
  let u : State m := ⟨n,s.M*D a*J,updated s.c t J,insert ⟨t,a,J⟩ s.W⟩
  refine ⟨u, ?_,(dvd_pow_self s.M (by decide : 2 ≠ 0)).trans hm,a,J,pJ,hj',rfl,rfl⟩
  have H : s.M ∣ s.M*D a*J := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hp := dpos a
  have hg := gs.pos
  have ht0 := pJ.pos
  refine ⟨show 0 < s.M*D a*J by positivity, fun p hp h => (gs.small p hp h).trans H,
    updated_pos gs.pc pJ t, ?_, keep_targets gs hP pJ (nodvd_abs gs.pos.ne' hb) n hm hn hv,
    ?_, hsa pJ⟩
  · intro i
    change (2:ℤ) * updated s.c t J i ∣ s.M*D a*J
    unfold updated
    split
    · rw [Nat.cast_mul,← mul_assoc]
      exact mul_dvd_mul_right (dvd_mul_of_dvd_left (gs.dc i) _) _
    exact (gs.dc i).trans H
  · intro w h
    rcases mem_insert.mp h with rfl|h
    · exact hs
    exact keep_valid gs hP pJ n hm (by obtain ⟨z,hz,_⟩ := hn; exact ⟨z,hz⟩) hw w h

def width {m : ℕ} (c : Fin m → ℕ) : ℕ := 2 + ∑ i, (2*c i).divisors.card

lemma tasks_bound (c : Fin m → ℕ) : (tasks c).card ≤ width c := by
  unfold tasks width
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ?_ (card_biUnion_le.trans ?_)
  · exact (card_insert_le _ _).trans (by simp)
  exact sum_le_sum fun i _ => card_image_le.trans (card_filter_le _ _)

lemma div_bound {d j : ℕ} (hp : j.Prime) :
    (d*j).divisors.card ≤ 2*d.divisors.card := by
  have hl : (d*j).divisors ⊆ d.divisors ∪ d.divisors.image (· * j) := by
    intro k hk
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hk
    have hn' := left_ne_zero_of_mul hn
    by_cases h : k ∣ d
    · exact mem_union_left _ (Nat.mem_divisors.mpr ⟨h,hn'⟩)
    obtain ⟨u,hu,rfl⟩ := new_divisor hp hd h
    exact mem_union_right _ (mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨hu,hn'⟩))
  rw [two_mul]
  exact (card_le_card hl).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

lemma width_bound (c : Fin m → ℕ) (t : Job) {J : ℕ} (hp : J.Prime) :
    width (updated c t J) ≤ 2*width c := by
  unfold width
  rw [mul_add, mul_sum]
  refine Nat.add_le_add (by decide) (sum_le_sum fun i _ => ?_)
  unfold updated
  split
  · rw [← mul_assoc]
    exact div_bound hp
  omega

def covered (s : State m) (t : Job) : Prop :=
  (t.1:ℤ) ∣ s.n+t.2 → ∃ w ∈ s.W, w.t = t

def large (m : ℕ) (t : Job) := (m:ℤ) < t.2

structure Ahead (s u : State m) : Prop where
  sub : tasks s.c ⊆ tasks u.c
  more : ∀ t ∈ tasks u.c, t ∉ tasks s.c → large m t
  keep : ∀ t ∈ tasks s.c, covered s t → covered u t

lemma Ahead.trans {v : State m} (h₁ : Ahead s u) (h₂ : Ahead u v) : Ahead s v := by
  refine ⟨fun _ h => h₂.sub (h₁.sub h),?_, fun t h f => h₂.keep t (h₁.sub h) (h₁.keep t h f)⟩
  intro t ht hn
  by_cases h : t ∈ tasks u.c
  · exact h₁.more t h hn
  exact h₂.more t ht h

lemma same (s : State m) : Ahead s s :=
  ⟨fun _ h => h,fun _ h hn => (hn h).elim, fun _ _ h => h⟩

lemma once (L : LocalStep) (hP : 4093 ≤ P) (gs : Good P s) (t : Job)
    (ht : t ∈ tasks s.c) :
    ∃ u : State m, Good P u ∧ Ahead s u ∧ covered u t ∧
      u.W.card ≤ s.W.card+1 ∧ width u.c ≤ 2*width s.c ∧
      (large m t → u.c = s.c) := by
  by_cases hd : (t.1:ℤ) ∣ s.n+t.2
  case neg => exact ⟨s,gs,same s,fun h => (hd h).elim,by omega,by omega,fun _ => rfl⟩
  obtain ⟨u,gu,hmu,a,J,hp,hJ,hc,hW⟩ := insert_new L hP gs t ht hd
  refine ⟨u,gu,?_,?_,?_,?_,?_⟩
  · refine ⟨by rw [hc]; exact tasks_mono gs.pc hp t,?_,?_⟩
    · intro t' ht' hn
      rw [hc] at ht'
      obtain ⟨i,hi,l,_,hl,_,he⟩ := new_tasks gs.pc hp t t' ht' hn
      have hh := hJ (l*J) (Nat.le_mul_of_pos_left J hl)
      unfold large
      omega
    intro t' ht' h hx
    have h₁ := (task_prop gs t' ht').2.trans hmu
    have h₂ : (t'.1:ℤ) ∣ s.n+t'.2 := by
      rw [show s.n+t'.2 = (u.n+t'.2) - (u.n-s.n) by ring]
      exact dvd_sub hx h₁
    obtain ⟨w,hw,he⟩ := h h₂
    exact ⟨w,by rw [hW]; exact mem_insert_of_mem hw,he⟩
  · exact fun _ => ⟨⟨t,a,J⟩,by rw [hW]; exact mem_insert_self _ _,rfl⟩
  · rw [hW]
    exact card_insert_le _ _
  · rw [hc]
    exact width_bound _ _ hp
  intro h
  unfold large at h
  rw [hc]
  funext i
  exact if_neg (by omega : (i.val:ℤ) ≠ t.2)

lemma batch (L : LocalStep) (hP : 4093 ≤ P) (gs : Good P s)
    (U : Finset Job) (hu : U ⊆ tasks s.c) :
    ∃ v : State m, Good P v ∧ Ahead s v ∧ (∀ t ∈ U, covered v t) ∧
      v.W.card ≤ s.W.card + U.card ∧ width v.c ≤ 2^U.card*width s.c ∧
      ((∀ t ∈ U, large m t) → v.c = s.c) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨s,gs,same s,by simp,by simp,by simp,fun _ => rfl⟩
  | @insert t U hn ih =>
    have hu' : U ⊆ tasks s.c := fun _ h => hu (mem_insert_of_mem h)
    obtain ⟨u,gu,hsu,hU,hw,hc,hl⟩ := ih hu'
    have ht := hsu.sub (hu (mem_insert_self t U))
    obtain ⟨v,gv,huv,hvt,hw',hc',hl'⟩ := once L hP gu t ht
    rw [card_insert_of_notMem hn]
    refine ⟨v,gv,hsu.trans huv,?_,by omega,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with h|h
      · exact h.symm ▸ hvt
      exact huv.keep x (hsu.sub (hu' h)) (hU x h)
    · rw [pow_succ',mul_assoc]
      omega
    intro h
    exact (hl' (h t (mem_insert_self _ _))).trans (hl fun x hx => h x (mem_insert_of_mem hx))

lemma finish (L : LocalStep) (m : ℕ) :
    ∃ P, ∃ v : State m, Good P v ∧ (∀ t ∈ tasks v.c, covered v t) ∧
      m + 4*v.W.card ≤ P := by
  let A := width (fun i : Fin m => i.val+1)
  let P := 4093 + 2*m + m + 4*(A + 2^A*A)
  let s := init m P
  have hP : 4093 ≤ P := by unfold P; omega
  have gs : Good P s := init_good (by unfold P; omega)
  obtain ⟨u,gu,hsu,hU,hw,hc,_⟩ := batch L hP gs (tasks s.c) (fun _ h => h)
  let B := tasks u.c \ tasks s.c
  obtain ⟨v,gv,huv,hB,hw',_,hl⟩ := batch L hP gu B sdiff_subset
  have he : v.c = u.c := hl (by
    intro t ht
    obtain ⟨h,hn⟩ := mem_sdiff.mp ht
    exact hsu.more t h hn)
  refine ⟨P,v,gv,?_,?_⟩
  · rw [he]
    intro t ht
    by_cases h : t ∈ tasks s.c
    · exact huv.keep t ht (hU t h)
    exact hB t (mem_sdiff.mpr ⟨ht,h⟩)
  have h₁ : (tasks s.c).card ≤ A := tasks_bound _
  have h₂ : B.card ≤ 2^A*A := by
    apply (card_le_card sdiff_subset).trans
    apply (tasks_bound _).trans
    exact hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) h₁))
  have h₃ : s.W.card = 0 := by simp [s,init]
  unfold P
  omega

end Joint281

end

-- Local281Generic
section

namespace Local281

open Finset

def F (y : ℤ) (a : ℕ) (j h : ℤ) : ℤ := 2*y+j*(j-1)-2*j*V a h

theorem F_poly (y : ℤ) (a : ℕ) (j h : ℤ) :
    F y a j h =
      2*y+j*(j-1)-j*2^(4*a+2)*(2*H h-2^(4*a+2)+1) := by
  unfold F V
  let q : ℤ := 2^(4*a+2)
  have he : 2 * (q*(q-1)/2) = q*(q-1) := Int.mul_ediv_cancel' (q.even_mul_pred_self.two_dvd)
  change 2*y+j*(j-1)-2*j*(q*H h-q*(q-1)/2) = 2*y+j*(j-1)-j*q*(2*H h-q+1)
  linear_combination j*he

theorem F_num (y : ℤ) (a J : ℕ) (h : ℤ) :
    F y a J h = 2 * (num y a J - D a * (J*h)) := by
  have he : 2 * ((J:ℤ)*(J-1)/2) = (J:ℤ)*(J-1) :=
    Int.mul_ediv_cancel' ((J:ℤ).even_mul_pred_self.two_dvd)
  unfold F num
  rw [V_affine a h]
  linear_combination -he

theorem generic_solution (p : ℕ) (hp : p.Prime) (ht : 9 < p) (hb : p ≠ 4093)
    (y : ℤ) (a : ℕ) :
    ∃ j h : ℤ, ¬ (p:ℤ) ∣ j ∧ ok p a h ∧ (p:ℤ) ∣ F y a j h := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by omega
  let f (z x : ZMod p) := 2*(y : ZMod p) + x*(x-1) - 2*x*((V a 0 : ZMod p) + (D a : ZMod p)*z)
  let roots (z : ZMod p) : Finset (ZMod p) := univ.filter fun x => f z x = 0
  have hcard (z : ZMod p) : (roots z).card ≤ 2 := by
    by_cases hex : ∃ u, f z u = 0
    · obtain ⟨u, hu⟩ := hex
      let w := 1 + 2*((V a 0 : ZMod p) + (D a : ZMod p)*z) - u
      have sub : roots z ⊆ ({u, w} : Finset (ZMod p)) := by
        intro x hx
        have hx' := (mem_filter.mp hx).2
        have he : (x-u)*(x-w) = 0 := by
          unfold w
          unfold f at hu hx'
          linear_combination hx' - hu
        simpa only [mem_insert, mem_singleton, sub_eq_zero] using mul_eq_zero.mp he
      exact (card_le_card sub).trans card_le_two
    have hz : roots z = ∅ := by
      ext t
      simp only [roots, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun h => hex ⟨_, h⟩
    simp [hz]
  let ex := (bad p a).biUnion roots
  have hx : ex.card ≤ 8 := calc
    _ ≤ ∑ z ∈ bad p a, (roots z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ bad p a, 2 := sum_le_sum fun z _ => hcard z
    _ ≤ 8 := by simp only [sum_const, smul_eq_mul]; have := bad_card p a; omega
  have hl : (insert 0 ex).card < (univ : Finset (ZMod p)).card := by
    rw [card_univ, ZMod.card]
    exact (card_insert_le _ _).trans_lt (by omega)
  obtain ⟨x, _, hn⟩ := exists_mem_notMem_of_card_lt_card hl
  rw [mem_insert, not_or] at hn
  let z := (2*(y : ZMod p) + x*(x-1) - 2*x*(V a 0 : ZMod p)) / (2*x*(D a : ZMod p))
  have hz : f z x = 0 := by
    have hu : 2*x*(D a : ZMod p) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (two_ne hp h2) hn.1) (D_ne h2 hb a)
    have hw := div_mul_cancel₀ (2*(y : ZMod p) + x*(x-1) - 2*x*(V a 0 : ZMod p)) hu
    unfold f z
    linear_combination -hw
  have hbad : z ∉ bad p a := by
    intro h
    exact hn.2 (mem_biUnion.mpr ⟨z,h,mem_filter.mpr ⟨mem_univ x,hz⟩⟩)
  refine ⟨x.val, z.val, ?_, ok_of_away h2 hb _ (by simpa using hbad), ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hn.1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, F, V_affine a (z.val : ℤ)]
  push_cast
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

end Local281

end

-- Residue281
section

/-! Closed congruence checks for the descent maps Tⱼ(x) = jx − j(j−1)/2.
Each certificate entry is one 16-bit word. Only the residue equalities
and inequalities are used in the mathematical statements. -/

namespace Residue281

private def scan (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ step i x => f i (x % 65536) && step (i + 1) (x / 65536))

private theorem of_scan {f : ℕ → ℕ → Bool} {d lo x : ℕ}
    (h : scan f d lo x = true) (i : ℕ) (hli : lo ≤ i) (hi : i < lo + d) :
    ∃ w, f i w = true := by
  induction d generalizing lo x with
  | zero => omega
  | succ d ih =>
    change (f lo (x % 65536) && scan f d (lo + 1) (x / 65536)) = true at h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases he : lo = i
    · exact ⟨_, he ▸ h₁⟩
    exact ih h₂ (by omega) (by omega)

private def chunks (f : ℕ → ℕ → Bool) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, i => scan f 256 i x && chunks f xs (i + 256)

private theorem of_chunks {f : ℕ → ℕ → Bool} {xs : List ℕ} {lo : ℕ}
    (h : chunks f xs lo = true) (i : ℕ) (hli : lo ≤ i) (hi : i < lo + 256 * xs.length) :
    ∃ w, f i w = true := by
  induction xs generalizing lo with
  | nil => simp at hi; omega
  | cons x xs ih =>
    change (scan f 256 lo x && chunks f xs (lo + 256)) = true at h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ |>.mp h
    rw [List.length_cons] at hi
    by_cases he : i < lo + 256
    · exact of_scan h₁ i hli he
    exact ih h₂ (by omega) (by omega)

private def table : List ℕ :=
  [0x38315a3284b043817f7073d01402232150d402302b705d406fc74ac02ce04e011451482131754960791057426e704ed0425177c0447026d135f113e00e92400034b154330fe2453346d016f030f10080496076f349217f6074802190529220013c504810468009605be72d011e40079228807c5060f26dd05a263ed01ac0053247c01182484012634dc2545027a039502fa43ef307e280400c40661123331f701fa10fe1107065c130426f1037a07322431358903cd1137144a0164352506ec066615e722e6163d04c9170b017a07a611a512e557b24021284902283700020203fa01f2065714b4125101d9360303f617ba03fe028d33b004bf51b115220636161c61e0077e53b211cd050d1246049d00fa057702bd0715066b586603f203ab23701624040210d6159627d9047a06bb0054026026f605913345410f00af141d313910f5142107c30526586517f3436c167310a20652118a05df2424071e161404d30760106502df6d4f03ee007a147911f6070c138f0406207e171a018f1512019912e80350068b26d3463323f702ea04fa030a113036f507530429020a0097145f067001ea3455136900d815bd21df142931f02847036317b90624244f1657128c235a162c03b8039e014d078f1396157116e106a812a903ea34d916fc22290ff70ff600550ff5040a24f90ff414e904b515ee0ff3064d1203037105b30ff2,
   0x5dc12490532202b342a12fe132412c130f08222255c50040513160d023d0266064006f5043407cb03d5520d12d307710125024b13b304a700d6172c0220101e058b2306019807aa0117243525b5034102c82685018e031910df131415b704b800e822d8304b302a3260224d164f00ad12d602e400502325007736f7548a16a7146804d641d02764068187c30793059f056e27af12bb137710bc16610705046f17fc06d7023605f7147502ff021114ab028006d05208101403af052f57a0220a05ff01be02a512d935af13d431d902d90252438a1508123e01c714b9572b1799223b07c9029f042187ac434c02ab151d177d12b806de13e3155a03a201a223f207290762075500c302ef121b05ef42e1122300f91635307d01e106a3078010100051225606c9014c648617fa01840346009521b915f610c90314276b3143263614cc173d1061108f164610a0029901b5061c0452057132f4264f060702b103d10158045d378a17bc16051446036c11b414940078171b063b148b117211be0629270c052c121307a805102748250e022f01d013f606af122b24be16fd04fd21c601334568166a07c706e5145b05b02354134b058e035e336441cb281717f81334069724ab331b05c903bc5247152d0052025923d100ae15cb117e318721f5239532e504ae12b213a8010927ce229f068600d705e7048f038c06c2048802933507,
   0x3f871471049942f9322d064a1808136d01160773215b21d1216d018303dd0218175207d1149904b106fe169d03c411d5609624d405623049047d06bd27ea166b143a146413ac035414b0154f03a6053b105b067723b315e8045903871402234825be043054261806025f05e423b8111e176703b3379231e0075741fd004d02d3022700d5014b00e713d80075157806ee524f069e06aa18050390536821324333044e01f915330157217e0764156c13480565041902f4059c504d05161262037e225e032d062107cf1804009302c2053802011281117712fb47a10332032832890588331116e32702157e153e04a06b76759405c601f103040795361c0645161d05d104641688163e110500ac138507ac036703d9147e00f814a201ab0286073f1236004e033717bf032310fc13e701d8013218021078115816be04760782056825522718105d1331273c109e161513fe1528402b067c23fb226f16fe1206218e0535016e30e206142641180124c905ad171c07cd062e00c2039915aa244602090076013f16d627a6110e0717158404e33029266215ef0734074a307c139a55fe033c04c21800031e31981183359104cc069226c6169206b617510500041d027327f7070e037501e9252d004f0108017912c7133e145705bb28300443378e056b17ff162d035912c4016303c004f010f3253e136607200244361212d0009436b1,
   0x11a8162e379a0719174026ee3f8c044a029806d214b506f711f40710269f06d9244e0251030e068816cb10890506023505c31170051c065e2555074106990663181c17c3181b140e00aa181a03b7136304aa1819040d058214a7076600c004c50659278d170e07d706cb0626009125d006b127d2357502cd066816bf016d607b0210039d285b0736144f061906e003c803e502f90722004a18146d0202b6169323f610f1007304cf05fc1675181300e67283274a337907b022b405d9065405f4042c013114320550054d179d029200d40707017826300553140a034f054a04bb074c6bf1066d036215d313b72511276d059907d5181016d70556013e130e041115da0547046b15235634019713cd037004e60604025811e70162302600f7133b06c416621164022e11d012840559018d236415cc1226004b1606054401bd440201c605aa163603e11216064f01e0180d83d9026c05ec05b814c3048b06e7461742892312078436f91513125707970519180c055c0309129b225515e12589049243a20672054107d371fc14061143027902bc0585180b007404840092063302de043f219c27f9457f00ab119e220901a102e9010712f804d9114a180a04f3244a3556113c072b25e80415055f179c3771028c068d1076108b004c01b4012407ae053e180926fd01cf00c1050316b332c04420471b1321323a42ff22e5060c32d5,
   0x44d830a010510285374b018c424b253a128a0768057c008f0694031823f1118131b807e1124f145c0226004617c60479074e176a2384256f227e428133bf01ce0700062b333603bb234d01611192174112311389148c01301390158531c8149522f801a013e006f001b316d8079b2529420a1561013d111c30c2154a04b407b40509063d286307df12a4036b132b13f3072d13d115ab53370345172f220814cd02e302fe04e901f816a91509068306b810a92374358002c715ff12ef31852605139700470200007146e042b9179f0272061100bf038b127600e5166c04a34263170003f916f2328e05b500a903fd035d038207dd05e1175403f524f804dc161e24db232a11bc031301f00182051f327103cc02d833af040116b4953100d311b202ee40d500f6134f05a7169e057f03f1257c23d03564366315f031d005960428009011c142d0200902654534142230ee141a158b33ee1359272b0394004843d304050208024307db0472541f137b045502a4155b01d711ad32aa1426146d377521dc141603ed043b26be012302aa17c415b8024a078607b2023c0106029e04f6034a231e1055027f277d54e827960379275f11c600721239270e01aa511403aa04602649153906a5142a040927c7271f110c36b3141246545055011541c9167f534007d9014a2493079901e8152e015602b0021f07590638004903e905ce0775,
   0x52822f114fa07f3006e0590078a02bb01e706f91162654f1318057615a52638110a07f1162f068f17c9171006e2357d064731e600a724d7036652d1039823bc231114bf374d07ef145804ec0630067906c610f804df020f30fa025701a9032c03bf12e6302007b8339623a803310043026b07ed03d413052592071204ad11d811230327104d14434544071b05b216f315cd02781371174230df04202651045c25ff05f9045107eb3381276f0336028b23c1168a14ff7745286d23de13601730022d02f344f95806435021db048e02d2037417c8321117a10322462e060164c0048707e90303050c05f110851279008e006f052537a82704079d111313a92158004415e200e43f95151905cb07090579114826462265146906e9049524ed033b05a41573257f07e7035806a004c800f5306022e434b5165101550122072402c10642157913f70149521a00be37a606bf03ae113a23c604801476167606ac0743031d10c3067e152944e6122900d207b604be07e571bf1637075b109835d1073805c001df010505d625a80467043700a8448d04f900450609016c059304464809025e36d527ee0114211501c503a105e904d203d02867339201bc1567144716c013bb0340319f07e330d1049c0788363717a0019611dd404501770070042433fd061e33ea0217130821b66c2815e91648461f0777222605222776131b43be16e5,
   0x284204ef319e176d249e345704cb152f171100d004c101c4036105e627cb02a346cc10ed036f140307a105c8065602a90463034e368401bb066a003f106a006c00bc05af047506f2131526f5060e32b442c2052e078c029d03dc120c480f255b0702137f05d3068a0570455f64ae07bc10a521fc02640418169506a71600073a10473106015402af06350745058d4749514012b6243802f801cd03c30195027e57d03f9e008c065122c1014801f7305e11a125b1200e016b066f01ff262754d7069b3547004015b9123425f904d53515146502cc02420297350f17cb00a604a6017605bd04b72739018b238e0121436a117a116e024903a501b226a926fa13ca161f03b2075d219910b424a2275a12b313ff1524127c023b019f27d6149a01ef052b006d104902b5178505a112e01617231700e327617612057300f422a4129053ff038624b927530207044222ba225c0041064c06b303d8030811d33f9b050f13b444fe072f07ba06230674106c038f0104429d01130250041c06d410d9016017ca14e1287b14f50750355e079f16e605de25ae0353372004fc109612b00291234106db277f336736c5021e25fc36b5638a043306cd046e037d023401d600d116aa26cd00bd212d008d23ec126b241e104b076a02e8061602dd4704160f004216d9274c37b007f71101464d012f0779013c07f510e410ce283e52c3018114dc,
   0x83963074034401d5359005ac149f2011014717a635f506fb166e271c146e03e8317a3678046a003b0393035c06ae020e040c00a4305c281401e6048a52d705db073116ce23fe107f1630268416c21568049110bf053705ba142f124a022c042b03a9008a0567243c00cf06c113ce15801146445c11215149110827d8006a25ba15c7150a051504830696131215e3125525f012fc11ba07c0075f117f02fd44810120529a078e176e003c1461365405f6234c0378015f267405fe04b003e400bb36a0309d1041114d0498178707a3116702e2041003b603120685025d06eb1608147b071410e2401c07521138053414330180028403c7063a46c21562435a056a01a803491349121c64523fa61732061b284444cb1068071d043e11c4122402c6058a062805ee12cb25b71586003d111116a0884d047c3fa514c902ed135d039c274006060112059e00f332e32264127f070b732031f412c202d733da006b010312d100e222ab5399168143c214a8013b121415c061f816b6503e03e026eb07be3301008b012e00a5633212bf168b4421239335440414053112d4076c04581652126e049f1437254711c9056d021606ba04ff003e126023f5138d01de264e04e2232f109423d43fa22241108112ff066012bc0225263524fb2778770613862694027112d7065b2812051206650726155c1293077b17a41394042f044d153a030d,
   0x33025de170454b103cf1477122f07c61448077f02dc05054003278a054f653c14d86169054c05520088032607a706f4168200370761033517a813f433be054906b5055522840241224033ba24da33c20754067b12f6011f024835fa254a22d503a043d4159323880644054630be0357055802901789118406200471275c05841007069101c315f207040321139f02ba2554355525e4023a05e32755164a033a11ed378707284637054375b6003823a2055b01fe01f601ba36e204543497372400ce0068112803ba227404c4024f36d0214002f20302210f31531364106407c400a3364f042703f803fc06d625c3013a254004a901cc045f0540221a079004ce151a055e03f4043a06cf04001160062d556b33271551011127c2274e031c012d02d1161817a72167003922fd15a606dd02060518061301ee033f04e523f000ba141f03f0008912630233141b040401021003123705d0142300f2053d05c504ba25c02224021d05610194076e258803cb0449239d059b30ae07a517450680152a341a17223fb3073c06c801b11427028a026a36b700e1063f0277128213f0006903ec0256767f003a2781036a54b50408246e02c0038a07c2148417d023e20747161015d510010587018a06a204f2053a019e015306e4016a3faf0502056434ae0317038113dd25bd16f50175789622b215ce1092106615dc171204d81322077d,
   0x66c04d153cf0595020d06533244011e13e5114b0625025c15e41642174701b0326906fd057e178b27c4329d0385078110ae1530120201932681006517d6378d271200a100b8038e274216e9047f0618041f01d4245905cd3166169736ed0033232801e5050817aa1288108e155d16310139441a31a523d812a2282f219662a910173110118907ca049b019d27cf11d1265e17710671073e24cb148002f741ea05c2064e101505fb06ed0189119f068c23340466037c06bc15c1012c14ec1459547003d3051e435404e814e705f302a2003402a827f6204603be136b4005272314f1376c0352519407a9011026fc281815a05561027001740169074913bc05d80603039710110445229b04b3158d00870066029c043643b856a300cd24a902ae15250152073347c643fc138a063214a402cb047822e906a9222d04db27a5030701010770003507c80581364a069d17a912f307163686107b32570676079217d4d19c0365b23d3701124d00f10649263d23f905eb36c002150146201414dd0224442d4678100d14c01178042304a223b100a223b6434416c3027d10f4070d0296284c026316cf01a704f5071f1159146a61de02b4059825d225d8003610d514fb00b9119a204427e700e017461062135a100b273b25db10bd22c7060b05b703731639171305a9017f006703ad015e518d131f051b01dd16ac128502e7032b15ba,
   0x1379230f017321d712ab1602115e131907350578455b34da02393342016806f635e53793024e201802bf238211b874c701dc22fc079600de32ec23970417074b4593002e22ef072111b310f2539d01a6109d0783276513e9012b2750150b3428132906d806d1034804eb0592332b339d028906a4015107d007ad3703157522db32fb14a932e71077125011c204de13b514ca271e006303db02fc352c17ac0524027613a30610204b0311002f01fd516b12ea0269157b143c07062666044101f5010f06df050b12a806ca00b7105c23f4046d15b414004325023231cd10de017e00850145156911e310d3128b02554605550536f801c200a014551683159a3486069802e106b0263a16d003c2068726bd2176057b003011a904ac020572c407ce021c0772254d015d05e0134344b1245d154c15d60100041b01b91772036e16a2125b04323127168d34b416f70360415601ed01cb147302ec3058250c35a097ca146610bb072a0064575927e923920662065d230905b400cc251a322a063700f00031378f06e6605d02c524d6034d06c3173504c703b104f81724229303d7066702d603a40658048d0521330507ab17d711cc116514401510638c347c1309240b075610e9079411f504863071148907cc05a6170515c813fc0763030c045b2505028324a5225a0494265304bd35320032204814c5226b00860450022b158700df,
   0x15c2216317de56b614ae026f1410040b1558148e1056359d361804ee10d130f5033902e6129107d807b10060072c167a16c5047b00ca06ff131612b43710032002b323c403e72235057256bf2109014463d202db351a31020029049e109b067d342f015c009e315b0295333404ca16d100dd2615111d23772719482606ef0785439d13ae17dd148504c0116a160a01e41774043d027c0389010e55b3123d10e701d3233f53b105f8040f255a079807d6033e064101af002a36ab008313ed146f052a12b144450301115727de0369352006000262229a03802222031b475e2835058f045702f1069324d203e33280244c243b24e8105800610392151b05f016f845b1108a03a8019246cf0774122230cb02b916b94640002b04d41434175d05b1220e24b405751380258100ff022315361408146206b7050e0758112d350207d4110402143085019c028f12e407af1698047400b611de044c35d021a303c603b504620413266e2151035b05ca04b6204e4599034302d013da002c06081552128e11f0122a076521be04a517db62440188042e139c00ef04fb152b061d068277cb12121706127a0527031622bf009f074003df52b6341d15410377024017150247173622620062281c011d0718008405a305d505e800cb07d214383297002d3099178d062a177330396c9d21b162333662070f1404013805bf10ac13c0039b063c,
   0x59d0589019b1323045326f925b940fd06cc1280063406f817e224bf4011175f0569264d40e3060d214f201d35d5045e334f205730a903510254126114a5216204d7126f05e517b1146b071a071100230514163b33b907e0153114ed227a06e103ce230831b4144900b40231105201db1099010d0187654a0673053327a9247d23f812cc12c603ac043910710426036405c710b714e300c9005e33ec008111630024544a02f621f801fc26a800dc10c4064b078705d215d0075a06c525b607de2862379f3436056c12d201f414c1074202829772044811f813a705ae1294021b1187165526fe03fb14f7072303f703720708201c0025123501a5077614de068e03ff10f007370204250817e007b312bd161a03f30172039f0622336e0489009d17b000fe0490030613540530079a07dc15261516205430d90767040306e81775310e01671420046903b9002616de223e04af0678025b12d803ef1088134a05bc005f142413de01c1058c220301ec213b262627251707048202a7013716eb056f02a12567011c17df34ca074d113b049702ca12050407032f0646022a032a467106150027306e07da04fe008200ee61ec33d101ca236c035602ad051101b803eb4285033412b706be015005dd144d03ca029b127d03251073017d119800b505a0069f062f020c115016672052052d15ae04e1173711d915a1012a06ab0028042a,
   0x73905040261001b041e106d40ac23962660450a01c907f20542900a31f110c2028e10844649017103b02121104c127206b92344059a07f0047713bd055d04a1075c01b7079e7200001c267b005b010c03a307011792036d06f126ad173907ee134740c11283160b11c5016616fa053f27d5044415bc3459063923d2031005da111b035f27fe007f21391493001d07ec478555d7168502fb009b056025e9043502be1760148a308205ab139912000586164405fd124b26e005f5370701e3268b16331310459407ea0627254924a8061a2673001e017c053c05b9270f0222074f286c25bf104e137d034c00db07b7078901d20778076900b3051700c8072e125611ca0136065f07e8168f0563118c005c021303d2115c06640384001f00fd014f038d06a6065a0246252e1225060517e4023f21e1313b02e004c3042222fb05ed31db011b2401106f0689239101ae07e6053903bd028816af04cd066912401215148126f4002004e413652217179117b2157c13e202eb0655174b55e3156a024d069a10e531ea234a286811e60566047000802623116f04a8133d0129023807e4015b17e310501297277e0275453c42720021037b079c47cd030b10860143316414b336b4317700ed06d3039605014417066e005d160302680191009c053604f104b906da06b2332f13f502d536f117762767245402c407e207b5065015820022,
   0xeb06e30416150221d4177910d8001225a30058251206fa00b1009915d121bb02a617b6236016fb1100033d010b061f0440174d02a02066228107510580001311ee2799250b251930e5050702e51109320d16e002ac04d02733147d11dc3376202216a505b604bc24602279206510e30014067f23c8014e007d059706a1051d256d048c2800155905a823760135163c029a02da025a26986458031a10cd021a17ea57f8001501fb035a062c019001da07130485049316ed076b0300039a21c803761147019a06ad05e2335330c8005902b2071c043103da01f3001607a006c0015a0342271b43a13763133a07bb04e73317077a0203041a02f0325506ea15a240ee011a0612150717e9161b2560063e15af001725d1111200fc13d7045a17091139026e2301114e176100da014213ab070a078b029415e6526b30060229012816d337bb047e257a049a15c30018044f45a606951778270a009a264a0186118000c71168303225cb14561191058324eb129d0315054e136c055104da03c1007e10a6054b16bb00b2001901eb005a0554287a027b02b80725206004b295b9545213e6054801a4224f287805cf368a162b164d051a04f4055721f724363383579c45b2020b0684001a05c402cf034711bb2527126405452824347101c0046517e7219200ec03d607f807b914cb115507f6055a146713200744426a144111b107f4,
   0x37105b30ff2131a069c172a010a043c0001057a0617156b01341660142d000200ea015907a416c807c10456144e000303c900c504a402d42680028706f311790004160c2652018522fa07270523133701bf01a3000516ee116d17f013ee0473542902c3067547f815a9000603e62678211e007b3402070301c805a5354e14df040e0007076d106704ea10ec2802022102450461111927c140ec33600008014100561431050a05fa023e206f00b002f5153d05cc044b0274000930c7119b063116bc177a011904dd454201b606b4173b064805942257000a41dc024c05f20098021223b9012713582716202401e225a60602159c148f000b341c077c02671645035540bd073b140931da108007bf14da030505c117ee00fb000c03e2206c057d87620237151707465078042d41ff032e15b6041206d523be14fd0170000d032913c101d105d7206b143554012690373f0333067a17b70690005712280520240506ce000e168627b610a406dc00d9155f3485206a007c13442233038807a2078d032412a3234f02531719000f254c331222b605ea016510c057f9303004f73573160436b603381589278003a7211f13a41762232c001004ab4362060a146313b614050281353403c500c60391037f2606075e017b07300643121036fe258d236b001110b335f901ad03de03b4046c06c7036802c9031f263c07bd04c641980230]

private def big (y w : ℕ) : Bool :=
  let a := w / 4096
  let j := w % 4096
  let q := 2^(4*a+2)
  let c := q*(q-1)
  decide (a < 14) && decide (0 < j) && decide (j < 4093) &&
    decide (c % 4093 ≠ 0) &&
    decide ((2*y + j*(j-1) + j*c) % 4093 = 0) &&
    decide ((2*j-1+c) % 4093 ≠ 0)

theorem large_residue (y : ℕ) (hy : y < 4093) :
    ∃ a < 14, ∃ j : ℕ, 0 < j ∧ j < 4093 ∧
      let q : ℕ := 2^(4*a+2)
      let c := q*(q-1)
      c % 4093 ≠ 0 ∧ (2*y + j*(j-1) + j*c) % 4093 = 0 ∧
        (2*j-1+c) % 4093 ≠ 0 := by
  have h : chunks big table 0 = true := by decide +kernel
  obtain ⟨w, hw⟩ := of_chunks h y (Nat.zero_le _) (show y < 4096 by omega)
  simp only [big, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact ⟨w / 4096, hw.1.1.1.1.1, w % 4096, hw.1.1.1.1.2,
    hw.1.1.1.2, hw.1.1.2, hw.1.2, hw.2⟩

private def smallWords (p : ℕ) : ℕ :=
  if p = 3 then 0x11000a00120011000a00120011000a00120011000a00120011000a00120011000a00120011000a00120011000a00120011000a00120011000a00120011000a00120011000a00120011000a00120011000a0012
  else if p = 5 then 0xb0019000a001c001a000b0019000a001c001a000b0019000a001c001a000b0019000a001c001a000b0019000a001c001a000b0019000a001c001a000b0019000a001c001a000b0019000a001c001a000b0019000a001c001a000b0019000a001c001a000b0019000a001c001a000b0019000a001c001a000b0019000a001c001a000b0019000a001c001a
  else 0x34003500060036000d000a000b003500160034000300150033003600150033001400060032003600340034003500060036000d000a000b003500160034000300150033003600150033001400060032003600340034003500060036000d000a000b003500160034000300150033003600150033001400060032003600340034003500060036000d000a000b003500160034000300150033003600150033001400060032003600340034003500060036000d000a000b0035001600340003001500330036

private def small (p i w : ℕ) : Bool :=
  let a := i / p
  let y := i % p
  let h := w / 8
  let j := w % 8
  let q : ℕ := 2^(4*a+2)
  let z := 2*1047808*h+1
  let d := 2*141969798+q
  decide (h < p) && decide (0 < j) && decide (j < p) &&
    decide (2*h % p ≠ 255 % p) && decide (2*h % p ≠ 15 % p) &&
    decide (32*h % p ≠ 243 % p) && decide (z % p ≠ d % p) &&
    decide ((2*y + j*(j-1) + j*q*d) % p = (j*q*z) % p)

theorem small_residue (p a y : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (ha : a < 14) (hy : y < p) :
    ∃ h < p, ∃ j : ℕ, 0 < j ∧ j < p ∧
      let q : ℕ := 2^(4*a+2)
      let z := 2*1047808*h+1
      let d := 2*141969798+q
      2*h % p ≠ 255 % p ∧ 2*h % p ≠ 15 % p ∧ 32*h % p ≠ 243 % p ∧
        z % p ≠ d % p ∧ (2*y + j*(j-1) + j*q*d) % p = (j*q*z) % p := by
  have ht : scan (small p) (14*p) 0 (smallWords p) = true := by
    rcases hp with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨w, hw⟩ := of_scan ht (a*p+y) (Nat.zero_le _)
    (by rcases hp with rfl | rfl | rfl <;> omega)
  have hd : (a*p+y)/p = a := by rcases hp with rfl | rfl | rfl <;> omega
  have hm : (a*p+y)%p = y := by rcases hp with rfl | rfl | rfl <;> omega
  simp only [small, hd, hm, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact ⟨w / 8, hw.1.1.1.1.1.1.1, w % 8, hw.1.1.1.1.1.1.2,
    hw.1.1.1.1.1.2, hw.1.1.1.1.2, hw.1.1.1.2, hw.1.1.2, hw.1.2, hw.2⟩

end Residue281

end

-- Local281Special
section

namespace Local281

theorem small_solution (p : ℕ) (hp : p.Prime) (hs : p = 3 ∨ p = 5 ∨ p = 7)
    (y : ℤ) (a : ℕ) (ha : a < 14) :
    ∃ j h : ℤ, ¬ (p:ℤ) ∣ j ∧ ok p a h ∧ (p:ℤ) ∣ F y a j h := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h, _, j, hj, hjp, h₁, h₂, h₃, h₄, he⟩ :=
    Residue281.small_residue p a (y : ZMod p).val hs ha (ZMod.val_lt _)
  simp only [ne_eq, ← ZMod.natCast_eq_natCast_iff'] at h₁ h₂ h₃ h₄ he
  push_cast [Nat.cast_sub hj] at h₁ h₂ h₃ h₄ he
  rw [ZMod.natCast_zmod_val] at he
  refine ⟨j,h,?_,?_,?_⟩
  · exact_mod_cast Nat.not_dvd_of_pos_of_lt hj hjp
  · unfold ok H
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    refine ⟨fun heq => h₁ (sub_eq_zero.mp heq), fun heq => h₂ (sub_eq_zero.mp heq),
      fun heq => h₃ (sub_eq_zero.mp heq), ?_⟩
    intro hzero
    apply h₄
    linear_combination hzero
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, F_poly, H]
  push_cast
  linear_combination he

theorem large_seed (y : ℤ) :
    ∃ a < 14, ∃ j : ℤ, ¬ (4093:ℤ) ∣ j ∧ ok 4093 a 0 ∧
      (4093:ℤ) ∣ F y a j 0 ∧ ¬ (4093:ℤ) ∣ 2*j-1-2*V a 0 := by
  let : Fact (Nat.Prime 4093) := ⟨bprime⟩
  obtain ⟨a, ha, j, hj, hjp, hc, he, hd⟩ :=
    Residue281.large_residue (y : ZMod 4093).val (ZMod.val_lt _)
  have hq : 0 < (2:ℕ)^(4*a+2) := by positivity
  have hj' : 1 ≤ 2*j := by omega
  simp only [ne_eq, ← Nat.dvd_iff_mod_eq_zero] at hc he hd
  have he' := Int.natCast_dvd_natCast.mpr he
  have hd' := mt Int.natCast_dvd_natCast.mp hd
  push_cast [Nat.cast_sub hj, Nat.cast_sub hq, Nat.cast_sub hj'] at he' hd'
  refine ⟨a,ha,j,?_,?_,?_,?_⟩
  · exact_mod_cast Nat.not_dvd_of_pos_of_lt hj hjp
  · unfold ok
    refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
    intro hh
    have h₀ : (4093 : ℤ) ∣ H 0 := by decide +kernel
    have h₁ : (4093 : ℤ) ∣ 2^(4*a+2)-1 := by
      convert! (dvd_mul_of_dvd_right h₀ (2:ℤ)).sub hh using 1
      ring
    have hu : 4093 ∣ (2:ℕ)^(4*a+2)-1 := by
      apply Int.natCast_dvd_natCast.mp
      push_cast [Nat.cast_sub hq]
      exact h₁
    exact hc (dvd_mul_of_dvd_right hu _)
  · have hv : (4093:ℤ) ∣ 2*(y : ZMod 4093).val+(j:ℤ)*(j-1)+j*(2^(4*a+2)*(2^(4*a+2)-1)) := by
      exact he'
    have hyr : (4093:ℤ) ∣ y - ((y : ZMod 4093).val : ℤ) := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4093).mp
      simp
    have h₀ : (4093 : ℤ) ∣ H 0 := by decide +kernel
    rw [F_poly]
    convert! (hv.add (dvd_mul_of_dvd_right hyr (2:ℤ))).sub
      (dvd_mul_of_dvd_right h₀ (2*(j:ℤ)*2^(4*a+2))) using 1
    ring
  · intro hdiv
    have h₀ : (4093 : ℤ) ∣ H 0 := by decide +kernel
    have hv : (4093:ℤ) ∣ 2*(j:ℤ)-1+2^(4*a+2)*(2^(4*a+2)-1) := by
      have ht := Int.mul_ediv_cancel' (Int.even_mul_pred_self ((2:ℤ)^(4*a+2))).two_dvd
      convert! hdiv.add (dvd_mul_of_dvd_right h₀ (2*2^(4*a+2))) using 1
      unfold V
      linear_combination -ht
    exact hd' hv

end Local281

end

-- Local281Lift
section

namespace Local281

theorem F_mod {m i j : ℤ} (y : ℤ) (a : ℕ) (h : ℤ) (hij : i ≡ j [ZMOD m]) :
    F y a i h ≡ F y a j h [ZMOD m] :=
  (Int.ModEq.refl (2*y) |>.add (hij.mul (hij.sub (Int.ModEq.refl 1)))).sub
    ((hij.mul_left 2).mul_right _)

theorem raise_power {p : ℕ} (hp : p.Prime) (y : ℤ) (a : ℕ) (j h : ℤ)
    (hf : (p:ℤ) ∣ F y a j h) (hd : ¬ (p:ℤ) ∣ 2*j-1-2*V a h) (e : ℕ) :
    ∃ k : ℤ, k ≡ j [ZMOD p] ∧ (p:ℤ)^(e+1) ∣ F y a k h := by
  let : Fact p.Prime := ⟨hp⟩
  induction e with
  | zero => exact ⟨j,.rfl,by simpa using hf⟩
  | succ e ih =>
    obtain ⟨k,hk, u,hu⟩ := ih
    have hkd : (((2*k-1-2*V a h):ℤ) : ZMod p) ≠ 0 := by
      have he : 2*k-1-2*V a h ≡ 2*j-1-2*V a h [ZMOD p] :=
        ((hk.mul_left 2).sub (Int.ModEq.refl 1)).sub (Int.ModEq.refl _)
      rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr he, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hd
    let Dk := 2*k-1-2*V a h
    let w := -(u : ZMod p) / (Dk : ZMod p)
    let t : ℤ := w.val
    have ht : (p : ℤ) ∣ u+t*Dk := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul]
      have hw : (t : ZMod p) = w := by simp [t]
      rw [hw, show w = -(u : ZMod p) / (Dk : ZMod p) from rfl, div_mul_cancel₀ _ hkd, add_neg_cancel]
    let M := (p:ℤ)^(e+1)
    have hM : (p:ℤ) ∣ M := dvd_pow_self _ (by omega : e+1 ≠ 0)
    refine ⟨k+M*t, ?_, ?_⟩
    · refine Int.ModEq.trans ?_ hk
      rw [Int.modEq_iff_dvd]
      convert! (dvd_mul_of_dvd_left hM t).neg_right using 1
      ring
    have heq : F y a (k+M*t) h = M * (u+t*Dk+M*t^2) := by
      unfold F at hu ⊢
      change _ = M*u at hu
      unfold Dk
      linear_combination hu
    rw [heq, pow_succ]
    exact mul_dvd_mul_left _ (ht.add (dvd_mul_of_dvd_left hM _))

def level (a p : ℕ) : ℕ := if p = 2 then 4*a+12 else if p = 4093 then 2 else 1

theorem level_pos (a p : ℕ) : 0 < level a p := by
  unfold level
  split_ifs <;> omega

theorem ok_two (a : ℕ) (h : ℤ) : ok 2 a h := by
  have hq : (2 : ℤ) ∣ 2^(4*a+2) := dvd_pow_self _ (by omega)
  unfold ok
  norm_num
  omega

theorem two_solution (y : ℤ) (a : ℕ) :
    ∃ j h : ℤ, ¬ ((2:ℕ):ℤ) ∣ j ∧ ok 2 a h ∧ ((2:ℕ):ℤ)^(level a 2) ∣ F y a j h := by
  have hf : ((2:ℕ):ℤ) ∣ F y a 1 0 := by
    unfold F
    norm_num
    omega
  have hd : ¬ ((2:ℕ):ℤ) ∣ 2*(1:ℤ)-1-2*V a 0 := by norm_num
  obtain ⟨k,hk,hk'⟩ := raise_power Nat.prime_two y a 1 0 hf hd (4*a+11)
  refine ⟨k,0,?_,ok_two _ _,?_⟩
  · intro hh
    have hv := hk.symm.trans (Int.modEq_zero_iff_dvd.mpr hh)
    norm_num [Int.ModEq] at hv
  · simpa [level] using hk'

end Local281

end

-- Local281Div
section

namespace Local281

theorem D_pos (a : ℕ) : 0 < D a := by
  unfold D
  positivity

theorem D_dvd {J a : ℕ} {y h k : ℤ}
    (ht : ((2:ℕ):ℤ)^(level a 2) ∣ F y a J h)
    (hb : ((4093:ℕ):ℤ)^(level a 4093) ∣ F y a J k) :
    D a ∣ num y a J := by
  let e := 8 + (4*a+2)
  have hco : IsCoprime (2:ℤ) 4093 := ⟨-2046,1, by norm_num⟩
  apply (show IsCoprime ((2:ℤ)^e) 4093 from hco.pow_left).mul_dvd
  · have ht' : (2:ℤ) * 2^e ∣ F y a J h := by
      rw [← pow_succ']
      have hlt : e+1 ≤ level a 2 := by simp [level, e]; omega
      exact (pow_dvd_pow (2:ℤ) hlt).trans ht
    rw [F_num, mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)] at ht'
    exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_right (2^e) 4093) ((J:ℤ)*h))).mp ht'
  · have hbp : (4093:ℤ) ∣ F y a J k :=
      (dvd_pow_self _ (level_pos a 4093).ne').trans hb
    rw [F_num] at hbp
    have hq := hco.symm.dvd_of_dvd_mul_left hbp
    exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_left 4093 ((2:ℤ)^e)) ((J:ℤ)*k))).mp hq

theorem ok_congr {p a : ℕ} {h k : ℤ} (hh : ok p a h) (he : k ≡ h [ZMOD p]) :
    ok p a k := by
  unfold ok H at *
  rw [← ZMod.intCast_eq_intCast_iff] at he
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hh ⊢
  push_cast at hh ⊢
  rwa [he]

private theorem cancel_level {p a : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (z : ℤ) (hd : (p:ℤ)^(level a p) ∣ 2*(D a*z)) :
    (p:ℤ) ∣ z := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo := two_ne hp h2
  by_cases hb : p = 4093
  · subst p
    let e := 8+(4*a+2)
    have he : ((4093:ℕ):ℤ) ∣ 2*((2:ℤ)^e*z) := by
      apply (mul_dvd_mul_iff_left (show ((4093:ℕ):ℤ) ≠ 0 by norm_num)).mp
      have hr : ((4093:ℕ):ℤ)*((4093:ℕ):ℤ) = ((4093:ℕ):ℤ)^level a 4093 := by
        simp [level, sq]
      rw [hr]
      convert! hd using 1
      unfold D e
      ring
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at he ⊢
    push_cast at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left htwo)).resolve_left
      (pow_ne_zero _ htwo)
  have he : (p:ℤ) ∣ 2*(D a*z) := (dvd_pow_self _ (level_pos a p).ne').trans hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at he ⊢
  push_cast at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left htwo)).resolve_left (D_ne h2 hb a)

theorem local_ok {p a J : ℕ} {y h k : ℤ} (hp : p.Prime) (hJ : J.Prime) (hGt : p < J)
    (hok : ok p a h) (hdiv : D a ∣ num y a J) (hf : (p:ℤ)^(level a p) ∣ F y a J h)
    (hk : (J:ℤ)*k ≡ num y a J / D a [ZMOD p]) : ok p a k := by
  by_cases h2 : p = 2
  · subst p
    exact ok_two _ _
  let u := num y a J / D a
  have he : (p:ℤ) ∣ u - (J:ℤ)*h := by
    apply cancel_level (a := a) hp h2
    rw [F_num] at hf
    rwa [mul_sub, show D a * u = num y a J from Int.mul_ediv_cancel' hdiv]
  have heq : (p:ℤ) ∣ (J:ℤ)*(k-h) := by
    rw [mul_sub]
    exact Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr he).trans hk.symm)
  apply ok_congr hok
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  apply ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp heq).resolve_left
  have hne : ¬ p ∣ J := fun hh => hGt.ne ((Nat.prime_dvd_prime_iff_eq hp hJ).mp hh)
  exact_mod_cast hne

end Local281

end

-- Local281AP
section

namespace Local281

open Finset

theorem AP (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (e : ℕ → ℕ)
    (he : ∀ p, 0 < e p) (c : ℕ → ℤ) (hc : ∀ p ∈ s, ¬ (p:ℤ) ∣ c p) (B : ℕ) :
    ∃ J : ℕ, J.Prime ∧ B < J ∧ ∀ p ∈ s, (J:ℤ) ≡ c p [ZMOD (p:ℤ)^e p] := by
  let m (p : ℕ) := p ^ e p
  let u (p : ℕ) := (c p : ZMod (m p)).val
  have hn (p : ℕ) (h : p ∈ s) : m p ≠ 0 := pow_ne_zero _ (hs p h).ne_zero
  obtain ⟨r,hr⟩ := Nat.chineseRemainderOfFinset u m s hn (by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne).pow _ _)
  have hw (p : ℕ) (h : p ∈ s) : (r:ℤ) ≡ c p [ZMOD m p] := by
    let : NeZero (m p) := ⟨hn p h⟩
    apply (Int.natCast_modEq_iff.mpr (hr p h)).trans
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
    exact ZMod.natCast_zmod_val _
  have hk : r.Coprime (∏ p ∈ s, m p) := by
    refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_comm, (hs p hp).coprime_iff_not_dvd]
    intro hd
    have hdz : (p:ℤ) ∣ r := by exact_mod_cast hd
    have hdiv : (p:ℤ) ∣ m p := by
      exact_mod_cast (dvd_pow_self p (he p).ne')
    have hx := (hw p hp).of_dvd hdiv
    exact hc p hp (Int.modEq_zero_iff_dvd.mp (hx.symm.trans (Int.modEq_zero_iff_dvd.mpr hdz)))
  obtain ⟨J,hJ,pr,heq⟩ := Nat.forall_exists_prime_gt_and_modEq B (prod_ne_zero_iff.mpr hn) hk
  refine ⟨J,pr,hJ,fun p hp => ?_⟩
  have h : J ≡ r [MOD m p] := heq.of_dvd (dvd_prod_of_mem m hp)
  have ht := (Int.natCast_modEq_iff.mpr h).trans (hw p hp)
  simpa only [m, Nat.cast_pow] using ht

end Local281

end

-- Local281
section

namespace Local281

open Finset

theorem joint_residues (y : ℤ) :
    ∃ a < 14, ∀ p : ℕ, p.Prime →
    ∃ j h : ℤ, ¬ (p:ℤ) ∣ j ∧ ok p a h ∧ (p:ℤ)^(level a p) ∣ F y a j h := by
  obtain ⟨a,ha,j,hj,hok,hf,hd⟩ := large_seed y
  refine ⟨a,ha,fun p hp => ?_⟩
  by_cases h2 : p = 2
  · subst p
    exact two_solution y a
  by_cases hb : p = 4093
  · subst p
    obtain ⟨k,hk,hk'⟩ := raise_power bprime y a j 0 hf hd 1
    refine ⟨k,0,?_,hok,by simpa [level] using hk'⟩
    intro hh
    exact hj (Int.modEq_zero_iff_dvd.mp (hk.symm.trans (Int.modEq_zero_iff_dvd.mpr hh)))
  simp only [level, if_neg h2, if_neg hb, pow_one]
  by_cases ht : 9 < p
  · exact generic_solution p hp ht hb y a
  have hs : p = 3 ∨ p = 5 ∨ p = 7 := by
    have h9 : p ≤ 9 := by omega
    interval_cases p <;> norm_num at *
  exact small_solution p hp hs y a ha

theorem localCRT (y : ℤ) (N : ℕ) :
    ∃ a < 14, ∀ B : ℕ, ∃ J : ℕ, J.Prime ∧ B < J ∧ N < J ∧ D a ∣ num y a J ∧
      ∀ p : ℕ, p.Prime → p ≤ N → ∀ h : ℤ,
        ((J:ℤ)*h ≡ num y a J / D a [ZMOD (p:ℤ)]) → ok p a h := by
  obtain ⟨a,ha,hs⟩ := joint_residues y
  choose! j h hj hh hf using hs
  refine ⟨a,ha,fun B => ?_⟩
  let s := (range (max N 4093 + 1)).filter Nat.Prime
  have hmem (p : ℕ) (hp : p.Prime) (hle : p ≤ max N 4093) : p ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  obtain ⟨J,pr,gt,he⟩ := AP s (fun _ hm => (mem_filter.mp hm).2)
    (level a) (level_pos a) j (fun _ hm => hj _ (mem_filter.mp hm).2) (max B N)
  have hJ (p : ℕ) (hp : p.Prime) (hle : p ≤ max N 4093) :
      (p:ℤ)^(level a p) ∣ F y a J (h p) :=
    Int.modEq_zero_iff_dvd.mp ((F_mod y a (h p) (he _ (hmem _ hp hle))).trans
      (Int.modEq_zero_iff_dvd.mpr (hf p hp)))
  have hdiv := D_dvd (hJ 2 Nat.prime_two (by omega)) (hJ 4093 bprime (by omega))
  refine ⟨J,pr,by omega,by omega,hdiv,fun p hp hle _ hk => ?_⟩
  exact local_ok hp pr (by omega) (hh p hp) hdiv (hJ p hp (by omega)) hk

end Local281

end

-- Joint281
section

namespace Joint281
open Local281 Finset

def suited (M : ℤ) (f : ℤ × ℤ) := 0 < f.1 ∧ f.1 ∣ M ∧ UnitAt M f.2

def cluster (a : ℕ) (h : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(2*h.1, 2*h.2-255),(2*h.1,2*h.2-15),(32*h.1,32*h.2-243),
    (2095616*h.1,2*H h.2-2^(4*a+2)+1)}

lemma cluster_bound (a : ℕ) (h : ℤ × ℤ) : (cluster a h).card ≤ 4 := by
  unfold cluster
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  simp

lemma cluster_ok {M : ℤ} {a : ℕ} {h : ℤ × ℤ}
    (he : 0 < h.1) (hd : D a * h.1 ∣ M)
    (hok : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ M → ok p a h.2) :
    ∀ f ∈ cluster a h, suited M f := by
  have hd' : (2095616:ℤ) * h.1 ∣ M := by
    refine Dvd.dvd.trans (mul_dvd_mul_right ?_ h.1) hd
    unfold D
    rw [pow_add 2 8, show 4*a+2=1+(4*a+1) by omega, pow_add 2 1]
    exact ⟨2^(4*a+1), by ring⟩
  have h1 : (2:ℤ)*h.1 ∣ M :=
    (mul_dvd_mul_right (by decide : (2:ℤ) ∣ 2095616) h.1).trans hd'
  have h2 : (32:ℤ)*h.1 ∣ M :=
    (mul_dvd_mul_right (by decide : (32:ℤ) ∣ 2095616) h.1).trans hd'
  intro f hf
  simp only [cluster,mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by dsimp; positivity,h1,fun p hp hd => (hok p hp hd).1⟩
  · exact ⟨by dsimp; positivity,h1,fun p hp hd => (hok p hp hd).2.1⟩
  · exact ⟨by dsimp; positivity,h2,fun p hp hd => (hok p hp hd).2.2.1⟩
  · exact ⟨by dsimp; positivity,hd',fun p hp hd => (hok p hp hd).2.2.2⟩

lemma pack_stamp {M n : ℤ} (hM : 0 < M) (w : Stamp) (hv : valid M n w) :
    ∃ T : Finset (ℤ × ℤ), T.card ≤ 4 ∧ (∀ f ∈ T, suited M f) ∧
      ∀ S : Finset (ℤ × ℤ), T ⊆ S → HasStrike S (M,n) w.t.1 w.t.2 := by
  have hp := base_pos hv
  obtain ⟨_,hj,⟨b,hb⟩,x,hx,hox⟩ := hv
  have hb0 : 0 < b := pos_of_mul_pos_right (hb ▸ hM : 0 < w.base*b) hp.le
  let h : ℤ × ℤ := (b,x)
  have hd : D w.a*b ∣ M := by
    unfold Stamp.base at hb
    exact ⟨(w.t.1:ℤ)*w.j,by rw [hb]; ring⟩
  refine ⟨cluster w.a h,cluster_bound _ _,cluster_ok (h:=h) hb0 hd hox,?_⟩
  intro S hs
  refine ⟨w.a,w.j,hj,h,hb0,?_,?_,?_,?_,?_⟩
  · intro t
    dsimp [ev,h]
    rw [V_affine w.a (b*t+x)]
    rw [V_affine w.a x] at hx
    unfold Stamp.base at hb
    linear_combination hx + t*hb
  · refine ⟨(2*h.1,2*h.2-255),hs (by simp [cluster]),fun t => ?_⟩
    dsimp [ev]; ring
  · refine ⟨(2*h.1,2*h.2-15),hs (by simp [cluster]),fun t => ?_⟩
    dsimp [ev]; ring
  · refine ⟨(32*h.1,32*h.2-243),hs (by simp [cluster]),fun t => ?_⟩
    dsimp [ev]; ring
  refine ⟨(2095616*h.1,2*H h.2-2^(4*w.a+2)+1),hs (by simp [cluster]),fun t => ?_⟩
  dsimp [ev,H]; ring

variable {m P : ℕ} {s : State m}

lemma pack_target (gs : Good P s) (i : Fin m) :
    ∃ f : ℤ × ℤ, suited s.M f ∧
      ∀ t : ℤ, ev (s.M,s.n) t + (i.val:ℤ) = (s.c i:ℤ) * ev f t := by
  obtain ⟨b,hb⟩ := (show (s.c i:ℤ) ∣ s.M from (dvd_mul_left _ _).trans (gs.dc i))
  obtain ⟨x,hx,hox⟩ := gs.tc i
  have hb0 : 0 < b := pos_of_mul_pos_right
    (hb ▸ gs.pos : 0 < (s.c i:ℤ)*b) (by positivity)
  refine ⟨(b,x),⟨hb0,by dsimp; rw [hb]; exact dvd_mul_left _ _,hox⟩,?_⟩
  intro t
  dsimp [ev]
  linear_combination t*hb + hx

theorem assembly (m : ℕ) (_hm : 1 ≤ m) : Nonempty (Cert m) := by
  classical
  obtain ⟨P,s,gs,hc,hs⟩ := finish localCRT m
  choose F hF hN using pack_target gs
  have hw : ∀ w ∈ s.W, ∃ T : Finset (ℤ × ℤ), T.card ≤ 4 ∧ (∀ f ∈ T, suited s.M f) ∧
      ∀ S : Finset (ℤ × ℤ), T ⊆ S → HasStrike S (s.M,s.n) w.t.1 w.t.2 :=
    fun w hw => pack_stamp gs.pos w (gs.vv w hw)
  choose! T hT ho ht using hw
  let S := univ.image F ∪ s.W.biUnion T
  have good : ∀ f ∈ S, suited s.M f := by
    intro f hf
    rcases mem_union.mp hf with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hF i
    obtain ⟨w,hw,hf⟩ := mem_biUnion.mp h
    exact ho w hw f hf
  have cs : S.card ≤ P := by
    apply (card_union_le _ _).trans
    apply le_trans _ hs
    apply Nat.add_le_add
    · exact card_image_le.trans (by simp)
    apply card_biUnion_le.trans
    exact (sum_le_sum hT).trans (by simp [mul_comm])
  have adm := adm_of_good (S:=S) gs.pos
    (fun f hf => ⟨(good f hf).1, (good f hf).2.1.trans (dvd_pow_self _ (by decide : 2 ≠ 0))⟩)
    (fun p hp hd f hf => (good f hf).2.2 p hp hd)
    (fun p hp h => gs.small p hp (h.trans cs))
  have hit (t : Job) (h : t ∈ tasks s.c) (hd : (t.1:ℤ) ∣ s.n+t.2) :
      HasStrike S (s.M,s.n) t.1 t.2 := by
    obtain ⟨w,hw,rfl⟩ := hc t h hd
    exact ht w hw S (fun f hf => mem_union_right _ (mem_biUnion.mpr ⟨w,hw,hf⟩))
  refine ⟨⟨(s.M,s.n),s.c,S,gs.pos,gs.pc,fun f hf => (good f hf).1,adm,
    fun i => ⟨F i,mem_union_left _ (mem_image_of_mem _ (mem_univ i)),hN i⟩,
    hit (1,-1) (by simp [tasks]) (by simp),
    hit (1,(m:ℤ)) (by simp [tasks]) (by simp),?_,?_⟩⟩
  · intro i k hd
    exact (show (k:ℤ) ∣ 2*s.c i by exact_mod_cast hd).trans (gs.dc i)
  intro i k hk hd h
  apply hit (k,(i.val:ℤ)+C k)
  · exact (tasks_mem gs.pc _).mpr (.inr (.inr ⟨i,rfl,hk,hd⟩))
  simpa [ev] using h

end Joint281

end

-- Surv281Base
section

namespace Surv281
open Joint281 OMA.S_oeis_a281256

-- Persistence and the range bound adapt @saphitv's sieve lemmas (desk note 671993).
private theorem persist {k n : ℕ} (h : surv k) (hle : k ≤ n) : k ∈ S n := by
  induction n, hle using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [S]; split_ifs <;> simp [ih]

private theorem of_mem {k n : ℕ} (h : k ∈ S n) : surv k ∧ k ≤ n := by
  induction n with
  | zero => simp [S] at h
  | succ n ih =>
    rw [S] at h
    split_ifs at h
    · exact ⟨(ih h).1, Nat.le_succ_of_le (ih h).2⟩
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨by unfold surv; rw [S, if_neg (by assumption)]; simp, le_rfl⟩
      · exact ⟨(ih h).1, Nat.le_succ_of_le (ih h).2⟩

def T (k : ℕ) (x : ℤ) := k*x - C k
def Live (x : ℤ) : Prop := surv x.toNat

theorem twoT (k : ℕ) (x : ℤ) : 2 * T k x = k * (2 * x + 1 - k) := by
  unfold T C
  rw [mul_sub, Int.mul_ediv_cancel' ((k:ℤ).even_mul_pred_self.two_dvd)]
  ring

theorem T_gt {k : ℕ} {x : ℤ} (hk : 2 ≤ k) (hx : k ≤ x) : x < T k x := by
  have h := twoT k x
  nlinarith [mul_pos (show (0:ℤ) < k-1 by omega) (show 0 < 2*x-k by omega)]

theorem natT (k u : ℕ) (hk : 2 ≤ k) :
    (T k u).toNat = k*u - k*(k-1)/2 := by
  have h : C k = ((k*(k-1)/2:ℕ) : ℤ) := by
    unfold C
    rw [Int.natCast_ediv]
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
    rfl
  unfold T
  rw [h, ← Nat.cast_mul]
  omega

theorem ban : Large281.Banned surv := by
  intro u k hk hu hs
  have he := natT k u hk
  have hlt := T_gt hk (x := u) (by exact_mod_cast hu)
  have h : u < k*u - k*(k-1)/2 := by omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (by omega : 0 < k*u-k*(k-1)/2))
  unfold surv
  rw [hn, S, if_pos]
  · intro hmem
    have := (of_mem hmem).2
    omega
  · exact ⟨u, persist hs (by omega), k, Finset.mem_Icc.mpr ⟨hk,hu⟩, by omega⟩

theorem killed {k : ℕ} {x : ℤ} (hk : 2 ≤ k) (hx : k ≤ x) (h : Live x) :
    ¬ Live (T k x) := by
  unfold Live
  have he := natT k x.toNat hk
  rw [Int.toNat_of_nonneg (by omega)] at he
  rw [he]
  exact ban x.toNat k hk (by omega) h

theorem cause {x : ℤ} (hx : 0 < x) (h : ¬ Live x) :
    ∃ u k : ℕ, 2 ≤ k ∧ k ≤ u ∧ surv u ∧ x = T k u := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x.toNat ≠ 0)
  unfold Live surv at h
  rw [hn, S] at h
  split_ifs at h with hc
  · obtain ⟨u, hu, k, hk, he⟩ := hc
    obtain ⟨hk, hku⟩ := Finset.mem_Icc.mp hk
    have ht := T_gt hk (x := u) (by exact_mod_cast hku)
    have hn' := natT k u hk
    exact ⟨u,k,hk,hku,(of_mem hu).1,by omega⟩
  · exact (h (Finset.mem_insert_self _ _)).elim

end Surv281

end

-- Surv281Local
section

namespace Surv281
open Joint281 Local281 OMA.S_oeis_a281256

def Good (F : Finset (ℤ × ℤ)) (B t : ℕ) : Prop :=
  ∀ f ∈ F, ∀ c : ℕ, 0 < c → c ≤ B → ∀ u j : ℕ, 2 ≤ j → j ≤ u → surv u →
    2 * (c:ℤ) * ev f t = (j:ℤ) * (2 * (u:ℤ) + 1 - j) → j ∣ 2*c

private theorem length_forced (e j u : ℕ) (hj : 2 ≤ j) (hd : j ∣ 2^(e+1))
    (h : ((2:ℕ)^(e+1):ℤ) ∣ (j:ℤ)*(2*u+1-j)) : j = 2^(e+1) := by
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  by_cases he : i = e+1
  · rw [he]
  have hpos : 0 < i := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hj
  have hdiv := dvd_pow_self (2:ℤ) hpos.ne'
  have hh : (2:ℤ)^i * 2 ∣ ((2:ℕ)^(e+1):ℤ) := by
    rw [← pow_succ]
    exact pow_dvd_pow _ (by omega : i+1 ≤ e+1)
  push_cast at h
  have heven := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^i ≠ 0)).mp (hh.trans h)
  omega

theorem unary {F : Finset (ℤ × ℤ)} {B t e : ℕ} {f : ℤ × ℤ} {x : ℤ}
    (hg : Good F B t) (hf : f ∈ F) (he : 2^e ≤ B)
    (hx : 2^(e+1) ≤ x) (hv : ev f t = 2*x - 2^(e+1) + 1) :
    Live (T (2^(e+1)) x) ↔ ¬ Live x := by
  have hk : 2 ≤ (2:ℕ)^(e+1) := Nat.le_self_pow (by omega) _
  have hkx : ((2^(e+1):ℕ):ℤ) ≤ x := by push_cast; exact hx
  refine ⟨fun h h' => killed hk hkx h' h, fun h => ?_⟩
  by_contra h'
  have ht := T_gt hk hkx
  obtain ⟨u,j,hj,hju,hu,hEq⟩ := cause (by omega) h'
  have hh := twoT (2^(e+1)) x
  rw [hEq, twoT] at hh
  have hd : j ∣ 2^(e+1) := by
    rw [pow_succ']
    apply hg f hf (2^e) (by positivity) he u j hj hju hu
    rw [hv, hh]
    push_cast
    ring
  have hu' := length_forced e j u hj hd (by rw [hh]; push_cast; exact dvd_mul_right _ _)
  subst j
  have hux : x = (u:ℤ) := by
    unfold T at hEq
    exact mul_left_cancel₀ (by positivity) (sub_left_inj.mp hEq)
  apply h
  simpa [hux, Live] using hu


-- The two factorizations of H make one of its two parents a survivor.
theorem H_killed {F : Finset (ℤ × ℤ)} {B t : ℕ} {x : ℤ}
    (hg : Good F B t) (hb : 128 ≤ B) (hx : 1000 ≤ x)
    (ha : ∃ f ∈ F, ev f t = 2*x-255)
    (hb' : ∃ f ∈ F, ev f t = 2*x-15)
    (hc : ∃ f ∈ F, ev f t = 32*x-243) : ¬ Live (H x) := by
  obtain ⟨a,ma,ha⟩ := ha
  obtain ⟨b,mb,hb'⟩ := hb'
  obtain ⟨c,mc,hc⟩ := hc
  have tx : T 16 x = 16*x-120 := by norm_num [T,C]
  by_cases h : Live x
  · have ht : Live (T 16 x) ↔ ¬ Live x :=
      unary (e := 3) (x := x) hg mb (by norm_num; omega) (by norm_num; omega)
        (by rw [hb']; norm_num; ring)
    have hl : Live (T 4 (T 16 x)) ↔ ¬ Live (T 16 x) :=
      unary (e := 1) (x := T 16 x) hg mc (by norm_num; omega) (by norm_num; omega)
        (by rw [hc,tx]; norm_num; ring)
    rw [show H x = T 16372 (T 4 (T 16 x)) by norm_num [H,T,C]; ring]
    exact killed (by decide) (by norm_num [T,C]; omega) (hl.mpr fun h' => ht.mp h' h)
  have ha' : Live (T 256 x) ↔ ¬ Live x :=
    unary (e := 7) (x := x) hg ma hb (by norm_num; omega) (by rw [ha]; norm_num; ring)
  rw [show H x = T 4093 (T 256 x) by norm_num [H,T,C]; ring]
  exact killed (by decide) (by norm_num [T,C]; omega) (ha'.mpr h)

theorem V_eq (a : ℕ) (x : ℤ) : V a x = T (2^(4*a+2)) (H x) := by
  simp [V, T, C]

end Surv281

end

-- Surv281
section

namespace Surv281
open Joint281 Local281 OMA.S_oeis_a281256 Filter

private theorem grows {t : ℕ → ℕ} (ht : ∀ B, B ≤ t B) (f : ℤ × ℤ) (hf : 0 < f.1)
    (k : ℤ) : ∀ᶠ B in atTop, k ≤ ev f (t B) := by
  filter_upwards [eventually_ge_atTop (k-f.2).toNat] with B hb
  have he := ht B
  unfold ev
  have : k-f.2 ≤ t B := by omega
  nlinarith [mul_nonneg (show 0 ≤ f.1-1 by omega) (Int.natCast_nonneg (t B))]

private theorem strike {F : Finset (ℤ × ℤ)} {N : ℤ × ℤ} {k : ℕ} {l : ℤ}
    (hk : 0 < k) (hs : HasStrike F N k l) {t : ℕ → ℕ} (ht : ∀ B, B ≤ t B)
    (hg : ∀ B, Good F B (t B)) :
    ∀ᶠ B in atTop, ∀ w : ℤ, ev N (t B) + l = k*w → ¬ Live w := by
  obtain ⟨a,J,hJ,h,hh,he,⟨i,mi,hi⟩,⟨j,mj,hj⟩,⟨q,mq,hq⟩,⟨r,mr,hr⟩⟩ := hs
  filter_upwards [eventually_ge_atTop (128:ℕ), eventually_ge_atTop (2^(4*a+1):ℕ),
    grows ht h hh (1000+J+2^(4*a+2))] with B hb hb' hx
  let x := ev h (t B)
  have hp : 0 < (2:ℤ)^(4*a+2) := by positivity
  have h1 : ¬ Live (H x) := H_killed (hg B) hb (by unfold x; omega)
    ⟨i,mi,hi _⟩ ⟨j,mj,hj _⟩ ⟨q,mq,hq _⟩
  have h2 : J + (2:ℤ)^(4*a+2) ≤ H x := by unfold H x; omega
  have h3 : Live (V a x) := by
    rw [V_eq]
    exact (unary (e := 4*a+1) (x := H x) (hg B) mr hb' (by change (2:ℤ)^(4*a+2) ≤ H x; omega) (hr _)).mpr h1
  have h4 : H x < V a x := by
    rw [V_eq]
    exact T_gt (Nat.le_self_pow (by omega) _) (by push_cast; omega)
  intro w hw
  rw [he] at hw
  rw [← mul_left_cancel₀ (show (k:ℤ) ≠ 0 by positivity) hw]
  exact killed hJ (x := V a x) (by omega) h3

private theorem safe {m : ℕ} (c : Cert m) {t : ℕ → ℕ} (ht : ∀ B, B ≤ t B)
    (hg : ∀ B, Good c.S B (t B)) (i : Fin m) :
    ∀ᶠ B in atTop, Live (ev c.N (t B) + i.val) := by
  have hex : ∀ᶠ B in atTop, ∀ k ∈ (2*c.c i).divisors, 2 ≤ k → ∀ w : ℤ,
      ev c.N (t B) + (i.val + C k) = k*w → ¬ Live w := by
    rw [eventually_all_finset]
    intro k hk
    have hd := (Nat.mem_divisors.mp hk).1
    by_cases h2 : 2 ≤ k
    · by_cases hp : (k:ℤ) ∣ ev c.N 0 + (i.val + C k)
      · filter_upwards [strike (by omega) (c.hit i k h2 hd hp) ht hg] with B hb
        exact fun _ => hb
      · apply Eventually.of_forall
        intro B _ w he
        apply False.elim
        apply hp
        have hsub : (k:ℤ) ∣ (k*w - c.N.1 * (t B:ℤ)) :=
          dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (c.period i k hd) _)
        rw [← he] at hsub
        convert! hsub using 1
        unfold ev
        ring
    · exact Eventually.of_forall fun _ h => (h2 h).elim
  obtain ⟨f,mf,hf⟩ := c.targets i
  filter_upwards [hex, eventually_ge_atTop (c.c i), grows ht c.N c.hN 1] with B hB hb hp
  by_contra hn
  obtain ⟨u,j,hj,hju,hu,he⟩ := cause (by omega) hn
  have hd : j ∣ 2*c.c i := by
    apply hg B f mf (c.c i) (c.hc i) hb u j hj hju hu
    rw [mul_assoc, ← hf, he, twoT]
  have hm : j ∈ (2*c.c i).divisors :=
    Nat.mem_divisors.mpr ⟨hd, (mul_pos (by decide) (c.hc i)).ne'⟩
  exact hB j hm hj u (by unfold T at he; omega) (by simpa [Live] using hu)

-- Enumerate the infinitely many maximal runs as in the singleton case of desk note 671995.
theorem finish (h : Large281.Large surv) (a : ∀ m : ℕ, 1 ≤ m → Nonempty (Cert m)) :
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ∃ b, isRunStart m b ∧ ((Finset.range b).filter (fun i => isRunStart m i)).card = n - 1 := by
  intro n m _ hm
  obtain ⟨c⟩ := a m hm
  choose t ht hg using fun B => h c.S c.hS c.adm B B
  have hinf : (Set.ofPred (isRunStart m)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro K
    have hs : ∀ᶠ B in atTop, ∀ i : Fin m, Live (ev c.N (t B) + i.val) :=
      eventually_all.mpr (safe c ht hg)
    obtain ⟨B,⟨hl,hr,hb⟩,hc⟩ := ((strike (by decide) c.left ht hg |>.and
      ((strike (by decide) c.right ht hg).and hs)).and (grows ht c.N c.hN (K+1))).exists
    let y := ev c.N (t B)
    have hy : K+1 ≤ y := hc
    refine ⟨y.toNat, ⟨by omega,?_,?_,?_⟩, by omega⟩
    · simpa [Live, show (y+(-1)).toNat = y.toNat-1 by omega] using
        hl (y+(-1)) (one_mul _).symm
    · intro i hi
      simpa [Live, show (ev c.N (t B)+i).toNat = y.toNat+i by unfold y; omega] using
        hb ⟨i, Finset.mem_range.mp hi⟩
    · simpa [Live, show (y+m).toNat = y.toNat+m by omega] using
        hr (y+m) (one_mul _).symm
  exact ⟨_, Nat.nth_mem_of_infinite hinf (n-1), by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite hinf _⟩

end Surv281

end

namespace Log281

theorem sparse {S : ℕ → Prop} (hs : Large281.Banned S) : Large281.Sparse S := by
  by_contra hn
  obtain ⟨E,n,i,c,U,v,A,D,h,k⟩ := model_of_not_sparse hs hn
  exact impossible U v A h (mix (dyadic disp) h k)

end Log281

theorem OMA.solution : type_of% @OMA.S_oeis_a281256.main := by
  exact Surv281.finish (Large281.large (Log281.sparse Surv281.ban)) Joint281.assembly
