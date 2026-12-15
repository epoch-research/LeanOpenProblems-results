import Submission.Trace

/-! A clash isolates its center among points with the same palette. -/

open Set Filter Topology
open scoped Real
noncomputable section
namespace HN

variable {S : Cover} {x y z : ℂ} {s t : ℝ}

/-- Only rim palettes consisting entirely of central colors contribute. -/
private def rimPart (S : Cover) (x : ℂ) (s : ℝ) : Set C :=
  {i | pal S (rim x s) ⊆ pal S x ∧ i ∈ pal S (rim x s)}

private lemma force_pair (P : Paint S) {A : Set C} (hc : A.ncard = 2)
    (hy : A ⊆ pal S y) (hz : pal S z ⊆ A) (hd : dist y z = 1) : A ⊆ pal S z := by
  obtain ⟨i,j,_,rfl⟩ := Set.ncard_eq_two.mp hc
  have hi := P.adj (hy (show i ∈ ({i,j} : Set C) by simp)) hd
  have hj := P.adj (hy (show j ∈ ({i,j} : Set C) by simp)) hd
  grind

/-- Near a relevant rim point, every little arc about a center with the same
palette carries the original pair. Thus transverse unit neighbors exclude it. -/
private lemma rimPart_excl (P : Paint S)
    (hc : (pal S (rim x s)).ncard = 2 ∨ ¬ pal S (rim x s) ⊆ pal S x) :
    ∀ᶠ b in 𝓝 (rim x s), ∀ y z : ℂ, pal S y = pal S x → dist b y = 1 →
      dist z b = 1 → 0 < dist z y → dist z y < 2 → Disjoint (rimPart S x s) (pal S z) := by
  filter_upwards [eventually_eventually_nhds.mpr (P.shrink (rim x s))]
    with b hb y z hy hd hz hp hl
  obtain ⟨u,rfl⟩ := exists_rim hd
  apply Set.disjoint_left.mpr
  rintro k ⟨hs,hk⟩
  refine P.arc_excl ?_ hz hp hl
  filter_upwards [(continuous_rim y).continuousAt.eventually hb] with v hv
  exact force_pair P (hc.resolve_right (not_not.mpr hs)) (hy.symm ▸ hs) hv (dist_rim' y v) hk

/-- At a displacement `r` along the tangent, a common unit neighbor of
both endpoints is obtained by multiplying `turn u` by `bend r`. -/
private def bend (r : ℝ) : ℂ :=
  (Real.sqrt (1 - (r / 2)^2) : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I

private lemma bend_norm {r : ℝ} (hr : |r| < 2) : ‖bend r‖ = 1 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hr
  have h : ‖bend r‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [bend]
    nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - (r/2)^2)]
  nlinarith [norm_nonneg (bend r)]

private def tangent (u : ℝ) := turn u * Complex.I

private lemma unit_chord {r : ℝ} {u : ℝ} (hr : |r| < 2) :
    dist (y + (r:ℂ) * tangent u) (y + turn u * bend r) = 1 := by
  have h : (r:ℂ) * tangent u - turn u * bend r = -(turn u * bend (-r)) := by
    simp [tangent, bend, neg_div]
    ring
  rw [dist_add_left, dist_eq_norm, h, norm_neg, norm_mul, turn_norm, one_mul]
  exact bend_norm (by rwa [abs_neg])

/-- Small nonzero steps in direction `v` exclude `A`, uniformly for centers
near `x` having the same palette as `x`. -/
private def LineExcl (S : Cover) (x : ℂ) (A : Set C) (v : ℂ) : Prop :=
  ∀ᶠ p in 𝓝 (x, (0 : ℝ)), pal S p.1 = pal S x → p.2 ≠ 0 →
    Disjoint A (pal S (p.1 + (p.2 : ℂ) * v))

private lemma tangent_excl (P : Paint S)
    (hc : (pal S (rim x s)).ncard = 2 ∨ ¬ pal S (rim x s) ⊆ pal S x) :
    ∀ᶠ u in 𝓝 s, LineExcl S x (rimPart S x s) (tangent u) := by
  filter_upwards [(continuous_rim x).continuousAt.eventually
    (eventually_eventually_nhds.mpr (rimPart_excl P hc))] with u hu
  have hb : Tendsto (fun p : ℂ × ℝ => p.1 + turn u * bend p.2)
      (𝓝 (x, 0)) (𝓝 (rim x u)) := by
    have h : ContinuousAt (fun p : ℂ × ℝ => p.1 + turn u * bend p.2) (x, 0) := by
      unfold bend
      fun_prop
    simpa [ContinuousAt, rim, bend] using h
  have hr : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), |p.2| < 2 :=
    (isOpen_lt continuous_snd.abs continuous_const).eventually_mem (by simp)
  unfold LineExcl
  filter_upwards [hb.eventually hu, hr] with p hp hr hy hn
  have d : dist (p.1 + (p.2:ℂ) * tangent u) p.1 = |p.2| := by
    simp [dist_eq_norm, tangent]
  refine hp _ _ hy ?_ (unit_chord hr) ?_ ?_
  · simp [dist_eq_norm, bend_norm hr]
  · rw [d]; exact abs_pos.mpr hn
  · rwa [d]

private def bothParts (S : Cover) (x : ℂ) (s : ℝ) : Set C :=
  rimPart S x s ∪ rimPart S x (s+3)

private lemma both_excl (P : Paint S)
    (hc : (pal S (rim x s)).ncard = 2 ∨ ¬ pal S (rim x s) ⊆ pal S x)
    (hc' : (pal S (rim x (s+3))).ncard = 2 ∨ ¬ pal S (rim x (s+3)) ⊆ pal S x) :
    ∀ᶠ u in 𝓝 s, LineExcl S x (bothParts S x s) (tangent u) := by
  have h₃ : Tendsto (fun u => u + 3) (𝓝 s) (𝓝 (s+3)) :=
    tendsto_id.add tendsto_const_nhds
  filter_upwards [tangent_excl P hc, h₃.eventually (tangent_excl P hc')] with u hu hv
  have hn : Tendsto (fun p : ℂ × ℝ => (p.1, -p.2)) (𝓝 (x, 0)) (𝓝 (x, 0)) := by
    simpa using (show ContinuousAt (fun p : ℂ × ℝ => (p.1, -p.2)) (x, 0) by fun_prop).tendsto
  unfold LineExcl at hu hv ⊢
  filter_upwards [hu, hn.eventually hv] with p h k hy hr
  refine Set.disjoint_union_left.mpr ⟨h hy hr, ?_⟩
  simpa [tangent] using k hy (neg_ne_zero.mpr hr)

private def wedgeDet (v w : ℂ) := v.re * w.im - v.im * w.re

private lemma line_inter {v w : ℂ} (hn : wedgeDet v w ≠ 0) (x y : ℂ) :
    x + ((wedgeDet (y-x) w / wedgeDet v w : ℝ) : ℂ) * v =
    y + ((wedgeDet (y-x) v / wedgeDet v w : ℝ) : ℂ) * w := by
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero] <;> field_simp [hn] <;> simp [wedgeDet] <;> ring

private lemma avoid_parallel (s a : ℝ) :
    ∀ᶠ b in 𝓝[>] s, wedgeDet (tangent a) (tangent b) ≠ 0 := by
  have h (b : ℝ) : wedgeDet (tangent a) (tangent b) = Real.sin ((b-a)*(π/3)) := by
    rw [sub_mul, Real.sin_sub]
    simp [wedgeDet, tangent]
    ring
  simp only [h]
  by_cases hz : Real.sin ((s-a)*(π/3)) = 0
  · filter_upwards [Ioo_mem_nhdsGT (show s < s+3 by linarith)] with b hb
    have hs : 0 < Real.sin ((b-s)*(π/3)) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos, hb.1, hb.2]
    rw [show (b-a)*(π/3) = (s-a)*(π/3) + (b-s)*(π/3) by ring, Real.sin_add, hz]
    rcases Real.sin_eq_zero_iff_cos_eq.mp hz with he|he <;> simpa [he] using hs.ne'
  · have H : Continuous (fun b => Real.sin ((b-a)*(π/3))) := by fun_prop
    exact ((H.tendsto s).eventually_ne hz).filter_mono nhdsWithin_le_nhds

/-- If the excluded palettes cover the center, then the two short lines
through nearby equal-palette points cannot intersect away from both centers.
The displacement must therefore be parallel to one of the two directions. -/
private lemma near_parallel (P : Paint S) {A B : Set C} {v w : ℂ}
    (hcov : pal S x ⊆ A ∪ B) (hv : LineExcl S x A v) (hw : LineExcl S x B w)
    (hn : wedgeDet v w ≠ 0) :
    ∀ᶠ y in 𝓝 x, pal S y = pal S x → wedgeDet (y-x) v = 0 ∨ wedgeDet (y-x) w = 0 := by
  let c (u y : ℂ) := wedgeDet (y-x) u / wedgeDet v w
  have ht (u : ℂ) : Tendsto (c u) (𝓝 x) (𝓝 0) := by
    have h : ContinuousAt (c u) x := by unfold c wedgeDet; fun_prop
    simpa [c, wedgeDet] using h.tendsto
  have hz : Tendsto (fun y => x + (c w y : ℂ) * v) (𝓝 x) (𝓝 x) := by
    have h : ContinuousAt (fun y => x + (c w y : ℂ) * v) x := by unfold c wedgeDet; fun_prop
    simpa [c, wedgeDet] using h.tendsto
  unfold LineExcl at hv hw
  filter_upwards [((tendsto_const_nhds (x := x)).prodMk_nhds (ht w)).eventually hv,
    (tendsto_id.prodMk_nhds (ht v)).eventually hw, hz.eventually (P.shrink x)]
    with y hv' hw' hzy hy
  by_contra! h
  have h₁ : Disjoint A (pal S (x + (c w y : ℂ) * v)) := hv' rfl (div_ne_zero h.2 hn)
  have h₂ : Disjoint B (pal S (y + (c v y : ℂ) * w)) := hw' hy (div_ne_zero h.1 hn)
  have he : x + (c w y : ℂ) * v = y + (c v y : ℂ) * w := line_inter hn x y
  rw [← he] at h₂
  obtain ⟨i,hi⟩ := P.covers (x + (c w y : ℂ) * v)
  exact (Set.disjoint_union_left.mpr ⟨h₁,h₂⟩).notMem_of_mem_left (hcov (hzy hi)) hi

private lemma eq_of_two_parallel {v w : ℂ} (hn : wedgeDet v w ≠ 0)
    (hv : wedgeDet (y-x) v = 0) (hw : wedgeDet (y-x) w = 0) : y = x := by
  simpa [hv, hw] using (line_inter hn x y).symm

/-- Use two pairs of directions with no two parallel. A displacement parallel
to some direction in each pair is necessarily zero. -/
private lemma clash_isolated (P : Paint S) (h : Clash S x) :
    ∀ᶠ y in 𝓝 x, pal S y = pal S x → y = x := by
  obtain ⟨s,t,_,_,_,_,hc,hcover⟩ := h
  have hcov : pal S x ⊆ bothParts S x s ∪ bothParts S x t := by
    intro i hi
    obtain ⟨u,hu,hsub,hm⟩ := hcover i hi
    have hpart : i ∈ rimPart S x u := ⟨hsub,hm⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact .inl (.inl hpart)
    · exact .inl (.inr hpart)
    · exact .inr (.inl hpart)
    · exact .inr (.inr hpart)
  have hs := both_excl P (hc s (by simp)) (hc (s+3) (by simp))
  have ht := both_excl P (hc t (by simp)) (hc (t+3) (by simp))
  have hs' := hs.filter_mono (show 𝓝[>] s ≤ 𝓝 s from nhdsWithin_le_nhds)
  have ht' := ht.filter_mono (show 𝓝[>] t ≤ 𝓝 t from nhdsWithin_le_nhds)
  obtain ⟨u,hu,hsu⟩ := (ht'.and (avoid_parallel t s)).exists
  obtain ⟨v,hv,hsv,huv⟩ := (hs'.and ((avoid_parallel s s).and (avoid_parallel s u))).exists
  obtain ⟨w,hw,hsw,huw,hvw⟩ :=
    (ht'.and ((avoid_parallel t s).and ((avoid_parallel t u).and (avoid_parallel t v)))).exists
  filter_upwards [near_parallel P hcov hs.self_of_nhds hu hsu, near_parallel P hcov hv hw hvw]
    with y h₁ h₂ hy
  rcases h₁ hy with h₁|h₁ <;> rcases h₂ hy with h₂|h₂
  · exact eq_of_two_parallel hsv h₁ h₂
  · exact eq_of_two_parallel hsw h₁ h₂
  · exact eq_of_two_parallel huv h₁ h₂
  · exact eq_of_two_parallel huw h₁ h₂

/-- For each fixed palette, the clash centers form a discrete subset of the plane. -/
theorem clash_countable {S : Cover} (P : Paint S) : Set.Countable {x | Clash S x} := by
  let F (A : Set C) : Set ℂ := {x | Clash S x ∧ pal S x = A}
  have hd (A : Set C) : IsDiscrete (F A) := by
    apply IsDiscrete.of_nhdsWithin
    intro x hx
    apply le_pure_iff.mpr
    change ∀ᶠ y in 𝓝[F A] x, y = x
    rw [eventually_nhdsWithin_iff]
    filter_upwards [clash_isolated P hx.1] with y h hy
    exact h (hy.2.trans hx.2.symm)
  have h (A : Set C) : (F A).Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (hd A)
  refine (Set.countable_iUnion h).mono ?_
  intro x hx
  exact mem_iUnion.mpr ⟨pal S x, hx, rfl⟩

end HN
