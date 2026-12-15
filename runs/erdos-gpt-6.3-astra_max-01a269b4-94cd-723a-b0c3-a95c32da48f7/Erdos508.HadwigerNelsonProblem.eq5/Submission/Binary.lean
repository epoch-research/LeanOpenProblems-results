import Submission.Trace

/-!
# Countability of centers with a binary trace

Group centers whose patch palettes lie in a common family with a binary
labeling. Within a group the two-label boundary propagates along transverse
unit edges, even between different circles. A gap to one side of a boundary
point then isolates the center from the rest of its group.
-/

open Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section
namespace HN
namespace Bin

/-- Disjoint palettes in `F` have different labels. -/
def Compatible (F : Set (Set C)) (f : Set C → Bool) : Prop :=
  ∀ {a b}, a ∈ F → b ∈ F → Disjoint a b → f a ≠ f b

def families : Set (Set (Set C)) := {F | ∃ f, Compatible F f}

def centers (S : Cover) (F : Set (Set C)) : Set ℂ :=
  {x | ∀ t, Patch S x t → pal S (rim x t) ∈ F}

lemma cover (S : Cover) : {x | Binary S x} ⊆ ⋃ F ∈ families, centers S F := by
  rintro x ⟨f,hf⟩
  let F : Set (Set C) := {a | ∃ t, Patch S x t ∧ pal S (rim x t) = a}
  refine mem_iUnion₂.mpr ⟨F, ⟨f,?_⟩, fun t ht => ⟨t,ht,rfl⟩⟩
  rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
  exact hf s t hs ht

def labeled (S : Cover) (f : Set C → Bool) (x : ℂ) (b : Bool) : Set ℝ :=
  {t | Patch S x t ∧ f (pal S (rim x t)) = b}

def Boundary (S : Cover) (f : Set C → Bool) (x : ℂ) (t : ℝ) : Prop :=
  ∀ b, t ∈ closure (labeled S f x b)

def RightGap (S : Cover) (f : Set C → Bool) (x : ℂ) (t : ℝ) : Prop :=
  Boundary S f x t ∧ ∃ r, t < r ∧ ∀ s ∈ Ioo t r, ¬ Boundary S f x s

variable {S : Cover} {F : Set (Set C)} {f : Set C → Bool} {x y : ℂ} {s t : ℝ}

/-- Take two adjacent patches, then the last occurrence of the first label
(in the closure sense) at or before the second patch. -/
lemma exists_gap (P : Paint S) (hf : Compatible F f) (hx : x ∈ centers S F) :
    ∃ t, RightGap S f x t := by
  obtain ⟨u,hu⟩ := (P.patch_dense x).nonempty
  have hn : ∀ᶠ v in 𝓝 (u-1), Patch S x (v+1) := by
    apply (show ContinuousAt (fun v : ℝ => v+1) (u-1) by fun_prop).eventually
    simpa using Patch.near (show Patch S x u from hu)
  obtain ⟨s,hs,hs'⟩ := (P.patch_dense x).inter_nhds_nonempty hn
  have hne := hf (hx s hs) (hx (s+1) hs') (P.patch_next hs)
  let b := f (pal S (rim x s))
  let A := closure (labeled S f x b) ∩ Iic (s+1)
  have hA : IsClosed A := isClosed_closure.inter isClosed_Iic
  have hmem : s ∈ A :=
    ⟨subset_closure ⟨hs,rfl⟩, mem_Iic.mpr (le_add_of_nonneg_right zero_le_one)⟩
  let t := sSup A
  have hm : IsGreatest A t := hA.isGreatest_csSup ⟨s,hmem⟩ ⟨s+1, fun _ h => h.2⟩
  have ht : t < s+1 := by
    refine lt_of_le_of_ne hm.1.2 ?_
    intro e
    have hc := hm.1.1
    rw [e] at hc
    obtain ⟨v,⟨_,hv⟩,he⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hs').exists
    exact hne (hv.symm.trans (congrArg f he))
  have hout (v : ℝ) (hv : v ∈ Ioo t (s+1)) : v ∉ closure (labeled S f x b) :=
    fun h => hv.1.not_ge (hm.2 ⟨h,hv.2.le⟩)
  refine ⟨t,?_,s+1,ht,fun v hv h => hout v hv (h b)⟩
  intro a
  rcases Bool.eq_or_eq_not a b with ha|ha
  · rw [ha]; exact hm.1.1
  rw [ha, mem_closure_iff]
  intro U hU hUt
  have hi : (U ∩ Ioo t (s+1)).Nonempty :=
    Filter.nonempty_of_mem (f := 𝓝[>] t)
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hUt)) (Ioo_mem_nhdsGT ht))
  obtain ⟨v,hv,hvU,hvI⟩ := (P.patch_dense x).exists_mem_open (hU.inter isOpen_Ioo) hi
  exact ⟨v,hvU,hv,Bool.eq_not_iff.mpr (fun e => hout v hvI (subset_closure ⟨hv,e⟩))⟩

/-- A transverse unit edge to a circle persists in any prescribed arc
when its other endpoint is moved sufficiently little. -/
lemma near_root {p : ℂ} {U : Set ℝ} (hU : U ∈ 𝓝 s)
    (hd : dist p (rim y s) = 1) (hp : dist p y ∈ Ioo 0 2) :
    ∀ᶠ q in 𝓝 p, ∃ v ∈ U, dist q (rim y v) = 1 := by
  obtain ⟨l,r,hs,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have hne := rim_deriv_ne hd hp.1 hp.2
  have hlt : ∃ a ∈ Ioo l r, dist p (rim y a) < 1 := by
    by_contra! h
    have hm : IsLocalMin (fun v => dist p (rim y v)^2) s := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with a ha
      rw [hd]
      exact pow_le_pow_left₀ zero_le_one (h a ha) _
    exact hne (hm.hasDerivAt_eq_zero (rim_deriv y p s))
  have hgt : ∃ b ∈ Ioo l r, 1 < dist p (rim y b) := by
    by_contra! h
    have hm : IsLocalMax (fun v => dist p (rim y v)^2) s := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with b hb
      rw [hd]
      exact pow_le_pow_left₀ dist_nonneg (h b hb) _
    exact hne (hm.hasDerivAt_eq_zero (rim_deriv y p s))
  obtain ⟨a,ha,ha'⟩ := hlt
  obtain ⟨b,hb,hb'⟩ := hgt
  have hqa : ∀ᶠ q in 𝓝 p, dist q (rim y a) < 1 :=
    (isOpen_lt (continuous_id.dist (continuous_const (y := rim y a)))
      continuous_const).eventually_mem ha'
  have hqb : ∀ᶠ q in 𝓝 p, 1 < dist q (rim y b) :=
    (isOpen_lt continuous_const
      (continuous_id.dist (continuous_const (y := rim y b)))).eventually_mem hb'
  filter_upwards [hqa,hqb] with q h1 h2
  obtain ⟨v,hv,he⟩ := isPreconnected_Ioo.intermediate_value ha hb
    (f := fun v => dist q (rim y v)) (by fun_prop) ⟨h1.le,h2.le⟩
  exact ⟨v,hsub hv,he⟩

/-- Boundaries propagate to the other end of any unit edge transverse at
both circles. The exact neighbor of a patch need not be a patch itself:
`shrink` lets us move it to a patch while preserving disjointness. -/
lemma Boundary.transfer (ht : Boundary S f x t) (P : Paint S) (hf : Compatible F f)
    (hx : x ∈ centers S F) (hy : y ∈ centers S F) (hd : dist (rim x t) (rim y s) = 1)
    (hp : dist (rim x t) y ∈ Ioo 0 2) (hq : dist (rim y s) x ∈ Ioo 0 2) :
    Boundary S f y s := by
  intro b
  rw [mem_closure_iff]
  intro U hU hs
  have hs' : U ∩ (fun v => dist (rim y v) x) ⁻¹' Ioo 0 2 ∈ 𝓝 s :=
    (hU.inter (isOpen_Ioo.preimage (by fun_prop))).mem_nhds ⟨hs,hq⟩
  obtain ⟨u,⟨ha,hb⟩,v,⟨hvU,hv⟩,he⟩ :=
    ((mem_closure_iff_frequently.mp (ht (!b))).and_eventually
      ((continuous_rim x).continuousAt.eventually (near_root hs' hd hp))).exists
  rw [dist_comm] at he
  have hex := P.patch_disjoint ha he hv.1 hv.2
  obtain ⟨w,hw,hwU,hsub⟩ := (P.patch_dense y).inter_nhds_nonempty
    ((hU.eventually_mem hvU).and ((continuous_rim y).continuousAt.eventually (P.shrink (rim y v))))
  have hne := hf (hx u ha) (hy w hw) (hex.mono_right hsub)
  rw [hb] at hne
  exact ⟨w,hwU,hw,Bool.ne_not.mp hne.symm⟩

lemma boundary_step (P : Paint S) (hf : Compatible F f) (hx : x ∈ centers S F) (t : ℝ) :
    Boundary S f x (t+1) ↔ Boundary S f x t := by
  constructor
  · intro h
    exact h.transfer P hf hx hx (dist_rim_next _ _) (by norm_num) (by norm_num)
  · intro h
    exact h.transfer P hf hx hx (by rw [dist_comm,dist_rim_next]) (by norm_num) (by norm_num)

lemma RightGap.next (h : RightGap S f x t) (P : Paint S) (hf : Compatible F f)
    (hx : x ∈ centers S F) : RightGap S f x (t+1) := by
  obtain ⟨ht,r,hr,hno⟩ := h
  refine ⟨(boundary_step P hf hx t).mpr ht, r+1, by linarith, ?_⟩
  rintro v ⟨hv,hv'⟩ hb
  refine hno (v-1) ⟨by linarith,by linarith⟩ ?_
  apply (boundary_step P hf hx _).mp
  rwa [sub_add_cancel]

/-- The vertex at angle `t+1` is also on the unit circle about the vertex
at `t`, with angle `t+2` there. -/
lemma rim_step (x : ℂ) (t : ℝ) : rim (rim x t) (t+2) = rim x (t+1) := by
  have h : conj (turn 1) + turn 1 = 1 := by
    apply Complex.ext <;> simp [Real.cos_pi_div_three]
    ring
  unfold rim
  rw [add_assoc, ← mul_one (turn (t+1)), ← h, mul_add, ← turn_sub, ← turn_add,
    add_sub_cancel_right, show t+1+1 = t+2 by ring]

/-- Starting at the next vertex and moving forwards on the circle centered
at `rim x t`, we enter both the open unit disk about `x` and the open unit
disk about the vertex two steps ahead. -/
lemma slide (x : ℂ) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] (t+2), dist (rim (rim x t) s) x < 1 ∧
      dist (rim (rim x t) s) (rim x (t+2)) < 1 := by
  have hi : 0 < ((rim x (t+2) - rim x t) * conj (turn (t+2))).im := by
    rw [rim,rim,add_sub_add_left_eq_sub,sub_mul,← turn_sub,← turn_sub,sub_self,
      turn_zero,Complex.sub_im,Complex.one_im,turn_im,zero_sub,neg_pos]
    apply Real.sin_neg_of_neg_of_neg_pi_lt <;> linarith [Real.pi_pos]
  have hn : -2 * ((rim x (t+2) - rim x t) * conj (turn (t+2))).im * (π/3) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hi) (by positivity)
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (rim_deriv (rim x t) (rim x (t+2)) (t+2))).2.eventually_lt_const hn
  filter_upwards [Ioo_mem_nhdsGT (show t+2 < t+3 by linarith),h] with s hs hlt
  constructor
  · have h' := dist_rim_lt (x := rim x t) (s := s) (t := t+3)
      (by rw [abs_lt]; constructor <;> linarith [hs.1,hs.2])
    rwa [show rim (rim x t) (t+3) = x by simp [rim]] at h'
  · have h' := (slope_neg_iff_of_le hs.1.le).mp hlt
    have he : dist (rim x (t+2)) (rim x (t+1)) = 1 := by
      rw [show t+2 = t+1+1 by ring,dist_rim_next]
    rw [rim_step, he] at h'
    rw [dist_comm]
    nlinarith

/-- If a nearby center `y` is too far from the middle of three consecutive
vertices, there is a two-edge unit path from the first vertex via the circle
of `y` back to the circle of `x`, ending just beyond the third vertex. -/
lemma two_edges (x : ℂ) (t : ℝ) {r : ℝ} (hr : t+2 < r) :
    ∀ᶠ y in 𝓝 x, 1 < dist (rim x (t+1)) y →
      ∃ s, ∃ v ∈ Ioo (t+2) r,
        dist (rim x t) (rim y s) = 1 ∧ dist (rim y s) (rim x v) = 1 := by
  let z := rim x t
  have hz : rim z (t+2) = rim x (t+1) := rim_step x t
  obtain ⟨u,hu,hupper⟩ := exists_between (lt_min hr (by linarith : t+2 < t+4))
  obtain ⟨hur,hu'⟩ := lt_min_iff.mp hupper
  have hu₁ : 1 < dist (rim z (t+2)) (rim x u) := by
    rw [hz]
    apply dist_rim_gt <;> rw [abs_of_nonpos (by linarith)] <;> linarith
  have hu₂ : ∀ᶠ b in 𝓝 (t+2), 1 < dist (rim z b) (rim x u) :=
    (isOpen_lt continuous_const
      ((continuous_rim z).dist (continuous_const (y := rim x u)))).eventually_mem hu₁
  obtain ⟨a,ha,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((slide x t).and (hu₂.filter_mono nhdsWithin_le_nhds))
  change t+2 < a at ha
  have hax : dist (rim z a) x < 1 := (hsub ⟨ha,le_rfl⟩).1.1
  have hnear : ∀ᶠ y in 𝓝 x, dist (rim z a) y < 1 :=
    (isOpen_lt ((continuous_const (y := rim z a)).dist continuous_id)
      continuous_const).eventually_mem hax
  filter_upwards [hnear] with y hy hy'
  have hi : 1 < dist (rim z (t+2)) y := by rwa [hz]
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Ioo' ha.le
    (f := fun b => dist (rim z b) y) (by fun_prop) ⟨hy,hi⟩
  have h := hsub (Ioo_subset_Ioc_self hb)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo hu.le
    (f := fun v => dist (rim z b) (rim x v)) (by fun_prop) ⟨h.1.2,h.2⟩
  obtain ⟨s,hs⟩ := exists_rim hb'
  refine ⟨s,v,⟨hv.1,hv.2.trans hur⟩,?_,?_⟩
  · rw [hs]; exact dist_rim' z b
  · rwa [hs]

lemma transversal (h : dist y x < 1) (u : ℝ) : dist (rim x u) y ∈ Ioo 0 2 := by
  have h1 := dist_triangle (rim x u) y x
  have h2 := dist_triangle (rim x u) x y
  rw [dist_rim] at h1 h2
  rw [dist_comm x y] at h2
  constructor <;> linarith

/-- Nearby centers in this group are within unit distance of the next vertex.
Otherwise `two_edges` would transport the boundary into the gap two steps ahead. -/
lemma RightGap.near_le (h : RightGap S f x t) (P : Paint S) (hf : Compatible F f)
    (hx : x ∈ centers S F) :
    ∀ᶠ y in 𝓝 x, y ∈ centers S F → dist (rim x (t+1)) y ≤ 1 := by
  have hg : RightGap S f x (t+2) := by
    rw [show t+2 = t+1+1 by ring]
    exact (h.next P hf hx).next P hf hx
  obtain ⟨r,hr,hno⟩ := hg.2
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one,two_edges x t hr] with y hy hch hy'
  change dist y x < 1 at hy
  have hyx : dist x y < 1 := by rwa [dist_comm]
  apply le_of_not_gt
  intro hgt
  obtain ⟨s,v,hv,h1,h2⟩ := hch hgt
  have hb := h.1.transfer P hf hx hy' h1 (transversal hy t) (transversal hyx s)
  exact hno v hv (hb.transfer P hf hy' hx h2 (transversal hyx s) (transversal hy v))

/-- The two closed unit disks centered at antipodal points meet only at `x`. -/
lemma antipodal (h : dist (rim x t) y ≤ 1) (h' : dist (rim x (t+3)) y ≤ 1) : y = x := by
  rw [dist_comm,dist_eq_norm,rim,← sub_sub] at h h'
  rw [turn_flip,sub_neg_eq_add] at h'
  have he := parallelogram_law_with_norm ℝ (y-x) (turn t)
  rw [turn_norm] at he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (y-x-turn t),norm_nonneg (y-x+turn t)]

lemma discrete (P : Paint S) (hf : Compatible F f) : IsDiscrete (centers S F) := by
  apply IsDiscrete.of_nhdsWithin
  intro x hx
  obtain ⟨t,h⟩ := exists_gap P hf hx
  have h' : RightGap S f x (t+3) := by
    rw [show t+3 = t+1+1+1 by ring]
    exact ((h.next P hf hx).next P hf hx).next P hf hx
  apply le_pure_iff.mpr
  change ∀ᶠ y in 𝓝[centers S F] x, y = x
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h.near_le P hf hx,h'.near_le P hf hx] with y h1 h2 hy
  apply antipodal (h1 hy)
  rw [show t+1+3 = t+3+1 by ring]
  exact h2 hy

end Bin

theorem binary_countable {S : Cover} (P : Paint S) : Set.Countable {x | Binary S x} := by
  apply Set.Countable.mono (Bin.cover S)
  apply (Set.toFinite Bin.families).countable.biUnion
  rintro F ⟨f,hf⟩
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (Bin.discrete P hf)

end HN
