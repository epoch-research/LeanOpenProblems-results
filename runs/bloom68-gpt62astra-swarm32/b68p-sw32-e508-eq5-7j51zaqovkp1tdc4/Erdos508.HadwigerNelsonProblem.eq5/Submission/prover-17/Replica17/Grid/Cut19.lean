import Submission.Piece17.Pieces19

/-! Robust metric cuts for the localization of a finite grid current. -/
open Set Filter Metric
open scoped Topology Function

namespace Cut19
variable {X : Type*} [MetricSpace X]

/-- A compact wall whose component at the site fits in an open window has a cut
with a quantitative width: two centers on opposite sides of the cut cannot both
be within `δ` of any wall point. This includes sites not on the wall at all. -/
theorem cut_of_component {F U : Set X} {p : X} (hF : IsCompact F) (hU : IsOpen U)
    (hp : p∈U) (hcomp : connectedComponentIn F p ⊆ U) :
    ∃ (M : Set X) (δ : ℝ), IsOpen M ∧ p∈M ∧ M ⊆ U ∧ 0<δ ∧
      ∀ a∈M, ∀ b∉M, ∀ z∈F, dist a z ≤ δ → dist b z ≤ δ → False := by
  by_cases hpF : p ∈ F
  · obtain ⟨K,ε,_,he,hpK,_,_,hKU,hsep⟩ := Arms19.wall_buffer hF hpF hU hcomp
    refine ⟨thickening (ε/2) K, ε/4, isOpen_thickening,self_subset_thickening (by linarith) _ hpK,
      (thickening_subset_cthickening_of_le (by linarith : ε/2 ≤ ε) K).trans hKU,by linarith,?_⟩
    intro a ha b hb z hz haz hbz
    by_cases hzK : z∈K
    · exact hb (mem_thickening_iff.mpr ⟨z,hzK,by linarith⟩)
    · obtain ⟨k,hk,hak⟩ := mem_thickening_iff.mp ha
      apply disjoint_left.mp hsep _ ⟨hz,hzK⟩
      apply thickening_subset_cthickening ε K (mem_thickening_iff.mpr ⟨k,hk,?_⟩)
      linarith [dist_triangle z a k, dist_comm z a]
  · obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp (hU.sdiff hF.isClosed) p ⟨hp,hpF⟩
    refine ⟨ball p (ε/2), ε/4,isOpen_ball,mem_ball_self (by linarith),
      fun x hx => (hball (ball_subset_ball (by linarith) hx)).1,by linarith,?_⟩
    intro a ha _ _ z hz haz _
    apply (hball (a := z) _).2 hz
    have h := mem_ball.mp ha
    apply mem_ball.mpr
    linarith [dist_triangle_right z p a, dist_comm z a, dist_comm p a]

private theorem uniform_pos {I E : Type*} [Finite I] [Finite E] (r : I → E → ℝ)
    (hr : ∀ i e, 0 < r i e) : ∃ δ > 0, ∀ i e, δ ≤ r i e := by
  classical
  cases isEmpty_or_nonempty (I × E) with
  | inl h => exact ⟨1,zero_lt_one,fun i e => (h.false (i,e)).elim⟩
  | inr h =>
    let : Fintype (I × E) := Fintype.ofFinite _
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun a : I × E => r a.1 a.2)
      Finset.univ_nonempty
    exact ⟨_,hr a.1 a.2,fun i e => ha (i,e) (Finset.mem_univ _)⟩

/-- Finite uniform cut masks `M i e`, with one common concentration neighborhood `V i`
per site and a single width `δ`. One may prescribe a footprint `U i` for each family
(disjoint footprints give mutually exclusive sites), and arbitrary per-site kept edges. -/
theorem cut_family {I E : Type*} [Finite I] [Finite E] (p : I → X) (U : I → Set X)
    (F : E → Set X) (keep : I → E → Prop) (hF : ∀ e, IsCompact (F e))
    (hU : ∀ i, IsOpen (U i)) (hpU : ∀ i, p i ∈ U i)
    (hr : ∀ i e, ¬keep i e → connectedComponentIn (F e) (p i) ⊆ U i) :
    ∃ (δ : ℝ) (V : I → Set X) (M : I → E → Set X),
      0<δ ∧ (∀ i, IsOpen (V i) ∧ p i∈V i ∧ V i ⊆ U i) ∧
      ∀ i e, IsOpen (M i e) ∧ V i ⊆ M i e ∧ M i e ⊆ U i ∧
        (¬keep i e → ∀ a∈M i e, ∀ b∉M i e, ∀ z∈F e, dist a z ≤ δ → dist b z ≤ δ → False) := by
  classical
  have ex i e : ∃ (M : Set X) (r : ℝ), IsOpen M ∧ p i∈M ∧ M ⊆ U i ∧ 0<r ∧
      (¬keep i e → ∀ a∈M, ∀ b∉M, ∀ z∈F e, dist a z ≤ r → dist b z ≤ r → False) := by
    by_cases h : keep i e
    · exact ⟨U i,1,hU i,hpU i,Subset.rfl,zero_lt_one,fun n => (n h).elim⟩
    · obtain ⟨M,r,hM,hp,hsub,hpos,hmask⟩ := cut_of_component (hF e) (hU i) (hpU i) (hr i e h)
      exact ⟨M,r,hM,hp,hsub,hpos,fun _ => hmask⟩
  choose M r hM hp hMU hpos hmask using ex
  obtain ⟨δ,hδ,hδr⟩ := uniform_pos r hpos
  let V i := U i ∩ ⋂ e, M i e
  refine ⟨δ,V,M,hδ,fun i => ⟨(hU i).inter (isOpen_iInter_of_finite (hM i)),⟨hpU i,mem_iInter.mpr (hp i)⟩,
    inter_subset_left⟩,fun i e => ⟨hM i e,fun _ hx => mem_iInter.mp hx.2 e,hMU i e,?_⟩⟩
  exact fun n a ha b hb z hz haz hbz => hmask i e n a ha b hb z hz (haz.trans (hδr i e)) (hbz.trans (hδr i e))

/-- A single metric chart scale works off fixed neighborhoods of the singular sites.
It only uses compactness and the finite upper-semicontinuous comparison property. -/
theorem usc_scale {I J : Type*} [Preorder J] {Q : Set X} (hQ : IsCompact Q) (p : I→X)
    (H : X→J) (regular : J→Prop) (husc : ∀ x ∈ Q, ∀ᶠ y in 𝓝 x, H y ≤ H x)
    (hreg : ∀ x ∈ Q, (∀ i, x ≠ p i) → regular (H x))
    (V : I→Set X) (hV : ∀ i, IsOpen (V i)) (hpV : ∀ i, p i∈V i) :
    ∃ δ>0, ∀ a∈Q, (∀ i, a∉V i) → ∃ x∈Q, regular (H x) ∧
      ∀ y∈ball a δ,H y ≤ H x := by
  let S := Q \ ⋃ i, V i
  have hs : IsCompact S := hQ.diff (isOpen_iUnion hV)
  choose O ho ho' hxO using fun x : S => _root_.eventually_nhds_iff.mp (husc x x.property.1)
  obtain ⟨δ,hδ,hcover⟩ := lebesgue_number_lemma_of_metric hs ho' (fun x hx =>
    mem_iUnion.mpr ⟨(⟨x,hx⟩:S),hxO ⟨_,hx⟩⟩)
  refine ⟨δ,hδ,?_⟩
  intro a ha hav
  obtain ⟨x,hx⟩ := hcover a ⟨ha,fun h => by obtain ⟨i,hi⟩ := mem_iUnion.mp h; exact hav i hi⟩
  refine ⟨x,x.property.1,hreg _ x.property.1 ?_,fun _ hy => ho x _ (hx hy)⟩
  intro i he
  exact x.property.2 (mem_iUnion.mpr ⟨i,he ▸ hpV i⟩)

/-- Open pairwise-disjoint windows about finitely many distinct sites inside an
open region `U`, with a common lower bound on the distance to its complement. -/
theorem windows {I : Type*} [Finite I] (p : I → X) (hinj : Function.Injective p)
    {U : Set X} (hU : IsOpen U) (hp : ∀ i, p i ∈ U) :
    ∃ (δ : ℝ) (W : I → Set X), 0<δ ∧ (∀ i, IsOpen (W i) ∧ p i∈W i) ∧
      Pairwise (Disjoint on W) ∧ ∀ i a, a∈W i → closedBall a δ ⊆ U := by
  obtain ⟨W,hW,hd⟩ := (finite_range p).t2_separation
  choose r hr hS using fun i => Metric.isOpen_iff.mp ((hW (p i)).2.inter hU) (p i) ⟨(hW (p i)).1,hp i⟩
  obtain ⟨δ,hδ,hdδ⟩ := uniform_pos (I := I) (E := Unit) (fun i _ => r i/2) (fun i _ => half_pos (hr i))
  let V i := ball (p i) (r i/2)
  have hsub i : V i ⊆ W (p i) := fun _ ha => (hS i (ball_subset_ball (half_le_self (hr i).le) ha)).1
  refine ⟨δ,V,hδ,fun i => ⟨isOpen_ball,mem_ball_self (half_pos (hr i))⟩,
    fun i j hij => (hd (mem_range_self _) (mem_range_self _) (hinj.ne hij)).mono (hsub i) (hsub j),?_⟩
  intro i a ha z hz
  have h := mem_ball.mp ha
  have h' := mem_closedBall.mp hz
  exact (hS i (mem_ball.mpr (by linarith [dist_triangle z a (p i),hdδ i ()]))).2

/-- All the metric data used by finite-grid localization at once. All sector-sensitive
topology is in the `hcomp` inclusion for discarded edges. `safe` is any open core
containing the singular sites, e.g. the interior of the working square. -/
theorem localization {I E J : Type*} [Finite I] [Finite E] [Preorder J] {Q : Set X}
    (hQ : IsCompact Q) (p : I → X) (hinj : Function.Injective p) (H : X → J) (regular : J → Prop)
    (husc : ∀ x ∈ Q, ∀ᶠ y in 𝓝 x, H y ≤ H x) (hreg : ∀ x ∈ Q, (∀ i,x≠p i) → regular (H x))
    (F : E → Set X) (keep : I → E → Prop) (hF : ∀ e, IsCompact (F e))
    (hcomp : ∀ i e, ¬keep i e → connectedComponentIn (F e) (p i) ⊆ {p i})
    {safe : Set X} (hsafe : IsOpen safe) (hpsafe : ∀ i,p i∈safe) :
    ∃ (δ : ℝ) (V : I → Set X) (M : I → E → Set X), 0<δ ∧
      (∀ i, IsOpen (V i) ∧ p i∈V i) ∧
      (∀ i e, V i ⊆ M i e) ∧ (∀ i j, i≠j → ∀ e, Disjoint (M i e) (V j)) ∧
      (∀ i e a, a∈M i e → closedBall a δ ⊆ safe) ∧
      (∀ i e, ¬keep i e → ∀ a∈M i e, ∀ b∉M i e, ∀ z∈F e, dist a z ≤ δ → dist b z ≤ δ → False) ∧
      ∀ a∈Q,(∀ i, a∉V i) → ∃ x∈Q, regular (H x) ∧ ∀ y∈ball a δ, H y ≤ H x := by
  obtain ⟨d,W,hd,hW,hdis,hmargin⟩ := windows p hinj hsafe hpsafe
  obtain ⟨f,V,M,hf,hV,hM⟩ := cut_family p W F keep hF (fun i => (hW i).1) (fun i => (hW i).2)
    (fun i e n _ ha => (mem_singleton_iff.mp (hcomp i e n ha)) ▸ (hW i).2)
  obtain ⟨g,hg,hmask⟩ := usc_scale hQ p H regular husc hreg V (fun i => (hV i).1) (fun i => (hV i).2.1)
  let δ := min d (min f g)
  have hd' : δ ≤ d := min_le_left ..
  have hf' : δ ≤ f := (min_le_right ..).trans (min_le_left ..)
  have hg' : δ ≤ g := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,V,M,lt_min hd (lt_min hf hg),fun i => ⟨(hV i).1,(hV i).2.1⟩,fun i e => (hM i e).2.1,
    fun i j hij e => (hdis hij).mono (hM i e).2.2.1 (hV j).2.2,
    fun i e a ha => (closedBall_subset_closedBall hd').trans (hmargin i a ((hM i e).2.2.1 ha)),
    fun i e n a ha b hb z hz haz hbz => (hM i e).2.2.2 n a ha b hb z hz (haz.trans hf') (hbz.trans hf'),?_⟩
  intro a ha hav
  obtain ⟨x,hx,hregx,hm⟩ := hmask a ha hav
  exact ⟨x,hx,hregx,fun y hy => hm y (ball_subset_ball hg' hy)⟩

end Cut19
