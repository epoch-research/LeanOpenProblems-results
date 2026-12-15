import Submission.TopoLocal

/-!
# The joint support of all fluxes

Neutrality is simultaneous for all weights. An exact germ implies neutrality
in the interior, hence the joint support there is countable. At an isolated
point of the support we can test the smaller link graph: pairs not in the link
can be cut off componentwise. This changes the weight, which explains the need
for simultaneous neutrality.
-/

noncomputable section
open Set Filter Topology
namespace HN.Topo.Lab

variable (D : Lab)

def Neutral (x : ℂ) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ w, D.Valid w → D.Null w U

lemma open_neutral : IsOpen {x | D.Neutral x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨U, ho, hx, h⟩
  filter_upwards [ho.mem_nhds hx] with _ hz using ⟨U, ho, hz, h⟩

lemma germ_near (x : ℂ) : ∀ᶠ z in 𝓝 x, ∀ i j, z ∈ D.S i → z ∈ D.S j →
    z ∉ triple D.S → germ D.S x i j := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases h : germ D.S x i j
  · exact Eventually.of_forall fun _ _ _ _ ↦ h
  have hm : x ∈ (closure ((D.S i ∩ D.S j) \ triple D.S))ᶜ := h
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hm] with z hz hi hj ht
  exact (hz (subset_closure ⟨⟨hi, hj⟩, ht⟩)).elim

/-- In a fixed neighborhood of `x`, all pure edges are germ edges at `x`.
For each weight we can then subdivide until it is constant on relevant pairs. -/
theorem neutral_of_germ {x : ℂ} (hi : x ∈ inside) (hg : Exact (germ D.S x)) :
    D.Neutral x := by
  obtain ⟨U, hs, ho, hx⟩ := mem_nhds_iff.mp (inter_mem (open_inside.mem_nhds hi) (D.germ_near x))
  refine ⟨U, ho, hx, ?_⟩
  intro w hw
  apply hw.glue
  intro y hy ht
  obtain ⟨p, hp⟩ := hg (w y) (hw.skew y)
  obtain ⟨V, hV, hv, hyV⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hy) (hw.stay_on ht.1))
  refine ⟨V, hv, hyV, hw.null_off_triple hv (fun _ hz ↦ (hs (hV hz).1).1) p ?_⟩
  intro z hz hn i j hi hj
  exact ((hV hz).2 i j hi hj).trans (hp i j ((hs (hV hz).1).2 i j hi hj hn))

variable {D} {w : Weights} {x : ℂ}

lemma Neutral.near_null (hx : D.Neutral x) (hw : D.Valid w) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ D.Null w U := by
  obtain ⟨U, ho, hU, h⟩ := hx
  exact ⟨U, ho, hU, h w hw⟩

lemma Valid.vanish_neutral (hw : D.Valid w) {f : ℂ → ℤ} (hf : D.Cut f)
    (h : ∀ x ∈ D.spot f, D.Neutral x) : D.Vanishes w f :=
  hw.glue (U := D.spot f) (fun y hy _ ↦ (h y hy).near_null hw) f hf Subset.rfl

/-- For a missing link, the component through `x` in the compact pairwise
intersection is trivial (or empty), so it can be cut off arbitrarily closely. -/
private lemma link_cut (D : Lab) {V : Set ℂ} (ho : IsOpen V) (hv : x ∈ V) (i j : C) :
    ∃ r : ℂ → ℤ,
      (∀ z ∈ square, z ∈ D.S i → z ∈ D.S j → Steady r z) ∧
      (∀ z ∉ V, r z = 0) ∧ (¬ link D.S x i j → r x = 1) := by
  by_cases h : link D.S x i j
  · exact ⟨fun _ ↦ 0, fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ rfl,
      fun _ _ ↦ rfl, fun hn ↦ (hn h).elim⟩
  have hk := compact_square.inter_right ((D.closed i).inter (D.closed j))
  obtain ⟨r, hr, hr₁, hr₀⟩ := cutoff hk (isClosed_singleton (x := x)) ho
    (singleton_subset_iff.mpr hv) (by
      intro L hc hs z hz hzx y hy
      have he : z = x := hzx
      subst z
      by_cases hyx : y = x
      · exact hyx.symm ▸ hv
      · exact (h ⟨L, hc, fun _ ht ↦ (hs ht).2, hz, y, hy, hyx⟩).elim)
  exact ⟨r, fun z hz hi hj ↦ hr z ⟨hz, hi, hj⟩,
    fun z hz ↦ (hr₀ z hz).self_of_nhds, fun _ ↦ hr₁ x (mem_singleton _)⟩

/-- Remove a weight supported in `V` so that what is left is a gradient at `x`. -/
lemma Valid.split_link (hw : D.Valid w) (hl : Exact (link D.S x))
    {V : Set ℂ} (ho : IsOpen V) (hv : x ∈ V) :
    ∃ u : Weights, D.Valid u ∧ (∀ z ∉ V, ∀ i j, u z i j = 0) ∧
      ∃ p, D.Gradient (w - u) x p := by
  obtain ⟨p, hp⟩ := hl (w x) (hw.skew x)
  let d := fun i j ↦ w x i j - (p j - p i)
  have hd (i j : C) : d i j = -d j i := by
    unfold d
    rw [hw.skew x i j]
    ring
  have hd₀ (i j : C) (h : link D.S x i j) : d i j = 0 := sub_eq_zero.mpr (hp i j h)
  choose r hr hr₀ hr₁ using D.link_cut ho hv
  let u : Weights := fun z i j ↦ d i j * (r i j z * r j i z)
  refine ⟨u, ?_, ?_, p, ?_⟩
  · constructor
    · intro z i j
      unfold u
      rw [hd i j]
      ring
    · intro z hz i j hi hj
      have hc : Steady (fun _ ↦ d i j) z := Eventually.of_forall fun _ ↦ rfl
      exact hc.mul ((hr i j z hz hi hj).mul (hr j i z hz hj hi))
  · intro z hz i j
    simp only [u, hr₀ i j z hz, zero_mul, mul_zero]
  · intro i j _ _
    change w x i j - d i j * (r i j x * r j i x) = p j - p i
    by_cases h : d i j = 0
    · rw [h, zero_mul, sub_zero]
      exact sub_eq_zero.mp h
    have h₁ : ¬ link D.S x i j := fun hl ↦ h (hd₀ i j hl)
    have h₂ : ¬ link D.S x j i := fun hl ↦ h (by rw [hd i j, hd₀ j i hl, neg_zero])
    rw [hr₁ i j h₁, hr₁ j i h₂]
    unfold d
    ring

/-- An isolated nonneutral point must have a nonexact link. -/
theorem neutral_of_isolated (ht : x ∈ D.T) (hi : x ∈ inside) (hl : Exact (link D.S x))
    (h : ∀ᶠ y in 𝓝 x, y ∈ D.T → y ≠ x → D.Neutral y) : D.Neutral x := by
  obtain ⟨U, hs, ho, hx⟩ := mem_nhds_iff.mp (inter_mem (open_inside.mem_nhds hi) h)
  refine ⟨U, ho, hx, ?_⟩
  intro w hw
  apply hw.truncate ho
  intro f hf hf₀
  obtain ⟨u, hu, hu₀, p, hp⟩ := hw.split_link hl (isOpen_steady f) (hf x ht)
  apply Vanishes.of_sub_weight (u := u)
  · have hr := hw.sub hu
    have hn : D.Null (w - u) U := by
      apply hr.glue
      intro y hy hyt
      by_cases he : y = x
      · subst y; exact hr.null_near_gradient ht.1 hp
      · exact ((hs hy).2 hyt he).near_null hr
    apply hn _ hf
    intro y hy
    by_contra hn
    exact hy.2 (hf₀ y hn).self_of_nhds
  · have hb : ∀ z ∉ inside, f z = 0 :=
      fun z hz ↦ (hf₀ z (fun hU ↦ hz (hs hU).1)).self_of_nhds
    apply hu.vanish_jump hb (fun _ ↦ 0)
    intro z _ hn i j _ _
    exact (hu₀ z hn i j).trans (sub_self _).symm

/-- A nonzero interior flux forces a failure of exactness for a link. -/
theorem Valid.exists_bad_link (hw : D.Valid w) {f : ℂ → ℤ} (hf : D.Cut f)
    (hs : D.spot f ⊆ inside) (hn : ¬ D.Vanishes w f)
    (rare : Set.Countable {x | ¬ Exact (germ D.S x)}) : ∃ x, ¬ Exact (link D.S x) := by
  let B := D.spot f ∩ {x | D.Neutral x}ᶜ
  have hb : IsCompact B := hf.compact_spot.inter_right D.open_neutral.isClosed_compl
  have hc : B.Countable := rare.mono fun _ hx he ↦ hx.2 (D.neutral_of_germ (hs hx.1) he)
  have hne : B.Nonempty := by
    by_contra he
    apply hn
    apply hw.vanish_neutral hf
    intro z hz
    by_contra hz'
    exact he ⟨z, hz, hz'⟩
  obtain ⟨z, hz, hi⟩ := isolated_in_compact hb hc hne
  refine ⟨z, fun hl ↦ hz.2 (neutral_of_isolated hz.1.1 (hs hz.1) hl ?_)⟩
  filter_upwards [hi, hf z hz.1.1] with y hy hfy ht hne'
  by_contra h
  exact hne' (hy ⟨⟨ht, hfy ▸ hz.1.2⟩, h⟩)

end HN.Topo.Lab
