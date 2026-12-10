import Submission.HN.TransitionMask

/-! # From the normalized disk seminorm to quantitative vertex cuts

`chart_protocol` supplies the active reachability and cut hypotheses for every
positive radius at most one, with one and the same `beta M α`. It does not
assume a local spanning tree. `separated_mass` applies even when the two sides
omit *many* labels: their active remainder has positive total mass.

The test on the `A` side is the mask of `activePart c x r A`, **not** of `A`.
An absent color can still have positive weight on the disk. Such weights need
not give graph edges and must not contribute to the cut test.
-/

namespace HN.Transition
open MeasureTheory Metric Set Filter Finset
open scoped ENNReal

/-- Uniform-in-subset seminorm hypothesis on one disk. -/
def DiskEnergy (g : Finset Ink → Plane → ℝ) (M : ℝ) (x : Plane) (r : ℝ) : Prop :=
  ∀ A, energy (g A ∘ rescale x r) ≤ ENNReal.ofReal M

/-- Only centers in `Q` are tested, but the disks themselves are full disks. -/
def ChartEnergy (g : Finset Ink → Plane → ℝ) (M : ℝ) (Q : Set Plane) : Prop :=
  ∀ x ∈ Q, ∀ r, 0 < r → r ≤ 1 → DiskEnergy g M x r

noncomputable def activePart (c : Plane → Ink) (x : Plane) (r : ℝ) (A : Finset Ink) : Finset Ink :=
  A.filter (fun a ↦ 0 < colorMass c x r a)

/-- This is definitionally the cut predicate `HN.MedianCut` from `HN.MedianTree`.
Keeping the predicate transparent avoids a dependency on the median module. -/
abbrev Cut (G : SimpleGraph Ink) (m : Ink → ℝ) (α β : ℝ) : Prop :=
  ∀ i (A B : Finset Ink), Disjoint A B → A ∪ B = univ.erase i →
    (∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) →
    α ≤ ∑ a ∈ A, m a → α ≤ ∑ b ∈ B, m b → β ≤ m i

abbrev ReachActive (G : SimpleGraph Ink) (m : Ink → ℝ) : Prop :=
  ∀ a b, 0 < m a → 0 < m b → G.Reachable a b

variable {c : Plane → Ink} {w : Ink → Plane → ℝ} {g : Finset Ink → Plane → ℝ}
  {x : Plane} {r M α : ℝ}

/-- The crossing mask is 1 on actual `A` colors and 0 on actual `B` colors
modulo disk-null sets. No such conclusion is made pointwise on absent colors. -/
theorem mask_on_sides (hf : MaskFamily w g) (hown : ∀ᵐ z ∂volume, w (c z) z = 1)
    (hr : 0 < r) {A B : Finset Ink} (hd : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬(diskGraph c w x r).Adj a b) :
    ∀ᵐ z ∂diskMeasure x r,
      (c z ∈ A → g (activePart c x r A) z = 1) ∧ (c z ∈ B → g (activePart c x r A) z = 0) := by
  let A' := activePart c x r A
  have hx (a b : Ink) : ∀ᵐ z ∂diskMeasure x r,
      a ∈ A' → b ∈ B → 0 < colorMass c x r b → z ∉ overlap w a b := by
    by_cases ha : a ∈ A' <;> [skip; exact ae_of_all _ fun _ h ↦ (ha h).elim]
    by_cases hb : b ∈ B <;> [skip; exact ae_of_all _ fun _ _ h ↦ (hb h).elim]
    by_cases hb' : 0 < colorMass c x r b <;> [skip; exact ae_of_all _ fun _ _ _ h ↦ (hb' h).elim]
    obtain ⟨haA,ha'⟩ := mem_filter.mp ha
    have hn : a ≠ b := fun he ↦ (Finset.disjoint_left.mp hd haA) (he ▸ hb)
    have hz : diskMeasure x r (overlap w a b) = 0 := by
      apply nonpos_iff_eq_zero.mp (not_lt.mp ?_)
      exact fun h ↦ hsep a haA b hb ⟨hn, ha', hb', h⟩
    filter_upwards [compl_mem_ae_iff.mpr hz] with z hz'
    exact fun _ _ _ ↦ hz'
  have hcross := ae_all_iff.mpr (fun a ↦ ae_all_iff.mpr (hx a))
  filter_upwards [hcross, ae_color_active c x hr, ae_restrict_of_ae (s := closedBall x r) hown,
    ae_restrict_of_ae (s := closedBall x r) (hf.laws A')] with z hz hact hcz hlaw
  refine ⟨fun ha ↦ hlaw.2.1 ⟨c z, mem_filter.mpr ⟨ha, hact⟩, hcz⟩, fun hb ↦ hlaw.2.2 ?_⟩
  intro a ha
  apply not_lt.mp
  exact fun hp ↦ hz a (c z) ha hb hact ⟨hp, by rw [hcz]; norm_num⟩

/-- Quantitative cut with arbitrary disjoint sides. `R` need only contain
all *active* labels outside the two sides. In particular `R` may be a
singleton or empty. The tested graph `G` may be any cover supergraph. -/
theorem separated_mass (hc : ∀ i, NullMeasurableSet (color c i) volume) (hf : MaskFamily w g)
    (hown : ∀ᵐ z ∂volume, w (c z) z = 1) (hr : 0 < r) (hM : 0 ≤ M) (hE : DiskEnergy g M x r)
    (hα : 0 < α) {G : SimpleGraph Ink} (hG : diskGraph c w x r ≤ G) {A B R : Finset Ink}
    (hd : Disjoint A B) (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (hR : ∀ j, 0 < colorMass c x r j → j ∉ A → j ∉ B → j ∈ R)
    (hA : α ≤ ∑ a ∈ A, colorMass c x r a) (hB : α ≤ ∑ b ∈ B, colorMass c x r b) :
    beta M α ≤ ∑ j ∈ R, colorMass c x r j := by
  let A' := activePart c x r A
  have hmask := mask_on_sides hf hown hr hd (fun a ha b hb hab ↦ hsep a ha b hb (hG hab))
  change ∀ᵐ z ∂diskMeasure x r, (c z ∈ A → g A' z = 1) ∧ (c z ∈ B → g A' z = 0) at hmask
  rw [sum_colorMass hc] at hA hB ⊢
  have h1 : α ≤ mass {z | g A' z = 1} x r := hA.trans (mass_mono_local (hmask.mono fun _ h ↦ h.1))
  have h0 : α ≤ mass {z | g A' z = 0} x r := hB.trans (mass_mono_local (hmask.mono fun _ h ↦ h.2))
  have hbound := (ae_restrict_of_ae (s := closedBall x r) (hf.laws A')).mono (fun _ h ↦ h.1)
  apply (intermediate_disk_ae (hf.measurable A') x hr hbound hM (hE A') hα h0 h1).trans
  apply mass_mono_local
  filter_upwards [hmask, ae_color_active c x hr] with z h hpos
  intro hz
  exact hR _ hpos (fun ha ↦ hz.2.ne (h.1 ha)) (fun hb ↦ hz.1.ne' (h.2 hb))

/-- General connector criterion: only active labels other than the proposed
connector have to be accounted for by the two separated sides. -/
theorem connector_mass (hc : ∀ i, NullMeasurableSet (color c i) volume) (hf : MaskFamily w g)
    (hown : ∀ᵐ z ∂volume, w (c z) z = 1) (hr : 0 < r) (hM : 0 ≤ M) (hE : DiskEnergy g M x r)
    (hα : 0 < α) {G : SimpleGraph Ink} (hG : diskGraph c w x r ≤ G) {A B : Finset Ink} {i : Ink}
    (hd : Disjoint A B) (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (hcover : ∀ j, 0 < colorMass c x r j → j ≠ i → j ∈ A ∨ j ∈ B)
    (hA : α ≤ ∑ a ∈ A, colorMass c x r a) (hB : α ≤ ∑ b ∈ B, colorMass c x r b) :
    beta M α ≤ colorMass c x r i := by
  simpa using separated_mass hc hf hown hr hM hE hα hG (R := {i}) hd hsep (fun j hj ha hb ↦ by
    apply mem_singleton.mpr; by_contra hn; exact (hcover j hj hn).elim ha hb) hA hB

/-- Active labels are all reachable. Apply the quantitative theorem with a
*disk-dependent* positive α and an empty remainder. Testing only one fixed
α would not suffice to prove connectivity of very light labels. -/
theorem active_reachable (hc : ∀ i, NullMeasurableSet (color c i) volume) (hf : MaskFamily w g)
    (hown : ∀ᵐ z ∂volume, w (c z) z = 1) (hr : 0 < r) (hM : 0 ≤ M) (hE : DiskEnergy g M x r) :
    ReachActive (diskGraph c w x r) (colorMass c x r) := by
  classical
  intro a b ha hb
  by_contra hdis
  let H := diskGraph c w x r
  let m := colorMass c x r
  let A := univ.filter (H.Reachable a)
  let B := (Finset.univ : Finset Ink) \ A
  have hA : a ∈ A := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hB : b ∈ B := mem_sdiff.mpr ⟨mem_univ _, fun h ↦ hdis (mem_filter.mp h).2⟩
  have hsep : ∀ i ∈ A, ∀ j ∈ B, ¬H.Adj i j := by
    intro i hi j hj hij
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans hij.reachable⟩)
  have hα : 0 < min (m a) (m b) := lt_min ha hb
  have hsum (i : Ink) (s : Finset Ink) (hi : i ∈ s) : m i ≤ ∑ j ∈ s, m j :=
    single_le_sum (fun j _ ↦ colorMass_nonneg c x r j) hi
  have hv := separated_mass hc hf hown hr hM hE hα (G := H) le_rfl (R := ∅)
    disjoint_sdiff hsep (fun j _ hja hjb ↦ (hjb (mem_sdiff.mpr ⟨mem_univ _, hja⟩)).elim)
    ((min_le_left ..).trans (hsum a A hA)) ((min_le_right ..).trans (hsum b B hB))
  simpa using (beta_pos M hα).trans_le hv

/-- The graph induced on active labels is genuinely `Connected` (including
nonemptiness); on all of `Ink` it can have inactive isolates. -/
theorem active_connected (hc : ∀ i, NullMeasurableSet (color c i) volume) (hf : MaskFamily w g)
    (hown : ∀ᵐ z ∂volume, w (c z) z = 1) (hr : 0 < r) (hM : 0 ≤ M) (hE : DiskEnergy g M x r) :
    ((diskGraph c w x r).induce {i | 0 < colorMass c x r i}).Connected := by
  let V := {i | 0 < colorMass c x r i}
  have hn : V.Nonempty := by
    by_contra h
    have he (i : Ink) : colorMass c x r i = 0 :=
      (not_lt.mp (fun hp ↦ h ⟨i,hp⟩)).antisymm (colorMass_nonneg _ _ _ _)
    simpa [he] using total_colorMass hc x hr
  have : Nonempty V := hn.to_subtype
  constructor
  intro i j
  obtain ⟨p⟩ := active_reachable hc hf hown hr hM hE i j i.2 j.2
  have hwalk {a b : Ink} (q : (diskGraph c w x r).Walk a b) (ha : a ∈ V) :
      ∀ t ∈ q.support, t ∈ V := by
    induction q with
    | nil => simpa using ha
    | cons hab q ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ha
      · exact ih hab.2.2.1 t ht
  exact ⟨p.induce V (hwalk p i.2)⟩

/-- The exact single-disk output for the median theorem, also valid for
any cover supergraph containing the disk graph. -/
theorem disk_protocol_of_le (hc : ∀ i, NullMeasurableSet (color c i) volume) (hf : MaskFamily w g)
    (hown : ∀ᵐ z ∂volume, w (c z) z = 1) (hr : 0 < r) (hM : 0 ≤ M) (hE : DiskEnergy g M x r)
    (hα : 0 < α) {G : SimpleGraph Ink} (hG : diskGraph c w x r ≤ G) :
    ReachActive G (colorMass c x r) ∧ Cut G (colorMass c x r) α (beta M α) := by
  refine ⟨fun a b ha hb ↦ (active_reachable hc hf hown hr hM hE a b ha hb).mono hG, ?_⟩
  intro i A B hd hpart hsep hA hB
  exact connector_mass hc hf hown hr hM hE hα hG hd hsep (fun j _ hji ↦
    mem_union.mp (hpart ▸ mem_erase.mpr ⟨hji, mem_univ _⟩)) hA hB

theorem disk_protocol (hc : ∀ i, NullMeasurableSet (color c i) volume) (hf : MaskFamily w g)
    (hown : ∀ᵐ z ∂volume, w (c z) z = 1) (hr : 0 < r) (hM : 0 ≤ M) (hE : DiskEnergy g M x r)
    (hα : 0 < α) : ReachActive (diskGraph c w x r) (colorMass c x r) ∧
      Cut (diskGraph c w x r) (colorMass c x r) α (beta M α) :=
  disk_protocol_of_le hc hf hown hr hM hE hα le_rfl

/-- Deletion formulation for *arbitrary endpoint groups*, not necessarily a
partition. If every walk between them in the cover graph hits `i`, take the
union of all components reachable from the first group without `i`. This
uses no acyclicity. -/
theorem mass_of_walk_separator {G : SimpleGraph Ink} {m : Ink → ℝ} {β : ℝ}
    (hcut : Cut G m α β) (hm : ∀ j, 0 ≤ m j) {A B : Finset Ink} {i : Ink}
    (hiA : i ∉ A) (hiB : i ∉ B)
    (hblock : ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, i ∈ p.support)
    (hA : α ≤ ∑ a ∈ A, m a) (hB : α ≤ ∑ b ∈ B, m b) : β ≤ m i := by
  classical
  let E := (Finset.univ : Finset Ink).erase i
  let P := Finset.univ.filter fun j ↦ ∃ a ∈ A, ∃ p : G.Walk a j, i ∉ p.support
  let R := E \ P
  have hPE : P ⊆ E := by
    intro j hj
    obtain ⟨_, _, p, hp⟩ := (mem_filter.mp hj).2
    exact mem_erase.mpr ⟨fun he ↦ hp (he ▸ p.end_mem_support), mem_univ _⟩
  have hAP : A ⊆ P := by
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _, a, ha, .nil, ?_⟩
    simpa only [SimpleGraph.Walk.support_nil, List.mem_singleton] using fun he : i = a ↦ hiA (he ▸ ha)
  have hBR : B ⊆ R := by
    intro b hb
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun he ↦ hiB (he ▸ hb), mem_univ _⟩, ?_⟩
    intro hp
    obtain ⟨a, ha, p, hi⟩ := (mem_filter.mp hp).2
    exact hi (hblock a ha b hb p)
  apply hcut i P R disjoint_sdiff (union_sdiff_of_subset hPE) _
    (hA.trans (sum_le_sum_of_subset_of_nonneg hAP fun j _ _ ↦ hm j))
    (hB.trans (sum_le_sum_of_subset_of_nonneg hBR fun j _ _ ↦ hm j))
  intro a ha b hb hab
  obtain ⟨u,hu,p,hp⟩ := (mem_filter.mp ha).2
  have hb' := mem_sdiff.mp hb
  apply hb'.2 (mem_filter.mpr ⟨mem_univ _, u, hu, p.concat hab, ?_⟩)
  simpa [hp] using (mem_erase.mp hb'.1).1.symm

/-- The original path formulation of f58: on an acyclic cover graph, *every*
vertex of the unique path between heavy endpoint colors has actual disk mass.
The endpoint cases (including a length-zero path) are included. -/
theorem mass_on_forest_path (hc : ∀ i, NullMeasurableSet (color c i) volume) (hf : MaskFamily w g)
    (hown : ∀ᵐ z ∂volume, w (c z) z = 1) (hr : 0 < r) (hM : 0 ≤ M) (hE : DiskEnergy g M x r)
    (hα : 0 < α) {G : SimpleGraph Ink} (hG : diskGraph c w x r ≤ G) (ht : G.IsAcyclic)
    {a b : Ink} (ha : α ≤ colorMass c x r a) (hb : α ≤ colorMass c x r b)
    (p : G.Walk a b) (hp : p.IsPath) {i : Ink} (hi : i ∈ p.support) :
    min α (beta M α) ≤ colorMass c x r i := by
  classical
  by_cases hia : i = a
  · exact (min_le_left ..).trans (hia ▸ ha)
  by_cases hib : i = b
  · exact (min_le_left ..).trans (hib ▸ hb)
  have hcut := (disk_protocol_of_le hc hf hown hr hM hE hα hG).2
  apply (min_le_right ..).trans <| mass_of_walk_separator hcut (colorMass_nonneg c x r) (A := {a}) (B := {b})
    (by simpa using hia) (by simpa using hib) _ (by simpa using ha) (by simpa using hb)
  intro a' ha' b' hb' q
  obtain rfl := mem_singleton.mp ha'
  obtain rfl := mem_singleton.mp hb'
  have he := (ht.subsingleton_path _ _).elim (⟨p, hp⟩ : G.Path _ _) q.toPath
  apply q.support_toPath_subset_support
  rwa [← he]

/-- Uniform constants for an entire chart. The same theorem applies to
`maxMask`, by passing `maxMask_family` instead of `sumMask_family`. -/
theorem chart_protocol_masks (hc : ∀ i, NullMeasurableSet (color c i) volume) (hf : MaskFamily w g)
    (hown : ∀ᵐ z ∂volume, w (c z) z = 1) (hM : 0 ≤ M) {Q : Set Plane} (hE : ChartEnergy g M Q)
    (hα : 0 < α) : 0 < beta M α ∧ ∀ x ∈ Q, ∀ r, 0 < r → r ≤ 1 →
      ReachActive (diskGraph c w x r) (colorMass c x r) ∧
      Cut (diskGraph c w x r) (colorMass c x r) α (beta M α) :=
  ⟨beta_pos M hα, fun x hx r hr h1 ↦ disk_protocol hc hf hown hr hM (hE x hx r hr h1) hα⟩

/-- Measurable coloring and measurable weights: the clipped-sum presentation. -/
theorem chart_protocol (hc : Measurable c) (hm : ∀ i, Measurable (w i))
    (hw : ∀ i, ∀ᵐ z ∂volume, w i z ∈ Set.Icc 0 1) (hown : ∀ᵐ z ∂volume, w (c z) z = 1)
    (hM : 0 ≤ M) {Q : Set Plane} (hE : ChartEnergy (sumMask w) M Q) (hα : 0 < α) :
    0 < beta M α ∧ ∀ x ∈ Q, ∀ r, 0 < r → r ≤ 1 →
      ReachActive (diskGraph c w x r) (colorMass c x r) ∧
      Cut (diskGraph c w x r) (colorMass c x r) α (beta M α) :=
  chart_protocol_masks (fun i ↦ (hc (measurableSet_singleton i)).nullMeasurableSet)
    (sumMask_family hm hw) hown hM hE hα

end HN.Transition
