import Submission.ArcPlane
import Submission.CurvePalette

/-! # Finite physical sites on regular plane graphs

A linear projection with a two-sided inverse on the relevant loci transports an
`ArcPlane.Family` to `CurvePalette.Arcs`. Strip indices are the actual wall subtype,
and only nonexceptional projected sample points supply site times. The construction
uses no ambient dimension, field-model, or intersection-budget hypothesis.
-/

namespace Erdos1083.GraphSites

open ArcTopology ArcPlane CurvePalette Set
open scoped BigOperators

noncomputable section

variable {f : Poly} {S : Finset Plane}

/-- Parameter values of the nonexceptional observations on a closed graph interval. -/
def siteTimes (C : Family f S) (w : C.walls) : Finset ℝ :=
  (S.image Prod.fst).filter fun t ↦ t ∈ Icc w.val.1 (C.point w).1 ∧
    (t, C.graph w t) ∉ C.bad ∧ (t, C.graph w t) ∈ S

lemma mem_siteTimes {C : Family f S} {w : C.walls} {t : ℝ} :
    t ∈ siteTimes C w ↔ t ∈ Icc w.val.1 (C.point w).1 ∧
      (t, C.graph w t) ∉ C.bad ∧ (t, C.graph w t) ∈ S := by
  constructor
  · exact fun h ↦ (Finset.mem_filter.mp h).2
  · exact fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Prod.fst h.2.2, h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Form the lifted arcs. The right inverse is needed on the full regular graph, not
only at the finite observations: `Arcs.joint` refers to the full closed intervals. -/
def liftedArcs (project : E →ₗ[ℝ] Plane) (lift : Plane → E) (C : Family f S)
    (hr : ∀ z ∈ Z f, ev (dy f) z ≠ 0 → project (lift z) = z) : Arcs C.walls E where
  strips := Finset.univ
  domain := fun w ↦ Icc w.val.1 (C.point w).1
  site := siteTimes C
  point := fun w t ↦ lift (t, C.graph w t)
  ord := fun _ _ ↦ ordConnected_Icc
  inside := fun _ _ _ ht ↦ (mem_siteTimes.mp ht).1
  joint := by
    intro a _ b _ u hu v hv he
    have h := (hr _ (C.trace a u hu) (C.regular a u hu)).symm.trans <|
      (congrArg project he).trans (hr _ (C.trace b v hv) (C.regular b v hv))
    have huv : u = v := congrArg Prod.fst h
    subst v
    exact ⟨C.disjoint a b u hu hv (congrArg Prod.snd h), rfl⟩

/-- Sampling comes from the physical set itself; reconstruction on `Q` prevents a
second physical point over the same planar observation. -/
lemma sample_mem {Q : Finset E} {project : E →ₗ[ℝ] Plane} {lift : Plane → E}
    (C : Family f (Q.image project)) (hQ : ∀ q ∈ Q, lift (project q) = q)
    {w : C.walls} {t : ℝ} (ht : t ∈ siteTimes C w) : lift (t, C.graph w t) ∈ Q := by
  obtain ⟨q, hq, he⟩ := Finset.mem_image.mp (mem_siteTimes.mp ht).2.2
  rwa [← he, hQ q hq]

lemma carrier_subset (project : E →ₗ[ℝ] Plane) (lift : Plane → E) (C : Family f S)
    (hr : ∀ z ∈ Z f, ev (dy f) z ≠ 0 → project (lift z) = z) :
    (liftedArcs project lift C hr).carrier ⊆ lift '' {z | z ∈ Z f ∧ ev (dy f) z ≠ 0} := by
  rintro _ ⟨w, _, t, ht, rfl⟩
  exact ⟨(t, C.graph w t), ⟨C.trace w t ht, C.regular w t ht⟩, rfl⟩

/-- Continuity on the regular locus suffices for continuity along every strip. -/
lemma continuousOn_graph {Y : Type*} [TopologicalSpace Y] {lift : Plane → Y} (C : Family f S)
    (hl : ContinuousOn lift {z | z ∈ Z f ∧ ev (dy f) z ≠ 0}) (w : C.walls) :
    ContinuousOn (fun t ↦ lift (t, C.graph w t)) (Icc w.val.1 (C.point w).1) :=
  hl.comp (continuousOn_id.prodMk (C.cont w)) fun t ht ↦ ⟨C.trace w t ht, C.regular w t ht⟩

/-- Three collinear physical points whose first two projected abscissas differ lie,
after projection, on the graph of a single affine function. No injectivity of the
ambient linear map is needed. -/
private lemma projected_line (project : E →ₗ[ℝ] Plane) {p q r : E}
    (hne : (project p).1 ≠ (project q).1) (hc : Collinear ℝ ({p, q, r} : Set E)) :
    ∃ m k : ℝ, (project p).2 = m * (project p).1 + k ∧
      (project q).2 = m * (project q).1 + k ∧ (project r).2 = m * (project r).1 + k := by
  have hpq : p ≠ q := fun h ↦ hne (congrArg (fun x ↦ (project x).1) h)
  have hh := hc.mem_affineSpan_of_mem_of_ne (p₃ := r) (by simp) (by simp) (by simp) hpq
  obtain ⟨c, he⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hh
  have h := (project.toAffineMap.apply_lineMap p q c).symm.trans (congrArg project he)
  have hx : c * ((project q).1 - (project p).1) + (project p).1 = (project r).1 := congrArg Prod.fst h
  have hy : c * ((project q).2 - (project p).2) + (project p).2 = (project r).2 := congrArg Prod.snd h
  let m := ((project q).2 - (project p).2) / ((project q).1 - (project p).1)
  have hm : m * ((project q).1 - (project p).1) = (project q).2 - (project p).2 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)
  refine ⟨m, (project p).2 - m * (project p).1, by ring, ?_, ?_⟩
  · linarith only [hm]
  · rw [← hy, ← hm, ← hx]
    ring

/-- Use the *same* affine line in all six possible orderings. This sorts only the
abscissas; no order is imposed on the ambient physical space. -/
private lemma no_line (C : Family f S) (w : C.walls) {a b c m k : ℝ}
    (ha : a ∈ Icc w.val.1 (C.point w).1) (hb : b ∈ Icc w.val.1 (C.point w).1)
    (hc : c ∈ Icc w.val.1 (C.point w).1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ea : C.graph w a = m * a + k) (eb : C.graph w b = m * b + k)
    (ec : C.graph w c = m * c + k) : False := by
  have N (x y z : ℝ) := C.noncollinear w x y z m k
  rcases lt_or_gt_of_ne hab with ab | ba
  · rcases lt_or_gt_of_ne hbc with bc | cb
    · exact N a b c ha.1 ab bc hc.2 ea eb ec
    · rcases lt_or_gt_of_ne hac with ac | ca
      · exact N a c b ha.1 ac cb hb.2 ea ec eb
      · exact N c a b hc.1 ca ab hb.2 ec ea eb
  · rcases lt_or_gt_of_ne hac with ac | ca
    · exact N b a c hb.1 ba ac hc.2 eb ea ec
    · rcases lt_or_gt_of_ne hbc with bc | cb
      · exact N b c a hb.1 bc ca ha.2 eb ec ea
      · exact N c b a hc.1 cb ba ha.2 ec eb ea

/-- Noncollinearity holds on the entire lifted graph interval, not just on the sample. -/
lemma lift_not_collinear (project : E →ₗ[ℝ] Plane) (lift : Plane → E) (C : Family f S)
    (hr : ∀ z ∈ Z f, ev (dy f) z ≠ 0 → project (lift z) = z) (w : C.walls) {a b c : ℝ}
    (ha : a ∈ Icc w.val.1 (C.point w).1) (hb : b ∈ Icc w.val.1 (C.point w).1)
    (hc : c ∈ Icc w.val.1 (C.point w).1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({lift (a, C.graph w a), lift (b, C.graph w b), lift (c, C.graph w c)} : Set E) := by
  intro h
  have pa := hr _ (C.trace w a ha) (C.regular w a ha)
  have pb := hr _ (C.trace w b hb) (C.regular w b hb)
  have pc := hr _ (C.trace w c hc) (C.regular w c hc)
  have hne : (project (lift (a, C.graph w a))).1 ≠ (project (lift (b, C.graph w b))).1 := by
    rwa [pa, pb]
  obtain ⟨m, k, ea, eb, ec⟩ := projected_line project hne h
  rw [pa] at ea
  rw [pb] at eb
  rw [pc] at ec
  exact no_line C w ha hb hc hab hac hbc ea eb ec

/-- Encode every planar observation by its bad-point tag or by a wall and one of its
selected times. Reading either tag reconstructs the observation, proving injectivity. -/
lemma card_le_bad_add_sites (C : Family f S) :
    S.card ≤ C.bad.card + ∑ w : C.walls, (siteTimes C w).card := by
  classical
  let Tag := ↥C.bad ⊕ (Σ w : C.walls, ↥(siteTimes C w))
  let read : Tag → Plane := Sum.elim Subtype.val fun s ↦ (s.2.val, C.graph s.1 s.2.val)
  have tag (z : S) : ∃ b : Tag, read b = z.val := by
    by_cases hz : z.val ∈ C.bad
    · exact ⟨Sum.inl ⟨z.val, hz⟩, rfl⟩
    · obtain ⟨w, hi, hg⟩ := C.cover z.val z.property hz
      have he : (z.val.1, C.graph w z.val.1) = z.val := Prod.ext rfl hg
      have ht : z.val.1 ∈ siteTimes C w := mem_siteTimes.mpr
        ⟨Ioc_subset_Icc_self hi, by rwa [he], by rw [he]; exact z.property⟩
      exact ⟨Sum.inr ⟨w, ⟨z.val.1, ht⟩⟩, he⟩
  let encode (z : S) : Tag := (tag z).choose
  have decode (z : S) : read (encode z) = z.val := (tag z).choose_spec
  have hinj : Function.Injective encode := fun a b he ↦ Subtype.ext
    ((decode a).symm.trans ((congrArg read he).trans (decode b)))
  simpa only [Tag, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe] using
    Fintype.card_le_of_injective encode hinj

/-- The exact palette hypotheses and accounting for the physical realization. -/
structure Properties (Q : Finset E) (project : E →ₗ[ℝ] Plane) (lift : Plane → E)
    (C : Family f (Q.image project)) (D : Arcs C.walls E) : Prop where
  strips_eq : D.strips = Finset.univ
  domain_eq : ∀ w, D.domain w = Icc w.val.1 (C.point w).1
  point_eq : ∀ w t, D.point w t = lift (t, C.graph w t)
  site_iff : ∀ w t, t ∈ D.site w ↔ t ∈ Icc w.val.1 (C.point w).1 ∧
    (t, C.graph w t) ∉ C.bad ∧ ∃ q ∈ Q, project q = (t, C.graph w t)
  hc : ∀ w ∈ D.strips, ContinuousOn (D.point w) (D.domain w)
  hs : ∀ w ∈ D.strips, ∀ t ∈ D.site w, D.point w t ∈ Q
  hn : ∀ w ∈ D.strips, ∀ t ∈ D.site w, ∀ u ∈ D.site w, ∀ v ∈ D.site w, t ≠ u → t ≠ v → u ≠ v →
    ¬ Collinear ℝ ({D.point w t, D.point w u, D.point w v} : Set E)
  hjoint : ∀ a ∈ D.strips, ∀ b ∈ D.strips, ∀ u ∈ D.domain a, ∀ v ∈ D.domain b,
    D.point a u = D.point b v → a = b ∧ u = v
  carrier_subset : D.carrier ⊆ lift '' {z | z ∈ Z f ∧ ev (dy f) z ≠ 0}
  strips_card : D.strips.card = C.walls.card
  count : Q.card ≤ C.bad.card + ∑ w ∈ D.strips, (D.site w).card

/-- Realize a covered finite sample as disjoint physical arcs. This version takes
continuity only on the given closed graphs, as supplied by the plane-model interface. -/
theorem graphSites (Q : Finset E) (project : E →ₗ[ℝ] Plane) (lift : Plane → E)
    (C : Family f (Q.image project)) (hQ : ∀ q ∈ Q, lift (project q) = q)
    (hr : ∀ z ∈ Z f, ev (dy f) z ≠ 0 → project (lift z) = z)
    (hcont : ∀ w, ContinuousOn (fun t ↦ lift (t, C.graph w t)) (Icc w.val.1 (C.point w).1)) :
    ∃ D : Arcs C.walls E, Properties Q project lift C D := by
  let D := liftedArcs project lift C hr
  have hi : Set.InjOn project (Q : Set E) :=
    (show Set.LeftInvOn lift project (Q : Set E) from fun q hq ↦ hQ q hq).injOn
  refine ⟨D, {
    strips_eq := rfl
    domain_eq := fun _ ↦ rfl
    point_eq := fun _ _ ↦ rfl
    site_iff := ?_
    hc := fun w _ ↦ hcont w
    hs := fun _ _ _ ht ↦ sample_mem C hQ ht
    hn := fun w hw _ ht _ hu _ hv ↦ lift_not_collinear project lift C hr w
      (D.inside w hw ht) (D.inside w hw hu) (D.inside w hw hv)
    hjoint := D.joint
    carrier_subset := carrier_subset project lift C hr
    strips_card := ?_
    count := (Finset.card_image_of_injOn hi).symm.le.trans (card_le_bad_add_sites C) }⟩
  · intro w t
    change t ∈ siteTimes C w ↔ _
    rw [mem_siteTimes, Finset.mem_image]
  · change (Finset.univ : Finset C.walls).card = C.walls.card
    rw [Finset.card_univ, Fintype.card_coe]

/-- Variant of `graphSites` accepting continuity of the lift on its regular locus. -/
theorem graphSites_of_continuousOn (Q : Finset E) (project : E →ₗ[ℝ] Plane) (lift : Plane → E)
    (C : Family f (Q.image project)) (hQ : ∀ q ∈ Q, lift (project q) = q)
    (hr : ∀ z ∈ Z f, ev (dy f) z ≠ 0 → project (lift z) = z)
    (hcont : ContinuousOn lift {z | z ∈ Z f ∧ ev (dy f) z ≠ 0}) :
    ∃ D : Arcs C.walls E, Properties Q project lift C D :=
  graphSites Q project lift C hQ hr (continuousOn_graph C hcont)

end
end Erdos1083.GraphSites
