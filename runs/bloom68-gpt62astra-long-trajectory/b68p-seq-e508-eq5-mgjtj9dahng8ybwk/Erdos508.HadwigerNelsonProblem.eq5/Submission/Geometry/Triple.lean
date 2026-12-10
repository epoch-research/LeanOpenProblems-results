import Submission.Geometry.TripleSquare

/-!
# Triple incidence of closures of open, unit-independent sets

On a large square, cut each closed color trace by unit balls centered in the
corresponding open color. These cuts are clopen *in the trace*: a unit circle
centered in the open set misses its closure. A finite subcover thus lets us
assign side labels continuously on each trace. Three distinct side labels at
one point must come from three distinct original colors.
-/

namespace Erdos508.Geometry
open Set Topology TripleSquare
open scoped unitInterval

/-- A unit edge cannot have one endpoint in an open independent set and the
other in its closure. This does not assert independence of the closure. -/
theorem dist_ne_one_of_mem_closure {U : Set ℂ} (hU : IsOpen U)
    (hind : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1) {x y : ℂ} (hx : x ∈ closure U) (hy : y ∈ U) :
    dist x y ≠ 1 := by
  intro hxy
  have hV : (fun z : ℂ => y - x + z) ⁻¹' U ∈ 𝓝 x :=
    (hU.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hy)
  obtain ⟨z, hz', hz⟩ := mem_closure_iff_nhds.mp hx _ hV
  apply hind z hz (y - x + z) hz'
  rw [dist_add_self_right, ← dist_eq_norm, dist_comm y x, hxy]

/-- Give each point the label of a member of a clopen cover containing it,
using a finite subcover and giving priority to one set at a time. -/
private theorem label_of_clopen_cover {X α : Type*} [TopologicalSpace X] [CompactSpace X]
    (B : α → Set X) (hB : ∀ a, IsClopen (B a)) (cover : ∀ x, ∃ a, x ∈ B a) (label : α → Fin 3) :
    ∃ f : X → Fin 3, Continuous f ∧ ∀ x, ∃ a, x ∈ B a ∧ f x = label a := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover B (fun a => (hB a).isOpen)
    (fun x _ => mem_iUnion.mpr (cover x))
  have select (t : Finset α) : ∃ f : X → Fin 3, Continuous f ∧
      ∀ x, (∃ a ∈ t, x ∈ B a) → ∃ a, x ∈ B a ∧ f x = label a := by
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, continuous_const, by simp⟩
    | insert a t _ ih =>
      obtain ⟨g, hg, hsel⟩ := ih
      refine ⟨fun x => if x ∈ B a then label a else g x, ?_, ?_⟩
      · apply Continuous.if _ continuous_const hg
        change ∀ x ∈ frontier (B a), _ = _
        simp [(hB a).frontier_eq]
      · intro x hx
        by_cases h : x ∈ B a
        · exact ⟨a, h, if_pos h⟩
        · simp only [if_neg h]
          apply hsel x
          obtain ⟨b, hb, hxb⟩ := hx
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (h hxb).elim
          · exact ⟨b, hb, hxb⟩
  obtain ⟨f, hf, hsel⟩ := select s
  refine ⟨f, hf, fun x => hsel x ?_⟩
  obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨a, ha, hx⟩

/-- Parameterization of a square of side four. -/
private noncomputable def squarePoint (p : I × I) : ℂ :=
  Complex.equivRealProdCLM.symm (4 * (p.1 : ℝ), 4 * (p.2 : ℝ))

private theorem continuous_squarePoint : Continuous squarePoint := by unfold squarePoint; fun_prop

private noncomputable def centerLabel (z : ℂ) : Fin 3 :=
  if 2 < z.im then 2 else if z.re < 2 then 0 else 1

/-- An entire unit ball can use its center's label without violating any of
the boundary conditions on the large square. -/
private theorem centerLabel_rule (p : I × I) (z : ℂ) (h : dist (squarePoint p) z < 1) :
    SideRule p (centerLabel z) := by
  rw [dist_eq_norm] at h
  have hr := abs_lt.mp ((Complex.abs_re_le_norm (squarePoint p - z)).trans_lt h)
  have hi := abs_lt.mp ((Complex.abs_im_le_norm (squarePoint p - z)).trans_lt h)
  change -1 < 4 * (p.1 : ℝ) - z.re ∧ 4 * (p.1 : ℝ) - z.re < 1 at hr
  change -1 < 4 * (p.2 : ℝ) - z.im ∧ 4 * (p.2 : ℝ) - z.im < 1 at hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    have hz : z.re < 2 := by simp [hp] at hr; linarith
    by_cases ht : 2 < z.im <;> simp [centerLabel, hz, ht]
  · intro hp
    have hz : ¬ z.re < 2 := by simp [hp] at hr; linarith
    by_cases ht : 2 < z.im <;> simp [centerLabel, hz, ht]
  · intro hp
    have hz : ¬ 2 < z.im := by simp [hp] at hi; linarith
    by_cases hl : z.re < 2 <;> simp [centerLabel, hz, hl]
  · intro hp
    have hz : 2 < z.im := by simp [hp] at hi; linarith
    simp [centerLabel, hz]

private def squareTrace (U : Set ℂ) : Set (I × I) := squarePoint ⁻¹' closure U

private theorem isClosed_squareTrace (U : Set ℂ) : IsClosed (squareTrace U) :=
  isClosed_closure.preimage continuous_squarePoint

private theorem trace_labeling (U : Set ℂ) (hU : IsOpen U)
    (hind : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1) :
    ∃ f : squareTrace U → Fin 3, Continuous f ∧ ∀ p, SideRule p.val (f p) := by
  let : CompactSpace (squareTrace U) := isCompact_iff_compactSpace.mp (isClosed_squareTrace U).isCompact
  let g (p : squareTrace U) := squarePoint p.val
  have hg : Continuous g := continuous_squarePoint.comp continuous_subtype_val
  let B (a : U) : Set (squareTrace U) := g ⁻¹' Metric.ball (a : ℂ) 1
  have hB (a : U) : IsClopen (B a) := by
    refine ⟨?_, Metric.isOpen_ball.preimage hg⟩
    have heq : B a = g ⁻¹' Metric.closedBall (a : ℂ) 1 := by
      ext p
      change dist (g p) (a : ℂ) < 1 ↔ dist (g p) (a : ℂ) ≤ 1
      exact ⟨le_of_lt, fun h => h.lt_of_ne (dist_ne_one_of_mem_closure hU hind p.property a.property)⟩
    rw [heq]
    exact Metric.isClosed_closedBall.preimage hg
  have cover (p : squareTrace U) : ∃ a : U, p ∈ B a := by
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp p.property 1 zero_lt_one
    exact ⟨⟨z, hz⟩, hd⟩
  obtain ⟨f, hf, hlabel⟩ := label_of_clopen_cover B hB cover (fun a => centerLabel a.val)
  refine ⟨f, hf, fun p => ?_⟩
  obtain ⟨a, ha, he⟩ := hlabel p
  rw [he]
  exact centerLabel_rule p.val a.val ha

/-- Five open unit-independent sets whose closures cover the plane have a
point in the closures of three distinct sets. The open sets need not be disjoint. -/
theorem exists_triple_closure (U : Fin 5 → Set ℂ) (hopen : ∀ i, IsOpen (U i))
    (hind : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≠ 1)
    (cover : ∀ x : ℂ, ∃ i, x ∈ closure (U i)) :
    ∃ x : ℂ, ∃ i j k : Fin 5, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      x ∈ closure (U i) ∧ x ∈ closure (U j) ∧ x ∈ closure (U k) := by
  classical
  choose f hf hrule using fun i => trace_labeling (U i) (hopen i) (hind i)
  let piece (i : Fin 5) (a : Fin 3) :=
    (Subtype.val : squareTrace (U i) → I × I) '' {q | f i q = a}
  have hpiece (i : Fin 5) (a : Fin 3) : IsClosed (piece i a) :=
    (isClosed_squareTrace _).isClosedMap_subtype_val _ (isClosed_eq (hf i) continuous_const)
  let A (a : Fin 3) := ⋃ i, piece i a
  have coverA (p : I × I) : ∃ a, p ∈ A a := by
    obtain ⟨i, hi⟩ := cover (squarePoint p)
    let q : squareTrace (U i) := ⟨p, hi⟩
    exact ⟨f i q, mem_iUnion.mpr ⟨i, q, rfl, rfl⟩⟩
  have ruleA (p : I × I) (a : Fin 3) (hp : p ∈ A a) : SideRule p a := by
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.mp hp
    exact (show f i q = a from hq) ▸ hrule i q
  obtain ⟨p, hp⟩ := exists_all_labels A (fun a => isClosed_iUnion_of_finite (hpiece · a)) coverA ruleA
  have named (a : Fin 3) : ∃ i, ∃ h : p ∈ squareTrace (U i), f i ⟨p, h⟩ = a := by
    obtain ⟨i, q, hq, he⟩ := mem_iUnion.mp (hp a)
    subst p
    exact ⟨i, q.property, hq⟩
  obtain ⟨i, hi, fi⟩ := named 0
  obtain ⟨j, hj, fj⟩ := named 1
  obtain ⟨k, hk, fk⟩ := named 2
  refine ⟨squarePoint p, i, j, k, ?_, ?_, ?_, hi, hj, hk⟩ <;> rintro rfl
  · exact (by decide : (0 : Fin 3) ≠ 1) (fi.symm.trans fj)
  · exact (by decide : (1 : Fin 3) ≠ 2) (fj.symm.trans fk)
  · exact (by decide : (0 : Fin 3) ≠ 2) (fi.symm.trans fk)

end Erdos508.Geometry
