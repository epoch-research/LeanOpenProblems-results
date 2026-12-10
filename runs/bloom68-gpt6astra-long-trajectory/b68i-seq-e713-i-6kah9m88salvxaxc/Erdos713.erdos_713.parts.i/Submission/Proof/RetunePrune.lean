import Submission.Proof.Gibbs713

/-! An explicit trace of R112's real closed pruning. The supplied product here
is itself constructed by the retuning theorem, never assumed at its entry. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Retune713
open Finset SimpleGraph Gibbs713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Exact physical payment and exact frozen-family closure. `c` is the floor
for L(v)=sum of physical edge loads, not for the single square incidence. -/
theorem exists_paid_closed_pruning_trace (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset (Sym2 V)) (w : SquareWeight G)
    (hpos : ∀ q ∈ allowedSquares G B, 0 < w.weight q)
    (h0 : ∀ q ∈ squares G, q ∉ allowedSquares G B → w.weight q = 0)
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∃ U ⊆ allowedSquares G B,
      allowedSquares (w.restrict U).supportGraph B = U ∧
      w.mass - a * G.edgeFinset.card - c * Fintype.card V / 2 ≤ (w.restrict U).mass ∧
      (∀ e, (w.restrict U).edgeLoad e = 0 ∨ a ≤ (w.restrict U).edgeLoad e) ∧
      (∀ x, (w.restrict U).vertexLoad x = 0 ∨ c ≤ (w.restrict U).vertexLoad x) ∧
      ∃ K ⊆ G.edgeFinset.disjSum (univ : Finset V),
        U = (allowedSquares G B).filter (fun q => ∀ t ∈ K, ¬TriggerInc G q t) ∧
        ∀ t ∈ K, incidenceLoad (TriggerInc G) w.weight U t = 0 := by
  classical
  let A := allowedSquares G B
  let T := G.edgeFinset.disjSum (univ : Finset V)
  have hA : A ⊆ squares G := allowedSquares_subset G B
  have hcost : ∀ t : Trigger V, 0 ≤ triggerCost a c t := by
    intro t
    cases t with
    | inl e => exact ha
    | inr x => exact div_nonneg hc (by norm_num)
  have hs : ∀ q ∈ A, ∀ t, TriggerInc G q t → t ∈ T := by
    intro q _ t ht
    cases t with
    | inl e => simpa [T] using incident_mem_edges ht
    | inr x => simp [T]
  obtain ⟨U,hU,K,hK,hclosed,hpaid,hfloor⟩ := prune_closed_incidence
    (TriggerInc G) w.weight w.nonneg (triggerCost a c) hcost T A hs
  have hUs : U ⊆ squares G := hU.trans hA
  have hmember (q : SquareKey V) : q ∈ U ↔ q ∈ A ∧ ∀ t ∈ K, ¬TriggerInc G q t := by
    simp only [hclosed, mem_filter]
  let v := w.restrict U
  have hel (e : Sym2 V) : v.edgeLoad e = incidenceLoad (TriggerInc G) w.weight U (.inl e) :=
    w.restrict_edgeLoad U hUs e
  have hvm (x : V) : v.vertexMass x = incidenceLoad (TriggerInc G) w.weight U (.inr x) :=
    w.restrict_vertexMass U hUs x
  have hfired (t : Trigger V) (ht : t ∈ K) : incidenceLoad (TriggerInc G) w.weight U t = 0 := by
    apply sum_eq_zero
    intro q hq
    have hn := ((hmember q).mp hq).2 t ht
    exact if_neg hn
  have hclose : allowedSquares v.supportGraph B = U := by
    ext q
    constructor
    · intro hq
      have hj := (mem_allowedSquares _ _ _).mp hq
      have hg : q ∈ squares G := squares_mono v.supportGraph_le hj.1
      have ha : q ∈ A := mem_allowedSquares G B q |>.mpr ⟨hg,hj.2⟩
      apply (hmember q).mpr
      refine ⟨ha,?_⟩
      intro t ht hi
      have hz := hfired t ht
      cases t with
      | inl e =>
        have hp : 0 < v.edgeLoad e := v.incident_support_pos
          ((incident_subgraph_iff v.supportGraph_le hj.1 e).mpr hi)
        rw [hel, hz] at hp
        exact lt_irrefl 0 hp
      | inr x =>
        have hp : 0 < v.vertexMass x := v.vertex_support_pos hj.1 hi
        rw [hvm,hz] at hp
        exact lt_irrefl 0 hp
    · intro hq
      have hp : 0 < v.weight q := by simpa [v,SquareWeight.restrict,hq] using hpos q (hU hq)
      exact mem_allowedSquares _ B q |>.mpr ⟨v.positive_mem_squares_support (hUs hq) hp,
        ((mem_allowedSquares _ _ _).mp (hU hq)).2⟩
  have hm : w.mass = ∑ q ∈ A, w.weight q := by
    unfold SquareWeight.mass
    exact (sum_subset hA h0).symm
  have hbill : (∑ t ∈ T, triggerCost a c t) = a * G.edgeFinset.card + c * Fintype.card V / 2 := by
    rw [Finset.sum_disjSum]
    simp only [triggerCost, sum_const, card_univ, nsmul_eq_mul]
    ring
  refine ⟨U,hU,hclose,?_,?_,?_,K,hK,(by ext q; rw [hclosed]; simp only [mem_filter]; rfl),hfired⟩
  · rw [w.restrict_mass U hUs, hm]
    rw [hbill] at hpaid
    linarith
  · intro e
    simpa only [← hel, triggerCost] using hfloor (.inl e)
  · intro x
    rcases hfloor (.inr x) with hz | hlo
    · left
      rw [v.vertexLoad_eq_twice, hvm, hz, mul_zero]
    · right
      have hl : c / 2 ≤ v.vertexMass x := by rw [hvm]; exact hlo
      rw [v.vertexLoad_eq_twice]
      linarith


structure ClosedTrace {G : SimpleGraph V} {B : Finset (Sym2 V)} {b a c : ℝ}
    {w0 : SquareWeight G} (p : ActualProduct G (allowedSquares G B) b w0)
    (R : NormalizedResidual G B b w0 a c) where
  family : Finset (SquareKey V)
  subset : family ⊆ allowedSquares G B
  closed : allowedSquares (p.pack.restrict family).supportGraph B = family
  host_eq : R.host = (p.pack.restrict family).supportGraph
  weight_eq : ∀ q, R.pack.weight q = (p.pack.restrict family).weight q
  fired : Finset (Trigger V)
  fired_subset : fired ⊆ G.edgeFinset.disjSum (univ : Finset V)
  family_eq : family = (allowedSquares G B).filter (fun q => ∀ t ∈ fired, ¬TriggerInc G q t)
  fired_zero : ∀ t ∈ fired, incidenceLoad (TriggerInc G) p.pack.weight family t = 0
  paid : p.pack.mass - a*G.edgeFinset.card - c*Fintype.card V/2 ≤ R.pack.mass

/-- Strengthens the already proved R112 endpoint only by retaining its actual
finite pruning family and its bill against the INTERMEDIATE product mass. -/
theorem exists_residual_with_trace {G : SimpleGraph V} {B : Finset (Sym2 V)}
    {b : ℝ} {w0 : SquareWeight G} (p : ActualProduct G (allowedSquares G B) b w0)
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∃ R : NormalizedResidual G B b w0 a c, R.factor = p.factor ∧ Nonempty (ClosedTrace p R) := by
  obtain ⟨U,hU,hclosed,hpaid,he,hv,K,hK,hfamily,hzero⟩ := exists_paid_closed_pruning_trace G B p.pack p.positive
    (fun q _ hn => p.off_family q hn) a c ha hc
  let v := p.pack.restrict U
  have hUs : U ⊆ squares G := hU.trans (allowedSquares_subset G B)
  have hweight (q : SquareKey V) (hq : q ∈ U) : v.weight q = p.pack.weight q := by
    simp [v,SquareWeight.restrict,hq]
  let R : NormalizedResidual G B b w0 a c := {
    host := v.supportGraph
    host_le := v.supportGraph_le
    pack := v.onSupport
    factor := p.factor
    factor_pos := p.factor_pos
    factor_le_one := p.factor_le_one
    product := by
      intro q hq
      have hu : q ∈ U := hclosed ▸ hq
      rw [SquareWeight.onSupport_weight,hweight q hu,
        squareEdges_subgraph v.supportGraph_le ((mem_allowedSquares _ _ _).mp hq).1]
      exact p.product q (hU hu)
    positive := by
      intro q hq
      have hu : q ∈ U := hclosed ▸ hq
      rw [SquareWeight.onSupport_weight,hweight q hu]
      exact p.positive q (hU hu)
    cap := fun q => (p.pack.restrict_le U q).trans (p.cap q)
    off_family := by
      intro q hn
      have hu : q ∉ U := fun hu => hn (hclosed.symm ▸ hu)
      simp [v,SquareWeight.onSupport_weight,SquareWeight.restrict,hu]
    budget := by
      intro e
      rw [SquareWeight.onSupport_edgeLoad]
      exact (p.pack.edgeLoad_mono (fun q => p.pack.restrict_le U q) e).trans (p.budget e)
    edge_floor := by
      intro e hp
      rw [SquareWeight.onSupport_edgeLoad] at hp ⊢
      exact (he e).resolve_left (ne_of_gt hp)
    vertex_floor := by
      intro x hp
      rw [SquareWeight.onSupport_vertexLoad] at hp ⊢
      exact (hv x).resolve_left (ne_of_gt hp)
    host_support := by
      intro x y
      rw [SquareWeight.onSupport_load]
      rfl
    mass_paid := by
      rw [SquareWeight.onSupport_mass]
      linarith [p.quarter_mass] }
  refine ⟨R,rfl,⟨⟨U,hU,hclosed,rfl,fun _ => rfl,K,hK,hfamily,hzero,?_⟩⟩⟩
  change p.pack.mass-a*G.edgeFinset.card-c*Fintype.card V/2 ≤ v.onSupport.mass
  rw [SquareWeight.onSupport_mass]
  exact hpaid

end
end Retune713
