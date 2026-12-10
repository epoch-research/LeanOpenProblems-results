import Submission.E713.PortLift

/-! # A capped, `J`-free support

After degree trimming, isolate every non-ready label. An edge lost in this
second step meets that exceptional set `B`, so at most `4 * |B| * √m` darts
are lost. Since `|B|/m → 0`, the normalized density is unchanged.
The pins of a hypothetical surviving layout are placed in the *first* trim,
where its hubs are ready, not in the graph after isolation.
-/

open Filter Finset SimpleGraph
open scoped BigOperators Topology

noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]

open Classical in
private def incidentEdges (G : SimpleGraph V) (s : Finset V) : Finset (Sym2 V) :=
  s.biUnion (fun v => G.incidenceFinset v)

/-- Keep the vertex type unchanged, deleting all edges incident with `s`. -/
private def isolate (G : SimpleGraph V) (s : Finset V) : SimpleGraph V :=
  G.deleteEdges (incidentEdges G s)

private theorem isolate_le (G : SimpleGraph V) (s : Finset V) : isolate G s ≤ G :=
  G.deleteEdges_le _

private theorem outside_of_isolate_adj {G : SimpleGraph V} {s : Finset V} {v w : V}
    (h : (isolate G s).Adj v w) : v ∉ s := by
  classical
  have ⟨hadj, hkeep⟩ := deleteEdges_adj.mp h
  intro hv
  apply hkeep
  exact mem_biUnion.mpr ⟨v, hv,
    (G.mem_incidenceFinset ..).mpr (G.mk'_mem_incidenceSet_left_iff.mpr hadj)⟩

open Classical in
/-- At most `s.card * Δ` undirected edges, hence twice as many darts, are lost. -/
private theorem isolate_loss_le (G : SimpleGraph V) (s : Finset V) (Δ : ℝ)
    (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    (Darts G : ℝ) - Darts (isolate G s) ≤ 2 * s.card * Δ := by
  let E := incidentEdges G s
  have hE : E.card ≤ ∑ v ∈ s, G.degree v := by
    simpa only [E, incidentEdges, card_incidenceFinset_eq_degree] using
      (card_biUnion_le (s := s) (t := fun v => G.incidenceFinset v))
  have hcap : (E.card : ℝ) ≤ s.card * Δ := calc
    _ ≤ ∑ v ∈ s, (G.degree v : ℝ) := by exact_mod_cast hE
    _ ≤ ∑ _v ∈ s, Δ := sum_le_sum fun v _ => hΔ v
    _ = _ := by simp
  have he : G.edgeFinset.card ≤ (isolate G s).edgeFinset.card + E.card := by
    rw [isolate, edgeFinset_deleteEdges]
    exact card_le_card_sdiff_add_card
  have he' : (G.edgeFinset.card : ℝ) ≤ (isolate G s).edgeFinset.card + (E.card : ℝ) := by
    exact_mod_cast he
  have darts (H : SimpleGraph V) : (Darts H : ℝ) = 2 * H.edgeFinset.card := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  rw [darts, darts]
  linarith only [he', hcap]

private theorem hub_incident : ∀ h : Hub, ∃ r : Root, IsFlag h r := by decide

open Classical in
/-- A near-extremal linear support with `F`-free four-fold blowup has a
same-vertex, degree-capped, near-extremal subgraph admitting no `JLayout`. -/
theorem exists_trim_jfree {m : ℕ → ℕ} (U : ∀ i, SimpleGraph (Fin (m i)))
    (hm : Tendsto m atTop atTop)
    (hdense : Tendsto (fun i => (Darts (U i) : ℝ) / (m i * Real.sqrt (m i))) atTop (𝓝 1))
    (hlin : ∀ i, ∀ a b : Fin (m i), a ≠ b → C (U i) a b ≤ 1)
    (hfree : ∀ i, F.Free (Blow4 (U i))) :
    ∃ T : ∀ i, SimpleGraph (Fin (m i)), (∀ i, T i ≤ U i) ∧
      (∀ i v, ((T i).degree v : ℝ) ≤ 2 * Real.sqrt (m i)) ∧
      Tendsto (fun i => (Darts (T i) : ℝ) / (m i * Real.sqrt (m i))) atTop (𝓝 1) ∧
      (∀ i, IsEmpty (JLayout (T i))) := by
  obtain ⟨R, hRU, hcap, hden, hbad⟩ := exists_trim_ready U hm hdense hlin
  let B := fun i => univ.filter (fun v => ¬Ready (R i) v)
  let T := fun i => isolate (R i) (B i)
  have hTR i : T i ≤ R i := isolate_le ..
  have hdeg i (v : Fin (m i)) : (T i).degree v ≤ (R i).degree v := degree_le_of_le (hTR i)
  have hloss : Tendsto (fun i => ((Darts (R i) : ℝ) - Darts (T i)) /
      (m i * Real.sqrt (m i))) atTop (𝓝 0) := by
    have upper : Tendsto (fun i => 4 * ((B i).card / (m i : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hbad.const_mul 4
    have hmono i : (Darts (T i) : ℝ) ≤ Darts (R i) :=
      Nat.cast_le.mpr (sum_le_sum fun v _ => hdeg i v)
    apply squeeze_zero' (.of_forall fun i => div_nonneg (sub_nonneg.mpr (hmono i))
      (by positivity)) _ upper
    filter_upwards [hm.eventually_gt_atTop 0] with i hi
    have hmpos : (0 : ℝ) < m i := Nat.cast_pos.mpr hi
    have hspos := Real.sqrt_pos.mpr hmpos
    calc _ ≤ (2 * (B i).card * (2 * Real.sqrt (m i))) / (m i * Real.sqrt (m i)) :=
          div_le_div_of_nonneg_right (isolate_loss_le (R i) (B i) _ (hcap i)) (by positivity)
      _ = _ := by field_simp; ring
  refine ⟨T, fun i => (hTR i).trans (hRU i),
    fun i v => (Nat.cast_le.mpr (hdeg i v)).trans (hcap i v), ?_, ?_⟩
  · simpa only [sub_div, sub_sub_cancel, sub_zero] using hden.sub hloss
  · intro i
    refine ⟨fun j => ?_⟩
    let j' : JLayout (R i) := ⟨j.lab, j.inj, fun h r hf => hTR i (j.inc h r hf)⟩
    have hrdy (h : Hub) : Ready (R i) (j'.lab (.inl h)) := by
      obtain ⟨r, hf⟩ := hub_incident h
      have hout := outside_of_isolate_adj (j.inc h r hf)
      simpa [B, j'] using hout
    exact hfree i ((lift_ready j' hrdy).mono_right
      (show Blow4 (R i) ≤ Blow4 (U i) from fun _ _ he => hRU i he))

end E713.Port
