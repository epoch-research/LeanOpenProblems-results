import Submission.Proof.F160Upper

/-! Elementary finite accounting for physical vertex isolation. All graphs in
this file keep the original vertex type. No density or model premise is used. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped BigOperators Classical
namespace F160Bridge.HighDegree
noncomputable section
variable {V : Type*} [Fintype V]

/-- Ordered incidences between two actual vertex sets. -/
def incidence (G : SimpleGraph V) (S T : Finset V) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0

omit [Fintype V] in
theorem incidence_nonneg (G : SimpleGraph V) (S T : Finset V) :
    0 ≤ incidence G S T := by
  unfold incidence
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [Fintype V] in
theorem incidence_comm (G : SimpleGraph V) (S T : Finset V) :
    incidence G S T = incidence G T S := by
  unfold incidence
  rw [sum_comm]
  simp_rw [G.adj_comm]

omit [Fintype V] in
theorem incidence_mono (G : SimpleGraph V) {S T U W : Finset V}
    (hS : S ⊆ U) (hT : T ⊆ W) : incidence G S T ≤ incidence G U W := by
  unfold incidence
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ W, if G.Adj x y then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum_of_subset_of_nonneg hT
      intro y _ _
      split_ifs <;> norm_num
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hS
      intro x _ _
      exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem degree_eq_sum (G : SimpleGraph V) (x : V) :
    (G.degree x : ℝ) = ∑ y : V, if G.Adj x y then 1 else 0 := by
  rw [sum_boole, ← G.card_neighborFinset_eq_degree x]
  congr 1
  congr 1
  ext y
  simp

theorem incidence_univ (G : SimpleGraph V) (S : Finset V) :
    incidence G S univ = ∑ x ∈ S, (G.degree x : ℝ) := by
  unfold incidence
  simp_rw [degree_eq_sum]

omit [Fintype V] in
theorem incidence_induce (G : SimpleGraph V) (U : Finset V) :
    incidence G U U = 2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) := by
  have h : (∑ x : U, ((G.induce (U : Set V)).degree x : ℝ)) =
      2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges
  rw [← h]
  simp_rw [degree_eq_sum]
  change (∑ x ∈ U, ∑ y ∈ U, if G.Adj x y then (1 : ℝ) else 0) =
    (∑ x : U, ∑ y : U, if G.Adj x.val y.val then (1 : ℝ) else 0)
  calc
    _ = ∑ x ∈ U, ∑ y : U, if G.Adj x y.val then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      exact Finset.sum_subtype U (fun _ => Iff.rfl) _
    _ = _ := Finset.sum_subtype U (fun _ => Iff.rfl) _

omit [Fintype V] in
/-- Splitting a finite set into blocks of at most k costs at most one extra
block. This elementary induction replaces a random-subset averaging argument. -/
theorem sum_le_of_small_blocks {f : V → ℝ} {k : ℕ} (hk : 0 < k)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ U : Finset V, U.card ≤ k → ∑ x ∈ U, f x ≤ C * k)
    (T : Finset V) : ∑ x ∈ T, f x ≤ C * ((T.card : ℝ) + k) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ht : T.card ≤ k
    · exact (hb T ht).trans (by nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)])
    · obtain ⟨U, hUT, hUk⟩ := exists_subset_card_eq (Nat.le_of_lt (Nat.lt_of_not_ge ht))
      have hcard : (T \ U).card + k = T.card := by
        simpa only [hUk] using card_sdiff_add_card_eq_card hUT
      have hlt : T \ U ⊂ T := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset, ?_⟩
        intro he
        have := congrArg Finset.card he
        omega
      have hrem := ih (T \ U) hlt
      have hpart := hb U (by omega)
      have hsum := sum_sdiff (f := f) hUT
      have hc : ((T \ U).card : ℝ) + k = T.card := by exact_mod_cast hcard
      rw [hc] at hrem
      rw [← hsum]
      nlinarith [hpart]

/-- Isolate S, but keep every original vertex, including every old isolate. -/
def isolate (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ S ∧ y ∉ S
  symm.symm := by intro x y h; exact ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl := by intro x h; exact G.irrefl h.1

omit [Fintype V] in
theorem isolate_le (G : SimpleGraph V) (S : Finset V) : isolate G S ≤ G :=
  fun _ _ h => h.1

theorem isolate_degree_zero (G : SimpleGraph V) {S : Finset V} {x : V}
    (hx : x ∈ S) : (isolate G S).degree x = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero]
  ext y
  simp only [SimpleGraph.mem_neighborFinset, notMem_empty, iff_false]
  exact fun h => h.2.1 hx

omit [Fintype V] in
theorem isolate_insert (G : SimpleGraph V) (S : Finset V) (x : V) :
    isolate G (insert x S) = (isolate G S).deleteIncidenceSet x := by
  ext u v
  simp only [isolate, SimpleGraph.deleteIncidenceSet_adj, mem_insert, not_or]
  tauto

/-- The physical loss is paid by original degrees, never by a new carrier. -/
theorem isolate_edge_bill (G : SimpleGraph V) (S : Finset V) :
    G.edgeFinset.card ≤ (isolate G S).edgeFinset.card + ∑ x ∈ S, G.degree x := by
  induction S using Finset.induction_on with
  | empty =>
    have he : isolate G ∅ = G := by ext u v; simp [isolate]
    rw [he]
    simp
  | @insert x S hx ih =>
    rw [isolate_insert, sum_insert hx]
    have he := F160.Upper.cutVertex_edges (isolate G S) x
    have hd : (isolate G S).degree x ≤ G.degree x :=
      SimpleGraph.degree_le_of_le (isolate_le G S)
    omega

theorem isolate_edge_bill_real (G : SimpleGraph V) (S : Finset V) :
    (G.edgeFinset.card : ℝ) - (isolate G S).edgeFinset.card ≤
      ∑ x ∈ S, (G.degree x : ℝ) := by
  have h : (G.edgeFinset.card : ℝ) ≤ (isolate G S).edgeFinset.card +
      ∑ x ∈ S, (G.degree x : ℝ) := by exact_mod_cast isolate_edge_bill G S
  linarith

end
end F160Bridge.HighDegree
