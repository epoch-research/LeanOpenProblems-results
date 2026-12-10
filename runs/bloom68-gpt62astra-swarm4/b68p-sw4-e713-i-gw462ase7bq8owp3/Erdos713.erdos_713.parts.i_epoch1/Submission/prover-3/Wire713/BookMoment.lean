import Submission.Wire713.CleanBase
import Submission.Wire713.WedgeBasics

/-! # Second moment and truncation for blocked graphs

At each oriented edge the page blocker covers all proper three-edge paths between
its endpoints. Adding the corresponding endpoint to each side of the blocker
also covers the degenerate walks. This lets us count *all* closed four-walks by
the squares of the codegrees, without any diagonal corrections.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Wire713.Clean

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
/-- The finite hitting set supplied by `Blocked`, on one oriented edge. -/
theorem blocked_page_cover {T : ℕ} (hG : Blocked G T) {x y : V} (hxy : G.Adj x y) :
    ∃ S : Finset V, S.card ≤ T ∧ ∀ a b, Page G x y a b → a ∈ S ∨ b ∈ S := by
  classical
  by_contra! h
  apply hG x y hxy
  intro S hS
  obtain ⟨a, b, hab, ha, hb⟩ := h S hS
  exact ⟨a, ha, b, hb, hab⟩

omit [Fintype V] in
/-- Count a family of rows in `A`: the exceptional rows indexed by `W` may
use all of `A`, whereas every other row lies in `U`. -/
private lemma covered_rows (I A U W : Finset V) (R : V → Finset V)
    (hA : ∀ b ∈ I, R b ⊆ A) (hU : ∀ b ∈ I, b ∉ W → R b ⊆ U) :
    (∑ b ∈ I, (R b).card) ≤ W.card * A.card + U.card * I.card := by
  classical
  calc
    _ ≤ ∑ b ∈ I, ((if b ∈ W then A.card else 0) + U.card) := by
      apply sum_le_sum
      intro b hb
      by_cases hw : b ∈ W
      · simpa only [if_pos hw] using (card_le_card (hA b hb)).trans (Nat.le_add_right _ _)
      · simpa only [if_neg hw, zero_add] using card_le_card (hU b hb hw)
    _ = (I.filter (· ∈ W)).card * A.card + U.card * I.card := by
      rw [sum_add_distrib, ← sum_filter]
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_card fun _ h ↦
      (mem_filter.mp h).2)) _

/-- A blocked edge has at most `T * (d(x) + d(y))` proper pages. -/
theorem blocked_page_count_le {T : ℕ} (hG : Blocked G T) {x y : V} (hxy : G.Adj x y) :
    (∑ b ∈ G.neighborFinset y,
      ((G.neighborFinset x).filter fun a ↦ Page G x y a b).card) ≤
      T * (G.degree x + G.degree y) := by
  obtain ⟨S, hS, hit⟩ := blocked_page_cover G hG hxy
  let R (b : V) := (G.neighborFinset x).filter fun a ↦ Page G x y a b
  have h := covered_rows (G.neighborFinset y) (G.neighborFinset x) S S R
    (fun _ _ ↦ filter_subset _ _) (fun b _ hb a ha ↦ (hit a b (mem_filter.mp ha).2).resolve_right hb)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, ← Nat.mul_add] at h
  exact h.trans (Nat.mul_le_mul_right _ hS)

/-- For all three-edge walks (including the two possible kinds of backtrack),
one extra blocker on each side suffices. Here `b` is the penultimate vertex. -/
theorem blocked_walk_count_le {T : ℕ} (hG : Blocked G T) {x y : V} (hxy : G.Adj x y) :
    (∑ b ∈ G.neighborFinset y, codeg G x b) ≤ (T + 1) * (G.degree x + G.degree y) := by
  classical
  obtain ⟨S, hS, hit⟩ := blocked_page_cover G hG hxy
  let R (b : V) := G.neighborFinset x ∩ G.neighborFinset b
  have h := covered_rows (G.neighborFinset y) (G.neighborFinset x) (insert y S) (insert x S) R
    (fun _ _ ↦ inter_subset_left) (by
      intro b hby hb a ha
      obtain ⟨hxa, hba⟩ := mem_inter.mp ha
      simp only [mem_insert, not_or] at hb
      apply mem_insert.mpr
      by_cases hay : a = y
      · exact Or.inl hay
      · exact Or.inr ((hit a b ⟨(G.mem_neighborFinset x a).mp hxa, ((G.mem_neighborFinset b a).mp hba).symm,
          ((G.mem_neighborFinset y b).mp hby).symm, hay, hb.1⟩).resolve_right hb.2))
  have cap (v : V) : (insert v S).card ≤ T + 1 :=
    (card_insert_le v S).trans (Nat.add_le_add_right hS 1)
  rw [Nat.mul_add]
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (cap x)) (Nat.mul_le_mul_right _ (cap y)))

/-- Change the order of summation over the middle of a two-walk from `x`. -/
private lemma rooted_wedge_sum (x : V) (f : V → ℕ) :
    (∑ z, codeg G x z * f z) = ∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset y, f z := by
  calc
    _ = ∑ z, ∑ _y ∈ G.neighborFinset x ∩ G.neighborFinset z, f z := by simp [codeg]
    _ = _ := by
      apply sum_comm' (f := fun z _ ↦ f z)
      intro z y
      simp only [mem_univ, true_and, mem_inter, mem_neighborFinset, G.adj_comm z y]
      exact and_comm

private lemma sum_neighbor_degrees :
    (∑ x, ∑ y ∈ G.neighborFinset x, G.degree y) = ∑ v, G.degree v ^ 2 := by
  calc
    _ = ∑ y, ∑ _x ∈ G.neighborFinset y, G.degree y := by
      apply sum_comm' (f := fun _ y ↦ G.degree y)
      intro x y
      simpa only [mem_univ, true_and, and_true, mem_neighborFinset] using G.adj_comm x y
    _ = _ := by simp [sq]

/-- The number of wedges with arbitrary ordered endpoints is the degree moment. -/
theorem sum_codeg_eq_degree_moment : (∑ x, ∑ z, codeg G x z) = ∑ v, G.degree v ^ 2 := by
  rw [← sum_neighbor_degrees]
  apply sum_congr rfl
  intro x _
  simpa using rooted_wedge_sum G x (fun _ ↦ 1)

/-- Count closed four-walks either by their opposite vertices or by their first
oriented edge. The blocker estimate includes the degenerate walks. -/
theorem blocked_codeg_sq_sum_le {T : ℕ} (hG : Blocked G T) :
    (∑ x, ∑ z, codeg G x z ^ 2) ≤ 2 * (T + 1) * ∑ v, G.degree v ^ 2 := by
  calc
    _ = ∑ x, ∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset y, codeg G x z := by
      apply sum_congr rfl
      intro x _
      simpa only [sq] using rooted_wedge_sum G x (codeg G x)
    _ ≤ ∑ x, ∑ y ∈ G.neighborFinset x, (T + 1) * (G.degree x + G.degree y) := by
      exact sum_le_sum fun x _ ↦ sum_le_sum fun _ hy ↦
        blocked_walk_count_le G hG ((G.mem_neighborFinset _ _).mp hy)
    _ = _ := by
      simp_rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id,
        card_neighborFinset_eq_degree, ← sq, sum_neighbor_degrees]
      ring

/-- Absolute bound on the degree second moment, with linear dependence on the
blocker size. This also holds for edgeless and empty graphs. -/
theorem blocked_second_moment {T : ℕ} (hG : Blocked G T) :
    (∑ v, G.degree v ^ 2) ≤ 2 * (T + 1) * (Fintype.card V) ^ 2 := by
  let m := ∑ v, G.degree v ^ 2
  change m ≤ _
  by_cases hm : m = 0
  · simp [hm]
  have hCS := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (V × V)))
    (f := fun p ↦ codeg G p.1 p.2)
  simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_id, ← sq,
    sum_codeg_eq_degree_moment] at hCS
  apply Nat.le_of_mul_le_mul_right (c := m) _ (Nat.pos_of_ne_zero hm)
  calc
    m * m = m ^ 2 := (sq _).symm
    _ ≤ (Fintype.card V) ^ 2 * (∑ x, ∑ z, codeg G x z ^ 2) := hCS
    _ ≤ (Fintype.card V) ^ 2 * (2 * (T + 1) * m) :=
      Nat.mul_le_mul_left _ (blocked_codeg_sq_sum_le G hG)
    _ = _ := by ring

/-- Real-valued version for moment and degree-cutoff estimates. -/
theorem blocked_second_moment_real {T : ℕ} (hG : Blocked G T) :
    (∑ v, (G.degree v : ℝ) ^ 2) ≤ 2 * ((T : ℝ) + 1) * (Fintype.card V : ℝ) ^ 2 := by
  exact_mod_cast blocked_second_moment G hG

/-- Isolate all vertices of `S` on the original vertex type. Each deleted edge
is charged to at least one of its endpoints in `S`. -/
theorem isolate_set_with_cost (S : Finset V) :
    ∃ H ≤ G, (∀ v ∈ S, H.degree v = 0) ∧
      G.edgeFinset.card ≤ H.edgeFinset.card + ∑ v ∈ S, G.degree v := by
  classical
  let E := S.biUnion (fun v ↦ G.incidenceFinset v)
  let H := G.deleteEdges (E : Set (Sym2 V))
  let : DecidableRel H.Adj := fun _ _ ↦ Classical.propDecidable _
  have hE : E ⊆ G.edgeFinset := biUnion_subset.mpr fun v _ ↦ G.incidenceFinset_subset v
  have hcost : E.card ≤ ∑ v ∈ S, G.degree v := by
    simpa only [E, card_incidenceFinset_eq_degree] using
      (card_biUnion_le (s := S) (t := fun v ↦ G.incidenceFinset v))
  refine ⟨H, deleteEdges_le _, ?_, ?_⟩
  · intro v hv
    apply (H.degree_eq_zero v).mpr
    intro w hvw
    obtain ⟨hvw, hkeep⟩ := deleteEdges_adj.mp hvw
    apply hkeep
    exact mem_biUnion.mpr ⟨v, hv, by simpa only [mem_incidenceFinset, mem_incidenceSet] using hvw⟩
  · calc
      G.edgeFinset.card = (G.edgeFinset \ E).card + E.card := (card_sdiff_add_card_eq_card hE).symm
      _ ≤ H.edgeFinset.card + ∑ v ∈ S, G.degree v := by
        rw [show H.edgeFinset = G.edgeFinset \ E from edgeFinset_deleteEdges E]
        exact Nat.add_le_add_left hcost _

/-- Truncate at `C √n` given a real second-moment bound `C n²`.
The residual is a graph on the *same* type `V`. Neither `n > 0` nor `C > 0`
is needed: if any degree is above the cutoff, its strict inequality pays for it. -/
theorem truncate_of_second_moment {C : ℝ}
    (hm : (∑ v, (G.degree v : ℝ) ^ 2) ≤ C * (Fintype.card V : ℝ) ^ 2) :
    ∃ H ≤ G, (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card +
        (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) ∧
      ∀ v, (H.degree v : ℝ) ≤ C * Real.sqrt (Fintype.card V) := by
  classical
  let n : ℝ := Fintype.card V
  let D := C * Real.sqrt n
  let S := univ.filter fun v ↦ D < (G.degree v : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hD : 0 ≤ D := by
    rcases hn.eq_or_lt with h | h
    · simp [D, ← h]
    · have hc : 0 ≤ C := nonneg_of_mul_nonneg_left
        ((sum_nonneg fun v _ ↦ sq_nonneg (G.degree v : ℝ)).trans hm) (sq_pos_of_pos h)
      exact mul_nonneg hc (Real.sqrt_nonneg n)
  have hcost : (∑ v ∈ S, (G.degree v : ℝ)) ≤ n * Real.sqrt n := by
    rcases S.eq_empty_or_nonempty with h | h
    · simp only [h, sum_empty]
      exact mul_nonneg hn (Real.sqrt_nonneg _)
    · apply le_of_lt
      apply lt_of_mul_lt_mul_left _ hD
      calc
        D * (∑ v ∈ S, (G.degree v : ℝ)) = ∑ v ∈ S, D * G.degree v := mul_sum ..
        _ < ∑ v ∈ S, (G.degree v : ℝ) ^ 2 := by
          apply sum_lt_sum_of_nonempty h
          intro v hv
          have hd : D < (G.degree v : ℝ) := (mem_filter.mp hv).2
          exact (mul_lt_mul_of_pos_right hd (hD.trans_lt hd)).trans_eq (sq _).symm
        _ ≤ ∑ v, (G.degree v : ℝ) ^ 2 := sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ ≤ C * n ^ 2 := hm
        _ = D * (n * Real.sqrt n) := by
          dsimp [D]
          rw [show C * Real.sqrt n * (n * Real.sqrt n) = C * n * Real.sqrt n ^ 2 by ring,
            Real.sq_sqrt hn, sq, mul_assoc]
  obtain ⟨H, hHG, hiso, hlose⟩ := isolate_set_with_cost G S
  have he : (G.edgeFinset.card : ℝ) ≤ (H.edgeFinset.card : ℝ) + ∑ v ∈ S, (G.degree v : ℝ) := by
    exact_mod_cast hlose
  refine ⟨H, hHG, he.trans (add_le_add le_rfl hcost), fun v ↦ ?_⟩
  by_cases hv : v ∈ S
  · rwa [hiso v hv, Nat.cast_zero]
  · have hd : (H.degree v : ℝ) ≤ G.degree v := by exact_mod_cast degree_le_of_le (v := v) hHG
    exact hd.trans (le_of_not_gt fun h ↦ hv (mem_filter.mpr ⟨mem_univ _, h⟩))

/-- Direct book-free truncation, valid for every finite vertex type including
the empty type, with the explicit uniform-in-`G` coefficient `2(T+1)`. -/
theorem blocked_truncate {T : ℕ} (hG : Blocked G T) :
    ∃ H ≤ G, (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card +
        (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) ∧
      ∀ v, (H.degree v : ℝ) ≤ (2 * ((T : ℝ) + 1)) * Real.sqrt (Fintype.card V) :=
  truncate_of_second_moment G (blocked_second_moment_real G hG)

/-- The same constant works for the original moment and the residual degree cap,
and can be chosen before the vertex type and graph. -/
theorem blocked_moment_truncation.{u} (T : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Blocked G T →
      (∑ v, (G.degree v : ℝ) ^ 2) ≤ C * (Fintype.card V : ℝ) ^ 2 ∧
      ∃ H ≤ G, (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card +
          (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) ∧
        ∀ v, (H.degree v : ℝ) ≤ C * Real.sqrt (Fintype.card V) := by
  refine ⟨2 * ((T : ℝ) + 1), by positivity, ?_⟩
  intro V _ G hG
  exact ⟨blocked_second_moment_real G hG, blocked_truncate G hG⟩

end Wire713.Clean
