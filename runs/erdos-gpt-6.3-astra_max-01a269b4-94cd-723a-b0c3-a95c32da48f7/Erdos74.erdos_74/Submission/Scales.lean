import Submission.Approx
import Mathlib.Combinatorics.Compactness
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# A diverging bound that forces three-colorability

The scale at stage `j+1` allows us to restore `j+1` edges while going back to the
scale at stage `j`. Choose a local bipartiteness radius large enough for *all*
these restorations. The branching argument in `common_deletion` translates this
radius into the size up to which the hypothesis must guarantee at most `j`
deletions. Inverting the resulting sequence of sizes gives our function `slow`.
-/

open SimpleGraph Filter

namespace Erdos74

variable {V : Type*} {G H : SimpleGraph V} {k m r : ℕ}

private theorem LocallyBip.of_le (h : LocallyBip G r) (hHG : H ≤ G) : LocallyBip H r := by
  intro S hS
  obtain ⟨c, hc⟩ := h S hS
  exact ⟨c, fun {_ _} hx hy hxy => hc hx hy (hHG hxy)⟩

private theorem lt_upscale (hm : 0 < m) : m < upscale m := by
  have := Nat.mul_le_mul_left m (show 2 ≤ factor m by unfold factor; omega)
  unfold upscale
  omega

private theorem le_iterate (hm : 0 < m) (k : ℕ) : m + k ≤ upscale^[k] m := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := lt_upscale (m := upscale^[k] m) (by omega)
    omega

/-- A batch of up to `k` edges can be restored, spending `k` scale changes. -/
private theorem restore_many (hm : 0 < m) (hl : LocallyBip G (2 * upscale^[k] m + 1))
    (D : Finset (Sym2 V)) (hD : D.card ≤ k)
    (ha : Approx (G.deleteEdges D) (upscale^[k] m)) : Approx G m := by
  classical
  induction k generalizing G D m with
  | zero =>
    have he : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    rwa [he, Finset.coe_empty, deleteEdges_empty, Function.iterate_zero_apply] at ha
  | succ k ih =>
    have hl' : LocallyBip G (2 * m + 1) := by
      have := le_iterate hm (k + 1)
      exact fun S hS => hl S (by omega)
    rw [Function.iterate_succ_apply] at hl ha
    have hu := hm.trans (lt_upscale hm)
    by_cases h : D = ∅
    · subst D
      exact (ih hu hl ∅ (by simp) ha).compress
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr h
      apply restore_edge hm hl' e
      apply ih hu (hl.of_le (deleteEdges_le _)) (D.erase e)
      · exact Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem he).trans_le hD)
      · rwa [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert,
          Finset.insert_erase he]

private def scale : ℕ → ℕ
  | 0 => 6
  | j + 1 => upscale^[j + 1] (scale j)

private theorem lt_scale (j : ℕ) : j < scale j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [scale]
    have := le_iterate (m := scale j) (by omega) (j + 1)
    omega

private def radius (j : ℕ) : ℕ := 2 * scale (j + 1) + 1

private def threshold (j : ℕ) : ℕ := max j (witnessSize (radius j) j)

/-- For each `j`, our bound is at most `j` up to and including `threshold j`. -/
noncomputable def slow (n : ℕ) : ℕ := sInf {j : ℕ | n ≤ threshold j}

theorem tendsto_slow : Tendsto slow atTop atTop := by
  refine tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨(Finset.range k).sup threshold + 1, ?_⟩
  intro n hn
  have hs : n ≤ threshold (slow n) :=
    Nat.sInf_mem (s := {j : ℕ | n ≤ threshold j}) ⟨n, show n ≤ threshold n from le_max_left _ _⟩
  apply Nat.le_of_not_lt
  intro hlt
  have : threshold (slow n) ≤ (Finset.range k).sup threshold :=
    Finset.le_sup (Finset.mem_range.mpr hlt)
  omega

/-- At each stage a common set of deletions works on all sets up to its radius. -/
private def Stages (G : SimpleGraph V) : Prop :=
  ∀ j : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ j ∧ LocallyBip (G.deleteEdges D) (radius j)

/-- Work backwards on a fixed finite vertex set. At the end of the induction the
whole set fits inside the radius, so an exact bicoloring is available. -/
private theorem descend (h : Stages G) (S : Finset V) {j : ℕ} (hj : j ≤ S.card) :
    ∀ H : SimpleGraph V, H ≤ G → (∀ ⦃x y⦄, H.Adj x y → x ∈ S) →
      LocallyBip H (radius j) → Approx H (scale j) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    intro H _ hs hl
    have hsize : S.card ≤ radius S.card := by
      unfold radius
      have := lt_scale (S.card + 1)
      omega
    obtain ⟨c, hc⟩ := hl S hsize
    exact approx_of_bicoloring c (fun {_ _} hxy => hc (hs hxy) (hs hxy.symm) hxy)
  | of_succ j _ ih =>
    intro H hHG hs hl
    obtain ⟨D, hD, hd⟩ := h (j + 1)
    have ha := ih (H.deleteEdges D) ((deleteEdges_le _).trans hHG)
      (fun {_ _} hxy => hs (deleteEdges_adj.mp hxy).1) (hd.of_le (deleteEdges_mono hHG))
    unfold radius at hl
    rw [scale] at hl ha
    exact restore_many ((Nat.zero_le j).trans_lt (lt_scale j)) hl D hD ha

private theorem color_on_finset (h : Stages G) (S : Finset V) :
    ∃ c : V → Fin 3, ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y := by
  obtain ⟨D, hD, hl⟩ := h 0
  have he : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
  rw [he, Finset.coe_empty, deleteEdges_empty] at hl
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  obtain ⟨c, hc⟩ := descend h S (Nat.zero_le _) A.spanningCoe A.spanningCoe_le
    (fun {_ _} hxy => A.edge_vert hxy) (hl.of_le A.spanningCoe_le)
  refine ⟨fun x => third (c x), ?_⟩
  intro x y hx hy hxy
  exact Across.third_ne (hc (x := x) (y := y) ⟨hx, hy, hxy⟩)

/-- Even for an infinite graph, the edge deletion bound `slow` forces a 3-coloring. -/
theorem three_colorable_of_slow (h : ∀ S : Finset V,
    ∃ D : Finset (Sym2 V), D.card ≤ slow S.card ∧ BiOn (G.deleteEdges D) S) : G.Colorable 3 := by
  classical
  have hst : Stages G := by
    intro j
    apply common_deletion
    intro S hS
    obtain ⟨D, hD, hd⟩ := h S
    have hsmall : S.card ≤ threshold j := hS.trans (le_max_right _ _)
    exact ⟨D, hD.trans (Nat.sInf_le hsmall), hd⟩
  choose c hc using color_on_finset hst
  obtain ⟨f, hf⟩ := Finset.rado_selection (β := fun _ : V => Fin 3) c
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  obtain ⟨T, hT, he⟩ := hf {x, y}
  have hx : x ∈ ({x, y} : Finset V) := by simp
  have hy : y ∈ ({x, y} : Finset V) := by simp
  rw [he x hx, he y hy]
  exact hc T (hT hx) (hT hy) hxy

end Erdos74
