import Submission.P5Cover
import Submission.ShellPalette

/-! Turn local bipartitions at every scale into a global four-coloring.
The shell of scale `i` avoids the endpoints of the `i`th exceptional edges,
and is covered in the remaining graph by a small number of finite-radius balls. -/

open SimpleGraph

namespace E74
variable {V : Type*}

private noncomputable def endpoints (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact E.biUnion Sym2.toFinset

private lemma endpoints_left {E : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ E) :
    x ∈ endpoints E := by
  classical
  apply Finset.mem_biUnion.mpr ⟨_, h, ?_⟩
  simp

private lemma card_endpoints_le (E : Finset (Sym2 V)) : (endpoints E).card ≤ 2 * E.card := by
  classical
  calc
    (endpoints E).card ≤ ∑ e ∈ E, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum fun e _ => by
      rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

private theorem fault_prefix {G : SimpleGraph V} (E : Finset (Sym2 V)) {x y : V} (p : G.Walk x y) :
    ∃ z, (z = y ∨ z ∈ endpoints E) ∧
      ∃ q : (G.deleteEdges (E : Set _)).Walk x z, q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, Or.inl rfl, .nil, le_rfl⟩
  | @cons x y z ha p ih =>
    by_cases he : s(x,y) ∈ E
    · exact ⟨x, Or.inr (endpoints_left he), .nil, Nat.zero_le _⟩
    · obtain ⟨w, hw, q, hq⟩ := ih
      exact ⟨w, hw, .cons (deleteEdges_adj.mpr ⟨ha, he⟩) q, Nat.succ_le_succ hq⟩

def shellL (i : ℕ) : ℕ := i + polyCoverBound (i+1) (2*(i+2)^2)

theorem colorable_of_sparse_scales (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
        ∀ W : Finset V, W.card ≤ shellL i → ∃ c : V → Bool, ∀ ⦃x y⦄, x ∈ W → y ∈ W →
          (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y) : G.Colorable 4 := by
  classical
  choose E hcount hlocal using h
  let T (i : ℕ) := (Finset.range (i+1)).biUnion fun j => endpoints (E j)
  have hTcard (i : ℕ) : (T i).card ≤ 2*(i+1)^2 := by
    calc
      (T i).card ≤ ∑ j ∈ Finset.range (i+1), (endpoints (E j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range (i+1), 2*(i+1) := by
        refine Finset.sum_le_sum fun j hj => (card_endpoints_le _).trans (Nat.mul_le_mul_left 2 ?_)
        exact (hcount j).trans (Finset.mem_range.mp hj).le
      _ = 2*(i+1)^2 := by simp; ring
  have heT {j i : ℕ} (hj : j ≤ i) : endpoints (E j) ⊆ T i := fun _ hx =>
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hx⟩
  have hmono {i j : ℕ} (hij : i ≤ j) : T i ⊆ T j := by
    intro x hx
    obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp hx
    exact heT (by have := Finset.mem_range.mp hk; omega) hx
  let U (i : ℕ) : Set V := { x | ∃ y ∈ T i, ∃ p : G.Walk x y, p.length ≤ i }
  have heU {x y : V} {i : ℕ} (hh : s(x,y) ∈ E i) : x ∈ U i :=
    ⟨x, heT (le_refl i) (endpoints_left hh), .nil, Nat.zero_le _⟩
  apply layers_colorable U
  · rintro i x y ⟨z, hz, p, hp⟩ hxy
    exact ⟨_, hmono (Nat.le_succ i) hz, .cons hxy.symm p, Nat.succ_le_succ hp⟩
  · have hE : E 0 = ∅ := Finset.card_eq_zero.mp (by have := hcount 0; omega)
    ext x
    simp [U, T, endpoints, hE]
  · intro i
    obtain ⟨c, hc⟩ := polyCoverColor (G.deleteEdges (E i : Set _)) (U (i+1)) (T (i+1)) (i+1) (by
      rintro x ⟨y, hy, p, hp⟩
      obtain ⟨z, hzy | hz, q, hq⟩ := fault_prefix (E i) p
      · exact ⟨z, hzy ▸ hy, q, hq.trans hp⟩
      · exact ⟨z, heT (Nat.le_succ i) hz, q, hq.trans hp⟩) (by
      intro W hW
      have hW' : W.card ≤ shellL i := by
        apply hW.trans
        apply le_trans _ (Nat.le_add_left _ i)
        unfold polyCoverBound
        gcongr <;> exact hTcard (i+1)
      obtain ⟨c,hc⟩ := hlocal i W hW'
      exact ⟨c, fun x hx y hy hxy => hc hx hy hxy⟩)
    refine ⟨c, fun x y hx hy hxy => hc x hx.1 y hy.1 (deleteEdges_adj.mpr ⟨hxy, ?_⟩)⟩
    exact fun hh => hx.2 (heU hh)
  · intro W
    obtain ⟨c,hc⟩ := hlocal W.card W (Nat.le_add_right _ _)
    exact ⟨W.card, c, fun x y hx hy hx' _ hxy => hc hx hy (deleteEdges_adj.mpr ⟨hxy, fun hh => hx' (heU hh)⟩)⟩

end E74
