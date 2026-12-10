import Submission.Basic

/-! A slow divergent inverse budget, and the cut/deletion bridge for embedded finite witnesses. -/

namespace Erdos74Proof

open Filter SimpleGraph

/-- A monotone unbounded majorant, without any monotonicity assumption on `B`. -/
def witnessEnvelope (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => B 0
  | t + 1 => witnessEnvelope B t + B (t + 1) + 1

theorem le_witnessEnvelope (B : ℕ → ℕ) (t : ℕ) : t ≤ witnessEnvelope B t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => simp only [witnessEnvelope]; omega

theorem bound_le_witnessEnvelope (B : ℕ → ℕ) (t : ℕ) :
    B t ≤ witnessEnvelope B t := by
  cases t with
  | zero => exact le_rfl
  | succ t => simp only [witnessEnvelope]; omega

theorem witnessEnvelope_monotone (B : ℕ → ℕ) : Monotone (witnessEnvelope B) := by
  apply monotone_nat_of_le_succ
  intro t
  simp only [witnessEnvelope]
  omega

theorem exists_le_witnessEnvelope (B : ℕ → ℕ) (n : ℕ) :
    ∃ t, n ≤ witnessEnvelope B t := ⟨n, le_witnessEnvelope B n⟩

/-- An arbitrarily slow divergent budget adapted to the obstruction bound `B`. -/
noncomputable def witnessBudget (B : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.find (exists_le_witnessEnvelope B n) - 1

theorem witnessBudget_lt (B : ℕ → ℕ) {n t : ℕ} (ht : 0 < t) (hn : n ≤ B t) :
    witnessBudget B n < t := by
  have hfind := Nat.find_min' (exists_le_witnessEnvelope B n)
    (hn.trans (bound_le_witnessEnvelope B t))
  unfold witnessBudget
  omega

theorem witnessBudget_tendsto (B : ℕ → ℕ) :
    Tendsto (witnessBudget B) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨witnessEnvelope B b + 1, ?_⟩
  intro n hn
  have hs := Nat.find_spec (exists_le_witnessEnvelope B n)
  have hb : b < Nat.find (exists_le_witnessEnvelope B n) := by
    by_contra h
    have he := witnessEnvelope_monotone B (Nat.le_of_not_gt h)
    omega
  unfold witnessBudget
  omega

/-- A bipartite edge deletion in an injective image bounds the numerical cut invariant.
Vertices outside the subgraph receive the bit zero. -/
theorem tau_le_deletions_of_injective {W V : Type*} {G : SimpleGraph V}
    (J : SimpleGraph W) (A : G.Subgraph) (f : W → V)
    (hf : Function.Injective f)
    (hAdj : ∀ ⦃x y⦄, J.Adj x y → A.Adj (f x) (f y))
    (E : Set (Sym2 V)) (hE : E.Finite)
    (hBip : (A.deleteEdges E).coe.IsBipartite) : tau J ≤ E.ncard := by
  classical
  obtain ⟨c⟩ := hBip
  let d : W → ℕ := fun x => if hx : f x ∈ A.verts then (c ⟨f x, hx⟩).val else 0
  have hd : IsBit d := by
    intro x
    dsimp [d]
    split_ifs with hx
    · have := (c ⟨f x, hx⟩).isLt
      omega
    · exact Nat.zero_le _
  have hsub : Sym2.map f '' badEdges J d ⊆ E := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hxy, hsame⟩ := mem_badEdges.mp he
      have ha := hAdj hxy
      have hx := A.edge_vert ha
      have hy := A.edge_vert ha.symm
      by_contra hnot
      have hne := c.valid (show (A.deleteEdges E).coe.Adj ⟨f x, hx⟩ ⟨f y, hy⟩ from
        ⟨ha, by simpa only [Sym2.toRel_prop, Sym2.map_mk] using hnot⟩)
      apply hne
      apply Fin.ext
      simpa only [d, dif_pos hx, dif_pos hy] using hsame
  calc
    tau J ≤ cutCost J d := tau_le_cutCost J hd
    _ = (Sym2.map f '' badEdges J d).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective hf)).symm
    _ ≤ E.ncard := Set.ncard_le_ncard hsub hE

end Erdos74Proof
