import Submission.MakeCopiesAlloc

/-! # Copy chains for the interior path family of a ready sample -/

namespace Erdos184Aux

open Finset SimpleGraph CopyConstruction

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S U : Finset V} {q : ℕ}

/-- The paths through `A` admit simple cluster chains with globally distinct outside-`A`
copy edges. The numerical scale bounds are only needed to construct `Ready`. -/
theorem exists_copyChains (D : Ready G S U q)
    (P : InteriorPaths G D.A (coarseSmallEdges G q D.C D.F D.A)) :
    Nonempty (CopyChains P D.C D.F) := by
  classical
  choose n c first last inj witness using fun i ↦
    exists_cluster_chain (P.path i) D.C (P.supp i) D.part_cover
  have hAU : D.A ⊆ U := by
    intro x hx
    obtain ⟨a, ha⟩ := D.part_cover x hx
    exact D.part_sub a ha
  obtain ⟨f, hf, hmem⟩ := exists_jump_edges D P
    (P.card_le.trans (Nat.mul_le_mul_left _ (card_le_card hAU))) n c inj witness
  choose a b ha hb hadj hedge using fun i (j : Fin (n i)) ↦
    orient_cut (D.caps.sub_cut _ _ (mem_inter.mp (hmem i j)).1)
  -- Store the terminals in their parts: prepend the original source to the arrival
  -- endpoints, and append the original destination to the departure endpoints.
  let ent (i : Fin P.k) : (j : Fin (n i+1)) → D.C (c i j) :=
    Fin.cons ⟨P.src i, first i⟩ (fun j ↦ ⟨b i j, hb i j⟩)
  let ex (i : Fin P.k) : (j : Fin (n i+1)) → D.C (c i j) :=
    Fin.snoc (fun j ↦ ⟨a i j, ha i j⟩) ⟨P.dst i, last i⟩
  have he (i) (j : Fin (n i)) : s((ex i j.castSucc).val, (ent i j.succ).val) = f ⟨i, j⟩ := by
    simpa only [ex, ent, Fin.snoc_castSucc, Fin.cons_succ] using hedge i j
  exact ⟨{
    n := n
    cluster := c
    entry := fun i j ↦ (ent i j).val
    exitV := fun i j ↦ (ex i j).val
    first := fun i ↦ by simp only [ent, Fin.cons_zero]
    last := fun i ↦ by simp only [ex, Fin.snoc_last]
    inPart := fun i j ↦ ⟨(ent i j).prop, (ex i j).prop⟩
    cluster_inj := inj
    copy_mem := fun i j ↦ he i j ▸ hmem i j
    copy_adj := fun i j ↦ by simpa only [ex, ent, Fin.snoc_castSucc, Fin.cons_succ] using hadj i j
    copy_inj := fun _ _ h ↦ hf (by simpa only [he] using h) }⟩

end Erdos184Aux
