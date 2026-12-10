import Submission.Defs
import Submission.ResampleCounting
import Submission.ResamplePacking

/-! Closed-walk resampling for the two-apex pattern. The arm length is `k+1` and
`k` is the number of interiors, so both designated branch positions are interior. -/

namespace Erdos571
namespace Resampling
open Function

variable {X : Type} {G : SimpleGraph X} {k T : ℕ}

/-- Embed the two-apex pattern using successful arms for the vertices and a local
packing for the rotated branch pair of each edge. -/
theorem hub_of_support (F : Pat) (hk : 0 < k) (he : Nonempty F.E)
    (hT : Fintype.card ((Bool ⊕ F.V) ⊕ (F.E × Fin k)) < T) (ab : X × X)
    (hs : Supports F.V (GoodPair (G := G) (k := k) T) ab) : HubIn F k G := by
  classical
  obtain ⟨p,hgood⟩ := hs
  have hlr (e : F.E) : F.l e ≠ F.r e := fun h => Bool.false_ne_true
    ((F.side_l e).symm.trans ((congrArg F.side h).trans (F.side_r e)))
  obtain ⟨e₀⟩ := he
  have : Nontrivial F.V := ⟨⟨F.l e₀, F.r e₀, hlr e₀⟩⟩
  have : Nontrivial (Fin T) := Fin.nontrivial_iff_two_le.mpr (by
    simp only [Fintype.card_sum, Fintype.card_bool] at hT; omega)
  let idx (v : F.V) := branchIdx hk (F.side v)
  let branch (v : F.V) := (p v).val.val (mid (idx v))
  let inc (v : F.V) := (v, idx v)
  let core : Bool ⊕ F.V → X := armVertices p ∘ Sum.map id inc
  have hinc : Injective inc := fun _ _ h => congrArg Prod.fst h
  have hcore : Injective core :=
    (armVertices_injective p (fun i j hij => (hgood i j hij).1)).comp (injective_id.sumMap hinc)
  have rich (e : F.E) : Supports (Fin T) (fun z : CycSeq G k => Injective z.val)
      (branch (F.l e), branch (F.r e)) := by
    have hh := (hgood _ _ (hlr e)).2
    rw [ends_rotate_join hk] at hh
    simpa [branch,idx,branchIdx,F.side_l,F.side_r] using hh
  choose paths hpaths using rich
  let pts (e : F.E) (it : Fin T × Fin k) := (paths e it.1).val.val (mid it.2)
  have hp (e : F.E) : Injective (pts e) :=
    (armVertices_injective (paths e) (hpaths e)).comp Sum.inr_injective
  obtain ⟨sel,hsel⟩ := select_packed core hcore pts hp (by simpa only [Fintype.card_fin] using hT)
  let reassoc := (Equiv.sumAssoc Bool F.V (F.E × Fin k)).symm
  let f : HubV F k → X := (Sum.elim core (fun ej : F.E × Fin k => pts ej.1 (sel ej.1, ej.2))) ∘ reassoc
  refine ⟨f, hsel.comp reassoc.injective, ?_, ?_⟩
  · intro v
    exact apex_adj_branch hk (p v) (F.side v)
  · have pos (e : F.E) (j : Fin (k+2)) : f (hubPos F k e j.val) = (paths e (sel e)).val.val j := by
      unfold hubPos
      split_ifs with h₀ hle
      · have hj : j = 0 := Fin.ext h₀
        subst j; exact (paths e (sel e)).property.1.symm
      · apply congrArg (paths e (sel e)).val.val
        apply Fin.ext; dsimp [mid]; omega
      · have hj : j = Fin.last (k+1) := Fin.ext (by have := j.isLt; simp; omega)
        subst j; exact (paths e (sel e)).property.2.symm
    intro e j hj
    let i : Fin (k+1) := ⟨j,by omega⟩
    change G.Adj (f (hubPos F k e i.castSucc.val)) (f (hubPos F k e i.succ.val))
    rw [pos, pos]; exact (paths e (sel e)).val.property i

end Resampling
open Resampling

/-- If non-simple labelled closed `2*(k+1)`-walks are sufficiently rare, resampling
produces an injective two-apex augmentation. No bipartiteness assumption on `G` is needed. -/
theorem resample_hub (F : Pat) (k : ℕ) (hk : 0 < k) (he : Nonempty F.E) :
    ∃ B : ℕ, 0 < B ∧ ∀ (X : Type) [Fintype X] (G : SimpleGraph X),
      B * badCycles G k < moment G (k+1) → HubIn F k G := by
  classical
  let T := Fintype.card ((Bool ⊕ F.V) ⊕ (F.E × Fin k)) + 1
  let B := Fintype.card F.V ^ 2 * (1 + T^2)
  have : Nonempty F.V := he.map F.l
  refine ⟨B, by dsimp only [B]; positivity, ?_⟩
  intro X _ G h
  have hfail := Nat.mul_le_mul_left (Fintype.card F.V ^ 2) (failed_bound G k T)
  obtain ⟨ab,hs⟩ := exists_support F.V (GoodPair (G := G) (k := k) T) (hfail.trans_lt (by
    rw [cyc_card_eq_moment]; simpa only [B, Nat.mul_assoc] using h))
  exact hub_of_support F hk he (Nat.lt_succ_self _) ab hs

end Erdos571
