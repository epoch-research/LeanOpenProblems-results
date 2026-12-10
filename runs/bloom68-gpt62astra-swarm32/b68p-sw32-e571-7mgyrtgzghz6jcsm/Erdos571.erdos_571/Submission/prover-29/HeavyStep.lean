import Submission.HeavySelect
import Submission.HeavyPinned
import Submission.HeavyModel
import Submission.CleanFromHeavy

/-! Abundant heavy paths with light proper subpaths force the two-anchored subdivision. -/
namespace Erdos571
open Finset SimpleGraph
open scoped Classical

private theorem pin_mass {V : Type} [Fintype V] (G : SimpleGraph V)
    (j r B f d K : ℕ) (hj : 2 ≤ j) (S : Finset (Fin (j+1) → V))
    (hw : ∀ p ∈ S, PathCount.IsWalk G p ∧ Function.Injective p)
    (hb : CleanAbund.bounded S (j-1) B)
    (hm : Fintype.card V * d^j < r*(CleanAbund.exceptional S f).card) :
    ∃ w : V, (K*d)^j ≤ (K^j*r*(B*B)) * E571.pairCount
      (fun x y : V => f < (endFiber S x y).card)
      (G.neighborFinset w) (PathCount.reach G w (j-1)) := by
  classical
  let i : Fin (j+1) := ⟨1, by omega⟩
  let P := CleanAbund.exceptional S f
  let R (x y : V) := f < (endFiber S x y).card
  have hmem {p} (h : p ∈ P) : p ∈ S ∧ R (p 0) (p (Fin.last j)) := mem_filter.mp h
  rw [show (K*d)^j = (K*d)*(K*d)^(j-1) by rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ j by omega)]]
  apply HeavySelect.rich_pairs_of_mass P (fun p => p 0) (fun p => p i) (fun p => p (Fin.last j))
    (fun w => G.neighborFinset w) (fun w => PathCount.reach G w (j-1)) R K d j r (B*B) (by omega) hm
  · intro p hp
    exact (G.mem_neighborFinset _ _).mpr (((hw p (hmem hp).1).1 ⟨0,by omega⟩).symm)
  · intro p hp
    apply PathCount.mem_reach.mpr
    refine ⟨_, (hw p (hmem hp).1).1.slice 1 (j-1) (by omega), rfl, ?_⟩
    exact congrArg p (Fin.ext (by change 1 + (j-1) = j; omega))
  · exact fun p hp => (hmem hp).2
  intro w x _ y _
  trans ((endFiber S x y).filter fun p => p i = w).card
  · apply card_le_card
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hp, hi⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_endFiber.mpr ⟨(hmem hp).1, he⟩, hi⟩
  · exact (card_split_le S i x w y).trans (Nat.mul_le_mul
      (hb 0 1 (by omega) (by omega) x w) (hb 1 (j-1) (by omega) le_rfl w y))

theorem few_exceptional_anchored {R U I : Type} [Fintype R] [Fintype U] [Fintype I]
    (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ) (hI : Nonempty I)
    (hc : ∀ ⦃x y⦄, T.Adj x y → c x ≠ c y) (K : ℕ) (hK : 1 ≤ K) :
    CleanAbund.FewExceptional (m+1) K (rootedPower (Anchor.graph T c m) I) := by
  classical
  let s := Fintype.card (PowV R U I) + 1
  let bud := Fintype.card (PowV R U I) + 2 + Fintype.card I * Fintype.card T.edgeSet * (m+1)
  intro j hj hjk B r
  let C := K^j*r*(B*B)
  let L := pinnedBudget C s (m+1) bud
  let f := (j+1)*L*(B*B)
  refine ⟨f, 4*C*s + 1, ?_⟩
  intro V _ _ G _ _ hfree d hd hdeg S hw hb
  by_contra! hm
  have hp := pin_mass G j r B f d K hj S hw hb hm
  obtain ⟨w, hpin⟩ := hp
  let P (x y : V) := f < (endFiber S x y).card
  have hRich (x y : V) (h : P x y) : RichPath G j x y L := by
    apply rich_of_endFiber_large hw ?_ x y h
    intro a t ha _ ht u v
    exact hb a t ha (by omega) u v
  have hkd : d ≤ K*d := Nat.le_mul_of_pos_left _ hK
  obtain ⟨X, hXc, hXw, b, Y, hbw, hbX, hYc, hwY, _, hXY, hYb, hrt⟩ :=
    anchored_fat_of_pinned G w P j (m+1) s C (K*d) bud hj hjk (Nat.succ_pos _) (by omega)
      (by omega) (fun v => by convert! (hdeg v).2) hpin (fun x _ y _ h => hRich x y h)
  obtain ⟨M⟩ := Anchor.model_of_rich (I := I) T c hc m G w b X Y hbw hbX hwY hXY hXw hYb
    (hXc ▸ Nat.le_succ _) (hYc ▸ Nat.le_succ _) (le_refl bud) hrt
  exact hfree (M.contained hI)

end Erdos571
