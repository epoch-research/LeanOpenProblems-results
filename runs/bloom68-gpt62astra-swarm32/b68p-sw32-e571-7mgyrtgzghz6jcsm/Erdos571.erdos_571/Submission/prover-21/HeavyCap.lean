import Submission.PinExist17
import Submission.HeavyModel

/-! # Heavy short paths force the two-pole subdivision model -/

namespace Erdos571
open SimpleGraph

/-- In a graph avoiding an anchored subdivision, exceptional end-fibres of
bounded short path families occupy an arbitrarily small fraction of all paths. -/
theorem anchored_few {R U I : Type} [Fintype R] [Fintype U] [Fintype I]
    (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m K : ℕ) (hI : Nonempty I)
    (hc : ∀ ⦃x y⦄, T.Adj x y → c x ≠ c y) (hK : 1 ≤ K) :
    CleanAbund.FewExceptional (m+1) K (rootedPower (Anchor.graph T c m) I) := by
  classical
  intro j hj hjk B r
  let z := Fintype.card (PowV R U I)
  let t := z+1
  let Z := z + 2 + Fintype.card I * Fintype.card T.edgeSet * (m+1)
  let Q := K^j*r*(B*B)
  let M := pinnedBudget Q t (m+1) Z
  let C := (j+1)*M*(B*B)
  let e := 4*Q*t+1
  refine ⟨C,e,?_⟩
  intro V _ _ G _ _ hfree d hd hdeg S hw hb
  by_contra! hm
  obtain ⟨w, hp⟩ := pin_from_exceptional G j r B C d K hj S hw hb hm
  have hsub : ProperSegBound S B := fun a v h _ hv x y => hb a v h (by omega) x y
  have hD' : d ≤ K*d := Nat.le_mul_of_pos_left d hK
  have he : 4*Q*t ≤ K*d := by dsimp [e] at hd; omega
  have hD : 0 < K*d := by dsimp [e] at hd; omega
  obtain ⟨X, hX, hxadj, b, Y, hbw, hbX, hY, hwY, _, hXY, hyadj, hrich⟩ :=
    anchored_fat_of_pinned G w (fun x y => C < (endFiber S x y).card) j (m+1) t Q (K*d) Z
      hj hjk (Nat.succ_pos _) hD he (fun v => by convert! (hdeg v).2) hp
      (fun x _ y _ hxy => rich_of_endFiber_large hw hsub x y hxy)
  obtain ⟨P⟩ := Anchor.model_of_rich T c hc m G w b X Y hbw hbX hwY hXY hxadj hyadj
    (by rw [hX]; exact Nat.le_succ z) (by rw [hY]; exact Nat.le_succ z) (le_refl Z) hrich
  exact hfree (P.contained hI)

end Erdos571
