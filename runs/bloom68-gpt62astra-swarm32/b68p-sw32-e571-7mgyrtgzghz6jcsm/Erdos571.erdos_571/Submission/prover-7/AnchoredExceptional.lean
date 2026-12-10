import Submission.PinExist17
import Submission.HeavyModel

/-! # Bounding heavy path families in an anchored-power-free host -/

namespace Erdos571
open SimpleGraph

theorem few_exceptional_of_anchored {R U I : Type} [Fintype R] [Fintype U] [Fintype I]
    (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ)
    (hc : ∀ ⦃x y⦄, T.Adj x y → c x ≠ c y) (hI : Nonempty I)
    (K : ℕ) (hK : 1 ≤ K) :
    CleanAbund.FewExceptional (m+1) K (rootedPower (Anchor.graph T c m) I) := by
  classical
  intro j hj hjk B r
  let t := Fintype.card (PowV R U I) + 1
  let Dens := K^j*r*(B*B)
  let budget := Fintype.card (PowV R U I) + 2 + Fintype.card I * Fintype.card T.edgeSet * (m+1)
  let thr := pinnedBudget Dens t (m+1) budget
  let C := (j+1)*thr*(B*B)
  refine ⟨C, 4*Dens*t+1, ?_⟩
  intro V _ _ G _ _ hfree d hd hdeg S hw hb
  by_contra! hm
  obtain ⟨w, hp⟩ := pin_from_exceptional G j r B C d K hj S hw hb hm
  have hpseg : ProperSegBound S B := by
    intro a l hal _ hlj x y
    exact hb a l hal (by omega) x y
  have hbigD : d ≤ K*d := Nat.le_mul_of_pos_left _ hK
  have hpos : 0 < K*d := by omega
  have hsize : 4*Dens*t ≤ K*d := by omega
  obtain ⟨X,hX,hXw,b,Y,hbw,hbX,hY,hwY,hbY,hdisj,hYb,hcross⟩ :=
    anchored_fat_of_pinned G w (fun x y => C < (endFiber S x y).card) j (m+1) t Dens
      (K*d) budget hj hjk (Nat.succ_pos _) hpos hsize (fun v => by convert! (hdeg v).2) hp
      (fun x _ y _ hxy => rich_of_endFiber_large hw hpseg x y hxy)
  obtain ⟨M⟩ := Anchor.model_of_rich T c hc m G w b X Y hbw hbX hwY hdisj hXw hYb
    (by rw [hX]; dsimp [t]; omega) (by rw [hY]; dsimp [t]; omega) (B := budget) le_rfl hcross
  exact hfree (M.contained hI)

end Erdos571
