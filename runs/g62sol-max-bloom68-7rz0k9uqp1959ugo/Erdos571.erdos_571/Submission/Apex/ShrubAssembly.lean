import Submission.Apex.ShrubAssemblyLayout
import Submission.Apex.ShrubAssemblyRows

/-! The finite alternating-subdivision embedding in the shrub interface. -/

namespace Apex

open Finset SimpleGraph Erdos571Rooted ShrubAssemblyAux
open scoped Classical

set_option autoImplicit false

private noncomputable def slots {A : Type*} [Fintype A] {n : ℕ} (h : Fintype.card A ≤ n) :
    A ↪ Fin n := (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb h)

/-- A depth-`((k+1) % (j+1) + 1)` shrub supplies the B originals and the
remainder legs. The labelled links alternate between the left reservoir and
shrub leaves, starting from each B leaf when read towards A. -/
theorem shrubAssembly {V : Type*} [Fintype V] (F : SimpleGraph V) (χ : ProperColoring F)
    (k j : ℕ) (hj : j+1 ≤ k+1) : ShrubAssembly F χ k j := by
  let d := j+1
  let q := (k+1)/d
  let r := (k+1)%d
  let E := BalanceOldEdge F χ
  let nV := Fintype.card V
  let nE := Fintype.card E
  let nJ := Fintype.card (E × Fin q)
  let s := nV + nE + nJ + 1
  let Wmax := 1 + Site.size s (r+1) + Site.size s 1 + Site.size s 1 + (nV+nJ) + nJ*(d+1)
  have hd : 0 < d := Nat.succ_pos j
  have hq : 0 < q := Nat.div_pos hj hd
  have hs : 0 < s := Nat.succ_pos _
  refine ⟨s, s, Wmax, hs, ?_⟩
  intro W _ G w X R TB TA TJ hN hadj hTB hTA hTJ hX hB hA hJ hlift
  have hx : Fintype.card (V ⊕ (E × Fin q)) ≤ X.card := by
    rw [Fintype.card_sum]
    change nV + nJ ≤ X.card
    dsimp only [s] at hN
    omega
  let L : Layout F χ q r s G := {
    w := w
    X := X
    TB := TB
    TA := TA
    TJ := TJ
    width_pos := hs
    vSlot := slots (show nV ≤ s from by dsimp only [s]; omega)
    eSlot := slots (show nE ≤ s from by dsimp only [s]; omega)
    jSlot := slots (show nJ ≤ s from by dsimp only [s]; omega)
    xSlot := (slots hx).trans (X.equivFin.symm.toEmbedding)
    adjPivot := hadj
    sepB := hTB
    sepA := hTA
    sepJ := hTJ
    sepX := hX }
  have hWmax : L.reserve.card + nJ*(d+1) ≤ Wmax := Nat.add_le_add_right L.reserve_card_le _
  obtain ⟨P⟩ := L.lift hq hB hA hJ hlift hWmax
  have hlen : r+d*q = k+1 := Nat.mod_add_div (k+1) d
  exact ⟨(P.model hd hq hlen).copy⟩

end Apex
