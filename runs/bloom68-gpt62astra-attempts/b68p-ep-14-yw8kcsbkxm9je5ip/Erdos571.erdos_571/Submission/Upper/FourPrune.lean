import Submission.Upper.FourFilter

/-! # Pruning an already filtered family

The proper-light and overlap tests precede *both* fiber deletions. The pair
fee still uses raw-rich endpairs of the whole host; the two promises after
peeling hold inside the very same family. -/

namespace Erdos571.Local.Four
open Finset SimpleGraph Batch Bounce

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem prune_after {D C L S s g : ℕ} {cut : ℕ → ℕ} (bd : Counts cut 2 L) (deg : ∀ v, G.degree v ≤ D)
    (hC : 0 < C) (hD : (2*g+1)*C ≤ D) (hs : C*pairMin 3 L S ≤ s)
    (Z : Finset (Path G)) (raw : Z ⊆ rawRichPaths G 3 s) (light : ∀ p ∈ Z, LightTo cut 2 p) :
    ∃ P ⊆ Z, C*Z.card ≤ C*P.card + 2*(Fintype.card V*D^3) ∧
      (∀ p ∈ P, D ≤ (2*C)*(binAt P initial (initial p)).card ∧ 2*g ≤ (binAt P initial (initial p)).card) ∧
      ∀ p ∈ P, Packed (fun q ↦ q ∈ P ∧ ends q = ends p) S := by
  classical
  let u := D/C
  let M := pairMin 3 L S
  have hu : 2*g+1 ≤ u := (Nat.le_div_iff_mul_le hC).mpr hD
  have high : D ≤ (2*C)*u := calc
    D ≤ (u+1)*C := ((Nat.div_lt_iff_lt_mul hC).mp (Nat.lt_succ_self u)).le
    _ ≤ (u+u)*C := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  obtain ⟨P,sub,loss,pre,pair⟩ := thin_two Z initial ends u M
  have fee₁ : C * fee initial u Z ≤ Fintype.card V * D^3 := by
    rw [fee_eq]
    calc C*((Z.image initial).card*u) = (Z.image initial).card*(D/C*C) := by dsimp [u]; ring
         _ ≤ (Fintype.card V * D^2)*D := Nat.mul_le_mul (paths_card_le deg _) (Nat.div_mul_le_self ..)
         _ = _ := by ring
  have fee₂ : C * fee ends M Z ≤ Fintype.card V * D^3 := by
    rw [fee_eq]
    calc C*((Z.image ends).card*M) = (C*M)*(Z.image ends).card := by ring
         _ ≤ s*(Z.image ends).card := Nat.mul_le_mul_right _ hs
         _ ≤ _ := pair_charge deg (by decide : 2 ≤ 3) Z raw
  have pay := Nat.mul_le_mul_left C (show Z.card ≤ P.card + fee initial u Z + fee ends M Z by omega)
  simp only [Nat.mul_add] at pay
  refine ⟨P,sub,by omega,fun p hp ↦ ⟨high.trans (Nat.mul_le_mul_left _ (pre p hp)),(by omega : 2*g ≤ u).trans (pre p hp)⟩,?_⟩
  intro p hp
  let F := binAt P ends (ends p)
  obtain ⟨f,inc,sep⟩ := pack_proper (j := 3) bd F (x := leaf p) (y := pivot p)
    (fun _ hq ↦ (mem_bin.mp hq).2) (fun q hq ↦ light q (sub (mem_bin.mp hq).1)) (pair p hp)
  exact ⟨f,fun i ↦ mem_bin.mp (inc i),sep⟩

end Erdos571.Local.Four
