import Submission.Upper.Goals
import Submission.Upper.GoodGreedy
import Submission.Upper.GoodWindows

/-! # Many simple paths with bounded short windows

Length is measured in edges: for `k = h+1` the paths have `k+2` edges.
The greedy count only charges the lost vertices once per step. A second,
separate count charges each overfull window to its own length's moment.
-/
namespace TuranLift
namespace GoodProof
open Finset

variable {V : Type} [Fintype V] (G : SimpleGraph V)

private noncomputable def rejected (k M : ℕ) : Finset (Fin (k+3) → V) := by
  classical exact paths G (k+2) \ goodPaths G k M

private theorem partition (k M : ℕ) :
    (paths G (k+2)).card = (rejected G k M).card + (goodPaths G k M).card := by
  classical
  symm
  apply card_sdiff_add_card_eq_card
  intro p hp
  have hg : GoodPath G k M p := (mem_filter.mp hp).2
  exact (mem_paths G).mpr ⟨hg.1,hg.2.1⟩

/-- Only ordered pairs of positions defining a window of length at most `k`
are used, including the zero-length windows. -/
private abbrev Site (k : ℕ) :=
  {t : Fin (k+3) × Fin (k+3) // t.1 ≤ t.2 ∧ t.2.val-t.1.val ≤ k}

private theorem rejected_le [DecidableRel G.Adj] {k B D : ℕ} (M : ℕ)
    (hD : ∀ v, G.degree v ≤ D) (hm : SmallMom G k B D) :
    M * (rejected G k M).card ≤ (k+3)^2 * (B * Fintype.card V * D^(k+2)) := by
  classical
  let batch (t : Site k) := (paths G (k+2)).filter fun p =>
    M < (walks G (t.val.2.val-t.val.1.val) (p t.val.1) (p t.val.2)).card
  have cov : rejected G k M ⊆ univ.biUnion batch := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hw,hinj⟩ := (mem_paths G).mp hp
    by_contra hmiss
    apply hn
    refine mem_filter.mpr ⟨mem_univ _, hw, hinj, ?_⟩
    intro i j hij hlen
    by_contra! hbig
    exact hmiss (mem_biUnion.mpr ⟨⟨(i,j),hij,hlen⟩,mem_univ _,mem_filter.mpr ⟨hp,hbig⟩⟩)
  have bound (t : Site k) : M * (batch t).card ≤ B * Fintype.card V * D^(k+2) := by
    let l := t.val.2.val-t.val.1.val
    have hl : l ≤ k := t.property.2
    calc
      M * (batch t).card ≤ mom G l * D^(k+2-l) :=
        window_le G hD (n := k+2) t.val.1 t.val.2 t.property.1 _ fun p hp =>
          ⟨((mem_paths G).mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
      _ ≤ (B * Fintype.card V * D^l) * D^(k+2-l) := Nat.mul_le_mul_right _ (hm l hl)
      _ = _ := by rw [mul_assoc, ← pow_add, show l+(k+2-l) = k+2 by omega]
  have sites_le : Fintype.card (Site k) ≤ (k+3)^2 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, sq] using
      Fintype.card_le_of_injective (Subtype.val : Site k → Fin (k+3) × Fin (k+3)) Subtype.val_injective
  calc
    M * (rejected G k M).card ≤ M * ∑ t, (batch t).card :=
      Nat.mul_le_mul_left _ ((card_le_card cov).trans (card_biUnion_le ..))
    _ = ∑ t, M * (batch t).card := mul_sum ..
    _ ≤ ∑ _ : Site k, B * Fintype.card V * D^(k+2) := sum_le_sum fun t _ => bound t
    _ = Fintype.card (Site k) * (B * Fintype.card V * D^(k+2)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ sites_le

end GoodProof
open GoodProof

/-- Under `SmallMom`, a uniform positive fraction of the natural path count
survives the restrictions on *all* short windows. -/
theorem manyGood : TuranLift.ManyGood := by
  intro h K B
  let k := h+1
  let L := k+2
  let A := 2^L
  let R := (k+3)^2 * B * K^L
  let M := (2*A) * (R+1)
  refine ⟨M, 2*A, 2*L, ?_⟩
  intro V _ G _ d hd₀ hdeg hm
  let T := Fintype.card V * d^L
  let b := (rejected G k M).card
  let g := (goodPaths G k M).card
  have hall : T ≤ A * (paths G L).card := calc
    T ≤ Fintype.card V * (2*(d-L))^L :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : d ≤ 2*(d-L)) L)
    _ = A * (Fintype.card V * (d-L)^L) := by dsimp only [A]; rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (paths_lower G (fun v => (hdeg v).1) L le_rfl)
  have hsplit : T ≤ A*(b+g) := hall.trans_eq (congrArg (A * ·) (partition G k M))
  have hbad : M*b ≤ R*T := calc
    _ ≤ (k+3)^2 * (B * Fintype.card V * (K*d)^L) := rejected_le G M (fun v => (hdeg v).2) hm
    _ = R*T := by dsimp only [R,T]; rw [mul_pow]; ring
  have habsorb : (R+1)*(2*A*b) ≤ (R+1)*T := calc
    _ = M*b := by dsimp only [M]; ac_rfl
    _ ≤ R*T := hbad
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ R)
  have hb := Nat.le_of_mul_le_mul_left habsorb (Nat.succ_pos R)
  change T ≤ 2*A*g
  rw [mul_add] at hsplit
  rw [mul_assoc] at hb ⊢
  omega

end TuranLift
