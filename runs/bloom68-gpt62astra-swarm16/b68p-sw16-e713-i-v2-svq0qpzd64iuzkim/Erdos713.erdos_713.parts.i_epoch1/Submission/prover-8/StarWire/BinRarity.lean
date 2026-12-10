import Submission.StarWire.BadRoute
import Submission.StarWire.BinFind
import Submission.StarWire.BinUse

/-! # Rarity of non-robust atoms from original incidence loads

`bad_card_lt` has only ambient size, decoration and original load hypotheses.
A putative large family of bad atoms contains a bin in which the density test
finds a robust atom. Its returns lift along all three subtype projections, so
the atom was already robust in the ambient network. `bad_card_le` also allows
an empty atom type. The label alphabet need not be finite.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos713.BinRarity
open BinUse WireConflict

variable {M X Y L : Type*} [Fintype M] [Fintype X] [Fintype Y]
-- Infer the equality decisions from the two supplied load estimates, rather than
-- fixing them to the classical decisions used in the bin-selection theorem.
variable {dx : DecidableEq X} {dy : DecidableEq Y} {dLx dLy : DecidableEq L}
variable {p k u K n : ℕ} {δ r : ℝ}
variable (w : Window p (k+1) (u+K) n δ r) (B : Bip X Y M)
variable (vx : X → Finset L) (vy : Y → Finset L) (foot : M → Finset L) (hk : 0 < k)
variable (hpoly : Fintype.card M ≤ n^p) (hstates : Fintype.card X + Fintype.card Y ≤ n^6)
variable (hu : ∀ m, (B.own vx vy foot m).card ≤ u)
variable (hfL : ∀ m, Disjoint (foot m) (vx (B.left m)))
variable (hfR : ∀ m, Disjoint (foot m) (vy (B.right m)))
variable (hX : letI := dx; letI := dLx; SmallLoads univ B.left (fun m a => a ∈ vy (B.right m) ∪ foot m) δ r)
variable (hY : letI := dy; letI := dLy; SmallLoads univ B.right (fun m a => a ∈ vx (B.left m) ∪ foot m) δ r)
include w hk hpoly hstates hu hfL hfR hX hY

/-- Any family containing at least a `δ` fraction of a nonempty ambient atom type
contains an atom robust in that ambient network. -/
theorem exists_robust_mem (hM : 0 < Fintype.card M) (T : Finset M)
    (hT : δ * (Fintype.card M : ℝ) ≤ T.card) :
    ∃ m ∈ T, B.Robust vx vy foot (Net.period k - 1) K m := by
  obtain rfl : dx = Classical.typeDecidableEq X := Subsingleton.elim _ _
  obtain rfl : dy = Classical.typeDecidableEq Y := Subsingleton.elim _ _
  obtain rfl : dLx = Classical.typeDecidableEq L := Subsingleton.elim _ _
  obtain rfl : dLy = Classical.typeDecidableEq L := Subsingleton.elim _ _
  let E : Finset M := univ
  have hE : 0 < E.card := by simpa only [E, card_univ] using hM
  have hTE : T ⊆ E := subset_univ T
  have hd : δ * (E.card : ℝ) ≤ T.card := by simpa only [E, card_univ] using hT
  obtain ⟨S, DL, DR, hST, _, _, hmass, hL, hR, hleft, hright⟩ :=
    BinFind.exists_bin E T B.left B.right w.density_pos hE hTE hd
  have c := w.of_bin B.left B.right (fun m a => a ∈ vy (B.right m) ∪ foot m)
    (fun m a => a ∈ vx (B.left m) ∪ foot m) hE (hST.trans hTE)
    (by simpa only [E, card_univ] using hpoly)
    ((Nat.add_le_add (card_le_univ _) (card_le_univ _)).trans hstates)
    hmass hL hR hleft hright hX hY
  let C : Bip (Shore S B.left) (Shore S B.right) ↥S := ⟨endpoint S B.left, endpoint S B.right⟩
  obtain ⟨m, hm⟩ := C.exists_robust_of_density k K hk
    (vx ∘ Subtype.val) (vy ∘ Subtype.val) (foot ∘ Subtype.val)
    (tY := BinUse.cap DR r) (tX := BinUse.cap DL r) c.left.deg c.right.deg
    (by intro y a; convert! c.right.load y a using 4)
    (by intro x a; convert! c.left.load x a using 4)
    (fun m => hu m.val)
    (fun m => hfL m.val) (fun m => hfR m.val) (by
      simpa only [Nat.card_eq_fintype_card, BinUse.cost, Bip.cost, Net.period, two_mul] using c.density)
  exact ⟨m.val, hST m.property, B.robust_map (C := C) Subtype.val Subtype.val Subtype.val
    (fun _ => rfl) (fun _ => rfl) vx vy foot hm⟩

/-- Strict rarity at any positive ambient atom count. -/
theorem bad_card_lt (hM : 0 < Fintype.card M) :
    (Nat.card {m : M // ¬ B.Robust vx vy foot (Net.period k - 1) K m} : ℝ) <
      δ * Nat.card M := by
  let bad := univ.filter fun m => ¬ B.Robust vx vy foot (Net.period k - 1) K m
  suffices (bad.card : ℝ) < δ * Fintype.card M by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, bad] using this
  by_contra! hd
  obtain ⟨m, hm, hr⟩ := exists_robust_mem w B vx vy foot hk hpoly hstates hu hfL hfR hX hY hM bad hd
  exact (mem_filter.mp hm).2 hr

/-- Non-strict rarity with no positivity or nonemptiness assumption on any type. -/
theorem bad_card_le :
    (Nat.card {m : M // ¬ B.Robust vx vy foot (Net.period k - 1) K m} : ℝ) ≤
      δ * Nat.card M := by
  by_cases hM : 0 < Fintype.card M
  · exact (bad_card_lt w B vx vy foot hk hpoly hstates hu hfL hfR hX hY hM).le
  · have : IsEmpty M := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hM)
    simp

end Erdos713.BinRarity
