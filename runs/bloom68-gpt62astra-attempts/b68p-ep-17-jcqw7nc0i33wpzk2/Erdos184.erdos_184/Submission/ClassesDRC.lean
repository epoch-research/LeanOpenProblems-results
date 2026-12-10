import Submission.ClassesCounting
import Submission.ClassesScale

/-!
# One class by dependent random choice

`choose_center` implements the averaging step without division: the favorable
score is `a² - 1000 b`, where `b` counts *ordered* codegree failures in the
sample. `trim` deletes overloaded rows, leaving a class with many common
friends **in the class**. In particular, the endpoints do not count as relays.
-/

namespace EG184.Classes

/-- Choose the single center whose `Y`-neighborhood will be cleaned up. -/
theorem choose_center {F : Finset Edge} {W Y : Finset ℕ} {d q : ℕ}
    (hW : W.Nonempty) (hmin : ∀ y ∈ Y, d ≤ (N F W y).card)
    (hbudget : 2000 * W.card * q ≤ d^2) :
    ∃ z ∈ W, d * Y.card ≤ 2 * W.card * (N F Y z).card ∧
      1000 * (lowPairs F W q (N F Y z)).card ≤ (N F Y z).card^2 := by
  let a := fun z => (N F Y z).card
  let b := fun z => (lowPairs F W q (N F Y z)).card
  have hfirst : d * Y.card ≤ ∑ z ∈ W, a z := by
    change d * Y.card ≤ ∑ z ∈ W, (N F Y z).card
    rw [sum_degree_flip, Nat.mul_comm d]
    exact Y.card_nsmul_le_sum _ _ hmin
  have hmoment : (d * Y.card)^2 ≤ W.card * ∑ z ∈ W, (a z)^2 :=
    (Nat.pow_le_pow_left hfirst 2).trans sq_sum_le_card_mul_sum_sq
  have hbad : (2000 * W.card) * (∑ z ∈ W, b z) ≤ (d * Y.card)^2 := calc
    _ ≤ (2000 * W.card) * (Y.card^2 * q) := Nat.mul_le_mul_left _ (sum_lowPairs ..)
    _ = (2000 * W.card * q) * Y.card^2 := by ac_rfl
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hbudget
  -- Compare the *sums* of the two sides of the scaled score inequality.
  have hscore : (∑ z ∈ W, ((d * Y.card)^2 + (2000 * W.card^2) * b z)) ≤
      ∑ z ∈ W, (2 * W.card^2) * (a z)^2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [Nat.cast_id]
    calc
      _ = W.card * ((d * Y.card)^2 + (2000 * W.card) * (∑ z ∈ W, b z)) := by ring
      _ ≤ W.card * ((W.card * ∑ z ∈ W, (a z)^2) + (W.card * ∑ z ∈ W, (a z)^2)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hmoment (hbad.trans hmoment))
      _ = _ := by ring
  obtain ⟨z, hz, hzscore⟩ := Finset.exists_le_of_sum_le hW hscore
  have hs : 0 < W.card := Finset.card_pos.mpr hW
  refine ⟨z, hz, (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp ?_, ?_⟩
  · calc
      (d * Y.card)^2 ≤ (2 * W.card^2) * (a z)^2 := (Nat.le_add_right ..).trans hzscore
      _ ≤ (2 * W.card * a z)^2 := by ring_nf; omega
  · apply Nat.le_of_mul_le_mul_left (c := 2 * W.card^2) _ (by positivity)
    calc
      (2 * W.card^2) * (1000 * b z) = (2000 * W.card^2) * b z := by ring
      _ ≤ (2 * W.card^2) * (a z)^2 := (Nat.le_add_left ..).trans hzscore

/-- Remove vertices with too many low-codegree partners and turn the remaining
codegrees into the required supply of distinct common friends. -/
theorem trim {F : Finset Edge} {W A : Finset ℕ} {q : ℕ} (ha : 40 ≤ A.card)
    (hb : 1000 * (lowPairs F W q A).card ≤ A.card^2) :
    ∃ U ⊆ A, A.card ≤ 2 * U.card ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → U.card ≤ 2 * (relays F W q U x y).card := by
  let row := lowRow F W q A
  let U := A.filter (fun x => 10 * (row x).card ≤ A.card)
  let E := A \ U
  have hUA : U ⊆ A := Finset.filter_subset ..
  have hcost : E.card * A.card ≤ 10 * (lowPairs F W q A).card := calc
    _ ≤ ∑ x ∈ E, 10 * (row x).card := by
      apply E.card_nsmul_le_sum
      intro x hx
      obtain ⟨hxA, hxU⟩ := Finset.mem_sdiff.mp hx
      exact (lt_of_not_ge (fun h => hxU (Finset.mem_filter.mpr ⟨hxA, h⟩))).le
    _ ≤ ∑ x ∈ A, 10 * (row x).card := Finset.sum_le_sum_of_subset Finset.sdiff_subset
    _ = _ := by rw [← Finset.mul_sum, card_lowPairs]
  have hE : 100 * E.card ≤ A.card := by
    apply Nat.le_of_mul_le_mul_right (c := A.card) _ (by omega)
    calc
      (100 * E.card) * A.card = 100 * (E.card * A.card) := Nat.mul_assoc ..
      _ ≤ 100 * (10 * (lowPairs F W q A).card) := Nat.mul_le_mul_left _ hcost
      _ = 1000 * (lowPairs F W q A).card := by ring
      _ ≤ A.card * A.card := by simpa only [pow_two] using hb
  have hsplit : E.card + U.card = A.card := Finset.card_sdiff_add_card_eq_card hUA
  have hU : A.card ≤ 2 * U.card := by omega
  refine ⟨U, hUA, hU, ?_⟩
  intro x hx y hy hxy
  let C := (row x ∪ row y) ∪ {x, y}
  have hcover : U ⊆ relays F W q U x y ∪ C := by
    intro z hz
    have hzA := hUA hz
    simp only [C, relays, friends, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      row, lowRow, hz, hzA, true_and, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hC : C.card ≤ (row x).card + (row y).card + 2 := calc
    _ ≤ (row x ∪ row y).card + ({x,y} : Finset ℕ).card := Finset.card_union_le ..
    _ ≤ _ := by rw [Finset.card_pair hxy]; exact Nat.add_le_add_right (Finset.card_union_le ..) _
  have hc := (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left hC _))
  have hrowx : 10 * (row x).card ≤ A.card := (Finset.mem_filter.mp hx).2
  have hrowy : 10 * (row y).card ≤ A.card := (Finset.mem_filter.mp hy).2
  omega

/-- One iteration of the extraction. The size guarantee is given without
rounding, which will also bound the number of disjoint extracted classes. -/
theorem extract {F : Finset Edge} {W Y : Finset ℕ} {p m : ℕ}
    (hp : 100000 ≤ p) (hm : p^7 ≤ m) (hs : W.card ≤ m) (hY : Y ⊆ W)
    (hy : m / p^5 ≤ Y.card) (hmin : ∀ w ∈ W, m / (2*p) ≤ (N F W w).card) :
    ∃ U ⊆ Y, m ≤ p^7 * U.card ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → U.card ≤ 2 * (relays F W (m / p^3) U x y).card := by
  have hp0 : 0 < p := by omega
  have h5 : p^5 ≤ m := (Nat.pow_le_pow_right hp0 (by decide : 5 ≤ 7)).trans hm
  have hnY := Finset.card_pos.mp ((Nat.div_pos h5 (pow_pos hp0 5)).trans_le hy)
  obtain ⟨z, _, hsize, hbad⟩ := choose_center (hnY.mono hY)
    (fun y hy' => hmin y (hY hy')) (codegree_budget hp hm hs)
  obtain ⟨h40, hu⟩ := neighborhood_size hp hm hs hy hsize
  obtain ⟨U, hU, htrim, hrelay⟩ := trim h40 hbad
  exact ⟨U, hU.trans (Finset.filter_subset ..), hu _ htrim, hrelay⟩

end EG184.Classes
