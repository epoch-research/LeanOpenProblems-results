import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
namespace Erdos104.Coarse
variable {I : Type*}
def thinH (C L : ℕ) : ℕ := 32 * (C + 1) ^ 2 * (L + 1) ^ 4
theorem thinH_pos (C L : ℕ) : 0 < thinH C L :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos C)))
    (Nat.pow_pos (Nat.succ_pos L))
def goodPortions (t : Finset I) (w l : I → ℕ) (R p H : ℕ) : Finset I :=
  t.filter fun i ↦ l i ≤ H * R ^ p ∧ R ^ (2 * p) ≤ H * w i
@[simp] theorem mem_goodPortions {t : Finset I} {w l : I → ℕ} {R p H : ℕ} {i : I} :
    i ∈ goodPortions t w l R p H ↔ i ∈ t ∧ l i ≤ H * R ^ p ∧ R ^ (2 * p) ≤ H * w i :=
  Finset.mem_filter
private theorem heavy_charge (s : Finset I) (w l : I → ℕ) {H r K W : ℕ} (hr : 0 < r)
    (hheavy : ∀ i ∈ s, H * r ≤ l i) (hload : ∑ i ∈ s, l i ≤ K * r)
    (hcap : ∀ i ∈ s, w i ≤ W) : H * ∑ i ∈ s, w i ≤ K * W := by
  have hcard : s.card * H ≤ K := by
    apply Nat.le_of_mul_le_mul_right (c := r) _ hr
    rw [Nat.mul_assoc]
    exact (s.card_nsmul_le_sum l (H * r) hheavy).trans hload
  calc
    H * ∑ i ∈ s, w i ≤ H * (s.card * W) := Nat.mul_le_mul_left H (s.sum_le_card_nsmul w W hcap)
    _ = (s.card * H) * W := by ac_rfl
    _ ≤ K * W := Nat.mul_le_mul_right W hcard
theorem thinPortions (t : Finset I) (w l : I → ℕ) {m R p C L : ℕ}
    (hR : 1 ≤ R) (hpass : m ≤ 2 * ∑ i ∈ t, w i)
    (hparent : R ^ (2 * (p + 2)) ≤ L * m) (hcard : t.card ≤ C * R ^ 4)
    (hcap : ∀ i ∈ t, w i ≤ C * L ^ 2 * R ^ (2 * p))
    (hload : ∑ i ∈ t, l i ≤ C * L * R ^ (p + 4)) :
    let H := thinH C L
    let G := goodPortions t w l R p H
    m ≤ 4 * ∑ i ∈ G, w i ∧
      ∀ i ∈ G, l i ≤ H * R ^ p ∧ w i ≤ C * L ^ 2 * R ^ (2 * p) ∧ R ^ (2 * p) ≤ H * w i := by
  intro H G
  refine ⟨?_, fun i hi ↦ ?_⟩
  · let ok (i : I) := l i ≤ H * R ^ p
    let dense (i : I) := R ^ (2 * p) ≤ H * w i
    let A := t.filter ok
    let B := t.filter fun i ↦ ¬ ok i
    let D := A.filter fun i ↦ ¬ dense i
    have hBt : B ⊆ t := Finset.filter_subset ..
    have hDt : D ⊆ t := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
    have hB : H * ∑ i ∈ B, w i ≤ (C ^ 2 * L ^ 3) * (R ^ 4 * R ^ (2 * p)) := calc
      _ ≤ (C * L * R ^ 4) * (C * L ^ 2 * R ^ (2 * p)) := by
        apply heavy_charge B w l (r := R ^ p) (Nat.pow_pos hR)
        · exact fun i hi ↦ le_of_not_ge (Finset.mem_filter.mp hi).2
        · calc
            ∑ i ∈ B, l i ≤ ∑ i ∈ t, l i := Finset.sum_le_sum_of_subset hBt
            _ ≤ C * L * R ^ (p + 4) := hload
            _ = C * L * R ^ 4 * R ^ p := by rw [pow_add]; ac_rfl
        · exact fun i hi ↦ hcap i (hBt hi)
      _ = _ := by ring
    have hD : H * ∑ i ∈ D, w i ≤ C * (R ^ 4 * R ^ (2 * p)) := calc
      _ = ∑ i ∈ D, H * w i := Finset.mul_sum ..
      _ ≤ D.card * R ^ (2 * p) := D.sum_le_card_nsmul _ _
        (fun i hi ↦ le_of_not_ge (Finset.mem_filter.mp hi).2)
      _ ≤ (C * R ^ 4) * R ^ (2 * p) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hDt).trans hcard)
      _ = _ := Nat.mul_assoc ..
    have hscale : R ^ 4 * R ^ (2 * p) ≤ L * m := by
      rwa [← pow_add, show 4 + 2 * p = 2 * (p + 2) by omega]
    have hcoeff : 4 * (C ^ 2 * L ^ 3 + C) * L ≤ H := by
      dsimp only [H, thinH]
      ring_nf
      omega
    have hloss : 4 * ((∑ i ∈ B, w i) + ∑ i ∈ D, w i) ≤ m := by
      apply Nat.le_of_mul_le_mul_left (c := H) _ (thinH_pos C L)
      calc
        _ = 4 * ((H * ∑ i ∈ B, w i) + H * ∑ i ∈ D, w i) := by ring
        _ ≤ 4 * ((C ^ 2 * L ^ 3 + C) * (R ^ 4 * R ^ (2 * p))) := by
          rw [Nat.add_mul]; exact Nat.mul_le_mul_left 4 (Nat.add_le_add hB hD)
        _ ≤ 4 * ((C ^ 2 * L ^ 3 + C) * (L * m)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hscale)
        _ = (4 * (C ^ 2 * L ^ 3 + C) * L) * m := by ac_rfl
        _ ≤ H * m := Nat.mul_le_mul_right m hcoeff
    have hAB : (∑ i ∈ A, w i) + ∑ i ∈ B, w i = ∑ i ∈ t, w i :=
      Finset.sum_filter_add_sum_filter_not t ok w
    have hGD : (∑ i ∈ G, w i) + ∑ i ∈ D, w i = ∑ i ∈ A, w i := by
      simpa only [A, D, G, goodPortions, Finset.filter_filter, ok, dense] using
        Finset.sum_filter_add_sum_filter_not A dense w
    omega
  · obtain ⟨hit, hl, hd⟩ := mem_goodPortions.mp hi
    exact ⟨hl, hcap i hit, hd⟩
end Erdos104.Coarse
