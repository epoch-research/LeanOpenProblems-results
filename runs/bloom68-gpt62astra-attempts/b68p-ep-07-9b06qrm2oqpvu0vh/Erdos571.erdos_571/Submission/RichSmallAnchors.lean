import Submission.Framework

namespace Apex571.RichSmall
open Finset
open scoped Classical

/-- If the incidence count exceeds `D*N/K`, many columns have degree above `D/(2*K)`.
Both the threshold and the conclusion are expressed without division. -/
private theorem popular {β : Type} (Y : Finset β) (n : β → ℕ) {D N K : ℕ}
    (hY : Y.card ≤ N) (hn : ∀ w ∈ Y, n w ≤ D)
    (hdense : D * N < K * ∑ w ∈ Y, n w) :
    N < (2*K) * (Y.filter (fun w => D < (2*K) * n w)).card := by
  classical
  let high (w : β) := D < (2*K) * n w
  let Z := Y.filter high
  let T := Y.filter (fun w => ¬high w)
  change N < (2*K) * Z.card
  by_contra! hz
  have hu : (∑ w ∈ Z, (2*K) * n w) ≤ N * D := calc
    _ ≤ ∑ _w ∈ Z, (2*K) * D := sum_le_sum fun w hw =>
      Nat.mul_le_mul_left _ (hn w (mem_filter.mp hw).1)
    _ = ((2*K) * Z.card) * D := by simp; ring
    _ ≤ N * D := Nat.mul_le_mul_right _ hz
  have hl : (∑ w ∈ T, (2*K) * n w) ≤ N * D := calc
    _ ≤ ∑ _w ∈ T, D := sum_le_sum fun w hw => le_of_not_gt (mem_filter.mp hw).2
    _ = T.card * D := by simp
    _ ≤ N * D := Nat.mul_le_mul_right _ ((card_filter_le ..).trans hY)
  have hall : (2*K) * (∑ w ∈ Y, n w) ≤ N*D + N*D := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not Y high]
    exact Nat.add_le_add hu hl
  rw [Nat.mul_assoc, Nat.mul_comm N D] at hall
  omega

/-- After the already chosen rows are erased, every column still has more than `D/(4*K)`
rows. Average over the fresh rows to find one retaining a fixed fraction of the columns. -/
private theorem fresh_anchor {α β : Type} (X S : Finset α) (T : Finset β) (R : α → β → Prop)
    {D K : ℕ} (hX : X.card ≤ D) (havoid : (4*K) * S.card ≤ D) (hT : T.Nonempty)
    (hcol : ∀ w ∈ T, D < (2*K) * (X.filter (fun x => R x w)).card) :
    ∃ x ∈ X \ S, T.card < (4*K) * (T.filter (R x)).card := by
  classical
  let X' := X \ S
  let n (w : β) := (X'.filter (fun x => R x w)).card
  have hfresh (w : β) (hw : w ∈ T) : D < (4*K) * n w := by
    let O := X.filter (fun x => R x w)
    have hb : O.card ≤ n w + S.card := calc
      _ ≤ (O \ S).card + S.card := card_le_card_sdiff_add_card
      _ ≤ n w + S.card := by
        apply Nat.add_le_add_right
        apply card_le_card
        intro x hx
        obtain ⟨hO, hS⟩ := mem_sdiff.mp hx
        obtain ⟨hx, hR⟩ := mem_filter.mp hO
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx, hS⟩, hR⟩
    have hdouble : 2*D < (4*K) * (n w + S.card) := calc
      2*D < 2*((2*K) * O.card) := Nat.mul_lt_mul_of_pos_left (hcol w hw) (by decide)
      _ = (4*K) * O.card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb
    rw [Nat.mul_add] at hdouble
    omega
  have hswap : (∑ w ∈ T, n w) = ∑ x ∈ X', (T.filter (R x)).card := by
    simp only [n, card_filter]
    rw [sum_comm]
  have htotal : T.card * D < (4*K) * ∑ x ∈ X', (T.filter (R x)).card := calc
    _ = ∑ _w ∈ T, D := by simp
    _ < ∑ w ∈ T, (4*K) * n w := sum_lt_sum_of_nonempty hT hfresh
    _ = _ := by rw [← mul_sum, hswap]
  change ∃ x ∈ X', _
  by_contra! hnone
  apply htotal.not_ge
  calc
    _ = ∑ x ∈ X', (4*K) * (T.filter (R x)).card := mul_sum ..
    _ ≤ ∑ _x ∈ X', T.card := sum_le_sum hnone
    _ = T.card * X'.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ((card_le_card sdiff_subset).trans hX)

/-- Extract `h` distinct common near anchors, with a controlled loss in the far pool at
*each* step. The relation and the two sets can vary; the constants depend only on `K,h`. -/
theorem common_anchors {α β : Type} (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    (D N K h : ℕ) (hX : X.card ≤ D) (hY : Y.card ≤ N) (hD : (4*K)*h ≤ D)
    (hdense : D*N < K * ∑ w ∈ Y, (X.filter (fun x => R x w)).card) :
    ∃ S ⊆ X, S.card = h ∧ ∃ T ⊆ Y, N < ((2*K) * (4*K)^h) * T.card ∧
      ∀ x ∈ S, ∀ w ∈ T, R x w := by
  classical
  let n (w : β) := (X.filter (fun x => R x w)).card
  let Z := Y.filter (fun w => D < (2*K) * n w)
  have hz : N < (2*K) * Z.card := popular Y n hY
    (fun w _ => (card_filter_le ..).trans hX) hdense
  have grow (i : ℕ) (hi : i ≤ h) : ∃ S ⊆ X, S.card = i ∧ ∃ T ⊆ Z,
      N < ((2*K) * (4*K)^i) * T.card ∧ ∀ x ∈ S, ∀ w ∈ T, R x w := by
    induction i with
    | zero => exact ⟨∅, empty_subset _, rfl, Z, Subset.rfl, by simpa using hz, by simp⟩
    | succ i ih =>
      obtain ⟨S, hSX, hsize, T, hTZ, hlarge, hR⟩ := ih (by omega)
      have hT : T.Nonempty := by
        by_contra hn
        simp [not_nonempty_iff_eq_empty.mp hn] at hlarge
      have havoid : (4*K) * S.card ≤ D := by
        rw [hsize]
        exact (Nat.mul_le_mul_left _ (by omega : i ≤ h)).trans hD
      obtain ⟨x, hx, hkeep⟩ := fresh_anchor X S T R hX havoid hT
        (fun w hw => (mem_filter.mp (hTZ hw)).2)
      obtain ⟨hxX, hxS⟩ := mem_sdiff.mp hx
      let T' := T.filter (R x)
      refine ⟨insert x S, insert_subset hxX hSX, by simp [hxS, hsize], T',
        (filter_subset ..).trans hTZ, ?_, ?_⟩
      · calc
          N < ((2*K)*(4*K)^i) * T.card := hlarge
          _ ≤ ((2*K)*(4*K)^i) * ((4*K)*T'.card) := Nat.mul_le_mul_left _ hkeep.le
          _ = _ := by rw [pow_succ]; ac_rfl
      · intro y hy w hw
        rcases mem_insert.mp hy with rfl | hy
        · exact (mem_filter.mp hw).2
        · exact hR y hy w (mem_filter.mp hw).1
  obtain ⟨S, hSX, hsize, T, hTZ, hlarge, hR⟩ := grow h le_rfl
  exact ⟨S, hSX, hsize, T, hTZ.trans (filter_subset ..), hlarge, hR⟩

end Apex571.RichSmall
