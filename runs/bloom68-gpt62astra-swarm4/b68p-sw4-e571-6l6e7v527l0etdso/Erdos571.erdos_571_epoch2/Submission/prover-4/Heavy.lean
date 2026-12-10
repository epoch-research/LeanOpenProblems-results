import Submission.LeftStar
import Submission.RightStar
import Submission.Weave

/-!
# Using a dense rectangle of rich path pairs

The path length `k` used to realize each edge need not be divisible by the length `j`
of the rich paths. The right vertex class supplies disjoint tails of the necessary
remainder length, and the left class is selected according to the parity of `k / j`.
-/

namespace Erdos571.Anchor

universe u

/-- An arbitrarily large rich rectangle with a right part of order `D^(j-1)`
forces a complete `k`-path patch, with the two anchor vertices distinct. -/
theorem rectangle_forces_patch {k j : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (h m : ℕ) :
    ∃ H : ℕ, ∀ c : ℕ, ∃ M D0 : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {D : ℕ}, D0 ≤ D → (∀ v, G.degree v ≤ D) →
      Rectangle G j H M c D → Patch G k h m := by
  classical
  let l := k / j
  let r := k % j
  have hl : 1 ≤ l := Nat.div_pos hjk (by omega)
  have hr : r < j := Nat.mod_lt _ (by omega)
  have hk : l * j + r = k := Nat.div_add_mod' k j
  obtain ⟨H, M, b, weave'⟩ := weave.{u} j l r m (by omega) hl
  refine ⟨max H (h+2), ?_⟩
  intro c
  obtain ⟨M', Dr, right⟩ := rightStar.{u} j r c (2*h+2) b hj hr
  obtain ⟨Dl, left⟩ := leftStar.{u} j c (h+2) hj
  refine ⟨max M M', max (max Dr Dl) (c*H+1), ?_⟩
  intro V _ G _ D hD hdeg rect
  obtain ⟨v, X, S, hX, hS, hXv, hSv, hRich⟩ := rect
  have hD' : 0 < D := by omega
  have hSL : H ≤ S.card := by
    have dd : D ≤ D^(j-1) := Nat.le_self_pow (by omega) _
    by_contra! hh
    have := Nat.mul_le_mul_left c hh.le
    omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (show 0 < X.card by omega)
  obtain ⟨w, Y, hw, hY, ht⟩ := right G D v x0 S (by omega) hdeg
    (hXv x0 hx0).ne' hS (fun s hs T hT => hRich _ hx0 s hs T (by omega))
  have hleft : ∃ (z : V) (A : Finset V), z ≠ w ∧ h+2 ≤ A.card ∧ (∀ x ∈ A, G.Adj z x) ∧
      ∀ x ∈ A, if Odd l then x ∈ X else x ∈ S := by
    by_cases hlodd : Odd l
    · exact ⟨v, X, hw.symm, by omega, hXv, by simp [hlodd]⟩
    · obtain ⟨z, A, hzw, hA, hAS, hAz⟩ := left G D v w S (by omega) hdeg hw.symm hS hSv
      exact ⟨z, A, hzw, hA, hAz, fun x hx => by simpa [hlodd] using hAS hx⟩
  obtain ⟨z, A, hzw, hA, hAz, hP⟩ := hleft
  have herase : h ≤ (A.erase w).card := by
    by_cases hh : w ∈ A <;> simp [hh, Finset.card_erase_of_mem] <;> omega
  obtain ⟨U, hUA', hU⟩ := Finset.exists_subset_card_eq herase
  have hUA := hUA'.trans (Finset.erase_subset w A)
  let W := Y \ insert z U
  have hW : h ≤ W.card := by
    have := Finset.le_card_sdiff (s:=insert z U) (t:=Y)
    have := Finset.card_insert_le z U
    dsimp [W]
    omega
  refine ⟨z, w, U, W, hzw, hU.ge, hW, Finset.disjoint_left.2 ?_, ?_, ?_, ?_⟩
  · intro x hx hW'
    exact (Finset.mem_sdiff.mp hW').2 (Finset.mem_insert_of_mem hx)
  · intro x hx
    exact ⟨(Finset.mem_erase.mp (hUA' hx)).1, hAz x (hUA hx)⟩
  · intro y hy
    obtain ⟨hY', hy'⟩ := Finset.mem_sdiff.mp hy
    exact ⟨fun h' => hy' (h' ▸ Finset.mem_insert_self ..), (ht y hY').1⟩
  · intro x hx y hy
    rw [← hk]
    apply weave' G X S x y (by omega) hSL (fun a ha s hs T hT => hRich _ ha _ hs T (by omega))
      (hP _ (hUA hx))
    · rintro rfl
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem hx)
    · exact (ht y (Finset.mem_sdiff.mp hy).1).2

end Erdos571.Anchor
