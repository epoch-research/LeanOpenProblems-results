import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic

/-! # Moving half of finitely many sites in an arbitrary group action -/

namespace Erdos104.MoveAverage

open scoped Classical

variable {G X I : Type*} [Group G] [MulAction G X]

/-- Number of entries in the sampling tuple taking `x` to `y`. -/
noncomputable def hits {n : ℕ} (w : Fin n → G) (x y : X) : ℕ :=
  (Finset.univ.filter (fun k => w k • x = y)).card

private lemma hits_add_le {n : ℕ} (w : Fin n → G) (x : X) {y z : X} (hyz : y ≠ z) :
    hits w x y + hits w x z ≤ n := by
  simp only [hits, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _k : Fin n, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases h : w k • x = y
      · simp [h, hyz]
      · simp only [if_neg h, zero_add]
        split <;> decide
    _ = n := by simp

private def double {n : ℕ} (w : Fin n → G) (h : G) : Fin (n + n) → G :=
  Fin.append w (fun k => h * w k)

private lemma hits_double {n : ℕ} (w : Fin n → G) (h : G) (x y : X) :
    hits (double w h) x y = hits w x y + hits w x (h⁻¹ • y) := by
  simp only [hits, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [double, Fin.append_left, Fin.append_right, mul_smul, smul_eq_iff_eq_inv_smul h]

/-- If the tuple has a heavy atom at this site, move that atom. The two old fibers
contributing to any new atom are then either distinct or both light. -/
private lemma exists_split {n : ℕ} (w : Fin n → G) (x : X) (hx : ∃ b : G, b • x ≠ x) :
    ∃ h : G, ∀ y : X, hits w x y + hits w x (h⁻¹ • y) ≤ n := by
  by_cases hd : ∀ z : X, 2 * hits w x z ≤ n
  · exact ⟨1, fun y => by simpa [two_mul] using hd y⟩
  obtain ⟨z, hz⟩ := not_forall.mp hd
  obtain ⟨k, hk⟩ : ∃ k, w k • x = z := by
    by_contra! hnone
    simp [hits, hnone] at hz
  obtain ⟨b, hb⟩ := hx
  let h := w k * b * (w k)⁻¹
  have hm : h • z ≠ z := by simpa [h, ← hk, mul_smul] using hb
  refine ⟨h, fun y => ?_⟩
  by_cases hy : h⁻¹ • y = y
  · have hyz : y ≠ z := by
      intro e
      subst y
      exact hm (inv_smul_eq_iff.mp hy).symm
    have hmass := hits_add_le w x hyz
    rw [hy]
    omega
  · exact hits_add_le w x (Ne.symm hy)

/-- A nonempty finite tuple of elements of `G` spreads each chosen site so that no
image occurs more than half the time. Repetitions in the tuple are allowed. -/
theorem exists_diffuse_tuple (s : Finset I) (x : I → X) (hx : ∀ i ∈ s, ∃ b : G, b • x i ≠ x i) :
    ∃ n > 0, ∃ w : Fin n → G, ∀ i ∈ s, ∀ y : X, 2 * hits w (x i) y ≤ n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, fun _ => 1, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨n, hn, w, hw⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    obtain ⟨h, hh⟩ := exists_split w (x i) (hx i (Finset.mem_insert_self _ _))
    refine ⟨n + n, by omega, double w h, ?_⟩
    intro j hj y
    rw [hits_double]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have hy := hh y
      omega
    · have hy := hw j hj y
      have hy' := hw j hj (h⁻¹ • y)
      omega

/-- A single group element moves at least half of any finite family of movable sites.
Neither the group nor the ambient action is required to be finite. -/
theorem exists_moves_half (s : Finset I) (x : I → X) (hx : ∀ i ∈ s, ∃ b : G, b • x i ≠ x i) :
    ∃ g : G, s.card ≤ 2 * (s.filter (fun i => g • x i ≠ x i)).card := by
  obtain ⟨n, hn, w, hw⟩ := exists_diffuse_tuple s x hx
  let moved (i : I) (k : Fin n) := w k • x i ≠ x i
  have hcol (i : I) (hi : i ∈ s) : n ≤ 2 * (Finset.univ.filter (moved i)).card := by
    have hfix := hw i hi (x i)
    have htotal := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun k : Fin n => w k • x i = x i)
    change hits w (x i) (x i) + (Finset.univ.filter (moved i)).card = _ at htotal
    simp only [Finset.card_univ, Fintype.card_fin] at htotal
    omega
  have hsum : (∑ _k : Fin n, s.card) ≤ ∑ k : Fin n, 2 * (s.filter (fun i => moved i k)).card :=
    calc
      (∑ _k : Fin n, s.card) = ∑ _i ∈ s, n := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ s, 2 * (Finset.univ.filter (moved i)).card := Finset.sum_le_sum hcol
      _ = ∑ k : Fin n, 2 * (s.filter (fun i => moved i k)).card := by
        simp only [← Finset.mul_sum, Finset.card_filter]
        rw [Finset.sum_comm]
  obtain ⟨k, _, hk⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) hsum
  exact ⟨w k, hk⟩

end Erdos104.MoveAverage
