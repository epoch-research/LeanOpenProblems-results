import Mathlib

/-! # A high-density conflict-free clique -/
namespace Erdos571.Apex.CliqueTools
open Finset SimpleGraph

theorem exists_pairwise_not_of_mul_card_lt_sq {W : Type*} [Fintype W] (B : W → W → Prop)
    [Fintype {p : W × W // B p.1 p.2}] (hrefl : ∀ x, B x x)
    (hsymm : ∀ ⦃x y⦄, B x y → B y x) {t : ℕ} (ht : 0 < t)
    (h : t * Fintype.card {p : W × W // B p.1 p.2} < Fintype.card W ^ 2) :
    ∃ q : Fin (t + 1) → W, ∀ i j, i ≠ j → ¬ B (q i) (q j) := by
  classical
  let G : SimpleGraph W := {
    Adj := fun x y ↦ ¬ B x y
    symm := ⟨fun _ _ hxy hyx ↦ hxy (hsymm hyx)⟩
    loopless := ⟨fun x hxx ↦ hxx (hrefl x)⟩ }
  have hcount : Fintype.card {p : W × W // B p.1 p.2} + 2 * G.edgeFinset.card =
      Fintype.card W ^ 2 := by
    rw [Fintype.card_subtype, G.two_mul_card_edgeFinset]
    simpa only [card_univ, Fintype.card_prod, pow_two] using
      card_filter_add_card_filter_not (s := univ) (fun p : W × W ↦ B p.1 p.2)
  have hcl : ¬ G.CliqueFree (t + 1) := by
    intro hfree
    have he : G.edgeFinset.card ≤ (turanGraph (Fintype.card W) t).edgeFinset.card := by
      rw [card_edgeFinset_turanGraph]
      exact hfree.card_edgeFinset_le
    have hT := (Nat.mul_le_mul_left (2 * t) he).trans mul_card_edgeFinset_turanGraph_le
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp only [Nat.succ_sub_one] at hT
    nlinarith only [h, hT, congrArg (fun n : ℕ ↦ (s + 1) * n) hcount]
  let e := topEmbeddingOfNotCliqueFree hcl
  exact ⟨e, fun _ _ hij ↦ e.map_adj_iff.mpr hij⟩
end Erdos571.Apex.CliqueTools
