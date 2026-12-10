import Submission.Allocate
import Submission.RouteBase

/-! Total initial credit. A listed vertex of parameter `d` can provide tickets in
fewer than `12*d` slots; all of these tickets together cost at most 144. -/
namespace EG
open Finset

private theorem sum_one_column (d b : ℕ) :
    (∑ _e ∈ (range (12 * d)).image (fun j => (j, b)), (12 : ℝ) / d) ≤ 144 := by
  rw [sum_const, nsmul_eq_mul, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_range]
  by_cases h : d = 0
  · simp [h]
  · push_cast
    field_simp
    norm_num

private theorem ticket_bill {V : Finset ℕ} {d : ℕ → ℕ} (S : Finset (ℕ × ℕ))
    (h : ∀ e ∈ S, e.2 ∈ V ∧ e.1 < 12 * d e.2) :
    (∑ e ∈ S, (12 : ℝ) / (d e.2 : ℝ)) ≤ 144 * V.card := by
  let col (b : ℕ) := (range (12 * d b)).image (fun j => (j,b))
  have sub : S ⊆ V.biUnion col := by
    rintro ⟨j,b⟩ he
    obtain ⟨hb,hj⟩ := h _ he
    exact mem_biUnion.mpr ⟨b, hb, mem_image.mpr ⟨j, mem_range.mpr hj,rfl⟩⟩
  calc
    _ ≤ ∑ e ∈ V.biUnion col, (12 : ℝ) / (d e.2 : ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ b ∈ V, ∑ e ∈ col b, (12 : ℝ) / (d e.2 : ℝ) := by
      apply le_of_eq
      apply sum_biUnion
      intro b _ c _ h
      apply disjoint_left.mpr
      intro e he hf
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      obtain ⟨i,_,eq⟩ := mem_image.mp hf
      exact h (Prod.mk.inj eq).2.symm
    _ ≤ ∑ _b ∈ V, (144 : ℝ) := by
      apply sum_le_sum
      intro b _
      refine (le_of_eq ?_).trans (sum_one_column (d b) b)
      apply sum_congr rfl
      intro e he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      rfl
    _ = _ := by simp [mul_comm]

theorem initial_credit {V : Finset ℕ} {E : Edges} {t : Targets V E} (z : Placed t) :
    credit z.P z.slot t.d t.opts ≤ 145 * V.card := by
  have hw := z.weight_bound
  have hs : (t.T.card : ℝ) ≤ V.card := by exact_mod_cast card_le_card t.sub
  have hr : (∑ p ∈ z.P, 8 / (p.level t.d : ℝ)) ≤ V.card := by
    simp_rw [div_eq_mul_inv] at hw ⊢
    simp only [one_mul] at hw
    rw [← mul_sum]
    linarith
  apply (add_le_add hr (ticket_bill (d := t.d) (V := V) (tickets z.P z.slot t.opts) ?_)).trans
  · linarith
  · rintro ⟨j,b⟩ he
    obtain ⟨p,hp,hi⟩ := mem_biUnion.mp he
    obtain ⟨b',hb,ee⟩ := mem_image.mp hi
    obtain ⟨hj,rfl⟩ := Prod.mk.inj ee
    obtain ⟨x,hx,hb⟩ := mem_biUnion.mp hb
    have ha : (x,p.b) ∈ p.arcs ∧ p.level t.d ≤ t.d x := by
      simp only [Rod.tips, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨by simp [Rod.arcs], min_le_left ..⟩
      · exact ⟨by simp [Rod.arcs], min_le_right ..⟩
    have hT := (t.ori.1 _ _ ((z.valid p hp).1 ha.1)).1
    obtain ⟨hbV,_,hd⟩ := t.supply x hT b' hb
    refine ⟨hbV, ?_⟩
    change j < 12 * t.d b'
    rw [← hj, hd]
    exact (z.bounded p hp).2.trans_le (Nat.mul_le_mul_left 12 ha.2)

end EG
