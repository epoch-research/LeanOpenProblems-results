import Submission.P.Base
noncomputable section
namespace Erdos104.P
open Erdos104 D A M W T Z H Filter Topology
variable {a : Frame}

theorem radius_pos (a : Frame) : 0 < radius a := inv_pos.mpr (by linarith [a.hk])
theorem box_in {p : Pt} (h : ‖p‖ ≤ radius a) : p ∈ box a := by
  have hk := a.hk
  have hp := radius_pos a
  have hr : (a.K+4)*radius a = 1 := mul_inv_cancel₀ (by linarith)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
  have hy := (abs_le.mp h.2)
  have hx := (abs_le.mp h.1)
  have ht := mul_le_mul_of_nonneg_right hk hp.le
  have h1 := mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ a.K+2 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ a.K+2 by linarith)
  unfold box; simp only [Set.mem_ofPred_eq]; exact ⟨⟨by linarith, by linarith⟩,by linarith,by linarith⟩

theorem box_out {p : Pt} (h : p ∈ box a) : ‖p‖ ≤ a.K+3 := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
  have hk := a.hk
  have h5 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ a.K+2 by linarith)
  have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a.K+2 by linarith)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
  exact ⟨⟨by linarith, by linarith⟩,by linarith, by linarith⟩

open Finset in
private lemma box_bound {S : Finset Pair} {l : V} {x : Pair → ℝ} (b : Rows S x)
    (f g : Pair → ℝ) (hf : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → x p ≤ x q → f p ≤ f q)
    (hg : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → x p ≤ x q → g p ≤ g q)
    (A : Finset Pair) (ha : ∀ p : Pair, p ∈ A ↔ p ∈ S ∧ (-1 < f p ∧ f p ≤ 1) ∧ -1 < g p ∧ g p ≤ 1) :
    ((A.filter fun p => b.step p ∉ A).filter fun p => p.1 = l).card ≤ 8 := by
  classical
  let J (y : Pair → ℝ) (r : ℝ) := (row S l).filter fun p =>
    y p ≤ r ∧ r < y (b.step p) ∨ r < y p ∧ y (b.step p) ≤ r
  have bd (y : Pair → ℝ) (hy : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → x p ≤ x q → y p ≤ y q)
      (r : ℝ) : (J y r).card ≤ 2 := by
    let c : Rows S y := ⟨b.step,b.bij,b.line,b.r,b.inj,
      fun p hp q hq h h' => hy p hp q hq h (b.inc p hp q hq h h'),b.suc⟩
    exact c.jump l r
  refine le_trans (b := (J f 1 ∪ J f (-1) ∪ (J g 1 ∪ J g (-1))).card) (card_le_card ?_) ?_
  · intro p hp
    simp only [mem_filter] at hp
    obtain ⟨⟨hp,hn⟩,hl⟩ := hp
    obtain ⟨h,h1,h2⟩ := (ha p).mp hp
    have hq : b.step p ∈ S := b.bij.mapsTo h
    simp only [ha,hq, true_and] at hn
    have hr : p ∈ row S l := mem_row.mpr ⟨h,hl⟩
    simp only [mem_union,J,mem_filter,hr,true_and]
    by_cases h3 : f (b.step p) ≤ 1
    · by_cases h4 : -1 < f (b.step p)
      · by_cases h5 : g (b.step p) ≤ 1
        · exact .inr (.inr (.inr ⟨h2.1, le_of_not_gt fun h => hn ⟨⟨h4,h3⟩,h,h5⟩⟩))
        exact .inr (.inl (.inl ⟨h2.2,lt_of_not_ge h5⟩))
      exact .inl (.inr (.inr ⟨h1.1,le_of_not_gt h4⟩))
    exact .inl (.inl (.inl ⟨h1.2,lt_of_not_ge h3⟩))
  · refine (card_union_le _ _).trans (add_le_add (show _ ≤ (2:ℕ)+2 from ?_) (show _ ≤ (2:ℕ)+2 from ?_))
    · exact (card_union_le _ _).trans (Nat.add_le_add (bd f hf _) (bd f hf _))
    · exact (card_union_le _ _).trans (Nat.add_le_add (bd g hg _) (bd g hg _))

open Finset in
theorem jumps (w : View a) :
    ((core w).filter fun p => w.page.rows.step p ∉ core w).card ≤ 8*(curves w).card := by
  let T := (core w).filter fun p => w.page.rows.step p ∉ core w
  have hx (p : Pair) (_hp : p ∈ w.P) (q : Pair) (_hq : q ∈ w.P) (_hl : p.1 = q.1)
      (h : (w.page.n.x p).1 ≤ (w.page.n.x q).1) : w.X p ≤ w.X q :=
    mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) (inv_nonneg.mpr w.pos.le)
  let G := fun p => (a.K+2)*w.X p+w.Y p
  have hg (p : Pair) (hp : p ∈ w.P) (q : Pair) (hq : q ∈ w.P) (hl : p.1 = q.1)
      (h : (w.page.n.x p).1 ≤ (w.page.n.x q).1) : G p ≤ G q := by
    have h1 := hx p hp q hq hl h
    have h2 := View.row_ball hp hq hl
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,
      abs_of_nonpos (sub_nonpos.mpr h1)] at h2
    have h3 : w.Y p - w.Y q ≤ _ := (abs_le.mp h2.2).2
    unfold G; linarith
  calc
    T.card = ∑ l ∈ curves w, (T.filter fun p => p.1 = l).card := by
      rw [sum_card_fiberwise_eq_card_filter T (curves w) Prod.fst, filter_true_of_mem]
      exact fun _ hp => mem_image_of_mem Prod.fst (mem_filter.mp hp).1
    _ ≤ ∑ _l ∈ curves w, 8 := sum_le_sum fun l _ =>
      box_bound w.page.rows w.X G hx hg (core w) (fun _ => mem_cut)
    _ = _ := by simp [mul_comm]
end Erdos104.P
