import Submission.SoftMore

/-! # Complex estimates up to power-saving error -/
noncomputable section
namespace E773
open Filter Finset

variable [Scale]

/-- Equality up to a tiny error. -/
def Close (x y : ℕ → ℂ) : Prop := Tiny (vc fun i => x i - y i)

namespace Close
variable {x y z w : ℕ → ℂ}

theorem of_ev (h : ∀ᶠ i in U, x i = y i) : Close x y := by
  unfold Close
  convert tiny_zero using 1
  to_ev
  filter_upwards [h] with i hi
  simp [hi]

@[refl] theorem refl (x : ℕ → ℂ) : Close x x := of_ev (.of_forall fun _ => rfl)

@[symm] theorem symm (h : Close x y) : Close y x := by
  unfold Close at *
  simpa only [norm_sub_rev (y _) (x _), vc] using h

theorem trans (h : Close x y) (h' : Close y z) : Close x z := by
  unfold Close at *
  apply (h.add h').mono (vc_nonneg _)
  to_ev; exact .of_forall fun _ => norm_sub_le_norm_sub_add_norm_sub _ _ _

instance : Trans Close Close Close := ⟨trans⟩

theorem mul_left (h : Close x y) (hz : Mild (vc z)) :
    Close (fun i => z i * x i) (fun i => z i * y i) := by
  unfold Close at *
  simp_rw [← mul_sub, vc_mul]; exact hz.mul_tiny h

theorem mul_right (h : Close x y) (hz : Mild (vc z)) :
    Close (fun i => x i * z i) (fun i => y i * z i) := by
  unfold Close at *
  simp_rw [← sub_mul, vc_mul]; exact h.mul hz

theorem add (h : Close x y) (h' : Close z w) :
    Close (fun i => x i + z i) (fun i => y i + w i) := by
  unfold Close at *
  apply (h.add h').mono (vc_nonneg _)
  to_ev; exact .of_forall fun i => by rw [add_sub_add_comm]; exact norm_add_le _ _

theorem conj (h : Close x y) : Close (fun i => star (x i)) (fun i => star (y i)) := by
  unfold Close vc at *
  simpa only [← star_sub, norm_star] using h

theorem vc_tiny (h : Close x y) (h' : Tiny (vc y)) : Tiny (vc x) := by
  apply (Tiny.add h h').mono (vc_nonneg _)
  to_ev; exact .of_forall fun i => norm_le_norm_sub_add (x i) (y i)

theorem vc_mild (h : Close x y) (h' : Mild (vc y)) : Mild (vc x) := by
  apply ((Tiny.mild h).add h').mono (vc_nonneg _)
  to_ev; exact .of_forall fun i => norm_le_norm_sub_add (x i) (y i)

variable {α : ℕ → Type*} [∀ i, Nonempty (α i)] {s : ∀ i, Finset (α i)}
  {f g : ∀ i, α i → ℂ}

/-- Uniformity over varying finite sets, by taking the worst error. -/
theorem uniform (s : ∀ i, Finset (α i))
    (h : ∀ a : ∀ i, α i, (∀ᶠ i in U, a i ∈ s i) →
      Close (fun i => f i (a i)) (fun i => g i (a i))) :
    ∃ b : ℕ → ℝ, Tiny (val b) ∧ (∀ i, 0 ≤ b i) ∧
      ∀ᶠ i in U, ∀ a ∈ s i, ‖f i a - g i a‖ ≤ b i := by
  rcases ev_cases (fun i => (s i).Nonempty) with he|he
  · obtain ⟨a,ha,hm⟩ := ev_max he fun i a => ‖f i a - g i a‖
    exact ⟨_, h a ha, fun _ => norm_nonneg _, hm⟩
  · exact ⟨fun _ => 0,tiny_zero,fun _ => le_rfl,he.mono fun _ h a ha => (h ⟨a,ha⟩).elim⟩

/-- Sum of errors under weights of moderate total variation. -/
theorem weighted (s : ∀ i, Finset (α i)) (v : ∀ i, α i → ℂ)
    (hv : Mild (val fun i => ∑ a ∈ s i, ‖v i a‖))
    (h : ∀ a : ∀ i, α i, (∀ᶠ i in U, a i ∈ s i) →
      Close (fun i => f i (a i)) (fun i => g i (a i))) :
    Close (fun i => ∑ a ∈ s i, v i a * f i a) (fun i => ∑ a ∈ s i, v i a * g i a) := by
  obtain ⟨b,hb,_,he⟩ := uniform (f:=f) (g:=g) s h
  apply (hv.mul_tiny hb).mono (vc_nonneg _)
  to_ev
  filter_upwards [he] with i hi
  rw [← sum_sub_distrib, sum_mul]
  apply norm_sum_le_of_le
  intro a ha; rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hi a ha) (norm_nonneg _)

theorem sum (s : ∀ i, Finset (α i)) (hs : Mild (vn fun i => (s i).card))
    (h : ∀ a : ∀ i, α i, (∀ᶠ i in U, a i ∈ s i) →
      Close (fun i => f i (a i)) (fun i => g i (a i))) :
    Close (fun i => ∑ a ∈ s i, f i a) (fun i => ∑ a ∈ s i, g i a) := by
  simpa only [one_mul] using weighted (f:=f) (g:=g) s (fun _ _ => 1)
    (by simpa [vn] using hs) h

theorem avg (s : ∀ i, Finset (α i)) (c : ℕ → ℂ)
    (hs : Mild (vc c * vn fun i => (s i).card))
    (h : ∀ a : ∀ i, α i, (∀ᶠ i in U, a i ∈ s i) →
      Close (fun i => f i (a i)) (fun i => g i (a i))) :
    Close (fun i => c i * ∑ a ∈ s i, f i a) (fun i => c i * ∑ a ∈ s i, g i a) := by
  simpa only [← mul_sum] using weighted (f:=f) (g:=g) s (fun i _ => c i) (by
    convert hs using 1; to_ev; simp [mul_comm]) h

end Close

/-- Overflow for unary predicates: a property holding at every subpower
cutoff holds for some cutoff greater than all subpower quantities. -/
theorem beyond_mild {P : ℕ → ℕ → Prop}
    (h : ∀ y, Mild (vn y) → ∀ᶠ i in U, P i (y i)) :
    ∃ y : ℕ → ℕ, ¬ Mild (vn y) ∧ ∀ᶠ i in U, y i ≤ R i ∧ P i (y i) := by
  classical
  let s i := (Icc 0 (R i)).filter (P i)
  have he : ∀ᶠ i in U, (s i).Nonempty := (h (fun _ => 0) (by simp only [vn, Nat.cast_zero]; exact mild_zero)).mono
    fun _ hi => ⟨0, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩,hi⟩⟩
  obtain ⟨y,hy,hmax⟩ := ev_max he fun _ x => x
  refine ⟨y,?_,hy.mono fun i hi => ⟨(mem_Icc.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩⟩
  intro hm
  have hs : Mild (vn fun i => y i + 1) := by simp only [vn_add, vn, Nat.cast_one]; exact hm.add mild_one
  have hl := vn_le.mp hs.lt_rH.le
  obtain ⟨i,hi,hlt,hP⟩ := (hmax.and (hl.and (h _ hs))).exists
  exact Nat.not_succ_le_self _ (hi _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hlt⟩,hP⟩))

end E773
