import Submission.Chang

/-!
# A list of valuation vectors meeting coloured differences
-/
open Finset Real
open scoped Pointwise
noncomputable section
namespace Erdos52

def vector (P : List ℕ) (x : ℤ) := P.map fun p ↦ padicValInt p x

@[simp] lemma vector_cons (p : ℕ) (P : List ℕ) (x : ℤ) :
    vector (p::P) x = padicValInt p x :: vector P x := rfl

lemma select_reps {α β : Type} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (f : α → β) :
    ∃ D ⊆ X, Set.InjOn f ↑D ∧ X.image f = D.image f := by
  classical
  by_cases hx : X.Nonempty
  · let g (y : β) := if h : y ∈ X.image f then (mem_image.mp h).choose else hx.choose
    have hg : ∀ y ∈ X.image f, g y ∈ X ∧ f (g y) = y := by
      intro y h; dsimp [g]; rw [dif_pos h]; exact (mem_image.mp h).choose_spec
    refine ⟨(X.image f).image g, ?_, ?_, ?_⟩
    · intro x h; obtain ⟨y,hy,rfl⟩ := mem_image.mp h; exact (hg y hy).1
    · intro x hx z hz h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      rw [(hg a ha).2, (hg b hb).2] at h
      rw [h]
    · rw [image_image]
      ext y; constructor
      · intro h; exact mem_image.mpr ⟨y,h,(hg y h).2⟩
      · intro h; obtain ⟨z,hz,rfl⟩ := mem_image.mp h; exact mem_image_of_mem _ (hg z hz).1
  · rw [not_nonempty_iff_eq_empty.mp hx]
    exact ⟨∅,by simp⟩

/-- Small sets of valuation vectors which catch differences in *every* dense
subset and every colouring with few colours when the sumset is small. -/
theorem list_criterion {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : List ℕ), (∀ p ∈ P, p.Prime) →
    ∀ A : Finset ℤ, 1 < A.card → ∃ E : Finset (List ℕ),
      (E.card:ℝ) ≤ 256 * C^P.length * exp (3 * (δ * log A.card)) ∧
      ∀ {γ : Type} [DecidableEq γ] (B : Finset ℤ) (c : ℤ → γ), B ⊆ A →
      (A.card:ℝ)^2 / 4 + (A+A).card * (B.image c).card * (2 * exp (δ * log A.card)) <
        B.card * (A.card:ℝ) →
      ∃ x ∈ B, ∃ y ∈ B, c x = c y ∧ x ≠ y ∧ vector P (x-y) ∈ E := by
  classical
  obtain ⟨L,hL⟩ := detector hd
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((L:ℝ)/δ) (show (1:ℝ) < 2 by norm_num)
  let C := (2 * (2:ℝ)^k)^2
  have hc : 1 ≤ C := by
    unfold C; apply one_le_pow₀
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨C,hc,?_⟩
  intro P hp A ha
  obtain ⟨T,w,hw,ht,h⟩ := hL A ha
  let t := δ * log A.card
  let X := (A-A).filter fun i ↦ i ≠ 0 ∧ exp (-t) / 2 < affinity T w i
  refine ⟨X.image (vector P),?_,?_⟩
  · obtain ⟨D,hs,hi,he⟩ := select_reps X (vector P)
    rw [he,card_image_of_injOn hi]
    have hm : (T.card:ℝ) ≤ exp t ^ (2^k) := by
      have h₁ : (1:ℝ) < A.card := by exact_mod_cast ha
      have h₂ : 0 < (A.card:ℝ) := by linarith
      refine le_trans (show (T.card:ℝ) ≤ (A.card:ℝ)^L by exact_mod_cast ht) ?_
      rw [← exp_log h₂,← exp_nat_mul,← exp_nat_mul]
      apply exp_le_exp.mpr
      unfold t
      push_cast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp hk).le (log_pos h₁).le
    have hr := Chang.large hw k P.toFinset (fun p h ↦ hp p (List.mem_toFinset.mp h))
      (D := D) (fun d hd ↦ (mem_filter.mp (hs hd)).2.1)
      (fun d hd e he hh ↦ hi hd he (List.map_congr_left (fun p hp ↦ hh _ (List.mem_toFinset.mpr hp))))
      (t := exp (-t)/2) (by positivity) (fun d hd ↦ (mem_filter.mp (hs hd)).2.2.le)
      (exp_pos t).le hm
    have hu : (D.card:ℝ) * (exp (-t)/2)^2 ≤ 64 * C^P.length * exp t := by
      refine hr.trans ?_
      unfold C at *
      gcongr
      exact List.toFinset_card_le P
    convert mul_le_mul_of_nonneg_right hu (show 0 ≤ 4 * exp (2*t) by positivity) using 1 <;> try rfl
    · rw [div_pow, ← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-t)= -(2*t) by push_cast; ring,
        exp_neg]; field_simp; ring
    · change _ * exp (3*t) = _
      rw [show 3*t=t+2*t by ring,exp_add]; ring
  · intro γ inst B c hb he
    obtain ⟨x,hx,y,hy,hc,hne,hi⟩ := h B c hb he
    exact ⟨x,hx,y,hy,hc,hne,mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_sub.mpr ⟨x,hb hx,y,hb hy,rfl⟩,sub_ne_zero.mpr hne,hi⟩)⟩
end Erdos52
