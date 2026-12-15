import Submission.T.Rows

noncomputable section
namespace Erdos104.T
open Erdos104 D A M W
variable {P : Finset Pair} {x : Pair → ℝ}

theorem Rows.step_sum (b : Rows P x) (f : Pair → ℝ) {p q : Pair} (hp : p ∈ P) (hq : q ∈ P)
    (h : p.1 = q.1) (hle : b.r p ≤ b.r q) :
    ∑ t ∈ b.segment p q, (f t - f (b.step t)) = f p - f q := by
  induction n : b.r q - b.r p generalizing p with
  | zero =>
    have hpq := b.inj p hp q hq h (by omega)
    subst q
    have he : b.segment p p = ∅ := by
      ext t
      simp [Rows.segment]
    simp [he]
  | succ n ih =>
    have hs : b.r (b.step p) = b.r p + 1 := (b.suc p hp).resolve_right fun hm => by
      have := hm.2 q hq h
      omega
    have hl := b.line p hp
    have he : b.segment p q = insert p (b.segment (b.step p) q) := by
      ext t
      simp only [Rows.segment, Finset.mem_filter, Finset.mem_insert, hl, hs]
      constructor
      · rintro ⟨⟨ht, he⟩, hu, hv⟩
        rcases hu.eq_or_lt with heq | hlt
        · exact .inl (b.inj t ht p hp he heq.symm)
        · exact .inr ⟨⟨ht, he⟩, hlt, hv⟩
      · rintro (rfl | ⟨ht, hu, hv⟩)
        · exact ⟨⟨hp, rfl⟩, le_rfl, by omega⟩
        · exact ⟨ht, by omega, hv⟩
    have hn : p ∉ b.segment (b.step p) q := by simp [Rows.segment, hs]
    rw [he, Finset.sum_insert hn, ih (p := b.step p) (b.bij.1 hp) (hl.trans h) (by omega) (by omega)]
    abel

theorem Rows.sum_row (b : Rows P x) (l : V) (f : Pair → ℝ) :
    ∑ p ∈ row P l, f (b.step p) = ∑ p ∈ row P l, f p := by
  refine Finset.sum_bij (fun p _ => b.step p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hp, hl⟩ := mem_row.mp hp
    exact mem_row.mpr ⟨b.bij.1 hp, (b.line p hp).trans hl⟩
  · exact fun _ hp _ hq => b.bij.2.1 (mem_row.mp hp).1 (mem_row.mp hq).1
  · intro p hp
    obtain ⟨hp, hl⟩ := mem_row.mp hp
    obtain ⟨q, hq, rfl⟩ := b.bij.2.2 hp
    exact ⟨q, mem_row.mpr ⟨hq, (b.line q hq).symm.trans hl⟩, rfl⟩

-- Only the step from maximal rank can contribute a positive drop.
private theorem rowVar (b : Rows P x) (l : V) (f : ℝ → ℝ) (hf : Monotone f)
    {a d : ℝ} (ha : a ≤ d) (h : ∀ t, a ≤ f t ∧ f t ≤ d) :
    ∑ p ∈ row P l, |f (x p) - f (x (b.step p))| ≤ 2*(d-a) := by
  let g := fun p => f (x p) - f (x (b.step p))
  have hg : ∑ p ∈ row P l, g p = 0 := by
    dsimp [g]
    rw [Finset.sum_sub_distrib, b.sum_row l (fun p => f (x p)), sub_self]
  have key (z : ℝ) : |z| = 2 * max z 0 - z := by
    rcases le_total z 0 with hz | hz
    · rw [abs_of_nonpos hz, max_eq_right hz]; ring
    · rw [abs_of_nonneg hz, max_eq_left hz]; ring
  change ∑ p ∈ row P l, |g p| ≤ _
  simp_rw [key]
  rw [Finset.sum_sub_distrib, hg, sub_zero, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases (row P l).eq_empty_or_nonempty with h0 | h0
  · rw [h0, Finset.sum_empty]; exact sub_nonneg.mpr ha
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ b.r h0
  rw [Finset.sum_eq_single_of_mem m hm]
  · exact max_le (sub_le_sub (h _).2 (h _).1) (sub_nonneg.mpr ha)
  · intro p hp hne
    obtain ⟨hp', hl⟩ := mem_row.mp hp
    refine max_eq_right (sub_nonpos.mpr (hf (b.inc p hp' _ (b.bij.1 hp') (b.line p hp').symm ?_)))
    rcases b.suc p hp' with hs | ⟨_, hs⟩
    · omega
    · obtain ⟨hm', hl'⟩ := mem_row.mp hm
      have e := hl.trans hl'.symm
      exact (hne (b.inj p hp' m hm' e (le_antisymm (hmax p hp) (hs m hm' e)))).elim

theorem Rows.clip_var (b : Rows P x) (l : V) {a d : ℝ} (ha : a ≤ d) :
    ∑ p ∈ row P l, |clip a d (x p) - clip a d (x (b.step p))| ≤ 2*(d-a) := by
  exact rowVar b l (clip a d) (fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h))
    ha (fun _ => ⟨le_max_left _ _, max_le ha (min_le_left _ _)⟩)

theorem Rows.jump (b : Rows P x) (l : V) (a : ℝ) :
    ((row P l).filter fun p => (x p ≤ a ∧ a < x (b.step p)) ∨ (a < x p ∧ x (b.step p) ≤ a)).card ≤ 2 := by
  let flag := fun y : ℝ => if y ≤ a then (0 : ℝ) else 1
  have hm : Monotone flag := by
    intro u v huv
    dsimp [flag]
    split_ifs <;> linarith
  have hv := rowVar b l flag hm (show (0 : ℝ) ≤ 1 by norm_num) (by
    intro t; dsimp [flag]; split <;> norm_num)
  have H (u v : ℝ) : |flag u - flag v| =
      if (u ≤ a ∧ a < v) ∨ (a < u ∧ v ≤ a) then (1 : ℝ) else 0 := by
    by_cases hu : u ≤ a <;> by_cases hv : v ≤ a <;>
      simp only [flag, ← not_le, hu, hv] <;> norm_num
  simp_rw [H] at hv
  rw [Finset.sum_boole, sub_zero, mul_one] at hv
  exact_mod_cast hv

end Erdos104.T
