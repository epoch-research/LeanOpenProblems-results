import Submission.Mix
import Submission.WingDef

/-!
# Collisions away from the two opposite final blocks

We mix the relative permutation of two visits. This cancels any common
initial path, even if a sample from that path is used again at the end.
-/

namespace EP713
open Finset
open scoped Classical BigOperators

section
variable {X I : Type} {n : ℕ} {δ : ℝ} {P : ℕ → I → Equiv.Perm X}

/-- Both positions are in the final block on opposite wings. -/
def OppEnd (z w : Pos n) : Prop := ∃ (b : Bool) (i j : Fin n),
    z = some (b, 4, i) ∧ w = some (!b, 4, j)

namespace BasicRare

private def put (s : Five I) (k : Fin 5) (a : I) : Five I :=
  match k.val with
  | 0 => (a, s.2)
  | 1 => (s.1, (a, s.2.1.2), s.2.2)
  | 2 => (s.1, (s.2.1.1, a, s.2.1.2.2), s.2.2)
  | 3 => (s.1, (s.2.1.1, s.2.1.2.1, a), s.2.2)
  | _ => (s.1, s.2.1, a)

private lemma get_put (s : Five I) (k : Fin 5) (a : I) : fiveGet (put s k a) k = a := by
  fin_cases k <;> rfl

private lemma cancel_common (u v t : Equiv.Perm X) : u * t * (v * t)⁻¹ = u * v⁻¹ := by
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

/-- For a visit in a middle block the private sample occurs only as the
rightmost factor, and it is used for a whole block. -/
private lemma middle_form (P : ℕ → I → Equiv.Perm X) (s : Five I) (b : Bool)
    {i : Fin 5} (j : Fin n) (hi₀ : i ≠ 0) (hi₄ : i ≠ 4) :
    ∃ u : Equiv.Perm X, ∀ a : I,
      visit P (put s (slot b 0) a) (some (b, i, j)) = u * P n a := by
  fin_cases i
  · exact (hi₀ rfl).elim
  · refine ⟨P (j.val+1) s.2.1.1, fun a => ?_⟩
    cases b <;> rfl
  · refine ⟨P (j.val+1) s.2.1.2.1 * P n s.2.1.1, fun a => ?_⟩
    rw [mul_assoc]
    cases b <;> rfl
  · refine ⟨P (j.val+1) s.2.1.2.2 * (P n s.2.1.2.1 * P n s.2.1.1), fun a => ?_⟩
    rw [mul_assoc]
    cases b <;> rfl
  · exact (hi₄ rfl).elim

private lemma other_fixed (P : ℕ → I → Equiv.Perm X) {b c : Bool} (hbc : b ≠ c)
    (i : Fin 5) (j : Fin n) (s : Five I) (a : I) :
    visit P (put s (slot b 0) a) (some (c, i, j)) = visit P s (some (c, i, j)) := by
  rw [show c = !b from Bool.eq_not_iff.mpr hbc.symm]
  cases b <;> fin_cases i <;> rfl

/-- When the later block is internal, varying its sample affects only
its last prefix, leaving the earlier visit fixed. -/
private lemma inner_form (P : ℕ → I → Equiv.Perm X) (b : Bool) {i k : Fin 5}
    (j l : Fin n) (hik : i < k) (hk : k ≠ 4) (s : Five I) (a : I) :
    visit P (put s k a) (some (b, k, l)) = P (l.val+1) a * before (P n) s b k ∧
    visit P (put s k a) (some (b, i, j)) = visit P s (some (b, i, j)) := by
  fin_cases k <;> try exact (hk rfl).elim
  all_goals fin_cases i <;> simp [Fin.lt_def] at hik
  all_goals cases b <;> exact ⟨rfl, rfl⟩

variable [Fintype X] [Fintype I] [Nonempty I]

/-- To mix a function of the five samples it suffices to mix it on every
slice obtained by varying one particular sample. Exchange that coordinate
with an extra, independent sample. -/
private lemma vary {Q : Five I → Equiv.Perm X} (k : Fin 5)
    (h : ∀ s, Mix (fun a => Q (put s k a)) δ) : Mix Q δ := by
  let σ : Five I × I → Five I × I := fun z => (put z.1 k z.2, fiveGet z.1 k)
  have hσ : Function.Involutive σ := by
    intro z
    fin_cases k <;> rfl
  intro f hf₀ hf₁
  let g (s : Five I) := 𝔼 x, f x (Q s x)
  calc
    _ = 𝔼 z : Five I × I, g z.1 := by
      symm
      rw [← univ_product_univ, expect_product]
      simp only [Fintype.expect_const, g]
    _ = 𝔼 z : Five I × I, g (put z.1 k z.2) := by
      symm
      exact Fintype.expect_equiv (hσ.toPerm σ) _ _ fun _ => rfl
    _ ≤ _ := by
      rw [← univ_product_univ, expect_product]
      exact expect_le univ_nonempty fun s _ => h s f hf₀ hf₁

variable [Nonempty X]

private lemma mix_left {Q : I → Equiv.Perm X} (h : Mix Q δ) (u : Equiv.Perm X) :
    Mix (fun a => u * Q a) δ := by
  simpa only [mul_one] using h.lr u 1

private lemma mix_right {Q : I → Equiv.Perm X} (h : Mix Q δ) (u : Equiv.Perm X) :
    Mix (fun a => Q a * u) δ := by
  simpa only [one_mul] using h.lr 1 u

private lemma prefix_mix (h : Scatter P n δ) (j : Fin n) : Mix (P (j.val+1)) δ := by
  rcases lt_or_eq_of_le (show j.val+1 ≤ n from j.isLt) with hj | hj
  · simpa only [h.start, inv_one, mul_one] using
      (h.part 0 (j.val+1) (by omega) (by omega) (by omega)).one
  · rw [hj]
    exact h.full

private def RelativeMix (P : ℕ → I → Equiv.Perm X) (δ : ℝ) (z w : Pos n) : Prop :=
  Mix (fun s : Five I => visit P s z * (visit P s w)⁻¹) δ

private lemma RelativeMix.symm {z w : Pos n} (h : RelativeMix P δ z w) :
    RelativeMix P δ w z := by
  unfold RelativeMix at *
  simpa only [mul_inv_rev, inv_inv] using h.inv

/-- Inside one block the relative permutation is a nonempty proper interval. -/
private lemma same_block (h : Scatter P n δ) (b : Bool) (i : Fin 5) {j l : Fin n}
    (hjl : j < l) : RelativeMix P δ (some (b, i, l)) (some (b, i, j)) := by
  unfold RelativeMix
  apply vary (slot b i)
  intro s
  simp only [visit, cancel_common, get_put]
  exact (h.part (j.val+1) (l.val+1) (by omega) (by omega) (by omega)).one

/-- Up to the final block, vary the private outer sample against a visit
which does not use it (the start or any visit on the other wing). -/
private lemma outer (h : Scatter P n δ) (b : Bool) {i : Fin 5} (j : Fin n) (hi : i ≠ 4)
    {z : Pos n} (hz : ∀ s a, visit P (put s (slot b 0) a) z = visit P s z) :
    RelativeMix P δ (some (b, i, j)) z := by
  unfold RelativeMix
  apply vary (slot b 0)
  intro s
  simp only [hz]
  apply mix_right
  by_cases hi₀ : i = 0
  · subst i
    have he (a : I) : visit P (put s (slot b 0) a) (some (b, 0, j)) = P (j.val+1) a * 1 := by
      cases b <;> rfl
    simp only [he, mul_one]
    exact prefix_mix h j
  · obtain ⟨u, hu⟩ := middle_form P s b j hi₀ hi
    simp only [hu]
    exact mix_left h.full u

/-- Against the start or the first block, the last block can use the
independent full sample in slot 1. -/
private lemma last_vs_start (h : Scatter P n δ) (b : Bool) (l : Fin n)
    {z : Pos n} (hz : ∀ s a, visit P (put s 1 a) z = visit P s z) :
    RelativeMix P δ (some (b, 4, l)) z := by
  unfold RelativeMix
  apply vary 1
  intro s
  have he (a : I) : visit P (put s 1 a) (some (b, 4, l)) =
      P (l.val+1) (outside b s) *
      (P n s.2.1.2.2 * P n s.2.1.2.1 * P n a * P n (outside b s)) := by
    cases b <;> rfl
  simp only [hz, he]
  exact mix_right (mix_left (h.full.lr _ _) _) _

/-- Against a middle block, cancel the shared first block. This frees the
private sample to mix the prefix in the last block. -/
private lemma last_vs_middle (h : Scatter P n δ) (b : Bool) {i : Fin 5} (j l : Fin n)
    (hi₀ : i ≠ 0) (hi₄ : i ≠ 4) :
    RelativeMix P δ (some (b, 4, l)) (some (b, i, j)) := by
  unfold RelativeMix
  apply vary (slot b 0)
  intro s
  obtain ⟨u, hu⟩ := middle_form P s b j hi₀ hi₄
  have he (a : I) : visit P (put s (slot b 0) a) (some (b, 4, l)) =
      P (l.val+1) a * (midPerm (P n) s.2.1 * P n a) := by
    cases b <;> rfl
  simp only [hu, he, ← mul_assoc, cancel_common]
  exact mix_right (mix_right (prefix_mix h l) _) _

private lemma inner_vs_earlier (h : Scatter P n δ) (b : Bool) {i k : Fin 5} (j l : Fin n)
    (hik : i < k) (hk : k ≠ 4) :
    RelativeMix P δ (some (b, k, l)) (some (b, i, j)) := by
  unfold RelativeMix
  apply vary k
  intro s
  have he := inner_form P b j l hik hk s
  simp only [fun a => (he a).1, fun a => (he a).2]
  exact mix_right (mix_right (prefix_mix h l) _) _

private lemma later (h : Scatter P n δ) (b : Bool) {i k : Fin 5} (j l : Fin n) (hik : i < k) :
    RelativeMix P δ (some (b, k, l)) (some (b, i, j)) := by
  by_cases hk : k = 4
  · subst k
    by_cases hi : i = 0
    · subst i
      apply last_vs_start h
      intro s a
      cases b <;> rfl
    · exact last_vs_middle h b j l hi hik.ne
  · exact inner_vs_earlier h b j l hik hk

private lemma from_start (h : Scatter P n δ) (b : Bool) (i : Fin 5) (j : Fin n) :
    RelativeMix P δ (some (b, i, j)) none := by
  by_cases hi : i = 4
  · subst i
    exact last_vs_start h b j (fun _ _ => rfl)
  · exact outer h b j hi (fun _ _ => rfl)

private lemma relative_mix (h : Scatter P n δ) (z w : Pos n) (hne : z ≠ w)
    (hno : ¬ OppEnd z w) : RelativeMix P δ z w := by
  rcases z with _ | ⟨b, i, j⟩ <;> rcases w with _ | ⟨c, k, l⟩
  · exact (hne rfl).elim
  · exact (from_start h c k l).symm
  · exact from_start h b i j
  by_cases hb : b = c
  · subst c
    rcases lt_trichotomy i k with hik | rfl | hki
    · exact (later h b j l hik).symm
    · rcases lt_trichotomy j l with hjl | rfl | hlj
      · exact (same_block h b i hjl).symm
      · exact (hne rfl).elim
      · exact same_block h b i hlj
    · exact later h b l j hki
  · -- On opposite wings choose a nonfinal visit and vary its private sample.
    by_cases hi : i = 4
    · have hk : k ≠ 4 := by
        intro hk
        apply hno
        exact ⟨b, j, l, by rw [hi], by rw [hk, Bool.eq_not_iff.mpr (Ne.symm hb)]⟩
      exact (outer h c l hk (other_fixed P (Ne.symm hb) i j)).symm
    · exact outer h b j hi (other_fixed P hb k l)

end BasicRare
end

variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]
    {n : ℕ} {δ : ℝ} {P : ℕ → I → Equiv.Perm X}

/-- Two distinct visits collide with probability at most `1 / |X| + δ`,
unless both are in the final blocks on opposite wings. -/
theorem basic_rare (h : Scatter P n δ) (z w : Pos n) (hne : z ≠ w) (hno : ¬ OppEnd z w) :
    (𝔼 s : Five I, 𝔼 x, Round.err (visit P s z x ≠ visit P s w x)) ≤
        (Fintype.card X:ℝ)⁻¹ + δ := by
  have hm : Mix (fun s : Five I => visit P s z * (visit P s w)⁻¹) δ :=
    BasicRare.relative_mix h z w hne hno
  -- Use the second visit as the uniform point for the fixed-point test.
  refine le_trans (le_of_eq ?_) (hm.agree 1)
  refine expect_congr rfl fun s _ => Fintype.expect_equiv (visit P s w) _ _ fun x => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
    Equiv.Perm.one_apply]

end EP713
