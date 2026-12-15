import Submission.TransferSetup

/-!
# Row bounds for a sliding window

At a fixed vertex, each auxiliary set gives at most one destination. Restricting
that destination modulo a different prime also restricts the auxiliary product
to one residue class. Thus the two row estimates follow from `thin` and `sparse`.
-/
noncomputable section
namespace ET.WR
open Finset Pad Transfer

variable {P Q S : Finset ℕ} {u : Cutoff} {J k j l x p : ℕ} {B δ : ℝ}

lemma coefficient_nonneg (j d : ℕ) : 0 ≤ coefficient j d := by
  unfold coefficient
  positivity

lemma coefficient_le (h : Ready P Q u J k B δ) (hp : p ∈ P) (hs : S ∈ active Q j l p) :
    coefficient j (step p S) ≤ 1 / (2 * (2:ℝ)^j) := by
  obtain ⟨hl, hu⟩ := active_bounds h hp hs
  have hd : (2:ℝ)^j ≤ step p S := by exact_mod_cast hl
  have hw : 2 * 2^j ≤ width j - step p S := by unfold width; omega
  exact div_le_div₀ zero_le_one (div_le_one_of_le₀ hd (by positivity))
    (by positivity) (by exact_mod_cast hw)

/-- All routes leaving the same vertex have the same orientation. -/
lemma route_pair {i t t' : Vertex j} {d d' : ℕ} (ht : route i t d) (ht' : route i t' d') :
    t.1 = t'.1 ∧ ((pos t = pos i + d ∧ pos t' = pos i + d') ∨
      (pos i = pos t + d ∧ pos i = pos t' + d')) := by
  rcases ht with ⟨hi, ht, h₁⟩ | ⟨hi, ht, h₁⟩ <;>
    rcases ht' with ⟨hi', ht', h₂⟩ | ⟨hi', ht', h₂⟩
  · exact ⟨ht.trans ht'.symm, .inl ⟨h₁, h₂⟩⟩
  · cases hi.symm.trans hi'
  · cases hi.symm.trans hi'
  · exact ⟨ht.trans ht'.symm, .inr ⟨h₁, h₂⟩⟩

lemma route_unique {i t t' : Vertex j} {d : ℕ} (ht : route i t d) (ht' : route i t' d) :
    t = t' := by
  obtain ⟨he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := route_pair ht ht'
  · exact Prod.ext he (Fin.ext (h₁.trans h₂.symm))
  · exact Prod.ext he (Fin.ext (Nat.add_right_cancel (h₁.symm.trans h₂)))

/-- Bound the mass arriving in `T` by the retained mass of any family `C`
covering the contributing auxiliary sets. -/
lemma row_le (h : Ready P Q u J k B δ) (hp : p ∈ P) (i : Vertex j)
    (T : Finset (Vertex j)) (C : Finset (Finset ℕ))
    (hC : ∀ S ∈ active Q j l p, ∀ t ∈ T, route i t (step p S) → S ∈ C) :
    (∑ t ∈ T, weight Q u j l x i p t) ≤
      (∑ S ∈ C, post Q (x+pos i) S * u (x+pos i) S) / (2 * (2:ℝ)^j) := by
  have hm (S : Finset ℕ) : 0 ≤ post Q (x+pos i) S * u (x+pos i) S :=
    mul_nonneg (post_nonneg ..) (h.range _ _).1
  unfold weight
  rw [sum_comm, ← sum_filter_of_ne (p := fun S ↦ ∃ t ∈ T, route i t (step p S)) ?_, sum_div]
  · refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg ?_
      (fun S _ _ ↦ div_nonneg (hm S) (by positivity)))
    · intro S hS
      obtain ⟨hs, t, ht, hr⟩ := mem_filter.mp hS
      rw [sum_eq_single_of_mem t ht, if_pos hr]
      · refine (mul_le_of_le_one_right (mul_nonneg (coefficient_nonneg ..) (hm S))
          (h.range _ _).2).trans ?_
        rw [← inv_mul_eq_div, ← one_div]
        exact mul_le_mul_of_nonneg_right (coefficient_le h hp hs) (hm S)
      · exact fun t' _ hne ↦ if_neg fun hr' ↦ hne (route_unique hr' hr)
    · intro S hS
      obtain ⟨hs, t, ht, hr⟩ := mem_filter.mp hS
      exact hC S hs t ht hr
  · intro S _ hne
    obtain ⟨t, ht, hnt⟩ := exists_ne_zero_of_sum_ne_zero hne
    refine ⟨t, ht, ?_⟩
    by_contra hr
    exact hnt (if_neg hr)

/-- If `p` is invertible modulo `s`, the arrival residue determines the
auxiliary product modulo `s` in either orientation. -/
lemma period_residue {s : ℕ} (hc : s.Coprime p) (i : Vertex j) (a : ℕ) :
    ∃ b : ℕ, ∀ (S : Finset ℕ) (t : Vertex j),
      pos t % s = a → route i t (step p S) → period S % s = b := by
  by_cases h : ∃ (S : Finset ℕ) (t : Vertex j), pos t % s = a ∧ route i t (step p S)
  · obtain ⟨S₀, t₀, ht₀, hr₀⟩ := h
    refine ⟨period S₀ % s, ?_⟩
    intro S t ht hr
    have he : pos t ≡ pos t₀ [MOD s] := ht.trans ht₀.symm
    apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    change step p S ≡ step p S₀ [MOD s]
    rcases (route_pair hr hr₀).2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · apply Nat.ModEq.add_left_cancel' (pos i)
      rwa [← h₁, ← h₂]
    · apply he.add_left_cancel
      rw [← h₁, ← h₂]
  · exact ⟨0, fun S t ht hr ↦ (h ⟨S, t, ht, hr⟩).elim⟩

end ET.WR

namespace ET.Transfer
open Finset Pad

theorem window_rows {P Q : Finset ℕ} {u : Cutoff} {J k : ℕ} {B δ : ℝ}
    (h : Ready P Q u J k B δ) (j l x : ℕ) :
    Walk.Rows P (@pos j) (weight Q u j l x) (B / (2 * (2:ℝ)^j)) (2^k) := by
  constructor
  · intro i p _ t
    refine sum_nonneg fun S _ ↦ ?_
    split
    · exact mul_nonneg (mul_nonneg (WR.coefficient_nonneg ..)
        (mul_nonneg (post_nonneg ..) (h.range _ _).1)) (h.range _ _).1
    · exact le_rfl
  · intro i p hp
    refine (WR.row_le h hp i univ _ ?_).trans
      (div_le_div_of_nonneg_right (h.thin p hp (x+pos i) j) (by positivity))
    intro S hs _ _ _
    exact mem_filter.mpr ⟨mem_active hs, (mem_filter.mp hs).2.1⟩
  · intro i p hp s hs hne a
    have hc := (Nat.coprime_primes (h.prime s hs) (h.prime p hp)).mpr hne
    obtain ⟨b, hb⟩ := WR.period_residue hc i a
    have hr := WR.row_le (x := x) (l := l) h hp i (univ.filter fun t ↦ pos t % s = a)
      (Q.powerset.filter fun S ↦ period S % s = b) fun S hS t ht he ↦
        mem_filter.mpr ⟨mem_active hS, hb S t (mem_filter.mp ht).2 he⟩
    refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.sparse s hs (x+pos i) b) (by positivity)

end ET.Transfer
