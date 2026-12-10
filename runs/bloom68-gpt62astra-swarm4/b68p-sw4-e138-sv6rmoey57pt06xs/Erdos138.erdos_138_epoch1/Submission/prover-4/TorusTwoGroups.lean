import Submission.TorusDelete

/-! # Simultaneous avoidance for two finite groups of word events -/

namespace Torus138

open Finset

/-- At a fixed key, charge at most `c` to each of at most `m` incident events. -/
private theorem incident_sum_le {J : Type*} (U : Finset J) (q : J → Prop) [DecidablePred q]
    (f : J → ℝ) {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (hm : (U.filter q).card ≤ m)
    (hf : ∀ j ∈ U, f j ≤ c) : ∑ j ∈ U.filter q, f j ≤ (m : ℝ) * c := by
  calc
    _ ≤ ((U.filter q).card : ℝ) * c := by
      simpa only [nsmul_eq_mul] using
        sum_le_card_nsmul (U.filter q) f c (fun j hj => hf j (mem_filter.mp hj).1)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hc

/-- Two event groups share one bit table. The indices are tagged, so neither the groups
nor their word supports need to be disjoint. -/
theorem exists_avoid_two_groups {I A B : Type*} [DecidableEq I]
    {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset A) (T : Finset B) (w : A → Fin k → I) (v : B → Fin k → I)
    (badW : A → Finset I → Prop) (badV : B → Finset I → Prop)
    (m n : ℕ) (e d : ℝ) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hcW : ∀ i : I, (S.filter (fun a => i ∈ wordKeys (w a))).card ≤ m)
    (hcV : ∀ i : I, (T.filter (fun b => i ∈ wordKeys (v b))).card ≤ n)
    (heW : ∀ a ∈ S, bitProb p (wordKeys (w a)) (badW a) ≤ e)
    (heV : ∀ b ∈ T, bitProb p (wordKeys (v b)) (badV b) ≤ d)
    (hbudget : (m : ℝ) * e + (n : ℝ) * d ≤ 1 / (4 * (k : ℝ))) :
    ∃ r : Finset I, (∀ a ∈ S, ¬badW a (r ∩ wordKeys (w a))) ∧
      ∀ b ∈ T, ¬badV b (r ∩ wordKeys (v b)) := by
  let W : A ⊕ B → Fin k → I := Sum.elim w v
  let keys (j : A ⊕ B) := wordKeys (W j)
  let bad : A ⊕ B → Finset I → Prop := Sum.elim badW badV
  have hsum (i : I) : ∑ j ∈ (S.disjSum T).filter (fun j => i ∈ keys j),
      bitProb p (keys j) (bad j) ≤ 1 / (4 * (k : ℝ)) := by
    have hfilter : (S.disjSum T).filter (fun j => i ∈ keys j) =
        (S.filter (fun a => i ∈ wordKeys (w a))).disjSum (T.filter (fun b => i ∈ wordKeys (v b))) := by
      ext j
      cases j <;> simp [keys, W]
    rw [hfilter, sum_disjSum]
    exact (add_le_add (incident_sum_le S _ _ he (hcW i) heW)
      (incident_sum_le T _ _ hd (hcV i) heV)).trans hbudget
  let t₀ : Fin k := ⟨0, by omega⟩
  obtain ⟨r, hr⟩ := exists_avoid_bits (S.disjSum T) keys bad hk hp hp1
    (fun j _ => ⟨_, mem_wordKeys_apply (W j) t₀⟩) (fun j _ => card_wordKeys (W j)) hsum
  exact ⟨r, fun a ha => hr (.inl a) (inl_mem_disjSum.mpr ha),
    fun b hb => hr (.inr b) (inr_mem_disjSum.mpr hb)⟩

end Torus138
