import Submission.Criteria

/-! # From profile certificates to colors on the progression -/

namespace E138

/-- Exceptional labels need only be discarded at frequencies at most `u`:
above that cutoff, the big word uses the exact key regardless of divisibility. -/
private def exceptionalSites {k : ℕ} (u : ℕ) (P : ℕ → ℕ) (C : ℕ) (y : Fin k → ℕ) :=
  Finset.univ.filter fun i => P (y i) ∣ C ∧ freq y (y i) ≤ u

private lemma card_exceptionalSites_le {k u U C : ℕ} {P : ℕ → ℕ} {y : Fin k → ℕ}
    (hy : ∀ i, y i < U) :
    (exceptionalSites u P C y).card ≤ ((Finset.range U).filter fun v => P v ∣ C).card * u := by
  let bad := (Finset.range U).filter fun v => P v ∣ C
  let low := bad.filter fun v => freq y v ≤ u
  have heq : exceptionalSites u P C y = Finset.univ.filter fun i => y i ∈ low := by
    ext i
    simp [exceptionalSites, low, bad, hy]
  calc
    (exceptionalSites u P C y).card = ∑ v ∈ low, freq y v := by
      rw [heq]
      exact (Finset.sum_card_fiberwise_eq_card_filter Finset.univ low y).symm
    _ ≤ ∑ _v ∈ low, u := Finset.sum_le_sum fun _v hv => (Finset.mem_filter.mp hv).2
    _ = low.card * u := by simp
    _ ≤ bad.card * u := Nat.mul_le_mul_right _ (Finset.card_filter_le ..)

private def supportSites {α : Type*} {k : ℕ} (w : Word α k) :=
  Finset.univ.filter fun i => (w i).isSome

/-- Each site is counted by a profile, or has an exceptional label of bounded frequency. -/
private lemma profile_cover {k : ℕ} (l u : ℕ) (P : ℕ → ℕ) (C : ℕ) (y e : Fin k → ℕ) :
    k ≤ mass (small l y) + (mass (med l u P C y e) +
      (mass (big u y e) + (exceptionalSites u P C y).card)) := by
  have hsub : Finset.univ ⊆ supportSites (small l y) ∪ (supportSites (med l u P C y e) ∪
      (supportSites (big u y e) ∪ exceptionalSites u P C y)) := by
    intro i _
    by_cases hd : P (y i) ∣ C <;> simp [supportSites, small, med, big, exceptionalSites, hd] <;> omega
  calc
    k = (Finset.univ : Finset (Fin k)).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := by
      grw [Finset.card_union_le, Finset.card_union_le, Finset.card_union_le]
      exact le_rfl

private def hitSites {α : Type*} {k : ℕ} (w : Word α k) (bit : α → Bool) (c : Bool) :=
  Finset.univ.filter fun i => (w i).map bit == some c

private lemma mem_hitSites_ite {α : Type*} {k : ℕ} {A : Fin k → Prop} [DecidablePred A]
    {key : Fin k → α} {bit : α → Bool} {c : Bool} {i : Fin k} :
    i ∈ hitSites (fun t => if A t then some (key t) else none) bit c ↔ A i ∧ bit (key i) = c := by
  by_cases hi : A i <;> simp [hitSites, hi]

/-- The creation and flip bounds in a certificate ensure both final colors occur. -/
theorem certificate_colors {k l u U C : ℕ} {q : ℝ} {P : ℕ → ℕ} {y e : Fin k → ℕ}
    {f : ℕ → Bool} {g j : ℕ × ℕ → Bool} (hk : 0 < k) (hlu : l ≤ u) (hq : 1 ≤ q)
    (hy : ∀ i, y i < U)
    (hbad : 1000 * (((Finset.range U).filter fun v => P v ∣ C).card * u) ≤ k)
    (h : Certificates l u q P C y e f g j) :
    ∀ c : Bool, ∃ i : Fin k, fullColor P f g j (y i, e i) = c := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hexc : ((exceptionalSites u P C y).card : ℝ) ≤ (k : ℝ) / 1000 := by
    apply (le_div_iff₀' (by norm_num : (0 : ℝ) < 1000)).mpr
    exact_mod_cast (Nat.mul_le_mul_left 1000 (card_exceptionalSites_le hy)).trans hbad
  intro c
  by_contra hn
  -- In the absence of a final hit, every intermediate hit must be flipped by `j`.
  have hj (i : Fin k) (hi : midColor f g (y i, e i % P (y i)) = c) :
      i ∈ hitSites (exactWord y e) j true := by
    cases hb : j (y i, e i) with
    | false => exact (hn ⟨i, by simpa [fullColor, hb] using hi⟩).elim
    | true => simp [hitSites, exactWord, hb]
  by_cases hs : (k : ℝ) / 4 ≤ mass (small l y)
  · -- A small hit is either exceptional, flipped by `g`, or still an intermediate hit.
    have hsub : hitSites (small l y) f c ⊆ exceptionalSites u P C y ∪
        (hitSites (residue P C y e) g true ∪ hitSites (exactWord y e) j true) := by
      intro i hi
      obtain ⟨hl, hf⟩ : freq y (y i) ≤ l ∧ f (y i) = c := mem_hitSites_ite.mp hi
      simp only [Finset.mem_union]
      by_cases hd : P (y i) ∣ C
      · exact Or.inl (by simp [exceptionalSites, hd, hl.trans hlu])
      right
      cases hg : g (y i, e i % P (y i)) with
      | true => exact Or.inl (by simp [hitSites, residue, hd, hg])
      | false => exact Or.inr (hj i (by simpa [midColor, hg] using hf))
    have hu : hits (small l y) f c ≤ (exceptionalSites u P C y).card +
        (hits (residue P C y e) g true + hits (exactWord y e) j true) := calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := by
        grw [Finset.card_union_le, Finset.card_union_le]
        exact le_rfl
    have hu' := (Nat.cast_le (α := ℝ)).mpr hu
    push_cast at hu'
    have hrate : Real.exp (-q) * (k : ℝ) ≤ k := by
      simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (show -q ≤ 0 by linarith)) hk'.le
    have he : (1 / 10 : ℝ) < Real.exp (-1) := lt_trans (by norm_num) Real.exp_neg_one_gt_d9
    linarith only [hu', h.smallHits hs c, hexc, h.gFlips, h.jFlips, hrate,
      mul_lt_mul_of_pos_right he hk', hk']
  by_cases hm : (k : ℝ) / 4 ≤ mass (med l u P C y e)
  · have hsub : hitSites (med l u P C y e) (midColor f g) c ⊆ hitSites (exactWord y e) j true := by
      intro i hi
      exact hj i (mem_hitSites_ite.mp hi).2
    have hu : (hits (med l u P C y e) (midColor f g) c : ℝ) ≤ hits (exactWord y e) j true := by
      exact_mod_cast Finset.card_le_card hsub
    linarith only [hu, h.medHits hm c, h.jFlips, mul_pos (Real.exp_pos (-q)) hk']
  -- If neither smaller profile dominates, the cover forces enough mass on the big word.
  have hcover := (Nat.cast_le (α := ℝ)).mpr (profile_cover l u P C y e)
  push_cast at hcover
  have hb : (k : ℝ) / 4 ≤ mass (big u y e) := by linarith only [hcover, hs, hm, hexc, hk']
  have hpos : 0 < (hitSites (big u y e) (fullColor P f g j) c).card := by
    have : (0 : ℝ) < hits (big u y e) (fullColor P f g j) c :=
      lt_of_lt_of_le (by positivity) (h.bigHits hb c)
    exact_mod_cast this
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact hn ⟨i, (mem_hitSites_ite.mp hi).2⟩

end E138
