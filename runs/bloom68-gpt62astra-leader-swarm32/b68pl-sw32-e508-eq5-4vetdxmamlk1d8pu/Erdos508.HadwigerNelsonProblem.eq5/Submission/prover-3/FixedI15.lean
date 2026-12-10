import Mathlib

/-! # Near-identity maps preserving two angular marks have three distinct fixed directions. -/

open Set Function Filter Real
open scoped Topology

namespace HN

/-- For a small displacement preserving two closed marks with opposite prescribed neighborhoods,
a fixed point lies between them. -/
theorem fixed15_interval {f : ℝ → ℝ} {a b δ : ℝ} {P Q : Set ℝ}
    (hab : a ≤ b) (hP : IsClosed P) (hQ : IsClosed Q)
    (ha : a ∈ P) (hb : b ∈ Q)
    (hgapb : ∀ x ∈ P ∩ Icc a b, x ≤ b - δ)
    (hgapa : ∀ x ∈ Q ∩ Icc a b, a + δ ≤ x)
    (hf : ContinuousOn f (Icc a b))
    (hPa : MapsTo f (P ∩ Icc a b) P) (hQa : MapsTo f (Q ∩ Icc a b) Q)
    (hδ : ∀ x ∈ Icc a b, |f x - x| ≤ δ) : ∃ x ∈ Icc a b, f x = x := by
  obtain ⟨p, hp, hpmax⟩ := (isCompact_Icc.inter_left hP).exists_isGreatest
    (show (P ∩ Icc a b).Nonempty from ⟨a, ha, le_rfl, hab⟩)
  obtain ⟨q, hq, hqmin⟩ := (isCompact_Icc.inter_left hQ).exists_isLeast
    (show (Q ∩ Icc a b).Nonempty from ⟨b, hb, hab, le_rfl⟩)
  have hp' : f p ≤ p := by
    by_contra! hh
    apply hh.not_ge
    apply hpmax
    refine ⟨hPa hp, hp.2.1.trans hh.le, ?_⟩
    linarith [(abs_le.mp (hδ p hp.2)).2, hgapb _ hp]
  have hq' : q ≤ f q := by
    by_contra! hh
    apply hh.not_ge
    apply hqmin
    refine ⟨hQa hq, ?_, hh.le.trans hq.2.2⟩
    linarith [(abs_le.mp (hδ q hq.2)).1, hgapa _ hq]
  exact isPreconnected_Icc.intermediate_value₂ hp.2 hq.2 hf continuousOn_id hp' hq'

/-- Starting with just disjoint opposite-endpoint marks, extract a uniform positive displacement
bound. No disjointness of the two closed sets away from the endpoints is needed. -/
theorem fixed15_radius {a b : ℝ} {P Q : Set ℝ} (hab : a ≤ b)
    (hP : IsClosed P) (hQ : IsClosed Q)
    (haP : a ∈ P) (hbQ : b ∈ Q) (haQ : a ∉ Q) (hbP : b ∉ P) :
    ∃ δ > 0, ∀ (f : ℝ → ℝ), ContinuousOn f (Icc a b) →
      MapsTo f (P ∩ Icc a b) P → MapsTo f (Q ∩ Icc a b) Q →
      (∀ x ∈ Icc a b, |f x - x| ≤ δ) → ∃ x ∈ Icc a b, f x = x := by
  obtain ⟨ra, hra, hBallA⟩ := Metric.isOpen_iff.mp hQ.isOpen_compl a haQ
  obtain ⟨rb, hrb, hBallB⟩ := Metric.isOpen_iff.mp hP.isOpen_compl b hbP
  refine ⟨min ra rb, lt_min hra hrb, fun f hf hPa hQa hδ ↦
    fixed15_interval hab hP hQ haP hbQ ?_ ?_ hf hPa hQa hδ⟩
  · rintro x ⟨hxP, hax, hxb⟩
    have hge : rb ≤ b - x := by
      by_contra! hlt
      apply hBallB (a := x) ?_ hxP
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxb), neg_sub] using hlt
    linarith [min_le_right ra rb]
  · rintro x ⟨hxQ, hax, hxb⟩
    have hge : ra ≤ x - a := by
      by_contra! hlt
      apply hBallA (a := x) ?_ hxQ
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hax)] using hlt
    linarith [min_le_left ra rb]

/-- If two closed marks on the real-angle line are interchanged by rotation through 60 degrees,
any small self-map preserving both marks (not necessarily bijective) has fixed points in at least
three distinct directions. The radius depends only on the marks and the starting exclusive mark. -/
theorem fixed15_three {P Q : Set ℝ} {a : ℝ} (hP : IsClosed P) (hQ : IsClosed Q)
    (haP : a ∈ P) (haQ : a ∉ Q)
    (hrotP : ∀ t, t + π / 3 ∈ P ↔ t ∈ Q) (hrotQ : ∀ t, t + π / 3 ∈ Q ↔ t ∈ P) :
    ∃ δ > 0, ∀ (f : ℝ → ℝ), ContinuousOn f (Icc a (a + 5 * (π / 3))) →
      MapsTo f P P → MapsTo f Q Q → (∀ t ∈ Icc a (a + 5 * (π / 3)), |f t - t| ≤ δ) →
      ∃ t₀ t₁ t₂ : ℝ, f t₀ = t₀ ∧ f t₁ = t₁ ∧ f t₂ = t₂ ∧
        Circle.exp t₀ ≠ Circle.exp t₁ ∧ Circle.exp t₀ ≠ Circle.exp t₂ ∧
        Circle.exp t₁ ≠ Circle.exp t₂ := by
  let d : ℝ := π / 3
  have hd : 0 < d := by dsimp [d]; positivity
  let s (n : ℕ) := a + n * d
  have hstep (n : ℕ) : s (n + 1) = s n + d := by simp [s, Nat.cast_add]; ring
  have hmarks (n : ℕ) :
      (s (2*n) ∈ P ∧ s (2*n) ∉ Q) ∧ (s (2*n+1) ∉ P ∧ s (2*n+1) ∈ Q) := by
    induction n with
    | zero => simp [s, d, hrotP, hrotQ, haP, haQ]
    | succ n ih =>
      have h₁ := hrotP (s (2*n+1)); have h₂ := hrotQ (s (2*n+1))
      have h₃ := hrotP (s (2*(n+1))); have h₄ := hrotQ (s (2*(n+1)))
      change (s (2*n+1) + d ∈ P) ↔ _ at h₁
      change (s (2*n+1) + d ∈ Q) ↔ _ at h₂
      change (s (2*(n+1)) + d ∈ P) ↔ _ at h₃
      change (s (2*(n+1)) + d ∈ Q) ↔ _ at h₄
      rw [← hstep, show 2*n+1+1 = 2*(n+1) by omega] at h₁ h₂
      rw [← hstep] at h₃ h₄
      exact ⟨⟨h₁.mpr ih.2.2, mt h₂.mp ih.2.1⟩,
        ⟨mt h₃.mp (mt h₂.mp ih.2.1), h₄.mpr (h₁.mpr ih.2.2)⟩⟩
  have hs {m n : ℕ} (h : m < n) : s m < s n := by
    dsimp [s]; exact add_lt_add_right (mul_lt_mul_of_pos_right (show (m : ℝ) < n by exact_mod_cast h) hd) _
  have hh (j : ℕ) := fixed15_radius (hs (Nat.lt_succ_self (2*j))).le hP hQ
    (hmarks j).1.1 (hmarks j).2.2 (hmarks j).1.2 (hmarks j).2.1
  obtain ⟨δ₀, hδ₀, h₀⟩ := hh 0
  obtain ⟨δ₁, hδ₁, h₁⟩ := hh 1
  obtain ⟨δ₂, hδ₂, h₂⟩ := hh 2
  let δ := min δ₀ (min δ₁ δ₂)
  refine ⟨δ, lt_min hδ₀ (lt_min hδ₁ hδ₂), ?_⟩
  intro f hfc hfp hfq hδ
  have hfc' : ContinuousOn f (Icc (s 0) (s 5)) := by simpa [s, d] using hfc
  have hδ' : ∀ t ∈ Icc (s 0) (s 5), |f t - t| ≤ δ := by simpa [s, d] using hδ
  have hsub (j : ℕ) (hj : j < 3) : Icc (s (2*j)) (s (2*j+1)) ⊆ Icc (s 0) (s 5) := by
    have hmono : Monotone s := StrictMono.monotone (fun _ _ h ↦ hs h)
    exact Icc_subset_Icc (hmono (Nat.zero_le _)) (hmono (by omega))
  have hfun (j : ℕ) (hj : j < 3) : ContinuousOn f (Icc (s (2*j)) (s (2*j+1))) :=
    hfc'.mono (hsub j hj)
  have hsmall {r : ℝ} (j : ℕ) (hj : j < 3) (hr : δ ≤ r) :
      ∀ t ∈ Icc (s (2*j)) (s (2*j+1)), |f t - t| ≤ r := fun t ht ↦
    (hδ' t (hsub j hj ht)).trans hr
  obtain ⟨t₀, ht₀, he₀⟩ := h₀ f (hfun 0 (by decide)) (fun _ h ↦ hfp h.1)
    (fun _ h ↦ hfq h.1) (hsmall 0 (by decide) (min_le_left ..))
  obtain ⟨t₁, ht₁, he₁⟩ := h₁ f (hfun 1 (by decide)) (fun _ h ↦ hfp h.1)
    (fun _ h ↦ hfq h.1) (hsmall 1 (by decide) ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨t₂, ht₂, he₂⟩ := h₂ f (hfun 2 (by decide)) (fun _ h ↦ hfp h.1)
    (fun _ h ↦ hfq h.1) (hsmall 2 (by decide) ((min_le_right ..).trans (min_le_right ..)))
  have he := Circle.exp_injOn_Icc (a := s 0) (b := s 5) (by
    dsimp [s, d]; norm_num; linarith [Real.pi_pos])
  have h₀₁ : t₀ < t₁ := (ht₀.2.trans_lt (hs (m := 1) (n := 2) (by decide))).trans_le ht₁.1
  have h₁₂ : t₁ < t₂ := (ht₁.2.trans_lt (hs (m := 3) (n := 4) (by decide))).trans_le ht₂.1
  exact ⟨t₀, t₁, t₂, he₀, he₁, he₂,
    fun x ↦ h₀₁.ne (he (hsub 0 (by decide) ht₀) (hsub 1 (by decide) ht₁) x),
    fun x ↦ (h₀₁.trans h₁₂).ne (he (hsub 0 (by decide) ht₀) (hsub 2 (by decide) ht₂) x),
    fun x ↦ h₁₂.ne (he (hsub 1 (by decide) ht₁) (hsub 2 (by decide) ht₂) x)⟩

end HN
