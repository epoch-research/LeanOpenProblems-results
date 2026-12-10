import Submission.Core

/-! # Clustering in the $p$-adic prefix tree

When two partners have long opposite prefixes relative to the same anchor,
they have long equal prefixes relative to one another. Once the first
retained residues coincide they cannot be opposite at *any* retained level.
-/

namespace Erdos126

private lemma plus_levels_mono {p j k a b : ℕ} (h : j ≤ k) (H : hitPlus p k a b) :
    hitPlus p j a b := by
  refine ⟨H.1, ?_⟩
  have he := congrArg (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))) H.2
  simpa only [unitRes, map_natCast, map_neg] using he

private lemma hit_common_minus {p j x a b : ℕ}
    (A : hitPlus p j x a) (B : hitPlus p j x b) : hitMinus p j a b := by
  exact ⟨A.1.symm.trans B.1, neg_injective (A.2.symm.trans B.2)⟩

private lemma unitRes_ne_neg {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    unitRes p (startLvl p) a ≠ -unitRes p (startLvl p) a := by
  intro he
  have hd : p ^ startLvl p ∣ 2 * ordCompl[p] a := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat, two_mul, Nat.cast_add, unitRes] using
      (eq_neg_iff_add_eq_zero.mp he)
  have hl := ((Nat.coprime_ordCompl hp ha.ne').pow_left (startLvl p)).dvd_of_dvd_mul_right hd
  have hh := Nat.le_of_dvd (by decide : 0 < 2) hl
  by_cases h : p = 2
  · subst p
    norm_num [startLvl] at hh
  · simp [startLvl, h] at hh
    have := hp.two_le
    omega

open Classical in
private lemma plusFilters_nested (p T x a b : ℕ) :
    ((levels p T).filter fun j => hitPlus p j x a) ⊆
    ((levels p T).filter fun j => hitPlus p j x b) ∨
    ((levels p T).filter fun j => hitPlus p j x b) ⊆
    ((levels p T).filter fun j => hitPlus p j x a) := by
  classical
  by_cases H : ((levels p T).filter fun j => hitPlus p j x a) ⊆
                 ((levels p T).filter fun j => hitPlus p j x b)
  · exact Or.inl H
  · right
    obtain ⟨k, hk, hk'⟩ := Finset.not_subset.mp H
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hj1, plus_levels_mono ?_ hk2⟩
    by_contra! h
    exact hk' (Finset.mem_filter.mpr ⟨hk1, plus_levels_mono h.le hj2⟩)

/-- A cluster of `w`-heavy opposite partners has a negative signed kernel
on all internal pairs. -/
theorem cluster_overlap {p T x a b : ℕ} {w : ℝ} (hp : p.Prime) (ha : 0 < a)
    (hw : 0 < w) (hax : w ≤ wPlus p T x a) (hbx : w ≤ wPlus p T x b) :
    wPlus p T a b - wMinus p T a b ≤ -w := by
  classical
  have first_level : ∀ y, w ≤ wPlus p T x y → hitPlus p (startLvl p) x y := by
    intro y hy
    have hne : ((levels p T).filter fun j => hitPlus p j x y).Nonempty := by
      by_contra he
      have he' := Finset.not_nonempty_iff_eq_empty.mp he
      simp only [wPlus, he', Finset.card_empty, Nat.cast_zero, zero_mul] at hy
      linarith
    obtain ⟨j, hj⟩ := hne
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    exact plus_levels_mono (Finset.mem_Icc.mp hj1).1 hj2
  have same := (hit_common_minus (first_level a hax) (first_level b hbx)).2
  have emptyF : ((levels p T).filter fun j => hitPlus p j a b) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun j hj hc => ?_
    have hc' := (plus_levels_mono (Finset.mem_Icc.mp hj).1 hc).2
    apply unitRes_ne_neg hp ha
    rwa [← same] at hc'
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have m : w ≤ wMinus p T a b := by
    obtain h | h := plusFilters_nested p T x a b
    · refine hax.trans (mul_le_mul_of_nonneg_right ?_ hlog)
      apply Nat.cast_le.mpr; apply Finset.card_le_card
      intro j hj
      obtain ⟨_, hjb⟩ := Finset.mem_filter.mp (h hj)
      obtain ⟨hjl, hja⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjl, hit_common_minus hja hjb⟩
    · refine hbx.trans (mul_le_mul_of_nonneg_right ?_ hlog)
      apply Nat.cast_le.mpr; apply Finset.card_le_card
      intro j hj
      obtain ⟨_, hja⟩ := Finset.mem_filter.mp (h hj)
      obtain ⟨hjl, hjb⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjl, hit_common_minus hja hjb⟩
  simpa only [wPlus, emptyF, Finset.card_empty, Nat.cast_zero, zero_mul, zero_sub,
    neg_le_neg_iff] using m

/-- A positive lower threshold on the overlap with an anchor gives an upper
bound on a single cluster, by comparing the signed energy at the distinguished
prime with the sum of the energies at the other primes. -/
private theorem card_cluster {S B : Finset ℕ} {p T x : ℕ} {D w : ℝ}
    (hpS : p ∈ S) (hp : p.Prime) (hpos : ∀ a ∈ B, 0 < a)
    (hD : 0 < D) (hw : 0 < w) (hscale : w * (6 * (S.card : ℝ)) = D)
    (hwB : ∀ a ∈ B, w ≤ wPlus p T x a)
    (hb : ∀ z ∈ B.offDiag, 0 ≤ ∑ q ∈ S, (wPlus q T z.1 z.2 - wMinus q T z.1 z.2))
    (hb' : ∀ q ∈ S, (∑ z ∈ B.offDiag, (wPlus q T z.1 z.2 - wMinus q T z.1 z.2)) ≤
      (B.card : ℝ) * D) :
    B.card ≤ 1 + 6 * S.card^2 := by
  classical
  by_cases hne : B.Nonempty
  · have hm : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    let E (q : ℕ) : ℝ := ∑ z ∈ B.offDiag, (wPlus q T z.1 z.2 - wMinus q T z.1 z.2)
    have hsum : 0 ≤ ∑ q ∈ S, E q := by
      dsimp [E]; rw [Finset.sum_comm]
      exact Finset.sum_nonneg hb
    have hspecial : E p ≤ -((B.offDiag.card : ℝ) * w) := calc
      _ ≤ ∑ _ ∈ B.offDiag, -w := by
        apply Finset.sum_le_sum; intro z hz
        obtain ⟨hz1, hz2, -⟩ := Finset.mem_offDiag.mp hz
        exact cluster_overlap hp (hpos _ hz1) hw (hwB _ hz1) (hwB _ hz2)
      _ = _ := by simp
    have hother : (∑ q ∈ S.erase p, E q) ≤ (S.card : ℝ) * ((B.card : ℝ) * D) := calc
      _ ≤ ∑ _ ∈ S.erase p, (B.card : ℝ) * D := by
        exact Finset.sum_le_sum fun i hi => hb' i (Finset.mem_of_mem_erase hi)
      _ = ((S.erase p).card : ℝ) * ((B.card : ℝ) * D) := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hm.le hD.le)
        exact_mod_cast (Finset.card_erase_le : (S.erase p).card ≤ S.card)
    rw [← S.sum_erase_add E hpS] at hsum
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul] at hspecial
    have h1 : ((B.card : ℝ) - 1) * w ≤ (S.card : ℝ) * D := by
      apply le_of_mul_le_mul_right (a := (B.card : ℝ)) _ hm
      linarith only [hsum, hspecial, hother]
    rw [← hscale] at h1
    have h2 : (B.card : ℝ) - 1 ≤ 6 * (S.card : ℝ)^2 := by
      apply le_of_mul_le_mul_right (a := w) _ hw
      linarith only [h1]
    exact_mod_cast (by linarith : (B.card : ℝ) ≤ 1 + 6 * (S.card : ℝ)^2)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

open Classical in
/-- Pack all vertices far from a fixed anchor into heavy opposite-prefix
clusters, with at most one cluster per prime in `S`. -/
theorem far_bound_aux (A S : Finset ℕ) (T x : ℕ)
    (hx : x ∈ A) (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hT : 1 < T)
    (hbal : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      0 ≤ ∑ p ∈ S, (wPlus p T a b - wMinus p T a b))
    (hlow : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Real.log (normSum a b : ℝ) / 3 ≤ ∑ p ∈ S, wPlus p T a b)
    (hpsd : ∀ p ∈ S, ∀ B : Finset ℕ,
      (∑ z ∈ B.offDiag, (wPlus p T z.1 z.2 - wMinus p T z.1 z.2)) ≤
        (B.card : ℝ) * Real.log (T : ℝ)) :
    (A.filter fun b => b ≠ x ∧ Real.log (T:ℝ)/2 ≤ Real.log (normSum x b:ℝ)).card ≤
      S.card * (1 + 6 * S.card^2) := by
  classical
  let D := Real.log (T : ℝ)
  have hD : 0 < D := Real.log_pos (by exact_mod_cast hT)
  let w := D / (6 * (S.card : ℝ))
  let C (p : ℕ) := A.filter (fun b => w ≤ wPlus p T x b)
  have hcell : ∀ p ∈ S, (C p).card ≤ 1 + 6 * S.card^2 := by
    intro p hp
    have hr : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
    have hw : 0 < w := div_pos hD (by positivity)
    apply card_cluster hp (hS p hp) (fun a ha => hpos a (Finset.mem_filter.mp ha).1)
      hD hw (div_mul_cancel₀ _ (by positivity)) (fun a ha => (Finset.mem_filter.mp ha).2)
    · intro z hz
      obtain ⟨hz1, hz2, hn⟩ := Finset.mem_offDiag.mp hz
      exact hbal z.1 (Finset.mem_filter.mp hz1).1 z.2 (Finset.mem_filter.mp hz2).1 hn
    · intro q hq
      exact hpsd q hq _
  have hcover : (A.filter fun b => b ≠ x ∧ D/2 ≤ Real.log (normSum x b:ℝ)) ⊆ S.biUnion C := by
    intro b hb
    obtain ⟨hbA, hn, hf⟩ := Finset.mem_filter.mp hb
    have h1 := hlow x hx b hbA hn.symm
    have hne : S.Nonempty := by
      by_contra he
      simp only [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at h1
      linarith
    have hr : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    have hscale : w * (6 * (S.card : ℝ)) = D := div_mul_cancel₀ _ (by positivity)
    obtain ⟨p, hp, hwp⟩ := Finset.exists_le_of_sum_le (f := fun _ => w)
      (g := fun p => wPlus p T x b) hne (by
        simp only [Finset.sum_const, nsmul_eq_mul]
        linarith only [hf, h1, hscale])
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hbA, hwp⟩⟩
  calc
    _ ≤ (S.biUnion C).card := Finset.card_le_card hcover
    _ ≤ ∑ p ∈ S, (C p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, (1 + 6 * S.card^2) := Finset.sum_le_sum hcell
    _ = _ := by simp

end Erdos126
