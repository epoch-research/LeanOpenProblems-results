import Submission.Base
import Submission.RegularizeDensity

/-! Reduction of the upper bound to hosts with comparable minimum and maximum degree. -/

namespace T571

open Finset SimpleGraph
open scoped Classical

namespace Regularize

variable {X : Type} (G : SimpleGraph X)

/-- Greedily deleting a vertex of degree less than `b` preserves the strict
inequality `2 * b * #s < arcs G s s`. In particular the process cannot end
at the empty set. -/
private lemma prune_low {s : Finset X} (b : ℝ) (hd : 2 * b * s.card < arcs G s s) :
    ∃ r ⊆ s, r.Nonempty ∧ ∀ x ∈ r, b ≤ (into G r x : ℝ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hall : ∀ x ∈ s, b ≤ (into G s x : ℝ)
    · refine ⟨s, Subset.rfl, ?_, hall⟩
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp at hd
      · exact hs
    push Not at hall
    obtain ⟨x, hx, hlow⟩ := hall
    have hdel := delete_bound G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase, arcs_singleton] at hdel
    have hrem : 2 * b * (s.erase x).card < arcs G (s.erase x) (s.erase x) := by
      rw [cast_card_erase_of_mem hx]
      linarith
    obtain ⟨r, hr, hne, hlo⟩ := ih (s.erase x) (erase_ssubset hx) hrem
    exact ⟨r, hr.trans (erase_subset ..), hne, hlo⟩

/-- An induced piece whose minimum degree is at least one eighth of the
maximizer's average degree and whose degree ratio is at most `8 * L`. -/
private lemma regular_piece [Fintype X] {δ q : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hq : 0 < q)
    (L : ℕ) (hL : 16 ≤ (L : ℝ) ^ δ) {s : Finset X} (hs : s.Nonempty)
    (he : arcs G s s = q * (s.card : ℝ) ^ δ * s.card)
    (hmax : ∀ t : Finset X, arcs G t t ≤ q * (t.card : ℝ) ^ δ * t.card) :
    ∃ (r : Finset X) (d : ℕ), r ⊆ s ∧ r.Nonempty ∧ q * (s.card : ℝ) ^ δ ≤ 8 * d ∧
      Almost (G.induce (r : Set X)) d (8 * L) := by
  let a := q * (s.card : ℝ) ^ δ
  let d := ⌈a / 8⌉₊
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have ha : 0 < a := mul_pos hq (Real.rpow_pos_of_pos hspos _)
  have hd : a / 8 ≤ d := Nat.le_ceil _
  obtain ⟨l, hls, hret, hhi⟩ := trim_high G h0 h1 hq L hL hs he hmax
  have hsz : (l.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hls
  have hstart : 2 * (a / 8) * l.card < arcs G l l := calc
    _ ≤ 2 * (a / 8) * s.card := by gcongr
    _ < a * s.card / 2 := by linarith only [mul_pos ha hspos]
    _ ≤ _ := hret
  obtain ⟨r, hrl, hrne, hlo⟩ := prune_low G _ hstart
  have hrs := hrl.trans hls
  refine ⟨r, d, hrs, hrne, ?_, ?_⟩
  · change a ≤ 8 * (d : ℝ)
    linarith only [hd]
  · intro v
    rw [@degree_induced X G r v]
    refine ⟨Nat.ceil_le.mpr (hlo v v.property), ?_⟩
    have hup : (into G r v : ℝ) ≤ 8 * (L : ℝ) * (d : ℝ) := calc
      _ ≤ (into G s v : ℝ) := by exact_mod_cast into_mono G hrs v.val
      _ ≤ (L : ℝ) * a := hhi v.val (hrl v.property)
      _ = 8 * (L : ℝ) * (a / 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    exact_mod_cast hup

end Regularize

open Regularize in
/-- An upper bound on almost-regular colored hosts gives the upper bound
on all colored hosts. The reduction only passes to induced subgraphs. -/
theorem upper_of_regular (D : Diagram) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    RegularUpper D δ → Upper D δ := by
  intro hreg
  let L : ℕ := ⌈(16 : ℝ) ^ δ⁻¹⌉₊
  have hL : 16 ≤ (L : ℝ) ^ δ := calc
    (16 : ℝ) = ((16 : ℝ) ^ δ⁻¹) ^ δ := by
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ h0.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) h0.le
  obtain ⟨C, d₀, hbound⟩ := hreg (8 * L)
  let B : ℝ := 8 * ((C : ℝ) + d₀ + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro X _ G c hprop hfree
  obtain ⟨q, s, -, hs, he, hmax⟩ := density_max G δ
  have hqB : q ≤ B := by
    by_contra! hbig
    have hq := hB.trans hbig
    obtain ⟨r, d, hrs, hr, hmin, hregular⟩ :=
      regular_piece G h0.le h1.le hq L hL (hs hq) he hmax
    let : Nonempty (r : Set X) := by
      obtain ⟨x, hx⟩ := hr
      exact ⟨⟨x, hx⟩⟩
    have hsone : (1 : ℝ) ≤ s.card := by exact_mod_cast (hs hq).card_pos
    have hpow := Real.one_le_rpow hsone h0.le
    have hd₀ : d₀ ≤ d := by
      have hqa : q ≤ q * (s.card : ℝ) ^ δ := le_mul_of_one_le_right hq.le hpow
      have hd' : (d₀ : ℝ) ≤ d := by
        dsimp [B] at hbig
        linarith only [hbig, hqa, hmin, Nat.cast_nonneg (α := ℝ) C]
      exact_mod_cast hd'
    have hdeg := hbound (r : Set X) (G.induce (r : Set X)) (fun x ↦ c x.val) d
      (fun _ _ h ↦ hprop h) hregular hd₀ (fun h ↦ hfree (fits_of_induce G D c r h))
    have hcard : (Fintype.card (r : Set X) : ℝ) ≤ s.card := by
      change (Fintype.card ↥r : ℝ) ≤ s.card
      rw [Fintype.card_coe]; exact_mod_cast card_le_card hrs
    have hdC : (d : ℝ) ≤ C * (s.card : ℝ) ^ δ :=
      hdeg.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcard h0.le)
        (Nat.cast_nonneg _))
    have hqC : q ≤ 8 * (C : ℝ) := by
      apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one hpow)
      linarith only [hmin, hdC]
    dsimp [B] at hbig
    linarith [Nat.cast_nonneg (α := ℝ) d₀]
  calc
    (ec G : ℝ) ≤ arcs G univ univ := by rw [arcs_univ]; linarith [Nat.cast_nonneg (α := ℝ) (ec G)]
    _ ≤ _ := hmax univ
    _ ≤ B * (Fintype.card X : ℝ) ^ δ * Fintype.card X := by rw [card_univ]; gcongr
    _ = B * (Fintype.card X : ℝ) ^ (1 + δ) := by
      rw [Real.rpow_add' (by positivity) (show 1 + δ ≠ 0 by linarith), Real.rpow_one]
      ring

end T571
