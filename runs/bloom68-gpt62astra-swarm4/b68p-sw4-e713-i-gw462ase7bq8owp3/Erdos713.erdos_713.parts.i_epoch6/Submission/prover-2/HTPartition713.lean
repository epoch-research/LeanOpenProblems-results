import Submission.HTTrim713
import Submission.HTPack713

/-! # Near-twin partition of a retained host

A single initial deficit bound controls an almost-equidegree trim and its
ordinary ordered codegrees. At all but few centers it also controls degree,
patch-size error, and patch disagreement simultaneously. The double-ball
estimates there pack to a disjoint family; labels discarded by the packing
are counted against all original labels, even isolated ones.
-/

namespace HT713

open Finset SimpleGraph
open scoped Classical symmDiff
noncomputable section

variable {V : Type*} [Fintype V]

private theorem expect_trim_good (f : V → ℝ) {τ u : ℝ} (hτ : 0 < τ)
    (hpos : ∀ v, 0 ≤ f v) (hsum : ∑ v, f v ≤ τ * (u * (Fintype.card V : ℝ))) :
    (1 - u) * (Fintype.card V : ℝ) ≤ ((univ.filter fun v => f v ≤ τ).card : ℝ) := by
  let T := univ.filter fun v => f v ≤ τ
  let E := univ \ T
  have hE : (E.card : ℝ) * τ ≤ τ * (u * Fintype.card V) := calc
    _ = ∑ _v ∈ E, τ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ E, f v := sum_le_sum fun v hv => Classical.byContradiction fun h =>
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, (le_of_not_ge h)⟩)
    _ ≤ ∑ v, f v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hpos v)
    _ ≤ _ := hsum
  rw [mul_comm] at hE
  have hc : (E.card : ℝ) ≤ u * Fintype.card V := le_of_mul_le_mul_left hE hτ
  have hcard : E.card + T.card = Fintype.card V := by
    change (univ \ T).card + T.card = _
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  change _ ≤ (T.card : ℝ)
  have hr : (E.card : ℝ) + T.card = Fintype.card V := by exact_mod_cast hcard
  linarith only [hr, hc]

private theorem partition_before_trim (G Γ : SimpleGraph V) {s : ℕ} {D u τ η : ℝ}
    (hs : 0 < s) (hD : 0 < D) (hscale : D^2 = (s : ℝ) * (Fintype.card V : ℝ))
    (hu : 0 < u) (hu1 : u < 1) (hτ : 0 < τ) (hτu : τ ≤ u^2/10000)
    (hη : 0 ≤ η) (hητ : η ≤ τ) (hη1 : η ≤ 1) (hηu : 24*η ≤ τ*u)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ (1 + η) * D)
    (hdense : (1 - η) * (Fintype.card V : ℝ) * D ≤ 2 * G.edgeFinset.card)
    (hE : Pair.E G Γ s ≤ η * s * Fintype.card V * D)
    (hverts : ∑ v, |(G.degree v : ℝ) - D| ≤ η * Fintype.card V * D)
    (hB : Pair.B G Γ ≤ η * (Fintype.card V : ℝ)^2)
    (hΓ : ∀ ⦃x z⦄, x ≠ z → D/2 ≤ ((commonN G x z).card : ℝ) → Γ.Adj x z) :
    Pair.L1 G s ≤ (8 * η) * s * (Fintype.card V : ℝ)^2 ∧
    ∃ (I : Finset V) (part : ↥I → Finset V),
      (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
      (∀ i, (1 - u) * (s : ℝ) ≤ (part i).card ∧ ((part i).card : ℝ) ≤ (1 + u) * s) ∧
      (1 - u) * (Fintype.card V : ℝ) ≤ (univ.biUnion part).card ∧
      ∀ i, ∀ x ∈ part i, ∀ z ∈ part i, nbDist G x z ≤ u * D := by
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hdeg2 (v : V) : (G.degree v : ℝ) ≤ 2*D :=
    (hdeg v).trans (mul_le_mul_of_nonneg_right (by linarith only [hη1]) hD.le)
  have hB' : Pair.B G Γ ≤ s * (η * n^2) :=
    hB.trans (le_mul_of_one_le_left (mul_nonneg hη (sq_nonneg n)) hs1)
  have hL1 := Pair.l1_le_scaled G Γ hs hD hscale hdeg2 hdense hE
  change _ ≤ 6 * η * s * n^2 + 2 * Pair.B G Γ at hL1
  change Pair.L1 G s ≤ 8 * η * s * n^2 ∧ _
  refine ⟨by linarith only [hL1, hB'], ?_⟩
  have hR0 := Pair.wedge_le_scaled G Γ hs hD hscale hdeg2 hdense hE
  have hR : ∑ y, localR G Γ y ≤ (22*η * n) * (s * D^2) := by
    change Pair.R G Γ ≤ _
    change D^2 = s * n at hscale
    rw [hscale]
    change _ ≤ 16*η*(s:ℝ)^2*n^2 + 6*s*Pair.B G Γ at hR0
    linarith only [hR0, mul_le_mul_of_nonneg_left hB' hs'.le]
  have hL : ∑ y, localL G Γ s y ≤ (η*n) * (s * D) := by
    have heq : Pair.E G Γ s = ∑ y, localL G Γ s y := by
      rw [Pair.E_eq_sum_incoming]; rfl
    rw [← heq]
    convert! hE using 1; ring
  let f₁ (y : V) : ℝ := |(G.degree y : ℝ)-D| / D
  let f₂ (y : V) : ℝ := localL G Γ s y / (s*D)
  let f₃ (y : V) : ℝ := localR G Γ y / (s*D^2)
  let f (y : V) := f₁ y + f₂ y + f₃ y
  have p₁ (y : V) : 0 ≤ f₁ y := div_nonneg (abs_nonneg _) hD.le
  have p₂ (y : V) : 0 ≤ f₂ y := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have p₃ (y : V) : 0 ≤ f₃ y := div_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  have sum₁ : ∑ y, f₁ y ≤ η*n := by
    simp only [f₁, ← sum_div]; exact (div_le_iff₀ hD).mpr hverts
  have sum₂ : ∑ y, f₂ y ≤ η*n := by
    simp only [f₂, ← sum_div]; exact (div_le_iff₀ (mul_pos hs' hD)).mpr hL
  have sum₃ : ∑ y, f₃ y ≤ 22*η*n := by
    simp only [f₃, ← sum_div]; exact (div_le_iff₀ (mul_pos hs' (sq_pos_of_pos hD))).mpr hR
  have hsum : ∑ y, f y ≤ τ*(u*n) := by
    simp only [f, sum_add_distrib]
    linarith only [sum₁, sum₂, sum₃, mul_le_mul_of_nonneg_right hηu hn]
  let T := univ.filter fun y => f y ≤ τ
  apply exists_packing_of_balls G s T hD hu hu1
  · exact expect_trim_good f hτ (fun y => add_nonneg (add_nonneg (p₁ y) (p₂ y)) (p₃ y)) hsum
  intro y hy
  have hfy : f₁ y + f₂ y + f₃ y ≤ τ := (mem_filter.mp hy).2
  have h₁ : |(G.degree y : ℝ)-D| ≤ τ*D := (div_le_iff₀ hD).mp
    (by change f₁ y ≤ τ; linarith only [hfy, p₂ y, p₃ y])
  have h₂ : localL G Γ s y ≤ τ*s*D := by
    rw [mul_assoc]
    apply (div_le_iff₀ (mul_pos hs' hD)).mp
    change f₂ y ≤ τ; linarith only [hfy, p₁ y, p₃ y]
  have h₃ : localR G Γ y ≤ τ*s*D^2 := by
    rw [mul_assoc]
    apply (div_le_iff₀ (mul_pos hs' (sq_pos_of_pos hD))).mp
    change f₃ y ≤ τ; linarith only [hfy, p₁ y, p₂ y]
  simpa only [mul_assoc, div_mul_eq_mul_div] using
    card_balls_for_size G Γ s y hD hu hu1 hτ.le hτu (fun v => (hdeg v).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hητ]) hD.le)) hΓ
        (by linarith only [(abs_le.mp h₁).1]) h₂ h₃

/-- Uniform retained-host inverse: for each requested error `ε`, a single
positive input tolerance `δ` works on every finite nonempty host, without
bounds on order or maximum degree. The patch graph is the original `Γ`;
its threshold implication need only hold for the original host. -/
theorem exists_clean_partition {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type*} [Fintype V] [Nonempty V] (G Γ : SimpleGraph V)
      {s : ℕ} {D : ℝ}, 0 < s → 0 < D → D^2 = (s : ℝ) * Fintype.card V →
      Arc.Cap G Γ s → (1 - δ) * (Fintype.card V : ℝ) * D ≤ 2 * G.edgeFinset.card →
      Pair.B G Γ ≤ δ * (Fintype.card V : ℝ)^2 →
      (∀ ⦃x z⦄, x ≠ z → D/2 ≤ ((commonN G x z).card : ℝ) → Γ.Adj x z) →
      ∃ K ≤ G, ∃ (I : Finset V) (part : ↥I → Finset V),
        (1 - ε) * (Fintype.card V : ℝ) * D ≤ 2 * K.edgeFinset.card ∧
        (∀ v, (K.degree v : ℝ) ≤ (1+ε)*D) ∧ Pair.L1 K s ≤ ε * s * (Fintype.card V : ℝ)^2 ∧
        (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
        (∀ i, (1 - ε) * (s : ℝ) ≤ (part i).card ∧ ((part i).card : ℝ) ≤ (1 + ε) * s) ∧
        (1 - ε) * (Fintype.card V : ℝ) ≤ (univ.biUnion part).card ∧
        ∀ i, ∀ x ∈ part i, ∀ z ∈ part i, nbDist K x z ≤ ε * D := by
  let u := min ε (1/2)
  have hu : 0 < u := lt_min hε (by norm_num)
  have huε : u ≤ ε := min_le_left ..
  have hu' : u ≤ 1/2 := min_le_right ..
  have hu1 : u < 1 := by linarith only [hu']
  let τ := u^2/10000
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτ1 : τ ≤ 1 := by dsimp only [τ]; nlinarith only [hu, hu1, mul_nonneg hu.le (sub_nonneg.mpr hu1.le)]
  let η := u*τ/100
  have hη : 0 < η := by dsimp only [η]; positivity
  have hητ : η ≤ τ := by dsimp only [η]; linarith only [mul_le_mul_of_nonneg_right hu1.le hτ.le, hτ]
  have hηu : 8*η ≤ u := by dsimp only [η]; linarith only [mul_le_mul_of_nonneg_left hτ1 hu.le, hu]
  have hη10 : η ≤ 1/10 := by linarith only [hηu, hu']
  have hηε : η ≤ ε := by linarith only [hη, hηu, huε]
  obtain ⟨δ,hδ,T⟩ := Trim.aggregate.{_} hη hη10
  refine ⟨δ,hδ,?_⟩
  intro W _ _ G Γ s D hs hD hscale hcap hdense hB hΓ
  let K := Arc.trim G D η
  obtain ⟨hKG,hdeg,_,hden,hE,hv,hBK⟩ := T G Γ hs hD hscale hcap hdense hB
  obtain ⟨hL1, I, part, hdisj, hsize, hcov, hdist⟩ :=
    partition_before_trim K Γ hs hD hscale hu hu1 hτ (show τ ≤ u^2/10000 from le_rfl)
      hη.le hητ (by linarith only [hη10]) (by dsimp only [η]; nlinarith only [mul_nonneg hu.le hτ.le])
      hdeg hden hE hv hBK (commonN_threshold_mono hKG Γ le_rfl hΓ)
  refine ⟨K,hKG,I,part,?_,?_,?_,hdisj,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left hηε 1) (Nat.cast_nonneg _)) hD.le).trans hden
  · exact fun v => (hdeg v).trans (mul_le_mul_of_nonneg_right (by linarith only [hηε]) hD.le)
  · exact hL1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hηu.trans huε) (Nat.cast_nonneg _)) (sq_nonneg _))
  · exact fun i => ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left huε 1)
      (Nat.cast_nonneg _)).trans (hsize i).1, (hsize i).2.trans
        (mul_le_mul_of_nonneg_right (by linarith only [huε]) (Nat.cast_nonneg _))⟩
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left huε 1) (Nat.cast_nonneg _)).trans hcov
  · exact fun i x hx z hz => (hdist i x hx z hz).trans (mul_le_mul_of_nonneg_right huε hD.le)

end
end HT713
