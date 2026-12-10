import Submission.FarCore

/-! Per-bin edge and nonfree star gains on the oriented distant-stage pool. -/

namespace Erdos66.Far.Global
open Geom Geom.Remote Assembly Finset
open scoped unitInterval

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ}

/-- Turn the weaker of the two scheduler log gaps into a squared gain. -/
private lemma scale_of_gap (W : Design E r charge) (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hgap : L n / (8 * (k W n : ℝ)^192) ≤ Real.log (b / a)) :
    a ≤ (gain W n)^2 * b := by
  have hk : 0 < (k W n : ℝ) := Nat.cast_pos.mpr (W.S.W.positive _)
  have hp : (k W n : ℝ)^192 ≤ ((k W n : ℝ) + 1)^192 :=
    pow_le_pow_left₀ hk.le (le_add_of_nonneg_right zero_le_one) _
  have h := (div_le_div_of_nonneg_left (L_nonneg n) (by positivity)
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 8))).trans hgap
  have hs : √a ≤ √b * gain W n := by
    simpa only [one_mul] using sqrt_mul_le_sqrt_mul_gain (Y := 1) zero_le_one ha hb h
  calc
    a = (√a)^2 := (Real.sq_sqrt ha.le).symm
    _ ≤ (√b * gain W n)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hb.le, mul_comm]

/-- The same prefactor covers the mean, old-center and big-center coefficients.
Here `a ≤ g² b` is the squared scale gain, independent of the charge `c`. -/
private lemma charge_scale {m c a y b ℓ Q g : ℝ} (hm : m ≤ 64)
    (hc₀ : 0 ≤ c) (hc : c ≤ Q) (hQ : 1 ≤ Q) (ha₀ : 0 ≤ a) (ha : a ≤ g^2 * b)
    (hy₀ : 0 ≤ y) (hy : y ≤ ℓ^2) :
    m*c*a*y ≤ (8*ℓ*Q*g)^2*b := by
  have hc' : c ≤ Q^2 := hc.trans (le_self_pow₀ hQ (by decide))
  have hcoef : m*c*y ≤ 64*Q^2*ℓ^2 :=
    mul_le_mul (mul_le_mul hm hc' hc₀ (by norm_num)) hy hy₀ (by positivity)
  calc
    _ = (m*c*y)*a := mul_right_comm _ _ _
    _ ≤ (64*Q^2*ℓ^2)*(g^2*b) := mul_le_mul hcoef ha ha₀ (by positivity)
    _ = _ := by ring

/-- Both weighted gains for any nonempty mature subpool of an actual dyad. -/
theorem mature_bin_gain (W : Design E r charge) {n s t u : ℕ} {X : Finset (ℕ × ℕ)}
    (hne : X.Nonempty) (ha : X ⊆ asc W.lay n) (hd : X ⊆ dyad W.lay s t n u)
    (hf : ∀ z ∈ X, W.S.FarFacts n z.1 z.2) :
    edgeMass W.lay (θ W) X ≤ binCap W n ∧
      ∀ v, starMass W.lay (θ W) n X v ≤ binCap W n := by
  obtain ⟨z, hz⟩ := hne
  have stages (w : Pair) (hw : w ∈ X) : W.S.occ 32 w.1 = s ∧ W.S.occ 32 w.2 = t := by
    have he := W.lay.mem_edges.mp (to_edges hd hw)
    exact ⟨he.2.1, he.2.2.1⟩
  obtain ⟨hs, ht⟩ := stages z hz
  obtain ⟨hsum, hsep, _, _⟩ := mem_asc.mp (ha hz)
  change W.S.occ 32 z.1 + 2 ≤ W.S.occ 32 z.2 at hsep
  rw [hs, ht] at hsep
  have hst : s < t := by omega
  obtain ⟨_, hua, hau⟩ := mem_dyad.mp (hd hz)
  have f := hf z hz
  have hn : 0 < n := by have := f.x_pos; omega
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu : 0 < u := by omega
  have hsC : C W.lay s ≤ 2*u := by
    rw [W.aligned.C_eq, ← hs]
    have := f.two_Bx_le
    omega
  have htj : t ≤ j W n := ht ▸ f.t_le_j
  obtain ⟨hTotal, hOld, hBig⟩ := W.aligned.charges_le_exp hst.le htj
  -- Each possible term in the maximum wins the same squared gain.
  have hk : 0 < (k W n : ℝ) := Nat.cast_pos.mpr (W.S.W.positive _)
  have weak : L n / (8 * (k W n : ℝ)^192) ≤ L n / (4 * (k W n : ℝ)^192) :=
    div_le_div_of_nonneg_left (L_nonneg n) (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hxG := scale_of_gap W n (Nat.cast_pos.mpr f.x_pos) hn' (weak.trans f.log_ratio_x)
  have hCG : (C W.lay t : ℝ) ≤ (gain W n)^2 * n := by
    rw [W.aligned.C_eq, ← ht]
    exact scale_of_gap W n (Nat.cast_pos.mpr (W.S.B_pos _)) hn' (weak.trans f.log_ratio_B)
  have hMG : ((max u (C W.lay t) : ℕ) : ℝ) ≤ (gain W n)^2 * n := by
    rw [Nat.cast_max]
    exact max_le ((Nat.cast_le.mpr hua).trans hxG) hCG
  let ℓ := 4 * (1 + L n)
  let Q := Real.exp (24 * (Z W n)^2)
  have hQ : 1 ≤ Q := Real.one_le_exp (by positivity)
  have hℓ : 1 ≤ ℓ := by dsimp only [ℓ]; linarith only [L_nonneg n]
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hcap : binCap W n = 8*ℓ*Q*gain W n := by unfold binCap; dsimp only [ℓ, Q]; ring
  have norm (d : ℕ) (hd₀ : 0 < d) : (2 * √(L n / (d : ℝ)))^2 * d ≤ ℓ := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (L_nonneg n) (Nat.cast_nonneg _)),
      mul_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr hd₀).ne']
    dsimp only [ℓ]; linarith only
  have hD : (1 : ℝ) ≤ D W.lay s := by exact_mod_cast P_pos W.lay.hM (W.lay.lo s)
  apply dyad_gains (W.aligned.windows hst.le) hst.ne W.aligned.radix_eq W.S.R_pos
    W.far_localBounds hd hsC (W.aligned.selectorBound_dyad (by decide) hst hd) hn'
    (norm u hu) (norm n hn) (binCap_nonneg W n) (binCap_nonneg W n)
  · rw [hcap]
    exact charge_scale (by norm_num) (Nat.cast_nonneg _) hTotal hQ (Nat.cast_nonneg _)
      hMG (mul_nonneg hℓ₀ hℓ₀) (sq ℓ).symm.le
  · have h := charge_scale (m := 1) (by norm_num) (Nat.cast_nonneg _) hOld hQ
      (Nat.cast_nonneg _) hCG hℓ₀ (le_self_pow₀ hℓ (by decide : 2 ≠ 0))
    calc
      _ ≤ (binCap W n)^2 * n := by simpa only [one_mul, hcap] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hD) hn'.le
  · rintro ⟨w, hw, hwD⟩
    -- This lower bound must come from the non-tiny edge, not the first representative.
    obtain ⟨hsw, htw⟩ := stages w hw
    have hw' : W.S.D (W.S.occ 32 w.2) ≤ w.1 := by rwa [htw, ← W.aligned.D_eq]
    have hb : L n / (8 * (k W n : ℝ)^192) ≤ Real.log ((D W.lay s : ℝ) / 1) := by
      rw [div_one, W.aligned.D_eq, ← hsw]; exact (hf w hw).log_bottom hw'
    have hG := scale_of_gap W n zero_lt_one (zero_lt_one.trans_le hD) hb
    rw [hcap]
    simpa only [mul_one] using charge_scale (m := 10) (by norm_num) (Nat.cast_nonneg _)
      hBig hQ zero_le_one hG hℓ₀ (le_self_pow₀ hℓ (by decide : 2 ≠ 0))

/-- At startup a fixed first coordinate determines the edge. Its left key is free
at the right center, so only the assumed weight of the right key needs a gain. -/
theorem startup_single_gain (W : Design E r charge) {n x : ℕ} {X : Finset (ℕ × ℕ)}
    (hne : X.Nonempty) (ha : X ⊆ asc W.lay n) (hx : ∀ z ∈ X, z.1 = x)
    (hTiny : ∀ z ∈ X, z.1 < W.S.D (W.S.occ 32 z.2))
    (hRight : ∀ z ∈ X, (θ W (W.lay.key z.2) : ℝ) ≤ binCap W n) :
    edgeMass W.lay (θ W) X ≤ binCap W n ∧
      ∀ v, starMass W.lay (θ W) n X v ≤ binCap W n := by
  classical
  have hsums : Sums X n := fun w hw => (mem_asc.mp (ha hw)).1
  have hc : X.card ≤ 1 := card_le_one.mpr fun z hz w hw =>
    fst_inj hsums hz hw ((hx z hz).trans (hx w hw).symm)
  obtain ⟨z, hz⟩ := hne
  have he : X ⊆ W.lay.edges (W.lay.stage z.1) (W.lay.stage z.2) n := by
    intro w hw; rw [card_le_one.mp hc w hw z hz]; exact asc_edges (ha hz)
  have hst : W.lay.stage z.1 ≠ W.lay.stage z.2 := by have := (mem_asc.mp (ha hz)).2.1; omega
  constructor
  · simpa only [Nat.cast_one, one_mul] using
      mass_count (θ W) hst he 1 hc zero_le_one (binCap_nonneg W n)
        (fun w hw => ⟨(θ W _).2.2, hRight w hw⟩)
  · intro v
    let N := Seam.nbrs (left W.lay) (right W.lay) X v \ free W.lay n v
    have sub : N ⊆ X.image (right W.lay) := by
      intro y hy
      obtain ⟨hn, hnf⟩ := mem_sdiff.mp hy
      rcases mem_union.mp hn with h | h
      · exact image_subset_image (filter_subset _ _) h
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
        obtain ⟨hwX, hv⟩ := mem_filter.mp hw
        have ht : w.1 < D W.lay (W.lay.stage w.2) := by rw [W.aligned.D_eq]; exact hTiny w hwX
        exact (hnf (hv ▸ tiny_free (asc_edges (ha hwX)) (W.aligned.lo_le_hi _) ht)).elim
    have hp (y) (hy : y ∈ N) : (θ W y : ℝ) ≤ binCap W n := by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp (sub hy); exact hRight w hw
    simpa only [Nat.cast_one, one_mul] using sum_bound (θ W) (binCap_nonneg W n)
      ((card_le_card sub).trans (card_image_le.trans hc)) hp

end Erdos66.Far.Global
