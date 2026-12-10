import Submission.NonFano.NFAnalyticTrim
import Submission.NonFano.NFAnalyticPeak

/-! # The analytic reduction to the two frame estimates

The only geometric inputs are `FrameCountHyp` (FC) and `FramePowerHyp` (FP).
They are arguments, not axioms. `snap_of_counts_explicit` is a finite form
with a concrete slack and size cutoff for each witness `C` of FC.
`snap_of_counts` gives the normalized sequence statement; its one-sided
version `snap_of_counts_lower` only needs eventual lower density bounds. -/

namespace NonFano.Geo
open SimpleGraph Filter Analytic
open scoped Classical Topology
noncomputable section

/-- Frame-count estimate at a given error constant. -/
abbrev FrameCountEstimate (C : ℕ) : Prop := ∀ (n D : ℕ) (G : SimpleGraph (Fin n)),
  pattern.Free G → (∀ x, G.degree x ≤ D) →
  n^4 ≤ frames G + C*(badMass G*(n^2+D^4) + n^2*D^3 + n*D^5 + n^2)

abbrev FrameCountHyp : Prop := ∃ C : ℕ, FrameCountEstimate C

/-- The chart consequence required at a `1-10⁻¹⁵` fraction of the padded peak. -/
abbrev FramePowerHyp : Prop := ∀ (n D : ℕ), 0 < D → ∀ G : SimpleGraph (Fin n),
  (∀ x, G.degree x ≤ D) → 0 < n → (10^15-1)*n*D^6 ≤ 10^15*frames G →
  ∃ k : ℕ, 9*D ≤ 10*2^k ∧ 9*2^k ≤ 10*D

/-- Reciprocal of the trimming slack. -/
def snapScale (C : ℕ) : ℕ := 10^20*(C+1)

/-- Input tolerance for both density and excess. -/
def snapDelta (C : ℕ) : ℝ := ((snapScale C : ℝ)⁻¹)^3

lemma snapDelta_pos (C : ℕ) : 0 < snapDelta C := by
  unfold snapDelta snapScale; positivity

/-- Quantitative single-graph form. With `B = 10²⁰(C+1)`, one can take
`δ = B⁻³` and `N₀ = B⁶`. Vertex degrees of the input graph are unrestricted. -/
theorem snap_of_counts_explicit {C : ℕ} (FC : FrameCountEstimate C) (FP : FramePowerHyp)
    {n : ℕ} (hn : snapScale C ^ 6 ≤ n) (G : SimpleGraph (Fin n)) (hf : pattern.Free G)
    (he : (1-snapDelta C)*(n:ℝ)^(3/2:ℝ) ≤ 2*(G.edgeFinset.card:ℝ))
    (hx : (excess G : ℝ) ≤ snapDelta C*(n:ℝ)^2) :
    ∃ k : ℕ, 7*n ≤ 10*4^k ∧ 7*4^k ≤ 10*n := by
  let B : ℝ := snapScale C
  let t := B⁻¹
  let m := Real.sqrt n
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hn' : (n:ℝ) = m^2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  have hB : B = (10:ℝ)^20*(C+1) := by
    simp only [B,snapScale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  have hBmin : (10:ℝ)^20 ≤ B := by rw [hB]; linarith only [Nat.cast_nonneg (α:=ℝ) C]
  have hBpos : 0 < B := by linarith only [hBmin]
  have hB1 : 1 ≤ B := by linarith only [hBmin]
  have ht : 0 < t := inv_pos.mpr hBpos
  have hst : t ≤ 1/10^20 := by simpa only [t,one_div] using inv_anti₀ (by norm_num : 0 < (10:ℝ)^20) hBmin
  have hCt : (C:ℝ)*t ≤ 1/10^20 := by
    dsimp only [t]; rw [← div_eq_mul_inv,div_le_iff₀ hBpos,hB]; linarith
  have hBm : B^3 ≤ m := by
    apply (sq_le_sq₀ (pow_nonneg hBpos.le _) hm).mp
    rw [← pow_mul, ← hn']; change (snapScale C : ℝ)^6 ≤ (n:ℝ); exact_mod_cast hn
  have hm1 := (one_le_pow₀ (n := 3) hB1).trans hBm
  have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) hm1
  have htm1 : t*B = 1 := inv_mul_cancel₀ hBpos.ne'
  have htm : 1 ≤ t*m := by
    rw [← htm1]; apply mul_le_mul_of_nonneg_left _ ht.le
    exact (by simpa using pow_le_pow_right₀ hB1 (by decide : 1 ≤ 3) : B ≤ B^3).trans hBm
  have hsize : 1 ≤ t^3*m := calc
    1 = t^3*B^3 := by rw [← mul_pow,htm1,one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hBm (pow_nonneg ht.le 3)
  have he' : (1-t^3)*m^3 ≤ mass G := by
    rw [mass_eq_twice_edges]; rw [Real.rpow_div_two_eq_sqrt _ (Nat.cast_nonneg n), Real.rpow_ofNat] at he
    exact he
  have hx' : (excess G : ℝ) ≤ t^3*m^4 := by
    change (excess G : ℝ) ≤ t^3*(n:ℝ)^2 at hx
    simpa only [hn', ← pow_mul, Nat.reduceMul] using hx
  obtain ⟨H,D,hHG,hdeg,hlo,hhi,_,hb⟩ := regularize G hn' hm ht
    (by linarith only [hst]) hsize he' hx'
  have hfree : pattern.Free H := fun hcopy => hf (hcopy.mono_right hHG)
  have peak := frame_peak hn' hm1 ht.le htm hst hCt hhi hb (FC n D H hfree hdeg)
  have hDpos : 0 < D := by exact_mod_cast hmpos.trans_le hlo
  have hnp : 0 < n := by have h : 0 < (n:ℝ) := hn' ▸ pow_pos hmpos 2; exact_mod_cast h
  obtain ⟨k,hl,hr⟩ := FP n D hDpos H hdeg hnp peak
  exact ⟨k,square_window hn' hm hst hlo hhi hl hr⟩

/-- Uniform positive tolerance and cutoff, with exactly FC and FP as inputs. -/
theorem snap_of_counts_finite (FC : FrameCountHyp) (FP : FramePowerHyp) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ G : SimpleGraph (Fin n), pattern.Free G →
      (1-δ)*(n:ℝ)^(3/2:ℝ) ≤ 2*(G.edgeFinset.card:ℝ) →
      (excess G : ℝ) ≤ δ*(n:ℝ)^2 → ∃ k : ℕ, 7*n ≤ 10*4^k ∧ 7*4^k ≤ 10*n := by
  obtain ⟨C,hC⟩ := FC
  exact ⟨snapDelta C,snapDelta_pos C,snapScale C ^ 6,fun _ hn => snap_of_counts_explicit hC FP hn⟩

/-- Sequence form with one-sided near-extremality. The density hypothesis is
the epsilon formulation of normalized liminf at least one; it makes no
assumption of density convergence or of an a priori upper density bound. -/
theorem snap_of_counts_lower (FC : FrameCountHyp) (FP : FramePowerHyp)
    {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) (hn : Tendsto n atTop atTop)
    (hf : ∀ i, pattern.Free (G i))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      1-ε ≤ 2*((G i).edgeFinset.card:ℝ)/(n i:ℝ)^(3/2:ℝ))
    (hx : Tendsto (fun i => (excess (G i):ℝ)/(n i:ℝ)^2) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ k : ℕ, 7*n i ≤ 10*4^k ∧ 7*4^k ≤ 10*n i := by
  obtain ⟨δ,hδ,N,hN⟩ := snap_of_counts_finite FC FP
  filter_upwards [(tendsto_atTop.mp hn) N,(tendsto_atTop.mp hn) 1,he δ hδ,hx.eventually_lt_const hδ]
    with i hi h1 hed hex
  have hp : 0 < (n i:ℝ) := by exact_mod_cast (show 0 < n i by omega)
  exact hN (n i) hi (G i) (hf i) ((le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mp hed)
    ((div_le_iff₀ (pow_pos hp 2)).mp hex.le)

/-- If `2e/n^(3/2) → 1` and normalized excess tends to zero along a sequence
of pattern-free ordinary graphs with `n → ∞`, the orders eventually lie in
the stated power-of-four window. -/
theorem snap_of_counts (FC : FrameCountHyp) (FP : FramePowerHyp)
    {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) (hn : Tendsto n atTop atTop)
    (hf : ∀ i, pattern.Free (G i))
    (he : Tendsto (fun i => 2*((G i).edgeFinset.card:ℝ)/(n i:ℝ)^(3/2:ℝ)) atTop (𝓝 1))
    (hx : Tendsto (fun i => (excess (G i):ℝ)/(n i:ℝ)^2) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ k : ℕ, 7*n i ≤ 10*4^k ∧ 7*4^k ≤ 10*n i := by
  apply snap_of_counts_lower FC FP G hn hf _ hx
  intro ε hε
  exact (he.eventually_const_lt (sub_lt_self 1 hε)).mono fun _ h => h.le

end
end NonFano.Geo
