import Submission.MotionMoment3

/-! # Uniform high-motion moment after retaining a large physical subcloud

An arbitrary finite family of isometries is allowed, so the result applies to the
finitely chosen exceptional motions, without any finiteness assumption on the ambient
group. All cardinality scales are relative to the original `n`; only the geometric
`Packets` and `LocalEstimate` hypotheses use the retained set. -/
namespace Erdos1083.MotionMoment3
open Filter Finset ColoredLocalization
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

private lemma eventual_power (t M : ℝ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, M ≤ (n:ℝ)^t :=
  ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M

private lemma eventual_log₂ {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, 16*((n.log2 : ℝ)+1) ≤ (n:ℝ)^t := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := ((isLittleO_log_rpow_atTop ht).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).bound
    (show 0 < Real.log 2 / 32 by positivity)
  filter_upwards [h,eventual_power t 32 ht,eventually_ge_atTop (1:ℕ)] with n hn hlarge hpos
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hpos
  change ‖Real.log (n:ℝ)‖ ≤ _ * ‖(n:ℝ)^t‖ at hn
  rw [Real.norm_of_nonneg (Real.log_nonneg h1),Real.norm_of_nonneg (by positivity)] at hn
  have h2 : ((n.log2:ℝ)*Real.log 2) ≤ Real.log n := (le_div_iff₀ hL).mp (Real.log2_le_logb n)
  have h3 : (n.log2:ℝ) ≤ (n:ℝ)^t/32 := le_of_mul_le_mul_right (h2.trans (hn.trans_eq (by ring))) hL
  linarith

variable {γ : Type*}
/-- Explicit tolerance for all four subpower errors (retention, curve cutoff, threshold
constant, and coefficient/color constant) at desired final loss `θ`. -/
def slack (θ : ℝ) := min (1/100) (θ/20)
lemma slack_pos {θ : ℝ} (hθ : 0 < θ) : 0 < slack θ := lt_min (by norm_num) (by positivity)

/-- Uniform original-scale moment. Fixed positive constants in `a,z,c` and the retained
fraction, or fixed constants multiplying `sqrt n` in `B`, satisfy these hypotheses for
all large `n`; the statement also allows each to have a small growing power. -/
theorem eventual_high_tail (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Finset E) (G : Finset γ) (f : γ → E → E) (I : ℕ → Finset E → Prop)
      (B a z : ℝ) (c : ℕ), P.card ≤ n → (n:ℝ) ≤ (n:ℝ)^(slack θ) * P.card →
      (∀g∈G, Isometry (f g)) → B ≤ (n:ℝ)^((1:ℝ)/2+slack θ) →
      0 ≤ a → a ≤ (n:ℝ)^(slack θ) → 0 ≤ z → z ≤ (n:ℝ)^(slack θ) → (c:ℝ) ≤ (n:ℝ)^(slack θ) →
      Packets P I B c → LocalEstimate P I G f a z →
      (∑g∈G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (f g) P P:ℝ), (mass (f g) P P:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ) := by
  let ε := slack θ
  have he : 0 < ε := slack_pos hθ
  have hs : ε ≤ (1:ℝ)/100 := min_le_left _ _
  have ht : ε ≤ θ/20 := min_le_right _ _
  obtain ⟨H,hH,h⟩ := high_moment E
  filter_upwards [eventual_power ε (144*H) he,eventually_ge_atTop (1:ℕ),
    eventual_power ((1:ℝ)/2) 2 (by norm_num),eventual_log₂ he] with n hHo hn hn2 hlog
  intro P G f I B a z c hp hnP hf hB ha ha' hz hz' hc hpack hloc
  let x : ℝ := n
  let N : ℝ := P.card
  let r := x^ε
  let K := r^6
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hxn : 0 ≤ x := zero_le_one.trans hx
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hr : 1 ≤ r := Real.one_le_rpow hx he.le
  have hN : N≤x := by dsimp [N,x]; exact_mod_cast hp
  have hN' : x^(1-ε) ≤ N := by
    apply le_of_mul_le_mul_left (a:=r) _ (zero_lt_one.trans_le hr)
    calc r*x^(1-ε) = x := by dsimp only [r]; rw [←Real.rpow_add hxp,show ε+(1-ε)=1 by ring,Real.rpow_one]
         _ ≤ r*N := hnP
  have h2 : 2 ≤ P.card := by
    have hNP : (2:ℝ) ≤ N := hn2.trans ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : 1/2≤1-ε)).trans hN')
    dsimp only [N] at hNP; exact_mod_cast hNP
  have hpw (j : ℕ) : r^j = x^((j:ℝ)*ε) := by
    rw [←Real.rpow_natCast,show ((j:ℝ)*ε)=ε*j by ring,Real.rpow_mul hxn]
  have hKe : K=x^(6*ε) := by simpa [K] using hpw 6
  have hKs : K^2 = x^(12*ε) := by rw [hKe,← Real.rpow_natCast,← Real.rpow_mul hxn]; norm_num; ring_nf
  have hK : 1 ≤ K := one_le_pow₀ hr
  have hC : 4*(H:ℝ)*a*(2*(c:ℝ)+4)^2 ≤ K := calc
    _ ≤ 4*(H:ℝ)*r*(6*r)^2 := by gcongr; linarith
    _ = 144*(H:ℝ)*r^3 := by ring
    _ ≤ r * r^3 := by gcongr
    _ = r^4 := by ring
    _ ≤ r^6 := pow_le_pow_right₀ hr (by decide)
  have hR : K ≤ N ^ ((1:ℝ)/12) := calc
    _ = x^(6*ε) := hKe
    _ ≤ x^((1-ε)*(1/12)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = (x^(1-ε))^((1:ℝ)/12) := Real.rpow_mul hxn _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hN' (by norm_num)
  have hB' : B ≤ K^2 * N ^ ((1:ℝ)/2) := calc
    _ ≤ x^((1:ℝ)/2+ε) := hB
    _ ≤ x^(12*ε + (1-ε)*(1/2)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = K^2 * (x^(1-ε))^((1:ℝ)/2) := by rw [Real.rpow_add hxp,←Real.rpow_mul hxn,hKs]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hN' (by norm_num)) (sq_nonneg _)
  have hcut : K*N^((2:ℝ)/3) ≤ x^((2:ℝ)/3+θ) := calc
    _ ≤ x^(6*ε) * x^((2:ℝ)/3) := by rw [hKe]; gcongr
    _ = x^(6*ε+2/3) := (Real.rpow_add hxp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have haH := h G f P I c B K a z h2 hf ha hz hK hC hR hB' hpack hloc
  have hsub : (G.filter fun g => x^((2:ℝ)/3+θ) ≤ (mass (f g) P P:ℝ)) ⊆
      G.filter fun g => K * N^((2:ℝ)/3) ≤ (mass (f g) P P:ℝ) := by
    intro g hg
    exact mem_filter.mpr ⟨(mem_filter.mp hg).1,hcut.trans (mem_filter.mp hg).2⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans (haH.trans _)
  have hl : P.card.log2 ≤ n.log2 := by simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hp
  have hlg : 16*((P.card.log2:ℝ)+1) ≤ r := (show 16*((P.card.log2:ℝ)+1) ≤ 16*((n.log2:ℝ)+1) by gcongr).trans hlog
  calc ((P.card.log2:ℝ)+1)*(16*z*K^2*N^((10:ℝ)/3)) = (16*((P.card.log2:ℝ)+1))*z*K^2*N^((10:ℝ)/3) := by ring
       _ ≤ r*r*K^2*x^((10:ℝ)/3) := by gcongr
       _ = x^((10:ℝ)/3+14*ε) := by
         rw [hKs,show r*r=x^(2*ε) by simpa [sq] using hpw 2,←Real.rpow_add hxp,←Real.rpow_add hxp]; congr 1; ring
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- Convenient constant-retention version. One constant `C` dominates the inverse
retained fraction, the curve cutoff relative to `sqrt n`, and all fixed prefactors in
the localized estimate. The actual local moment coefficient may still grow. -/
theorem eventual_high_tail_const (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (θ : ℝ) (hθ : 0 < θ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Finset E) (G : Finset γ) (f : γ → E → E) (I : ℕ → Finset E → Prop)
      (B a z : ℝ) (c : ℕ), P.card ≤ n → (n:ℝ) ≤ C * P.card →
      (∀g∈G, Isometry (f g)) → B ≤ C*(n:ℝ)^((1:ℝ)/2) →
      0 ≤ a → a ≤ C → 0 ≤ z → z ≤ C*(n:ℝ)^(slack θ/2) → (c:ℝ) ≤ C →
      Packets P I B c → LocalEstimate P I G f a z →
      (∑g∈G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (f g) P P:ℝ), (mass (f g) P P:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ) := by
  have hε := slack_pos hθ
  filter_upwards [eventual_high_tail (γ:=γ) E θ hθ, eventual_power (slack θ) C hε,
    eventual_power (slack θ/2) C (by positivity),eventually_gt_atTop (0:ℕ)] with n h hc hch hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp
  intro P G f I B a z c hnP hret hf hB ha haC hz hzC hcc hpack hloc
  apply h P G f I B a z c hnP (hret.trans (by gcongr)) hf _ ha (haC.trans hc) hz _ (hcc.trans hc) hpack hloc
  · rw [Real.rpow_add hn]; exact hB.trans (by rw [mul_comm C]; gcongr)
  · calc z ≤ C*(n:ℝ)^(slack θ/2) := hzC
         _ ≤ (n:ℝ)^(slack θ/2)*(n:ℝ)^(slack θ/2) := by gcongr
         _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring

/-- Apply the filtered tail estimate to a finite family consisting only of high motions,
as for the representatives chosen for bad label pairs. `m` may be the natural floor of
any real cutoff. -/
lemma sum_sq_of_high {G : Finset γ} {v : γ → ℕ} {cut total : ℝ}
    (hhigh : ∀g∈G, ⌊cut⌋₊ < v g)
    (htail : (∑g∈G with cut ≤ (v g:ℝ), (v g:ℝ)^2) ≤ total) :
    (∑g∈G,(v g:ℝ)^2) ≤ total := by
  convert htail using 2
  exact (filter_true_of_mem fun g hg => ((Nat.floor_lt' (by have := hhigh g hg; omega : v g≠0)).1 (hhigh g hg)).le).symm

end
end Erdos1083.MotionMoment3
