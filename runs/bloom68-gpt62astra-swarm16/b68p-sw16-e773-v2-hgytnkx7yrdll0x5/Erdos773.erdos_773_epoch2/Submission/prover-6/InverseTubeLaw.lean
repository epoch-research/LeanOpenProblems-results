import Submission.BiasPullback
import Submission.SlowBudget
import Submission.UniformInverse

/-! # From the affine tube conclusion to the two-stage terminal rule

`Tube` uses the original integer derivative, normalized by the full cutoff,
and a horizontal finite set of distinct lags. No phases are rounded before
evaluating a dilation. A different witness and a different constant-term
phase may be used for every slot, height, subsequence, and bounded test.
-/
namespace Erdos773.InverseTubeLaw

open Filter UniformInverse

/-- A real, positive, turn-frequency witness. Radius `K/N` allows the polynomial
losses in the ray theorem (a theorem producing radius `1/N` suffices too). -/
def Tube {N : ℕ} (f : Fin N → ℝ) (K : ℝ) : Prop :=
  ∃ (H : Finset ℤ) (ω : ℤ → ℝ) (s c : ℝ), (1/K : ℝ) ≤ (H.card:ℝ)/N ∧
    (∀ h ∈ H, ‖((ω h-(s*h+c) : ℝ) : UnitAddCircle)‖ ≤ K/N) ∧
    ∀ h ∈ H, 1/K ≤ Bias.derivPeak N (fun x => (Bias.evenExt f x : ℂ)) h (2*Real.pi*ω h)

/-- A single polynomial lower bound for the signed chirp dictionary in a `K`-tube. -/
theorem bias_of_tube {N : ℕ} {f : Fin N → ℝ} {K : ℝ} (hn : 0 < N)
    (hf : ∀ x, |f x| ≤ 1) (hK : 1 ≤ K) (h : Tube f K) :
    1 / (10000 * K^5) ≤ Bias.atomBias f := by
  obtain ⟨H,ω,s,c,hρ,hω,hp⟩ := h
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨b,d,hd⟩ := Bias.exists_atomMean_ge_of_dilated_tube_mod_one hn (g := 1)
    one_pos f hf H ω s c hK0.le (one_div_pos.mpr hK0) hω (by simpa using hp)
  refine le_trans ?_ (hd.trans ((le_abs_self _).trans (Bias.abs_atomMean_le_atomBias ..)))
  calc 1 / (10000 * K^5) ≤ (1/K * (1/K)^2) / (72*(1+24*Real.pi*K/(1/K))) := by
          have hπ := Real.pi_lt_four
          have hK2 : 1 ≤ K^2 := one_le_pow₀ hK
          rw [show 24*Real.pi*K/(1/K) = 24*Real.pi*K*K by field_simp]
          field_simp
          nlinarith only [hK2, mul_nonneg (sub_nonneg.mpr hπ.le) (sq_nonneg K)]
       _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hρ (sq_nonneg _)) (by positivity)

abbrev Words (n : ℕ) := Fin 4 → Fin n → ℝ

def Bounded {n : ℕ} (f : Words n) : Prop := ∀ i x, |f i x| ≤ 1

/-- Actual form's count is signed. The hypothesis below is needed only on sequences
of bounded tests which hit an inverse-slow threshold. -/
def TubeInverse (N : ℕ → ℕ) (T : (k : ℕ) → Words (N k) → ℝ) : Prop :=
  ∀ (s : ℕ → ℕ), StrictMono s → ∀ (w : (k : ℕ) → Words (N (s k))),
    (∀ k, Bounded (w k)) → ∀ (D : ℕ → ℝ), Slow (N ∘ s) D →
    (∀ k, 1 / D k ≤ |T (s k) (w k)|) → ∀ j : Fin 4,
      ∃ K : ℕ → ℝ, Slow (N ∘ s) K ∧ ∀ᶠ k in atTop, Tube (w k j) (K k)

def Rule (N : ℕ → ℕ) (T : (k : ℕ) → Words (N k) → ℝ) (S B : ℕ → ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ w : Words (N k), Bounded w → ∀ j : Fin 4,
    (∀ a b c, |Bias.atomMean (w j) a b c| ≤ 1/B k) → |T k w| ≤ 1/S k

private theorem comp_slow {N : ℕ → ℕ} {K : ℕ → ℝ} (h : Slow N K) {s : ℕ → ℕ}
    (hs : StrictMono s) : Slow (N ∘ s) (K ∘ s) :=
  ⟨hs.tendsto_atTop.eventually h.1, fun ε he => hs.tendsto_atTop.eventually (h.2 ε he)⟩

private theorem recip_significant {N : ℕ → ℕ} {K : ℕ → ℝ} (h : Slow N K)
    (hN : Tendsto N atTop atTop) : Significant (fun k => (N k : ℝ)) (fun k => 1/K k) := by
  intro ε hε
  filter_upwards [h.2 ε hε, h.pos, hN.eventually_gt_atTop 0] with k hk hk0 hNk
  rw [Real.rpow_neg (Nat.cast_nonneg _)]; simpa only [one_div] using one_div_le_one_div_of_le hk0 hk

set_option maxHeartbeats 2000000 in
private theorem budget_rule {N : ℕ → ℕ} {T : (k : ℕ) → Words (N k) → ℝ}
    (hN : Tendsto N atTop atTop) (hInv : TubeInverse N T) {S : ℕ → ℝ} (hS : Slow N S) :
    ∃ B : ℕ → ℝ, Slow N B ∧ Rule N T S B := by
  classical
  let X := fun k => Fin 4 × Words (N k)
  let bias := fun k (v : X k) => Bias.atomBias (v.2 v.1)
  let hits := fun k (v : X k) => Bounded v.2 ∧ 1/S k ≤ |T k v.2|
  have b0 := fun k (v : X k) => (abs_nonneg _).trans (Bias.abs_atomMean_le_atomBias (v.2 v.1) 0 0 0)
  have hN' : Tendsto (fun k => (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hb : Significant (fun k => (N k : ℝ)) (budget hits bias) :=
    significant_budget (hN'.eventually_ge_atTop 1) <| by
      intro s hs v hv ε hε
      have hNs : Tendsto (N ∘ s) atTop atTop := hN.comp hs.tendsto_atTop
      have heach (j : Fin 4) : ∀ᶠ k in atTop, (N (s k):ℝ)^(-ε) ≤ Bias.atomBias ((v k).2 j) := by
        obtain ⟨K,hK,ht⟩ := hInv s hs (fun k => (v k).2) (fun k => (hv k).1)
          (S ∘ s) (comp_slow hS hs) (fun k => (hv k).2) j
        have hK5 := (Slow.const hNs (c:=10000) (by norm_num)).mul (hK.pow 5)
        filter_upwards [ht,hK.1,recip_significant hK5 hNs ε hε,hNs.eventually_gt_atTop 0]
          with k hk hK1 hb hnk
        exact hb.trans (bias_of_tube hnk ((hv k).1 j) hK1 hk)
      filter_upwards [eventually_all.mpr heach] with k hk using hk (v k).1
  let δ := budget hits bias
  have hδpos : ∀ᶠ k in atTop, 0 < δ k := by
    filter_upwards [hb 1 one_pos,hN'.eventually_gt_atTop 0] with k h₁ h₂
    exact (Real.rpow_pos_of_pos h₂ _).trans_le h₁
  have hδ1 (k) : δ k ≤ 1 := budget_le_one (fun w _ => b0 k w)
  let B := fun k => (δ k / 2)⁻¹
  have hB : Slow N B := by
    refine ⟨?_, (hb.half hN').inv_cheap (hN'.eventually_gt_atTop 0)⟩
    filter_upwards [hδpos] with k hk
    exact (one_le_inv₀ (show 0 < δ k/2 by positivity)).mpr (by linarith [hδ1 k])
  refine ⟨B,hB,?_⟩
  filter_upwards [hδpos] with k hk w hw j hbnd
  by_contra! hbad
  have hbound : Bias.atomBias (w j) ≤ 1/B k := by
    unfold Bias.atomBias
    apply csSup_le (Set.range_nonempty _)
    rintro v ⟨⟨a,b,c⟩,rfl⟩
    exact hbnd a b c
  have hh : hits k (j,w) := ⟨hw,hbad.le⟩
  have hlow : δ k ≤ Bias.atomBias (w j) := budget_le_bias hh (fun v _ => b0 k v)
  dsimp [B] at hbound
  rw [one_div, inv_inv] at hbound
  linarith

theorem choose {N : ℕ → ℕ} {T : (k : ℕ) → Words (N k) → ℝ}
    (hN : Tendsto N atTop atTop) (hi : TubeInverse N T) :
    ∀ S, Slow N S → ∃ B, Slow N B ∧ Rule N T S B := fun _ => budget_rule hN hi

end Erdos773.InverseTubeLaw
