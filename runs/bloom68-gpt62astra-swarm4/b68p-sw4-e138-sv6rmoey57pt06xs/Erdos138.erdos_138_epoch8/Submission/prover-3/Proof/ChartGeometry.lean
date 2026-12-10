import Submission.Proof.ChartParameters
import Submission.Proof.ChartQuadratic
import Submission.Proof.ChartTwoHit

/-!
# Digit chart geometry for robust flag refitting

All choices in `chart_parameters` precede the row length, interval and radix.
`chart_geometry_at` assembles a single library of full literal templates, with
an absolute sixth power of the radix; it does not depend on any seam filler.
`eventual_chart_geometry` is the interface to the finite sparse flag theorem.
-/
namespace Erdos138.Bootstrap
open Filter Finset GuideDetector FiberTransfer Guide

/-- Explicit total degree. The guide uses `2*(m-1)` circles and the other
languages use `m-1`; the varying fine mesh costs degree 6 per circle. -/
def chartDegree (m : ℕ) := 4*(m-1)+4*(chartDim m)+6*(m-1)

private def chartProdConst (m B : ℕ) := 7^(2*(m-1))*((2*B+3)^(2*chartDim m)*
  (19^(2*(m-1))*(m+1)^3))

def chartConstant (m B : ℕ) := chartProdConst m B + (2*B+3)^(2*chartDim m)

private theorem chart_count_eq (k : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((range k).filter p).card = (univ.filter fun j : Fin k ↦ p j.val).card := by
  rw [←Nat.Iio_eq_range,←Fin.map_valEmbedding_univ,filter_map,card_map]; rfl

/-- Once the detector and amplification are fixed, the actual guide depends
only on the radix (not on a row, the row length, or the interval length). -/
noncomputable def ChartParameters.guide {m : ℕ} {ε ξ : ℝ} (p : ChartParameters m ε ξ) (R : ℕ) : ℕ → Fin 2 :=
  chartGrid p.hB p.H (chartFreq m p.M p.Λ R)

/-- Finite quantitative form with completely explicit length threshold. -/
theorem chart_geometry_at {m R L k : ℕ} {ε ξ : ℝ} (p : ChartParameters m ε ξ) (hε : 0 < ε)
    (hk : 2 < k) (hlarge : 2*(p.M*p.Λ)*p.D < k) (hR : 0 < R) (hsize : p.Λ*L < R^m) :
    ∃ T : Finset (FlagTemplate k (ChartLabel m)),
      ChartCertificate m p.Λ R L k (chartConstant m p.B) (chartDegree m) ε ξ (p.guide R) T := by
  classical
  let h := p.guide R
  let G := Skew h (k:=k) (fun _ ↦ 0)
  have hG (l : ℕ) (w : Fin l → ℕ) : (Skew h w).card ≤ (2*p.B+3)^(2*chartDim m)*(l+1)^(4*chartDim m) :=
    chartGrid_skew p.hB p.H _ l w
  obtain ⟨O,hO,ho⟩ := chartOutside_library m p.Λ R k ξ
  obtain ⟨F,hF,hf⟩ := chartFine_library m p.Λ R k (by omega)
  obtain ⟨N,hN,hn⟩ := chartNorm_library m R k hR hk
  let pack (s : (Fin k → Bool) × (Fin k → Fin 2) × (Fin k → Fin (m-1) → ℤ) × (Fin k → ℤ)) :
      FlagTemplate k (ChartLabel m) := (s.1,s.2.1,fun j ↦ (s.2.2.1 j, s.2.2.2 j))
  let T := (O ×ˢ G ×ˢ F ×ˢ N).image pack
  refine ⟨T, ⟨fun _ _ hr x ↦ chart_two_hit p.hΛ hR hsize hr x, ?_, ?_, ?_⟩⟩
  · have hb := Nat.mul_le_mul hO (Nat.mul_le_mul (hG k (fun _ ↦ 0)) (Nat.mul_le_mul hF hN))
    calc T.card ≤ (O ×ˢ G ×ˢ F ×ˢ N).card := card_image_le
         _ = O.card*(G.card*(F.card*N.card)) := by simp
         _ ≤ _ := hb
         _ = chartProdConst m p.B * (k+1)^(chartDegree m)*R^6 := by
             simp only [chartProdConst,chartDegree,pow_add]; ac_rfl
         _ ≤ _ := by apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact Nat.le_add_right ..
  · intro a d hrow hd
    let z := chartAxis m p.Λ R a
    let ω := chartAxis m p.Λ R d
    let α := chartFreq m p.M p.Λ R
    have he (j : ℕ) : outsideSlot ξ z ω j ↔ chartOutside m p.Λ R ξ (a+j*d) = true :=
      (chartOutside_row m p.Λ R a j d ξ).symm
    have hd0 : ε*(k:ℝ) ≤ ((outsideSlots ξ z ω k).card:ℝ) := by
      simpa only [outsideSlots,chart_count_eq,he] using hd
    rcases p.detect (chartPoint α a) (chartPoint α d) z ω k hd0 with rich | ⟨q,hq,hQ,hr⟩
    · left; intro c
      have heq : ((outsideSlots ξ z ω k).filter (fun j ↦ gridColor p.hB p.H
          (chartPoint α a+j • chartPoint α d)=c)).card = (univ.filter (fun j : Fin k ↦
          chartOutside m p.Λ R ξ (a+j.val*d)=true ∧ p.guide R (a+j.val*d)=c)).card := by
        rw [outsideSlots,filter_filter,chart_count_eq]
        apply congrArg Finset.card; ext j
        simp only [mem_filter,mem_univ,true_and,he,chartGrid_row,ChartParameters.guide,α]
        exact ⟨fun ht ↦ mem_filter.mpr ⟨mem_univ _,ht⟩,fun ht ↦ (mem_filter.mp ht).2⟩
      rw [←heq]; exact rich c
    · right
      have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
      have hsmall : 2*((p.M*p.Λ:ℕ):ℝ)*((p.D:ℝ)/k)<1 := by
        rw [←mul_div_assoc,div_lt_one hk']; exact_mod_cast hlarge
      have hslow := chart_slow p.hΛ p.hM (by omega) hq (p.divΛ q hq hQ) hsmall p.span hr
      obtain ⟨t,ht⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_pos hε hk').trans_le hd))
      have haff := chart_digits_affine hR hsize hrow t (mem_filter.mp ht).2 hslow
      let s (j : Fin k) := p.Λ*(a+j.val*d)
      let tO (j : Fin k) := chartOutside m p.Λ R ξ (a+j.val*d)
      let tG (j : Fin k) := h (a+j.val*d)
      let tF (j : Fin k) := (chartTag m p.Λ R k (a+j.val*d)).1
      let tN (j : Fin k) := digitNorm (s j) R m
      refine mem_image.mpr ⟨(tO,tG,tF,tN),mem_product.mpr ⟨ho a d,mem_product.mpr ⟨chartGrid_mem h a d,
        mem_product.mpr ⟨hf a d,hn s haff⟩⟩⟩,rfl⟩
  · intro l w
    exact (hG l w).trans (Nat.mul_le_mul (Nat.le_add_left ..)
      (Nat.pow_le_pow_right (by omega) (by dsimp [chartDegree]; omega)))

/-- Packaged full-tail geometry for `FlagRefit`. The two full masks and the
entire tag trace lie in ONE library for all non-rich rows with enough outside
slots. The multiplicity bound, by contrast, holds on every fitted row. -/
theorem eventual_chart_geometry (m : ℕ) (hm : 2 ≤ m) (ε ξ : ℝ) (hε : 0 < ε) (hξ : 0 < ξ) :
    ∃ Λ : ℕ, 0 < Λ ∧ ∃ C e : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ R L : ℕ, 2 ≤ R → Λ*L < R^m →
        ∃ h : ℕ → Fin 2, ∃ T : Finset (FlagTemplate k (ChartLabel m)),
          ChartCertificate m Λ R L k C e ε ξ h T := by
  obtain ⟨p⟩ := chart_parameters m hm ε ξ hε hξ
  refine ⟨p.Λ,p.hΛ,chartConstant m p.B,chartDegree m,?_⟩
  filter_upwards [eventually_gt_atTop 2,eventually_gt_atTop (2*(p.M*p.Λ)*p.D)] with k hk hlarge
  intro R L hR hsize
  exact ⟨p.guide R,chart_geometry_at p hε hk hlarge (by omega) hsize⟩

end Erdos138.Bootstrap
