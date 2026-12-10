import Submission.Proof.MertensLo10
import Submission.Proof.PrimeLaplace10
import Submission.Proof.Laplace10

/-!
# Mertens' third theorem, including the exact constant and a uniform error term

The reciprocal prime band error first gives a limiting (absolute) product constant.
Laplace smoothing identifies it by two evaluations of the same transform at `1+t`:
Zeta's residue is `1`, and the exponential kernel's logarithmic moment is `-γ`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Third10
open Erdos970.Mertens10 Finset Filter Topology

private theorem ppositive {p : ℕ} (hp : p.Prime) : 0 < 1 - (p:ℝ)⁻¹ := by
  apply sub_pos.mpr
  exact (inv_lt_one₀ (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)

private theorem band_diff {x y : ℝ} (h4 : 4 ≤ x) (hxy : x ≤ y) :
    massAt y - massAt x = -Real.log (∏ p ∈ primeBand x y, (1-(p:ℝ)⁻¹)) := by
  let A := (Icc 0 ⌊x⌋₊).filter Nat.Prime
  let B := (Icc 0 ⌊y⌋₊).filter Nat.Prime
  have hA : A ⊆ B := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hm).2.trans (Nat.floor_mono hxy)⟩,hp⟩
  have he : B \ A = primeBand x y := by
    ext p
    rw [Finset.mem_sdiff]
    simp only [A,B,primeBand,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc,Nat.zero_le,true_and]
    constructor
    · rintro ⟨⟨hy,hp⟩,hnot⟩
      exact ⟨⟨lt_of_not_ge fun h => hnot ⟨h,hp⟩,hy⟩,hp⟩
    · rintro ⟨⟨hx,hy⟩,hp⟩
      exact ⟨⟨hy,hp⟩, fun h => (not_le_of_gt hx) h.1⟩
  have hs := sum_sdiff (f := fun p : ℕ => -Real.log (1-(p:ℝ)⁻¹)) hA
  rw [he] at hs
  rw [massAt_natSum _ (by linarith), massAt_natSum _ (by linarith),
    Real.log_prod (fun p hp => (ppositive ((mem_primeBand (by linarith) (by linarith)).mp hp).1).ne')]
  change (∑ p ∈ B, _) - (∑ p ∈ A, _) = _
  rw [←sum_neg_distrib]
  linarith

/-- Mertens remainder up to an unidentified absolute constant, in Laplace-transform form. -/
theorem massAt_limit : ∃ c C : ℝ, 0 < C ∧
    Tendsto (fun x : ℝ ↦ massAt x - Real.log (Real.log x)) atTop (𝓝 c) ∧
    ∀ x : ℝ, 4 ≤ x → |massAt x - Real.log (Real.log x) - c| ≤ C/Real.log x := by
  obtain ⟨C,hC,hband⟩ := log_volume_band
  let F := fun x : ℝ => massAt x - Real.log (Real.log x)
  have hosc {x y : ℝ} (hx : 4 ≤ x) (hy : x ≤ y) : |F y - F x| ≤ C/Real.log x := by
    have h := hband hx hy
    have he : F y - F x = -(Real.log (∏ p ∈ primeBand x y, (1-(p:ℝ)⁻¹)) +
        (Real.log (Real.log y) - Real.log (Real.log x))) := by
      dsimp [F]; linarith [band_diff hx hy]
    rwa [he,abs_neg]
  have hsmall := Real.tendsto_log_atTop.const_div_atTop C
  have hcy : CauchySeq F := by
    apply Metric.cauchySeq_iff'.mpr
    intro e he
    obtain ⟨x,h4,hx⟩ := ((eventually_ge_atTop (4:ℝ)).and (hsmall.eventually (gt_mem_nhds he))).exists
    exact ⟨x,fun y hy => by rw [Real.dist_eq]; exact (hosc h4 hy).trans_lt hx⟩
  obtain ⟨c,hlim⟩ := cauchySeq_tendsto_of_complete hcy
  refine ⟨c,C,hC,hlim,?_⟩
  intro x hx
  have h : |c - F x| ≤ C/Real.log x := le_of_tendsto ((hlim.sub_const _).abs) <|
    (eventually_ge_atTop x).mono fun y hy => hosc hx hy
  rwa [abs_sub_comm] at h

/-- Effective error term in the logged third theorem of Mertens, now with exact `γ`. -/
theorem massAt_gamma : ∃ C > (0:ℝ), ∀ x : ℝ, 4 ≤ x →
    |massAt x - Real.log (Real.log x) - Real.eulerMascheroniConstant| ≤ C/Real.log x := by
  obtain ⟨c,C,hC,hlim,h⟩ := massAt_limit
  have hL := laplace_asympt massAt c (K:=massAt 4) (C:=C/Real.log 4) measurable_massAt
    (fun x hx => massAt_eq_zero_of_lt_two (by linarith [hx.2]))
    (fun x hx => by simpa [abs_of_nonneg (massAt_nonneg x)] using monotone_massAt hx.2) hlim
    (fun x hx => (h x hx).trans <| div_le_div_of_nonneg_left hC.le (Real.log_pos (by norm_num))
      (Real.log_le_log (by norm_num) hx))
  simp_rw [massAt_exp_integral] at hL
  have he := tendsto_nhds_unique hL smooth_euler_zero
  refine ⟨C,hC,?_⟩
  have hcg : c = Real.eulerMascheroniConstant := sub_eq_zero.mp he
  rwa [←hcg]

/-- Full Mertens product up to a natural cutoff. -/
noncomputable def fullV (n : ℕ) : ℝ := ∏ p ∈ n.primesLE, (1-(p:ℝ)⁻¹)

theorem fullV_pos (n : ℕ) : 0 < fullV n :=
  prod_pos fun _p hp => ppositive (Nat.mem_primesLE.mp hp).2

theorem log_fullV (n : ℕ) : Real.log (fullV n) = -massAt n := by
  rw [massAt_natSum _ (by positivity), fullV, Real.log_prod (fun p hp => (ppositive (Nat.mem_primesLE.mp hp).2).ne')]
  have hset : (Icc 0 ⌊(n:ℝ)⌋₊).filter Nat.Prime = n.primesLE := by
    ext p; simp [Nat.mem_primesLE]
  rw [hset,sum_neg_distrib, neg_neg]

/-- Mean-value bound for exponentiation on a bounded interval. -/
private theorem exp_error (x K : ℝ) (hx : |x| ≤ K) :
    |Real.exp x - 1| ≤ Real.exp K * |x| := by
  have h₀ := Real.add_one_le_exp (-x)
  have h₁ := Real.add_one_le_exp x
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp h))]
    have h' := mul_le_mul_of_nonneg_right h₀ (Real.exp_pos x).le
    rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos x).ne',add_mul,one_mul,neg_mul] at h'
    exact le_trans (by linarith : Real.exp x - 1 ≤ Real.exp x * x) <|
      mul_le_mul_of_nonneg_right ((Real.exp_le_exp).mpr ((le_abs_self _).trans hx)) h
  · have h' : x ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos h',abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h'))]
    have hm := mul_le_mul_of_nonneg_right (Real.one_le_exp ((abs_nonneg _).trans hx)) (neg_nonneg.mpr h')
    linarith

/-- Additive `O(1)` control of the normalized prime price, valid at every cutoff ≥4;
this normalization is the one used by both the linear/Dickman and Selberg sieves. -/
theorem normalized_price : ∃ K > (0:ℝ), ∀ {n : ℕ}, 4 ≤ n →
    |Real.exp (-Real.eulerMascheroniConstant)/(∏ p ∈ n.primesLE, (1-(p:ℝ)⁻¹)) - Real.log n| ≤ K := by
  obtain ⟨C,hC,h⟩ := massAt_gamma
  let B := C / Real.log 4
  refine ⟨Real.exp B * C, by positivity, ?_⟩
  intro n hn
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx := h n hnR
  let e := massAt n - Real.log (Real.log n) - Real.eulerMascheroniConstant
  change |e| ≤ C / Real.log n at hx
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog4 : 0 < Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have hB : |e| ≤ B := hx.trans (div_le_div_of_nonneg_left hC.le hlog4 (Real.log_le_log (by norm_num) hnR))
  have he : Real.exp (-Real.eulerMascheroniConstant) / fullV n = Real.log n * Real.exp e := by
    rw [←Real.exp_log (fullV_pos n),←Real.exp_sub,←Real.exp_log hlog,←Real.exp_add]
    congr 1
    simp only [log_fullV,e]; ring
  change |Real.exp (-Real.eulerMascheroniConstant)/fullV n - Real.log n| ≤ _
  rw [he,←mul_sub_one,abs_mul, abs_of_pos hlog]
  calc
    _ ≤ Real.log n * (Real.exp B * |e|) := mul_le_mul_of_nonneg_left (exp_error _ _ hB) hlog.le
    _ = Real.exp B * (|e| * Real.log n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog).mp hx) (Real.exp_pos _).le

#print axioms massAt_gamma
#print axioms normalized_price
end Erdos970.Third10
