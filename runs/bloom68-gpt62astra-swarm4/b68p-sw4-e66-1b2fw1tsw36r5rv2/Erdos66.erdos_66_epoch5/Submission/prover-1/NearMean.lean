import Submission.NearTransfer

/-! Asymptotic independent mean on **all ordered actual near representations**
for a scheduled layout. The only flatness assumption concerns unweighted full
periods, not a weighted sum, fragment, stage slice, or asymptotic mean. -/

noncomputable section
namespace Erdos66.NearMean
open Filter Finset Topology Schedule
variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable {S : Ladder P a r F c pad} {A : Geom.Layout} {lag : ℕ}

/-- Normalized *unweighted* count in a shifted full period of the frozen
two-stage gate, with actual subtraction. The block must be inside `[0,n]`. -/
def FullFlat (S : Ladder P a r F c pad) (A : Geom.Layout) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ s t n u : ℕ, max s t=j → Adj s t →
    u+S.B j ≤ n+1 → |densityInv S s t * PeriodMean.raw (gates A s t n) u (S.B j) / S.B j - 1| ≤ ε

open Classical in
/-- Independent mean, with actual stage/live tests. Both orders are counted;
using a product for equal keys is intentional. -/
def independentNear (S : Ladder P a r F c pad) (lag : ℕ) (A : Geom.Layout) (n : ℕ) : ℝ :=
  ∑ x ∈ (nearSites A n).filter (fun x ↦ A.live x ∧ A.live (n-x)), keyWeight S lag A n x

/-- The independent mean for one pair is a sum on the finite set of genuine
representations (there is no periodic extension in the mean). -/
theorem weighted_gates (s t n : ℕ) : weighted S lag A s t n (gates A s t n) =
    ∑ x ∈ reps A s t n, keyWeight S lag A n x := rfl

theorem independentNear_eq_sum (S : Ladder P a r F c pad) (lag : ℕ) (A : Geom.Layout) (n : ℕ) :
    independentNear S lag A n = ∑ z ∈ nearPairs A n, weighted S lag A z.1 z.2 n (gates A z.1 z.2 n) := by
  classical
  let f x := if A.live x ∧ A.live (n-x) then keyWeight S lag A n x else 0
  calc
    _ = ∑ x ∈ nearSites A n, f x := by simp [independentNear,f,sum_filter]
    _ = _ := (sum_slices A n f).symm
    _ = _ := by
      apply sum_congr rfl; intro z _; rw [weighted,sum_filter]; apply sum_congr rfl
      intro x hx; obtain ⟨_,h₁,h₂⟩ := mem_slice.mp hx
      simp only [f,Geom.Layout.live,gates,h₁,h₂]
      by_cases h : A.liveAt z.1 x ∧ A.liveAt z.2 (n-x) <;> simp [h]

/-- A fixed-tolerance comparison, uniform over all ordered pairs of stages,
with the entire endpoint loss paid at most nine times. -/
theorem near_bracket (H : S.Aligned lag A) (hd : 2 ≤ lag) (hraw : FullFlat S A)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) : ∀ᶠ n : ℕ in atTop,
    (1-δ)^3*((∑ x ∈ nearSites A n, smooth n x)/Real.log n - 9*δ) ≤ independentNear S lag A n / Real.log n ∧
    independentNear S lag A n / Real.log n ≤ (1+δ)^3*((∑ x ∈ nearSites A n, smooth n x)/Real.log n + 9*δ) := by
  have hpair := pair_transfer H hd hδ hδ'
  have hgap := (tendsto_gap S).eventually_lt_const hδ
  have hp := eventually_on_pairs H (by omega) ((hpair.and (hraw δ hδ)).and hgap)
  filter_upwards [hp,eventually_card_nearPairs H (by omega),eventually_ge_atTop 2] with n hn hcard hn2
  let M := nearPairs A n
  let v (z : ℕ × ℕ) := weighted S lag A z.1 z.2 n (gates A z.1 z.2 n) / Real.log n
  let w (z : ℕ × ℕ) := smoothSum A z.1 z.2 n / Real.log n
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hu : 0 ≤ 1-δ := sub_nonneg.mpr hδ'
  have he (z) (hz : z ∈ M) : (1-δ)^3*(w z-δ) ≤ v z ∧ v z ≤ (1+δ)^3*(w z+δ) := by
    obtain ⟨⟨ht,hr⟩,hg⟩ := hn z hz
    have hst := (mem_nearPairs.mp hz).1
    let j := max z.1 z.2
    have hc : 0 < (S.B j:ℝ) := by exact_mod_cast S.B_pos _
    have hcnt u (h : u+S.B j ≤ n+1) := hr z.1 z.2 n u rfl hst h
    have h := ht z.1 z.2 n rfl hst (gates A z.1 z.2 n) (1-δ) (1+δ) hu (by linarith) (fun u h ↦ by
      obtain ⟨l,b⟩ := abs_le.mp (hcnt u h)
      exact ⟨(le_div_iff₀ hc).1 (by linarith only [l]),(div_le_iff₀ hc).1 (by linarith only [b])⟩)
    dsimp only [v,w]
    have hg' := mul_le_mul_of_nonneg_right hg.le hl.le
    constructor
    · apply (le_div_iff₀ hl).2; apply le_trans _ h.1
      rw [show (1-δ)^3*((smoothSum A z.1 z.2 n/Real.log n)-δ)*Real.log n =
          (1-δ)^3*(smoothSum A z.1 z.2 n - δ*Real.log n) by field_simp]
      rw [pow_succ (1-δ) 2,mul_comm ((1-δ)^2)]; gcongr
    · apply (div_le_iff₀ hl).2; apply le_trans h.2
      rw [show (1+δ)^3*((smoothSum A z.1 z.2 n/Real.log n)+δ)*Real.log n =
          (1+δ)^3*(smoothSum A z.1 z.2 n + δ*Real.log n) by field_simp]
      rw [pow_succ (1+δ) 2,mul_comm ((1+δ)^2)]; gcongr
  have L := sum_le_sum (fun z hz ↦ (he z hz).1); have U := sum_le_sum (fun z hz ↦ (he z hz).2)
  rw [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at L
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at U
  have em : ∑ z ∈ M, v z = independentNear S lag A n / Real.log n := by
    dsimp only [v,M]; rw [←sum_div,independentNear_eq_sum]
  have ew : ∑ z ∈ M, w z = (∑ x ∈ nearSites A n, smooth n x)/Real.log n := by
    dsimp only [w,M,smoothSum]; rw [←sum_div,sum_slices]
  rw [←em,←ew]; have hmr : (M.card:ℝ) ≤ 9 := by exact_mod_cast hcard
  constructor
  · apply le_trans _ L; gcongr
  · apply le_trans U; gcongr

private theorem limit_of_brackets {m w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 1))
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop,
      (1-δ)^3*(w n-9*δ) ≤ m n ∧ m n ≤ (1+δ)^3*(w n+9*δ)) : Tendsto m atTop (𝓝 1) := by
  let e (k : ℕ) : ℝ := ((k:ℝ)+1)⁻¹
  have he : Tendsto e atTop (𝓝 0) := (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have he₁ k : 0 < e k := by dsimp [e]; positivity
  have he₂ k : e k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  apply tendsto_order.mpr; constructor
  · intro a ha
    have hv : Tendsto (fun k ↦ (1-e k)^3*(1-9*e k)) atTop (𝓝 1) := by
      simpa using ((he.const_sub 1).pow 3).mul ((he.const_mul 9).const_sub 1)
    obtain ⟨k,hk⟩ := (hv.eventually_const_lt ha).exists
    have hlim := (hw.sub_const (9*e k)).const_mul ((1-e k)^3)
    filter_upwards [hlim.eventually_const_lt hk,h _ (he₁ k) (he₂ k)] with n hn hn' using hn.trans_le hn'.1
  · intro a ha
    have hv : Tendsto (fun k ↦ (1+e k)^3*(1+9*e k)) atTop (𝓝 1) := by
      simpa using ((he.const_add 1).pow 3).mul ((he.const_mul 9).const_add 1)
    obtain ⟨k,hk⟩ := (hv.eventually_lt_const ha).exists
    have hlim := (hw.add_const (9*e k)).const_mul ((1+e k)^3)
    filter_upwards [hlim.eventually_lt_const hk,h _ (he₁ k) (he₂ k)] with n hn hn' using hn'.2.trans_lt hn

/-- Main transfer theorem for a layout aligned at any lag at least two (in
particular 32). The limiting coefficient is one, with ordered pairs. -/
theorem tendsto_independentNear (H : S.Aligned lag A) (hd : 2 ≤ lag) (hraw : FullFlat S A) :
    Tendsto (fun n : ℕ ↦ independentNear S lag A n / Real.log n) atTop (𝓝 1) :=
  limit_of_brackets (tendsto_smooth_near H (by omega)) (fun _ h h' ↦ near_bracket H hd hraw h h')

/-- Convenience: a uniform vanishing sequence of full-period errors suffices. -/
theorem fullFlat_of_errors {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (hr : ∀ᶠ j in atTop, ∀ s t n u : ℕ, max s t=j → Adj s t → u+S.B j ≤ n+1 →
      |densityInv S s t * PeriodMean.raw (gates A s t n) u (S.B j) / S.B j - 1| ≤ err j) : FullFlat S A := by
  intro ε hε; filter_upwards [hr,he.eventually_lt_const hε] with j hj h s t n u he hst hu
  exact (hj s t n u he hst hu).trans h.le

end Erdos66.NearMean
