import Submission.GlobalOptCores

/-! One-sided stationary-deficit lower bounds suffice for the all-action
finite-graph core theorem. This file does not prove existence of near-sharp
stationary laws or Erdős Problem 128. -/

open Finset
open scoped BigOperators
namespace CoreNumerics

theorem robust_integrated_pointwise_cover {I V : Type*} [Fintype I] [Fintype V]
    (θ : I → ℝ) (w : V → ℝ) (f : I → V → ℝ) (inside : I → V → Bool) (τ : ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hw : ∀ v, 0 ≤ w v)
    (hf0 : ∀ i v, 0 ≤ f i v) (hf1 : ∀ i v, f i v ≤ 1/4)
    (hstat : ∀ v, τ ≤ ∑ i, θ i*f i v) :
    (∑ v, w v * max (4*τ - ∑ i, (if inside i v then θ i else 0)) 0) ≤
      4*∑ i, θ i*(∑ v, (if inside i v then 0 else w v*f i v)) := by
  classical
  have hb (v : V) : max (4*τ - ∑ i, (if inside i v then θ i else 0)) 0 ≤
      4*∑ i, (if inside i v then 0 else θ i*f i v) := by
    have hh := pointwise_cover θ (fun i => f i v) (fun i => inside i v)
      (∑ i, θ i*f i v) hθ (fun i => hf0 i v) (fun i => hf1 i v) rfl
    apply le_trans ?_ hh
    apply max_le_max
    · linarith [hstat v]
    · exact le_rfl
  have hs : (∑ v, w v * max (4*τ - ∑ i, (if inside i v then θ i else 0)) 0) ≤
      ∑ v, w v * (4*∑ i, (if inside i v then 0 else θ i*f i v)) := by
    apply Finset.sum_le_sum
    intro v hv
    exact mul_le_mul_of_nonneg_left (hb v) (hw v)
  calc
    _ ≤ _ := hs
    _ = 4*∑ v, ∑ i, (if inside i v then 0 else θ i*(w v*f i v)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> ring
    _ = 4*∑ i, ∑ v, (if inside i v then 0 else θ i*(w v*f i v)) := by
      rw [Finset.sum_comm]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      split_ifs <;> simp

/-- All-action deficit-field covering, assuming each chosen core captures
all but `1/2-2b` of the corresponding profile. -/
theorem robust_all_action_cover_integrated {I V : Type*} [Fintype I] [Fintype V]
    (θ : I → ℝ) (w : V → ℝ) (x f : I → V → ℝ) (b : I → ℝ)
    (inside : I → V → Bool) (bar τ : ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1)
    (hw : ∀ v, 0 ≤ w v) (hx : ∀ i v, 0 ≤ x i v)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1/4)
    (hf0 : ∀ i v, 0 ≤ f i v) (hf1 : ∀ i v, f i v ≤ b i)
    (hfull : ∀ i v, 0 < f i v → x i v = w v)
    (hres : ∀ i, (∑ v, if inside i v then 0 else x i v) ≤ 1/2-2*b i)
    (hbar : ∑ i, θ i*b i = bar)
    (hstat : ∀ v, τ ≤ ∑ i, θ i*f i v) :
    (∑ v, w v * max (4*τ - ∑ i, (if inside i v then θ i else 0)) 0) ≤
      4*bar*(1/2-2*bar) := by
  classical
  have hterm (i : I) (v : V) : w v*f i v ≤ b i*x i v := by
    by_cases hp : 0 < f i v
    · rw [← hfull i v hp]
      have hh : 0 ≤ x i v*(b i-f i v) := mul_nonneg (hx i v) (by linarith [hf1 i v])
      nlinarith
    · have hz : f i v = 0 := le_antisymm (not_lt.mp hp) (hf0 i v)
      rw [hz, mul_zero]
      exact mul_nonneg (hb0 i) (hx i v)
  have hresbound (i : I) :
      (∑ v, if inside i v then 0 else w v*f i v) ≤ b i*(1/2-2*b i) := by
    calc
      _ ≤ ∑ v, b i*(if inside i v then 0 else x i v) := by
        apply Finset.sum_le_sum
        intro v hv
        split_ifs
        · simp
        · exact hterm i v
      _ = b i*(∑ v, if inside i v then 0 else x i v) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hres i) (hb0 i)
  have hsumloss :
      (∑ i, θ i*(∑ v, if inside i v then 0 else w v*f i v)) ≤
        ∑ i, θ i*b i*(1/2-2*b i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hh := mul_le_mul_of_nonneg_left (hresbound i) (hθ i)
    simpa only [mul_assoc] using hh
  have hpoint := robust_integrated_pointwise_cover θ w f inside τ hθ hw hf0
    (fun i v => le_trans (hf1 i v) (hb1 i)) hstat
  have hav := averaged_core_loss θ b bar hθ hsum hbar
  nlinarith

open Classical in
/-- All-action graph theorem: actual complementary edges yield actual induced
bipartite cores whose inclusion probabilities satisfy the global deficit
covering inequality.  Global complement optimality and KKT order are explicit
hypotheses, not asserted for arbitrary profiles. -/
theorem robust_global_optima_core_cover {I V : Type*} [Fintype I] [Fintype V]
    (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (θ : I → ℝ) (w : V → ℝ) (x y : I → V → ℝ) (b : I → ℝ) (β bar τ : ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1) (hw : ∀ v, 0 ≤ w v)
    (hx : ∀ i v, 0 ≤ x i v) (hy : ∀ i v, 0 ≤ y i v)
    (hprofile : ∀ i v, w v = x i v+y i v)
    (hxm : ∀ i, ∑ v, x i v = 1/2) (hym : ∀ i, ∑ v, y i v = 1/2)
    (hβ : 0 < β) (hglobal : ∀ i, β ≤ energy G (y i))
    (hb0 : ∀ i, 0 ≤ b i)
    (hout : ∀ i v, 0 < y i v → b i ≤ potential G (x i) v)
    (hbar : ∑ i, θ i*b i = bar)
    (hstat : ∀ v, τ ≤ ∑ i, θ i * max (b i-potential G (x i) v) 0) :
    (∀ i, b i ≤ 1/4) ∧ ∃ u v : I → V,
      (∀ i, G.Adj (u i) (v i)) ∧
      (∀ i, G.IsIndepSet (G.neighborSet (u i)) ∧
            G.IsIndepSet (G.neighborSet (v i))) ∧
      (∀ i, 2*b i+8*β ≤ ∑ z ∈ core G (u i) (v i), w z) ∧
      (∀ i, (∑ z ∈ Finset.univ \ core G (u i) (v i), x i z) ≤ 1/2-2*b i) ∧
      (∑ z, w z * max (4*τ - ∑ i, (if z ∈ core G (u i) (v i) then θ i else 0)) 0) ≤
        4*bar*(1/2-2*bar) := by
  classical
  have hcore (i : I) := core_from_global_complement G hfree w (x i) (y i) β (b i)
    (hx i) (hy i) (hprofile i) (hxm i) (hym i) hβ (hglobal i) (hout i)
  have hb1 : ∀ i, b i ≤ 1/4 := fun i => (hcore i).1
  choose u v hadj hleft hright hweight hrem using fun i => (hcore i).2
  let inside : I → V → Bool := fun i z => decide (z ∈ core G (u i) (v i))
  let f : I → V → ℝ := fun i z => max (b i-potential G (x i) z) 0
  have hpot0 (i : I) (z : V) : 0 ≤ potential G (x i) z := by
    unfold potential
    apply Finset.sum_nonneg
    intro a ha
    split_ifs
    · exact hx i a
    · exact le_rfl
  have hf0 : ∀ i z, 0 ≤ f i z := by
    intro i z
    exact le_max_right _ _
  have hf1 : ∀ i z, f i z ≤ b i := by
    intro i z
    dsimp [f]
    apply max_le
    · linarith [hpot0 i z]
    · exact hb0 i
  have hfull : ∀ i z, 0 < f i z → x i z = w z := by
    intro i z hf
    have hyzero : y i z = 0 := by
      by_contra hn
      have hypos : 0 < y i z := lt_of_le_of_ne (hy i z) (Ne.symm hn)
      have hp := hout i z hypos
      have hz : f i z = 0 := by
        dsimp [f]
        apply max_eq_right
        linarith
      linarith
    rw [hprofile i z, hyzero, add_zero]
  have hres : ∀ i, (∑ z, if inside i z then 0 else x i z) ≤ 1/2-2*b i := by
    intro i
    have heq : (∑ z, if inside i z then 0 else x i z) =
        ∑ z ∈ Finset.univ \ core G (u i) (v i), x i z := by
      have hs : Finset.univ \ core G (u i) (v i) =
          Finset.univ.filter (fun z => z ∉ core G (u i) (v i)) := by
        ext z
        simp
      rw [hs, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z hz
      dsimp [inside]
      by_cases hc : z ∈ core G (u i) (v i) <;> simp [hc]
    rw [heq]
    exact hrem i
  have hstat' : ∀ z, τ ≤ ∑ i, θ i*f i z := hstat
  have htotal := robust_all_action_cover_integrated θ w x f b inside bar τ hθ hsum hw hx
    hb0 hb1 hf0 hf1 hfull hres hbar hstat'
  refine ⟨hb1, u, v, hadj, ?_, hweight, hrem, ?_⟩
  · exact fun i => ⟨hleft i, hright i⟩
  · simpa [inside] using htotal


/-- Robust numeric consequences for any finite core family. -/
theorem robust_near_sharp_core_coverage {I V : Type*} [Fintype I] [Fintype V]
    (θ : I → ℝ) (w : V → ℝ) (inside : I → V → Bool) (β bar τ ε : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hβ : (1 : ℝ)/50 ≤ β) (hbar : bar ≤ 1/4)
    (hnear : 12*β-1/1000 ≤ bar) (hτ : τ=(bar-4*β)/2)
    (hε : ε ≤ 1/1000)
    (hcover : (∑ v, w v*max (4*(τ-ε)-inclusion θ inside v) 0) ≤
      4*bar*(1/2-2*bar)) :
    missedWeight w inside < 7/100 ∧ lowInclusionWeight θ w inside < 9/100 := by
  classical
  let T : ℝ := τ-ε
  obtain ⟨hTlo, hDlt0, hElim0⟩ :=
    approximate_near_sharp_numerics β bar τ ε (bar*(1/2-2*bar)) hβ hbar hnear hτ hε le_rfl
  have hDlt : bar*(1/2-2*bar) < (7/100)*T := by simpa [T] using hDlt0
  have hElim : 4*bar*(1/2-2*bar) < (9/100)*(4*T-2/25) := by simpa [T, mul_assoc] using hElim0
  have hTpos : 0 < T := by dsimp [T]; linarith
  have hlocal (v : V) : 4*T*(if ∀ i, inside i v = false then w v else 0) ≤
      w v*max (4*T-inclusion θ inside v) 0 := by
    by_cases hm : ∀ i, inside i v = false
    · have hp : inclusion θ inside v = 0 := by
        unfold inclusion
        apply Finset.sum_eq_zero
        intro i hi
        simp [hm i]
      rw [if_pos hm, hp, sub_zero]
      have ht : 4*T ≤ max (4*T) 0 := le_max_left _ _
      have hh := mul_le_mul_of_nonneg_left ht (hw v)
      nlinarith
    · rw [if_neg hm, mul_zero]
      exact mul_nonneg (hw v) (le_max_right _ _)
  have htotal : 4*T*missedWeight w inside ≤ 4*bar*(1/2-2*bar) := by
    calc
      _ = ∑ v, 4*T*(if ∀ i, inside i v = false then w v else 0) := by
        unfold missedWeight
        rw [Finset.mul_sum]
      _ ≤ ∑ v, w v*max (4*T-inclusion θ inside v) 0 := by
        apply Finset.sum_le_sum
        intro v hv
        exact hlocal v
      _ ≤ _ := hcover
  have hmiss : missedWeight w inside < 7/100 := by
    by_contra hn
    have hl : (7 : ℝ)/100 ≤ missedWeight w inside := le_of_not_gt hn
    have hp := mul_nonneg (le_of_lt hTpos) (sub_nonneg.mpr hl)
    nlinarith
  have hthreshold : 0 < 4*T-2/25 := by dsimp [T]; linarith
  have hlocal2 (v : V) : (4*T-2/25)*
      (if inclusion θ inside v < 2/25 then w v else 0) ≤
      w v*max (4*T-inclusion θ inside v) 0 := by
    by_cases hm : inclusion θ inside v < 2/25
    · rw [if_pos hm]
      have hh : 4*T-2/25 ≤ max (4*T-inclusion θ inside v) 0 :=
        le_trans (by linarith) (le_max_left _ _)
      have hp := mul_le_mul_of_nonneg_left hh (hw v)
      nlinarith
    · rw [if_neg hm, mul_zero]
      exact mul_nonneg (hw v) (le_max_right _ _)
  have htotal2 : (4*T-2/25)*lowInclusionWeight θ w inside ≤
      4*bar*(1/2-2*bar) := by
    calc
      _ = ∑ v, (4*T-2/25)*
          (if inclusion θ inside v < 2/25 then w v else 0) := by
        unfold lowInclusionWeight
        rw [Finset.mul_sum]
      _ ≤ ∑ v, w v*max (4*T-inclusion θ inside v) 0 := by
        apply Finset.sum_le_sum
        intro v hv
        exact hlocal2 v
      _ ≤ _ := hcover
  have hlow : lowInclusionWeight θ w inside < 9/100 := by
    by_contra hn
    have hl : (9 : ℝ)/100 ≤ lowInclusionWeight θ w inside := le_of_not_gt hn
    have hp := mul_nonneg (le_of_lt hthreshold) (sub_nonneg.mpr hl)
    nlinarith
  exact ⟨hmiss, hlow⟩


open Classical in
/-- Robust real-graph near-sharp core covering theorem. -/
theorem robust_global_near_sharp_cores {I V : Type*} [Fintype I] [Fintype V]
    (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (θ : I → ℝ) (w : V → ℝ) (x y : I → V → ℝ) (b : I → ℝ) (β bar τ ε : ℝ)
    (hθ : ∀ i, 0 < θ i) (hsum : ∑ i, θ i = 1) (hw : ∀ v, 0 ≤ w v)
    (hx : ∀ i v, 0 ≤ x i v) (hy : ∀ i v, 0 ≤ y i v)
    (hprofile : ∀ i v, w v = x i v+y i v)
    (hxm : ∀ i, ∑ v, x i v = 1/2) (hym : ∀ i, ∑ v, y i v = 1/2)
    (hβ : (1 : ℝ)/50 ≤ β) (hglobal : ∀ i, β ≤ energy G (y i))
    (hb0 : ∀ i, 0 ≤ b i)
    (hout : ∀ i v, 0 < y i v → b i ≤ potential G (x i) v)
    (hbar : ∑ i, θ i*b i = bar)
    (hnear : 12*β-1/1000 ≤ bar) (hτ : τ=(bar-4*β)/2)
    (hε : ε ≤ 1/1000)
    (hstat : ∀ v, τ-ε ≤ ∑ i, θ i * max (b i-potential G (x i) v) 0) :
    ∃ u v : I → V,
      (∀ i, G.Adj (u i) (v i)) ∧
      (∀ i, G.IsIndepSet (G.neighborSet (u i)) ∧
            G.IsIndepSet (G.neighborSet (v i))) ∧
      missedWeight w (fun i z => decide (z ∈ core G (u i) (v i))) < 7/100 ∧
      lowInclusionWeight θ w (fun i z => decide (z ∈ core G (u i) (v i))) < 9/100 ∧
      ∃ i, 0 < θ i ∧ 319/500 ≤ (∑ z ∈ core G (u i) (v i), w z) ∧
        (∑ z ∈ Finset.univ \ core G (u i) (v i), x i z) ≤ 11/500 := by
  classical
  have hβpos : 0 < β := by linarith
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => le_of_lt (hθ i)
  obtain ⟨hb1, u, v, hadj, hindep, hweight, hrem, hcover⟩ :=
    robust_global_optima_core_cover G hfree θ w x y b β bar (τ-ε) hθ0 hsum hw hx hy hprofile
      hxm hym hβpos hglobal hb0 hout hbar hstat
  let inside : I → V → Bool := fun i z => decide (z ∈ core G (u i) (v i))
  have hcover' : (∑ z, w z*max (4*(τ-ε)-inclusion θ inside z) 0) ≤
      4*bar*(1/2-2*bar) := by
    simpa [inside, inclusion] using hcover
  have hbarupper : bar ≤ 1/4 := by
    calc
      bar = ∑ i, θ i*b i := hbar.symm
      _ ≤ ∑ i, θ i*(1/4) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hb1 i) (hθ0 i)
      _ = (∑ i, θ i)*(1/4) := by rw [Finset.sum_mul]
      _ = 1/4 := by rw [hsum]; norm_num
  obtain ⟨hmiss, hlow⟩ :=
    robust_near_sharp_core_coverage θ w inside β bar τ ε hw hβ hbarupper hnear hτ hε hcover'
  obtain ⟨i, hipos, hbig⟩ := exists_ge_weighted_mean θ b bar hθ0 hsum hbar
  obtain ⟨_, _, _, _, hcoremass, hcorerem⟩ :=
    near_sharp_numerics β bar τ (bar*(1/2-2*bar)) hβ hbarupper hnear hτ le_rfl
  refine ⟨u, v, hadj, hindep, hmiss, hlow, i, hipos, ?_, ?_⟩
  · have hh := hweight i
    linarith
  · have hh := hrem i
    linarith


#print axioms robust_integrated_pointwise_cover
#print axioms robust_all_action_cover_integrated
#print axioms robust_global_optima_core_cover
#print axioms robust_near_sharp_core_coverage
#print axioms robust_global_near_sharp_cores
end CoreNumerics
