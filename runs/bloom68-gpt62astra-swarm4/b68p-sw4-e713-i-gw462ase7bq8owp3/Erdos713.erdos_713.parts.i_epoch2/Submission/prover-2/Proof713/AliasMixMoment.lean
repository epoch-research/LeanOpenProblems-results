import Submission.Proof713.AliasMixCounts

/-! The ordered, diagonal-inclusive defect and all `O(n sqrt n)` label costs
are negligible under the original near-extremal graph statistics. -/
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section
namespace Erdos713.AliasLow
open Erdos713.Seq

def capD (n : ℕ) := 3*n.sqrt

def noise {n : ℕ} (G : SimpleGraph (Fin n)) := defect G + n*capD n + 1

lemma density_sq {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    (density G)^2 * (n : ℝ)^2 ≤ (sqdeg G : ℝ) := by
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n))
    (fun x => (nbr G x).card) (fun _ => 1)
  have total : (∑ x, (nbr G x).card) = 2*G.edgeFinset.card := by
    simpa only [nbr_card] using G.sum_degrees_eq_twice_card_edges
  simp only [mul_one,one_pow,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,total] at hc
  have hc' : (2*(G.edgeFinset.card : ℝ))^2 ≤ (sqdeg G : ℝ)*n := by exact_mod_cast hc
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (density G)^2 * (n : ℝ)^2 * n = (2*(G.edgeFinset.card : ℝ))^2 := by
    simp only [density,Fintype.card_fin,div_pow,mul_pow,Real.sq_sqrt pos.le]; field_simp
  exact le_of_mul_le_mul_right (he.le.trans hc') pos

lemma cap_eventually {n : ℕ → ℕ} (G : ∀ k, SimpleGraph (Fin (n k))) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ k in atTop, ∀ v, ((nbr (G k) v).card : ℝ) ≤ 2*Real.sqrt (n k)) :
    ∀ᶠ k in atTop, ∀ v, (nbr (G k) v).card ≤ capD (n k) := by
  filter_upwards [hn.eventually_ge_atTop 4,hd] with k h hh v
  have hs : 2 ≤ (n k).sqrt := Nat.le_sqrt.mpr h
  have hsr : (2 : ℝ) ≤ ((n k).sqrt : ℝ) := by exact_mod_cast hs
  have he := hh v
  have hcap : ((nbr (G k) v).card : ℝ) ≤ 3*((n k).sqrt : ℝ) := by
    linarith only [he, Real.real_sqrt_lt_nat_sqrt_succ (a := n k), hsr]
  exact_mod_cast hcap

lemma noise_upper {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hd : ∀ v, (nbr G v).card ≤ capD n) :
    (noise G : ℝ)/(n : ℝ)^2 ≤ 4 + 6*((exc G 2 : ℝ)/(n : ℝ)^2) +
      12/Real.sqrt n + 1/(n : ℝ) + (1/(n : ℝ))^2 - 2*(density G)^2 := by
  have h : defect G + 2*sqdeg G ≤ 4*n^2 + 6*exc G 2 + (3*capD n+1)*n := by
    simpa [nv] using defect_bound G hd
  have hc := density_sq G hn
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sq_sqrt pos.le
  have hs0 := Real.sqrt_pos.mpr pos
  have hnD : (capD n : ℝ) ≤ 3*Real.sqrt n := by
    simp only [capD,Nat.cast_mul,Nat.cast_ofNat]; gcongr; apply Real.nat_sqrt_le_real_sqrt
  have hnoise : (noise G : ℝ) + 2*(density G)^2*n^2 ≤
      4*(n : ℝ)^2 + 6*exc G 2 + (12*Real.sqrt n+1)*n + 1 := by
    simp only [noise,Nat.cast_add,Nat.cast_one,Nat.cast_mul]; zify at h
    have h' : (defect G : ℝ) + 2*(sqdeg G : ℝ) ≤ 4*(n : ℝ)^2 + 6*(exc G 2 : ℝ) + (3*(capD n : ℝ)+1)*n := by exact_mod_cast h
    nlinarith only [h',hc,mul_le_mul_of_nonneg_right hnD pos.le]
  have hz : 12 / Real.sqrt n * (n : ℝ)^2 = 12*Real.sqrt n*n := by
    field_simp; nlinarith only [hs,congrArg (fun z : ℝ => 12*(n : ℝ)*z) hs]
  apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
  calc _ ≤ 4*(n : ℝ)^2 + 6*exc G 2 + (12*Real.sqrt n+1)*n + 1 - 2*(density G)^2*n^2 := by linarith
       _ = _ := by
         simp only [sub_mul,add_mul,hz]; field_simp; ring

/-- First-moment (not second-codegree-moment) uniform control of the bad pairs. -/
theorem noise_rare {n : ℕ → ℕ} (G : ∀ k, SimpleGraph (Fin (n k))) (hn : Tendsto n atTop atTop)
    (hden : Tendsto (fun k => density (G k)) atTop (nhds (Real.sqrt 2)))
    (hex : Rare (n := n) (fun k => exc (G k) 2) 2)
    (hd : ∀ᶠ k in atTop, ∀ v, ((nbr (G k) v).card : ℝ) ≤ 2*Real.sqrt (n k)) :
    Rare (n := n) (fun k => noise (G k)) 2 := by
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hS := Real.tendsto_sqrt_atTop.comp hN
  have h₁ := hS.const_div_atTop 12
  have h₂ := hN.const_div_atTop 1
  have hlim := (((((hex.const_mul 6).const_add 4).add h₁).add h₂).add (h₂.pow 2)).sub ((hden.pow 2).const_mul 2)
  have ev : ∀ᶠ k in atTop, 0 < n k := hn.eventually_gt_atTop 0
  apply squeeze_zero' (.of_forall (fun _ => by positivity))
    (ev.and (cap_eventually G hn hd) |>.mono (fun k hh => noise_upper _ hh.1 hh.2))
  simpa only [Function.comp_apply, mul_zero,add_zero,zero_add,zero_pow (by decide : 2 ≠ 0),Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    show (4 : ℝ)-2*2=0 by norm_num] using hlim

end Erdos713.AliasLow
