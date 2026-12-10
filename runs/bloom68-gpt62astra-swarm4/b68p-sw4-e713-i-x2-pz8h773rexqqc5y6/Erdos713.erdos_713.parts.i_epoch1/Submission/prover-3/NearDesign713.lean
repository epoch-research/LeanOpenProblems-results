import Submission.FrameInter713
import Submission.FrameUnion713
import Submission.FrameMass713

/-!
# A dyadic obstruction for near-Moore graphs excluding the split quadrangle

The host is an ordinary simple graph; pair coverage and the uniform degree
cap are all that is required. See `dyadic_of_pfree` for the qualitative
finite-gap formulation.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos713.NearDesign

/-- A loss tolerance in the degree and pair-coverage hypotheses. -/
abbrev xi : ℝ := 1 / 10^20

private abbrev gamma : ℝ := 1 / 10^14

/-- Quantitative form. The deliberately coarse absolute thresholds avoid
limiting quantifiers and are independent of all other parameters. -/
theorem dyadic_explicit {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hlarge : 10^44 ≤ Fintype.card V) (hfree : NonFano.P.Free G)
    (hdeg : ∀ v, Stab.d G v ≤ (1+xi)*Real.sqrt (Stab.nr V))
    (hpair : Stab.smallPairs G 1 ≤ xi * (Stab.nr V)^2) :
    ∃ k : ℕ, (0.95 : ℝ) * Real.sqrt (Stab.nr V) ≤ (2 : ℝ)^k ∧
      (2 : ℝ)^k ≤ 1.15 * Real.sqrt (Stab.nr V) := by
  classical
  let n := Stab.nr V
  let s := Real.sqrt n
  have hN : (10:ℝ)^44 ≤ n := by change (10:ℝ)^44 ≤ (Fintype.card V:ℝ); exact_mod_cast hlarge
  have hn : 0 < n := by linarith only [hN, show (0:ℝ)<10^44 by norm_num]
  have hs2 : s^2 = n := Real.sq_sqrt hn.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : (10:ℝ)^22 ≤ s := by nlinarith only [hs2,hN,hs0]
  let m : ℕ := ⌊(1+xi)*s⌋₊
  have D (v : V) : (G.neighborSet v).ncard ≤ m := by
    rw [←G.coe_neighborFinset v, Set.ncard_coe_finset]
    exact Nat.le_floor (hdeg v)
  have hm_hi : (m:ℝ) ≤ (1+xi)*s := Nat.floor_le (by positivity)
  have hm_lo : s ≤ (m:ℝ) := by
    have hh : (1+xi)*s < (m:ℝ)+1 := Nat.lt_floor_add_one _
    dsimp only [xi] at hh
    nlinarith only [hh,hs]
  have hm_pos : 1 ≤ m := by
    have hh : 1 ≤ (m:ℝ) := by linarith only [hs, hm_lo]
    exact_mod_cast hh
  have hn_pos : 0 < Fintype.card V := by omega
  have hm_sq : (m:ℝ)^2 ≤ (1+3*xi)*n := calc
    _ ≤ ((1+xi)*s)^2 := by gcongr
    _ = (1+xi)^2 * n := by rw [mul_pow,hs2]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [xi]) hn.le
  have hs_small : s ≤ xi * n := by
    rw [←hs2]; dsimp only [xi]; nlinarith only [mul_nonneg hs0 (sub_nonneg.mpr hs)]
  have hconst : 1 ≤ xi*n := by dsimp only [xi]; linarith only [hN]
  have hm_small : (m:ℝ)+1 ≤ (3+xi)*xi*n := by
    nlinarith only [hm_hi,hconst,show (1+xi)*s ≤ (1+xi)*(xi*n) from
      mul_le_mul_of_nonneg_left hs_small (by norm_num [xi]), hn.le]
  have hmass : (Stage.mass G:ℝ) ≤ (20*xi)*n^2 := by
    have h := Stage.mass_bound G m D
    change (Stage.mass G:ℝ) ≤ 4*Stab.smallPairs G 1 + 3*(n*(m:ℝ)^2-n^2)+2*n*((m:ℝ)+1) at h
    change Stab.smallPairs G 1 ≤ xi*n^2 at hpair
    calc
      _ ≤ 4*(xi*n^2) + 3*(n*((1+3*xi)*n)-n^2)+2*n*((3+xi)*xi*n) :=
        h.trans (by gcongr)
      _ = (19 + 2*xi)*xi * n^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [xi]) (sq_nonneg n)
  have h97 : (n+(m:ℝ)^2)^2 ≤ 9*n^2 := by
    calc
      _ ≤ (3*n)^2 := by gcongr; nlinarith only [hm_sq, hn.le, show 3*xi*n ≤ n from
                                 by dsimp only [xi]; nlinarith only [hn.le]]
      _ = _ := by ring
  have hB : 73*(Stage.bound G m:ℝ) ≤ gamma*n^4 := by
    simp only [Stage.bound,Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
    change 73*((Stage.mass G:ℝ)*(n+(m:ℝ)^2)^2) ≤ _
    calc
      _ ≤ 73*((20*xi*n^2)*(9*n^2)) := by gcongr
      _ = (73*20*9*xi)*n^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [xi,gamma]) (by positivity)
  have hcard : (1-gamma)*n^4 ≤ (FrameInter.cleanFrames G).card := by
    have h' : n^4 ≤ ((FrameInter.cleanFrames G).card:ℝ) + 73 * (Stage.bound G m:ℝ) := by
      change (Fintype.card V:ℝ)^4 ≤ _
      exact_mod_cast Stage.frames_plus_bound G m D hfree
    linarith only [h',hB]
  have hscale : (1-gamma)*(m:ℝ)^2 ≤ n :=
    (mul_le_mul_of_nonneg_left hm_sq (by norm_num [gamma])).trans (by
      rw [←mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_right (by norm_num [gamma,xi] :
        (1-gamma)*(1+3*xi) ≤ 1) hn.le) (by simp))
  obtain ⟨k, h1, h2⟩ := FrameInter.power_two_of_many_frames G D hm_pos hn_pos
    (show gamma < 1 by norm_num [gamma]) (show gamma ≤ 1 by norm_num [gamma]) hscale hcard
    (by norm_num [gamma,LatinInter.tolerance])
  refine ⟨k, ?_, ?_⟩
  · dsimp only [s,n] at hm_lo; nlinarith only [h1,hm_lo,hs0]
  · change (2:ℝ)^k ≤ 1.15*s
    dsimp only [xi] at hm_hi
    nlinarith only [h2,hm_hi,hs0]

/-- Every sufficiently large split-Fano-free graph with an almost-Moore
degree cap and nearly complete two-path coverage has near-dyadic scale. -/
theorem dyadic_of_pfree.{u} : ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V]
    (G : SimpleGraph V), N ≤ Fintype.card V → NonFano.P.Free G →
    (∀ v, Stab.d G v ≤ (1+ε)*Real.sqrt (Stab.nr V)) →
    Stab.smallPairs G 1 ≤ ε*(Stab.nr V)^2 →
    ∃ k : ℕ, (0.95:ℝ)*Real.sqrt (Stab.nr V) ≤ (2:ℝ)^k ∧
      (2:ℝ)^k ≤ 1.15 * Real.sqrt (Stab.nr V) := by
  exact ⟨xi, by norm_num [xi], 10^44, fun G => dyadic_explicit G⟩

end Erdos713.NearDesign
end
