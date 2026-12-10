import Submission.E773.Base
import Submission.E773.WeylShort3
import Submission.E773.ChirpLinear3

/-!
# Global major arcs from the common-slope chart

A single pigeonhole on the row denominator costs a factor `K` in reciprocal
edge density. Both short-slope extractions then run on the same edge set,
with reciprocal density `K²` and box size `Y`. Their gains of `Y²` and `Y`
turn the local scale `longU Y` into the global scale `rootN Y`.
-/

namespace E773.ChartMajorGlobal3

open Finset Erdos773
open Erdos773.Dirichlet (distToInt)
open Erdos773.ChirpLinear3 (Major)

/-- Choose the largest of the `K` fibers, counting each edge exactly once. -/
private lemma common_fiber {α : Type*} {G : Finset α} {K : ℕ} {P : ℕ → α → Prop}
    (hK : 1 ≤ K) (h : ∀ w ∈ G, ∃ q : ℕ, 1 ≤ q ∧ q ≤ K ∧ P q w) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ K ∧ ∃ F ⊆ G, G.card ≤ K*F.card ∧ ∀ w ∈ F, P q w := by
  classical
  choose! f hf₁ hfK hf using h
  let T := Icc 1 K
  let F (q : ℕ) := G.filter fun w ↦ f w = q
  have hmap : (G : Set α).MapsTo f T := fun w hw ↦ mem_Icc.mpr ⟨hf₁ w hw, hfK w hw⟩
  obtain ⟨q,hq,hmax⟩ := T.exists_max_image (fun j ↦ (F j).card) ⟨1, mem_Icc.mpr ⟨le_rfl,hK⟩⟩
  refine ⟨q, (mem_Icc.mp hq).1, (mem_Icc.mp hq).2, F q, filter_subset _ _, ?_, ?_⟩
  · calc
      G.card = ∑ j ∈ T, (F j).card := card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _j ∈ T, (F q).card := sum_le_sum hmax
      _ = K*(F q).card := by simp [T, Nat.card_Icc]
  · intro w hw
    obtain ⟨hw',e⟩ := mem_filter.mp hw
    exact e ▸ hf w hw'

private lemma monomial_le {K a i j : ℕ} (hK : 1 ≤ K) (ha : a ≤ 2^j) (hi : i ≤ j) :
    a*K^i ≤ (2*K)^j := by
  rw [mul_pow]
  exact Nat.mul_le_mul ha (Nat.pow_le_pow_right hK hi)

/-- Fit the short-slope box and check both no-wrap conditions at `longU Y`. -/
private lemma chart_scales {Y K : ℕ} (hK : 1 ≤ K) (hY : (2*K)^40 ≤ Y) :
    (64*K^2)^2 ≤ Y ∧
    (64*((K^2:ℕ):ℝ))^2*((K:ℝ)/(longU Y:ℝ)^2)*(Y:ℝ)^2 ≤ 1 ∧
    4*((K:ℝ)/(longU Y:ℝ))*(Y:ℝ) ≤ 1 := by
  have hfit : (64*K^2)^2 ≤ Y := calc
    _ = 64^2*K^4 := by ring
    _ ≤ (2*K)^40 := monomial_le hK (by decide) (by decide)
    _ ≤ Y := hY
  have hW := (Nat.le_self_pow (by decide : 2 ≠ 0) (64*K^2)).trans hfit
  have hKsq := Nat.le_self_pow (by decide : 2 ≠ 0) K
  have hKY : K ≤ Y := by omega
  have h4Y : 4 ≤ Y := by omega
  have hY₁ := hK.trans hKY
  have hU : 0 < (longU Y:ℝ) := Nat.cast_pos.mpr (pow_pos hY₁ 99)
  have small {a d : ℕ} (ha : a*K*Y^d ≤ (longU Y)^d) :
      (a:ℝ)*((K:ℝ)/(longU Y:ℝ)^d)*(Y:ℝ)^d ≤ 1 := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast ha
  have hQ : (64*K^2)^2*K*Y^2 ≤ (longU Y)^2 := calc
    _ ≤ Y*Y*Y^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hfit hKY)
    _ = Y^4 := by ring
    _ ≤ Y^(99*2) := Nat.pow_le_pow_right hY₁ (by decide)
    _ = (longU Y)^2 := pow_mul Y 99 2
  have hL : 4*K*Y ≤ longU Y := calc
    _ ≤ Y*Y*Y := Nat.mul_le_mul_right _ (Nat.mul_le_mul h4Y hKY)
    _ = Y^3 := by ring
    _ ≤ Y^99 := Nat.pow_le_pow_right hY₁ (by decide)
  refine ⟨hfit, ?_, ?_⟩
  · simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using small hQ
  · simpa only [pow_one, Nat.cast_ofNat] using small (a := 4) (d := 1) (by simpa using hL)

/-- `W^12*K`, for `W = 64*K²`, pays for both precision and denominators. -/
private lemma chart_height {K : ℕ} (hK : 1 ≤ K) : (64*K^2)^12*K ≤ (2*K)^72 := calc
  _ = 64^12*K^25 := by ring
  _ ≤ _ := monomial_le hK (by decide) (by decide)

/-- Lift the chart witness `s` for `q*x` to the denominator `s*q` for `x`.
The local error gains exactly the missing factor `Y^d`. -/
private lemma major_at_root {Y K q s W i d H : ℕ} {x : ℝ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hden : s*q ≤ H) (hnum : W^i*K ≤ H)
    (hx : distToInt ((s:ℝ)*((q:ℝ)*x)) ≤ (W:ℝ)^i*((K:ℝ)/(longU Y:ℝ)^d)/(Y:ℝ)^d) :
    Major d (rootN Y) H x := by
  refine ChirpLinear3.Major.of_distToInt (q := s*q) (Nat.mul_pos hs hq) (by exact_mod_cast hden) ?_
  rw [Nat.cast_mul, mul_assoc]
  refine hx.trans ?_
  have hroot : (rootN Y:ℝ) = (longU Y:ℝ)*(Y:ℝ) := by exact_mod_cast pow_succ Y 99
  rw [hroot, mul_pow, ← mul_div_assoc, div_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)

/-- Global common-slope extraction, with cutoff exponent `40` and common
height `((2*K)^72 : ℕ)`. No primality or lower box bound is required. -/
theorem common_slope_major {G : Finset (ℕ × ℕ)} {Y K : ℕ} {σ σ' C p0 p' h h' : ℝ}
    (hK : 1 ≤ K) (hY : (2*K)^40 ≤ Y) (hden : Y^2 ≤ K*G.card)
    (hbox : ∀ w ∈ G, w.1 ≤ Y ∧ w.2 ≤ Y)
    (hhit : ∀ w ∈ G, ∃ q : ℕ, 1 ≤ q ∧ q ≤ K ∧
      distToInt ((q:ℝ)*(σ*(w.1:ℝ)^2-σ'*(w.2:ℝ)^2)) ≤ (K:ℝ)/(longU Y:ℝ)^2 ∧
      distToInt ((q:ℝ)*(C*(w.1:ℝ)*(w.2:ℝ))) ≤ (K:ℝ)/(longU Y:ℝ)^2 ∧
      distToInt ((q:ℝ)*(p0*(w.1:ℝ)-p'*(w.2:ℝ))) ≤ (K:ℝ)/(longU Y:ℝ) ∧
      distToInt ((q:ℝ)*(h*(w.2:ℝ)-h'*(w.1:ℝ))) ≤ (K:ℝ)/(longU Y:ℝ)) :
    Major 2 (rootN Y) ((2*K)^72 : ℕ) σ ∧
    Major 2 (rootN Y) ((2*K)^72 : ℕ) σ' ∧
    Major 2 (rootN Y) ((2*K)^72 : ℕ) C ∧
    Major 1 (rootN Y) ((2*K)^72 : ℕ) p0 ∧
    Major 1 (rootN Y) ((2*K)^72 : ℕ) p' ∧
    Major 1 (rootN Y) ((2*K)^72 : ℕ) h ∧
    Major 1 (rootN Y) ((2*K)^72 : ℕ) h' := by
  obtain ⟨q,hq,hqK,F,hFG,hcard,hit⟩ := common_fiber hK hhit
  let E := K^2
  let W := 64*E
  have hE : 1 ≤ E := one_le_pow₀ hK
  have hW : 1 ≤ W := by dsimp [W]; omega
  have hdenF : Y^2 ≤ E*F.card := by
    simpa only [E, sq, mul_assoc] using hden.trans (Nat.mul_le_mul_left K hcard)
  have boxF (w : ℕ × ℕ) (hw : w ∈ F) := hbox w (hFG hw)
  obtain ⟨hfit,hsmallQ,hsmallL⟩ := chart_scales hK hY
  have hfitL : W ≤ Y := (Nat.le_self_pow (by decide : 2 ≠ 0) W).trans hfit
  obtain ⟨a,ha,haW,hσ,hσ',hC⟩ := WeylShort3.quadratic_box_of_le
    (A := (q:ℝ)*σ) (B := (q:ℝ)*σ') (C := (q:ℝ)*C)
    hE hfit hdenF boxF (by positivity) hsmallQ (fun w hw ↦ by
      obtain ⟨hs,hc,_⟩ := hit w hw
      simpa only [mul_sub, ← mul_assoc] using And.intro hs hc)
  obtain ⟨b,hb,hbW,hp,hp',hh,hh'⟩ := WeylShort3.linear_chart
    (p := (q:ℝ)*p0) (p' := (q:ℝ)*p') (h := (q:ℝ)*h) (h' := (q:ℝ)*h')
    hE hfitL hdenF boxF (by positivity) hsmallL (fun w hw ↦ by
      simpa only [mul_sub, ← mul_assoc] using (hit w hw).2.2)
  have budget {i : ℕ} (hi : i ≤ 12) : W^i*K ≤ (2*K)^72 :=
    (Nat.mul_le_mul_right K (Nat.pow_le_pow_right hW hi)).trans (chart_height hK)
  have den {s i : ℕ} (hs : s ≤ W^i) (hi : i ≤ 12) : s*q ≤ (2*K)^72 :=
    (Nat.mul_le_mul hs hqK).trans (budget hi)
  have quad {x : ℝ} := major_at_root (d := 2) (Y := Y) (x := x) hq ha
    (den haW (by decide)) (budget (i := 12) le_rfl)
  have lin {x : ℝ} := major_at_root (d := 1) (Y := Y) (x := x) hq hb
    (den hbW (by decide)) (budget (i := 5) (by decide))
  have hWr : (W:ℝ) = 64*(E:ℝ) := by simp [W]
  simp only [hWr, pow_one] at quad lin
  exact ⟨quad hσ, quad hσ', quad hC, lin hp, lin hp', lin hh, lin hh'⟩

end E773.ChartMajorGlobal3

namespace E773
export ChartMajorGlobal3 (common_slope_major)
end E773
