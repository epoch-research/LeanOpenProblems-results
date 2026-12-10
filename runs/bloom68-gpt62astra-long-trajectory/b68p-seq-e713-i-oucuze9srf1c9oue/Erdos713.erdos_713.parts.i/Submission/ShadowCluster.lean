import Submission.ShadowClusterTransfer

/-! # Chart selection and quartet transfer for repeated traces

The line labels of the chart are indices of actual representative blocks.
Only high-frequency points **on that representative** are kept. The chart is
exactly linear: a pair on two lines would consume more than its entire
pool. The six-side rule first puts the third diagonal point on a slightly
larger line. Majority-only defects are discarded at the triple-fibre cost
`|P| D`, not the pair-fibre cost `D⁴`.

`cluster_order_window` has absolute constants, uniform in both finite types.
`cluster_order_window_of_le` accepts smaller tolerances without rerunning
selection. `Cluster.Selection.to_pencil` exposes the intermediate bounds.
-/
namespace Shadow713.Trace
open Finset Function Pencil
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Cluster
variable {P B : Type*} [Fintype P] [Fintype B] {T : Trace P B} {k : ℝ}

private theorem compl_bound {X : Type*} [Fintype X] (s : Finset (X × X)) {a b c : ℝ} (hk : Large k)
    (hi : (Fintype.card X : ℝ) ≤ a*k^2) (lo : b*k^4 ≤ s.card) (hc : a^2-b ≤ c) :
    (sᶜ.card : ℝ) ≤ c*k^4 := by
  have he := card_compl_add_card s
  have he' : (sᶜ.card : ℝ) + s.card = (Fintype.card X : ℝ)^2 := by
    simp only [Fintype.card_prod,← sq] at he; exact_mod_cast he
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
  have h₂ := mul_le_mul_of_nonneg_right hc (pow_nonneg (large_pos hk).le 4)
  nlinarith only [h₁,h₂,lo,he']

namespace Selection
variable (S : Selection T k)

theorem to_pencil (hk : Large k) (h : T.AtScale k tiny) (hr : T.Repeated k tiny) :
    Bounds S.actual k tolerance ∧ (failures S.actual : ℝ) ≤ tolerance*k^8 := by
  let _ : DecidableEq S.L := fun a b ↦ Classical.propDecidable (a = b)
  have kp := large_pos hk; have ep := eps_pos
  have pc := S.pairs_lo hk h hr
  have jc := compl_bound S.pairs hk h.points_hi pc (c := 600*eps) (by norm_num [tiny,eps])
  have hcj : ((covered S.actual)ᶜ.card : ℝ) ≤ 600*eps*k^4 := (Nat.cast_le.mpr (card_le_card (compl_subset_compl.mpr S.actual_covered))).trans jc
  have hce : (S.errors.card : ℝ) ≤ 601*eps*k^4 := by
    have hu : (S.errors.card : ℝ) ≤ S.pairsᶜ.card + (T.badPairs.card : ℝ) := by exact_mod_cast card_union_le S.pairsᶜ T.badPairs
    have he := mul_le_mul_of_nonneg_right (show tiny ≤ eps by norm_num [tiny,eps]) (pow_nonneg kp.le 4)
    linarith only [hu,jc,h.bad_count,he]
  have lin : LinearChart S.actual := S.actual_linear hk h
  have lineCap (i : S.L) : (degree (dual S.actual) i : ℝ) ≤ (1+13*eps)*k :=
    (S.actual_line_cap h i).trans (mul_le_mul_of_nonneg_right (by norm_num [eps,tiny]) kp.le)
  have hm := meets_of_covered hk h lin lineCap (pc.trans (Nat.cast_le.mpr (card_le_card S.actual_covered)))
  have hcm := compl_bound _ hk (S.lines_hi hk h) hm (c := 1300*eps) (by norm_num [eps])
  have bj := (Nat.cast_le (α := ℝ) |>.mpr (missing_budget lin)).trans hcj
  have bm := (Nat.cast_le (α := ℝ) |>.mpr (missing_budget (LinearChart.dual lin))).trans hcm
  have hP : (Fintype.card P : ℝ) ≤ 2*k^2 := h.points_hi.trans (mul_le_mul_of_nonneg_right (by norm_num [eps,tiny]) (sq_nonneg k))
  have hL : (Fintype.card S.L : ℝ) ≤ 2*k^2 := (S.lines_hi hk h).trans (mul_le_mul_of_nonneg_right (by norm_num [eps]) (sq_nonneg k))
  constructor
  · exact ⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num [tiny,eps,tolerance]) (sq_nonneg k)) h.points_lo,
      h.points_hi.trans (mul_le_mul_of_nonneg_right (by norm_num [tiny,eps,tolerance]) (sq_nonneg k)),
      (S.lines_hi hk h).trans (mul_le_mul_of_nonneg_right (by norm_num [eps,tolerance]) (sq_nonneg k)),
      fun p ↦ (S.actual_point_cap hk h p).trans (mul_le_mul_of_nonneg_right (by norm_num [eps,tolerance]) kp.le),
      fun i ↦ (lineCap i).trans (mul_le_mul_of_nonneg_right (by norm_num [eps,tolerance]) kp.le),
      bj.trans (mul_le_mul_of_nonneg_right (by norm_num [eps,tolerance]) (pow_nonneg kp.le 4)),
      bm.trans (mul_le_mul_of_nonneg_right (by norm_num [eps,tolerance]) (pow_nonneg kp.le 4))⟩
  let D := ⌊2*k⌋₊
  have hD : (D : ℝ) ≤ 2*k := Nat.floor_le (by positivity)
  have hD' : (3/2)*k ≤ (D : ℝ) := by
    have hh := Nat.lt_floor_add_one (2*k); change 2*k < (D:ℝ)+1 at hh
    have hb : (2:ℝ) ≤ k := (by norm_num : (2:ℝ) ≤ 10^60).trans hk
    linarith only [hh,hb]
  have hn : Fintype.card P ≤ D^2 := by
    have hh := pow_le_pow_left₀ (a := (3/2)*k) (by positivity) hD' 2
    exact_mod_cast (show (Fintype.card P : ℝ) ≤ (D : ℝ)^2 by nlinarith only [hP,hh,sq_nonneg k])
  have cap (i : S.L) : degree (dual S.actual) i ≤ D := Nat.le_floor ((lineCap i).trans (mul_le_mul_of_nonneg_right (by norm_num [eps]) kp.le))
  have hf := Quartet.failure_budget lin cap hn S.errors S.triples (S.close hk h)
  have htrip := S.triples_hi hk h
  have hfr : (failures S.actual : ℝ) ≤
      6*((covered S.actual)ᶜ.card*(Fintype.card P : ℝ)^2) + 4*((Fintype.card S.L : ℝ)*(Fintype.card P*(D:ℝ)^3)) +
      3*((covered (dual S.actual))ᶜ.card*(D:ℝ)^4) + 49*((S.errors.card : ℝ)*(D:ℝ)^4) + (S.triples.card : ℝ)*(Fintype.card P*(D:ℝ)) := by exact_mod_cast hf
  have small : k^7 ≤ eps*k^8 := by simpa only [one_mul] using (calc
    1*k^7 ≤ (eps*k)*k^7 := mul_le_mul_of_nonneg_right (one_le_eps hk) (pow_nonneg kp.le 7)
    _ = _ := by ring)
  calc _ ≤ _ := hfr
       _ ≤ 6*((600*eps*k^4)*(2*k^2)^2) + 4*((2*k^2)*((2*k^2)*(2*k)^3)) +
           3*((1300*eps*k^4)*(2*k)^4) + 49*((601*eps*k^4)*(2*k)^4) + (1712*eps*k^5)*((2*k^2)*(2*k)) := by gcongr
       _ = 554832*eps*k^8 + 128*k^7 := by ring
       _ ≤ 554832*eps*k^8 + 128*(eps*k^8) := by gcongr
       _ = (554960*eps)*k^8 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [eps,tolerance]) (pow_nonneg kp.le 8)

end Selection
end Cluster

open Cluster

/-- Finite monotone form: even the two input error rates may be chosen
independently below the absolute tolerance. -/
theorem cluster_order_window_of_le {P B : Type*} [Fintype P] [Fintype B] (T : Trace P B)
    {k δ η : ℝ} (hk : (10:ℝ)^60 ≤ k) (hd : δ ≤ tiny) (he : η ≤ tiny)
    (h : T.AtScale k δ) (hr : T.Repeated k η) :
    ∃ r : ℕ, (0.88:ℝ)*k ≤ (2:ℝ)^r ∧ (2:ℝ)^r ≤ 1.08*k := by
  have hs := scale_mono (large_pos hk).le h hd
  obtain ⟨S⟩ := select hk hs
  obtain ⟨hc,hf⟩ := S.to_pencil hk hs (repeated_mono (large_pos hk).le hr he)
  exact chart_order_window S.actual ((by norm_num : (100000000000000:ℝ) ≤ 10^60).trans hk) hc hf

universe u v
/-- Absolute sufficient tolerances for chart selection and quartet transfer. -/
theorem cluster_order_window :
    ∃ η > (0:ℝ), ∃ δ > (0:ℝ), ∃ K : ℕ, ∀ k : ℝ, (K:ℝ) ≤ k →
      ∀ (P : Type u) (B : Type v) [Fintype P] [Fintype B] (T : Trace P B),
        T.AtScale k δ → T.Repeated k η → ∃ r : ℕ, (0.88:ℝ)*k ≤ (2:ℝ)^r ∧ (2:ℝ)^r ≤ 1.08*k := by
  refine ⟨tiny,tiny_pos,tiny,tiny_pos,10^60,?_⟩
  intro k hk P B _ _ T
  exact cluster_order_window_of_le T (by exact_mod_cast hk) le_rfl le_rfl

end
end Shadow713.Trace
