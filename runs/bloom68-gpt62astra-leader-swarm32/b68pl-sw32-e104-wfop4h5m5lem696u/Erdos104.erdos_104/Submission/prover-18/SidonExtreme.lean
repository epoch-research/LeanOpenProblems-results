import Submission.ActualSidon

/-! # Single-step contradiction at a balanced near-extremizer
The precision and the error quota are chosen before the child-size cutoff, the mark
set, or its site types. Defects and child profiles are assessed on actual marks.
-/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Erdos104.ParabolicCells
open Finset
variable {I J K E W U V : Type*}

abbrev gap (η : ℝ) := ((η/24)^3)^2/12

/-- If `n²≤K₀ W(parent)`, this tolerance works simultaneously for the discarded
marks, the upper bound on all large children and closeness to the extremal density. -/
structure Tolerance (ρ η K₀ : ℝ) where
  r : ℝ
  pos : 0<r
  small : r≤ρ/4
  saves : 8*r ≤ ρ*gap η
  h : ℕ
  big : 2*K₀ ≤ h*r
  hp : 0<h

theorem tolerance {ρ η : ℝ} (hρ : 0<ρ) (he : 0<η) (K₀ : ℝ) : Nonempty (Tolerance ρ η K₀) := by
  let r := min (ρ/4) (ρ*gap η/8)
  have hr : 0<r := lt_min (by positivity) (by unfold gap; positivity)
  obtain ⟨m,hm⟩ := exists_nat_ge (2*K₀/r)
  exact ⟨⟨r,hr,min_le_left ..,by linarith [show r≤ρ*gap η/8 from min_le_right ..],m+1,
    by push_cast; linarith [(div_le_iff₀ hr).mp hm], by omega⟩⟩

/-- Useful for obtaining the parent comparison directly from true pair budgets. -/
theorem geom_cube {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : (geom a b c)^3 = (a*b*c)^2 := by
  unfold geom
  rw [← Real.rpow_mul_natCast (by positivity),show (2/3:ℝ)*(3:ℕ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem compare {a b c d γ m n : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (_hd : 0≤d) (hγ : 0<γ) (hn : 0≤n)
    (hm : γ*geom a b c ≤ m) (hs : m*n ≤ d*(a*b*c)) : n^2 ≤ (d/γ)^2*geom a b c := by
  let G := geom a b c
  have hp : 0<G := Real.rpow_pos_of_pos (by positivity) _
  have hg : γ*G*n ≤ d*(a*b*c) := (mul_le_mul_of_nonneg_right hm hn).trans hs
  have h2 := pow_le_pow_left₀ (by positivity : 0≤γ*G*n) hg 2
  have hh : G^3=(a*b*c)^2 := geom_cube ha.le hb.le hc.le
  have h3 : n^2*(γ^2*G^2) ≤ (d/γ)^2*G*(γ^2*G^2) := calc
    _ = (γ*G*n)^2 := by ring
    _ ≤ (d*(a*b*c))^2 := h2
    _ = d^2*G^3 := by rw [mul_pow,hh]
    _ = _ := by field_simp
  exact le_of_mul_le_mul_right h3 (by positivity : 0 < γ^2*G^2)

/-- If a child has density above `γ>0` and pairwise multiplicities bounded by
`d`, its mark count is bounded in terms of its *smallest* actual role. The same
statement applies after any permutation of the three roles. -/
theorem small_site {a b c d γ m : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (hγ : 0<γ) (hm : 0 < m)
    (hg : γ*geom a b c ≤ m) (h1 : m ≤ d*a*b) (h2 : m ≤ d*a*c) : γ^3*m ≤ d^4*a^2 := by
  have hh : m*m ≤ (d*a*b)*(d*a*c) := mul_le_mul h1 h2 hm.le (by positivity)
  have h' : (m*m)^2 ≤ ((d*a*b)*(d*a*c))^2 := pow_le_pow_left₀ (by positivity) hh 2
  have hx := pow_le_pow_left₀ (mul_nonneg hγ.le (geom_nn ha hb hc)) hg 3
  apply le_of_mul_le_mul_right (a := m^3) _ (pow_pos hm _)
  calc
    (γ^3*m)*m^3 ≤ γ^3 * (d^4*a^2*(a*b*c)^2) := by
      have h4 : m^4 ≤ d^4*a^2*(a*b*c)^2 := by convert h' using 1 <;> ring
      nlinarith only [mul_le_mul_of_nonneg_left h4 (pow_nonneg hγ.le 3)]
    _ = (d^4*a^2)*(γ*geom a b c)^3 := by rw [mul_pow γ _ 3,geom_cube ha hb hc]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

namespace Layout
variable [DecidableEq U] [DecidableEq V] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq W]
    (D : Layout W U V I J K E)

/-- Any sufficiently large node with almost extremal density and the given error
quota has a single genuine child near-full in all three site projections. Upper
bounds on small children are unnecessary. The statement includes `L=0` or an empty
accepted submask. The output is an *occupied enhanced pair*, not a nominal cell. -/
theorem near {η ρ K₀ : ℝ} (he : 0<η) (he' : η≤1) (hρ : 0<ρ) (g : Tolerance ρ η K₀)
    (L n : ℕ) (hn : 2*(g.h*L)^2≤n) (hB : (D.M.image D.b).card≤n) (hC : (D.M.image D.c).card≤n)
    (hM : D.M.Nonempty) (hK : (n:ℝ)^2≤K₀*D.size D.M) (hden : (ρ-g.r)*D.size D.M ≤ D.M.card)
    (hd : (g.h:ℝ)*((D.M \ D.T).card:ℝ) ≤ n^2)
    (hm : ∀ p∈D.parts, L<(D.cell p).card → ((D.cell p).card:ℝ) ≤ (ρ+g.r)*D.size (D.cell p)) :
    ∃ p∈D.parts, (1-η)*(D.M.image D.a).card < ((D.cell p).image D.a).card ∧
      (1-η)*(D.M.image D.b).card < ((D.cell p).image D.b).card ∧
      (1-η)*(D.M.image D.c).card < ((D.cell p).image D.c).card := by
  by_contra! H
  have hbal : D.Balanced η := by
    intro p hp
    by_cases h : ((D.cell p).image D.a).card ≤ (1-η)*(D.M.image D.a).card
    · exact Or.inl h
    by_cases k : ((D.cell p).image D.b).card ≤ (1-η)*(D.M.image D.b).card
    · exact Or.inr (Or.inl k)
    exact Or.inr (Or.inr (H p hp (lt_of_not_ge h) (lt_of_not_ge k)))
  let W := D.size D.M
  have hw : 0<W := Real.rpow_pos_of_pos (mul_pos (mul_pos (by exact_mod_cast (hM.image D.a).card_pos) (by exact_mod_cast (hM.image D.b).card_pos)) (by exact_mod_cast (hM.image D.c).card_pos)) _
  have hpos := g.pos
  have h := D.node n g.h L hn hB hC hM he he' hbal (show 0 ≤ ρ+g.r by linarith) hm
  change (g.h:ℝ)*D.M.card ≤ g.h*((D.M \ D.T).card:ℝ)+n^2+g.h*(ρ+g.r)*(1-gap η)*W at h
  have hsave : 3*g.r < ρ*gap η + g.r*gap η := by
    have hz : 0≤gap η := by positivity
    linarith [g.saves,mul_nonneg g.pos.le hz]
  have hh : (0:ℝ)<g.h := Nat.cast_pos.mpr g.hp
  have hcost : 2*(n:ℝ)^2 ≤ (g.h:ℝ)*g.r*W := by linarith [mul_le_mul_of_nonneg_right g.big hw.le,show (n:ℝ)^2 ≤ K₀*W from hK]
  have hbound := mul_le_mul_of_nonneg_left hden hh.le
  change (g.h:ℝ)*((ρ-g.r)*W) ≤ _ at hbound
  nlinarith only [hbound,h,hd,hcost,mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hsave hw) hh]
end Layout
end Erdos104.ParabolicCells
