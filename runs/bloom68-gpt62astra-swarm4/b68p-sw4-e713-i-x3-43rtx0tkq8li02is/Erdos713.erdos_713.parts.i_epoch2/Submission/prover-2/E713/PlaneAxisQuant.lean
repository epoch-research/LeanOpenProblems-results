import Submission.E713.PlaneAxisSelect
import Submission.E713.PlaneAxisCounts

/-! Quantitative selection of pencils with matched sizes, covered cells, and covered
diagonals. This is independent of any forbidden configuration other than linearity. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace E713.Pencil
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Estimates exposed to the rectangle counter and the partial Latin chart.
The three size intervals refer to *pencils*, i.e. the infinity line is already erased. -/
structure Axis.Selected (A : Axis G) (I : Finset V) (τ d : ℝ) : Prop where
  dir_mem : ∀ i ∈ I, G.Adj A.l i ∧ i ≠ A.h ∧ i ≠ A.v
  dirs : (I.card : ℝ) ≤ (1+τ)*d
  rows : (Fintype.card A.Row : ℝ) ∈ Set.Icc ((1-τ)*d) ((1+τ)*d)
  cols : (Fintype.card A.Col : ℝ) ∈ Set.Icc ((1-τ)*d) ((1+τ)*d)
  syms : ∀ i ∈ I, (Fintype.card (pencil G i A.l) : ℝ) ∈ Set.Icc ((1-τ)*d) ((1+τ)*d)
  holes : (A.holeCells : ℝ) ≤ τ * Fintype.card V
  diags : (A.badD I : ℝ) ≤ τ * (Fintype.card V : ℝ)^2

namespace PlaneAxisDetail
variable [DecidableRel G.Adj]

private theorem holes_le_score (d : ℝ) : (totalHoles G : ℝ) ≤ ∑ x, score G d x := by
  rw [totalHoles, Nat.cast_sum]
  exact sum_le_sum fun x _ => le_add_of_nonneg_left (sq_nonneg ((G.degree x : ℝ)-d))

/-- Convert the local selection into chart estimates. Using `⌊2d⌋` as the integer
degree cap keeps every real estimate valid without a rounding factor. -/
theorem selected_of_local (A : Axis G) (I : Finset V) {e d : ℝ} (hG : Linear G)
    (he : 0 < e) (he' : e ≤ 1/10) (hd : 0 < d) (hbig : 1 ≤ e*d)
    (hdn : d^2 = Fintype.card V) (hcap : ∀ x, (G.degree x : ℝ) ≤ 2*d)
    (hscore : ∑ x, score G d x ≤ e^4*d^4) (L : Local A I e d) :
    A.Selected I (100*e) d := by
  have hd₂ := sq_nonneg d
  have hed : 0 ≤ e*d := mul_nonneg he.le hd.le
  have he₂ : e^2 ≤ e := by nlinarith only [mul_nonneg he.le (show 0 ≤ 1-e by linarith only [he'])]
  have he₄ : e^4 ≤ e := by nlinarith only [pow_le_pow_left₀ (sq_nonneg e) he₂ 2, he₂]
  have hde : d ≤ e*d^2 := by nlinarith only [mul_le_mul_of_nonneg_right hbig hd.le]
  have hen : 0 ≤ e*d^2 := mul_nonneg he.le hd₂
  have hp {i : V} (hi : G.Adj A.l i) (T : Typical G e d i) :
      (Fintype.card (pencil G i A.l) : ℝ) ∈ Set.Icc ((1-2*e)*d) ((1+e)*d) := by
    have heq : (Fintype.card (pencil G i A.l) : ℝ) + 1 = G.degree i := by exact_mod_cast card_pencil_add_one hi
    exact ⟨by linarith only [heq, T.deg.1,hbig], by linarith only [heq, T.deg.2]⟩
  have widen {x : ℝ} (hx : x ∈ Set.Icc ((1-2*e)*d) ((1+e)*d)) :
      x ∈ Set.Icc ((1-100*e)*d) ((1+100*e)*d) :=
    ⟨by linarith only [hx.1,hed], by linarith only [hx.2,hed]⟩
  have hr := hp A.lh L.horiz
  have hc := hp A.lv L.vert
  have hi : I ⊆ G.neighborFinset A.l := fun x hx => (G.mem_neighborFinset _ _).mpr (L.dir_mem x hx).1
  have hid : (I.card : ℝ) ≤ G.degree A.l := by exact_mod_cast card_le_card hi
  refine ⟨L.dir_mem, by linarith only [hid,L.line.deg.2,hed], widen hr, widen hc,
    fun i hi => widen (hp (L.dir_mem i hi).1 (L.dir i hi)), ?_, ?_⟩
  · have h₀ : (A.holeCells : ℝ) + Fintype.card V ≤
        (Fintype.card A.Row : ℝ) * Fintype.card A.Col + G.degree A.l + holes G A.h + holes G A.v := by
      exact_mod_cast holeCells_bound A hG
    have hrc : (Fintype.card A.Row : ℝ) * Fintype.card A.Col ≤ ((1+e)*d)*((1+e)*d) :=
      mul_le_mul hr.2 hc.2 (Nat.cast_nonneg _) (by positivity)
    rw [← hdn] at h₀ ⊢
    nlinarith only [h₀,hrc,mul_le_mul_of_nonneg_right he₂ hd₂, L.horiz.holes_le, L.vert.holes_le,
      hcap A.l,hde,hen]
  · let D := ⌊2*d⌋₊
    have hD (x : V) : G.degree x ≤ D := Nat.le_floor (hcap x)
    have hD' : (D : ℝ) ≤ 2*d := Nat.floor_le (by positivity)
    let k := ((G.neighborFinset A.l) \ I).card
    have hk : (k : ℝ) ≤ e*d+2 := L.omitted
    have hk' : (k : ℝ)*D ≤ 6*e*d^2 := calc
      _ ≤ (3*e*d)*(2*d) := mul_le_mul (by linarith only [hbig,hk]) hD' (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
    have hE : (G.degree A.l : ℝ) + holes G A.l + k*D ≤ 9*e*d^2 := by
      linarith only [hcap A.l, hde, L.line.holes_le, hk']
    have hD₂ : (D : ℝ)^2 ≤ 4*d^2 := by nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg D) hD' 2]
    have H := mul_le_mul hE hD₂ (sq_nonneg _) (by positivity)
    have h₀ : (A.badD I : ℝ) ≤ (totalHoles G : ℝ) + ((G.degree A.l : ℝ) + holes G A.l + k*D)*(D : ℝ)^2 := by
      exact_mod_cast badD_bound A I D hD
    rw [← hdn]
    nlinarith only [h₀, H, (holes_le_score d).trans hscore, mul_le_mul_of_nonneg_right he₄ (pow_nonneg hd.le 4),
      mul_nonneg he.le (pow_nonneg hd.le 4)]

/-- A raw score budget at tolerance `η`: the upper bound on the degree sum
absorbs the diagonal error, and the lower bound controls the missing mass. -/
theorem score_budget_small {η d : ℝ} (hG : Linear G) (hd : 0 < d) (hdn : d^2 = Fintype.card V)
    (hbig : 4 ≤ η*d) (hlo : (1-η/4)*d^3 ≤ ((∑ x, G.degree x : ℕ) : ℝ))
    (hhi : ((∑ x, G.degree x : ℕ) : ℝ) ≤ 2*d^3) : ∑ x, score G d x ≤ η*d^4 := by
  nlinarith only [score_budget G hG d hdn, hhi, mul_le_mul_of_nonneg_right hlo hd.le,
    mul_le_mul_of_nonneg_right hbig (pow_nonneg hd.le 3)]

end PlaneAxisDetail
end
end E713.Pencil
