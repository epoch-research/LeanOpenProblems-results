import Submission.E713.PartialLatinPencils
import Submission.E713.PartialLatinLimits

/-! A geometry-facing chart needs only many good ordered rectangles, *in aggregate*.
The direction, row, column, and direction-dependent symbol types are arbitrary; the
hypotheses contain no already-selected chart with a high triple pass count. -/
open Finset Filter
open scoped BigOperators Classical Topology
namespace E713.Latin
noncomputable section
open RowRounding
universe u

/-- Approximate pencil chart supplied by the incidence analysis. `good` consists of
ordered `(r,s,c,c')` rectangles with both diagonals carrying the same direction. Inclusion
of repeated rows/columns in `good` is neither required nor prohibited. Only an *upper*
bound on the number of eligible directions is required. -/
structure PLPencilChart (ε d : ℝ) where
  I : Type u
  R : Type u
  C : Type u
  S : I → Type u
  [finiteI : Fintype I]
  [finiteR : Fintype R]
  [finiteC : Fintype C]
  [finiteS : ∀ i, Fintype (S i)]
  L : (i : I) → R → C → Option (S i)
  latin : ∀ i, PLatin (L i)
  positive : 0 < d
  dirs : sz I ≤ (1+ε)*d
  rows : sz R ∈ Set.Icc ((1-ε)*d) ((1+ε)*d)
  cols : sz C ∈ Set.Icc ((1-ε)*d) ((1+ε)*d)
  syms : ∀ i, sz (S i) ∈ Set.Icc ((1-ε)*d) ((1+ε)*d)
  good : Finset (R × R × C × C)
  good_dir : ∀ a ∈ good, ∃ i, PLRect (L i) a.1 a.2.1 a.2.2.1 a.2.2.2
  many : (1-ε)*d^4 ≤ (good.card : ℝ)

/-- A positive fraction window at the scale `d` follows directly from a sufficiently
accurate ordered-rectangle chart. In particular, neither uniform occupancy nor control
of holes in a preselected third pencil is an extra geometric requirement. -/
theorem partialLatinChartRoundScale (α : ℝ) (hα : α ∈ Set.Ioo 0 (1/10)) :
    ∃ ε : ℝ, ε ∈ Set.Ioo 0 (1/10) ∧ ∀ {d : ℝ}, PLPencilChart.{u} ε d →
      ∃ k : ℕ, (1-α)*d ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ (1+α)*d := by
  obtain ⟨γ,hγ,H⟩ := partialLatinRoundScale α hα
  let ε := γ/100
  have he : 0 < ε := div_pos hγ.1 (by norm_num)
  have hle : ε ≤ γ := by dsimp only [ε]; linarith only [hγ.1]
  have he' := hle.trans_lt hγ.2
  have heq : 100*ε = γ := by dsimp only [ε]; ring
  have hsquare : ε^2 ≤ ε := by nlinarith only [mul_nonneg he.le (by linarith only [he'] : 0 ≤ 1-ε)]
  have hpow : (1+ε)^4 ≤ 1+15*ε := by
    have h1 : (1+ε)^2 ≤ 1+3*ε := by nlinarith only [hsquare]
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h1 2, hsquare]
  have hγ' : 0 < 1-γ := by linarith only [hγ.2]
  have hshrink : (1-γ)*(1+ε)^4 ≤ 1-ε := by
    nlinarith only [mul_le_mul_of_nonneg_left hpow hγ'.le, mul_nonneg hγ.1.le he.le, heq, he]
  refine ⟨ε,⟨he,he'⟩,?_⟩
  intro d P
  let := P.finiteR
  let := P.finiteC
  let := P.finiteI
  let := P.finiteS
  have hd := P.positive
  have hne : 0 < (1-ε)*d := mul_pos (by linarith only [he']) hd
  have hcount : 0 < (P.good.card : ℝ) :=
    (mul_pos (by linarith only [he'] : 0 < 1-ε) (pow_pos hd 4)).trans_le P.many
  obtain ⟨a,ha⟩ := card_pos.mp (by exact_mod_cast hcount : 0 < P.good.card)
  obtain ⟨i0,_⟩ := P.good_dir a ha
  let : Nonempty P.I := ⟨i0⟩
  let : Nonempty P.R := Fintype.card_pos_iff.mp (by exact_mod_cast hne.trans_le P.rows.1)
  let : Nonempty P.C := Fintype.card_pos_iff.mp (by exact_mod_cast hne.trans_le P.cols.1)
  let b := (1+ε)*d
  have hb : 0 ≤ b := mul_nonneg (by linarith only [he]) hd.le
  have h₁ := mul_le_mul P.dirs (pow_le_pow_left₀ (sz_pos P.R).le P.rows.2 2) (sq_nonneg _) hb
  have h₂ := mul_le_mul h₁ P.cols.2 (sz_pos P.C).le (mul_nonneg hb (sq_nonneg _))
  have hq : sz P.I * ((1-γ)*sz P.R^2*sz P.C) ≤ (P.good.card : ℝ) := calc
    _ = (1-γ) * (sz P.I * sz P.R^2 * sz P.C) := by ring
    _ ≤ (1-γ)*(b*b^2*b) := mul_le_mul_of_nonneg_left h₂ hγ'.le
    _ = ((1-γ)*(1+ε)^4)*d^4 := by dsimp only [b]; ring
    _ ≤ (1-ε)*d^4 := mul_le_mul_of_nonneg_right hshrink (pow_nonneg hd.le 4)
    _ ≤ _ := P.many
  obtain ⟨i,hi⟩ := exists_pencil_pass_threshold P.L P.latin P.good P.good_dir hq
  let : Nonempty (P.S i) := Fintype.card_pos_iff.mp (by exact_mod_cast hne.trans_le (P.syms i).1)
  have widen {x : ℝ} (hx : x ∈ Set.Icc ((1-ε)*d) ((1+ε)*d)) :
      x ∈ Set.Icc ((1-γ)*d) ((1+γ)*d) :=
    ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hle 1) hd.le).trans hx.1,
      hx.2.trans (mul_le_mul_of_nonneg_right (add_le_add_right hle 1) hd.le)⟩
  exact H P.R P.C (P.S i) (P.L i) d hd (P.latin i) (widen P.rows) (widen P.cols)
    (widen (P.syms i)) hi

/-- The charts can vary with both the index and the requested tolerance. -/
theorem partialLatinChartTendsto {ι : Type*} {p : Filter ι} (d : ι → ℝ)
    (hchart : ∀ ε : ℝ, ε ∈ Set.Ioo 0 (1/10) →
      ∀ᶠ i in p, Nonempty (PLPencilChart.{u} ε (d i))) :
    Tendsto (fun i => d i / (2:ℝ)^(binaryExponent (d i))) p (𝓝 1) := by
  apply tendsto_div_binary_of_windows
  intro α hα
  obtain ⟨ε,hε,h⟩ := partialLatinChartRoundScale α hα
  filter_upwards [hchart ε hε] with i hi
  obtain ⟨P⟩ := hi
  exact ⟨P.positive, h P⟩

/-- Support-order interface for near-planes: arbitrarily accurate charts on the
square-root scale imply that the vertex counts are asymptotic to powers of four. -/
theorem partialLatinChartSupportOrder {ι : Type*} {p : Filter ι} (m : ι → ℕ)
    (hchart : ∀ ε : ℝ, ε ∈ Set.Ioo 0 (1/10) →
      ∀ᶠ i in p, Nonempty (PLPencilChart.{u} ε (Real.sqrt (m i)))) :
    ∃ k : ι → ℕ, Tendsto (fun i => (m i : ℝ) / (4:ℝ)^(k i)) p (𝓝 1) := by
  let k (i : ι) := binaryExponent (Real.sqrt (m i))
  exact ⟨k, tendsto_div_four_of_sqrt m k (partialLatinChartTendsto _ hchart)⟩

end
end E713.Latin
