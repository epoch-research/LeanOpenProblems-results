import Submission.E713.PlaneAxis
import Submission.E713.PlaneBoxCount
import Submission.E713.PlaneGrid

/-! Combine axis selection, the box count, and partial Latin order rounding. -/

open Filter Finset SimpleGraph
open scoped BigOperators Topology Classical
namespace E713.Pencil
noncomputable section

/-- At cap `2d`, the four error terms in the box bound cost respectively
`27τ d⁴`, `τ d⁴`, `4τ d⁴`, and `τ d⁴` once `1 ≤ τ d` and `d ≥ 1`. -/
private theorem manyBoxes {V : Type*} [Fintype V] {G : SimpleGraph V} (A : Axis G)
    (I : Finset V) (hG : Linear G) {d τ : ℝ} (hτ : τ ∈ Set.Ioo 0 (1/10))
    (hd : 1 ≤ d) (hbig : 1 ≤ τ*d) (hm : d^2 = Fintype.card V)
    (hcap : ∀ v, (G.degree v : ℝ) ≤ 2*d) (H : A.Selected I τ d) :
    (1-1060*τ)*d^4 ≤ (A.trueCount I : ℝ) := by
  let D := ⌊2*d⌋₊
  have hd0 : 0 ≤ d := by linarith only [hd]
  have hD : (D : ℝ) ≤ 2*d := Nat.floor_le (by positivity)
  have hc : (Fintype.card A.Row : ℝ)^2 * (Fintype.card A.Col : ℝ)^2 ≤
      (A.trueCount I : ℝ) + 32 * (((D : ℝ)+1)^3 + Fintype.card V + (A.holeCells : ℝ) *
        (D : ℝ)^2 + (A.badD I : ℝ)) := by
    exact_mod_cast trueCount_bound A hG I D (fun v => Nat.le_floor (hcap v))
  have hscale : 0 ≤ (1-τ)*d := mul_nonneg (by linarith only [hτ.2]) hd0
  have hfour : 1-4*τ ≤ (1-τ)^4 := by
    nlinarith only [mul_nonneg (sq_nonneg τ) (by nlinarith only [hτ.2, sq_nonneg τ] :
      0 ≤ τ^2-4*τ+6)]
  have hr : (1-4*τ)*d^4 ≤ (Fintype.card A.Row : ℝ)^2 * (Fintype.card A.Col : ℝ)^2 := calc
    _ ≤ (1-τ)^4 * d^4 := mul_le_mul_of_nonneg_right hfour (pow_nonneg hd0 4)
    _ = ((1-τ)*d)^2 * ((1-τ)*d)^2 := by ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hscale H.rows.1 2)
      (pow_le_pow_left₀ hscale H.cols.1 2) (sq_nonneg _) (sq_nonneg _)
  have h3 : d^3 ≤ τ*d^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hbig (pow_nonneg hd0 3)]
  have hN : (Fintype.card V : ℝ) ≤ τ*d^4 := by
    rw [← hm]; exact (show d^2 ≤ d^3 by
      nlinarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg d)]).trans h3
  have hcube : ((D : ℝ)+1)^3 ≤ 27*(τ*d^4) := calc
    _ ≤ (3*d)^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hD,hd]) 3
    _ = 27*d^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)
  have hhole : (A.holeCells : ℝ)*(D : ℝ)^2 ≤ 4*τ*d^4 := calc
    _ ≤ (τ*d^2)*(2*d)^2 := mul_le_mul (hm.symm ▸ H.holes)
      (pow_le_pow_left₀ (Nat.cast_nonneg D) hD 2) (sq_nonneg _) (mul_nonneg hτ.1.le (sq_nonneg _))
    _ = _ := by ring
  have hdiag : (A.badD I : ℝ) ≤ τ*d^4 := calc
    _ ≤ τ*(Fintype.card V : ℝ)^2 := H.diags
    _ = _ := by rw [← hm]; ring
  nlinarith only [hc, hr, hN, hcube, hhole, hdiag]

/-- The order of a capped linear near-plane with no broken ordinary layout
is asymptotic to a power of four. -/
theorem supportOrder {m : ℕ → ℕ} (U : ∀ j, SimpleGraph (Fin (m j)))
    (hm : Tendsto m atTop atTop) (hlin : ∀ j, Linear (U j))
    (hden : Tendsto (fun j => ((∑ x, (U j).degree x : ℕ) : ℝ) /
      ((m j : ℝ)*Real.sqrt (m j))) atTop (𝓝 1))
    (hcap : ∀ j x, ((U j).degree x : ℝ) ≤ 2*Real.sqrt (m j))
    (hbroken : ∀ j, IsEmpty (Broken (U j))) :
    ∃ k : ℕ → ℕ, Tendsto (fun j => (m j : ℝ)/(4 : ℝ)^(k j)) atTop (𝓝 1) := by
  apply Latin.partialLatinChartSupportOrder.{0} m
  intro ε hε
  let τ := ε/1060
  have hτ : τ ∈ Set.Ioo 0 (1/10) := by
    constructor <;> dsimp only [τ] <;> linarith only [hε.1,hε.2]
  have hτε : τ ≤ ε := by dsimp only [τ]; linarith only [hε.1]
  let d (j : ℕ) := Real.sqrt (m j)
  have hdlim : Tendsto d atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [eventually_exists_axis U hm hlin hden hcap τ hτ,
    hdlim.eventually_ge_atTop 1, hdlim.eventually_ge_atTop (1/τ)] with j hs hd hj
  obtain ⟨A,I,H⟩ := hs
  have hd0 : 0 < d j := lt_of_lt_of_le zero_lt_one hd
  have hup : (1+τ)*d j ≤ (1+ε)*d j :=
    mul_le_mul_of_nonneg_right (add_le_add_right hτε 1) hd0.le
  have widen {x : ℝ} (hx : x ∈ Set.Icc ((1-τ)*d j) ((1+τ)*d j)) :
      x ∈ Set.Icc ((1-ε)*d j) ((1+ε)*d j) :=
    ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hτε 1) hd0.le).trans hx.1, hx.2.trans hup⟩
  refine ⟨{ I := ↥I, R := A.Row, C := A.Col, S := fun i => A.Symbol i.val,
            L := fun i => A.word i.val, latin := fun i => ?_, positive := hd0,
            dirs := ?_, rows := widen H.rows, cols := widen H.cols,
            syms := fun i => widen (H.syms i.val i.property),
            good := univ.filter (A.TrueBox I), good_dir := ?_, many := ?_ }⟩
  · obtain ⟨hi,hh,hv⟩ := H.dir_mem i.val i.property
    exact word_latin A (hlin j) i.val hi hh hv
  · simpa only [Latin.RowRounding.sz, Fintype.card_coe] using H.dirs.trans hup
  · intro z hz
    obtain ⟨i,hi,hr⟩ := trueBox_rect A (hlin j) (hbroken j) I H.dir_mem z (mem_filter.mp hz).2
    exact ⟨⟨i,hi⟩,hr⟩
  · have he : 1060*τ = ε := by dsimp only [τ]; ring
    have hsq : d j ^ 2 = Fintype.card (Fin (m j)) := by
      simpa only [Fintype.card_fin] using Real.sq_sqrt (Nat.cast_nonneg (m j))
    rw [← he]
    exact manyBoxes A I (hlin j) hτ hd (by simpa only [mul_comm] using (div_le_iff₀ hτ.1).mp hj)
      hsq (hcap j) H

end
end E713.Pencil
