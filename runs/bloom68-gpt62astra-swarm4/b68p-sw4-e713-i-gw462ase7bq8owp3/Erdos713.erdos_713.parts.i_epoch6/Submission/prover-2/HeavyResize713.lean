import Submission.HeavyResizeDensity713
import Submission.HeavyResizeTransport713

/-! # Exact-order exit wrapper

Take `q ≥ 2` and `0 ≤ δ ≤ min 1 (ε/6)`. The lower bound on the number of
labels is unnecessary: padding with isolates has zero cost. -/
namespace HeavyTag713
open SimpleGraph Route713 Rounding Resize
open scoped Classical

private theorem choose_dilution {m t : ℕ} (ht : 2 ≤ t) (htm : t ≤ m) {δ : ℝ}
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (hm : (m:ℝ) ≤ (1+δ)*t) :
    (m.choose 2:ℝ) ≤ (1+5*δ)*(t.choose 2:ℝ) := by
  have t2 : (2:ℝ) ≤ t := by exact_mod_cast ht
  have tm : (t:ℝ) ≤ m := by exact_mod_cast htm
  have sec : (m:ℝ)-1 ≤ (1+2*δ)*((t:ℝ)-1) := by
    linarith only [hm,mul_nonneg d0 (sub_nonneg.mpr t2)]
  have prod := mul_le_mul hm sec (by linarith only [t2,tm] : 0 ≤ (m:ℝ)-1) (by positivity)
  have coef : (1+δ)*(1+2*δ) ≤ 1+5*δ := by nlinarith only [mul_nonneg d0 (sub_nonneg.mpr d1)]
  simp only [Nat.cast_choose_two]
  linarith only [prod,mul_le_mul_of_nonneg_right coef
    (mul_nonneg (Nat.cast_nonneg t) (show 0 ≤ (t:ℝ)-1 by linarith only [t2]))]

/-- Quantitative finite resizing. `T₁` does not increase at all, and the
loss from both the input edge defect and the resizing is at most `6δ`. -/
theorem resize_free_core {C : Type*} [Fintype C] (R : SimpleGraph C) {q : ℕ} {δ : ℝ}
    (hq : 2 ≤ q) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (hf : NonFano.B.Free R)
    (hm : (Fintype.card C:ℝ) ≤ (1+δ)*(q:ℝ)^2)
    (he : (1-δ)*(q:ℝ)^3 ≤ 2*(R.edgeFinset.card:ℝ)) :
    ∃ J : SimpleGraph (Fin (q^2)), NonFano.B.Free J ∧
      (1-6*δ)*(q:ℝ)^3 ≤ 2*(J.edgeFinset.card:ℝ) ∧ offExcess J ≤ offExcess R := by
  let t := q^2
  let m := Fintype.card C
  have ht : 2 ≤ t := (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left hq 2)
  by_cases pad : m ≤ t
  · obtain ⟨J,f,ej,ex⟩ := exists_padding R pad hf
    refine ⟨J,f,?_,ex.le⟩
    rw [ej]
    exact (mul_le_mul_of_nonneg_right (by linarith only [d0] : 1-6*δ ≤ 1-δ) (by positivity)).trans he
  · have tm : t ≤ m := by omega
    obtain ⟨J,⟨f⟩,den⟩ := exists_dense_subcopy ht m R rfl tm
    refine ⟨J,fun j => hf (j.trans ⟨f⟩),?_,offExcess_le_of_copy f⟩
    have tc : (0:ℝ) < t.choose 2 := by exact_mod_cast Nat.choose_pos ht
    have mc : (0:ℝ) < m.choose 2 := by exact_mod_cast Nat.choose_pos (ht.trans tm)
    have cross := (div_le_div_iff₀ mc tc).mp den
    have dil := choose_dilution ht tm d0 d1 (by simpa only [t,m,Nat.cast_pow] using hm)
    have scaled := mul_le_mul_of_nonneg_left dil (Nat.cast_nonneg J.edgeFinset.card)
    have retained : (R.edgeFinset.card:ℝ) ≤ (1+5*δ)*J.edgeFinset.card :=
      (mul_le_mul_iff_of_pos_right tc).mp (by linarith only [cross,scaled])
    have coeff : (1+5*δ)*(1-6*δ) ≤ 1-δ := by nlinarith only [sq_nonneg δ]
    apply (mul_le_mul_iff_of_pos_left (show 0 < 1+5*δ by linarith only [d0])).mp
    linarith only [mul_le_mul_of_nonneg_right coeff (show 0 ≤ (q:ℝ)^3 by positivity),he,retained]

/-- A sufficient tolerance for exact-order relocation. -/
noncomputable def resizeTolerance (ε : ℝ) : ℝ := min 1 (ε/6)

theorem resizeTolerance_pos {ε : ℝ} (hε : 0 < ε) : 0 < resizeTolerance ε :=
  lt_min zero_lt_one (div_pos hε (by norm_num))

/-- Exit wrapper: only the upper end of the input order interval is needed.
`offExcess` uses `HeavyTag713.cn`, both orientations, Nat truncated
subtraction, and excludes the diagonal. -/
theorem resize_free {C : Type*} [Fintype C] (R : SimpleGraph C) {q : ℕ} {δ ε : ℝ}
    (hq : 2 ≤ q) (d0 : 0 ≤ δ) (dε : δ ≤ resizeTolerance ε) (hf : NonFano.B.Free R)
    (hm : (Fintype.card C:ℝ) ≤ (1+δ)*(q:ℝ)^2)
    (he : (1-δ)*(q:ℝ)^3 ≤ 2*(R.edgeFinset.card:ℝ))
    (hx : (offExcess R:ℝ) ≤ δ*(q:ℝ)^4) :
    ∃ J : SimpleGraph (Fin (q^2)), NonFano.B.Free J ∧
      (1-ε)*(q:ℝ)^3 ≤ 2*(J.edgeFinset.card:ℝ) ∧ (offExcess J:ℝ) ≤ ε*(q:ℝ)^4 := by
  have six : δ ≤ ε/6 := dε.trans (min_le_right ..)
  obtain ⟨J,hJ,hE,hX⟩ := resize_free_core R hq d0 (dε.trans (min_le_left ..)) hf hm he
  refine ⟨J,hJ,(mul_le_mul_of_nonneg_right (by linarith only [six] : 1-ε ≤ 1-6*δ) (by positivity)).trans hE,?_⟩
  exact ((by exact_mod_cast hX : (offExcess J:ℝ) ≤ offExcess R).trans hx).trans
    (mul_le_mul_of_nonneg_right (by linarith only [six,d0] : δ ≤ ε) (by positivity))

/-- Direct adapter for the absolute order-error returned by `HeavyRounding713`. -/
theorem resize_free_of_abs {C : Type*} [Fintype C] (R : SimpleGraph C) {q : ℕ} {δ ε : ℝ}
    (hq : 2 ≤ q) (d0 : 0 ≤ δ) (dε : δ ≤ resizeTolerance ε) (hf : NonFano.B.Free R)
    (hm : |(Fintype.card C:ℝ)-(q:ℝ)^2| ≤ δ*(q:ℝ)^2)
    (he : (1-δ)*(q:ℝ)^3 ≤ 2*(R.edgeFinset.card:ℝ))
    (hx : (offExcess R:ℝ) ≤ δ*(q:ℝ)^4) :
    ∃ J : SimpleGraph (Fin (q^2)), NonFano.B.Free J ∧
      (1-ε)*(q:ℝ)^3 ≤ 2*(J.edgeFinset.card:ℝ) ∧ (offExcess J:ℝ) ≤ ε*(q:ℝ)^4 :=
  resize_free R hq d0 dε hf (by linarith only [(le_abs_self _).trans hm]) he hx

end HeavyTag713
