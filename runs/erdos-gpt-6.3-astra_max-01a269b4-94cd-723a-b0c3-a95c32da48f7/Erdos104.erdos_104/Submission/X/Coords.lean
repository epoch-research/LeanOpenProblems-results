import Submission.X.Base
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

lemma wall_zero {s : Filter ℕ} {x : ℕ → ℝ} (hx : Tendsto x s (𝓝 0)) : Tendsto (fun i => wall (x i)) s (𝓝 1) := by
  simpa [wall] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hx.pow 2)).sqrt

private lemma wall_data {x : ℝ} (hx : |x| < 1) : 0 < wall x ∧ wall x ^ 2 = 1 - x^2 := by
  have h : 0 < 1 - x^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr hx)
  exact ⟨Real.sqrt_pos.mpr h, Real.sq_sqrt h.le⟩

lemma coords {c b : Pt} (hi : Cu.eqOne c b) (hx : |b.1| < 1) (L : ℝ) :
    arcEq c.1 (sag b - (c.2-1)) (b.1 / wall b.1) ∧
    det ((0,L)-b) (c-b) = -sine c.1 (sag b - (c.2-1)) (b.1 / wall b.1) + (c.1-b.1)*(sag b + 1 - L) := by
  obtain ⟨hw, hw2⟩ := wall_data hx
  have hc : cosh (b.1 / wall b.1) = 1 / wall b.1 := by
    apply (sq_eq_sq₀ (coshPos _).le (by positivity)).mp
    rw [coshSq, div_pow, div_pow]
    field_simp
    linarith
  constructor
  · unfold Cu.eqOne at hi
    unfold arcEq rad2 sag
    rw [hc]
    field_simp
    linear_combination hw2 - hi
  · simp only [det, Prod.fst_sub, Prod.snd_sub, sine, sag, hc, one_div, div_inv_eq_mul]
    field_simp
    ring

lemma sag_square (b : Pt) (hx : |b.1| < 1) :
    2*b.2 - A.sq b = sag b*(2*wall b.1 - sag b) := by
  have hw := (wall_data hx).2
  unfold A.sq sag
  linear_combination -hw

end Erdos104.Flex
