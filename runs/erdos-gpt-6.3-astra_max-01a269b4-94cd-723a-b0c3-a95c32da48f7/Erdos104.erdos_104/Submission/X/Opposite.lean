import Submission.X.Discrim
import Submission.X.Divided
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
namespace Pole

lemma distinct_side {u v : Touch l} (d : Row l p) (hp : Correct z p) (hd : den a.s l.m = 0)
    (huv : V₀ u ≠ V₀ v) (hs : s₀ d ≠ 4) (f : Touch l) :
    Tendsto (fun i => coeffD d u v f i / h₀ d u i) z.U (𝓝 1) := by
  -- Away from the opposite tangency both the secant coefficient and the
  -- signed angular gap are asymptotic to the horizontal center coordinate.
  have hr (f : Touch l) : Tendsto (fun i => S d f i / h₀ d f i) z.U (𝓝 (d.a₀ / (1-s₀ d/4))) := by
    have hh : 1-s₀ d/4 ≠ 0 := by intro h;apply hs;linarith
    have ha := ((rad_lim hp d f).div_const 4).const_sub 1
    refine ((sine_lim hp d f).div ha hh).congr' ?_
    filter_upwards [d.eq f,nz d hd f,ha.eventually_ne hh] with i he hn he'
    rw [Pi.div_apply,div_eq_div_iff he' hn,←pow_two];exact discrim he
  have hx (f : Touch l) : Tendsto (fun i => d.A i / h₀ d f i) z.U (𝓝 1) := by
    have ht := (tangent_zero hp f).div (cosh_one hp f) one_ne_zero
    have hh := ((cosh_one hp f).inv₀ one_ne_zero).add ((ht.mul (hr f)).div_const 2)
    rw [inv_one,zero_div,zero_mul,zero_div,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [d.eq f,nz d hd f] with i hi hn
    have hq : d.A i - tCos (t₀ p f i) * S d f i / 2 = h₀ d f i / cosh (t₀ p f i) := base_d hi
    have h : (cosh (t₀ p f i))⁻¹ = (h₀ d f i / cosh (t₀ p f i)) / h₀ d f i := by rw [div_right_comm,div_self hn,one_div]
    change (cosh (t₀ p f i))⁻¹ + tCos (t₀ p f i) * (S d f i / h₀ d f i) / 2 = _
    rw [h,← hq];ring
  have h₀' := (hx f).sub (((sec_zero hp huv f).mul (hr f)).div_const 2)
  rw [zero_mul,zero_div,sub_zero] at h₀'
  have h := (h₀'.mul (hx u)).div (hx f) one_ne_zero
  rw [one_mul,div_one] at h
  refine h.congr' ?_
  filter_upwards [(hx f).eventually_ne one_ne_zero] with i ha
  rw [Pi.div_apply,div_eq_iff ha,coeffD]
  simp only [div_eq_mul_inv];ring

lemma low (d : Row l p) (hp : Correct z p) (hs : s₀ d = 4) (u : Touch l) : -d.v₀ = 2 := by
  have hi := tendsto_nhds_unique_of_eventuallyEq
    ((d.hor.mul (tangent_zero hp u)).add (off_lim hp d u))
    (((cosh_one hp u).mul (rad_lim hp d u)).div_const 2) (d.eq u)
  linarith

private lemma rad_max {a b t : ℝ} (he : arcEq a b t) : rad2 a b ≤ 4 := by
  have h := discrim he
  by_contra! hn
  have := mul_neg_of_pos_of_neg (show 0 < rad2 a b by linarith) (show 1 - rad2 a b/4 < 0 by linarith)
  linarith [sq_nonneg (sine a b t)]

/-- Arbitrarily high contacts along a vertical limiting row prevent the
quadratic discriminant from vanishing as fast as the vertical scale. -/
lemma height (ht : 0 < τ) (hs : Sane h z) (hl : l.Active) (d : Row l p) (hp : Correct z p)
    (hd : den a.s l.m = 0) (ho : s₀ d = 4) (u : Touch l) :
    Tendsto (fun i => gapScale z i / (h₀ d u i)^2) z.U (𝓝 0) := by
  have hb : Tendsto (fun i => (h₀ d u i)^2 / gapScale z i) z.U atTop := by
    refine tendsto_atTop.mpr fun L => ?_
    obtain ⟨f,hx⟩ := touch_at ht hs hl ((V₀ u+L+1-l.b) / l.m)
    have hy : V₀ f = V₀ u+L+1 := by rw [V₀,hx,mul_div_cancel₀ _ (moving hd),sub_add_cancel]
    have ha := (rad_lim hp d u).div_const 4
    have he := ha.mul (drift d hp u f)
    rw [ho,low d hp ho u,hy] at he
    have hh : L < 4/4 * ((2+2)*(V₀ u + L + 1 - V₀ u)) ∨ L < 0 := by
      by_cases h : 0 ≤ L
      · left; linarith
      · right; linarith
    rcases hh with hh|hh
    · filter_upwards [he.eventually_const_lt hh,d.eq f,d.eq u] with i hi hf hu
      have hS : 0 ≤ S d u i := by unfold S rad2;positivity
      have h4 : S d f i ≤ 4 := rad_max hf
      have hs' : h₀ d u i ^ 2 = S d u i * (1-S d u i/4) := discrim hu
      refine hi.le.trans ?_
      rw [← mul_div_assoc,hs']
      exact div_le_div_of_nonneg_right (by nlinarith) (gapPos z i).le
    · exact Eventually.of_forall fun i => hh.le.trans (div_nonneg (sq_nonneg _) (gapPos z i).le)
  exact hb.inv_tendsto_atTop.congr fun i => inv_div _ _

lemma ratio_one (ht : 0 < τ) (hs : Sane h z) (hl : l.Active) (d : Row l p) (hp : Correct z p)
    (hd : den a.s l.m = 0) (ho : s₀ d = 4) (u f : Touch l) :
    Tendsto (fun i => h₀ d f i / h₀ d u i) z.U (𝓝 1) := by
  have hx := ((drift d hp u f).mul (height ht hs hl d hp hd ho u)).mul
    ((((rad_lim hp d f).add (rad_lim hp d u)).div_const 4).const_sub 1)
  rw [mul_zero,zero_mul] at hx
  have h := (hx.add_const 1).sqrt
  rw [zero_add, Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [d.eq u,d.eq f,nz d hd u,d.sign hd f u] with i hu hf hn hpos
  have hi : 0 < h₀ d f i / h₀ d u i := div_pos_iff.mpr (mul_pos_iff.mp hpos)
  rw [← Real.sqrt_sq hi.le,div_pow (h₀ d f i) (h₀ d u i)]
  congr 1
  have hu' : h₀ d u i ^ 2 = S d u i * (1-S d u i/4) := discrim hu
  have hf' : h₀ d f i ^ 2 = S d f i * (1-S d f i/4) := discrim hf
  have hq := gapPos z i
  rw [hf']
  apply (eq_div_iff (pow_ne_zero _ hn)).mpr
  have he {x y h e : ℝ} (hh : h ≠ 0) (he : e ≠ 0) (hy : h = y*(1-y/4)) :
      ((x-y)/e * (e/h) * (1-(x+y)/4) + 1)*h = x*(1-x/4) := by
    field_simp;linear_combination 4 * hy
  exact he (pow_ne_zero _ hn) hq.ne' hu'
end Pole
end Erdos104.Flex
