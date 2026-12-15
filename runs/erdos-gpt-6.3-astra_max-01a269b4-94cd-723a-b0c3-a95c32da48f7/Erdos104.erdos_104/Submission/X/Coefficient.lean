import Submission.X.Opposite
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
namespace Pole

private lemma angle_shift {a b c t u : ℝ} (ht : arcEq a b t) (hu : arcEq a c u)
    (hb : rad2 a b ≠ 0) (hc : rad2 a c ≠ 0) (h : sine a c u ≠ 0) :
    c / rad2 a c - b / rad2 a b * (sine a b t / sine a c u) = (tCos t - tCos u) / sine a c u := by
  have he {x y : ℝ} (hxy : arcEq a x y) (hx : rad2 a x ≠ 0) :
      tCos y = a/2 - x / rad2 a x * sine a x y := by
    apply mul_right_cancel₀ hx
    rw [absc hxy];field_simp
  rw [he ht hb, he hu hc]
  rw [eq_div_iff h,sub_mul,mul_assoc,div_mul_cancel₀ _ h];ring

private lemma small_tangent (ht : 0 < τ) (hs : Sane h z) (hl : l.Active) (d : Row l p) (hp : Correct z p)
    (hd : den a.s l.m = 0) (ho : s₀ d = 4) (u f : Touch l) :
    Tendsto (fun i => (t₀ p f i - t₀ p u i) / h₀ d u i) z.U (𝓝 0) := by
  have hn : s₀ d ≠ 0 := by rw [ho];norm_num
  have hw (g : Touch l) := (off_lim hp d g).div (rad_lim hp d g) hn
  have hx : Tendsto (fun i => (tCos (t₀ p f i)-tCos (t₀ p u i))/ h₀ d u i) z.U (𝓝 0) := by
    have h := (hw u).sub ((hw f).mul (ratio_one ht hs hl d hp hd ho u f))
    rw [mul_one,sub_self] at h
    refine h.congr' ?_
    filter_upwards [d.eq f,d.eq u,(rad_lim hp d f).eventually_ne hn,
      (rad_lim hp d u).eventually_ne hn,nz d hd u] with i hf hu hb hc hn
    exact angle_shift hf hu hb hc hn
  have htu : Tendsto (fun i => tCos (t₀ p u i)) z.U (𝓝 0) := by
    simpa only [zero_div] using! (tangent_zero hp u).div (cosh_one hp u) one_ne_zero
  have hsec := ((tangent_zero hp f).add (tangent_zero hp u)).div
    ((cosh_one hp f).add (cosh_one hp u)) (by norm_num)
  have ha := ((htu.mul hsec).const_sub 1).div (cosh_one hp f) one_ne_zero
  rw [zero_mul,sub_zero,div_one] at ha
  have h := hx.div ha one_ne_zero
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [ha.eventually_ne one_ne_zero] with i hi
  rw [Pi.div_apply,div_eq_iff hi,arc_slope]
  exact div_mul_eq_mul_div _ _ _ |>.symm

/-- The divided coefficient at the interpolating chord is asymptotically a
common nonzero factor, even if the unnormalized angles are infinitesimal. -/
lemma coeff_limit (ht : 0 < τ) (hs : Sane h z) (hl : l.Active) (d : Row l p) (hp : Correct z p)
    (hd : den a.s l.m = 0) (u v : Touch l) (huv : V₀ u ≠ V₀ v) (f : Touch l) :
    Tendsto (fun i => coeffD d u v f i / h₀ d u i) z.U (𝓝 1) := by
  by_cases ho : s₀ d = 4
  swap; · exact distinct_side d hp hd huv ho f
  have h := proj_diff hp d huv (small_tangent ht hs hl d hp hd ho u) f
  have htx : Tendsto (fun i => tCos (t₀ p f i)) z.U (𝓝 0) := by
    simpa only [zero_div] using! (tangent_zero hp f).div (cosh_one hp f) one_ne_zero
  have hc := (cosh_cont.tendsto _).comp (proj_zero hp huv f)
  rw [cosh_zero] at hc
  have hs' := h.mul (((htx.mul (sec_zero hp huv f)).const_sub 1).div (hc.add (cosh_one hp f)) (by norm_num))
  have ha := ((ratio_one ht hs hl d hp hd ho u f).div (cosh_one hp f) one_ne_zero).sub
    ((hs'.mul (rad_lim hp d f)).div_const 2)
  rw [div_one,zero_mul,zero_mul,zero_div,sub_zero] at ha
  refine ha.congr' ?_
  filter_upwards [d.eq f] with i hi
  change h₀ d f i / h₀ d u i / cosh (t₀ p f i) -
    (projected p u v f i - t₀ p f i) / h₀ d u i *
      ((1 - tCos (t₀ p f i) * secant (t₀ p f i) (projected p u v f i)) /
       (cosh (projected p u v f i) + cosh (t₀ p f i))) * S d f i / 2 = _
  have hb : d.A i - tCos (t₀ p f i) * S d f i / 2 = h₀ d f i / cosh (t₀ p f i) := base_d hi
  rw [div_right_comm,← hb,div_mul_eq_mul_div _ _ ((1 - _)/_),← sec_diff,coeffD]
  ring
end Pole
end Erdos104.Flex
