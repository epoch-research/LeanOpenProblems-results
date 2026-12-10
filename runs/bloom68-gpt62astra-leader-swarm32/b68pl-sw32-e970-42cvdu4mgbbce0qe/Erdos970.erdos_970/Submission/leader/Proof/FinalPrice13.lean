import FormalConjecturesUtil
import Submission.Proof.TargetDefs

/-! # Scalar price of the rough Selberg boundary

`V` is the rough Euler volume on the full core, while `v` is the larger Euler
volume on the inner core.  The error term in the *raw square*, before division
by `G²`, is priced in units `Y*v`, not `Y/G` and not `Y*V²`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace FinalPrice13
open Filter Topology Real

/-- The main scalar step avoids an expansion of the reciprocal. Once the
quadratic error is priced in `V*G`, the unused square is `(G-t*V)^2`. -/
theorem cap {S Y t G V e : ℝ} (hY : 0≤Y) (ht : 0<t) (hG : 0<G)
    (hs : S * G^2 ≤ Y*(V*G+e)) (he : e + t*V^2 ≤ V*G) : S ≤ Y/t := by
  apply (le_div_iff₀ ht).mpr
  apply (mul_le_mul_iff_left₀ (by positivity : 0<G^2)).mp
  have hp : (V*G+e)*t ≤ G^2 := by
    nlinarith [mul_le_mul_of_nonneg_right he ht.le,sq_nonneg (G-t*V)]
  nlinarith [mul_le_mul_of_nonneg_right hs ht.le,mul_le_mul_of_nonneg_left hp hY]

/-- Quantitative unexpected-surplus consequence, for any raw outside-pair
residual `J` of either sign. -/
theorem positive_excess {Y t G V v S A δ J : ℝ} (hY : 0≤Y) (ht : 0<t) (hG : 0<G)
    (hs : S*G^2 ≤ Y*V*G + A*Y*v+J) (hx : Y/t<S)
    (he : (A+δ)*v+t*V^2 ≤ V*G) : δ*(Y*v)<J := by
  by_contra! hn
  exact hx.not_ge (cap hY ht hG (by nlinarith) he)

/-- Put the square's price over `V²`, leaving precisely logarithmic slack
inside the desired denominator. -/
theorem priced {G V v t z w b : ℝ} (hV : 0≤V) (hG : V*(z+w) ≤ G)
    (hsep : (b*v)/V^2+t ≤ z+w) (hV' : V ≠ 0) : b*v+t*V^2 ≤ V*G := by
  have hp := mul_le_mul_of_nonneg_right hsep (sq_nonneg V)
  rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hV')] at hp
  have hg := mul_le_mul_of_nonneg_left hG hV
  nlinarith

/-- Select the root parameter *once*, independently of all clock rates. -/
lemma choose_beta {c Q : ℝ} (h : 2/(log 2+1/2) < 2-Q*c) :
    ∃ β : ℝ, 0<β ∧ 4<β*(log 2+1/2) ∧ β/2+Q*c<2 := by
  have hl : 0 < log 2+1/2 := by have := log_pos (by norm_num : (1:ℝ)<2); linarith
  have hh := (div_lt_iff₀ hl).mp h
  have hp := div_pos (by norm_num : (0:ℝ)<2) hl
  refine ⟨2/(log 2+1/2) + (2-Q*c),by linarith,?_,by linarith⟩
  rw [add_mul,div_mul_cancel₀ _ hl.ne']
  linarith

/-- The natural floor of the square root costs at most `1` on the log
scale. No rate in the ambient choice of the length `Y` is required. -/
lemma log_floor_sqrt {Y : ℝ} (hY : 4 ≤ Y) : log Y/2-1 ≤ log (⌊sqrt Y⌋₊:ℝ) := by
  have hy : 0 < Y := by linarith
  have hroot : 2 ≤ sqrt Y := (le_sqrt (by norm_num) hy.le).mpr (by linarith)
  have hfloor : sqrt Y / 2 ≤ (⌊sqrt Y⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (sqrt Y)]
  have hh := log_le_log (by positivity : 0<sqrt Y/2) hfloor
  rw [log_div (sqrt_pos.mpr hy).ne' (by norm_num),log_sqrt hy.le] at hh
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- Quantitative slack from convergence of the two Euler volumes. `l` is
the target secondary clock (typically log log H); `w` is log of the
base-prime cutoff, not the cutoff itself. Crucially `δ` and `ε` are chosen
*before* any filters, scales or functions. -/
theorem normalized {c Q b : ℝ} (hc : 0<c) (hb : b+Q*c < 2) :
    ∃ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ {ι : Type*} (f : Filter ι) (l w v V : ι → ℝ),
      Tendsto l f atTop → Tendsto (fun i => w i/l i) f (𝓝 1) →
      Tendsto (fun i => v i*w i) f (𝓝 c) → Tendsto (fun i => V i*(2*w i)) f (𝓝 c) →
      ∀ᶠ i in f, 0 < l i ∧ 0 < w i ∧ 0 < v i ∧ 0 < V i ∧
        (Q*(c/2)^2+δ)*v i/(V i)^2 + b*l i + 1 < 2*(1-ε)*w i := by
  set gap := 2-b-Q*c with hgap
  have hp : 0<gap := by linarith
  set ε := gap/8 with hε
  set δ := gap*c/16 with hδ
  have hc2 : (4*(Q*(c/2)^2+δ)*c / c^2) = Q*c+gap/4 := by dsimp [δ]; field_simp; ring
  refine ⟨ε,by positivity,δ,by positivity,?_⟩
  intro ι f l w v V hl hw hv hV
  have hse := ((hv.const_mul (4*(Q*(c/2)^2+δ))).div (hV.pow 2) (pow_ne_zero 2 hc.ne'))
  let rate := fun i => 4*(Q*(c/2)^2+δ)*(v i*w i)/(V i*(2*w i))^2
  change Tendsto rate f (𝓝 (4*(Q*(c/2)^2+δ)*c/c^2)) at hse
  rw [hc2] at hse
  have he := (((tendsto_const_nhds : Tendsto (fun _ : ι => 2*(1-ε)) f (𝓝 (2*(1-ε)))).sub hse).mul hw).sub (hl.const_div_atTop 1)
  have hnum : b < (2*(1-ε)-(Q*c+gap/4))*1-0 := by dsimp only [ε]; nlinarith
  have hz := he.eventually_const_lt hnum
  filter_upwards [hz,hl.eventually_gt_atTop 0,hw.eventually_const_lt (by norm_num : (0:ℝ)<1),
    hv.eventually_const_lt hc,hV.eventually_const_lt hc] with i hi hl' hw' hv' hV'
  have hwp : 0<w i := (div_pos_iff_of_pos_right hl').mp hw'
  have hvp : 0<v i := (mul_pos_iff_of_pos_right hwp).mp hv'
  have hVp : 0<V i := (mul_pos_iff_of_pos_right (by positivity : 0<2*w i)).mp hV'
  refine ⟨hl',hwp,hvp,hVp,?_⟩
  change b < (2*(1-ε) - rate i)*(w i/l i) - 1/l i at hi
  have hr : rate i * w i = (Q*(c/2)^2+δ)*v i/(V i)^2 := by dsimp [rate]; field_simp; ring
  have hloss : b*l i < 2*(1-ε)*w i - rate i*w i - 1 := by
    calc
      b*l i < ((2*(1-ε)-rate i)*(w i/l i)-1/l i)*l i := mul_lt_mul_of_pos_right hi hl'
      _ = _ := by field_simp
  linarith

/-- Local row dichotomy with a parent-supplied clock `l`.  The cutoffs and
Euler volumes can depend on the parent, the child, or both; the conclusion
is simultaneous over *all* true row lengths `Y ≥ 4` with the displayed
diagonal and raw-square bounds. In particular no real-to-natural change of
the leading term is implicit in this statement. -/
theorem row_of_gap {c Q β : ℝ} (hc : 0 < c) (hb : 0 < β) (hgap : β/2+Q*c < 2) :
    ∃ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ {ι : Type*} (f : Filter ι) (l w v V : ι → ℝ),
      Tendsto l f atTop → Tendsto (fun i => w i/l i) f (𝓝 1) →
      Tendsto (fun i => v i*w i) f (𝓝 c) → Tendsto (fun i => V i*(2*w i)) f (𝓝 c) →
      ∀ᶠ i in f, ∀ Y S G J : ℝ, 4 ≤ Y →
        V i*(log (⌊sqrt Y⌋₊:ℝ)+(1-ε)*2*w i) ≤ G →
        S*G^2 ≤ Y*V i*G + Q*(c/2)^2*Y*v i + J →
        S ≤ 2*Y/(log Y+β*l i) ∨ δ*(Y*v i)<J := by
  obtain ⟨ε, hε, δ, hδ, h⟩ := normalized hc hgap
  refine ⟨min ε (1/2),lt_min hε (by norm_num),δ,hδ,?_⟩
  intro ι f l w v V hl hw hv hV
  filter_upwards [h f l w v V hl hw hv hV] with i hi
  obtain ⟨hl',hw',_,hV',hstrict⟩ := hi
  intro Y S G J hy hG hs
  have hsave : 2*(1-ε)*w i ≤ (1-min ε (1/2))*2*w i := by
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left ε (1/2)) hw'.le]
  have hroot : 2 ≤ sqrt Y := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hlf : 0 ≤ log (⌊sqrt Y⌋₊:ℝ) :=
    log_nonneg (by linarith [Nat.lt_floor_add_one (sqrt Y)])
  have he1 : 0 < 1 - min ε (1/2) := by linarith [min_le_right ε (1/2:ℝ)]
  have hg : 0 < G := lt_of_lt_of_le (mul_pos hV' (by positivity)) hG
  let t := (log Y + β*l i)/2
  have hlog : 0 < log Y := log_pos (by linarith)
  have ht : 0 < t := by dsimp only [t]; positivity
  have hsep : (Q*(c/2)^2+δ)*v i / (V i)^2 + t ≤ log (⌊sqrt Y⌋₊:ℝ)+(1-min ε (1/2))*2*w i := by
    dsimp only [t]; linarith [log_floor_sqrt hy]
  have hprice := priced hV'.le hG hsep hV'.ne'
  have hfix : Y / t = 2*Y/(log Y+β*l i) := by dsimp only [t]; rw [div_div_eq_mul_div]; ring
  rw [←hfix]
  exact le_or_gt S (Y/t) |>.imp_right (fun hx =>
    positive_excess (by linarith : 0≤Y) ht hg hs hx hprice)

/-- Choose one root-admissible `β`, along with positive diagonal and true
rectangle slack independent of every subsequent asymptotic choice. -/
theorem prices {c Q : ℝ} (hc : 0 < c) (hroom : 2/(log 2+1/2) < 2-Q*c) :
    ∃ β > (0:ℝ), 4 < β*(log 2+1/2) ∧
      ∃ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ {ι : Type*} (f : Filter ι) (l w v V : ι → ℝ),
        Tendsto l f atTop → Tendsto (fun i => w i/l i) f (𝓝 1) →
        Tendsto (fun i => v i*w i) f (𝓝 c) → Tendsto (fun i => V i*(2*w i)) f (𝓝 c) →
        ∀ᶠ i in f, ∀ Y S G J : ℝ, 4 ≤ Y →
          V i*(log (⌊sqrt Y⌋₊:ℝ)+(1-ε)*2*w i) ≤ G →
          S*G^2 ≤ Y*V i*G + Q*(c/2)^2*Y*v i + J →
          S ≤ 2*Y/(log Y+β*l i) ∨ δ*(Y*v i)<J := by
  obtain ⟨β,hβ,hβ',h⟩ := choose_beta hroom
  exact ⟨β,hβ,hβ',row_of_gap hc hβ h⟩

end FinalPrice13
