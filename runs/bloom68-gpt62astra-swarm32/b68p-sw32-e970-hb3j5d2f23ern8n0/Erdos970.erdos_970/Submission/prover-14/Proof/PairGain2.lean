import Submission.Proof.MainGain2
import Submission.Proof.W31.PassState

/-! # Two-marker ordinary-main gain from the actual Rosser extension comparison

This interface takes the signed-path theorem `Pass31.ordinaryMain_extended_gain 4 (by norm_num)`
without any equality between the analytic normalizing constants. -/
namespace PairGain2
open Real Pass31 Filter Asymptotics
noncomputable section

def old (X : ℝ) (p q : ℕ) : State := ⟨X/((p:ℝ)*q),q,false⟩
def new (X H : ℝ) (P Q : ℕ) : State := ⟨X*H^(1/100:ℝ)/(4*((P:ℝ)*Q)),2*Q,false⟩

/-- Exactly the comparison at compact upper endpoint 4 in the signed-path API. -/
def GainLaw (m : State → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ L0 > (0:ℝ), ∀ {B₀ : ℝ} {s t : State},
    s.Good → t.Good → s.σ = false → t.σ = false → L0 ≤ s.ell → s.ell ≤ t.ell →
    s.w ≤ t.w → log t.w ≤ log s.w + B₀ → 2 ≤ s.param → t.ell / log s.w ≤ 4 →
    (c*(t.ell-s.ell)-C*(1+B₀+log s.ell))/s.ell^2 ≤ m t-m s

/-- Enlarge a prospective bound on the sum of `q`-divisible terms at the new cutoff.
This is purely scalar and uniform on the smaller marker band. -/
lemma omission_cost {L : ℝ} (hL : 10^6 ≤ L) {Y q : ℝ} (hY : Y≤L) (hq : exp (15/100*L) ≤ q) :
    (1+Y)/q ≤ 1/L^2 := by
  have pl : 0<L := by linarith
  have pq := (exp_pos _).trans_le hq
  rw [div_le_div_iff₀ pq (sq_pos_of_pos pl)]
  have e := pow_div_factorial_le_exp (15/100*L) (show 0≤15/100*L by positivity) 4
  norm_num at e hq
  have a : (1+Y)*L^2 ≤ (1+L)*L^2 := by gcongr
  apply a.trans
  calc
    _ ≤ (2*L)*L^2 := by gcongr; linarith
    _ ≤ (15/100*L)^4/24 := by
      nlinarith only [mul_le_mul_of_nonneg_right hL (pow_nonneg pl.le 3)]
    _ ≤ _ := by linarith [e.trans hq]

/-- A real-variable rearrangement that does not presume positivity of the entire
main difference: only the increasing-level contribution is rescaled by `1/l²`. -/
lemma rescale_gain {l g x y x' Y c C Δ : ℝ} (geo : MainGain2.Geometry l g x x' y Y)
    (hc : 0≤c) (hC : 0≤C) (hyp : (c*(x'-x)-C*(1+1+log x))/x^2 ≤ Δ) :
    (c/100*g-(2*c+14*C)*(1+log l))/l^2 ≤ Δ := by
  rcases geo with ⟨hl,hg,hgl,hx0,hx1,hy0,hy1,extL,extU,bu,bl⟩
  have h0 : 0<l := by linarith
  have hx : 0<x := by linarith
  have hxx : x≤x' := by linarith
  have hxl : x≤l := by linarith
  have hlog : 0≤log l := log_nonneg (by linarith)
  have hlogx : log x ≤ log l := log_le_log hx hxl
  have pos := mul_nonneg hc (sub_nonneg.mpr hxx)
  have lo : (c*g/100-2*c)/l^2 ≤ c*(x'-x)/x^2 := by
    calc
      _ ≤ c*(x'-x)/l^2 := div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left extL hc]) (sq_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left pos (sq_pos_of_pos hx) (pow_le_pow_left₀ hx.le hxl 2)
  have sqb : l^2≤7*x^2 := by
    have a := pow_le_pow_left₀ h0.le (show l≤(5/2)*x by linarith) 2
    nlinarith only [a,sq_nonneg x]
  have hi : C*(1+1+log x)/x^2 ≤ 14*C*(1+log l)/l^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hx) (sq_pos_of_pos h0)).2
    calc
      _ ≤ C * (2*(1+log l)) * l^2 := by gcongr; linarith
      _ ≤ C * (2*(1+log l)) * (7*x^2) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (c*g/100-2*c)/l^2-14*C*(1+log l)/l^2 := by
      rw [←sub_div]; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [mul_nonneg hc hlog]
    _ ≤ (c*(x'-x)-C*(1+1+log x))/x^2 := by simp only [sub_div] at lo ⊢; linarith
    _ ≤ _ := hyp

/-- Uniform actual-state theorem, including the small error from discarding `q`-divisible
terms. Dyad lower endpoints and selected markers are natural but all energies are real.
The input `m` is the ordinary signed-path main, not an independent approximation. -/
theorem pair_gain (m : State → ℝ) (hlaw : GainLaw m) :
    ∃ c>0, ∃ C>(0:ℝ), ∃ L₀>0, ∀ {X H : ℝ} {P Q p q : ℕ},
      0<X → 0<H → L₀≤log X → 200≤log H → H≤X^(1/1000:ℝ) →
      0<P → 0<Q → 2≤q → X^(39/100:ℝ)≤p → (p:ℝ)≤X^(40/100:ℝ) →
      X^(15/100:ℝ)≤q → (q:ℝ)≤X^(16/100:ℝ) →
      P≤p → p≤2*P → Q≤q → q≤2*Q →
      let s := old X p q; let t := new X H P Q
      (c*log H-C*(1+log (log X)))/(log X)^2 ≤ m t-m s-(1+t.ell)/q := by
  obtain ⟨c,hc,C,hC,L₀,hL,est⟩ := hlaw
  refine ⟨c/100,by positivity,2*c+14*C+1,by positivity,max (10^6) (3*L₀),by positivity,?_⟩
  intro X H P Q p q hX hH hxl hhl hhx hP hQ hq hpb hpu hqb hqu hbp1 hbp2 hbq1 hbq2 s t
  have pP : (0:ℝ) < P := by exact_mod_cast hP
  have pQ : (0:ℝ) < Q := by exact_mod_cast hQ
  have pp : (0:ℝ) < p := pP.trans_le (Nat.cast_le.mpr hbp1)
  have pq : (0:ℝ) < q := pQ.trans_le (Nat.cast_le.mpr hbq1)
  have hx0 := (le_max_left _ _).trans hxl
  have hx1 := (le_max_right _ _).trans hxl
  have geo0 := MainGain2.geometry_of_box hX hH pp pq pP pQ (by linarith) hhl hhx hpb hpu hqb hqu
    (Nat.cast_le.mpr hbp1) (by exact_mod_cast hbp2) (Nat.cast_le.mpr hbq1) (by exact_mod_cast hbq2)
  have geo : MainGain2.Geometry (log X) (log H) s.ell t.ell (log s.w) (log t.w) := by
    simpa [s,t,old,new,State.ell] using geo0
  have hsl : 0<s.ell := by linarith [geo.base_lo]
  have hyl : 0<log s.w := by linarith [geo.cut_lo]
  have tl : t.ell≤log X := by linarith [geo.extend_hi,geo.height_hi,geo.base_hi]
  have hst : s.ell≤t.ell := by linarith [geo.extend_lo]
  have gs : s.Good := by
    refine ⟨hq,(log_le_log_iff pq (by dsimp [s,old]; positivity)).mp ?_⟩
    change log s.w ≤ s.ell
    linarith [geo.cut_hi,geo.base_lo]
  have gt : t.Good := by
    refine ⟨by dsimp [t,new];omega,(log_le_log_iff (by dsimp [t,new]; positivity)
      (by dsimp [t,new]; positivity)).mp ?_⟩
    change log t.w ≤ t.ell
    linarith [geo.cut_hi,geo.base_lo,geo.round_hi]
  have hbound := est (B₀:=1) gs gt rfl rfl (by linarith [geo.base_lo]) hst hbq2
    (by linarith [geo.round_hi]) ((le_div_iff₀ hyl).2 (by linarith [geo.base_lo,geo.cut_hi]))
    ((div_le_iff₀ hyl).2 (by linarith [geo.cut_lo,geo.extend_hi,geo.height_hi,geo.base_hi]))
  have hraw := rescale_gain geo hc.le hC.le hbound
  have heq : exp (15/100*log X) ≤ (q:ℝ) := by
    calc
      _ = X^(15/100:ℝ) := by rw [rpow_def_of_pos hX]; congr 1; ring
      _ ≤ _ := hqb
  have omitb := omission_cost hx0 tl heq
  have hl0 : 0≤log (log X) := log_nonneg (by linarith)
  calc
    _ ≤ (c/100*log H-(2*c+14*C)*(1+log (log X)))/(log X)^2 - 1/(log X)^2 := by
      rw [←sub_div]; apply div_le_div_of_nonneg_right _ (sq_nonneg _); linarith
    _ ≤ _ := by linarith

end
end PairGain2
