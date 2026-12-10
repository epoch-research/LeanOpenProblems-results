import Submission.Proof.W31.Paths

/-! The fixed-parameter lower-main extension summed over the actual positive
micro antichain. Inputs `GainAtFour` and `SlabAtFour` are literal specializations
of W31.ExtendedMain and W31.Compact, so their expensive dependency closures
need only be imported in the final caller. -/

namespace Pass31.Inner27
open Finset Real Filter

/-- Literal `ordinaryMain_extended_gain 4 (by norm_num)` from W31. -/
def GainAtFour (m : State → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ L0 > (0:ℝ), ∀ {B₀ : ℝ} {s t : State},
    s.Good → t.Good → s.σ=false → t.σ=false → L0 ≤ s.ell → s.ell ≤ t.ell →
    s.w ≤ t.w → log t.w ≤ log s.w + B₀ → 2 ≤ s.param → t.ell/log s.w ≤ 4 →
    (c*(t.ell-s.ell)-C*(1+B₀+log s.ell))/s.ell^2  ≤  m t-m s

/-- Literal `compact_F_lower 4 (by norm_num)` from W31. -/
def SlabAtFour : Prop := ∃ η>(0:ℝ), ∃ m>(0:ℝ), ∃ T:ℝ, ∀ t≥T, ∀ s:State,
  s.Good → s.param ≤ 4 → t ≤ η*s.ell → m*(s.E/s.ell^2) ≤ F t s

noncomputable def up (s : State) (L : ℝ) (k : ℕ) : State := ⟨s.E*(L^k),s.w,false⟩
noncomputable def innerTime (L : ℝ) (k : ℕ) : ℝ := 100*(k:ℝ)*log L
noncomputable def gainSum (m : State → ℝ) (s : State) (L : ℝ) (k : ℕ) : ℝ :=
  ∑ ps ∈ s.targetPaths (innerTime L k), (s.E/ps.prod)*
    (m (up (endState s ps) L k)-m (endState s ps))

/-- A single absolute onset works as a function of `x = k*log L`, rather than
losing a multiplicative factor depending on the later B. -/
private theorem log110_room {c C : ℝ} (hc : 0<c) (hC : 0<C) :
    ∀ᶠ x : ℝ in atTop, C*(1+log (110*x))  ≤  (c/2)*x := by
  have hc' : 0 < c/(4*C) := by positivity
  have H := isLittleO_log_id_atTop.def hc'
  filter_upwards [H,eventually_ge_atTop 1,eventually_ge_atTop ((4*C*(1+log 110))/c)] with x h hx hz
  have hxpos : 0<x := zero_lt_one.trans_le hx
  change ‖log x‖  ≤  c/(4*C)*‖x‖ at h
  rw [Real.norm_of_nonneg (log_nonneg hx),Real.norm_of_nonneg hxpos.le] at h
  have h₁ := (div_le_iff₀ hc).mp hz
  have h₂ := mul_le_mul_of_nonneg_left h hC.le
  have he : C*(c/(4*C)*x)=c*x/4 := by field_simp
  rw [he] at h₂
  rw [log_mul (by norm_num) hxpos.ne']
  linarith only [h₁,h₂]

theorem target_gain {m : State → ℝ} (hg : GainAtFour m) :
    ∃ γ>(0:ℝ), ∀ (k:ℕ), 1 ≤ k → ∀ᶠ L : ℝ in atTop, ∀ e : State,
      e.Good → Target (innerTime L k) e → (γ*((k:ℝ)*log L))/e.ell^2  ≤  m (up e L k) - m e := by
  obtain ⟨c,hc,C,hC,Y,hY,g⟩ := hg
  refine ⟨c/2,by positivity,?_⟩
  intro k hk
  have hk' : 0<(k:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
  have ht := tendsto_log_atTop.const_mul_atTop hk'
  filter_upwards [eventually_ge_atTop 1,ht.eventually (log110_room hc hC),
    ht.eventually (eventually_ge_atTop Y)] with L hL hroom hky
  intro e hE he
  have hepos : 0<e.E := lt_of_lt_of_le (by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) hE.1) hE.2
  have hpow := one_le_pow₀ hL (n:=k)
  have hmel := he.le_ell
  have hupper := he.ell_le
  dsimp only [innerTime] at hmel hupper
  have hx : 0 ≤ (k:ℝ)*log L := mul_nonneg hk'.le (log_nonneg hL)
  have hU : (up e L k).Good := ⟨hE.1, hE.2.trans ((le_mul_iff_one_le_right hepos).mpr hpow)⟩
  have hshape : (up e L k).ell = e.ell+(k:ℝ)*log L := by
    simp only [up, State.ell, log_mul hepos.ne' (pow_ne_zero _ (zero_lt_one.trans_le hL).ne'),log_pow]
  have hparam : 2 ≤ e.param := (le_div_iff₀ (Good.log_w_pos hE)).mpr (by linarith [he.window_hi,he.ell_pos])
  have hlast : (up e L k).ell/log e.w  ≤  4 := by
    rw [hshape,div_le_iff₀ (Good.log_w_pos hE)]
    linarith only [he.window_lo,hmel,he.ell_pos]
  have hh := g (B₀:=0) (s:=e) (t:=up e L k) hE hU he.phase rfl
    (by linarith only [hky,hmel,hx]) (hshape ▸ le_add_of_nonneg_right hx)
    le_rfl (le_add_of_nonneg_right le_rfl) hparam hlast
  rw [hshape,add_sub_cancel_left,add_zero] at hh
  have hlg := log_le_log he.ell_pos (by linarith only [hupper] : e.ell  ≤  110*((k:ℝ)*log L))
  have hpay := (mul_le_mul_of_nonneg_left (by linarith only [hlg] : 1+log e.ell ≤ 1+log (110*((k:ℝ)*log L))) hC.le).trans hroom
  exact le_trans (div_le_div_of_nonneg_right (by linarith only [hpay]) (sq_nonneg _)) hh

/-- Multiply target gains by the exact residual levels; same coefficients and
order as the extended ordinary signed subtrees. -/
theorem gainSum_of_target {m : State → ℝ} {s : State} (hs : s.Good) {L g : ℝ} {k : ℕ}
    (hgain : ∀ e, e.Good → Target (innerTime L k) e → g/e.ell^2  ≤  m (up e L k)-m e) :
    g*F (innerTime L k) s  ≤  gainSum m s L k := by
  rw [gainSum,F,mul_sum]
  refine sum_le_sum fun ps hps => ?_
  obtain ⟨hp,hT⟩ := mem_targetPaths.mp hps
  have hg := hgain _ (hp.endState_good hs) hT
  have hd : 0  ≤  (endState s ps).E := (Nat.cast_nonneg _).trans (hp.endState_good hs).2
  rw [← endState_E]
  calc g*((endState s ps).E / (endState s ps).ell^2) = (endState s ps).E * (g/(endState s ps).ell^2) := by ring
       _  ≤  _ := mul_le_mul_of_nonneg_left hg hd

/-- Fixed compact gain constants γ and η precede k,B. `200k ≤ ηB` is the
inner-slab room; all upper bounds on arity or B are separate and may be
imposed after these constants. `E ≥ L^B/2` allows a rounded physical row. -/
theorem eventually_gainSum {m : State → ℝ} (hg : GainAtFour m) (hf : SlabAtFour) :
    ∃ γ>(0:ℝ), ∃ η>(0:ℝ), ∀ (k:ℕ), 1 ≤ k → ∀ (B:ℝ), 2 ≤ B → 200*k ≤ η*B →
    ∀ᶠ L : ℝ in atTop, ∀ s : State, s.Good → s.param ≤ 4 → L^B/2 ≤ s.E →
      γ*((k:ℝ)*log L)*(s.E/s.ell^2)  ≤  gainSum m s L k := by
  obtain ⟨g,hgpos,run⟩ := target_gain hg
  obtain ⟨η,hη,a,ha,T,hF⟩ := hf
  refine ⟨g*a,mul_pos hgpos ha,?_⟩
  refine ⟨η,hη,?_⟩
  intro k hk B hB hfit
  have hK : 0<100*(k:ℝ) := by
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    linarith
  have htime : Tendsto (fun L:ℝ => innerTime L k) atTop atTop := tendsto_log_atTop.const_mul_atTop hK
  filter_upwards [eventually_ge_atTop (2:ℝ),run k hk,htime.eventually (eventually_ge_atTop T)] with L hL hgain hT
  intro s hs hcompact hM
  have hLpos : 0<L := by linarith
  have hlog : log 2  ≤  log L := Real.log_le_log (by norm_num) hL
  have hLnonneg := log_nonneg (by linarith : 1 ≤ L)
  have hlogD := log_le_log (by positivity : 0<L^B/2) hM
  rw [log_div (rpow_pos_of_pos hLpos _).ne' (by norm_num),log_rpow hLpos] at hlogD
  have hhalf : (B/2)*log L  ≤  s.ell := by
    change _  ≤  log s.E
    nlinarith [mul_nonneg (by linarith : 0 ≤ B-2) hLnonneg]
  have hsize : innerTime L k  ≤  η*s.ell := calc
    _  ≤  η*(B/2)*log L := by dsimp only [innerTime]; exact mul_le_mul_of_nonneg_right (by linarith only [hfit]) hLnonneg
    _  ≤  η*s.ell := by rw [mul_assoc]; gcongr
  have hf := hF _ hT s hs hcompact hsize
  have hpos : 0 ≤ g*((k:ℝ)*log L) := by positivity
  calc _ = (g*((k:ℝ)*log L)) * (a*(s.E/s.ell^2)) := by ring
       _  ≤  _ := mul_le_mul_of_nonneg_left hf hpos
       _  ≤  _ := gainSum_of_target hs hgain

/-- Literal `ordinary_path_support_bound` (W31.Compact). -/
def SupportBound : Prop := ∃ C>(0:ℝ), ∃ E₀≥(1:ℝ), ∀ s:State, s.Good → E₀ ≤ s.E →
  (s.paths.card:ℝ) ≤ C*s.E/s.ell^2

/-- The sign-and-size conclusion in the form used by the signed box selector:
a large absolute total at inflated level, with B chosen AFTER k and uniformity
in all subsequent integer rows and their (unbounded) signed starts. The only
row input `hR` is the replacement-budget inequality proved in W18.Charge18.
`B₀` already includes the arity room for `2*(60*k)+5` Cartesian axes. -/
theorem select_parameters {m : State → ℝ} (hg : GainAtFour m) (hf : SlabAtFour)
    (hn : SupportBound) (A : ℝ) : ∃ (k : ℕ), 1 ≤ k ∧ ∃ B₀ ≥ (2:ℝ),
    ((1.1:ℝ)*2^(120*k+5)+1)*(100*k) ≤ B₀ ∧ ∀ B ≥ B₀, ∀ᶠ L:ℝ in atTop,
    ∀ (s : State) (S Z : ℝ), s.Good → s.param ≤ 4 → L^B/2 ≤ s.E →
    S ≤ s.E*m s+A*s.E*log L/s.ell^2 →
    Z ≤ S-s.E*m s+2*s.paths.card-gainSum m s L k →
    Z ≤ -(log L)*(s.E/s.ell^2) ∧ s.E/s.ell^2 ≤ |Z| := by
  obtain ⟨C,hC,U,hU,hn⟩ := hn
  obtain ⟨γ,hγ,η,hη,run⟩ := eventually_gainSum hg hf
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 ((A+2*C+1)/γ))
  have hk' : 0 < k := Nat.cast_pos.mp ((le_max_left ..).trans_lt hk)
  have hbudget : A+2*C+1 ≤ γ*k := by
    have h := (div_le_iff₀ hγ).mp ((le_max_right ..).trans hk.le)
    linarith only [h]
  let M := ((1.1:ℝ)*2^(120*k+5)+1)*(100*k)
  let B₀ := max (max 2 (200*k/η)) M
  have hB₀ : 2 ≤ B₀ := (le_max_left ..).trans (le_max_left ..)
  refine ⟨k,hk',B₀,hB₀,le_max_right ..,?_⟩
  intro B hB
  have hfit : 200*k ≤ η*B := by
    have hle : 200*k/η ≤ B := (le_max_right ..).trans ((le_max_left ..).trans hB)
    linarith only [(div_le_iff₀ hη).mp hle]
  have hB' := hB₀.trans hB
  filter_upwards [eventually_ge_atTop (exp 1),eventually_ge_atTop (2*U),run k hk' B hB' hfit] with L hL₁ hL₂ hg
  have hL : 1 ≤ L := (one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hL₁
  have hlog : 1 ≤ log L := by simpa only [log_exp] using (log_le_log (exp_pos 1) hL₁)
  intro s S Z hs hc hME hS hZ
  have hLM : L ≤ L^B := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL (by linarith : 1≤B)
  have hU' : U ≤ s.E := by linarith
  have hcard := hn s hs hU'
  have hgain := hg s hs hc hME
  let W := s.E/s.ell^2
  have hp : 0 ≤ W := div_nonneg ((Nat.cast_nonneg _).trans hs.2) (sq_nonneg _)
  have hSc : S-s.E*m s ≤ A*(log L*W) := by
    calc S-s.E*m s ≤ A*s.E*log L/s.ell^2 := by linarith only [hS]
         _ = _ := by dsimp only [W]; ring
  have hA : (s.paths.card:ℝ) ≤ C*W := by simpa only [W,mul_div_assoc] using hcard
  have hlarge : (A+2*C+1)*(log L*W) ≤ gainSum m s L k :=
    (mul_le_mul_of_nonneg_right hbudget (mul_nonneg (by linarith) hp)).trans (by
      calc (γ*k)*(log L*W) = γ*(k*log L)*W := by ring
           _ ≤ _ := hgain)
  have hlogW := mul_le_mul_of_nonneg_right hlog hp
  have hC' : C*W ≤ C*(log L*W) := mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hlogW) hC.le
  have hzn : Z ≤ -(log L)*W := by
    linarith only [hZ,hA,hSc,hlarge,hC']
  refine ⟨hzn,?_⟩
  change W ≤ |Z|
  exact le_trans (by linarith only [hzn,hlogW] : W ≤ -Z) (neg_le_abs Z)

end Pass31.Inner27
