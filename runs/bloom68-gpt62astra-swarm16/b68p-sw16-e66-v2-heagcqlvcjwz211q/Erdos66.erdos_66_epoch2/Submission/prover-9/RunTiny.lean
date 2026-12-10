import Submission.UltraTiny
import Submission.E66WorldLaw
import Submission.RunWorld
import Submission.RunBudgets
import Submission.ScheduleNear

/-! # The ultra-small-summand endpoint for the canonical scheduled run

No numerical/activation premises remain. At dyadic time `b`, the cutoff is the floor of
`exp (f_J log(2^b)/4)`. A complement of a tiny summand is at least half the dyadic base,
so it belongs to a large era with exponentially small activation.
-/
namespace Erdos66.RunTiny
open Finset Filter MeasureTheory Real Erdos66.ScheduleNear Erdos66.RunBudgets
open scoped Topology Erdos66.Sampler
noncomputable section

variable {extra : ℕ→ℕ} (R : Scheduled extra)

/-- Strict tiny cutoff on the slab `2^b ≤ n < 2^(b+1)`. -/
def cutoff (b : ℕ) := ⌊Real.exp (F R.G (2^b)/4)⌋₊

lemma slot_budget : SlotBudget R.G (fun j ↦ (R.D j).K) := by
  refine slotBudget_of_tag_charge R.G (M:=1) (by norm_num) (t:=fun j ↦ (R.D j).t)
    (ε:=fun j ↦ eps (R.G.e j)) ?_
  filter_upwards [R.profile_charge] with j h
  refine ⟨(R.D j).ht,h,?_⟩
  rw [one_mul,R.G.e_rate_one]
  linarith only [eps_normalized (m:=R.G.e j) (n:=R.G.e j) (by omega),eps_pos (R.G.e j)]

private lemma arcsine_bound (x : ℕ) : Density.arcsine x * sqrt x ≤ 1 := by
  calc
    _ ≤ Density.arcsine x * sqrt ((x:ℝ)+1) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) (Density.arcsine_pos _).le
    _ ≤ 1 := (le_div_iff₀ (sqrt_pos.mpr (by positivity))).mp (Density.arcsine_le x)

private lemma activation_eq (v : Window.Raw) : R.world.q v =
    ScheduleNear.q R.G (fun j ↦ (R.D j).K) Density.arcsine v.era v.top := by
  unfold ScheduleNear.q NearBox.activation World.q
  congr 1
  rw [World.uncapped,World.wanted,R.world.card_palette,NearBox.rawMass,World.tileBase,Density.weight,
      R.world_scale,R.world_U,sqrt_high_div_low R.G]
  simp only [R.world_activeSlots,R.world_D,palette,highP,mul_assoc]

private lemma step_site (b : ℕ) : J R.G (2^b)=dyadicSite R.G b := by
  simp only [J,dyadicSite,pow_succ,mul_comm]

private lemma lg_base (b : ℕ) : Real.log ((2^b:ℕ):ℝ) = b*Real.log 2 := by
  simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow]

lemma cutoff_le (b : ℕ) : (cutoff R b:ℝ) ≤ exp (F R.G (2^b)/4) := Nat.floor_le (exp_nonneg _)

lemma cutoff_ge : ∀ᶠ b : ℕ in atTop, exp (F R.G (2^b)/8) ≤ (cutoff R b:ℝ) := by
  have h := (F_tendsto R.G R.geometry_budget).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ)))
  filter_upwards [h.eventually_ge_atTop (8*Real.log 2)] with b hF
  let F' := F R.G (2^b)
  change 8*log 2 ≤ F' at hF
  have hex : (2:ℝ)≤exp (F'/8) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]; apply Real.exp_le_exp.mpr; linarith
  have hround := Nat.lt_floor_add_one (exp (F'/4))
  change exp (F'/4)<(cutoff R b:ℝ)+1 at hround
  rw [show F'/4=F'/8+F'/8 by ring,Real.exp_add] at hround
  change exp (F'/8) ≤ _
  change exp (F'/8)*exp (F'/8) < (cutoff R b:ℝ)+1 at hround
  nlinarith only [hround,hex,sq_nonneg (exp (F'/8)-2)]

lemma base_half {b : ℕ} (hb : 2≤b) : 2*cutoff R b ≤ 2^b := by
  let N : ℕ := 2^b
  have h := cutoff_le R b
  have hf : F R.G N ≤ log N :=
    mul_le_of_le_one_left (log_natCast_nonneg N) (R.G.rate_le_one (by norm_num : (0:ℝ)≤1/4) _)
  have hl : 2*log 2 ≤ log N := by rw [lg_base]; gcongr; exact_mod_cast hb
  have hN : 0<(N:ℝ) := by dsimp [N]; positivity
  have hF : exp (F R.G N / 4) ≤ (N:ℝ)/2 := by
    rw [←exp_log hN, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_sub]
    apply Real.exp_le_exp.mpr; linarith only [hf,hl,(log_pos (by norm_num : (1:ℝ)<2))]
  have hmain : (2:ℝ)*cutoff R b ≤ N := by change _≤exp (F R.G N/4) at h; linarith
  exact_mod_cast hmain

private lemma one_le_kb : ∀ᶠ b : ℕ in atTop, 1 ≤ R.G.κ (J R.G (2^b)) * b := by
  filter_upwards [(far_growth_dyadic R).eventually_ge_atTop 1, eventually_ge_atTop 1] with b h hb
  let j := dyadicSite R.G b
  change 1 ≤ R.G.κ j * sqrt ((b:ℝ)/cap (R.G.e j)) at h
  have hc : 1 ≤ (cap (R.G.e j):ℝ) := by exact_mod_cast cap_pos _
  have hs : sqrt ((b:ℝ)/cap (R.G.e j)) ≤ b := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by
    refine (div_le_self (Nat.cast_nonneg b) hc).trans ?_
    have h₁:(1:ℝ)≤b := by exact_mod_cast hb
    nlinarith only [h₁, sq_nonneg ((b:ℝ)-1)]⟩
  rw [step_site]; exact h.trans (mul_le_mul_of_nonneg_left hs (R.G.rate_pos _ _).le)

private lemma near_half {b : ℕ} (hh : 1≤R.G.κ (J R.G (2^b))*b) :
    ((2^b:ℕ):ℝ)^(1-R.G.κ (J R.G (2^b))) ≤ ((2^b:ℕ):ℝ)/2 := by
  let N := 2^b
  have hp : (0:ℝ)<(N:ℕ) := by dsimp [N]; positivity
  have hlog := log_pos (by norm_num : (1:ℝ)<2)
  change (N:ℝ)^(1-R.G.κ (J R.G N)) ≤ (N:ℝ)/2
  rw [Real.rpow_def_of_pos hp, ← Real.exp_log hp, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_sub]
  apply exp_le_exp.mpr
  simp only [Real.log_exp]
  rw [lg_base b]
  nlinarith only [mul_le_mul_of_nonneg_right hh hlog.le]

private lemma big_budget {N x : ℕ} (cert : Certificate R.G (fun j ↦ (R.D j).K) N)
    (hnear : (N:ℝ)^(1-R.G.κ (J R.G N)) ≤ x) (hx : 0<x) (hx' : x≤2*N) :
    exp (F R.G N /4) ≤ (R.world.L (R.world.ctx x).era:ℝ) ∧
      R.world.q (R.world.ctx x) ≤ exp (-3*F R.G N/8) := by
  let v := R.world.ctx x
  have hv := R.world.layout.ctx_valid hx
  change R.world.layout.valid v at hv
  have he : v.era=R.G.site x := R.world_ctx_era x
  have hup : v.top * R.world.U v.era ≤ x := Nat.div_mul_le_self ..
  have ht : 0<v.top := by by_contra! hh; have := hv.2.1; rw [Nat.eq_zero_of_le_zero hh,zero_mul] at this; exact (R.world.radix.width_pos 0 v.era).not_ge this
  have hframe : FrameIn R.G N v.era v.low v.top := by
    apply frameIn_of_mem R.G (x:=x)
    · rw [he]; exact R.G.site_spec hx
    · rw [he]; exact R.G.site_lt_next x
    · exact hx'
    · exact hnear
    · rw [show lowP R.G v.era = R.world.L v.era from (R.world_L _).symm]; exact hv.1
    · rw [show highP R.G v.era = R.world.U v.era from (R.world_U _).symm]; exact hup
  have hF := cert.large
  have hlow := (abs_le.mp (cert.low v.era hframe.eligible)).1
  have hact := (cert.activation R.G arcsine_bound hframe ht)
  constructor
  · rw [R.world_L]; apply (Real.le_log_iff_exp_le (by exact_mod_cast Schedule.period_pos (fun k ↦ (R.G.prime k).two_le) _)).mp
    change F R.G N/4 ≤ R.G.L (R.G.lo v.era); linarith
  · change R.world.q v ≤ _
    rw [activation_eq R v]
    exact hact.1.trans_le (hact.2.trans (exp_le_exp.mpr (by linarith)))

private lemma uniform : ∀ᶠ b in atTop, ∀n, 2^b≤n → n<2^(b+1) →
    Tiny.Fits R.world.layout n (cutoff R b) ∧ ∀a<cutoff R b,
      (cutoff R b:ℝ) * R.world.q (R.world.ctx (n-a)) ≤ exp (-(log 2/8 * R.G.κ (dyadicSite R.G b))*b) := by
  filter_upwards [one_le_kb R,dyadic_master R.G (by norm_num) R.geometry_budget (slot_budget R),eventually_ge_atTop 2]
    with b hbκ hcert hb n hn hn'
  let N : ℕ := 2^b
  have hN : 0<N := by dsimp [N]; positivity
  have htop : n < 2*N := by simpa only [N,pow_succ,mul_comm] using hn'
  have hX := base_half R hb
  have hcut := cutoff_le R b
  have aux (a : ℕ) (ha : a<cutoff R b) := by
    have hy : 0<n-a := by dsimp only [N] at hN; omega
    have hn2 : N≤2*(n-a) := by dsimp only [N]; omega
    exact big_budget R hcert ((near_half R hbκ).trans (by exact_mod_cast (show (N:ℝ)/2≤((n-a:ℕ):ℝ) by
      have he : (N:ℝ)≤2*((n-a:ℕ):ℝ) := by exact_mod_cast hn2
      linarith))) hy ((Nat.sub_le ..).trans htop.le)
  refine ⟨⟨by omega,fun a ha ↦ by exact_mod_cast hcut.trans (aux a ha).1⟩,?_⟩
  intro a ha
  have hB := Tiny.budget_of_exp hcut (aux a ha).2
  apply hB.trans (Real.exp_le_exp.mpr ?_)
  change -(R.G.f (J R.G N)*log N)/8 ≤ _
  rw [lg_base b,step_site]
  have hκf := R.G.rate_antitone_exp (by norm_num : (1/4:ℝ)≤3/4) (dyadicSite R.G b)
  have hob := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκf (log_pos (by norm_num : (1:ℝ)<2)).le) (Nat.cast_nonneg b)
  linarith only [hob]

/-- Tiny contribution for the actual set of one canonical run, with no probabilistic or
numerical hypotheses and on a single full-measure event for every error tolerance. -/
theorem ae_small : ∀ᵐ ω ∂ R.world.μ, ∀ ε:ℝ, 0<ε → ∀ᶠ b : ℕ in atTop,
    ∀ n, 2^b ≤n → n<2^(b+1) → ((Tiny.pairs (R.world.A ω) n (cutoff R b)).card:ℝ) ≤ ε*b := by
  apply Tiny.ae_small R.world R.world.coordLaw (δ:=fun b ↦ log 2/8 * R.G.κ (dyadicSite R.G b))
    (fun v ↦ (R.world.coordLaw_isSome v).le)
  · exact (uniform R).mono (fun b hb n hn hn' ↦ (hb n hn hn').1)
  · exact (uniform R).mono (fun b hb n hn hn' ↦ (hb n hn hn').2)
  · exact dyadic_rate_unit R.G (by positivity)
  · have hh : ∀ᶠ b : ℕ in atTop, 0<2 ∧ 2≤cap (R.G.e (dyadicSite R.G b)) := .of_forall (fun b ↦ ⟨by decide,
        by exact (by decide : 2=2^1).le.trans (Nat.pow_le_pow_right (by decide) (width_pos _))⟩)
    simpa using far_growth_dyadic_of_le R (W:=fun _ ↦ 2) (show 0<log 2/8 by positivity) hh

end
end Erdos66.RunTiny
