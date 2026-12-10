import Submission.Proof.Affine128Dist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Conventional two-sided Siegel--Walfisz at individual endpoints
No affine counts are included in this analytic premise. We use the
`π(x;q,a)` version (not a `ψ` estimate with missing partial summation).
-/
namespace Erdos970.Research.Affine128
open Finset Real Filter MeasureTheory
open scoped Interval Classical
noncomputable section

def Li (x : ℝ) := ∫ t in (2:ℝ)..x, (log t)⁻¹

def piClass (x : ℝ) (q : ℕ) (a : ZMod q) := ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => (p:ZMod q)=a)).card

def SiegelWalfisz : Prop := ∀ T R : ℕ, ∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 0<q → (q:ℝ) ≤ (log x)^T →
  ∀ a : ZMod q, IsUnit a → |(piClass x q a:ℝ)-Li x/q.totient| ≤ K*x/(log x)^R

private theorem li_increment {l u : ℝ} (lp : 2≤l) (le : l≤u) : 0≤Li u-Li l ∧ Li u-Li l ≤ (u-l)/log l := by
  let g := fun t : ℝ => (log t)⁻¹
  have cont {a b : ℝ} (a2 : 2≤a) (ab : a≤b) : ContinuousOn g (Set.uIcc a b) := by
    rw [Set.uIcc_of_le ab]; exact (continuousOn_log.mono (fun x hx => by have := hx.1; simp; linarith)).inv₀ fun x hx => (log_pos (by linarith only [a2,hx.1])).ne'
  have add := intervalIntegral.integral_add_adjacent_intervals ((cont le_rfl lp).intervalIntegrable (μ:=volume)) ((cont lp le).intervalIntegrable (μ:=volume))
  have inc : Li u-Li l=∫ t in l..u,g t := by unfold Li; dsimp only [g] at add ⊢; linarith only [add]
  rw [inc]; constructor
  · exact intervalIntegral.integral_nonneg le fun x hx => inv_nonneg.mpr (log_nonneg (by linarith only [lp,hx.1]))
  · calc
      _ ≤ ∫ _t in l..u, (log l)⁻¹ := intervalIntegral.integral_mono_on le ((cont lp le).intervalIntegrable) intervalIntegrable_const fun x hx => inv_anti₀ (log_pos (by linarith)) (log_le_log (by linarith) hx.1)
      _ = _ := by simp [div_eq_mul_inv]

private theorem endpoint_count {l u : ℝ} (le : l≤u) (q : ℕ) (a : ZMod q) :
    |(classCount l u q a:ℝ)-((piClass u q a:ℝ)-piClass l q a)| ≤ 1 := by
  let F (x : ℝ) := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => (p:ZMod q)=a)
  let P := (primes l u).filter (fun p : ℕ => (p:ZMod q)=a)
  have sub : F l⊆F u := filter_subset_filter _ (Nat.primesLE_mono (Nat.floor_mono le))
  have hsubset : F u \ F l⊆P := by
    intro p hp; obtain ⟨hu,nl⟩ := mem_sdiff.mp hp; obtain ⟨pu,eq⟩ := mem_filter.mp hu
    have lo : l≤(p:ℝ) := le_of_not_gt (fun h => nl (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor h.le,Nat.prime_of_mem_primesLE pu⟩,eq⟩))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨pu,lo⟩,eq⟩
  have ex : P\(F u\F l)⊆{⌊l⌋₊} := by
    intro p hp; obtain ⟨h,n⟩ := mem_sdiff.mp hp; obtain ⟨⟨hu,lo⟩,eq⟩ := mem_filter.mp h |>.imp_left mem_filter.mp
    have fl : p∈F l := by_contra fun no => n (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu,eq⟩,no⟩)
    exact mem_singleton.mpr (le_antisymm (Nat.le_of_mem_primesLE (mem_filter.mp fl).1) ((Nat.floor_mono lo).trans_eq (Nat.floor_natCast _)))
  have p1 := card_le_card ex; rw [card_sdiff_of_subset hsubset,card_singleton] at p1
  have p2 := card_le_card hsubset; rw [card_sdiff_of_subset sub] at p1 p2
  have s1 : P.card + (F l).card ≤ (F u).card+1 := by have := card_le_card sub; omega
  have s2 : (F u).card ≤ P.card+(F l).card := by have := card_le_card sub; omega
  have r1 : (P.card:ℝ)+(F l).card≤(F u).card+1 := by exact_mod_cast s1
  have r2 : ((F u).card:ℝ)≤P.card+(F l).card := by exact_mod_cast s2
  change |(P.card:ℝ)-((F u).card-(F l).card)|≤1; rw [abs_le]; constructor <;> linarith

/-- Differencing at the endpoints pays the possible closed left endpoint once.
Both moduli and precision in the standard x-scale are fixed independently of the interval. -/
theorem sw_of_endpoints (sw : SiegelWalfisz) : SW := by
  intro T D; obtain ⟨K,kp,dist⟩ := sw (T+1) (D+1)
  obtain ⟨x₀,th⟩ := eventually_atTop.mp dist
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop (by norm_num : 0<(1/5:ℝ))).eventually_ge_atTop (max x₀ 2),
    tendsto_log_atTop.eventually_ge_atTop (max (5^(T+1):ℝ) (8*K*5^(D+1))),
    (isLittleO_log_rpow_rpow_atTop D (by norm_num : 0<(1/5:ℝ))).bound (by norm_num : (0:ℝ)<1/2)] with N big x0 LL gap
  let L := log N; have np := zero_lt_one.trans big; have lp := log_pos big
  intro l u low le _; have l2 : 2≤l := ((le_max_right ..).trans x0).trans low
  obtain ⟨pos,ub⟩ := li_increment l2 le
  refine ⟨Li u-Li l,pos,ub,?_⟩; intro q qp qc a au
  have localbound (x : ℝ) (lx : l≤x) (xu : x≤u) : |(piClass x q a:ℝ)-Li x/q.totient| ≤ u/(4*L^D) := by
    have t := low.trans lx; have loglo := log_le_log (rpow_pos_of_pos np _) t
    rw [log_rpow np] at loglo
    have fit : L^T≤(log x)^(T+1) := calc
      _ ≤ (L/5)^(T+1) := by rw [div_pow,pow_succ L,le_div_iff₀ (by positivity)]; nlinarith only [mul_le_mul_of_nonneg_left ((le_max_left ..).trans LL) (pow_nonneg lp.le T)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [loglo]) _
    have estimate := th x (((le_max_left ..).trans x0).trans t) q qp (qc.trans fit) a au
    have logpos := log_pos (by linarith only [l2,lx] : 1<x)
    apply estimate.trans; apply (div_le_div_iff₀ (pow_pos logpos _) (by positivity)).mpr
    have pl := pow_le_pow_left₀ (show 0≤L/5 by positivity) (by linarith only [loglo] : L/5≤log x) (D+1)
    rw [div_pow,pow_succ L,div_le_iff₀ (by positivity)] at pl
    have hK : 4*K*5^(D+1) ≤ L := by linarith only [(le_max_right ..).trans LL,kp,pow_pos (by norm_num : (0:ℝ)<5) (D+1),mul_pos kp (pow_pos (by norm_num : (0:ℝ)<5) (D+1))]
    have hk := (mul_le_mul_of_nonneg_left hK (pow_nonneg lp.le D)).trans pl
    have p5 : 0<(5:ℝ)^(D+1) := by positivity
    have main : 4*K*L^D ≤ (log x)^(D+1) := by apply (le_of_mul_le_mul_right (a:=(5:ℝ)^(D+1)) _ p5); linarith only [hk]
    exact (mul_le_mul xu main (by positivity) (by linarith only [l2,le])).trans_eq' (by ring)
  have aupp := localbound u le le_rfl; have alow := localbound l le_rfl le; have cnt := endpoint_count le q a
  have rounding : 2*L^D ≤ u := by
    simp only [rpow_natCast,norm_of_nonneg (pow_nonneg lp.le _),norm_of_nonneg (rpow_nonneg np.le _)] at gap
    linarith only [gap,low,le]
  have one : 1 ≤ u/(2*L^D) := (le_div_iff₀ (by positivity)).mpr (by linarith only [rounding])
  change |(classCount l u q a:ℝ)-_| ≤ u/L^D
  have a4 : u/(4*L^D)=(u/L^D)/4 := by ring
  have a2 : u/(2*L^D)=(u/L^D)/2 := by ring
  rw [a4] at aupp alow; rw [a2] at one
  rw [abs_le] at aupp alow cnt ⊢; rw [sub_div]; constructor <;> linarith only [aupp.1,aupp.2,alow.1,alow.2,cnt.1,cnt.2,one]

end
end Erdos970.Research.Affine128
