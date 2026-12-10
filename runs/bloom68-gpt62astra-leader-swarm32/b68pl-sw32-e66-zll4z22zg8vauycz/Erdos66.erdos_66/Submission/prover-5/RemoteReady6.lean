import Submission.RemoteWeight6
import Submission.Control

/-! # Scalar stage test for negligible remote masses -/

namespace Erdos66.Roll.RemoteMass
open Filter Finset
open scoped Topology

/-- Fraction of the epoch length lost on a single square-root estimate. -/
noncomputable def gap (d : ℕ) : ℝ := 1/(2048*((d:ℝ)+2)^2)

lemma gap_pos (d : ℕ) : 0<gap d := by unfold gap; positivity

def Hmax (d j : ℕ) : ℕ := ((2:ℕ)^(j+1))^2 * 8^(d+2)

def stageGood : Test := fun d j l => 1≤l ∧ 1≤gap d*l ∧
  256*(Hmax d j:ℝ)*(l^2*Real.exp (-(gap d)*l)) ≤ 1

lemma admissible_stageGood : Test.admissible stageGood := by
  apply Eventually.of_forall; intro d
  apply Eventually.of_forall; intro j
  have hg := gap_pos d
  have hu := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (gap d) hg
  have hf : Tendsto (fun l : ℝ => 256*(Hmax d j:ℝ)*(l^2*Real.exp (-(gap d)*l))) atTop (𝓝 0) := by
    simpa using hu.const_mul (256*(Hmax d j:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/(gap d)),hf.eventually_le_const zero_lt_one] with l hl h1 h2
  exact ⟨hl,(div_le_iff₀' hg).1 h1,h2⟩

variable (M : Model)

lemma overhead_le {r s d j : ℕ} (hr : M.k r ≤ 2^(j+1)) (hs:M.k s ≤ 2^(j+1))
    (hw:(M.wall r).card ≤ d+2) : overhead M r s ≤ Hmax d j := by
  unfold overhead Hmax; rw [sq]; gcongr; norm_num

/-- With the two geometric gap estimates from the window schedule in force, the total
surrogate expectation in a remote epoch is bounded by one. -/
theorem epoch_mass_le_one {p : Key→ℝ} {E : Finset (ℕ×ℕ)} {keep : ℕ→ℕ→Prop}
    {n r s A d j : ℕ} {l : ℝ}
    (hp : RateBound M p) (hc : SliceCharts M r s) (hE : E ⊆ M.pairs n r s keep)
    (hcut : ∀ e∈E, M.L s≤e.1 ∧ e.1≤A)
    (hmesh : ∀ c∈M.wall s, (M.rad c)^2 ≤ M.L s)
    (hn : 0<n) (hA : 0<A) (hgap : 4*gap d*l ≤ Real.log n - Real.log A)
    (hLs : 4*gap d*l ≤ Real.log (M.L s)) (hnl : Real.log n ≤ 2*l)
    (hH : overhead M r s ≤ Hmax d j) (hgood : stageGood d j l) :
    (∑ e∈E, p (M.key r e.1)*p (M.key s e.2)) ≤ 1 := by
  rcases hgood with ⟨hl,hgl,hbound⟩
  let δ := Real.exp (-(gap d)*l)
  have hδ : 0<δ := Real.exp_pos _
  have hδ₂ : δ^2 = Real.exp (-(2*gap d*l)) := by
    dsimp [δ]; rw [sq,←Real.exp_add]; congr 1; ring
  have hδh : δ^2 ≤ (1:ℝ)/2 := by
    rw [hδ₂,Real.exp_neg]; apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
    nlinarith only [Real.add_one_le_exp (2*gap d*l),hgl]
  have hnc : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hscale {x y : ℝ} (hx:0<x) (hy:0<y) (h:Real.log x ≤ -(2*gap d*l)+Real.log y) : x≤δ^2*y := calc
    x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ Real.exp (-(2*gap d*l)+Real.log y) := Real.exp_le_exp.mpr h
    _ = _ := by rw [Real.exp_add, Real.exp_log hy, hδ₂]
  have hA' : (A:ℝ) ≤ δ^2 * (n:ℝ) := hscale (Nat.cast_pos.mpr hA) hnc (by linarith)
  have hsmall (e) (he:e∈E) : M.L s≤e.1 ∧ (e.1:ℝ)≤δ^2*(n:ℝ) ∧ n≤2*e.2 := by
    obtain ⟨h₁,h₂⟩ := hcut e he
    have heq := mem_antidiagonal.mp ((mem_pairs_iff M).mp (hE he)).1
    have h₃ := (Nat.cast_le.mpr h₂).trans hA'
    refine ⟨h₁,h₃,?_⟩
    have h₄ : 2*e.1≤n := by exact_mod_cast (by nlinarith only [h₃,mul_le_mul_of_nonneg_right hδh hnc.le] : 2*(e.1:ℝ)≤n)
    omega
  have hrad (c) (hc' : c∈M.wall s) : (M.rad c:ℝ) ≤ δ^2*(M.L s:ℝ) := by
    apply hscale (Nat.cast_pos.mpr (M.rad_pos c)) (Nat.cast_pos.mpr (M.L_pos s))
    have hu : (M.rad c:ℝ)^2 ≤ M.L s := by exact_mod_cast hmesh c hc'
    have hv := Real.log_le_log (sq_pos_of_pos (Nat.cast_pos.mpr (M.rad_pos c))) hu
    rw [Real.log_pow] at hv
    push_cast at hv; linarith
  have ha := epoch_mass M hp hδ.le hc hE hsmall hrad
  have hlpos : 0 ≤ l := by linarith
  have hhlog : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by linarith)
  have hlog2 : (Nat.log 2 n:ℝ)+1 ≤ 5*l := by
    have h := Real.natLog_le_logb n 2
    norm_num [Real.logb] at h
    have h' := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp h
    nlinarith only [h',Real.log_two_gt_d9,hnl,hl,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n)) (show 0 ≤ Real.log 2-1/2 by linarith [Real.log_two_gt_d9])]
  have hlog : Real.log (n+1:ℝ) ≤ 3*l := calc
    _ ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n+1≤2*n))
    _ = Real.log 2+Real.log n := Real.log_mul (by norm_num) hnc.ne'
    _ ≤ _ := by linarith [Real.log_two_lt_d9]
  refine ha.trans ?_
  calc
    _ ≤ (5*l)*(16*(Hmax d j:ℝ)*(3*l)*δ) := by gcongr
    _ ≤ 256*(Hmax d j:ℝ)*(l^2*δ) := by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Hmax d j)) (mul_nonneg (sq_nonneg l) hδ.le)]
    _ ≤ _ := hbound

end Erdos66.Roll.RemoteMass
