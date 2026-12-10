import Submission.R970.BoxOccurrence12
import Submission.R970.BoxGeometry12

/-! # Simple numerical interfaces for f167/f185
A fixed positive mesh exponent pays the two global perturbation allowances.
The steered end HEIGHT alone controls the macroscopic terminal scale.
-/
namespace MarkedBox12
open Finset Real Forced12 Filter
open scoped Classical Topology
noncomputable section

/-- No arithmetic estimates are needed to instantiate `Config.slack` and `Config.spread`. -/
theorem eventually_mesh_budget (s : ℕ) {Cg : ℝ} (hCg : 0<Cg) : ∀ᶠ L : ℝ in atTop,
    0 < mesh Cg L ∧ (((s+1:ℕ):ℝ)+2)*mesh Cg L < log 2 ∧
      (18/10)*exp (((s+1:ℕ):ℝ)*mesh Cg L) < 2 := by
  have hm : Tendsto (mesh Cg) atTop (𝓝 0) := tendsto_rpow_neg_atTop hCg
  have ht (k : ℝ) : Tendsto (fun L => k*mesh Cg L) atTop (𝓝 0) := by simpa using hm.const_mul k
  have he : Tendsto (fun L => (18/10)*exp (((s+1:ℕ):ℝ)*mesh Cg L)) atTop (𝓝 (18/10)) := by
    simpa using (((Real.continuous_exp.tendsto 0).comp (ht ((s+1:ℕ):ℝ))).const_mul (18/10))
  filter_upwards [eventually_gt_atTop (0:ℝ),(ht (((s+1:ℕ):ℝ)+2)).eventually_lt_const (Real.log_pos (by norm_num : (1:ℝ)<2)),
      he.eventually_lt_const (by norm_num : (18/10:ℝ)<2)] with L hL h₁ h₂
  exact ⟨rpow_pos_of_pos hL _,h₁,h₂⟩

/-- All preceding prime logs satisfy the final regular-state comparison, even if the
initial height did not meet the tilted-flow threshold. -/
theorem physical_final_regular {Y t : ℝ} {w : List Forced12.Pair} (h : Physical Y t w) :
    ∀ p∈LowerFlow12.Pairs.primes w, 3*PhysicalRosser.b p ≤ Y+PhysicalRosser.ell (LowerFlow12.Pairs.primes w) := by
  induction w generalizing Y t with
  | nil => simp [LowerFlow12.Pairs.primes]
  | cons e w ih =>
    obtain ⟨p,q⟩ := e; obtain ⟨he,hw⟩ := h
    have hh := (Flow6.mem_band.mp (Flow6.mem_choices.mp he).2).2
    change PhysicalRosser.b p < PhysicalRosser.b q ∧ PhysicalRosser.b q ≤ (Y+PhysicalRosser.b p)/2 at hh
    simp only [LowerFlow12.Pairs.primes,PhysicalRosser.ell_cons,List.forall_mem_cons]; refine ⟨?_,?_,?_⟩
    · linarith only [hh.1,hh.2,PhysicalRosser.ell_nn (LowerFlow12.Pairs.primes w)]
    · linarith only [hh.2,PhysicalRosser.ell_nn (LowerFlow12.Pairs.primes w)]
    · intro p' hp'; have h := ih hw p' hp'
      change _ ≤ Y+PhysicalRosser.b p+PhysicalRosser.b q+_ at h; linarith only [h]

namespace Config
open PhysicalRosser Erdos970.Rosser
variable (C : Config)
def height (v : List ℕ) := C.Y₀+ell v
def L := log (C.D:ℝ)
def Steered (v : List ℕ) : Prop := (59/100)*C.L ≤ C.height v ∧ C.height v ≤ (61/100)*C.L

lemma nominal_log {v : List ℕ} (hp : ∀p∈v, p.Prime) :
    log (C.X/(v.prod:ℝ)) = C.L - log 4 - C.height v := by
  have hpos : (0:ℝ)<v.prod := Nat.cast_pos.mpr (List.prod_pos fun p hm => (hp p hm).pos)
  simp only [height,Y₀,L,ell_prod (fun p hm => (hp p hm).pos),b,log_div C.hX.ne' hpos.ne',
    log_div (Nat.cast_pos.mpr C.hD).ne' (show (4:ℝ)*C.X ≠ 0 by have := C.hX; positivity),log_mul (by norm_num : (4:ℝ)≠0) C.hX.ne']; ring

lemma small_of_steered {v : List ℕ} (hp : ∀p∈v, p.Prime) (hL : 100≤C.L) (hsteer : C.Steered v)
    (hreg : ∀p∈v, 3*b p ≤ C.height v) : ∀p∈v, (p:ℝ)<(11/10)*(C.X/v.prod) := by
  have h4 : log 4 ≤ 3 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hpos : 0<C.X/(v.prod:ℝ) := div_pos C.hX (Nat.cast_pos.mpr (List.prod_pos fun p h => (hp p h).pos))
  intro p hm; have hsmall : (p:ℝ)<C.X/(v.prod:ℝ) := by
    apply (log_lt_log_iff (Nat.cast_pos.mpr (hp p hm).pos) hpos).mp
    rw [C.nominal_log hp]; have hh := hreg p hm; change 3*log (p:ℝ) ≤ _ at hh
    linarith only [hh,hsteer.2,hL,h4]
  linarith only [hsmall,hpos]

/-- Literal `.37 .. .43` power window in the meaning of f185 (`D=H`). -/
theorem Seed.macro_radius {v} (h : C.Seed v) (hL : 100≤C.L) (hst : C.Steered v) :
    (C.D:ℝ)^(37/100:ℝ) ≤ (C.reader v).R C.η C.X ∧ (C.reader v).R C.η C.X ≤ (C.D:ℝ)^(43/100:ℝ) := by
  let R := (C.reader v).R C.η C.X
  have hD : 0<(C.D:ℝ) := Nat.cast_pos.mpr C.hD
  have hR : 0<R := (C.reader v).R_pos C.η C.hX
  have hn : 0<C.X/(v.prod:ℝ) := div_pos C.hX (Nat.cast_pos.mpr (List.prod_pos fun p hmem => (h.prime p hmem).pos))
  have h4 : log 4 < 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num; linarith only [log_two_lt_d9]
  obtain ⟨h₁,h₂⟩ := h.radius C
  have h₁' := log_le_log hn h₁; have h₂' := log_le_log hR h₂
  rw [C.nominal_log h.prime] at h₁'
  rw [log_mul hn.ne' (exp_pos _).ne',log_exp,C.nominal_log h.prime] at h₂'
  have hmesh := C.slack; have he : (((C.s+1:ℕ):ℝ))*C.η < log 2 := by linarith only [hmesh,C.hη]
  change _ ≤ R ∧ R ≤ _
  rw [rpow_def_of_pos hD,rpow_def_of_pos hD,← Real.log_le_log_iff (exp_pos _) hR,← Real.log_le_log_iff hR (exp_pos _),log_exp,log_exp]
  change C.L*(37/100) ≤ log R ∧ log R ≤ C.L*(43/100)
  have h42 := log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤4)
  change _ ≤ log R at h₁'; change log R ≤ _ at h₂'
  constructor <;> linarith only [h₁',h₂',hL,hst.1,hst.2,h4,h42,he]

/-- In particular the actual top prime falls in the COMPLETE prime segment through √D. -/
theorem Seed.terminal_cap {v} (h : C.Seed v) (hL : 100≤C.L) (hst : C.Steered v)
    {P} (hP : P∈C.terms (C.reader v)) : P ≤ C.D.sqrt := by
  have ht := (mem_interval ((C.reader v).R_pos C.η C.hX)).mp hP
  have hup := ht.2.2.trans (mul_le_mul_of_nonneg_left (h.macro_radius C hL hst).2 (by norm_num))
  have hP' : (0:ℝ)<P := Nat.cast_pos.mpr ht.1.pos
  have hD : 0<(C.D:ℝ) := Nat.cast_pos.mpr C.hD
  have hh := log_le_log hP' hup
  rw [log_mul (by norm_num) (rpow_pos_of_pos hD _).ne',log_rpow hD] at hh
  have he : log (18/10) ≤ (18/10:ℝ)-1 := log_le_sub_one_of_pos (by norm_num)
  apply Nat.le_sqrt'.mpr; have h : (P:ℝ)^2 ≤ C.D := by
    apply (log_le_log_iff (pow_pos hP' _) hD).mp; rw [log_pow]; norm_num; unfold L at hL
    linarith only [hh,he,hL]
  exact_mod_cast h

/-- The physical `Occurs` constructor with exactly the f167 steered output height;
no per-prime final-separation inequality remains as an input. -/
theorem seed_at_height {C₀ : ℝ} (hc : 0≤C₀) (hM : Flow6.MassError C₀) (hs : Odd C.s) (hL : 100≤C.L)
    {x : Flow6.Reg C₀} {init w steer : List Forced12.Pair}
    (hm : (Flow6.primeFlow hc hM).Occurs (steps C.s) (mark C.s C.η) C.lo C.hi x w)
    (hinit : ∀p∈LowerFlow12.Pairs.primes init, p.Prime ∧ Flow6.ell p ≤ x.t) {t : ℝ}
    (hp : Physical C.Y₀ t (init++(w++steer))) (hst : C.Steered (LowerFlow12.Pairs.primes (init++(w++steer)))) :
    C.Seed (LowerFlow12.Pairs.primes (init++(w++steer))) := by
  apply seed_of_occurs C hc hM hs hm hinit hp
  exact C.small_of_steered (fun p hm => ((physical_order hp).1 p hm).1) hL hst (physical_final_regular hp)

end Config
end
end MarkedBox12
