import Submission.PSData

/-! # Absorb a major-arc radial modulation into a spatial profile -/
noncomputable section
namespace E773.GM
open Filter Finset

section
variable {q l m n r : ℕ} {α K L : ℝ}

/-- The real part of the phase uses the scaled radius, the rational part
uses the squared radius reduced modulo the denominator. -/
private def liftPhase (h : q ∣ l) (n : ℕ) (z : ℤ) (α : ℝ) : Leaf l := fun x s =>
  e ((α - (z:ℝ)/q) * (n:ℝ)^2 * ‖x‖^2 + (z:ℝ)/q * (GU.normSq (GU.red h s)).val)

private theorem eval_liftPhase [NeZero q] (h : q ∣ l) (hn : 0 < n) (z : ℤ) (α : ℝ)
    (A : Leaf l) : radial α (evalGrid n A) =
      evalGrid n (fun x s => liftPhase h n z α x s * A x s) := by
  funext a
  have he : e ((z:ℝ)/q * (pyU a:ℝ)) = e ((z:ℝ)/q * (pyU a:ZMod q).val) := by
    simpa only [Int.cast_natCast] using e_rat_eq (m := q) (x := pyU a)
      (y := (pyU a:ZMod q).val) z (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  simp only [radial, evalGrid, liftPhase, norm_plane_sq, GU.red_ofInt, GU.normSq_ofInt]
  have hn' : (n:ℝ)^2 ≠ 0 := by positivity
  rw [e_add, ← he, ← e_add, mul_assoc _ ((n:ℝ)^2), mul_div_cancel₀ _ hn', sub_mul, sub_add_cancel]

/-- Both rotation averages preserve their respective squared radii. -/
private theorem proj_liftPhase [NeZero l] (h : q ∣ l) (n J : ℕ) (z : ℤ) (α : ℝ)
    (A : Leaf l) : proj J (fun x s => liftPhase h n z α x s * A x s) =
      fun x s => liftPhase h n z α x s * proj J A x s := by
  funext x s
  simp only [proj, modProj, GU.avgUnits, ← mul_div_assoc, mul_sum]
  refine congrArg (· / ((GU.units l).card:ℂ)) (sum_congr rfl fun t ht => ?_)
  simp only [realProj, circ, liftPhase, norm_mul, norm_root, one_mul, GU.normSq_red,
    GU.normSq_mul_ratio (GU.mem_units.mp ht)]
  rw [← mul_sum, mul_left_comm]

private theorem band_liftPhase {z : ℤ} {A : Leaf l} (h : q ∣ l) (hr : 0 < r)
    (hK : 0 ≤ K) (hz : |α - (z:ℝ)/q| * (n:ℝ)^2 ≤ K * (r:ℝ)^10000)
    (ha : Band r 4000 L A) :
    Band r 10000 (L + 12*Real.pi*K*L) (fun x s => liftPhase h n z α x s * A x s) := by
  refine (ha.mono hr (show 4000 ≤ 10000 by decide)).twist _ (by positivity)
    (fun _ _ => norm_e _) ?_
  intro x y s hx hy
  unfold liftPhase
  refine (norm_e_sub_le _ _).trans ?_
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (n:ℝ)),
    sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hxy : ‖x‖ + ‖y‖ ≤ 6 := by linarith only [hx, hy]
  calc
    _ ≤ 2 * Real.pi * (K * (r:ℝ)^10000 * (6 * ‖x-y‖)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hz
        (mul_le_mul hxy (abs_norm_sub_norm_le x y) (abs_nonneg _) (by norm_num))
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

private theorem finite_radialLift [NeZero m] {A : Leaf m} (hr : 0 < r) (hn : 0 < n)
    (ha : Band r 4000 L A) (hx : Arc r n 10000 2 K α) :
    ∃ l : ℕ+, ((l:ℕ):ℝ) ≤ (m:ℝ)*K ∧ ∃ B : Leaf l, Band r 10000 (L + 12*Real.pi*K*L) B ∧
      radial α (evalGrid n A) = evalGrid n B ∧
      radial α (evalGrid n (proj (r^40000) A)) = evalGrid n (proj (r^40000) B) := by
  obtain ⟨q,hq,hqK,z,hz⟩ := hx
  let : NeZero q := ⟨hq.ne'⟩
  let l : ℕ+ := ⟨m*q, Nat.mul_pos (NeZero.pos m) hq⟩
  have hm : m ∣ (l:ℕ) := dvd_mul_right _ _
  have h : q ∣ (l:ℕ) := dvd_mul_left _ _
  refine ⟨l, ?_, fun x s => liftPhase h n z α x s * pull hm A x s,
    band_liftPhase h hr ((Nat.cast_nonneg _).trans hqK) hz (ha.pull hm), ?_, ?_⟩
  · dsimp only [l, PNat.mk_coe]; rw [Nat.cast_mul]; gcongr
  · simpa only [eval_pull] using eval_liftPhase h hn z α (pull hm A)
  · rw [proj_liftPhase, proj_pull]
    simpa only [eval_pull] using eval_liftPhase h hn z α (pull hm (proj (r^40000) A))

end

/-- A radial major arc can be absorbed before or after projection by the same lift. -/
theorem radialLift [Scale] : RadialLift := by
  intro m _ A α hm ha hx
  obtain ⟨K,hK,hx⟩ := hx.arc
  obtain ⟨L,hL,ha⟩ := ha
  have hev := (R_pos.and (N_pos.and (ha.and hx))).mono fun _ hi =>
    finite_radialLift hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  obtain ⟨l,hl⟩ := ev_ex.mp hev
  obtain ⟨B,hB⟩ := ev_choice (hl.mono fun _ hi => hi.2)
  refine ⟨l,B,(hm.mul hK).mono (vn_nonneg _) (vle.mpr (hl.mono fun _ hi => hi.1)),
    Nice.mono (C := 10000) ?_ (by decide), hB.mono fun _ hi => hi.2⟩
  exact ⟨fun i => L i + 12*Real.pi*K i*L i, hL.add (((mild_const (12*Real.pi)).mul hK).mul hL),
    hB.mono fun _ hi => hi.1⟩

end E773.GM
