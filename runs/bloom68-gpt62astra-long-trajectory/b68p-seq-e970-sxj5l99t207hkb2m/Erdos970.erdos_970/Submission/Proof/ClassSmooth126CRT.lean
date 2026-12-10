import Submission.Proof.ClassSmooth126Kernel

/-! # Physical reindexing, with the usually negligible phase kept exact

Write `D=p*m`, `c=R%D` and `w=R/D` for a representative `R` of the joint
class. The two index digits can be extracted separately from the physical
symbols at `q,n`. No inverse modulo `D` appears in their phases.
-/
namespace Erdos970.Research.ClassSmooth126
noncomputable section

def indexDigit (v D c : ℕ) (r : ZMod v) : ZMod v := (r - c) * (D : ZMod v)⁻¹

def localPhase (v : ℕ) [NeZero v] (h : ℤ) (w : ZMod v) (a : ℕ) : ℂ :=
  ZMod.stdAddChar (w*((h : ZMod v)*(a : ZMod v)⁻¹))

@[simp] theorem norm_localPhase (v : ℕ) [NeZero v] (h : ℤ) (w : ZMod v) (a : ℕ) :
    ‖localPhase v h w a‖ = 1 := Circle.norm_coe _

theorem indexDigit_of_class {v D c w : ℕ} (cp : D.Coprime v) :
    indexDigit v D c ((c+D*w : ℕ) : ZMod v) = (w : ZMod v) := by
  simp only [indexDigit, Nat.cast_mul, Nat.cast_add, add_sub_cancel_left]
  rw [mul_comm (D:ZMod v), mul_assoc, ZMod.coe_mul_inv_eq_one D cp, mul_one]

private theorem char_times_nat {v : ℕ} [NeZero v] (h : ℤ) (a : ℕ) :
    ZMod.stdAddChar ((h : ZMod v)*(a : ZMod v)) = wave ((h:ℝ)*a/v) := by
  simpa only [Int.cast_mul,Int.cast_natCast] using char_int (s := v) (h*a)

/-- The exact additive-character split on coprime moduli; `w` need not be canonical. -/
theorem phase_split {q n : ℕ} [NeZero q] [NeZero n] (cp : q.Coprime n) (h : ℤ) (w : ℕ) :
    ZMod.stdAddChar ((h:ZMod (q*n))*(w:ZMod (q*n))) =
    localPhase q h (w : ZMod q) n * localPhase n h (w : ZMod n) q := by
  let a := ((w:ZMod q)*(n:ZMod q)⁻¹).val
  let b := ((w:ZMod n)*(q:ZMod n)⁻¹).val
  have ha : (a : ZMod q) = (w:ZMod q)*(n:ZMod q)⁻¹ := ZMod.natCast_zmod_val _
  have hb : (b : ZMod n) = (w:ZMod n)*(q:ZMod n)⁻¹ := ZMod.natCast_zmod_val _
  have hq : (w:ZMod q) = ((n*a+q*b : ℕ):ZMod q) := by
    push_cast; rw [ha,ZMod.natCast_self]; simp only [zero_mul,add_zero]
    rw [mul_left_comm, ZMod.coe_mul_inv_eq_one n cp.symm, mul_one]
  have hn : (w:ZMod n) = ((n*a+q*b : ℕ):ZMod n) := by
    push_cast; rw [hb,ZMod.natCast_self]; simp only [zero_mul,zero_add]
    rw [mul_left_comm, ZMod.coe_mul_inv_eq_one q cp, mul_one]
  have hw := (ZMod.natCast_eq_natCast_iff w (n*a+q*b) (q*n)).mpr ((Nat.modEq_and_modEq_iff_modEq_mul cp).mp
    ⟨(ZMod.natCast_eq_natCast_iff ..).mp hq, (ZMod.natCast_eq_natCast_iff ..).mp hn⟩)
  have pa : localPhase q h (w:ZMod q) n = wave ((h:ℝ)*a/q) := by
    rw [← char_times_nat]; unfold localPhase; rw [ha,mul_left_comm (h:ZMod q)]
  have pb : localPhase n h (w:ZMod n) q = wave ((h:ℝ)*b/n) := by
    rw [← char_times_nat]; unfold localPhase; rw [hb,mul_left_comm (h:ZMod n)]
  rw [pa,pb,← wave_add, hw,char_times_nat]; congr 1; push_cast
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q),Nat.cast_ne_zero.mpr (NeZero.ne n)]

/-- Common (9), in physical offset coordinates; permits the empty `n=1` CRT. -/
theorem physical_phase {D q n : ℕ} [NeZero D] [NeZero q] [NeZero n]
    (cp : q.Coprime n) (cq : D.Coprime q) (cn : D.Coprime n)
    (R : ℕ) (h : ℤ) :
    ZMod.stdAddChar ((h : ZMod (D*q*n)) * (R : ZMod (D*q*n))) =
    wave ((h:ℝ) * ((R%D : ℕ):ℝ) / ((D:ℝ)*q*n)) *
      (localPhase q h (indexDigit q D (R%D) (R : ZMod q)) n *
       localPhase n h (indexDigit n D (R%D) (R : ZMod n)) q) := by
  let c := R % D
  let w := R / D
  have he : c + D*w = R := Nat.mod_add_div _ _
  have iq : indexDigit q D c (R:ZMod q) = (w:ZMod q) := by
    exact (congrArg (fun x : ℕ => indexDigit q D c (x:ZMod q)) he.symm).trans (indexDigit_of_class cq)
  have inn : indexDigit n D c (R:ZMod n) = (w:ZMod n) := by
    exact (congrArg (fun x : ℕ => indexDigit n D c (x:ZMod n)) he.symm).trans (indexDigit_of_class cn)
  change _ = wave ((h:ℝ)*c/_) * (localPhase q h (indexDigit q D c _) n * localPhase n h (indexDigit n D c _) q)
  rw [iq,inn, ← phase_split cp, char_times_nat, char_times_nat, ← wave_add]
  congr 1
  have he' : (c:ℝ) + D*w = R := by exact_mod_cast he
  push_cast; rw [← he']; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne D),Nat.cast_ne_zero.mpr (NeZero.ne q),Nat.cast_ne_zero.mpr (NeZero.ne n)]

/-- Removing the first factor costs at most this much in norm, independent of `D`.
With `|h| ≤ W⁴` and a log-power target bank, this is an honest small error. -/
theorem origin_error {D q n : ℕ} [NeZero D] [NeZero q] [NeZero n] (R : ℕ) (h : ℤ) :
    ‖wave ((h:ℝ)*((R%D:ℕ):ℝ)/((D:ℝ)*q*n)) - 1‖ ≤ 2*Real.pi*|(h:ℝ)|/((q:ℝ)*n) := by
  have hd : (0:ℝ)<D := Nat.cast_pos.mpr (NeZero.pos D)
  have hc : ((R%D:ℕ):ℝ) ≤ D := Nat.cast_le.mpr (Nat.mod_lt R (NeZero.pos D)).le
  have hg := wave_sub_le ((h:ℝ)*((R%D:ℕ):ℝ)/((D:ℝ)*q*n)) 0
  simp only [wave_zero,sub_zero,abs_div,abs_mul,Nat.abs_cast] at hg
  apply hg.trans
  calc _ ≤ 2*Real.pi*(|(h:ℝ)| *(D:ℝ)/((D:ℝ)*q*n)) := by gcongr
       _ = _ := by field_simp

end
end Erdos970.Research.ClassSmooth126
