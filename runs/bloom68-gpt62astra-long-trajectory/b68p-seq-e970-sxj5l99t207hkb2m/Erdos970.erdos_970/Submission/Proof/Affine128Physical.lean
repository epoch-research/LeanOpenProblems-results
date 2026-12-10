import Submission.Proof.Affine128Mod
import Submission.Proof.Coherent128All

/-! # The matched official row in its signed index coordinate.
For site `p*i`, the offset used by the chart is `p*i-a`. The intercept
is allowed to be enormous; only the values on the containing interval
are small. -/
namespace Erdos970.Research.Affine128
open Finset Real Coherent128 Owners128 LinePack125 Brun.Edge.Buffer.Joint.PrivateIndices27
open scoped Classical
noncomputable section

def intercept (a : ℤ) (f : ℚ) (p : ℕ) : ℤ := (-(f.den:ℤ)*a-f.num)/p

theorem intercept_spec {p : ℕ} {a : ℤ} {f : ℚ} (hit : Matches f p (-(a:ZMod p))) :
    (p:ℤ)*intercept a f p = -(f.den:ℤ)*a-f.num := by
  apply Int.mul_ediv_cancel'; apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast; linear_combination hit.2

theorem intercept_coprime {p : ℕ} {a : ℤ} {f : ℚ} (hit : Matches f p (-(a:ZMod p))) :
    (intercept a f p).natAbs.Coprime f.den := by
  apply Nat.coprime_of_dvd; intro q hq hd db
  have h := dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hd) (p:ℤ); rw [intercept_spec hit] at h
  have f1 : (q:ℤ)∣ -(f.den:ℤ)*a := dvd_mul_of_dvd_left (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr db)) _
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,Int.natCast_dvd.mp ((dvd_sub_right f1).mp h),db⟩) f.reduced

theorem match_iff_intercept {p q : ℕ} {a : ℤ} {f : ℚ} (hp : p.Prime) (hq : q.Prime) (ne : q≠p)
    (hit : Matches f p (-(a:ZMod p))) : Matches f q (-(a:ZMod q)) ↔ q ∣ (intercept a f p).natAbs := by
  let _ : Fact q.Prime := ⟨hq⟩
  have h := congrArg (fun n : ℤ => (n:ZMod q)) (intercept_spec hit); push_cast at h
  have pn : (p:ZMod q)≠0 := fun z => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff ..).mp z))
  rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]; constructor
  · intro mat; exact (mul_eq_zero.mp (by linear_combination h+mat.2 : (p:ZMod q)*intercept a f p=0)).resolve_left pn
  · intro ze; rw [ze,mul_zero] at h
    have eqn : (f.den:ZMod q)* -(a:ZMod q)=f.num := by linear_combination -h
    refine ⟨isUnit_iff_ne_zero.mpr (fun z => ?_),eqn⟩
    rw [z,zero_mul] at eqn
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp eqn.symm),(ZMod.natCast_eq_zero_iff ..).mp z⟩) f.reduced

/-- A Ban in signed index coordinates, including denominator primes. -/
theorem index_free {x n p q : ℕ} {a i : ℤ} (ht : i∈indices x n a p) (full : Nat.primesLE x ⊆ n.primeFactors)
    (pr : q.Prime) (low : q≤x) (other : q≠p) : ¬q∣i.natAbs :=
  fun hd => index_avoids_zero ht (full (Nat.mem_primesLE.mpr ⟨low,pr⟩)) other (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr hd))

theorem value_height {x p : ℕ} {a i : ℤ} {f : ℚ} (pr : p.Prime) (hit : Matches f p (-(a:ZMod p)))
    (inside : i∈Icc (lo a p) (hi x a p)) (big : 0<area x) {G : ℝ}
    (den : (f.den:ℝ)≤G) (ht : 1+|(f:ℝ)|/area x≤G) :
    (((f.den:ℤ)*i+intercept a f p).natAbs:ℝ) ≤ area x/p*G^2 := by
  obtain ⟨low,high⟩ := mem_Ico.mp ((mem_index_interval pr.pos).mp inside)
  have h := congrArg (fun v : ℤ => (v:ℝ)) (intercept_spec hit); push_cast at h
  have num : (f.num:ℝ) = (f:ℝ)*f.den := ((eq_div_iff (Nat.cast_ne_zero.mpr f.den_ne_zero)).mp (Rat.cast_def f)).symm
  have lo' : 0≤(p:ℝ)*i-a := sub_nonneg.mpr (by exact_mod_cast low)
  have hi' : (p:ℝ)*i-a ≤ area x := by
    have he : (p:ℝ)*i < (a:ℝ)+((x^2:ℕ):ℝ) := by exact_mod_cast high
    change _ ≤ ((x^2:ℕ):ℝ); linarith
  have pn : (0:ℝ)<p := Nat.cast_pos.mpr pr.pos
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have eqn : (p:ℝ)*((f.den:ℝ)*i+intercept a f p)=(f.den:ℝ)*((p:ℝ)*i-a-(f:ℝ)) := by rw [num] at h; linarith only [h]
  apply (mul_le_mul_iff_right₀ pn).mp
  rw [← abs_of_nonneg pn.le,← abs_mul,eqn,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (f.den:ℝ)*(area x + |(f:ℝ)|) := mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add ((abs_of_nonneg lo').le.trans hi') le_rfl)) (Nat.cast_nonneg _)
    _ ≤ G*(area x*G) := mul_le_mul den (by have q := mul_le_mul_of_nonneg_right ht big.le; rw [add_mul,one_mul,div_mul_cancel₀ _ big.ne'] at q; linarith) (by positivity) ((Nat.cast_nonneg _).trans den)
    _ = _ := by field_simp

end
end Erdos970.Research.Affine128
