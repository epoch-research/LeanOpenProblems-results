import Submission.Proof.Owners128
import Submission.Proof.Short127

/-! # Physical charts of full covered squares and their identification

`large` takes the threshold in the side *before* the modulus and translate.
`boxed` is only a convenient coarse polynomial envelope for cross-products;
it is not the final log-power height bound. -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Owners128 Focus127 LinePack125 Supply126
open scoped Classical Topology
noncomputable section

abbrev IsCovered (n x : ℕ) (a : ℤ) := Brun.Sharp.Covered n a (x^2)

structure Square where
  x : ℕ
  n : ℕ
  a : ℤ
  full : Full x n a

abbrev Square.N (z : Square) := z.x^2
abbrev Square.L (z : Square) := log (z.N:ℝ)
abbrev Square.digit (z : Square) (p : ℕ) := -(z.a:ZMod p)
abbrev Hit (z : Square) (f : ℚ) (p : ℕ) := Matches f p (z.digit p)
def good (z : Square) (f : ℚ) (S : Finset ℕ) := S.filter (Hit z f)
def bad (z : Square) (f : ℚ) (S : Finset ℕ) := S \ good z f S

theorem mem_bad {z : Square} {f : ℚ} {S : Finset ℕ} {p : ℕ} : p ∈ bad z f S ↔ p ∈ S ∧ ¬ Hit z f p := by
  simp [bad,good]; tauto

def large : Filter Square := comap Square.x atTop
theorem side_grows : Tendsto Square.x large atTop := tendsto_comap
theorem area_grows : Tendsto (fun z : Square => (z.N:ℝ)) large atTop := square_tendsto.comp side_grows
theorem log_grows : Tendsto Square.L large atTop := tendsto_log_atTop.comp area_grows

def boxed (N : ℝ) (f : ℚ) : Prop := (f.den:ℝ) ≤ N ∧ |(f:ℝ)| ≤ N^2

/-- A single lift for the entire completed prefix, independent even of the choice of family. -/
def lift (z : Square) : ℕ := (Surplus127.global_lift (Nat.primesLE z.x) (fun _ => Nat.prime_of_mem_primesLE) z.digit).choose

theorem lift_digit (z : Square) {p : ℕ} (pr : p.Prime) (le : p≤z.x) : (lift z : ZMod p)=z.digit p :=
  (Surplus127.global_lift (Nat.primesLE z.x) (fun _ => Nat.prime_of_mem_primesLE) z.digit).choose_spec.2 p (Nat.mem_primesLE.mpr ⟨le,pr⟩)

/-- A congruence of reduced terms at a prime already forces the denominator to be a unit. -/
theorem hit_of_dvd {p m R : ℕ} {f : ℚ} (pr : p.Prime) (pm : p ∣ m)
    (dv : (p:ℤ) ∣ f.num-f.den*(R%m:ℕ)) : Matches f p (R:ZMod p) := by
  let _ : Fact p.Prime := ⟨pr⟩
  have eqn := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dv
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at eqn
  have red := (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq R m).of_dvd pm)
  rw [red] at eqn
  have eq' := (sub_eq_zero.mp eqn).symm
  refine ⟨isUnit_iff_ne_zero.mpr ?_,eq'⟩
  intro h
  have hnum : (f.num:ZMod p)=0 := by simpa [h] using eq'.symm
  have dn := (ZMod.natCast_eq_zero_iff ..).mp h
  have nu := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hnum)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,nu,dn⟩) f.reduced

/-- `12 log N` distinct common prime symbols suffice under a very loose
polynomial aperture. No uniformity in the distribution of these primes. -/
theorem identify {N : ℝ} (big : 2≤N) {f g : ℚ} (hf : boxed N f) (hg : boxed N g)
    {E : Finset ℕ} (ρ : (p : ℕ) → ZMod p) (many : 12*log N < E.card)
    (hits : ∀ p ∈ E, p.Prime ∧ Matches f p (ρ p) ∧ Matches g p (ρ p)) : f=g := by
  let D := f.num*(g.den:ℤ)-g.num*(f.den:ℤ)
  by_contra hne
  have nz : D≠0 := fun h => hne (Rat.eq_iff_mul_eq_mul.mpr (sub_eq_zero.mp h))
  have receipt := (prime_receipts (Y:=2) (by decide) nz (R:=E) (fun p hp => by
    obtain ⟨pr,h,k⟩ := hits p hp
    refine ⟨pr,pr.two_le,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_⟩
    dsimp only [D]; push_cast; rw [←h.2,←k.2]; ring)).2
  have np : 0<N := by linarith only [big]
  have num {q : ℚ} (hq : boxed N q) : |(q.num:ℝ)| ≤ N^2*N := by
    have eqn : (q.num:ℝ) = (q:ℝ)*q.den := ((eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp (Rat.cast_def q)).symm
    rw [eqn,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.den)]
    exact mul_le_mul hq.2 hq.1 (Nat.cast_nonneg _) (sq_nonneg N)
  have term {q h : ℚ} (hq : boxed N q) (hh : boxed N h) : |(q.num:ℝ)*h.den| ≤ N^4 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h.den)]; exact (mul_le_mul (num hq) hh.1 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have ub : (D.natAbs:ℝ) ≤ N^5 := by
    rw [Nat.cast_natAbs,Int.cast_abs]; dsimp only [D]; push_cast
    exact (abs_sub ..).trans ((add_le_add (term hf hg) (term hg hf)).trans (by nlinarith only [mul_le_mul_of_nonneg_right big (pow_nonneg np.le 4)]))
  have dp : (0:ℝ)<D.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr nz)
  have lg := log_le_log dp ub; rw [log_pow] at lg
  norm_num only [Nat.cast_ofNat] at lg
  have cost := (Nat.cast_le (α:=ℝ).mpr receipt).trans (natLog_le_logb D.natAbs 2)
  change (E.card:ℝ) ≤ log (D.natAbs:ℝ)/log (2:ℝ) at cost
  have ch := (le_div_iff₀ (log_pos one_lt_two)).mp cost
  nlinarith only [many,lg,ch,log_nonneg (by linarith only [big] : 1≤N),
    mul_le_mul_of_nonneg_left (show 1/2≤log (2:ℝ) by linarith only [log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) E.card)]

theorem aperture_box {C : ℝ} (cp : 0≤C) : ∀ᶠ z in large, ∀ f : ℚ,
    (f.den:ℝ)≤11*exp (C*scaleLoss z.L) → |(f:ℝ)|≤11*z.N*exp (C*scaleLoss z.L) → boxed z.N f := by
  filter_upwards [log_grows.eventually (Short127.focus_size (η:=1) one_pos cp),area_grows.eventually_gt_atTop 0] with z small np
  change 11*exp (C*scaleLoss z.L) ≤ exp (1*log (z.N:ℝ)) at small
  rw [one_mul,exp_log np] at small
  intro f hd ha; exact ⟨hd.trans small,ha.trans (by nlinarith only [mul_le_mul_of_nonneg_left small np.le])⟩

theorem sparse_many {C v : ℝ} (cp : 0≤C) (vp : 0<v) : ∀ᶠ z in large, ∀ P : ℕ, (z.N:ℝ)^v ≤ P →
    12*z.L < P*exp (-C*scaleLoss z.L) := by
  filter_upwards [log_grows.eventually (Short127.focus_size (η:=v/2) (half_pos vp) cp),
    area_grows.eventually (log_power_gap 2 (half_pos vp)),log_grows.eventually_ge_atTop 12,
    area_grows.eventually_gt_atTop 0] with z small gap hl np
  change 11*exp (C*scaleLoss z.L) ≤ exp (v/2*log (z.N:ℝ)) at small
  rw [mul_comm (v/2),← rpow_def_of_pos np] at small
  change 2*z.L^(2:ℝ)<(z.N:ℝ)^(v/2) at gap; rw [rpow_two] at gap
  have one : 12*z.L < (z.N:ℝ)^(v/2) := by nlinarith only [gap,mul_nonneg (sub_nonneg.mpr hl) (show 0≤z.L by linarith only [hl])]
  have two : exp (C*scaleLoss z.L) ≤ (z.N:ℝ)^(v/2) := by linarith only [small,exp_pos (C*scaleLoss z.L)]
  intro P lo; rw [neg_mul,exp_neg,←div_eq_mul_inv,lt_div_iff₀ (exp_pos _)]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right one (exp_pos _))
  exact (mul_le_mul_of_nonneg_left two (rpow_nonneg np.le _)).trans ((by rw [←rpow_add np,add_halves] : (z.N:ℝ)^(v/2)*(z.N:ℝ)^(v/2)=(z.N:ℝ)^v).le.trans lo)

end
end Erdos970.Research.Coherent128
