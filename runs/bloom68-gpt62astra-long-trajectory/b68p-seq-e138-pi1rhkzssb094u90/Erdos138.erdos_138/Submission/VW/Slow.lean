import Submission.VW.Interface
import Submission.VW.SlowReturn
import Submission.VW.SlowBoundary

/-!
# The slow-packet dichotomy

An arbitrary fine-chart return and a short scaled-chart return synchronize
all the integer velocities. If any joint key repeats, grading keeps each
nonstationary lifted phase inside a single uniform cell. The physical digit
vector then moves affinely in the original time with nonzero velocity.
-/

namespace VW
namespace Slow

private theorem coordinate {h k p L R Q a d i : ℕ} {B : Finset ℝ} (hp : 0 < p)
    (hg : Graded B k (p^h) R) (hR : 2*k < R) (hi : i ≤ h) {s u : Fin k} (hsu : s ≠ u)
    (he : packet (key h p L R Q B) k a d s = packet (key h p L R Q B) k a d u)
    (m : ℤ) (hm : |phase p L d i - m| < 1/(R : ℝ)) (t : Fin k) :
    bin R (phase p L (a+t.val*d) i) = bin R (phase p L a i) ∧
    ⌊phase p L (a+t.val*d) i⌋ = ⌊phase p L a i⌋ + (t.val : ℤ)*m := by
  let z := phase p L a i
  let δ := phase p L d i - m
  have sample (v : Fin k) : phase p L (a+v.val*d) i =
      z + (v.val : ℝ)*δ + (((v.val : ℤ)*m : ℤ) : ℝ) := by
    rw [phase_step]
    simp only [z, δ, Int.cast_mul, Int.cast_natCast]
    ring
  have hc : cut B (phase p L (a+s.val*d) i) = cut B (phase p L (a+u.val*d) i) := by
    cases i with
    | zero => simp only [phase, cut, pow_zero, div_one, Int.fract_natCast]
    | succ j => exact congrFun (congrArg (fun g : Key h ↦ g.2.2) he) ⟨j, by omega⟩
  rw [sample s, sample u] at hc
  have hc' : cut B (z + (s.val : ℝ)*δ) = cut B (z + (u.val : ℝ)*δ) := by
    simpa only [cut, Int.fract_add_intCast] using hc
  obtain ⟨hb,hf⟩ := rigid_lift hg hR hm (error_lower hp hi m) hsu hc' t
  rw [sample t, Int.floor_add_intCast, hf]
  exact ⟨by simpa only [bin, Int.fract_add_intCast] using hb, rfl⟩

private theorem floor_phase (p L n i : ℕ) : ⌊phase p L n i⌋ = ((L*n / p^i : ℕ) : ℤ) := by
  rw [phase, ← Nat.cast_pow, Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]

/-- The valuation digit moves: at `j = v_p(d)` there is no rounding error,
and the stripped stride is a unit modulo `p`. This includes `j = 0`. -/
private theorem velocity_ne_zero {h p L R d : ℕ} (hp : p.Prime) (hL : 0 < L) (hLp : L < p)
    (hd : 0 < d) (hdh : d < p^h) (hR : 0 < R) (m : Fin h → ℤ)
    (hm : ∀ i : Fin h, |phase p L d i.val - m i| < 1/(R : ℝ)) :
    (fun i ↦ (m i : ZMod p)) ≠ 0 := by
  let j := d.factorization p
  have hj : j < h := lt_of_not_ge fun H ↦ (Nat.not_dvd_of_pos_of_lt hd hdh)
    ((hp.pow_dvd_iff_le_factorization hd.ne').mpr H)
  obtain ⟨q,hq⟩ : p^j ∣ d := (hp.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl
  have hpq : ¬p ∣ q := by
    rintro ⟨b,hb⟩
    have hnext : p^(j+1) ∣ d := ⟨b, by rw [hq, hb, pow_succ, mul_assoc]⟩
    exact (Nat.not_succ_le_self j) ((hp.pow_dvd_iff_le_factorization hd.ne').mp hnext)
  have hvel : phase p L d j = ((L*q : ℕ) : ℝ) := by
    have hpos := hp.pos
    simp only [phase, hq, Nat.cast_mul, Nat.cast_pow]
    field_simp
  let i : Fin h := ⟨j, hj⟩
  have herr := hm i
  change |phase p L d j - m i| < _ at herr
  rw [hvel] at herr
  have hR' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have h1 : 1/(R : ℝ) ≤ 1 := (div_le_one₀ (by positivity)).mpr hR'
  have hz : |((L*q : ℕ) : ℤ) - m i| < 1 := by exact_mod_cast herr.trans_le h1
  have eq := sub_eq_zero.mp (Int.abs_lt_one_iff.mp hz)
  intro hzero
  have hv : (m i : ZMod p) = 0 := congrFun hzero i
  rw [← eq, Int.cast_natCast] at hv
  exact (hp.dvd_mul.mp ((ZMod.natCast_eq_zero_iff ..).mp hv)).elim
    (Nat.not_dvd_of_pos_of_lt hL hLp) hpq

/-- Use exponents `0,…,h`: successors read the charts and the first `h`
exponents read the digits. In particular, the intercept is the digit at `a`. -/
private theorem straight_of_velocity {h k p L R Q a d : ℕ} {B : Finset ℝ}
    (hp : p.Prime) (hL : 0 < L) (hLp : L < p) (hd : 0 < d) (hdh : d < p^h)
    (hg : Graded B k (p^h) R) (hR : 2*k < R)
    (vel : ∀ i : Fin (h+1), ∃ m : ℤ, |phase p L d i.val - m| < 1/(R : ℝ))
    (hn : ¬ Function.Injective (packet (key h p L R Q B) k a d)) :
    (∃ γ : Vec h, ∀ t, packet (chart h p L R) k a d t = γ) ∧
    ∃ V : Fin h → ZMod p, V ≠ 0 ∧ AffineOn (packet (digit h p L) k a d) Set.univ V := by
  choose m hm using vel
  obtain ⟨s,u,he,hsu⟩ := Function.not_injective_iff.mp hn
  have fixed (i : Fin (h+1)) (t : Fin k) :=
    coordinate hp.pos hg hR (Nat.le_of_lt_succ i.isLt) hsu he (m i) (hm i) t
  let V (i : Fin h) := (m i.castSucc : ZMod p)
  refine ⟨⟨chart h p L R a, ?_⟩, V, ?_, digit h p L a, ?_⟩
  · intro t
    funext i
    exact (fixed i.succ t).1
  · exact velocity_ne_zero hp hL hLp hd hdh (by omega : 0 < R)
      (fun i : Fin h ↦ m i.castSucc) (fun i ↦ hm i.castSucc)
  · intro t _ i
    have eq := (fixed i.castSucc t).2
    rw [floor_phase, floor_phase] at eq
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, packet, digit, V, Fin.val_castSucc]
      using congrArg (fun z : ℤ ↦ (z : ZMod p)) eq

end Slow

/-- The slow-packet alternative at any resolution `R > 2*k`. The unscaled
return need not be short or have either endpoint in the short scaled return.
There is no restriction on the starting point. -/
theorem slow_dichotomy {h k r p L R a d : ℕ} {B : Finset ℝ} (hrk : r ≤ k)
    (hp : p.Prime) (hL : 0 < L) (hLp : L < p) (hd : 0 < d) (hdh : d < p^h)
    (hR : 2*k < R) (hB : Graded B k (p^h) R) (hsat : Saturates k r L) :
    let Q := L*R
    let U := packet (chart h p 1 Q) k a d
    let Γ := packet (chart h p L R) k a d
    let G := packet (key h p L R Q B) k a d
    let X := packet (digit h p L) k a d
    ¬ Function.Injective U → (∃ t v : Fin k, t < v ∧ v.val-t.val ≤ r ∧ Γ t = Γ v) →
      Function.Injective G ∨ ((∃ γ : Vec h, ∀ t, Γ t = γ) ∧
        ∃ V : Fin h → ZMod p, V ≠ 0 ∧ AffineOn X Set.univ V) := by
  dsimp only
  intro hU hΓ
  by_cases hG : Function.Injective (packet (key h p L R (L*R) B) k a d)
  · exact Or.inl hG
  · refine Or.inr (Slow.straight_of_velocity hp hL hLp hd hdh hB hR ?_ hG)
    intro i
    exact Slow.velocity_of_returns hrk hL hR hsat hU hΓ (Nat.le_of_lt_succ i.isLt)

/-- Specialization to `R = k^3`, `Q = L*R`, and `N = p^h`. -/
theorem slow_dichotomy_cube {h k r p L a d : ℕ} {B : Finset ℝ} (hk : 2 ≤ k) (hrk : r ≤ k)
    (hp : p.Prime) (hL : 0 < L) (hLp : L < p) (hd : 0 < d) (hdh : d < p^h)
    (hB : Graded B k (p^h) (k^3)) (hsat : Saturates k r L) :
    let R := k^3
    let Q := L*R
    let U := packet (chart h p 1 Q) k a d
    let Γ := packet (chart h p L R) k a d
    let G := packet (key h p L R Q B) k a d
    let X := packet (digit h p L) k a d
    ¬ Function.Injective U → (∃ t v : Fin k, t < v ∧ v.val-t.val ≤ r ∧ Γ t = Γ v) →
      Function.Injective G ∨ ((∃ γ : Vec h, ∀ t, Γ t = γ) ∧
        ∃ V : Fin h → ZMod p, V ≠ 0 ∧ AffineOn X Set.univ V) := by
  apply slow_dichotomy hrk hp hL hLp hd hdh _ hB hsat
  have hsq : 2 < k^2 := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_left hk 2)
  exact Nat.mul_lt_mul_of_pos_right hsq (by omega : 0 < k)

end VW
