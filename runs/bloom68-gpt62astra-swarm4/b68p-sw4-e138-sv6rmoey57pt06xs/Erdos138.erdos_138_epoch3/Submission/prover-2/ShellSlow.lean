import Submission.ShellBase
import Submission.ShellRows
import Submission.SCSeam

/-!
# Short raw returns: separation by seam cuts or integer-affine digits

At a raw return of gap `v` a scalar rotation `z` has `v * fract z` within
`1/q` of an integer `c`.  Writing `L = v*w`, the scaled rotation has the
same orbit modulo one as a step `h = w*(v*fract z-c)`.  Its entire drift is
less than `1/4`.  The scaled phases lie on the grid of denominator `R^m`,
so the same dyadic cuts work for every coordinate and every physical window.
If any lift wraps, its cut tags already distinguish *all* times.  Otherwise
all scaled phases are simultaneously real affine, hence the digits are integer
affine by `digi_affine_of_phases_affine`.
-/

namespace SC138

noncomputable section

/-- Remove an integer from the scaled rotation slope at a short raw return.
The initial representative is the actual scaled fractional phase at time zero. -/
theorem slow_lift_of_rawTrace_return {k q L : ℕ} {x z : ℝ} {s t : Fin k}
    (hq : 4*k*L ≤ q) (hst : s < t) (hdiv : t.val - s.val ∣ L)
    (hrep : rawTrace k q x z s = rawTrace k q x z t) :
    ∃ h : ℝ, (k : ℝ)*|h| < 1/4 ∧ ∀ u : Fin k,
      Int.fract ((L : ℝ)*(x + (u : ℝ)*z)) =
        Int.fract (Int.fract ((L : ℝ)*x) + (u : ℝ)*h) := by
  rw [rawTrace_normalize k q x z] at hrep
  obtain ⟨c, -, -, hc⟩ := rawTrace_return ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩ hst hrep
  let v := t.val - s.val
  have hv : 0 < v := Nat.sub_pos_of_lt hst
  have hvR : (v : ℝ) = (t : ℝ) - (s : ℝ) := Nat.cast_sub hst.le
  obtain ⟨w, hw : L = v*w⟩ := hdiv
  let err := (v : ℝ) * Int.fract z - (c : ℝ)
  let h := (w : ℝ)*err
  have hsmall : (q : ℝ) * |err| < 1 := by
    simpa only [abs_mul, Nat.abs_cast, err, hvR] using hc
  have hwL : w ≤ L := hw ▸ Nat.le_mul_of_pos_left w hv
  have hqw : 4*(k : ℝ)*(w : ℝ) ≤ q := by
    exact_mod_cast (Nat.mul_le_mul_left (4*k) hwL).trans hq
  have hunit := (mul_le_mul_of_nonneg_right hqw (abs_nonneg err)).trans_lt hsmall
  have hslow : (k : ℝ)*|h| < 1/4 := by
    rw [show |h| = (w : ℝ)*|err| by simp only [h, abs_mul, Nat.abs_cast]]
    linarith only [hunit]
  let b : ℤ := (L : ℤ)*⌊z⌋ + (w : ℤ)*c
  have hb : (L : ℝ)*z - h = (b : ℝ) := by
    simp only [h, err, b, Int.fract, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [show (L : ℝ) = (v : ℝ)*(w : ℝ) by exact_mod_cast hw]
    ring
  refine ⟨h, hslow, fun u => Int.fract_eq_fract.mpr ⟨⌊(L : ℝ)*x⌋ + (u : ℤ)*b, ?_⟩⟩
  simp only [Int.fract, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  linear_combination (u : ℝ)*hb

/-- A single pair of real intercept and slope vectors for the entire scaled phase word. -/
def AffinePhases (m k L R a d : ℕ) : Prop :=
  ∃ A V : Fin m → ℝ, ∀ t : Fin k, ∀ i,
    Int.fract ((L : ℝ)*phases R (point a d t) i) = A i + (t.val : ℝ)*V i

/-- At any depth covering the physical grid, a short return either has an
injective shell key or gives a single affine real lift in every coordinate.
There is no size restriction on `a` or `d`. -/
theorem shortReturn_injective_or_affinePhases_at {m k q R L U J a d : ℕ}
    (hk : 2 ≤ k) (hR : 2 ≤ R) (hdepth : R^m ≤ 2^J) (hq : 4*k*L ≤ q)
    (hdiv : ∀ v : ℕ, 0 < v → v ≤ U → v ∣ L) (hret : @ShortReturn m k q R a d U) :
    Function.Injective (fun t : Fin k => @shellKey m (slowClockCutsAt k J) L R (point a d t)) ∨
      AffinePhases m k L R a d := by
  classical
  by_cases hI : Function.Injective (fun t : Fin k => @shellKey m (slowClockCutsAt k J) L R (point a d t))
  · exact Or.inl hI
  right
  obtain ⟨s,t,hst,hU,he⟩ := hret
  have hcoords (i : Fin m) : ∃ x z : ℝ, ∀ u : Fin k,
      Int.fract ((L : ℝ)*phases R (point a d u) i) = x + (u : ℝ)*z := by
    have hr : rawTrace k q (phases R a i) (phases R d i) s =
        rawTrace k q (phases R a i) (phases R d i) t := by
      simpa only [rawKey, phases_point, rawTrace] using congrFun he i
    obtain ⟨h, hslow, hlift⟩ := slow_lift_of_rawTrace_return hq hst
      (hdiv _ (Nat.sub_pos_of_lt hst) hU) hr
    let y0 := Int.fract ((L : ℝ)*phases R a i)
    have hphase (u : Fin k) : Int.fract ((L : ℝ)*phases R (point a d u) i) =
        Int.fract (y0 + (u : ℝ)*h) := by
      rw [phases_point]; exact hlift u
    have hgrid (u : Fin k) : ∃ b : ℤ, ((R^m : ℕ) : ℝ)*Int.fract (y0 + (u : ℝ)*h) = b := by
      rw [← hphase]; exact scaled_phase_grid (by omega) i
    have hp : 2 ≤ R^m := hR.trans (Nat.le_self_pow (by have := i.isLt; omega) R)
    rcases slowClock_affine_or_injective_at hk hp hdepth (Int.fract_nonneg _)
      (Int.fract_lt_one _) hslow hgrid with hA | hinj
    · exact ⟨y0, h, fun u => (hphase u).trans (hA u)⟩
    · apply (hI ?_).elim
      intro u w huw
      apply hinj
      change cutTag (slowClockCutsAt k J) _ = cutTag (slowClockCutsAt k J) _
      simpa only [shellKey, hphase] using congrFun huw i
  choose A V hAV using hcoords
  exact ⟨A, V, fun u i => hAV i u⟩

/-- Integer-digit version for the actual deterministic dyadic cut family. -/
theorem shortReturn_injective_or_affineDigits_at {m k q R L U J a d : ℕ}
    (hk : 2 ≤ k) (hR : 2 ≤ R) (hdepth : R^m ≤ 2^J) (hq : 4*k*L ≤ q)
    (hdiv : ∀ v : ℕ, 0 < v → v ≤ U → v ∣ L) (hret : @ShortReturn m k q R a d U) :
    Function.Injective (fun t : Fin k => @shellKey m (slowClockCutsAt k J) L R (point a d t)) ∨
      ∃ A V : Fin m → ℤ, ∀ t : Fin k, ∀ i,
        digi L R (point a d t) i = A i + (t.val : ℤ)*V i := by
  rcases shortReturn_injective_or_affinePhases_at hk hR hdepth hq hdiv hret with hi | ⟨X,Z,hXZ⟩
  · exact Or.inl hi
  right
  let n : Fin k → ℕ := point a d
  let o : Fin k := ⟨0, by omega⟩
  let u : Fin k := ⟨1, by omega⟩
  exact ⟨digi L R (n o), fun i => digi L R (n u) i - digi L R (n o) i,
    digi_affine_of_phases_affine (by omega) hk n (fun i => ⟨X i, Z i, fun t => hXZ t i⟩)⟩

/-- Common small cut set for **all** short-return windows, using the specified
raw width and dyadic base. The window upper bound is unnecessary for this
part of the dichotomy. -/
theorem shortReturn_dichotomy {m k N q R L U e : ℕ} (hk : 2 ≤ k) (hR : 2 ≤ R) (hL : 0 < L)
    (hRe : R = 2^e) (hq : q = L*8*(k+1)^3) (hdiv : ∀ v : ℕ, 0 < v → v ≤ U → v ∣ L) :
    ∃ S : Finset ℝ, S.card ≤ (4*k+1)*(e*m+1)+1 ∧
      ∀ a d, Window k N a d → @ShortReturn m k q R a d U →
        Function.Injective (fun t : Fin k => @shellKey m S L R (point a d t)) ∨
          ∃ A V : Fin m → ℤ, ∀ t : Fin k, ∀ i,
            digi L R (point a d t) i = A i + (t.val : ℤ)*V i := by
  refine ⟨slowClockCutsAt k (e*m), slowClockCutsAt_card_le _ _, fun a d _ hret => ?_⟩
  have hdepth : R^m ≤ 2^(e*m) := by rw [hRe, pow_mul]
  have hcoef : 4*k < 8*(k+1)^3 :=
    (show 4*k < 8*(k+1) by omega).trans_le (Nat.mul_le_mul_left 8 (Nat.le_self_pow (by decide) _))
  have hw : 4*k*L ≤ q := by
    rw [hq, show L*8*(k+1)^3 = (8*(k+1)^3)*L by ring]
    exact (Nat.mul_lt_mul_of_pos_right hcoef hL).le
  exact shortReturn_injective_or_affineDigits_at hk hR hdepth hw hdiv hret

end
end SC138
