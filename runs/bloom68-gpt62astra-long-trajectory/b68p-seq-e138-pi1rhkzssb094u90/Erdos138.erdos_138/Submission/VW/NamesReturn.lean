import Submission.VW.NamesCircle

/-!
# Recovering the unscaled word at a return

For normalized start and slope `(u,v)`, keep both winding tapes, for
`(u,v)` and for `({Q u},{Q v})`. After subtracting the tape contributions,
the *integer* bin word is affine, not merely affine modulo `Q`. Thus two
words with the same tapes differ by an integer affine function. A common
return pair makes that function constant, and a common anchor fixes the
constant. Neither tape count uses `Q`.
-/

namespace VW.NameCount

noncomputable section

private def scaled (q : ℕ) (z : PhasePair) : PhasePair := normal ((q:ℝ)*z.1) ((q:ℝ)*z.2)

/-- Ordinary winding and the carry from the fractional parts of the two
scaled parameters. -/
def returnCode (k q : ℕ) (z : PhasePair) := (wind k z, wind k (scaled q z))

theorem returnCode_cover (k q : ℕ) : Cover (returnCode k q) (circleNameBound k 0 ^ 2) := by
  unfold returnCode
  simpa only [pow_two] using (wind_cover k).pair ((wind_cover k).pull (scaled q))

private def coarseStart (q : ℕ) (z : PhasePair) : ℤ := ⌊(q:ℝ)*z.1⌋
private def coarseStep (q : ℕ) (z : PhasePair) : ℤ := ⌊(q:ℝ)*z.2⌋

private lemma uniform_eq {k : ℕ} (q : ℕ) (z : PhasePair) (t : Fin k) :
    (uniform k q z t : ℤ) = coarseStart q z + (t.val:ℤ)*coarseStep q z +
      (wind k (scaled q z) t:ℤ) - (q:ℤ)*(wind k z t:ℤ) := by
  have hw : (wind k z t : ℤ) = ⌊sample z t⌋ := Int.natCast_floor_eq_floor (sample_nonneg _ _)
  have hc : (wind k (scaled q z) t : ℤ) = ⌊sample (scaled q z) t⌋ :=
    Int.natCast_floor_eq_floor (sample_nonneg _ _)
  have h : (q:ℝ)*Int.fract (sample z t) = sample (scaled q z) t +
      ((coarseStart q z + (t.val:ℤ)*coarseStep q z - (q:ℤ)*(wind k z t:ℤ) : ℤ) : ℝ) := by
    rw [hw]
    simp only [coarseStart, coarseStep, sample, scaled, normal, Int.fract, Int.cast_sub,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  unfold uniform bin
  rw [Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg q) (Int.fract_nonneg _)),
    h, Int.floor_add_intCast, ← hc]
  ring

private lemma uniform_diff {q k : ℕ} {z z' : PhasePair} (h : returnCode k q z = returnCode k q z')
    (t : Fin k) : (uniform k q z t : ℤ) - (uniform k q z' t : ℤ) =
    (coarseStart q z - coarseStart q z') + (t.val:ℤ)*(coarseStep q z - coarseStep q z') := by
  have hw : wind k z t = wind k z' t := congrFun (congrArg Prod.fst h) t
  have hc : wind k (scaled q z) t = wind k (scaled q z') t := congrFun (congrArg Prod.snd h) t
  rw [uniform_eq q z, uniform_eq q z', hw, hc]
  ring

private lemma anchored_affine {k : ℕ} {f g : Fin k → ℕ} {A D : ℤ}
    (hd : ∀ t, (f t:ℤ) - (g t:ℤ) = A + (t.val:ℤ)*D) {a r s : Fin k}
    (hne : r ≠ s) (ha : f a = g a) (hf : f r = f s) (hg : g r = g s) : f = g := by
  have H : A + (r.val:ℤ)*D = A + (s.val:ℤ)*D := by rw [← hd r, ← hd s, hf, hg]
  have H' : ((r.val:ℤ) - s.val)*D = 0 := by linear_combination H
  have hrs : (r.val:ℤ) ≠ (s.val:ℤ) := by exact_mod_cast (Fin.val_inj.not.mpr hne)
  have hD := (mul_eq_zero.mp H').resolve_left (sub_ne_zero.mpr hrs)
  have hA : A = 0 := by simpa [ha, hD] using (hd a).symm
  funext t
  have he : (f t:ℤ) - (g t:ℤ) = 0 := by simpa only [hA,hD,mul_zero,add_zero] using hd t
  exact_mod_cast sub_eq_zero.mp he

/-- The times of the visit and the two return endpoints are arbitrary: the
specified visit need not be one of the endpoints. -/
theorem uniform_eq_of_return {k q : ℕ} {z z' : PhasePair}
    (hc : returnCode k q z = returnCode k q z') {a r s : Fin k} (hne : r ≠ s)
    (ha : uniform k q z a = uniform k q z' a) (hr : uniform k q z r = uniform k q z s)
    (hr' : uniform k q z' r = uniform k q z' s) : uniform k q z = uniform k q z' :=
  anchored_affine (uniform_diff hc) hne ha hr hr'

end
end VW.NameCount
