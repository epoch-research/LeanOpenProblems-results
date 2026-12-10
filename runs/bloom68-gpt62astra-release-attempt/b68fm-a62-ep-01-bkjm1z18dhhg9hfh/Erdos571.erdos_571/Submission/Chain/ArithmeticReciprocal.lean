import Submission.TuranCone.PathSeed
import Submission.TuranCone.Reduction

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Splitting the reciprocal excess; the endpoint-rooted path case -/
namespace SC.Arithmetic
open Filter TuranCone TuranTheta

/-- Write the reciprocal excess `ρ/(ρ-1)` as an integer `k ≥ 2` or as
`k + u/v` with the *reduced*, strictly proper positive fraction `u/v`.
In particular `ρ=2` is included in the integral branch. -/
theorem reciprocal_split (ρ : ℚ) (lo : 1 < ρ) (hi : ρ ≤ 2) :
    ∃ k : ℕ, 2 ≤ k ∧ (ρ/(ρ-1) = k ∨ ∃ u v : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧
      ρ/(ρ-1) = (k:ℚ) + (u:ℚ)/v) := by
  let x := ρ/(ρ-1)
  have hx : 2 ≤ x := (le_div_iff₀ (sub_pos.mpr lo)).mpr (by linarith)
  let k := ⌊x⌋₊
  refine ⟨k, Nat.le_floor (by simpa using hx), ?_⟩
  have hk : (k : ℚ) ≤ x := Nat.floor_le (by linarith)
  rcases hk.eq_or_lt with he | hlt
  · exact .inl he.symm
  right
  let f := x-k
  have hf : 0 < f := sub_pos.mpr hlt
  have hf' : f < 1 := by dsimp only [f]; linarith [Nat.lt_floor_add_one x]
  have hn := (Rat.num_pos.mpr hf).le
  have habs : (f.num.natAbs : ℚ) = (f.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z:ℚ)) (Int.natAbs_of_nonneg hn)
  have hdiv : (f.num.natAbs:ℚ)/f.den = f := by rw [habs, Rat.num_div_den]
  have hden : (0 : ℚ) < f.den := by exact_mod_cast f.pos
  have hnum : (0 : ℚ) < f.num.natAbs := by rw [habs]; exact_mod_cast Rat.num_pos.mpr hf
  have hlt' := (div_lt_iff₀ hden).mp (hdiv.trans_lt hf')
  have huv : (f.num.natAbs:ℚ) < f.den := by simpa only [one_mul] using hlt'
  refine ⟨f.num.natAbs, f.den, Nat.cast_pos.mp hnum, Nat.cast_lt.mp huv, f.reduced, ?_⟩
  rw [hdiv]; change x = (k:ℚ) + (x-k); ring

/-- Return from a reciprocal excess to the originally requested rooted density. -/
theorem undo_reciprocal {ρ : ℚ} (lo : 1 < ρ) : 1/(1-1/(ρ/(ρ-1))) = ρ := by
  have hρ : ρ ≠ 0 := by linarith
  have e : 1-1/(ρ/(ρ-1)) = 1/ρ := by rw [one_div_div]; field_simp; ring
  rw [e, one_div_one_div]

/-- Package the three existing ordinary path-power inputs as a `RootedSeed`.
The lower bound is not a hypothesis; the template has exactly `m+2` edges. -/
theorem path_seed (m : ℕ) : RootedSeed (((m:ℚ)+2)/(m+1)) := by
  refine ⟨2, m+1, m+2, Nat.zero_lt_succ _, ?_, rootedPath m, pathSide m, ?_⟩
  · push_cast; field_simp
  · filter_upwards [eventually_ge_atTop 2] with t ht
    refine ⟨path_proper m t, path_preconnected m t (by omega), ?_⟩
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using
      path_upper m t ht

theorem integral_seed (k : ℕ) (hk : 2 ≤ k) : RootedSeed (1/(1-1/(k:ℚ))) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, k=m+2 := ⟨k-2, by omega⟩
  have e : 1 - 1/((m:ℚ)+2) = ((m:ℚ)+1)/(m+2) := by field_simp; ring
  simpa only [Nat.cast_add, Nat.cast_ofNat, e, one_div_div] using (show
    RootedSeed (((m:ℚ)+2)/(m+1)) from path_seed m)

end SC.Arithmetic
