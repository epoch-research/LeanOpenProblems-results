import Submission.B3Upper4EnergyBound
import Submission.BoseResults

/-!
# Unconditional upper constant four for B₃ sets

We choose the smoothing length `H = m*k^2`, where `m` is a fixed positive
integer and `k = f(N,3)`.  The existing elementary bound `k^3 ≤ 18N` makes
`H/N` negligible when `k` is sufficiently large.  This avoids real-power
rounding in the finite argument.
-/

open Filter Finset Topology

namespace B3Upper4

set_option maxHeartbeats 2000000

/-- A convenient one-parameter consequence of the smoothed inequality. -/
theorem finite_parameter_bound {N m : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Icc 1 N) (h : BoseCounting.IsBr A 3)
    (hm : 0 < m) (hk : 0 < A.card) :
    m * A.card^3 ≤ (2*N + m*A.card^2) * (2*m+4) := by
  let k := A.card
  have hk' : 0 < k := hk
  have hfin := finite_smoothing hsub h (m*k^2)
  have hfac : 0 < m*k^4 := by positivity
  have hmul : (m*k^4)*(m*k^4) ≤
      (m*k^4)*((2*N+m*k^2)*(2*m*k+2*k+2)) := by
    calc
      _ = k^4*(m*k^2)^2 := by ring
      _ ≤ (2*N+m*k^2)*(2*k*(m*k^2)^2 + 2*k^3*(m*k^2) + 2*k^2*(m*k^2)) := hfin
      _ = _ := by ring
  have h1 : m*k^4 ≤ (2*N+m*k^2)*(2*m*k+2*k+2) :=
    Nat.le_of_mul_le_mul_left hmul hfac
  have hcoeff : 2*m*k+2*k+2 ≤ (2*m+4)*k := by nlinarith
  have h2 := h1.trans (Nat.mul_le_mul_left (2*N+m*k^2) hcoeff)
  have hmul2 : (m*k^3)*k ≤ ((2*N+m*k^2)*(2*m+4))*k := by
    calc
      _ = m*k^4 := by ring
      _ ≤ (2*N+m*k^2)*((2*m+4)*k) := h2
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hmul2 hk'

/-- Existing elementary unordered-sum counting, specialized to triples. -/
theorem f_cube_le_eighteen (N : ℕ) : (Erdos241.f N 3)^3 ≤ 18*N := by
  have h := BoseGeneralUpper.f_power_bound (r := 3) (by decide) N
  norm_num at h
  exact_mod_cast h

/-- For a fixed `m`, once the extremal cardinality is at least `18m²`, the
leading constant is at most `4 + 14/m`, in a fully integral form. -/
theorem f_parameter_finite_bound {N m : ℕ} (hm : 0 < m)
    (hlarge : 18*m^2 ≤ Erdos241.f N 3) :
    m*(Erdos241.f N 3)^3 ≤ (4*m+14)*N := by
  let k := Erdos241.f N 3
  have hk : 0 < k := by
    have hp : 0 < 18*m^2 := by positivity
    omega
  have hsmall : m^2*k^2 ≤ N := by
    have ha := Nat.mul_le_mul_right (k^2) hlarge
    have hb := f_cube_le_eighteen N
    change k^3 ≤ 18*N at hb
    nlinarith [ha,hb]
  obtain ⟨A,hsub,hb,hcard⟩ := BoseCounting.f_attained N 3
  have hbase : m*k^3 ≤ (2*N+m*k^2)*(2*m+4) := by
    have hb' := finite_parameter_bound hsub hb hm (by simpa [hcard] using hk)
    simpa only [hcard] using hb'
  have hx : m*(2*N+m*k^2) ≤ (2*m+1)*N := by nlinarith [hsmall]
  have hmul1 := Nat.mul_le_mul_left m hbase
  have hmul2 := Nat.mul_le_mul_right (2*m+4) hx
  have hlarge' : m*(m*k^3) ≤ m*((4*m+14)*N) := by
    calc
      _ ≤ m*((2*N+m*k^2)*(2*m+4)) := hmul1
      _ = (m*(2*N+m*k^2))*(2*m+4) := by ring
      _ ≤ ((2*m+1)*N)*(2*m+4) := hmul2
      _ = (4*m^2+10*m+4)*N := by ring
      _ ≤ (4*m^2+14*m)*N := Nat.mul_le_mul_right N (by nlinarith)
      _ = m*((4*m+14)*N) := by ring
  exact Nat.le_of_mul_le_mul_left hlarge' hm

/-- The extremal cardinality tends to infinity; only the existing
unconditional Bertrand/Bose–Chowla lower bound is used here. -/
theorem eventually_f_ge (M : ℕ) : ∀ᶠ N : ℕ in atTop, M ≤ Erdos241.f N 3 := by
  filter_upwards [eventually_ge_atTop ((2*M)^3+1)] with N hN
  have hNpos : 0 < N := by omega
  have hlow := BoseAsymptotic.lt_twice_f_pow (r := 3) (by decide) hNpos
  by_contra hn
  have hle : 2 * Erdos241.f N 3 ≤ 2*M := by omega
  have hpow := Nat.pow_le_pow_left hle 3
  omega


/-- A purely numerical threshold for the parameter bound: no occurrence of
`f` remains in the hypotheses. -/
theorem f_explicit_parameter_bound {N m : ℕ} (hm : 0 < m)
    (hN : (36*m^2)^3 + 1 ≤ N) :
    m*(Erdos241.f N 3)^3 ≤ (4*m+14)*N := by
  apply f_parameter_finite_bound hm
  have hNpos : 0 < N := by omega
  have hlow := BoseAsymptotic.lt_twice_f_pow (r := 3) (by decide) hNpos
  by_contra hn
  have hle : 2 * Erdos241.f N 3 ≤ 36*m^2 := by omega
  have hpow := Nat.pow_le_pow_left hle 3
  omega

/-- Any real number strictly above 4 eventually bounds `f(N,3)^3 / N`. -/
theorem eventually_cube_ratio_le_four_add (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (Erdos241.f N 3 : ℝ)^3 / (N : ℝ) ≤ 4 + ε := by
  obtain ⟨m, hmgt⟩ := exists_nat_gt ((14 : ℝ)/ε)
  have hmRpos : (0 : ℝ) < m := lt_trans (div_pos (by norm_num) hε) hmgt
  have hmpos : 0 < m := by exact_mod_cast hmRpos
  have hmε : (14 : ℝ) < (m : ℝ)*ε := (div_lt_iff₀ hε).mp hmgt
  filter_upwards [eventually_f_ge (18*m^2), eventually_ge_atTop 1] with N hlarge hN
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnat := f_parameter_finite_bound hmpos hlarge
  have hreal : (m : ℝ) * (Erdos241.f N 3 : ℝ)^3 ≤ (4*(m : ℝ)+14)*(N : ℝ) := by
    exact_mod_cast hnat
  have hcoeff : (4*(m : ℝ)+14) ≤ (m : ℝ)*(4+ε) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff hNreal.le
  have hcancel : (m : ℝ)*(Erdos241.f N 3 : ℝ)^3 ≤
      (m : ℝ)*((4+ε)*(N : ℝ)) := by nlinarith [hreal,hmul]
  have hbound := le_of_mul_le_mul_left hcancel hmRpos
  exact (div_le_iff₀ hNreal).2 hbound

/-- The cube-normalized extremal function from the exact specification. -/
noncomputable def cubeRatio (N : ℕ) : ℝ :=
  (Erdos241.f N 3 : ℝ)^3 / (N : ℝ)

/-- Unconditional upper bound for the real limit superior. -/
theorem limsup_cube_ratio_le_four : Filter.limsup cubeRatio atTop ≤ (4 : ℝ) := by
  have hco : IsCoboundedUnder (· ≤ ·) atTop cubeRatio := by
    apply IsCoboundedUnder.of_frequently_ge (a := (0 : ℝ))
    apply (Filter.Eventually.of_forall ?_).frequently
    intro N
    dsimp [cubeRatio]
    exact div_nonneg (by positivity) (by positivity)
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le hco
  simpa only [cubeRatio] using eventually_cube_ratio_le_four_add ε hε

/-- Real cube root of 4. -/
noncomputable def upperConstantFour : ℝ := (4 : ℝ)^((1 : ℝ)/3)

lemma upperConstantFour_nonneg : 0 ≤ upperConstantFour := by
  exact Real.rpow_nonneg (by norm_num) _

lemma upperConstantFour_pow : upperConstantFour^3 = 4 := by
  simpa only [upperConstantFour, one_div, Nat.cast_ofNat] using
    (Real.rpow_inv_natCast_pow (x := (4 : ℝ)) (n := 3) (by norm_num) (by decide))

/-- Any real number strictly above the cube root of 4 eventually bounds the
normalization of the original Erdős 241 statement. -/
theorem eventually_ratio_le_root_four_add (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (Erdos241.f N 3 : ℝ) / BoseAsymptotic.scale 3 N ≤ upperConstantFour + ε := by
  have hroot0 : 0 ≤ upperConstantFour := upperConstantFour_nonneg
  have hstrict : (4 : ℝ) < (upperConstantFour + ε)^3 := by
    have hp := pow_lt_pow_left₀ (show upperConstantFour < upperConstantFour + ε by linarith)
      hroot0 (n := 3) (by decide)
    simpa [upperConstantFour_pow] using hp
  let δ : ℝ := ((upperConstantFour + ε)^3 - 4)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  filter_upwards [eventually_cube_ratio_le_four_add δ hδ, eventually_ge_atTop 1] with N hcube hN
  have hscale : 0 < BoseAsymptotic.scale 3 N := BoseAsymptotic.scale_pos (by omega)
  have hpow : ((Erdos241.f N 3 : ℝ) / BoseAsymptotic.scale 3 N)^3 ≤
      (upperConstantFour + ε)^3 := by
    rw [div_pow, BoseAsymptotic.scale_pow 3 N (by decide)]
    dsimp [δ] at hcube
    linarith
  exact (pow_le_pow_iff_left₀ (div_nonneg (by positivity) hscale.le)
    (by linarith : 0 ≤ upperConstantFour + ε) (by decide : 3 ≠ 0)).mp hpow

/-- The original normalized extremal function has limsup at most the real
cube root of 4, unconditionally. -/
theorem limsup_ratio_le_root_four :
    Filter.limsup (fun N : ℕ =>
      (Erdos241.f N 3 : ℝ) / BoseAsymptotic.scale 3 N) atTop ≤ upperConstantFour := by
  have hco : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ =>
      (Erdos241.f N 3 : ℝ) / BoseAsymptotic.scale 3 N) := by
    apply IsCoboundedUnder.of_frequently_ge (a := (0 : ℝ))
    apply (Filter.Eventually.of_forall ?_).frequently
    intro N
    exact div_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le hco
  exact eventually_ratio_le_root_four_add ε hε


/-- The cube bound with the definition expanded, as a statement directly
about the original `Erdos241.f`. -/
theorem limsup_f_cubed_div_N :
    Filter.limsup (fun N : ℕ => (Erdos241.f N 3 : ℝ)^3 / (N : ℝ)) atTop ≤ (4 : ℝ) :=
  limsup_cube_ratio_le_four

/-- The result stated using the audited public normalization. -/
theorem limsup_boseResults_tripleRatio_le :
    Filter.limsup BoseResults.tripleRatio atTop ≤ (4 : ℝ)^((1 : ℝ)/3) := by
  change Filter.limsup (fun N : ℕ =>
    (Erdos241.f N 3 : ℝ) / BoseAsymptotic.scale 3 N) atTop ≤ upperConstantFour
  exact limsup_ratio_le_root_four

#print axioms finite_parameter_bound
#print axioms f_cube_le_eighteen
#print axioms f_parameter_finite_bound
#print axioms f_explicit_parameter_bound
#print axioms eventually_f_ge
#print axioms eventually_cube_ratio_le_four_add
#print axioms limsup_cube_ratio_le_four
#print axioms limsup_ratio_le_root_four
#print axioms limsup_f_cubed_div_N
#print axioms limsup_boseResults_tripleRatio_le

end B3Upper4
