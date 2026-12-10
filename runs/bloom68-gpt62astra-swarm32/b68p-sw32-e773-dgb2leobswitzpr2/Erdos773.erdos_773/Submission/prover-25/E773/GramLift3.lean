import Submission.E773.GramSelection
import Submission.E773.GridModel1
import Submission.E773.GramExpansion8

/-!
# From selected Gram phases to fixed common-grid atoms

The three small-denominator tests apply to `α-c`, `β`, `γ`, **not** to `c`.
`chosenLift` depends only on the atom and its eligibility at the two scales.
The angular row is supplied only afterwards, to `Grid1.model`. The exact
physical identity is on all of `ℤ²`, including the complement of the gate.
-/

namespace E773.GramLift3

noncomputable section
open GramElim Grid1

/-- A signed numerator, positive bounded conductor, and an actual real error. -/
structure MajorWitness (Q : ℕ) (ε : ℝ) (t : T) where
  den : ℕ
  num : ℤ
  err : ℝ
  den_pos : 0 < den
  den_le : den ≤ Q
  eqn : t = ↑((num : ℝ) / den + err)
  err_le : |err| ≤ ε

/-- Use f265 at the conductor supplied by `Maj`. Dividing its raw residual by
that same positive conductor recovers the original normalized error budget. -/
def majorWitness {Q : ℕ} {ε : ℝ} {t : T} (h : Maj Q ε t) : MajorWitness Q ε t :=
  Classical.choice (by
    obtain ⟨q, hq, hqQ, hres⟩ := h
    obtain ⟨a, g, he, hg⟩ := torus_decompose hq hres
    exact ⟨⟨q, a, g, hq, hqQ, he, by
      rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne')] at hg⟩⟩)

namespace MajorWitness
variable {Q : ℕ} {ε : ℝ} {t : T} (w : MajorWitness Q ε t)

def rat : T := ↑((w.num : ℝ) / w.den)

theorem split : t = w.rat + (w.err : T) := by
  simpa only [rat, AddCircle.coe_add] using w.eqn

theorem kills_rat : (w.den : ℤ) • w.rat = 0 := by
  rw [rat, torus_zsmul_coe, Int.cast_natCast, mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr w.den_pos.ne'), torus_coe_int]

end MajorWitness

/-- Being killed by an integer conductor is preserved by every natural multiple. -/
theorem kills_of_dvd {d q : ℕ} {t : T} (hd : d ∣ q) (ht : (d : ℤ) • t = 0) :
    (q : ℤ) • t = 0 := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.cast_mul, mul_comm, mul_smul, ht, smul_zero]

/-- f301 eligibility with the candidate's common exponent for both tests. -/
abbrev EligibleAt (M N : ℕ) (p : PlanarAtom) : Prop :=
  Eligible (M^220) (M^220) ((M : ℝ)^220 / (N : ℝ)^2) ((M : ℝ)^220 / N) p

/-- Coefficient-by-coefficient identity. It is separate from torsion and size
bounds, since the physical phase identity is pure algebra. -/
structure Represents (p : PlanarAtom) (u : Lift) : Prop where
  rad : u.rad = p.c
  ani : p.ani = u.quad + (u.sm.quad : T)
  linX : p.β = u.linX + (u.sm.linX : T)
  linY : p.γ = u.linY + (u.sm.linY : T)

/-- The full quantitative specification of one selected lift. -/
structure Selected (M N : ℕ) (p : PlanarAtom) (u : Lift) : Prop extends Represents p u where
  den_pos : 0 < u.den
  den_le : u.den ≤ M^660
  rational : rationalOk u
  smooth : smoothOk N ((M : ℝ)^220) u.sm

private def assemble {Q₂ Q₁ : ℕ} {ε₂ ε₁ : ℝ} (p : PlanarAtom)
    (a : MajorWitness Q₂ ε₂ p.ani) (b : MajorWitness Q₁ ε₁ p.β) (c : MajorWitness Q₁ ε₁ p.γ) : Lift :=
  ⟨p.c, a.den * b.den * c.den, a.rat, b.rat, c.rat, ⟨a.err, b.err, c.err⟩⟩

/-- One fixed lift: no frame, row index, second atom, or radial witness enters
this choice. In particular the unapproximated radial coordinate is exactly `p.c`. -/
def chosenLift {M N : ℕ} {p : PlanarAtom} (h : EligibleAt M N p) : Lift :=
  assemble p (majorWitness h.1) (majorWitness h.2.1) (majorWitness h.2.2)

theorem chosen_spec {M N : ℕ} {p : PlanarAtom} (h : EligibleAt M N p) :
    Selected M N p (chosenLift h) := by
  let a := majorWitness h.1
  let b := majorWitness h.2.1
  let c := majorWitness h.2.2
  change Selected M N p (assemble p a b c)
  refine ⟨⟨rfl, a.split, b.split, c.split⟩, ?_, ?_, ?_, a.err_le, b.err_le, c.err_le⟩
  · exact Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos
  · calc
      a.den * b.den * c.den ≤ M^220 * M^220 * M^220 :=
        Nat.mul_le_mul (Nat.mul_le_mul a.den_le b.den_le) c.den_le
      _ = M^660 := by rw [← pow_add, ← pow_add]
  · exact ⟨kills_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) a.kills_rat,
      kills_of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) b.kills_rat,
      kills_of_dvd (dvd_mul_left _ _) c.kills_rat⟩

/-- No phase comparison estimate: this is equality in the unit additive circle. -/
theorem Represents.physicalPhase_eq {p : PlanarAtom} {u : Lift} (h : Represents p u) (z : Ang) :
    physicalPhase u z = (z.1^2 • p.α + z.1 • p.β) + (z.2^2 • p.c + z.2 • p.γ) := by
  have ha : p.α = (u.quad + (u.sm.quad : T)) + p.c := sub_eq_iff_eq_add.mp h.ani
  simp only [physicalPhase, rotRatPhase, evalSm, gToReal, gNorm, h.rad, ha, h.linX, h.linY,
    add_zsmul, smul_add, torus_zsmul_coe, Int.cast_pow, AddCircle.coe_add]
  rw [mul_comm u.sm.quad, mul_comm u.sm.linX, mul_comm u.sm.linY]
  abel

/-- The two scalar chirps have coordinates `(α,β)` and `(c,γ)`, respectively. -/
theorem Represents.char_physicalPhase_eq {p : PlanarAtom} {u : Lift} (h : Represents p u) (z : Ang) :
    char1 (physicalPhase u z) = chirp p.α p.β z.1 * chirp p.c p.γ z.2 := by
  rw [h.physicalPhase_eq, char1, chirp, chirp, e, e, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- Exact identity to f358's original gated product. In particular an off-gate
input contributes complex zero on both sides, without restrictions on `N`. -/
theorem Represents.physical_eq_atom {p : PlanarAtom} {u : Lift} (h : Represents p u) (N : ℕ) :
    physical N u = GramExpansion8.atom N p.α p.c p.β p.γ := by
  classical
  funext z
  simp only [physical, GramExpansion8.atom, pos, Finset.mem_Icc, Int.lt_iff_add_one_le,
    zero_add, h.char_physicalPhase_eq]

theorem chosen_physicalPhase {M N : ℕ} {p : PlanarAtom} (h : EligibleAt M N p) (z : Ang) :
    physicalPhase (chosenLift h) z = (z.1^2 • p.α + z.1 • p.β) + (z.2^2 • p.c + z.2 • p.γ) :=
  (chosen_spec h).toRepresents.physicalPhase_eq z

theorem chosen_physical {M N : ℕ} {p : PlanarAtom} (h : EligibleAt M N p) :
    physical N (chosenLift h) = GramExpansion8.atom N p.α p.c p.β p.γ :=
  (chosen_spec h).toRepresents.physical_eq_atom N

/-- Selection is made outside the angular function. Ineligible atoms are absent. -/
def selectedModel (M N : ℕ) (p : PlanarAtom) : Ang → Ang → ℂ := by
  classical
  exact if h : EligibleAt M N p then model N (chosenLift h) else fun _ _ => 0

theorem selectedModel_of_eligible {M N : ℕ} {p : PlanarAtom} (h : EligibleAt M N p) :
    selectedModel M N p = model N (chosenLift h) := by simp [selectedModel, h]

theorem selectedModel_of_ineligible {M N : ℕ} {p : PlanarAtom} (h : ¬ EligibleAt M N p) :
    selectedModel M N p = fun _ _ => 0 := by simp [selectedModel, h]

/- ## Transport without changing any chosen small real error -/

namespace MajorWitness
variable {Q : ℕ} {ε : ℝ} {t : T} (w : MajorWitness Q ε t)

/-- Scale a signed numerator when passing to a multiple of its conductor. -/
def numAt (q : ℕ) : ℤ := w.num * (q / w.den : ℕ)

theorem fraction_at {q : ℕ} (hq : 0 < q) (hd : w.den ∣ q) :
    ((w.numAt q : ℤ) : ℝ) / q = (w.num : ℝ) / w.den := by
  obtain ⟨k, rfl⟩ := hd
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left hq).ne'
  simp only [numAt, Nat.mul_div_cancel_left _ w.den_pos, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul, mul_div_mul_right _ _ hk]

theorem eqn_at {q : ℕ} (hq : 0 < q) (hd : w.den ∣ q) :
    t = ↑(((w.numAt q : ℤ) : ℝ) / q + w.err) := by
  rw [w.fraction_at hq hd]
  exact w.eqn

theorem zsmul_at {q : ℕ} (hq : 0 < q) (hd : w.den ∣ q) :
    (q : ℤ) • t = ↑((q : ℝ) * w.err) := torus_zsmul_decompose hq (w.eqn_at hq hd)

end MajorWitness

/-- The least period for the two already fixed atom denominators (before a radial test). -/
def pairPeriod (u v : Lift) : ℕ := Nat.lcm u.den v.den

theorem pairPeriod_bounds {M N : ℕ} {p p' : PlanarAtom} {u v : Lift}
    (hu : Selected M N p u) (hv : Selected M N p' v) :
    0 < pairPeriod u v ∧ pairPeriod u v ≤ M^1320 := by
  refine ⟨Nat.lcm_pos hu.den_pos hv.den_pos, ?_⟩
  calc
    _ ≤ u.den * v.den := Nat.lcm_le_mul hu.den_pos hv.den_pos
    _ ≤ M^660 * M^660 := Nat.mul_le_mul hu.den_le hv.den_le
    _ = M^1320 := by rw [← pow_add]

/-- Change only the conductor, never the torsion or the real coefficient. -/
def withDen (u : Lift) (q : ℕ) : Lift := {u with den := q}

theorem rationalOk_withDen {u : Lift} (hu : rationalOk u) {q : ℕ} (hd : u.den ∣ q) :
    rationalOk (withDen u q) :=
  ⟨kills_of_dvd hd hu.1, kills_of_dvd hd hu.2.1, kills_of_dvd hd hu.2.2⟩

theorem represents_withDen {p : PlanarAtom} {u : Lift} (hu : Represents p u) (q : ℕ) :
    Represents p (withDen u q) := ⟨hu.rad, hu.ani, hu.linX, hu.linY⟩

theorem physical_withDen (N : ℕ) (u : Lift) (q : ℕ) :
    physical N (withDen u q) = physical N u := rfl

theorem modelPhase_withDen {u : Lift} (hu : rationalOk u) {q : ℕ} (hd : u.den ∣ q)
    {b : Ang} (hb : IsCoprime (gNorm b) (q : ℤ)) (z : Ang) :
    modelPhase (withDen u q) b z = modelPhase u b z := by
  have hr := rotRatPhase_congr hu.1 hu.2.1 hu.2.2 (rotResidue_restrict hb (Nat.cast_dvd_cast hd) z)
  simp only [modelPhase, withDen, ← hr]

/-- On rows good for the multiple, the *gated* models agree. No assertion of
unconditional equality of models: the larger conductor can introduce bad rows. -/
theorem model_withDen_of_good (N : ℕ) {u : Lift} (hu : rationalOk u) {q : ℕ}
    (hd : u.den ∣ q) {b : Ang} (hb : IsCoprime (gNorm b) (q : ℤ)) :
    model N (withDen u q) b = model N u b := by
  classical
  have hb' := hb.of_isCoprime_of_dvd_right (Nat.cast_dvd_cast (α := ℤ) hd)
  funext z
  simp only [model, modelPhase_withDen hu hd hb, show (withDen u q).den = q from rfl, hb, hb', true_and]

theorem model_withDen (N : ℕ) {u : Lift} (hu : rationalOk u) {q : ℕ} (hd : u.den ∣ q) (b z : Ang) :
    model N (withDen u q) b z = if IsCoprime (gNorm b) (q : ℤ) then model N u b z else 0 := by
  classical
  by_cases hb : IsCoprime (gNorm b) (q : ℤ)
  · rw [if_pos hb, model_withDen_of_good N hu hd hb]
  · simp [model, withDen, hb]

private theorem exists_num_of_killed {q : ℕ} (hq : 0 < q) {t : T} (h : (q : ℤ) • t = 0) :
    ∃ a : ℤ, t = ↑((a : ℝ) / q) := by
  obtain ⟨a, g, he, hg⟩ := torus_decompose hq (show ‖(q : ℤ) • t‖ ≤ 0 by simp [h])
  have hg0 : g = 0 := abs_nonpos_iff.mp (by simpa only [zero_div] using hg)
  exact ⟨a, by simpa only [hg0, add_zero] using he⟩

/-- Write all three already fixed rational components over any common multiple.
No new residual is chosen. -/
theorem rational_numerators_at {u : Lift} (hu : rationalOk u) {q : ℕ} (hq : 0 < q) (hd : u.den ∣ q) :
    ∃ a b c : ℤ, u.quad = ↑((a : ℝ) / q) ∧ u.linX = ↑((b : ℝ) / q) ∧ u.linY = ↑((c : ℝ) / q) := by
  obtain ⟨a, ha⟩ := exists_num_of_killed hq (kills_of_dvd hd hu.1)
  obtain ⟨b, hb⟩ := exists_num_of_killed hq (kills_of_dvd hd hu.2.1)
  obtain ⟨c, hc⟩ := exists_num_of_killed hq (kills_of_dvd hd hu.2.2)
  exact ⟨a, b, c, ha, hb, hc⟩

/- ## One additional conductor for a coherent radial difference -/

abbrev CoherentAt (M N : ℕ) (p p' : PlanarAtom) : Prop :=
  Maj (M^3000) ((M : ℝ)^3000 / (N : ℝ)^2) (p.c - p'.c)

/-- Pair-local comparison data. Only the *difference* of radial coordinates
has a small real error. Neither individual radial coordinate needs to be major. -/
structure PairData (Q : ℕ) (ε : ℝ) (bound : ℕ) (u v : Lift) where
  extra : MajorWitness Q ε (u.rad - v.rad)
  den : ℕ
  den_eq : den = Nat.lcm (pairPeriod u v) extra.den
  den_pos : 0 < den
  den_le : den ≤ bound
  left_dvd : u.den ∣ den
  right_dvd : v.den ∣ den
  extra_dvd : extra.den ∣ den

/-- Pair-local comparison data at the candidate scales. -/
abbrev CoherentData (M N : ℕ) (u v : Lift) :=
  PairData (M^3000) ((M : ℝ)^3000 / (N : ℝ)^2) (M^4320) u v

def coherentData {M N : ℕ} {p p' : PlanarAtom} (h : EligibleAt M N p) (h' : EligibleAt M N p')
    (hc : CoherentAt M N p p') : CoherentData M N (chosenLift h) (chosenLift h') := by
  let u := chosenLift h
  let v := chosenLift h'
  let w := majorWitness hc
  obtain ⟨hP, hPle⟩ := pairPeriod_bounds (chosen_spec h) (chosen_spec h')
  let P := pairPeriod u v
  have hleft : u.den ∣ P := Nat.dvd_lcm_left ..
  have hright : v.den ∣ P := Nat.dvd_lcm_right ..
  refine ⟨w, P.lcm w.den, rfl, Nat.lcm_pos hP w.den_pos, ?_,
    hleft.trans (Nat.dvd_lcm_left ..), hright.trans (Nat.dvd_lcm_left ..), Nat.dvd_lcm_right ..⟩
  calc
    P.lcm w.den ≤ P * w.den := Nat.lcm_le_mul hP w.den_pos
    _ ≤ M^1320 * M^3000 := Nat.mul_le_mul hPle w.den_le
    _ = M^4320 := by rw [← pow_add]

namespace CoherentData
variable {M N : ℕ} {u v : Lift} (s : CoherentData M N u v)

/-- The exact signed split, rational annihilation and normalized small error
all persist at the same multiple as the two atom phases. -/
theorem radial_at {q : ℕ} (hq : 0 < q) (hd : s.den ∣ q) :
    u.rad - v.rad = ↑(((s.extra.numAt q : ℤ) : ℝ) / q + s.extra.err) ∧
    (q : ℤ) • s.extra.rat = 0 ∧ (q : ℤ) • (u.rad - v.rad) = ↑((q : ℝ) * s.extra.err) ∧
    |s.extra.err| ≤ (M : ℝ)^3000 / (N : ℝ)^2 :=
  ⟨s.extra.eqn_at hq (s.extra_dvd.trans hd), kills_of_dvd (s.extra_dvd.trans hd) s.extra.kills_rat,
    s.extra.zsmul_at hq (s.extra_dvd.trans hd), s.extra.err_le⟩

/-- The two model transports use their *own* row; good means coprime to `q`. -/
theorem models_at (hu : rationalOk u) (hv : rationalOk v) {q : ℕ} (hd : s.den ∣ q)
    {b c : Ang} (hb : IsCoprime (gNorm b) (q : ℤ)) (hc : IsCoprime (gNorm c) (q : ℤ)) :
    model N (withDen u q) b = model N u b ∧ model N (withDen v q) c = model N v c :=
  ⟨model_withDen_of_good N hu (s.left_dvd.trans hd) hb,
    model_withDen_of_good N hv (s.right_dvd.trans hd) hc⟩

end CoherentData

/-- Unbundled coherent comparison interface: one actual common period and a
radial `torsion + real` witness. The lifts on the left are still the fixed
ones used at every angular index, not reselected for the pair. -/
theorem exists_common {M N : ℕ} {p p' : PlanarAtom} (h : EligibleAt M N p) (h' : EligibleAt M N p')
    (hc : CoherentAt M N p p') :
    ∃ q : ℕ, 0 < q ∧ q ≤ M^4320 ∧ (chosenLift h).den ∣ q ∧ (chosenLift h').den ∣ q ∧
      ∃ (r : T) (g : ℝ), (chosenLift h).rad - (chosenLift h').rad = r + (g : T) ∧
        (q : ℤ) • r = 0 ∧ |g| ≤ (M : ℝ)^3000 / (N : ℝ)^2 := by
  let s := coherentData h h' hc
  exact ⟨s.den, s.den_pos, s.den_le, s.left_dvd, s.right_dvd, s.extra.rat, s.extra.err,
    s.extra.split, kills_of_dvd s.extra_dvd s.extra.kills_rat, s.extra.err_le⟩

/-- The singleton/mean uses the same argument with only one atom conductor. -/
theorem exists_single_common {M N : ℕ} {p : PlanarAtom} (h : EligibleAt M N p)
    (hc : Maj (M^3000) ((M : ℝ)^3000 / (N : ℝ)^2) p.c) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M^3660 ∧ (chosenLift h).den ∣ q ∧
      ∃ (r : T) (g : ℝ), (chosenLift h).rad = r + (g : T) ∧
        (q : ℤ) • r = 0 ∧ |g| ≤ (M : ℝ)^3000 / (N : ℝ)^2 := by
  let w := majorWitness hc
  let u := chosenLift h
  let q := Nat.lcm u.den w.den
  have hu := chosen_spec h
  refine ⟨q, Nat.lcm_pos hu.den_pos w.den_pos, ?_, Nat.dvd_lcm_left .., w.rat, w.err,
    w.split, kills_of_dvd (Nat.dvd_lcm_right ..) w.kills_rat, w.err_le⟩
  calc
    q ≤ u.den * w.den := Nat.lcm_le_mul hu.den_pos w.den_pos
    _ ≤ M^660 * M^3000 := Nat.mul_le_mul hu.den_le w.den_le
    _ = M^3660 := by rw [← pow_add]

end
end E773.GramLift3
