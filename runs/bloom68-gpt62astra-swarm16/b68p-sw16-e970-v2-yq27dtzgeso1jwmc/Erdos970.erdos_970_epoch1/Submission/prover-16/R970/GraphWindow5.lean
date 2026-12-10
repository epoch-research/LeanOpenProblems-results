import Submission.R970.GraphCylinder5

/-!
# Siegel–Walfisz windows for the per-cofactor graph count

`DyadicSW` is the input theorem, not an axiom. `eventually_window` applies it to
all the joint moduli `b*d` at the caller's already chosen f299 level. Its
threshold is uniform in the modulus parameters, reduced class and endpoints.
-/

namespace Erdos970.GraphWindow5

open Filter Finset Real GraphCylinder5 GraphEuler5.F299

noncomputable section

/-- The common dyadic half-open interval statement of SW, in raw card form. -/
abbrev DyadicSW : Prop :=
  ∀ A C : ℝ, 0 < A → 0 < C → ∀ᶠ R : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (log R) ^ C →
    ∀ a : ZMod q, IsUnit a → ∀ u v : ℝ, R ≤ u → u ≤ v → v ≤ 2 * R →
      |(((Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card : ℝ) -
        (∫ t in u..v, 1 / log t) / q.totient| ≤ R / (log R) ^ A

/-- Primes in the real window `(u,v]` for nonnegative endpoints. -/
def primesIoc (u v : ℝ) : Finset ℕ := (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime

/-- Primes in the opposite half-open window `[u,v)` (ceilings, not floors). -/
def primesIco (u v : ℝ) : Finset ℕ := (Ico ⌈u⌉₊ ⌈v⌉₊).filter Nat.Prime

theorem mem_primesIoc {p : ℕ} {u v : ℝ} (hu : 0 ≤ u) :
    p ∈ primesIoc u v ↔ p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v := by
  rw [primesIoc, mem_filter, ← Nat.cast_mem_Ioc_iff' hu, Set.mem_Ioc, and_comm]

theorem mem_primesIco {p : ℕ} {u v : ℝ} :
    p ∈ primesIco u v ↔ p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < v := by
  rw [primesIco, mem_filter, ← Nat.cast_mem_Ico_iff (α := ℝ), Set.mem_Ico, and_comm]

def windowMass (u v : ℝ) : ℝ := ∫ t in u..v, 1 / log t

abbrev swError (R A : ℝ) : ℝ := R / (log R) ^ A

/-- Common input to the two graph branches; no support or coprimality restriction on `d`. -/
abbrev UnitBound (Pr : Finset ℕ) (b D : ℕ) (mass err : ℝ) : Prop :=
  ∀ d : ℕ, Squarefree d → d ≤ D → ∀ a : (ZMod (b*d))ˣ,
    |(unitCount Pr (b*d) a : ℝ) - mass / (b*d).totient| ≤ err

theorem unitCount_primesIoc (u v : ℝ) (q : ℕ) (a : (ZMod q)ˣ) :
    unitCount (primesIoc u v) q a =
      ((Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card := by
  simp only [unitCount, primesIoc, filter_filter]

/-- The exponent of the level in powers of `log R` when `Q ≤ (log R)^C`. -/
abbrev levelPower (J : ℕ) (C : ℝ) : ℝ := C * (2/5 : ℝ) * J

theorem level_le_power (J : ℕ) {L Q C : ℝ} (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hQC : Q ≤ L ^ C) :
    (level Q J : ℝ) ≤ L ^ levelPower J C := by
  rw [level, Nat.cast_pow, levelPower, rpow_mul_natCast hL, rpow_mul hL]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.floor_le (rpow_nonneg hQ _)).trans
    (rpow_le_rpow hQ hQC (by norm_num))) J

theorem modulus_le_power (J : ℕ) {L Q C K : ℝ} {b d : ℕ} (hL : 0 < L) (hQ : 0 ≤ Q)
    (hQC : Q ≤ L ^ C) (hK : 0 ≤ K) (hbQ : (b : ℝ) ≤ Q ^ K) (hd : d ≤ level Q J) :
    ((b*d : ℕ) : ℝ) ≤ L ^ (C*K + levelPower J C) := by
  rw [Nat.cast_mul, rpow_add hL, rpow_mul hL.le C K]
  exact mul_le_mul (hbQ.trans (rpow_le_rpow hQ hQC hK))
    ((Nat.cast_le.mpr hd).trans (level_le_power J hL.le hQ hQC))
    (Nat.cast_nonneg _) (rpow_nonneg (rpow_nonneg hL.le _) _)

/-- Direct SW caller at any requested positive error exponent. The single threshold
precedes `Q,b,u,v,d,a`, and `d=1` is included. -/
theorem eventually_unitBound_Ioc (sw : DyadicSW) (J : ℕ) {C K A : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 < A) :
    ∀ᶠ R : ℝ in atTop, ∀ {Q : ℝ} {b : ℕ}, 0 ≤ Q → Q ≤ (log R) ^ C →
      0 < b → (b : ℝ) ≤ Q ^ K → ∀ {u v : ℝ}, R ≤ u → u ≤ v → v ≤ 2 * R →
      UnitBound (primesIoc u v) b (level Q J) (windowMass u v) (swError R A) := by
  let M := C*K + levelPower J C
  have hM : 0 < M+1 := by dsimp [M, levelPower]; positivity
  filter_upwards [sw A (M+1) hA hM, tendsto_log_atTop.eventually_ge_atTop 1] with R hSW hL
  intro Q b hQ hQC hb hbQ u v hRu huv hvR d hd hle a
  let : NeZero (b*d) := ⟨Nat.mul_ne_zero hb.ne' hd.ne_zero⟩
  have hq := (modulus_le_power J (zero_lt_one.trans_le hL) hQ hQC hK hbQ hle).trans
    (rpow_le_rpow_of_exponent_le hL (show M ≤ M+1 by linarith))
  simpa only [unitCount_primesIoc, windowMass, swError] using
    hSW (b*d) hq (a : ZMod (b*d)) a.isUnit u v hRu huv hvR

/-- A bag agreeing with `(u,v]` except possibly at the two *real* endpoints. -/
def SameOffEndpoints (Pr : Finset ℕ) (u v : ℝ) : Prop :=
  ∀ p : ℕ, (p : ℝ) ≠ u → (p : ℝ) ≠ v → (p ∈ Pr ↔ p ∈ primesIoc u v)

/-- A convenient test for any endpoint convention: include all interior primes,
and include nothing outside the closed prime window. -/
theorem sameOffEndpoints_of_between {Pr : Finset ℕ} {u v : ℝ} (hu : 0 ≤ u)
    (hopen : ∀ p : ℕ, p.Prime → u < (p : ℝ) → (p : ℝ) < v → p ∈ Pr)
    (hclosed : ∀ p ∈ Pr, p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v) : SameOffEndpoints Pr u v := by
  intro p hpu hpv
  rw [mem_primesIoc hu]
  constructor
  · intro hp
    obtain ⟨hprime, hlo, hhi⟩ := hclosed p hp
    exact ⟨hprime, hlo.lt_of_ne hpu.symm, hhi⟩
  · exact fun ⟨hprime, hlo, hhi⟩ => hopen p hprime hlo (hhi.lt_of_ne hpv)

theorem primesIco_sameOffEndpoints {u v : ℝ} (hu : 0 ≤ u) :
    SameOffEndpoints (primesIco u v) u v :=
  sameOffEndpoints_of_between hu (fun _ hp hlo hhi => mem_primesIco.mpr ⟨hp, hlo.le, hhi⟩)
    (fun _ h => let ⟨hp, hlo, hhi⟩ := mem_primesIco.mp h; ⟨hp, hlo, hhi.le⟩)

theorem SameOffEndpoints.card_symmDiff_le_two {Pr : Finset ℕ} {u v : ℝ}
    (h : SameOffEndpoints Pr u v) : (symmDiff Pr (primesIoc u v)).card ≤ 2 := by
  refine (card_le_card (t := {⌊u⌋₊, ⌊v⌋₊}) ?_).trans card_le_two
  intro p hp
  by_cases hpu : (p : ℝ) = u
  · simp [← hpu]
  by_cases hpv : (p : ℝ) = v
  · simp [← hpv]
  rcases mem_symmDiff.mp hp with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact (hb ((h p hpu hpv).mp ha)).elim
  · exact (ha ((h p hpu hpv).mpr hb)).elim

private theorem unitCount_le_add_symmDiff (S T : Finset ℕ) (q : ℕ) (a : (ZMod q)ˣ) :
    unitCount S q a ≤ unitCount T q a + (symmDiff S T).card := by
  classical
  let f := fun p : ℕ => (p : ZMod q) = a
  have hs : S.filter f ⊆ T.filter f ∪ symmDiff S T := by
    intro p hp
    obtain ⟨hS, hf⟩ := mem_filter.mp hp
    by_cases hT : p ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨hT, hf⟩)
    · exact mem_union_right _ (mem_symmDiff.mpr (Or.inl ⟨hS, hT⟩))
  exact (card_le_card hs).trans (card_union_le ..)

theorem SameOffEndpoints.unitCount_sub_le_two {Pr : Finset ℕ} {u v : ℝ}
    (h : SameOffEndpoints Pr u v) (q : ℕ) (a : (ZMod q)ˣ) :
    |(unitCount Pr q a : ℝ) - unitCount (primesIoc u v) q a| ≤ 2 := by
  have h₁ := (unitCount_le_add_symmDiff Pr (primesIoc u v) q a).trans
    (Nat.add_le_add_left h.card_symmDiff_le_two _)
  have h₂ := unitCount_le_add_symmDiff (primesIoc u v) Pr q a
  rw [symmDiff_comm] at h₂
  have h₃ := h₂.trans (Nat.add_le_add_left h.card_symmDiff_le_two _)
  have h₁' : (unitCount Pr q a : ℝ) ≤ unitCount (primesIoc u v) q a + 2 := by exact_mod_cast h₁
  have h₃' : (unitCount (primesIoc u v) q a : ℝ) ≤ unitCount Pr q a + 2 := by exact_mod_cast h₃
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Independent inclusion/exclusion of either endpoint costs at most two, without
changing the mass or imposing a minimum interval length. -/
theorem UnitBound.of_endpoints {Pr : Finset ℕ} {b D : ℕ} {u v mass err : ℝ}
    (h : UnitBound (primesIoc u v) b D mass err) (he : SameOffEndpoints Pr u v) :
    UnitBound Pr b D mass (err+2) := by
  intro d hd hD a
  exact (abs_sub_le _ (unitCount (primesIoc u v) (b*d) a : ℝ) _).trans
    ((add_le_add (he.unitCount_sub_le_two _ a) (h d hd hD a)).trans_eq (add_comm 2 err))

/-- The logarithmic-integral mass dominates length divided by `log (2*R)`. -/
theorem windowMass_lower {R u v : ℝ} (hR : 1 < R) (hRu : R ≤ u) (huv : u ≤ v)
    (hvR : v ≤ 2 * R) : (v-u) / log (2*R) ≤ windowMass u v := by
  have ht {t : ℝ} (h : t ∈ Set.Icc u v) : 1 < t := (hR.trans_le hRu).trans_le h.1
  have hi : IntervalIntegrable (fun t : ℝ => 1 / log t) MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    intro t h
    exact (continuousAt_const.div (continuousAt_log (zero_lt_one.trans (ht h)).ne')
      (log_pos (ht h)).ne').continuousWithinAt
  calc
    (v-u) / log (2*R) = ∫ _ in u..v, 1 / log (2*R) := by simp [div_eq_mul_inv]
    _ ≤ windowMass u v := intervalIntegral.integral_mono_on huv intervalIntegrable_const hi
      (fun t h => one_div_le_one_div_of_le (log_pos (ht h))
        (log_le_log (zero_lt_one.trans (ht h)) (h.2.trans hvR)))

/-- Power requested from SW to leave a loss at most `R / (log R)^B`. -/
abbrev swPower (J : ℕ) (C B : ℝ) : ℝ := B + levelPower J C + 1

private theorem eventually_two_le_swError (A : ℝ) : ∀ᶠ R : ℝ in atTop, 2 ≤ swError R A := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop A (by norm_num : 0 < (1 : ℝ))).bound
    (by norm_num : (0 : ℝ) < 1/2), eventually_gt_atTop (1 : ℝ)] with R h hR
  have hp := rpow_pos_of_pos (log_pos hR) A
  simp only [rpow_one, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (zero_lt_one.trans hR)] at h
  exact (le_div_iff₀ hp).mpr (by linarith)

/-- Even the larger endpoint allowance, multiplied by the full marked-transfer
coefficient, fits any prescribed reciprocal log power. No SW hypothesis here. -/
theorem eventually_weighted_error (J : ℕ) (C B : ℝ) : ∀ᶠ R : ℝ in atTop,
    ∀ {Q : ℝ}, 0 ≤ Q → Q ≤ (log R) ^ C →
      2 * (level Q J : ℝ) * (swError R (swPower J C B) + 2) ≤ swError R B := by
  filter_upwards [eventually_two_le_swError (swPower J C B),
    tendsto_log_atTop.eventually_ge_atTop 4, eventually_gt_atTop (1 : ℝ)] with R htwo hL hR
  intro Q hQ hQC
  have hp := log_pos hR
  have hD := level_le_power J hp.le hQ hQC
  let e := swError R (swPower J C B)
  have he : 0 ≤ e := by dsimp [e, swError]; positivity
  calc
    2 * (level Q J : ℝ) * (e+2) ≤ (2 * (log R) ^ levelPower J C) * (e+e) := by gcongr
    _ = 4 * (log R) ^ levelPower J C * e := by ring
    _ ≤ log R * (log R) ^ levelPower J C * e := by gcongr
    _ = swError R B := by
      dsimp [e, swError, swPower]
      rw [rpow_add_one hp.ne', rpow_add hp]
      field_simp

/-- All the numerical and per-class inputs at one window. `weighted` includes
both endpoints; `weighted_Ioc` below omits their cost for the original SW bag. -/
structure Window (R Q u v : ℝ) (b J : ℕ) (err budget : ℝ) : Prop where
  mass_lower : (v-u) / log (2*R) ≤ windowMass u v
  mass_nonneg : 0 ≤ windowMass u v
  err_nonneg : 0 ≤ err
  ioc : UnitBound (primesIoc u v) b (level Q J) (windowMass u v) err
  ico : UnitBound (primesIco u v) b (level Q J) (windowMass u v) (err+2)
  weighted : 2 * (level Q J : ℝ) * (err+2) ≤ budget

/-- Also covers the single-level error (and any smaller nonnegative weight). -/
theorem Window.loss_le {R Q u v err budget w e : ℝ} {b J : ℕ}
    (h : Window R Q u v b J err budget) (hw : 0 ≤ w) (hwD : w ≤ 2 * (level Q J : ℝ))
    (he : e ≤ err+2) : w*e ≤ budget :=
  (mul_le_mul_of_nonneg_left he hw).trans <|
    (mul_le_mul_of_nonneg_right hwD (by linarith [h.err_nonneg])).trans h.weighted

theorem Window.weighted_Ioc {R Q u v err budget : ℝ} {b J : ℕ}
    (h : Window R Q u v b J err budget) : 2 * (level Q J : ℝ) * err ≤ budget :=
  h.loss_le (by positivity) le_rfl (by linarith)

/-- For an additional weight `w ≤ (log R)^T`, request the window at target `B+T`.
This does not change the chosen sieve level. -/
theorem Window.polylog_weighted {R Q u v err B T w : ℝ} {b J : ℕ}
    (h : Window R Q u v b J err (swError R (B+T))) (hR : 1 < R) (hw : w ≤ (log R) ^ T) :
    w * (2 * (level Q J : ℝ) * (err+2)) ≤ swError R B := by
  have hp := log_pos hR
  have he : 0 ≤ err+2 := by linarith [h.err_nonneg]
  calc
    _ ≤ (log R) ^ T * swError R (B+T) :=
      mul_le_mul hw h.weighted (by positivity) (rpow_nonneg hp.le _)
    _ = swError R B := by simp only [swError, rpow_add hp]; field_simp

/-- Checked caller for both graph branches. `J` is arbitrary and fixed *before*
`C,K,B`; only the SW powers and threshold are adjusted. -/
theorem eventually_window (sw : DyadicSW) (J : ℕ) {C K B : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∀ᶠ R : ℝ in atTop, ∀ {Q : ℝ} {b : ℕ}, 0 ≤ Q → Q ≤ (log R) ^ C →
      0 < b → (b : ℝ) ≤ Q ^ K → ∀ {u v : ℝ}, R ≤ u → u ≤ v → v ≤ 2 * R →
      Window R Q u v b J (swError R (swPower J C B)) (swError R B) := by
  have hA : 0 < swPower J C B := by dsimp [swPower, levelPower]; positivity
  filter_upwards [eventually_unitBound_Ioc sw J hC hK hA, eventually_weighted_error J C B,
    eventually_gt_atTop (1 : ℝ)] with R hsw hw hR
  intro Q b hQ hQC hb hbQ u v hRu huv hvR
  have hu : 0 ≤ u := ((zero_lt_one.trans hR).le.trans hRu)
  have hioc := hsw hQ hQC hb hbQ hRu huv hvR
  have hm := windowMass_lower hR hRu huv hvR
  have hden : 0 < log (2*R) := log_pos (by linarith)
  refine ⟨hm, (div_nonneg (sub_nonneg.mpr huv) hden.le).trans hm, ?_, hioc,
    hioc.of_endpoints (primesIco_sameOffEndpoints hu), hw hQ hQC⟩
  exact div_nonneg (zero_lt_one.trans hR).le (rpow_nonneg (log_pos hR).le _)

end
end Erdos970.GraphWindow5
