import Submission.Proof.W14.Macro
/-! # Macroscopic harmonic sums in half-open exponent windows -/
namespace Pass31.Macro14
noncomputable section
open Finset Real Filter
open scoped Topology

/-- Interface of Profile4.prime_log_mass_discrepancy_open. -/
def OpenMertens : Prop := ∃ M ≥ (0:ℝ), ∀ u : ℝ, 0 ≤ u →
    |(∑ p ∈ Nat.primesBelow ⌈exp u⌉₊, log (p:ℝ)/p) - u| ≤ M

/-- An explicit eventual constant for the raw reciprocal mass. No asymptotic PNT in classes,
no condition on sieving labels, and no endpoint losses. -/
theorem band_mass_lower {a b : ℝ} (hM : OpenMertens) (ha : 0 ≤ a) (hb : a < b) :
    ∀ᶠ X : ℝ in atTop, (b-a)/(2*b) ≤ ∑ p ∈ band X a b, (1:ℝ)/p := by
  obtain ⟨M,hM0,hm⟩ := hM
  have hba := sub_pos.mpr hb
  have hb₀ := ha.trans_lt hb
  filter_upwards [eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop (4*M/(b-a))] with X hX hL
  have hX₀ := zero_lt_one.trans hX
  have hlog := log_pos hX
  have pre (s : ℝ) (hs : 0 ≤ s) :
      |(∑ p ∈ Nat.primesBelow ⌈X^s⌉₊, log (p:ℝ)/p) - s*log X| ≤ M := by
    simpa only [rpow_def_of_pos hX₀,mul_comm (log X) s] using hm (s*log X) (mul_nonneg hs hlog.le)
  set Z : ℕ → ℝ := fun p => log (p:ℝ)/p
  have split : (∑ p ∈ band X a b, Z p) + ∑ p ∈ Nat.primesBelow ⌈X^a⌉₊, Z p =
      ∑ p ∈ Nat.primesBelow ⌈X^b⌉₊, Z p := by
    unfold band
    suffices h : (Nat.primesBelow ⌈X^b⌉₊).filter (fun p : ℕ => ¬(X^a ≤ (p:ℝ))) = Nat.primesBelow ⌈X^a⌉₊ by
      rw [← h]; apply sum_filter_add_sum_filter_not
    ext p
    simpa only [mem_filter, Nat.mem_primesBelow, Nat.lt_ceil, not_le, and_assoc] using
      (show (((p:ℝ)<X^b ∧ p.Prime) ∧ (p:ℝ)<X^a) ↔ ((p:ℝ)<X^a ∧ p.Prime) from
        ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.trans_le (rpow_le_rpow_of_exponent_le hX.le hb.le),h.2⟩,h.1⟩⟩)
  have htot : (b-a)*log X/2 ≤ ∑ p ∈ band X a b, Z p := by
    have h1 := (abs_le.mp (pre a ha)).2
    have h2 := (abs_le.mp (pre b hb₀.le)).1
    change _ ≤ M at h1; dsimp only [Z] at *
    have hL' := (div_le_iff₀ hba).mp hL
    linarith
  have hup : (∑ p ∈ band X a b, Z p) ≤ b*log X * ∑ p ∈ band X a b, (1:ℝ)/p := by
    rw [mul_sum]; apply sum_le_sum; intro p hp
    obtain ⟨hp,_,hu⟩ := mem_band.mp hp
    have hlt := log_le_log (by exact_mod_cast hp.pos) hu.le
    rw [log_rpow hX₀] at hlt
    dsimp [Z]; rw [mul_one_div]; exact div_le_div_of_nonneg_right hlt (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity : 0<2*b)]
  apply le_of_mul_le_mul_right (a := log X) (by nlinarith [htot.trans hup]) hlog

/-- For a fixed `B>0`, a micro logarithm `B log log X` tends to infinity, but is smaller than
*every* fixed positive fraction of the logarithm of every two-prefix residual. -/
theorem eventually_micro {B η : ℝ} (hB : 0 < B) (hη : 0 < η) (T : ℝ) :
    ∀ᶠ X : ℝ in atTop, T ≤ B*log (log X) ∧ B*log (log X) ≤ η * (log X/4) := by
  have u : Tendsto (fun X : ℝ => B*log (log X)) atTop atTop :=
    Tendsto.const_mul_atTop hB (tendsto_log_atTop.comp tendsto_log_atTop)
  have v := (Real.isLittleO_log_id_atTop.def (show 0 < η / (4*B) by positivity))
  have hv := tendsto_log_atTop.eventually v
  filter_upwards [u.eventually_ge_atTop T, hv, eventually_gt_atTop (1 : ℝ)] with X hu hv hX
  refine ⟨hu,?_⟩
  simp only [id_eq, Real.norm_eq_abs,abs_of_pos (log_pos hX)] at hv
  have hh := (le_abs_self (log (log X))).trans hv
  rw [div_mul_eq_mul_div] at hh
  nlinarith [(le_div_iff₀ (by positivity : 0<4*B)).mp hh]

/-- Compact, band-uniform residual count hypotheses needed only once (independent of `B`). -/
def SlabLower (S : ℝ) : Prop := ∃ η > (0:ℝ), ∃ m > (0:ℝ), ∃ T : ℝ,
    ∀ t ≥ T, ∀ s : State, s.Good → s.param ≤ S → t ≤ η*s.ell → m*(s.E/s.ell^2) ≤ F t s

/-- The pair estimate needed by `Sec8.dominant_center`, for all fixed `B`, with one common
positive lower constant chosen independently of `B`. -/
theorem eventually_pair_mass {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/100)
    (h : SlabLower (5/a)) :
    ∃ m > (0:ℝ), ∀ B > (0:ℝ), ∀ᶠ X : ℝ in atTop,
      ∀ p ∈ band X a (1/2), ∀ q ∈ band X (a/5) (a/4),
      m * (X/(log X)^2) * (1/(p:ℝ)) * (1/(q:ℝ)) ≤
      ∑ d ∈ (D (root X) (B*log (log X))).filter (fun d => fst d = p ∧ snd d = q), W (root X) d := by
  obtain ⟨η,hη,m,hm,T,hT⟩ := h
  refine ⟨m,hm,?_⟩; intro B hB
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_micro hB hη T] with X hX hM
  intro p hp q hq
  have g := pairState hX ha ha' hp hq
  exact pair_mass_of_bound hX hm.le g
    (hT _ hM.1 _ g.good g.compact (hM.2.trans (mul_le_mul_of_nonneg_left g.lo hη.le)))

end
end Pass31.Macro14

namespace Pass31.Macro14
noncomputable section
open Finset Real Filter

/-- All four fixed macroscopic bands have raw mass bounded below, independent even of the small
cutoff `a`.  In particular the thresholds for the two large height markers need not depend on
how closely the center fits the larger band. -/
theorem four_band_masses (hM : OpenMertens) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/100) :
    ∀ᶠ X : ℝ in atTop,
      1/3 ≤ ∑ p ∈ band X a (1/2), (1:ℝ)/p ∧
      1/10 ≤ ∑ p ∈ band X (a/5) (a/4), (1:ℝ)/p ∧
      1/80 ≤ ∑ p ∈ band X 0.39 0.40, (1:ℝ)/p ∧
      1/32 ≤ ∑ p ∈ band X 0.15 0.16, (1:ℝ)/p := by
  filter_upwards [band_mass_lower hM ha.le (show a < 1/2 by linarith),
    band_mass_lower hM (show 0 ≤ a/5 by positivity) (show a/5 < a/4 by linarith),
    band_mass_lower hM (show (0:ℝ) ≤ 0.39 by norm_num) (show (0.39:ℝ)<0.40 by norm_num),
    band_mass_lower hM (show (0:ℝ) ≤ 0.15 by norm_num) (show (0.15:ℝ)<0.16 by norm_num)] with X h₁ h₂ h₃ h₄
  refine ⟨le_trans ?_ h₁, le_trans ?_ h₂, le_trans ?_ h₃, le_trans ?_ h₄⟩
  · norm_num; linarith
  · exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  · norm_num
  · norm_num

theorem aligned_mass_of_off {P U : Finset ℕ} (hsub : U ⊆ P) (ok : ℕ → Prop) [DecidablePred ok]
    {v err : ℝ} (hU : v ≤ ∑ p ∈ U, (1:ℝ)/p)
    (hP : ∑ p ∈ P.filter (fun p => ¬ok p), (1:ℝ)/p ≤ err) :
    v-err ≤ ∑ p ∈ U.filter ok, (1:ℝ)/p := by
  have hs := sum_filter_add_sum_filter_not (s := U) (f := fun p : ℕ => (1:ℝ)/p) (p := ok)
  have hm : ∑ p ∈ U.filter (fun p => ¬ok p), (1:ℝ)/p ≤ err :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub) (by intros; positivity)).trans hP
  linarith

/-- Uniform positive lower thresholds in both f129 bands from `Sec8.original_markers`' off-mass.
This bound is for every label, not requiring unique marking, and accepts `err ≤ 1/160`. -/
theorem eventually_aligned_pair (hM : OpenMertens) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/100) :
    ∀ᶠ X : ℝ in atTop, ∀ (ok : ℕ → Prop) [DecidablePred ok],
      (∑ p ∈ (band X a (1/2)).filter (fun p => ¬ok p), (1:ℝ)/p) ≤ 1/160 →
      1/160 ≤ ∑ p ∈ (band X 0.39 0.40).filter ok, (1:ℝ)/p ∧
      1/64 ≤ ∑ p ∈ (band X 0.15 0.16).filter ok, (1:ℝ)/p := by
  filter_upwards [four_band_masses hM ha ha', eventually_ge_atTop (1:ℝ)] with X hM hX ok _ h
  have U := aligned_mass_of_off (band_mono hX (show a ≤ 0.39 by linarith) (show (0.40:ℝ) ≤ 1/2 by norm_num)) ok hM.2.2.1 h
  have V := aligned_mass_of_off (band_mono hX (show a ≤ 0.15 by linarith) (show (0.16:ℝ) ≤ 1/2 by norm_num)) ok hM.2.2.2 h
  exact ⟨by linarith,by linarith⟩
end
end Pass31.Macro14
