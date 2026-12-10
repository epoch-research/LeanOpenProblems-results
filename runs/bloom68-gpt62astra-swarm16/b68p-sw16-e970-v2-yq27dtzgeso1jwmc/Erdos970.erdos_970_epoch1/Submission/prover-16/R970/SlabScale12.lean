import Submission.R970.SlabDefs12

/-! # A common scale for the phase-blind dyadic family

The threshold in `H` is taken **before** the choice of the real `Q` or the
configuration. `Dims` fixes actual fields of `MarkedBox12.Config`; in
particular the initial height is `log (Q/2)`, not `log Q`.
-/

namespace Slab12
open Filter Real MarkedBox12 Forced12 LowerFlow12

/-- Precisely the three mesh fields required by `Config`. -/
abbrev MeshBudget (s : ℕ) (η : ℝ) : Prop :=
  0 < η ∧ (((s+1 : ℕ) : ℝ)+2)*η < log 2 ∧ (18/10)*exp (((s+1 : ℕ) : ℝ)*η) < 2

/-- The literal configuration at the dyad `(H,Q)`. The mesh budget is
independent of `Q`, so the same budget works on the whole slab. -/
noncomputable def dyadConfig (s H : ℕ) (Cg Q : ℝ) (hH : 0 < H) (hQ : 0 < Q)
    (budget : MeshBudget s (mesh Cg (log H))) : Config where
  s := s
  D := H
  X := (H : ℝ)/(2*Q)
  η := mesh Cg (log H)
  lo := Flow.Ylo (log H)
  hi := Flow.Yhi (log H)
  hD := hH
  hX := div_pos (Nat.cast_pos.mpr hH) (mul_pos (by norm_num) hQ)
  hη := budget.1
  slack := budget.2.1
  spread := budget.2.2

lemma dims_dyadConfig {s H : ℕ} {Cg Q : ℝ} (hH : 0 < H) (hQ : 0 < Q)
    (budget : MeshBudget s (mesh Cg (log H))) :
    Dims (dyadConfig s H Cg Q hH hQ budget) s H Cg Q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Dims
variable {B : Config} {s H : ℕ} {Cg Q : ℝ}

lemma log_level (dim : Dims B s H Cg Q) : B.L = log H := by rw [Config.L, dim.level]

lemma q_pos (dim : Dims B s H Cg Q) : 0 < Q := by
  have hx : 0 < (H : ℝ)/(2*Q) := dim.axis ▸ B.hX
  obtain ⟨_, h⟩ | ⟨h, _⟩ := div_pos_iff.mp hx
  · linarith only [h]
  · exact ((Nat.cast_nonneg H).not_gt h).elim

lemma axis_mul (dim : Dims B s H Cg Q) : 2*B.X*Q = (H : ℝ) := by
  rw [dim.axis]
  field_simp [dim.q_pos.ne']

lemma initial_height (dim : Dims B s H Cg Q) : B.Y₀ = log (Q/2) := by
  have hH : (H : ℝ) ≠ 0 := (Nat.cast_pos.mpr (dim.level ▸ B.hD)).ne'
  rw [Config.Y₀, dim.level, dim.axis]
  congr 1
  field_simp [hH, dim.q_pos.ne']
  ring

/-- The half-open dyad in product form, for a genuine parent of the family. -/
lemma dyad_mul (dim : Dims B s H Cg Q) {cut : ℝ} {d : ℕ} (hd : B.Actual cut d) :
    Q*(d : ℝ) < H ∧ (H : ℝ) ≤ (2*Q)*d := by
  have hx : B.X ≤ (d : ℝ) := by linarith only [hd.dyad.1, B.hX]
  constructor
  · calc Q*(d : ℝ) < Q*(2*B.X) := mul_lt_mul_of_pos_left hd.dyad.2 dim.q_pos
         _ = H := (mul_comm _ _).trans dim.axis_mul
  · calc (H : ℝ) = 2*B.X*Q := dim.axis_mul.symm
         _ = (2*Q)*B.X := by ring
         _ ≤ (2*Q)*d := mul_le_mul_of_nonneg_left hx (by linarith only [dim.q_pos])

/-- Same endpoint conventions as `Q < H/d ≤ 2Q` in f185. -/
lemma dyad_div (dim : Dims B s H Cg Q) {cut : ℝ} {d : ℕ} (hd : B.Actual cut d) :
    Q < (H : ℝ)/d ∧ (H : ℝ)/d ≤ 2*Q := by
  have hp : 0 < (d : ℝ) := (mul_pos (by norm_num) B.hX).trans_le hd.dyad.1
  exact ⟨(lt_div_iff₀ hp).mpr (dim.dyad_mul hd).1, (div_le_iff₀ hp).mpr (dim.dyad_mul hd).2⟩

/-- Proof fields do not distinguish two configurations with the same dimensions. -/
lemma config_eq {C : Config} (b : Dims B s H Cg Q) (c : Dims C s H Cg Q) : B = C := by
  cases B
  cases C
  congr
  · exact b.size.trans c.size.symm
  · exact b.level.trans c.level.symm
  · exact b.axis.trans c.axis.symm
  · exact b.mesh_eq.trans c.mesh_eq.symm
  · exact b.lower.trans c.lower.symm
  · exact b.upper.trans c.upper.symm

end Dims

/-- `log Q` is at most `2*A*log L`, whereas the least marking height grows
as `L^(4/100)`. A strict margin remains after exponentiating. -/
lemma eventually_cut (A : ℝ) : ∀ᶠ L : ℝ in atTop, ∀ Q : ℝ, 0 < Q → Q ≤ L^(2*A) →
    Q^(4/5 : ℝ) < exp ((39/100)*Flow.Ylo L) := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 4/100)).const_mul_left (2*A)
  filter_upwards [eventually_gt_atTop (0 : ℝ), small.bound (by norm_num : (0 : ℝ) < 1/4)]
    with L hL hb
  have hY : 0 < L^(4/100 : ℝ) := rpow_pos_of_pos hL _
  change ‖(2*A)*log L‖ ≤ (1/4)*‖L^(4/100 : ℝ)‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hY] at hb
  have habs := (le_abs_self _).trans hb
  intro Q hQ hhi
  have hu := log_le_log hQ hhi
  rw [log_rpow hL] at hu
  rw [rpow_def_of_pos hQ, exp_lt_exp, Flow.Ylo]
  linarith only [hu, habs, hY]

/-- A single eventual threshold pays for **all** real dyads in the slab,
including its boundary. No parity hypothesis is needed for the scales. -/
theorem eventually_dyadScale (s : ℕ) {Cg A : ℝ} (hg : 0 < Cg) (hA : 1 ≤ A) :
    ∀ᶠ H : ℕ in atTop, 100 ≤ log (H : ℝ) ∧ ∀ Q : ℝ,
    (log H)^A ≤ Q → Q ≤ (log H)^(2*A) →
    0 < Q ∧ 0 < log Q ∧ Q^(4/5 : ℝ) < exp ((39/100)*Flow.Ylo (log H)) ∧
    ∃ B : Config, Dims B s H Cg Q ∧ B.Y₀ = log (Q/2) := by
  have limH : Tendsto (fun H : ℕ => log (H : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), limH.eventually_ge_atTop 100,
    limH.eventually (eventually_mesh_budget s hg), limH.eventually (eventually_cut A)]
    with H hH hL budget cut
  refine ⟨hL, ?_⟩
  intro Q hlo hhi
  have h₁ : 1 < Q := (one_lt_rpow (by linarith only [hL] : 1 < log (H : ℝ))
    (by linarith only [hA] : 0 < A)).trans_le hlo
  have hp := zero_lt_one.trans h₁
  have dim := dims_dyadConfig (Cg := Cg) hH hp budget
  exact ⟨hp, log_pos h₁, cut Q hp hhi, _, dim, dim.initial_height⟩

/-- Lightweight end-user interface: the positive coefficient comes before
`s`, `Cg`, and `A`; the threshold in `H` comes before the dyad. -/
def FamilySupply : Prop :=
  ∃ c > (0 : ℝ), ∀ {s : ℕ}, Odd s → ∀ {Cg : ℝ}, 0 < Cg → ∀ {A : ℝ}, 1 ≤ A →
    ∀ᶠ H : ℕ in atTop, ∀ Q : ℝ, (log H)^A ≤ Q → Q ≤ (log H)^(2*A) →
    ∃ (B : Config) (S : Finset (List ℕ)), Dims B s H Cg Q ∧
      B.Certified S (Q^(0.8 : ℝ)) (c*log Q/(log H)^2)

/-- The same interface for a configuration constructed by the caller. -/
def FamilySupplyFor : Prop :=
  ∃ c > (0 : ℝ), ∀ {s : ℕ}, Odd s → ∀ {Cg : ℝ}, 0 < Cg → ∀ {A : ℝ}, 1 ≤ A →
    ∀ᶠ H : ℕ in atTop, ∀ Q : ℝ, (log H)^A ≤ Q → Q ≤ (log H)^(2*A) →
    ∀ B : Config, Dims B s H Cg Q → ∃ S : Finset (List ℕ),
      B.Certified S (Q^(0.8 : ℝ)) (c*log Q/(log H)^2)

/-- Making the actual configuration does not cost any mass. -/
theorem FamilySupplyFor.toFamilySupply (h : FamilySupplyFor) : FamilySupply := by
  obtain ⟨c, hc, supply⟩ := h
  refine ⟨c, hc, ?_⟩
  intro s hs Cg hg A hA
  filter_upwards [eventually_dyadScale s hg hA, supply hs hg hA] with H scale run Q hlo hhi
  obtain ⟨_, _, _, B, dim, _⟩ := scale.2 Q hlo hhi
  obtain ⟨S, hS⟩ := run Q hlo hhi B dim
  exact ⟨B, S, dim, hS⟩

/-- Conversely an existing family can be used on *any* configuration with
the same dimensions, with the very same `S` and coefficient. -/
theorem FamilySupply.toFamilySupplyFor (h : FamilySupply) : FamilySupplyFor := by
  obtain ⟨c, hc, supply⟩ := h
  refine ⟨c, hc, ?_⟩
  intro s hs Cg hg A hA
  filter_upwards [supply hs hg hA] with H run Q hlo hhi B dim
  obtain ⟨C, S, dimC, hS⟩ := run Q hlo hhi
  exact ⟨S, dimC.config_eq dim ▸ hS⟩

/-- Input signature of `Slab12.seeded_mass`. -/
abbrev SeedSupply : Prop :=
  ∃ a > (0 : ℝ), ∀ {s : ℕ}, Odd s → ∀ {Cg : ℝ}, 0 < Cg → ∀ {A : ℝ}, 1 ≤ A →
    ∀ᶠ H : ℕ in atTop, ∀ Q : ℝ, (log H)^A ≤ Q → Q ≤ (log H)^(2*A) →
    ∀ B : Config, Dims B s H Cg Q → ∃ (I : Finset ℕ) (y t : ℕ → ℝ),
      a*log Q/log H ≤ harmonic I ∧ ∀ d ∈ I, Macro B (Q^(4/5 : ℝ)) d (y d) (t d)

/-- Input signature of `Slab12.certified_mass` (steering plus terminal fee). -/
abbrev SteeringSupply : Prop :=
  ∃ g > (0 : ℝ), ∀ᶠ H : ℕ in atTop, ∀ B : Config, B.D = H → Odd B.s →
    ∀ (cut M : ℝ) (I : Finset ℕ) (y t : ℕ → ℝ), cut < exp ((39/100)*B.lo) →
    M ≤ harmonic I → (∀ d ∈ I, Macro B cut d (y d) (t d)) →
    ∃ S : Finset (List ℕ), B.Certified S cut (g*M/log H)

/-- Compose the upstream estimates on the *same* dyad and box. The two
eventual thresholds and the cutoff estimate are intersected before `Q`.
The output constant is exactly `g*a`; no comparison of logarithms loses an
`s`-, mesh-, or slab-dependent factor. -/
theorem familySupplyFor_of_seed_steer (seed : SeedSupply) (steer : SteeringSupply) :
    FamilySupplyFor := by
  obtain ⟨a, ha, seed⟩ := seed
  obtain ⟨g, hg, steer⟩ := steer
  refine ⟨g*a, mul_pos hg ha, ?_⟩
  intro s hs Cg hCg A hA
  filter_upwards [seed hs hCg hA, steer, eventually_dyadScale s hCg hA]
    with H start finish scale Q hlo hhi B dim
  have hcut : Q^(4/5 : ℝ) < exp ((39/100)*B.lo) := by
    rw [dim.lower]
    exact (scale.2 Q hlo hhi).2.2.1
  obtain ⟨I, y, t, hmass, hmacro⟩ := start Q hlo hhi B dim
  obtain ⟨S, hS⟩ := finish B dim.level (dim.size ▸ hs) _ _ I y t hcut hmass hmacro
  refine ⟨S, ?_⟩
  rw [show (0.8 : ℝ) = 4/5 by norm_num,
    show (g*a)*log Q/(log H)^2 = g*(a*log Q/log H)/log H by ring]
  exact hS

/-- Existential-configuration version of `familySupplyFor_of_seed_steer`. -/
theorem familySupply_of_seed_steer (seed : SeedSupply) (steer : SteeringSupply) : FamilySupply :=
  (familySupplyFor_of_seed_steer seed steer).toFamilySupply

end Slab12
