import Submission.E66CohortNative
import Submission.E66RowSlow

/-! # One actual factory with room for the near defect and later finite charges

Choose the actual balanced tape, pay an inner lookahead, prepare the actual AP
and radical stages, *then* pick the outer clock. An optional outer bill can use
any finite prefix maximum of the now fixed stages. In particular increasing a
repeat floor or its AP gap cannot invalidate the order of choices.
-/
noncomputable section
namespace E66RowTags
open E66Cohort E66DynamicSigns Filter Finset

abbrev Menu (q : Requests) (J : Clock) (ω : RowTape) := (s : ℕ) → Stage (setting q J s) ω
abbrev Charge (q : Requests) := (J : Clock) → (ω : RowTape) → Menu q J ω → ℕ → ℕ

/-- A convenient default outer bill. `U` is uniform over every birth up to `s`;
the AP constants are not bounded uniformly over all stages. These charges are
computed *after* the prime windows and repeat conventions have been prepared. -/
def nativeCharge (q : Requests) : Charge q := fun J _ S s ↦
  let U := (range (s+5)).sup fun u ↦ (setting q J u).h * (1+(S u).gap.C*(setting q J u).H)
  let D := 2^(J (s+4))
  2^(s+4) * (4*D+1)^2 * (2*U+2)^(26*D+1)

/-- Actual unconditional witness. The optional bill does not have to be
monotone or effective; for example it can use the whole finite list of nearby
width-cohort wrapper bounds rather than just `stage s` in isolation. -/
theorem exists_paid_factory (q : Requests) (inner : ℕ → ℕ) (outer : Charge q) : ∃ F : Factory q,
    (∀ᶠ s : ℕ in atTop, ∀ i ≤ F.shape (s+4), innerNeed i + inner i ≤ s) ∧
    (∀ᶠ n : ℕ in atTop, ∀ s ≤ F.tag (n+4)+4,
      (nativeCharge q F.shape F.tape F.stage s + outer F.shape F.tape F.stage s)^2 ≤ n) := by
  obtain ⟨ω,hω⟩ := exists_explicit_tape (·/32) (fun _ ↦ le_rfl)
  let charge i := 32+32*(2*(4*2^i)^2) + (innerNeed i + inner i)
  obtain ⟨J,hJ⟩ := E66Slow.exists_clock charge 4 0
  let S : Menu q J ω := fun s ↦ Stage.prepare branchAPI gapAPI (setting q J s) ω
  let bill s := (nativeCharge q J ω S s + outer J ω S s)^2
  obtain ⟨T,hT⟩ := E66Slow.exists_clock (fun s ↦ (S s).cost + bill s) 4 4
  have fit : ∀ᶠ s : ℕ in atTop, (setting q J s).R ≤ (s-32)/32 := by
    filter_upwards [hJ] with s hs
    have hb := hs (J (s+4)) (by omega)
    change 2*(4*2^(J (s+4)))^2 ≤ (s-32)/32
    dsimp only [charge] at hb; omega
  have budget : ∀ᶠ n : ℕ in atTop, ∀ s ≤ T (n+4)+4, (S s).cost ≤ n := by
    filter_upwards [hT] with n hn s hs; exact (Nat.le_add_right ..).trans (hn s hs)
  refine ⟨⟨ω,hω,J,T,S,fit,budget⟩,?_,?_⟩
  · filter_upwards [hJ] with s hs i hi
    exact (Nat.le_add_left ..).trans (hs i (by simpa using hi))
  · filter_upwards [hT] with n hn s hs; exact (Nat.le_add_left ..).trans (hn s hs)

/-- Default *native requests*, strengthened clock choice, optional additional
preparation costs. Not definitionally the earlier `E66Cohort.actual`. -/
def tuned (inner : ℕ → ℕ := fun _ ↦ 0) (outer : Charge {} := fun _ _ _ _ ↦ 0) : Factory {} :=
  (exists_paid_factory {} inner outer).choose

theorem tuned_inner (inner : ℕ → ℕ) (outer : Charge {}) :
    ∀ᶠ s : ℕ in atTop, ∀ i ≤ (tuned inner outer).shape (s+4), innerNeed i + inner i ≤ s :=
  (exists_paid_factory {} inner outer).choose_spec.1

theorem tuned_outer (inner : ℕ → ℕ) (outer : Charge {}) : let F := tuned inner outer
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ F.tag (n+4)+4,
      (nativeCharge {} F.shape F.tape F.stage s + outer F.shape F.tape F.stage s)^2 ≤ n :=
  (exists_paid_factory {} inner outer).choose_spec.2
end E66RowTags
