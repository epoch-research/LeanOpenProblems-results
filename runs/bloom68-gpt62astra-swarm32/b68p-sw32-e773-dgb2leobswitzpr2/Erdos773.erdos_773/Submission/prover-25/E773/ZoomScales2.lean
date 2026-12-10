import Submission.E773.Ensemble

/-! # Normalizing and selecting prescribed polar rays

The ray producer is an input.  At the initial scale we divide its slope, not its
observations, by the stride in the circle.  The scale-selection argument only uses
the two available integer parameters; in particular it does not enlarge any cloud.
-/

namespace E773.Zoom2

/-- A dense set of scalar indices in `[1,M]` with actual points above their `u`-multiples. -/
def Ray (P M B u : ℕ) (A : Finset Plane) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∃ (β b : T) (E : Finset ℤ),
    E ⊆ pos M ∧ M ≤ B * E.card ∧ ∀ e ∈ E, ∃ x : T,
      ((u : ℤ) * e, x) ∈ A ∧ ‖(q : ℤ) • x - e • β - b‖ ≤ (B : ℝ) / P

/-- Rays supplied at every admissible pair of parameters. -/
def PrescribedRays (P l B : ℕ) (A : Finset Plane) : Prop :=
  ∀ S R : ℕ, B ≤ S → S ≤ short l → B ≤ R → R ≤ bigN l / height l →
    ∃ u : ℕ, 0 < u ∧ S * R ≤ B * u ∧ u ≤ B * S * R ∧ Ray P (short l) B u A

/-- A bounded stride can be absorbed into the seed's horizontal width, with no loss
in the multiplier and no magnification of the phase error. -/
theorem cloud_of_ray {P M B u K : ℕ} {A : Finset Plane} (hu : 0 < u) (hBK : B ≤ K)
    (huK : u ≤ K) (ray : Ray P M B u A) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∃ α b : T, cloud P M K q α b A := by
  classical
  obtain ⟨q, hq, hqB, β, b, E, hEM, hcard, hfit⟩ := ray
  have hu₀ : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
  obtain ⟨α, hα⟩ := DivisibleBy.surjective_smul T ℤ hu₀ β
  change (u : ℤ) • α = β at hα
  let S := A.filter fun z =>
    |z.1| ≤ ((K * M : ℕ) : ℤ) ∧ ‖(q : ℤ) • z.2 - z.1 • α - b‖ ≤ (K : ℝ) / P
  refine ⟨q, hq, hqB, α, b, S, Finset.filter_subset .., ?_, ?_⟩
  · have htimes : E.card ≤ timeCard S := by
      apply Finset.card_le_card_of_injOn ((u : ℤ) * ·) _ (mul_right_injective₀ hu₀).injOn
      intro e he
      obtain ⟨x, hx, herr⟩ := hfit e he
      obtain ⟨he₁, heM⟩ := Finset.mem_Icc.mp (hEM he)
      have he₀ : 0 ≤ e := le_trans (by decide : (0 : ℤ) ≤ 1) he₁
      have hwidth : |(u : ℤ) * e| ≤ ((K * M : ℕ) : ℤ) := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) he₀), Nat.cast_mul]
        exact mul_le_mul (by exact_mod_cast huK) heM he₀ (by positivity)
      have hphase : ‖(q : ℤ) • x - ((u : ℤ) * e) • α - b‖ ≤ (K : ℝ) / P := by
        rw [mul_comm (u : ℤ) e, mul_smul, hα]
        exact herr.trans (div_le_div_of_nonneg_right (by exact_mod_cast hBK) (by positivity))
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hx, hwidth, hphase⟩, rfl⟩
    exact hcard.trans (Nat.mul_le_mul hBK htimes)
  · exact fun _ hz => (Finset.mem_filter.mp hz).2

private theorem self_le_natPow {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) : a ≤ a ^ k := by
  simpa using pow_le_pow_right₀ ha hk

/-- The upper bound on the second parameter is an exact power (no floor loss). -/
theorem ray_horizon {l : ℕ} (hl : 0 < l) : bigN l / height l = l ^ 99996 := by
  unfold bigN height
  rw [show (100000 : ℕ) = 99996 + 4 by decide, pow_add, Nat.mul_div_cancel _ (pow_pos hl 4)]

/-- The choice `S = R = B` yields a normalized seed; in fact its multiplier is at most `B`. -/
theorem seed_of_prescribed_sharp {P l B : ℕ} {A : Finset Plane} (hB : 2 ≤ B) (hl : B ^ 4 ≤ l)
    (h : PrescribedRays P l B A) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ B ∧ ∃ α b : T, cloud P (short l) (B ^ 4) Q α b A := by
  have hB₁ : 1 ≤ B := (by decide : 1 ≤ 2).trans hB
  have hB₄ : B ≤ B ^ 4 := self_le_natPow hB₁ (by decide)
  have hBl := hB₄.trans hl
  have hl₁ := hB₁.trans hBl
  have hBM : B ≤ short l := hBl.trans (self_le_natPow hl₁ (by decide : 1 ≤ 2))
  have hBR : B ≤ bigN l / height l := by
    rw [ray_horizon hl₁]
    exact hBl.trans (self_le_natPow hl₁ (by decide))
  obtain ⟨u, hu, -, huB, hray⟩ := h B B le_rfl hBM le_rfl hBR
  have hu₄ : u ≤ B ^ 4 := calc
    u ≤ B * B * B := huB
    _ = B ^ 3 := by ring
    _ ≤ B ^ 4 := pow_le_pow_right₀ hB₁ (by decide)
  exact cloud_of_ray hu hB₄ hu₄ hray

/-- Seed with a common polynomial budget for the multiplier and all cloud bounds. -/
theorem seed_of_prescribed {P l B : ℕ} {A : Finset Plane} (hB : 2 ≤ B) (hl : B ^ 4 ≤ l)
    (h : PrescribedRays P l B A) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ B ^ 4 ∧ ∃ α b : T, cloud P (short l) (B ^ 4) Q α b A := by
  obtain ⟨q, hq, hqB, hcloud⟩ := seed_of_prescribed_sharp hB hl h
  exact ⟨q, hq, hqB.trans (self_le_natPow (by omega) (by decide)), hcloud⟩

/-- At old scale `L = l^(j+2)`, the target stride `L*l/M` has no rounding error. -/
theorem ray_step_width {l : ℕ} (hl : 0 < l) (j : ℕ) :
    l ^ (j + 2) * l / short l = l ^ (j + 1) := by
  have hprod : l ^ (j + 2) * l = l ^ (j + 1) * short l := by
    unfold short
    rw [← pow_succ, ← pow_add]
  rw [hprod, Nat.mul_div_cancel _ (show 0 < short l from pow_pos hl 2)]

/-- Choose admissible `S,R` with product between `W = l^(j+1)` and `B*W`.
At `j=0` take `(B,l)`; at `j=1` take `(l,l)`; thereafter take `(l²,l^(j−1))`. -/
theorem scale_parameters {l B j : ℕ} (hB : 1 ≤ B) (hBl : B ≤ l) (hj : j < 99998) :
    ∃ S R : ℕ, B ≤ S ∧ S ≤ short l ∧ B ≤ R ∧ R ≤ bigN l / height l ∧
      l ^ (j + 1) ≤ S * R ∧ S * R ≤ B * l ^ (j + 1) := by
  have hl₁ := hB.trans hBl
  have hlM : l ≤ short l := self_le_natPow hl₁ (by decide : 1 ≤ 2)
  have hlR : l ≤ bigN l / height l := by
    rw [ray_horizon hl₁]
    exact self_le_natPow hl₁ (by decide)
  cases j with
  | zero =>
    refine ⟨B, l, le_rfl, hBl.trans hlM, hBl, hlR, ?_, ?_⟩
    · simpa only [Nat.zero_add, pow_one] using le_mul_of_one_le_left (Nat.zero_le l) hB
    · simp
  | succ i =>
    cases i with
    | zero =>
      refine ⟨l, l, hBl, hlM, hBl, hlR, (pow_two l).le, ?_⟩
      rw [← pow_two]
      exact le_mul_of_one_le_left (Nat.zero_le _) hB
    | succ k =>
      have hR : l ^ (k + 1) ≤ bigN l / height l := by
        rw [ray_horizon hl₁]
        exact pow_le_pow_right₀ hl₁ (by omega)
      have heq : short l * l ^ (k + 1) = l ^ (k.succ.succ + 1) := by
        unfold short
        rw [← pow_add, show 2 + (k + 1) = k.succ.succ + 1 by omega]
      refine ⟨short l, l ^ (k + 1), hBl.trans hlM, le_rfl,
        hBl.trans (self_le_natPow hl₁ (by omega)), hR, heq.ge, ?_⟩
      rw [heq]
      exact le_mul_of_one_le_left (Nat.zero_le _) hB

/-- Stride selection with the unrounded losses `B` and `B²`; only `1 ≤ B ≤ l` is needed. -/
theorem select_of_prescribed_sharp {P l B : ℕ} {A : Finset Plane} (hB : 1 ≤ B) (hBl : B ≤ l)
    (h : PrescribedRays P l B A) {j : ℕ} (hj : j < 99998) :
    ∃ u : ℕ, 0 < u ∧ l ^ (j + 1) ≤ B * u ∧ u ≤ B ^ 2 * l ^ (j + 1) ∧
      Ray P (short l) B u A := by
  obtain ⟨S, R, hS₁, hS₂, hR₁, hR₂, hlow, hhigh⟩ := scale_parameters hB hBl hj
  obtain ⟨u, hu, hu₁, hu₂, hray⟩ := h S R hS₁ hS₂ hR₁ hR₂
  refine ⟨u, hu, hlow.trans hu₁, ?_, hray⟩
  calc
    u ≤ B * S * R := hu₂
    _ = B * (S * R) := Nat.mul_assoc ..
    _ ≤ B * (B * l ^ (j + 1)) := Nat.mul_le_mul_left B hhigh
    _ = B ^ 2 * l ^ (j + 1) := by rw [pow_two, Nat.mul_assoc]

/-- A prescribed ray at every requested step, with the same polynomial budget as the seed. -/
theorem select_of_prescribed {P l B : ℕ} {A : Finset Plane} (hB : 2 ≤ B) (hl : B ^ 4 ≤ l)
    (h : PrescribedRays P l B A) {j : ℕ} (hj : j < 99998) :
    ∃ u : ℕ, 0 < u ∧ l ^ (j + 1) ≤ B ^ 4 * u ∧ u ≤ B ^ 4 * l ^ (j + 1) ∧
      Ray P (short l) B u A := by
  have hB₁ : 1 ≤ B := (by decide : 1 ≤ 2).trans hB
  have hB₄ : B ≤ B ^ 4 := self_le_natPow hB₁ (by decide)
  have h₂₄ : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB₁ (by decide)
  obtain ⟨u, hu, hlow, hhigh, hray⟩ := select_of_prescribed_sharp hB₁ (hB₄.trans hl) h hj
  exact ⟨u, hu, hlow.trans (Nat.mul_le_mul_right _ hB₄),
    hhigh.trans (Nat.mul_le_mul_right _ h₂₄), hray⟩

/-- Joint seed and ray-selection interface for the zoom iteration. -/
theorem seed_and_scales_of_prescribed {P l B : ℕ} {A : Finset Plane}
    (hB : 2 ≤ B) (hl : B ^ 4 ≤ l) (h : PrescribedRays P l B A) :
    (∃ Q : ℕ, 0 < Q ∧ Q ≤ B ^ 4 ∧ ∃ α b : T, cloud P (short l) (B ^ 4) Q α b A) ∧
    (∀ j : ℕ, j < 99998 → ∃ u : ℕ, 0 < u ∧ l ^ (j + 1) ≤ B ^ 4 * u ∧
      u ≤ B ^ 4 * l ^ (j + 1) ∧ Ray P (short l) B u A) :=
  ⟨seed_of_prescribed hB hl h, fun _ hj => select_of_prescribed hB hl h hj⟩

end E773.Zoom2
