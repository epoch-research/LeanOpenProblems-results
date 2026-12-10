import Submission.StudyMoment
import Submission.PhysicalChartMoment

/-! # High motion estimates using the Study packet rank condition

The original cloud size `n` and any retained physical cloud `Q` satisfying the stated
curve cap are kept fixed; both determinant parities are included. -/
namespace Erdos1083.RankedMotionTail
open Erdos1083 StudyPackets MotionMoment3 PhysicalRank PolynomialPackets ColoredLocalization Filter
noncomputable section
attribute [local instance low] Classical.propDecidable

private theorem coeff_le {c m e : ℝ} {j n : ℕ} (hcm : c ≤ m) (hc : 0 ≤ c)
    (hjn : j ≤ n) (he : 0 ≤ e) : c*(j:ℝ)^e ≤ m*(n:ℝ)^e :=
  mul_le_mul hcm (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hjn) he)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hc.trans hcm)

theorem euclidean_filtered (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C k q : ℕ) (hq : 0 < q) (m θ : ℝ) (hθ : 0 < θ)
    (hslice : ∀ D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset (E 3)) (G : Finset (E 3 ≃ᵃⁱ[ℝ] E 3)) (B : ℝ),
      Q.card ≤ n → (n:ℝ) ≤ m*Q.card → B ≤ m*(n:ℝ)^((1:ℝ)/2) →
      RealCurveCap L (fun x : E 3 => x.ofLp) Q B →
      EuLocalRank Q (Deltas (fun x : E 3 => x.ofLp)) k q →
      (∑ g ∈ G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (g : E 3 ≃ᵃⁱ[ℝ] E 3) Q Q:ℝ), (mass (g : E 3 ≃ᵃⁱ[ℝ] E 3) Q Q:ℝ)^2) ≤
        (n:ℝ)^((10:ℝ)/3+θ) := by
  have he : 0 < slack θ / 4 := div_pos (slack_pos hθ) (by norm_num)
  obtain ⟨a, _, H⟩ := euLocalEstimate k q hq he
  let M : ℝ := max m a
  have h₁ : m ≤ M := le_max_left _ _
  have h₂ : (a:ℝ) ≤ M := le_max_right _ _
  filter_upwards [eventual_euclidean_curve_tail (γ := E 3 ≃ᵃⁱ[ℝ] E 3) L C M θ hθ hslice] with n h
  intro Q G B hQ hret hB hcurve hrank
  exact h Q G (fun g => g) B a _ hQ (hret.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    (fun g _ => g.isometry) (hB.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    (Nat.cast_nonneg _) h₂ (by positivity) (coeff_le h₂ (Nat.cast_nonneg a) hQ (by positivity))
    hcurve (H Q _ G hrank)

theorem spherical_filtered (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C k q : ℕ) (hq : 0 < q) (m θ : ℝ) (hθ : 0 < θ)
    (hslice : ∀ D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : E 4 ≃ₗᵢ[ℝ] E 4) (Q : Finset (E 4)) (G : Finset (E 4 ≃ₗᵢ[ℝ] E 4)) (B : ℝ),
      (∀ x ∈ Q, ‖x‖=1) → (∀ x ∈ Q, ∀ y ∈ Q, x ≠ -y) → (∀ x ∈ Q, (R x) 0 ≠ 0) →
      Q.card ≤ n → (n:ℝ) ≤ m*Q.card → B ≤ m*(n:ℝ)^((1:ℝ)/2) →
      RealCurveCap L (gnomonic R) Q B → SphLocalRank Q (Deltas (gnomonic R)) k q →
      (∑ g ∈ G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass (g : E 4 ≃ₗᵢ[ℝ] E 4) Q Q:ℝ), (mass (g : E 4 ≃ₗᵢ[ℝ] E 4) Q Q:ℝ)^2) ≤
        (n:ℝ)^((10:ℝ)/3+θ) := by
  have he : 0 < slack θ / 4 := div_pos (slack_pos hθ) (by norm_num)
  obtain ⟨a, _, H⟩ := sphLocalEstimate k q hq he
  let M : ℝ := max m a
  have h₁ : m ≤ M := le_max_left _ _
  have h₂ : (a:ℝ) ≤ M := le_max_right _ _
  filter_upwards [eventual_gnomonic_curve_tail (γ := E 4 ≃ₗᵢ[ℝ] E 4) L C M θ hθ hslice] with n h
  intro R Q G B hu hn h0 hQ hret hB hcurve hrank
  exact h R Q G (fun g => g) B a _ hu h0 hQ (hret.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    (fun g _ => g.isometry) (hB.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    (Nat.cast_nonneg _) h₂ (by positivity) (coeff_le h₂ (Nat.cast_nonneg a) hQ (by positivity))
    hcurve (H Q _ G hu hn hrank)

/-- Uniform on every finitely chosen family of genuinely high partial motions; use
this when choosing one representative per bad label pair. A later deletion may reuse
the very same cutoff, even if it removed almost every point. -/
def Tail {V M : Type*} (act : M → V → V) (Q : Finset V) (n : ℕ) (θ : ℝ) : Prop :=
  ∀ G : Finset M, (∀g∈G, ⌊(n:ℝ)^((2:ℝ)/3+θ)⌋₊ < mass (act g) Q Q) →
    (∑g∈G,(mass (act g) Q Q:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ)

lemma Tail.restrict {V M : Type*} {act : M → V → V} {P Q : Finset V} {n : ℕ} {θ : ℝ}
    (h : Tail act P n θ) (hsub : Q ⊆ P) : Tail act Q n θ := by
  intro G hg
  have hM (m : M) : mass (act m) Q Q ≤ mass (act m) P P := by
    apply Finset.card_le_card
    intro a ha; exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp ha).1, hsub (Finset.mem_filter.mp ha).2⟩
  apply (Finset.sum_le_sum (g:=fun g => (mass (act g) P P:ℝ)^2) _).trans (h G fun g hG => (hg g hG).trans_le (hM g))
  intro g _; gcongr; exact hM g

/-- Cheap conversion of the point-cap bound produced from `Nat.sqrt n`. -/
lemma budget_of_nat_sqrt {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 ≤ A) :
    A*((n.sqrt:ℝ)+1) ≤ (2*A) * (n:ℝ)^((1:ℝ)/2) := by
  have h1 : 1 ≤ (n:ℝ)^((1:ℝ)/2) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  calc _ ≤ A*(2*(n:ℝ)^((1:ℝ)/2)) := by
            apply mul_le_mul_of_nonneg_left _ hA
            have h:=Real.nat_sqrt_le_real_sqrt (a:=n)
            rw [Real.sqrt_eq_rpow] at h; linarith
       _ = _ := by ring

/-- Euclidean final tail on any retained cloud, after applying the projected-rank and
prime-curve bounds. The high input and output are exposed over natural floor cutoffs. -/
theorem euclidean (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C k q : ℕ) (hq : 0 < q) (m θ : ℝ) (hθ : 0 < θ)
    (hslice : ∀ D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset (E 3)) (B : ℝ), Q.card ≤ n → (n:ℝ) ≤ m*Q.card →
      B ≤ m*(n:ℝ)^((1:ℝ)/2) → RealCurveCap L (fun x : E 3 => x.ofLp) Q B →
      EuLocalRank Q (Deltas (fun x : E 3 => x.ofLp)) k q → Tail (fun g : E 3 ≃ᵃⁱ[ℝ] E 3 => g) Q n θ := by
  filter_upwards [euclidean_filtered L C k q hq m θ hθ hslice] with n h
  intro Q B hlo hhi hB hcap hR G hg
  exact sum_sq_of_high hg (h Q G B hlo hhi hB hcap hR)

/-- Spherical final tail on the fixed good physical chart of the retained cloud. No
reselection of either the sites or the chart is made for the high motions. -/
theorem spherical (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C k q : ℕ) (hq : 0 < q) (m θ : ℝ) (hθ : 0 < θ)
    (hslice : ∀ D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : E 4 ≃ₗᵢ[ℝ] E 4) (Q : Finset (E 4)) (B : ℝ),
      (∀ x ∈ Q, ‖x‖=1) → (∀ x ∈ Q, ∀ y ∈ Q, x ≠ -y) → (∀ x ∈ Q, (R x) 0 ≠ 0) →
      Q.card ≤ n → (n:ℝ) ≤ m*Q.card → B ≤ m*(n:ℝ)^((1:ℝ)/2) → RealCurveCap L (gnomonic R) Q B →
      SphLocalRank Q (Deltas (gnomonic R)) k q → Tail (fun g : E 4 ≃ₗᵢ[ℝ] E 4 => g) Q n θ := by
  filter_upwards [spherical_filtered L C k q hq m θ hθ hslice] with n h
  intro R Q B hu hn h0 hlo hhi hB hcap hR G hg
  exact sum_sq_of_high hg (h R Q G B hu hn h0 hlo hhi hB hcap hR)

end
end Erdos1083.RankedMotionTail
