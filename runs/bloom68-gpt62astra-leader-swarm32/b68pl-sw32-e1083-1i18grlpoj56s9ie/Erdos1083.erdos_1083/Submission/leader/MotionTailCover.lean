import Submission.RankedMotionTail
import Submission.ExceptionalCover

/-! # A costed cover for all high-motion collisions on the retained physical cloud

The inclusive cutoff agrees exactly with `ExceptionalCover.highAt` even when the real
power is an integer. The resulting sparse error is in original-cloud, not retained, units. -/
namespace Erdos1083.RankedMotionTail
open Finset Filter PhysicalRank PolynomialPackets MotionMoment3 ExceptionalCover
noncomputable section
attribute [local instance low] Classical.propDecidable
variable {X γ : Type*}

/-- High matches, with the inclusive real cutoff used by the Hausdorff wall argument. -/
def FilteredTail (act : γ → X → X) (Q : Finset X) (n : ℕ) (θ : ℝ) : Prop :=
  ∀ G : Finset γ, (∑g∈G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass Q Q (act g):ℝ), (mass Q Q (act g):ℝ)^2) ≤
    (n:ℝ)^((10:ℝ)/3+θ)

lemma FilteredTail.restrict {act : γ → X → X} {P Q : Finset X} {n : ℕ} {θ : ℝ}
    (h : FilteredTail act P n θ) (hsub : Q ⊆ P) : FilteredTail act Q n θ := by
  intro G
  have hM (g : γ) : mass Q Q (act g) ≤ mass P P (act g) := Finset.card_le_card (by
    intro a ha; exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp ha).1, hsub (Finset.mem_filter.mp ha).2⟩)
  apply (Finset.sum_le_sum (g:=fun g => (mass P P (act g):ℝ)^2) (fun g _ => by gcongr; exact hM g)).trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)).trans (h G)
  intro g hg; exact mem_filter.mpr ⟨(mem_filter.mp hg).1,(mem_filter.mp hg).2.trans (by exact_mod_cast hM g)⟩

/-- Finite witness family with the original `unhit` defined using all high motions. -/
abbrev CostedCover (act : γ → X → X) (Q : Finset X) (n : ℕ) (θ : ℝ) : Prop :=
  ∃ G : Finset γ, (∀g∈G,highAt Q act ((n:ℝ)^((2:ℝ)/3+θ)) g) ∧
    (∑g∈G, ((matchLabels Q act g).card:ℝ)^2) ≤ (n:ℝ)^((10:ℝ)/3+θ) ∧
    ∀p∈Q ×ˢ Q,∀q∈Q ×ˢ Q,q∈unhit Q act (highAt Q act ((n:ℝ)^((2:ℝ)/3+θ))) p ∨
      ∃g∈G,p∈matchLabels Q act g ∧ q∈matchLabels Q act g

lemma FilteredTail.cover {act : γ → X → X} {Q : Finset X} {n : ℕ} {θ : ℝ}
    (h : FilteredTail act Q n θ) : CostedCover act Q n θ := cover_at Q act _ _ h

/-- Euclidean rank/curve-cap interface uniform on every retained cloud. -/
theorem euclidean_moment (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C k q : ℕ) (hq : 0 < q) (m θ : ℝ) (hθ : 0 < θ) (hslice : ∀D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q:Finset (E 3)) (B:ℝ), Q.card ≤ n → (n:ℝ) ≤ m*Q.card → B ≤ m*(n:ℝ)^((1:ℝ)/2) →
      RealCurveCap L (fun x : E 3 => x.ofLp) Q B → EuLocalRank Q (Deltas (fun x : E 3 => x.ofLp)) k q →
      FilteredTail (fun g : E 3 ≃ᵃⁱ[ℝ] E 3 => g) Q n θ := by
  filter_upwards [euclidean_filtered L C k q hq m θ hθ hslice] with n h
  exact fun Q B h1 h2 h3 h4 h5 G => h Q G B h1 h2 h3 h4 h5

/-- Spherical counterpart for the specified chart and the specified retained cloud. -/
theorem spherical_moment (L : Type*) [Field L] [Algebra ℝ L] [Infinite L]
    (C k q : ℕ) (hq : 0 < q) (m θ : ℝ) (hθ : 0 < θ) (hslice : ∀D, 0 < D → SliceBound L (Fin 3) D C) :
    ∀ᶠ n : ℕ in atTop, ∀(R : E 4 ≃ₗᵢ[ℝ] E 4) (Q : Finset (E 4)) (B : ℝ),
      (∀x∈Q,‖x‖=1) → (∀x∈Q,∀y∈Q,x≠ -y) → (∀x∈Q, (R x) 0 ≠ 0) →
      Q.card ≤ n → (n:ℝ) ≤ m*Q.card → B ≤ m*(n:ℝ)^((1:ℝ)/2) →
      RealCurveCap L (gnomonic R) Q B → SphLocalRank Q (Deltas (gnomonic R)) k q →
      FilteredTail (fun g : E 4 ≃ₗᵢ[ℝ] E 4 => g) Q n θ := by
  filter_upwards [spherical_filtered L C k q hq m θ hθ hslice] with n h
  exact fun R Q B hu hanti h0 h1 h2 h3 h4 h5 G => h R Q G B hu hanti h0 h1 h2 h3 h4 h5

end
end Erdos1083.RankedMotionTail
