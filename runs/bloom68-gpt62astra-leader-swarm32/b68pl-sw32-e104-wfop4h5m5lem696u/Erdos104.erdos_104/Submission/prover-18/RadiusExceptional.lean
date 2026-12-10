import Submission.ExceptionalMobius
import Submission.RadiusPair

/-! # Subquadratic bound for rank-deficient sites on a second circle

Normalize both circles to the unit circle and inject the original triples into
`ExceptionalMobius.edges`. The second radius only has to be complementary to the
first on nonempty site fibers.
-/

namespace Erdos104.RadiusExceptional

noncomputable section
open Finset Asymptotics Filter

/-- On a nonempty fiber the second radius is the norm of any site. On an empty fiber
we can choose any positive radius different from `r`, even if `2 - r^2 ≤ 0`. -/
private lemma common_radius {r : ℝ} {B : Finset ℂ} (hr : 0 < r)
    (hP : ∀ p ∈ B, p ≠ 0 ∧ ‖p‖ ≠ r ∧ p * star p + (r : ℂ)^2 = 2) :
    ∃ s : ℝ, 0 < s ∧ r ≠ s ∧ ∀ p ∈ B, ‖p‖ = s := by
  obtain hB | ⟨p, hp⟩ := B.eq_empty_or_nonempty
  · exact ⟨r + 1, by linarith, by linarith, by simp [hB]⟩
  obtain ⟨hp0, hpr, he⟩ := hP p hp
  refine ⟨‖p‖, norm_pos_iff.mpr hp0, hpr.symm, ?_⟩
  intro q hq
  have hmul : q * star q = p * star p := add_right_cancel ((hP q hq).2.2.trans he.symm)
  have hsq : (‖q‖ : ℂ)^2 = (‖p‖ : ℂ)^2 :=
    (RCLike.mul_conj q).symm.trans (hmul.trans (RCLike.mul_conj p))
  exact (sq_eq_sq₀ (norm_nonneg q) (norm_nonneg p)).mp (by exact_mod_cast hsq)

private def unitImage (A : Finset ℂ) (r : ℝ) : Finset ℂ :=
  A.image (fun x ↦ x / (r : ℂ))

private lemma norm_unitImage {A : Finset ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ A, ‖x‖ = r) {a : ℂ} (ha : a ∈ unitImage A r) : ‖a‖ = 1 := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  rw [norm_div, h x hx, Complex.norm_of_nonneg hr.le, div_self hr.ne']

/-- The normalized exceptional equation, before passing to finset images. -/
private lemma normalized_root {r s p x z : ℂ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hne : r^2 ≠ s^2) (hps : p * star p = s^2) (hp : p * star p + r^2 = 2)
    (hF : RadiusPair.F (r^2) p (star p) x z = 0) :
    s^2 * ((p/s)^4 + (x/r)^2 * (z/r)^2) - r^2 * (p/s)^2 * ((x/r)^2 + (z/r)^2) = 0 := by
  have hc : s^2 + r^2 = 2 := hps ▸ hp
  have h1 : r^2 - 1 ≠ 0 := fun h ↦ hne (by linear_combination 2 * h - hc)
  have hfac := RadiusPair.exceptional_F (r^2) p (star p) x z (by rwa [mul_comm (star p) p])
  rw [hF, mul_zero] at hfac
  have h := (mul_eq_zero.mp hfac.symm).resolve_left h1
  rw [show 2 - r^2 = s^2 by linear_combination -hc] at h
  calc
    _ = ((r^2)^2*p^4 - (r^2)^2*p^2*(x^2+z^2) + (s^2)^2*x^2*z^2) / (r^4*s^2) := by
      field_simp [hr, hs]
      ring
    _ = 0 := by rw [h, zero_div]

private lemma card_le_edges (A B : Finset ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hne : r^2 ≠ s^2) (hnormB : ∀ p ∈ B, ‖p‖ = s)
    (hcomp : ∀ p ∈ B, p * star p + (r : ℂ)^2 = 2) :
    ((A ×ˢ B ×ˢ A).filter fun w ↦ RadiusPair.F ((r : ℂ)^2) w.2.1 (star w.2.1) w.1 w.2.2 = 0).card ≤
      (ExceptionalMobius.edges (↑(r^2) : ℂ) (↑(s^2) : ℂ) (unitImage A r) (unitImage B s)).card := by
  classical
  have hr0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs0 := Complex.ofReal_ne_zero.mpr hs.ne'
  apply card_le_card_of_injOn (fun w : ℂ × ℂ × ℂ ↦ (w.1 / (r : ℂ), w.2.1 / (s : ℂ), w.2.2 / (r : ℂ)))
  · rintro ⟨x, p, z⟩ hw
    obtain ⟨hw, hF⟩ := mem_filter.mp hw
    obtain ⟨hx, hp, hz⟩ := (mem_product.mp hw).imp_right mem_product.mp
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,
      mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hz⟩⟩, ?_⟩
    have hps : p * star p = (s : ℂ)^2 := by
      rw [← hnormB p hp]
      exact RCLike.mul_conj p
    simpa only [Complex.ofReal_pow] using
      normalized_root hr0 hs0 (by exact_mod_cast hne) hps (hcomp p hp) hF
  · rintro ⟨x, p, z⟩ _ ⟨x', p', z'⟩ _ h
    simpa only [Prod.mk.injEq, div_left_inj' hr0, div_left_inj' hs0] using h

/-- The rank-deficient off-source sites contribute `o(n²)` ordered `(x,p,z)` triples,
with no restriction on the radii at indices where the off-source fiber is empty. -/
theorem triples_isLittleO (A B : ℕ → Finset ℂ) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hA : ∀ n, (A n).card ≤ n) (hB : ∀ n, (B n).card ≤ n)
    (hnorm : ∀ n, ∀ x ∈ A n, ‖x‖ = r n)
    (hP : ∀ n, ∀ p ∈ B n, p ≠ 0 ∧ ‖p‖ ≠ r n ∧ p * star p + (r n : ℂ)^2 = 2) :
    (fun n ↦ ((((A n) ×ˢ (B n) ×ˢ (A n)).filter fun w ↦
      RadiusPair.F ((r n : ℂ)^2) w.2.1 (star w.2.1) w.1 w.2.2 = 0).card : ℝ))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ)^2) := by
  classical
  choose s hs hrs hnormB using fun n ↦ common_radius (hr n) (hP n)
  have hne (n : ℕ) : r n ^ 2 ≠ s n ^ 2 := fun h ↦ hrs n ((sq_eq_sq₀ (hr n).le (hs n).le).mp h)
  have he := ExceptionalMobius.edges_isLittleO (fun n ↦ unitImage (A n) (r n))
    (fun n ↦ unitImage (B n) (s n)) (fun n ↦ r n ^ 2) (fun n ↦ s n ^ 2)
    (fun n ↦ card_image_le.trans (hA n)) (fun n ↦ card_image_le.trans (hB n))
    (fun n _ ha ↦ norm_unitImage (hr n) (hnorm n) ha)
    (fun n _ hp ↦ norm_unitImage (hs n) (hnormB n) hp)
    (fun n ↦ sq_pos_of_pos (hr n)) (fun n ↦ sq_pos_of_pos (hs n)) hne
  apply IsBigO.trans_isLittleO _ he
  apply isBigO_of_le
  intro n
  simp only [Real.norm_natCast]
  exact_mod_cast card_le_edges (A n) (B n) (hr n) (hs n) (hne n) (hnormB n) (fun p hp ↦ (hP n p hp).2.2)

end
end Erdos104.RadiusExceptional
