import Submission.Proof.Nonstationary
import Submission.Proof.VelocityReflectTests

/-! # Nonstationarity suffices for the reflected exceptional-pair test

The rigid menu forces a *zero* radial variation between two of its sites.
No common sign is needed to contradict it. The other menus ignore velocity.
The velocities below are numerical Cartesian velocities at one placement;
there is no differentiation of complex conjugation along complex time.
-/
namespace Audit104.Nonstationary
noncomputable section
open VelocityReflect Finset
open scoped EuclideanGeometry ComplexConjugate Classical

/-- The same numerical velocity at every occurrence of a physical point. -/
def complexVelocity (D : Derivation ℚ ℝ ℝ) (z : ℂ) : ℂ := ⟨D z.re, D z.im⟩

private theorem coords_re (x : ℝ²) : (PairRoots.coords x).re = x 0 := by
  simp [PairRoots.coords, Complex.orthonormalBasisOneI_repr_symm_apply]

private theorem coords_im (x : ℝ²) : (PairRoots.coords x).im = x 1 := by
  simp [PairRoots.coords, Complex.orthonormalBasisOneI_repr_symm_apply]

theorem complex_rate (D : Derivation ℚ ℝ ℝ) (x y : ℝ²) :
    D (dist x y ^ 2) = 2 * ((complexVelocity D (PairRoots.coords x) - complexVelocity D (PairRoots.coords y)) *
      conj (PairRoots.coords x - PairRoots.coords y)).re := by
  rw [deriv_dist_sq]; simp only [sqRate, velocity, complexVelocity, Complex.mul_re, Complex.sub_re,
    Complex.conj_re, Complex.conj_im, Complex.sub_im, coords_re, coords_im, WithLp.ofLp_toLp]; ring

/-- The weaker hypothesis that is actually used by the exceptional-pair argument. -/
def RadialNe (v : ℂ → ℂ) (S : Finset ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((v x-v y)*conj (x-y)).re ≠ 0

theorem rigid_card_of_radialNe {v : ℂ → ℂ} {S : Finset ℂ} (hn : RadialNe v S) (A B E : ℂ) :
    (S.filter fun x ↦ RigidTest A B E x (v x)).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨hx,h₁⟩ := mem_filter.mp hx; obtain ⟨hy,h₂⟩ := mem_filter.mp hy
  exact not_not.mp fun h ↦ hn x hx y hy h (rigid_radial h₁ h₂)

/-- The *same* single-component exclusion bill as for strictly expansive tables. -/
theorem test_card_of_radialNe (e : Test) {P S : Finset ℂ} {v : ℂ → ℂ}
    (hw : Witnessed P S) (hn : RadialNe v S) :
    (S.filter fun s ↦ e.Bad s (v s)).card ≤ 1 + e.width * (P.card * 2) := by
  -- Only for the two velocity-independent tests, reuse their old bounds with `id`.
  have pos : Expands id S := by
    intro x _ y _ hne
    simpa only [id, Complex.mul_conj, Complex.ofReal_re] using Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  cases e with
  | none => exact Test.none.card_bad (vel := id) hw pos
  | poles b t => exact (Test.poles b t).card_bad (vel := id) hw pos
  | rigid A B E => exact (rigid_card_of_radialNe hn A B E).trans (Nat.le_add_right ..)

variable {q m : ℕ} {T : Patterns.Template q m} {δ : ℝ}

abbrev RealJet.cpin (J : RealJet T δ) := J.pin.trans PairRoots.coords.toEquiv.toEmbedding
abbrev RealJet.csite (J : RealJet T δ) := J.center.trans PairRoots.coords.toEquiv.toEmbedding

/-- All marked bars pass the original complex first-jet test and no nonedge
passes it. This is an algebraic use of `Bar`, not the trajectory interface. -/
theorem RealJet.complex_bar_iff (J : RealJet T δ) (j : Fin m) (i : Fin q) : i ∈ T.val j ↔
    Bar (J.csite j) (complexVelocity J.D (J.csite j)) (J.cpin i) (complexVelocity J.D (J.cpin i)) := by
  have he : ‖J.cpin i-J.csite j‖ = dist (J.center j) (J.pin i) := by
    rw [← dist_eq_norm, dist_comm]; exact PairRoots.coords.dist_map ..
  constructor
  · intro h
    have hd := (J.incident j i).mp h
    refine ⟨he.trans hd,?_⟩
    have hr := complex_rate J.D (J.pin i) (J.center j)
    rw [dist_comm, hd, one_pow, J.D.map_one_eq_zero] at hr
    exact (mul_eq_zero.mp hr.symm).resolve_left two_ne_zero
  · intro h; exact (J.incident j i).mpr (he.symm.trans h.1)

theorem RealJet.radialNe (J : RealJet T δ) : RadialNe (complexVelocity J.D) (univ.map J.csite) := by
  intro x hx y hy hne
  obtain ⟨j,_,rfl⟩ := mem_map.mp hx; obtain ⟨l,_,rfl⟩ := mem_map.mp hy
  intro h
  apply J.detected j l (fun e ↦ hne (congrArg J.csite e))
  rw [complex_rate]; exact mul_eq_zero_of_right _ h

theorem RealJet.witnessed (J : RealJet T δ) : Witnessed (univ.map J.cpin) (univ.map J.csite) := by
  intro s hs
  obtain ⟨j,_,rfl⟩ := mem_map.mp hs
  obtain ⟨i,hi,k,hk,hik⟩ := one_lt_card.mp ((by decide : 1 < 3).trans_le (T.2 j))
  have hu (u : Fin q) (h : u ∈ T.val j) : dist (J.csite j) (J.cpin u) = 1 :=
    (PairRoots.coords.dist_map ..).trans ((J.incident j u).mp h)
  exact ⟨_,mem_map_of_mem _ (mem_univ i),_,mem_map_of_mem _ (mem_univ k),J.cpin.injective.ne hik,hu i hi,hu k hk⟩

theorem RealJet.test_card (J : RealJet T δ) (e : Test) :
    ((univ.map J.csite).filter fun s ↦ e.Bad s (complexVelocity J.D s)).card ≤ 1 + e.width * (q * 2) := by
  simpa only [card_map, card_univ, Fintype.card_fin] using test_card_of_radialNe e J.witnessed J.radialNe

end
end Audit104.Nonstationary
