import Submission.CurvePlace9
import Submission.RRBlocks16

/-! Minimum9. -/

namespace Erdos101.Minimum9
noncomputable section
open TauCeti TauCeti.AlgebraicGeometry Finset CurvePlace9
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem height_le_scalar_sum (hF : IsFunctionField k F) {I : Type*} [Fintype I] [Nonempty I]
    (x : I → F) : height hF x ≤ (∑ i, RRBlocks16.height hF (x i) : ℕ) := by
  classical
  have hdiv : -content hF x ≤ ∑ i, RRBlocks16.poleDiv hF (x i) := by
    apply Finsupp.le_def.mpr; intro p
    let i := pivot p x
    have hp (j : I) : 0 ≤ RRBlocks16.poleDiv hF (x j) p := (Finsupp.le_def.mp (RRBlocks16.poleDiv_nonneg hF (x j))) p
    change -p.ord (x i) ≤ (∑ j, RRBlocks16.poleDiv hF (x j)) p
    rw [Finsupp.finsetSum_apply]
    refine le_trans ?_ (single_le_sum (f := fun j => RRBlocks16.poleDiv hF (x j) p) (fun j _ => hp j) (mem_univ i))
    by_cases hh : x i = 0
    · simp [hh]
    · let a := Units.mk0 (x i) hh
      change -p.ord (a:F) ≤ (RRBlocks16.poleDiv hF (a:F)).coeff p
      rw [RRBlocks16.poleDiv_unit,Divisor.coeff_poles]; exact le_sup_left
  simpa only [height,map_neg,map_sum, Nat.cast_sum, RRBlocks16.int_height] using Divisor.degree_le_of_le hdiv

theorem height_le_of_scaled {d : ℕ} [Nonempty (Fin d)] (hF : IsFunctionField k F)
    (x : Fin d → F) (hx : x ≠ 0) (B : ℕ) (u : Fˣ) (h : ∀ i, RRBlocks16.height hF ((u : F) * x i) ≤ B) :
    height hF x ≤ (d * B : ℕ) := by
  rw [←height_scaling hF u x hx]
  refine (height_le_scalar_sum hF _).trans (Int.ofNat_le.mpr ?_)
  simpa using sum_le_sum (s:=univ) (f := fun i => RRBlocks16.height hF ((u : F) * x i)) (g := fun _ => B) (fun i _ => h i)

variable {A V : Type*} [Fintype A] [AddCommGroup V] [Module F V] {d : ℕ} [Nonempty (Fin d)]
def Attains (hF : IsFunctionField k F) (q : A → V) (d H : ℕ) [Nonempty (Fin d)] : Prop :=
  ∃ U : V ≃ₗ[F] (Fin d → F), ∀ a, height hF (U (q a)) ≤ (H:ℤ)

private lemma attainable (hF : IsFunctionField k F) (q : A → V) (U : V ≃ₗ[F] (Fin d → F)) :
    ∃ H, Attains hF q d H := by
  classical
  let h (a : A) := (height hF (U (q a))).toNat
  refine ⟨univ.sup h,U, fun a => ?_⟩
  have ha := le_sup (s:=univ) (f:=h) (mem_univ a)
  dsimp only [h] at *
  omega

def minHeight (hF : IsFunctionField k F) (q : A → V) (U : V ≃ₗ[F] (Fin d → F)) : ℕ :=
  @Nat.find _ (Classical.decPred _) (attainable hF q U)

theorem minHeight_achieved (hF : IsFunctionField k F) (q : A → V) (U : V ≃ₗ[F] (Fin d → F)) :
    Attains hF q d (minHeight hF q U) := by classical exact Nat.find_spec (attainable hF q U)

theorem minHeight_le_scaled (hF : IsFunctionField k F) (q : A → V) (hq : ∀ a, q a ≠ 0)
    (U₀ U : V ≃ₗ[F] (Fin d → F)) (B : ℕ)
    (hb : ∀ a, ∃ u : Fˣ, ∀ j, RRBlocks16.height hF ((u : F) * U (q a) j) ≤ B) :
    minHeight hF q U₀ ≤ d*B := by
  classical
  apply Nat.find_min' (attainable hF q U₀)
  refine ⟨U, fun a => ?_⟩
  obtain ⟨u,hu⟩ := hb a
  exact height_le_of_scaled hF _ ((map_ne_zero_iff U U.injective).mpr (hq a)) B u hu

end
end Erdos101.Minimum9
