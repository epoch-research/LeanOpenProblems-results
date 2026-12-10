import Submission.E101.Field.PeriodsCamera
import Submission.E101.Linear.GramVisibleLab

/-! # First descent rank: the public interpolation system

There are **two scalar rows** per fourfold, on the columns for the common
wire names. Its coefficients (including the wire scales) lie in `K`. Extend
an independent family of scalar solutions to `ℝ`, divide by the wire units,
and put zero in every angular slot. This embeds it in the *actual* fourfold
block-design kernel. In the other direction a functional on the numerator
span reads a scalar solution over `K`. Neither argument assumes that a
real camera is injective on scalar extension, or bounds a Jacobian formed
after discarding rows by the old Jacobian's nullity.
-/
namespace E101.Periods
open Module Matrix LinearMap Submodule Gauge
noncomputable section
variable {W S A : Type*} {D : Drawing W S} {K : Subfield ℝ} (N : Scale K D)

namespace Scale

/-- The scalar matrix on normalized numerators; it is *not* the motion matrix. -/
def interp : Matrix (S × Fin 2) W K := by
  classical exact fun (p,o) => Pi.single (D.wire p (output o)) 1 - Pi.single (D.wire p 0) (N.left p o : K) -
    Pi.single (D.wire p 1) (N.right p o : K)

variable [Fintype W]

theorem mem_ker_interp (x : W → K) : x ∈ ker N.interp.mulVecLin ↔ ∀ p o,
    x (D.wire p (output o)) = (N.left p o : K) * x (D.wire p 0) + (N.right p o : K) * x (D.wire p 1) := by
  classical
  change N.interp *ᵥ x = 0 ↔ _
  simp only [funext_iff,Prod.forall,mulVec,interp,sub_dotProduct,single_dotProduct,one_mul,Pi.zero_apply]
  exact forall₂_congr fun _ _ => by rw [sub_sub,sub_eq_zero]

/-- Linear injection into the offset slots (the angular slots are zero). -/
def offsetLift : (W → ℝ) →ₗ[ℝ] (W × Fin 2 → ℝ) where
  toFun x t := if t.2 = 0 then x t.1 / N.u t.1 else 0
  map_add' x y := by funext t; by_cases h : t.2 = 0 <;> simp [add_div,h]
  map_smul' a x := by funext t; by_cases h : t.2 = 0 <;> simp [mul_div_assoc,h]

omit [Fintype W] in
theorem offsetLift_injective : Function.Injective N.offsetLift := by
  intro x y e; funext i
  exact (div_left_inj' (N.pos i).ne').mp (congrFun e (i,0))

private theorem affine_of_two (v m : Fin 4 → ℝ) (hv : v 0 ≠ v 1)
    (H : ∀ o, m (output o) = gain v (output o) 0 1 * m 0 + gain v (output o) 1 0 * m 1) :
    ∃ b a : ℝ, ∀ j, m j = b + a*v j := by
  let a := (m 1-m 0)/(v 1-v 0)
  refine ⟨m 0-a*v 0,a,fun j => ?_⟩
  have f (o : Fin 2) : m (output o) = m 0 - a*v 0 + a*v (output o) := by
    rw [H]; dsimp only [a,gain]; field_simp [sub_ne_zero.mpr hv,sub_ne_zero.mpr hv.symm]; ring
  fin_cases j
  · change m 0 = m 0 - a*v 0 + a*v 0; ring
  · change m 1 = m 0 - a*v 0 + a*v 1; dsimp only [a]; field_simp [sub_ne_zero.mpr hv.symm]; ring
  · exact f 0
  · exact f 1

/-- Real scalar extension of the two laws, not four independent copies of
the incidence equations. Unscaling cancels the *target* units. -/
theorem offsetLift_mem {x : W → ℝ} (H : ∀ p o, x (D.wire p (output o)) =
    ((N.left p o : K) : ℝ)*x (D.wire p 0) + ((N.right p o : K) : ℝ)*x (D.wire p 1)) :
    N.offsetLift x ∈ ker (Gram.fourJacobian D.wire D.v (fun p => (D.pos p).1)).mulVecLin := by
  apply (Gram.mem_ker_fourJacobian_iff _ _ _ _ (fun p => (D.transverse p).ne (by decide))).2
  intro p
  let m (a : Fin 4) := x (D.wire p a) / N.u (D.wire p a)
  obtain ⟨b,a,ha⟩ := affine_of_two (D.v ∘ D.wire p) m ((D.transverse p).ne (by decide)) (by
    intro o; dsimp only [m]; rw [H p o]
    change (coeff D.v N.u _ _ _ * _ + coeff D.v N.u _ _ _ * _) / _ = _
    simp only [coeff,gain,Function.comp_apply]
    field_simp [fun i => (N.pos i).ne'])
  exact ⟨b,a,fun j => by simpa [offsetLift,m] using ha j⟩

/-- Independence of a scalar solution basis survives realification in the
finite wire coordinates. An injective real test map thus bounds the public
nullity (without identifying `K`-rank with rank of the real camera). -/
theorem interp_nullity_le_of_lift {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : (W → ℝ) →ₗ[ℝ] V) (inj : Function.Injective F) (J : Submodule ℝ V) [FiniteDimensional ℝ J]
    (lifted : ∀ x : W → ℝ, (∀ p o, x (D.wire p (output o)) = ((N.left p o : K) : ℝ)*x (D.wire p 0) +
      ((N.right p o : K) : ℝ)*x (D.wire p 1)) → F x ∈ J) : finrank K (ker N.interp.mulVecLin) ≤ finrank ℝ J := by
  let U := ker N.interp.mulVecLin
  let B := finBasis K U
  let f j := algebraMap K ℝ ∘ (B j).val
  have ind : LinearIndependent ℝ f := linearIndependent_algebraMap_comp_iff.mpr
    (B.linearIndependent.map' U.subtype U.ker_subtype)
  have mem (j) : F (f j) ∈ J := by
    apply lifted; intro p o
    exact congrArg (algebraMap K ℝ) ((N.mem_ker_interp _).1 (B j).property p o) |>.trans (by simp [f]; rfl)
  let z j : J := ⟨_,mem j⟩
  have li : LinearIndependent ℝ z := LinearIndependent.of_comp (f := J.subtype)
    (ind.map' F (ker_eq_bot.mpr inj))
  simpa only [Fintype.card_fin] using li.fintype_card_le_finrank

/-- Zero angular motions in the ordinary physical lab. -/
theorem interp_nullity_le : finrank K (ker N.interp.mulVecLin) ≤
    Gram.nullity (Gram.fourJacobian D.wire D.v fun p => (D.pos p).1) :=
  N.interp_nullity_le_of_lift N.offsetLift N.offsetLift_injective _ fun _ => N.offsetLift_mem

variable [AddCommGroup A] [Module K A]

/-- Vector-valued elimination over `K`: evaluation on all columns injects
the dual of their `K`-span into the scalar interpolation kernel. -/
theorem span_le_interp (X : W → A) (laws : ∀ p o, X (D.wire p (output o)) =
    (N.left p o : K) • X (D.wire p 0) + (N.right p o : K) • X (D.wire p 1)) :
    finrank K (span K (Set.range X)) ≤ finrank K (ker N.interp.mulVecLin) := by
  let U := span K (Set.range X)
  let x i : U := ⟨X i,subset_span ⟨i,rfl⟩⟩
  let f : Module.Dual K U →ₗ[K] (W → K) := LinearMap.pi fun i => LinearMap.applyₗ (R := K) (x i)
  have mem (φ : Module.Dual K U) : f φ ∈ ker N.interp.mulVecLin := by
    apply (N.mem_ker_interp _).2; intro p o
    have e : x (D.wire p (output o)) = (N.left p o : K) • x (D.wire p 0) + (N.right p o : K) • x (D.wire p 1) := Subtype.ext (laws p o)
    exact congrArg φ e |>.trans (by rw [map_add,map_smul,map_smul]; rfl)
  have inj : Function.Injective f := ker_eq_bot.mp (ker_eq_bot'.mpr (by
    intro φ h; ext v
    obtain ⟨v,hv⟩ := v
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun K).mp hv
    have he : ∑ i, c i • x i = (⟨v,hv⟩ : U) := Subtype.ext (by simpa [x] using hc)
    rw [← he,map_sum]; simp only [map_smul,show ∀ i, φ (x i) = 0 from congrFun h,smul_zero,Finset.sum_const_zero]; rfl))
  have le := finrank_le_finrank_of_injective (f := f.codRestrict _ mem) (fun _ _ e => inj (congrArg Subtype.val e))
  simpa only [Subspace.dual_finrank_eq] using le

/-- The actual normalized homogeneous columns, not just their real span. -/
theorem nameSpan_le_nullity : finrank K (NameSpan K N.C) ≤ Gram.nullity (Gram.fourJacobian D.wire D.v fun p => (D.pos p).1) :=
  (N.span_le_interp N.C N.laws).trans N.interp_nullity_le

/-- A bound independent of crop radius for **both** the public interpolation
nullity and all vector-valued numerator spans. The hypotheses are physical
bounds on this one crop, not on a spectrum or any public-field rank. -/
theorem visible_rank [Fintype S] {B θ R s₀ Δ V t₀ : ℝ}
    (hR : 0 < R) (h8 : 8 ≤ θ * R) (hs₀ : 0 < s₀) (hΔ : 0 < Δ) (hV : 0 ≤ V)
    (hn : (Fintype.card W : ℝ) ≤ B * R) (ht : ∀ p, |(D.pos p).1 - t₀| ≤ R) (hv : ∀ i, |D.v i| ≤ V)
    (hport : ∀ p a b, a ≠ b → Δ ≤ |D.v (D.wire p a) - D.v (D.wire p b)|)
    (hdeg : ∀ i, θ * R ≤ ((Gram.marks D.wire i).card : ℝ))
    (hsites : ∀ p q, p ≠ q → s₀^2 ≤ ((D.pos q).1 - (D.pos p).1)^2 + ((D.pos q).2 - (D.pos p).2)^2) :
    (finrank K (ker N.interp.mulVecLin) : ℝ) ≤
      (2*B*(2*(2*V)^2)/(Δ^2*θ^3*(s₀/Real.sqrt (1+V^2))^2/512))^2 :=
  (Nat.cast_le.mpr N.interp_nullity_le).trans (Gram.visible_lab_nullity D.wire D.v D.h _ _ hR h8 hs₀ hΔ hV hn ht hv D.inc hport hdeg hsites)

end Scale
end
end E101.Periods
