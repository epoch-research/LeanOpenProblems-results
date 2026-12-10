import Submission.StudyPackets

noncomputable section
open scoped RealInnerProductSpace Quaternion
open Submodule
namespace Erdos1083.StudyPackets

/-- Reflection in a real hyperplane of the quaternion space is quaternionic
conjugation composed with left and right multiplication. -/
theorem quaternion_reflection (w x : ℍ) (hw : w ≠ 0) :
    (ℝ ∙ w)ᗮ.reflection x = (-w)*star x*(star w)⁻¹ := by
  have hs : star w ≠ 0 := fun h => hw (star_injective (h.trans (star_zero ℍ).symm))
  have hnorm : ‖w‖^2 = Quaternion.normSq w := by rw [sq, Quaternion.normSq_eq_norm_mul_self]
  have hsw : w * star w = (↑(Quaternion.normSq w) : ℍ) := Quaternion.self_mul_star _
  have hc : x*star w + w*star x = (↑(2*⟪w,x⟫) : ℍ) := by
    rw [real_inner_comm x w, Quaternion.inner_def]
    simpa only [star_mul, star_star] using Quaternion.self_add_star' (x*star w)
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub]
  apply mul_right_cancel₀ hs
  rw [mul_assoc _ (star w)⁻¹, inv_mul_cancel₀ hs, mul_one, sub_mul, two_smul ℕ, add_mul,
    smul_mul_assoc, hsw, Quaternion.smul_coe]
  change x * star w - (↑(⟪w,x⟫ / ‖w‖^2 * Quaternion.normSq w) + ↑(⟪w,x⟫ / ‖w‖^2 * Quaternion.normSq w)) = _
  rw [hnorm, div_mul_cancel₀ _ (Quaternion.normSq_ne_zero.mpr hw)]
  rw [← Quaternion.coe_add, ← two_mul, ← hc, neg_mul]
  abel

private lemma top_reflection_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x:E) : (⊤ : Submodule ℝ E).reflection x = x :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_top)

/-- Every orthogonal transformation of four-space is either `l*x*r⁻¹` or `l*star(x)*r⁻¹`.
This version does not require a determinant classification or quotienting the parameters by sign. -/
theorem spherical_motion_repr (g : ℍ ≃ₗᵢ[ℝ] ℍ) :
    ∃ l r : ℍ, l ≠ 0 ∧ r ≠ 0 ∧
      ((∀ x, g x = l*x*r⁻¹) ∨ (∀ x, g x = l*(star x)*r⁻¹)) := by
  suffices ∃ l s : ℍ, l ≠ 0 ∧ s ≠ 0 ∧
      ((∀ x, g x = l*x*s) ∨ (∀ x, g x = l*(star x)*s)) by
    obtain ⟨l,s,hl,hs,h⟩ := this
    exact ⟨l,s⁻¹,hl,inv_ne_zero hs,by simpa using h⟩
  obtain ⟨ws,-,rfl⟩ := g.reflections_generate_dim
  induction ws with
  | nil => exact ⟨1,1,one_ne_zero,one_ne_zero,Or.inl (by simp)⟩
  | cons w ws ih =>
    let g₀ := (ws.map fun v => (ℝ ∙ v)ᗮ.reflection).prod
    obtain ⟨l,s,hl,hs,h⟩ := ih
    change ((∀ x, g₀ x = l*x*s) ∨ (∀ x, g₀ x = l*(star x)*s)) at h
    by_cases hw : w = 0
    · exact ⟨l,s,hl,hs,by simpa [hw,g₀,top_reflection_apply] using h⟩
    · have hn (q : ℍ) (hq : q≠0) : star q ≠ 0 := fun hh => hq (star_injective (hh.trans (star_zero ℍ).symm))
      refine ⟨(-w)*star s, star l*(star w)⁻¹, mul_ne_zero (neg_ne_zero.mpr hw) (hn s hs),
        mul_ne_zero (hn l hl) (inv_ne_zero (hn w hw)), ?_⟩
      rcases h with hp|hp
      · right; intro x
        change (ℝ ∙ w)ᗮ.reflection (g₀ x) = _
        rw [quaternion_reflection _ _ hw, hp x]; simp only [star_mul, mul_assoc]
      · left; intro x
        change (ℝ ∙ w)ᗮ.reflection (g₀ x) = _
        rw [quaternion_reflection _ _ hw, hp x]; simp only [star_mul, star_star, mul_assoc]

abbrev Pure := reL.ker

lemma pure_reflection_common (w x : Pure) :
    (((ℝ ∙ w)ᗮ.reflection x : Pure) : ℍ) = (ℝ ∙ (w : ℍ))ᗮ.reflection (x : ℍ) := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  rfl

/-- Each orthogonal transformation of the imaginary quaternions is conjugation or its negative. -/
theorem euclidean_motion_repr (g : Pure ≃ₗᵢ[ℝ] Pure) :
    ∃ r : ℍ, r ≠ 0 ∧ ((∀ x, (g x : ℍ) = r*(x:ℍ)*r⁻¹) ∨
                       (∀ x, (g x : ℍ) = -(r*(x:ℍ)*r⁻¹))) := by
  obtain ⟨ws,-,rfl⟩ := g.reflections_generate_dim
  induction ws with
  | nil => exact ⟨1,one_ne_zero,Or.inl (by simp)⟩
  | cons w ws ih =>
    let g₀ := (ws.map fun v => (ℝ ∙ v)ᗮ.reflection).prod
    obtain ⟨r,hr,h⟩ := ih
    change ((∀ x, (g₀ x : ℍ) = r*(x:ℍ)*r⁻¹) ∨
            (∀ x, (g₀ x : ℍ) = -(r*(x:ℍ)*r⁻¹))) at h
    by_cases hw : w = 0
    · exact ⟨r,hr,by simpa [hw,g₀,top_reflection_apply] using h⟩
    have hw' : (w:ℍ) ≠ 0 := fun hh => hw (Subtype.ext hh)
    have hwP : star (w:ℍ) = -(w:ℍ) := Quaternion.star_eq_neg.mpr w.prop
    have hgen (y : Pure) : (((ℝ ∙ w)ᗮ.reflection y : Pure):ℍ) = -((w:ℍ)*(y:ℍ)*(w:ℍ)⁻¹) := by
      rw [pure_reflection_common, quaternion_reflection _ _ hw', hwP,
        Quaternion.star_eq_neg.mpr (show (y:ℍ).re=0 from y.prop)]
      simp
    refine ⟨(w:ℍ)*r,mul_ne_zero hw' hr,?_⟩
    rcases h with hp|hp
    · right; intro x
      change (((ℝ ∙ w)ᗮ.reflection (g₀ x) : Pure):ℍ) = _
      rw [hgen, hp x]; simp only [mul_inv_rev, mul_assoc]
    · left; intro x
      change (((ℝ ∙ w)ᗮ.reflection (g₀ x) : Pure):ℍ) = _
      rw [hgen, hp x]; simp only [mul_inv_rev, mul_neg, neg_mul, neg_neg, mul_assoc]

lemma conjugate_eq_of_scale {r s : ℍ} (hr : r ≠ 0) (hs : s ≠ 0) {c : ℝ}
    (h : r = c • s) (x : ℍ) : r*x*r⁻¹ = s*x*s⁻¹ := by
  apply mul_right_cancel₀ hr
  rw [mul_assoc _ r⁻¹ r, inv_mul_cancel₀ hr, mul_one, h, mul_smul_comm,
    mul_assoc _ s⁻¹ s, inv_mul_cancel₀ hs, mul_one, smul_mul_assoc]

/-- Distinct Euclidean improper motions passing through a given label have distinct
projective rotation parameters, regardless of how those representatives were chosen. -/
theorem eu_dirs_of_matches {ι : Type*} (r t : ι → ℍ) (hr : ∀ i, r i ≠ 0) (a b : ℍ)
    (hm : ∀ i, b*r i=t i*r i-r i*a)
    (hg : Function.Injective fun i => fun x : ℍ => t i-(r i*x*(r i)⁻¹)) : SeparateDirs r := by
  have ht (i) : t i=b+(r i*a*(r i)⁻¹) := by
    apply mul_right_cancel₀ (hr i)
    rw [add_mul, mul_assoc _ (r i)⁻¹ (r i), inv_mul_cancel₀ (hr i), mul_one, hm i]
    abel
  intro i j e
  obtain ⟨c,hc⟩ := e
  apply hg
  ext1 x
  exact congrArg₂ (· - ·)
    ((ht i).trans ((congrArg ((b : ℍ) + ·) (conjugate_eq_of_scale (hr i) (hr j) hc a)).trans (ht j).symm))
    (conjugate_eq_of_scale (hr i) (hr j) hc x)

/-- Ditto for improper motions of the unit three-sphere. -/
theorem sph_dirs_of_matches {ι : Type*} (l r : ι → ℍ) (hr : ∀ i, r i ≠ 0) (a b : ℍ)
    (ha : Quaternion.normSq a=1) (hm : ∀ i, b*r i=l i*star a)
    (hg : Function.Injective fun i => fun x : ℍ => l i*star x*(r i)⁻¹) : SeparateDirs r := by
  have hl (i) : l i=b*r i*a := by
    rw [hm i, mul_assoc, Quaternion.star_mul_self, ha, Quaternion.coe_one, mul_one]
  have hact (i) (x : ℍ) : l i*star x*(r i)⁻¹ = b*(r i*(a*star x)*(r i)⁻¹) := by
    rw [hl i]; simp only [mul_assoc]
  intro i j e
  obtain ⟨c,hc⟩ := e
  apply hg
  funext x
  change l i*star x*(r i)⁻¹ = l j*star x*(r j)⁻¹
  rw [hact i x,hact j x,conjugate_eq_of_scale (hr i) (hr j) hc]

lemma sph_dirs_of_noAntipodes {ι : Type*} (a : ι → ℍ) (ha : ∀ i, Quaternion.normSq (a i)=1)
    (hi : Function.Injective a) (hanti : ∀ i j, a i ≠ -a j) : SeparateDirs a := by
  intro i j e
  obtain ⟨c,hc⟩ := e
  have h1 := congrArg Quaternion.normSq hc
  rw [ha i, Quaternion.normSq_smul, ha j, mul_one] at h1
  rcases sq_eq_one_iff.mp h1.symm with h|h
  · exact hi (by simpa [h] using hc)
  · exact False.elim <| hanti i j (by simpa [h] using hc)

abbrev Euclidean3 := EuclideanSpace ℝ (Fin 3)

def vecQ (x : Euclidean3) : ℍ := ⟨0,x 0,x 1,x 2⟩

def qVec (q : ℍ) : Euclidean3 := !₂[q.imI,q.imJ,q.imK]

/-- Isometric coordinate identification with the ambient Euclidean space in the conjecture. -/
def pureEuclideanEquiv : Euclidean3 ≃ₗᵢ[ℝ] Pure where
  toFun x := ⟨vecQ x,rfl⟩
  invFun x := qVec x
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by apply Subtype.ext; apply Quaternion.ext <;> first | exact x.prop.symm | rfl
  map_add' x y := by apply Subtype.ext; apply Quaternion.ext <;> first | rfl | exact (zero_add (0 : ℝ)).symm
  map_smul' r x := by apply Subtype.ext; apply Quaternion.ext <;> first | rfl | exact (smul_zero r : r • (0 : ℝ) = 0).symm
  norm_map' x := by
    change ‖vecQ x‖ = ‖x‖
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner x, Quaternion.inner_self,
      Quaternion.normSq_def', PiLp.inner_apply, Fin.sum_univ_three]
    simp [vecQ, sq]

@[simp] theorem pureEuclideanEquiv_apply (x : Euclidean3) : (pureEuclideanEquiv x : ℍ) = vecQ x := rfl

/-- Vector coordinate version of the representation; translation may be added freely. -/
theorem euclidean3_motion_repr (g : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) :
    ∃ r : ℍ, r ≠ 0 ∧ ((∀ x, vecQ (g x) = r*(vecQ x)*r⁻¹) ∨
      (∀ x, vecQ (g x) = -(r*(vecQ x)*r⁻¹))) := by
  let h := (pureEuclideanEquiv.symm.trans g).trans pureEuclideanEquiv
  obtain ⟨r,hr,hp|hm⟩ := euclidean_motion_repr h
  · refine ⟨r,hr,Or.inl fun x => ?_⟩
    simpa only [h, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, pureEuclideanEquiv_apply] using hp (pureEuclideanEquiv x)
  · refine ⟨r,hr,Or.inr fun x => ?_⟩
    simpa only [h, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, pureEuclideanEquiv_apply] using hm (pureEuclideanEquiv x)

end Erdos1083.StudyPackets
