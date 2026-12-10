import Submission.Proof.RectangleIncidenceForms
import Mathlib.FieldTheory.Galois.Infinite

/-! # Stability versus pointwise fixing at a collinear corner

No signed geometry or ramification input is needed here. We use the relative
algebraic closures and Kähler convention of the rectangle client. -/
namespace Audit104.CarrierLift
noncomputable section
open IntermediateField KaehlerDifferential RectangleIncidence
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

abbrev Pure (k : Type*) [Field k] [Algebra k L] (x : L) : IntermediateField k L :=
  acl k {x}

def pullDeriv (e : L ≃ₐ[k] L) (d : Derivation k L L) : Derivation k L L where
  toFun t := e.symm (d (e t))
  map_add' _ _ := by simp
  map_smul' c t := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz,smul_eq_mul]

@[simp] theorem pullDeriv_apply (e : L ≃ₐ[k] L) (d : Derivation k L L) (t : L) :
    pullDeriv e d t = e.symm (d (e t)) := rfl

private theorem preserves_one [CharZero L] {x y z : L} (hs : Separated k x y z)
    (e : L ≃ₐ[k] L) (fix : ∀ t ∈ Pure k x ⊔ Pure k y, e t = t) {q : L} (hq : q ∈ Pure k z) :
    e q ∈ Pure k z := by
  obtain ⟨a,b,c,ha,hb,_,_,_,hc,he⟩ := hs
  have read (d : Derivation k L L) : a*d x+b*d y=c*d z := by
    simpa only [map_add,map_smul,Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul] using
      congrArg d.liftKaehlerDifferential he
  by_contra hn
  obtain ⟨p,hp⟩ := Nonstationary.exists_derivation_one (show Transcendental k⟮z⟯ (e q) from
    fun h ↦ hn (mem_acl.mpr h))
  let d := p.restrictScalars k
  have dz : d z = 0 := p.map_algebraMap (AdjoinSimple.gen k z)
  have eq := congrArg e (read (pullDeriv e d))
  simp only [pullDeriv_apply, map_add,map_mul,AlgEquiv.apply_symm_apply] at eq
  have hX : Pure k x ≤ Pure k x ⊔ Pure k y := le_sup_left
  have hY : Pure k y ≤ Pure k x ⊔ Pure k y := le_sup_right
  rw [fix a (hX ha),fix b (hY hb),
      fix x (hX (subset_acl {x} (by simp))),
      fix y (hY (subset_acl {y} (by simp))),read d,dz,mul_zero] at eq
  have dez : d (e z) = 0 := (mul_eq_zero.mp eq.symm).resolve_left ((map_ne_zero e).mpr hc)
  have hh := stationary (pullDeriv e d) (s := {z}) (by simp [dez]) hq
  change e.symm (p (e q)) = 0 at hh
  simp [hp] at hh

/-- Equality as fields, not pointwise on the third input. -/
theorem separated_stable [CharZero L] {x y z : L} (hs : Separated k x y z)
    (e : L ≃ₐ[↥(Pure k x ⊔ Pure k y)] L) :
    (Pure k z).map (e.restrictScalars k).toAlgHom = Pure k z := by
  let H := Pure k x ⊔ Pure k y
  have fix (f : L ≃ₐ[H] L) (a : L) (ha : a ∈ H) : f a = a := f.commutes ⟨a,ha⟩
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩; exact preserves_one hs (e.restrictScalars k) (fix e) ha
  · intro a ha; exact ⟨e.symm a,preserves_one hs (e.symm.restrictScalars k) (fix e.symm) ha,
      e.apply_symm_apply a⟩

variable (H Z : IntermediateField k L)
/-- If two third-point readings in `Z` determine a line, its slope and intercept lie in `Z`.
Thus stability forces the third abscissa into the *actual* pointwise fixed field. -/
theorem stable_secant_descent [IsGalois H L] {m n : H} {w v : L} (hw : w ∈ Z) (hv : v ∈ Z)
    (onLine : v = (m:L)*w+n) (rankLine : ¬ ((m:L) ∈ Z ∧ (n:L) ∈ Z))
    (stable : ∀ e : L ≃ₐ[H] L, ∀ a ∈ Z, e a ∈ Z) : w ∈ H := by
  suffices w ∈ Set.range (algebraMap H L) by obtain ⟨a,rfl⟩ := this; exact a.2
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed w).mpr
  intro e; by_contra hn
  have he := congrArg e onLine
  simp only [map_add,map_mul,show e (m:L) = m from e.commutes m,show e (n:L) = n from e.commutes n] at he
  have hm : (m:L) = (e v-v)/(e w-w) := (eq_div_iff (sub_ne_zero.mpr hn)).mpr (by
    linear_combination he.symm - onLine.symm)
  have hmem : (m:L) ∈ Z := hm ▸ Z.div_mem (Z.sub_mem (stable e v hv) hv) (Z.sub_mem (stable e w hw) hw)
  exact rankLine ⟨hmem,(show (n:L) = v-(m:L)*w by rw [onLine]; ring) ▸ Z.sub_mem hv (Z.mul_mem hmem hw)⟩

/-- A genuine quadratic obstruction needs only a nonsquare discriminant in the compositum. -/
theorem no_stable_residual [IsGalois H L] {m n A B C : H} {w v : L} (hw : w ∈ Z) (hv : v ∈ Z)
    (onLine : v = (m:L)*w+n) (rankLine : ¬ ((m:L) ∈ Z ∧ (n:L) ∈ Z))
    (root : (A:L)*w^2+(B:L)*w+C=0) (odd : ¬ IsSquare (B^2-4*A*C)) :
    ¬ ∀ e : L ≃ₐ[H] L, ∀ a ∈ Z, e a ∈ Z := by
  intro h; let r : H := ⟨w,stable_secant_descent H Z hw hv onLine rankLine h⟩
  have hr : A*r^2+B*r+C = 0 := Subtype.ext root
  apply odd; exact ⟨2*A*r+B,by linear_combination -4*A*hr⟩
end
end Audit104.CarrierLift
