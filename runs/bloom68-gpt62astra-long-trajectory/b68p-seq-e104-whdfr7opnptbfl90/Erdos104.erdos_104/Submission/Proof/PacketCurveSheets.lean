import Submission.Proof.PacketPlaneFingerprint
import Submission.Proof.PacketPlaneFour

/-! # Two sheets above one isotropic coordinate determine that coordinate
No bound on the covering degree is needed. The second pin is allowed to
belong to the same field as the first, with arbitrary correlations. -/
namespace Audit104.PacketCurve
noncomputable section
open ChordDivisor PacketPlane IntermediateField RectangleIncidence Set
open scoped ComplexConjugate
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {P Z : IntermediateField k Ω}
  [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] [IsAlgClosed P] [IsAlgClosed Z]

omit [IsAlgClosed P] in
/-- Test the second pin on *any* algebraic coordinate embedding above `t=s`. -/
theorem sheet_test {s r x y : P} {t w : Z} (ht : Transcendental k t) (ind : PairFree P Z)
    (plane : Varies (k := k) s r) (hw : w∈curveField k t)
    (sq : IsSquare (chord s r t w / chord x y t w))
    (j : curveField k t →ₐ[k] curveField k s) (hm : j (clock k t) = clock k s) :
    let v : P := j ⟨w,hw⟩; (x-s)*(y-v)=0 ∨ (x-s)*(y-v)=4 := by
  obtain ⟨S⟩ := fiber ht ind ((curveField k s).val.comp j)
  have h := S.match_eq j hm
  have e := S.prescribed ⟨w,hw⟩
  dsimp only; by_contra! n
  have castEq : (P.val x-S.b t)*(P.val y-S.b w) = P.val ((x-s)*(y-(j ⟨w,hw⟩:P))) := by rw [← h,e]; rfl
  obtain ⟨nz,ord⟩ := S.chart.other_unit h x y t w (by rw [castEq]; exact (map_ne_zero _).mpr n.1)
    (by rw [castEq,← map_ofNat P.val 4]; exact P.val.injective.ne n.2)
  exact class_obstruction _ (.inl (pole_on_sheet j S hm (.inl plane))) nz ord sq

private theorem two_values {F : Type*} [Field F] [CharZero F] (A : Subfield F) {s x y v w : F}
    (sm : s∈A) (vm : v∈A) (wm : w∈A) (vw : v≠w) (xs : x≠s)
    (dv : (x-s)*(y-v)=0 ∨ (x-s)*(y-v)=4) (dw : (x-s)*(y-w)=0 ∨ (x-s)*(y-w)=4) : x∈A ∧ y∈A := by
  have mn : x-s≠0 := sub_ne_zero.mpr xs
  have h0 (v : F) (m : (x-s)*(y-v)=0 ∨ (x-s)*(y-v)=4) : (x-s)*(y-v)∈A := by
    rcases m with e|e <;> rw [e] <;> norm_num
  have dm := A.sub_mem (h0 v dv) (h0 w dw)
  rw [show (x-s)*(y-v)-(x-s)*(y-w)=(x-s)*(w-v) by ring] at dm
  have xm : x-s∈A := by simpa only [mul_div_cancel_right₀ _ (sub_ne_zero.mpr vw.symm)] using A.div_mem dm (A.sub_mem wm vm)
  exact ⟨(sub_add_cancel x s) ▸ A.add_mem xm sm,(sub_add_cancel y v) ▸ A.add_mem
    (by simpa only [mul_div_cancel_left₀ _ mn] using A.div_mem (h0 v dv) xm) vm⟩

omit [IsAlgClosed k] in
private theorem desc_fixed {L : Type*} [Field L] [Algebra k L] [IsAlgClosed L] {T W : L}
    (ht : Parameter k T) (fixes : ∀ σ : L ≃ₐ[k⟮T⟯] L, σ W=W) : W∈k⟮T⟯ := by
  have := Algebra.charZero_of_charZero k L
  have := ht.alg
  have : IsAlgClosure k⟮T⟯ L := ⟨inferInstance,ht.alg⟩
  have : IsGalois k⟮T⟯ L := ⟨⟩
  obtain ⟨v,hv⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed W).mpr fixes
  exact hv ▸ v.2

/-- Unless the compared first coordinates coincide, the second coordinate
of the decoration lies in its *rational* first-coordinate field. This is
strictly stronger than unary algebraicity. -/
theorem rational_of_distinct {s r x y : P} {t w : Z} (hs : Transcendental k s) (ht : Transcendental k t)
    (hx : Transcendental k x) (ind : PairFree P Z) (plane : Varies (k := k) s r)
    (other : Varies (k := k) x y) (ne : x≠s) (hw : w∈curveField k t)
    (sq : IsSquare (chord s r t w / chord x y t w)) : w∈k⟮t⟯ := by
  let A := curveField k s; let B := curveField k t
  let T := clock k t; let W : B := ⟨w,hw⟩
  obtain ⟨j,hm⟩ := exists_match hs ht
  have one (j' : B →ₐ[k] A) (hm' : j' T=clock k s) : j' W=j W := by
    by_contra h
    obtain ⟨xm,ym⟩ := two_values A.toSubfield (clock k s).2 (j' W).2 (j W).2
      (Subtype.val_injective.ne h) ne (sheet_test ht ind plane hw sq j' hm') (sheet_test ht ind plane hw sq j hm)
    exact other (show y∈acl k {x} by rw [CarrierLift.pure_eq_of_mem hx xm]; exact ym)
  have : IsAlgClosed B := curveField_closed _
  have mem := desc_fixed (W := W) (clock_parameter ht) (fun e ↦ j.injective
    (one (j.comp (e.toAlgHom.restrictScalars k)) (by change j (e T)=_; rw [show e T=T from e.commutes (AdjoinSimple.gen k T)]; exact hm)))
  have eq : k⟮T⟯.map B.val=k⟮t⟯ := by rw [adjoin_map,image_singleton]; rfl
  exact eq ▸ (map_mem_map k⟮T⟯ B.val).mpr mem

end
end Audit104.PacketCurve
