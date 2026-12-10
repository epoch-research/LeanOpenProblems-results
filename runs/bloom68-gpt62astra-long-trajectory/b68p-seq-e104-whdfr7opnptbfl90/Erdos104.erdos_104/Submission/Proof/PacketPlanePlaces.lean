import Submission.Proof.PacketPlaneCurve
import Submission.Proof.PacketPlaneWall

/-! # A normalized odd place on the original, possibly higher-dimensional fields
On a sliced pair of curves the simple order is the order of the *original
chord*. Restriction therefore still has full value group, even though restriction
of an arbitrary normalized valuation need not be normalized. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField ChordDivisor RectangleIncidence Height
open scoped WithZero
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

private theorem restrict_simple {A B F : Type*} [Field A] [Field B] [Field F] [Algebra k A] [Algebra F B]
    (e : A →+* B) (U : Place F B) {f : A} (simple : U.ord (e f) = -1 ∨ U.ord (e f) = 1)
    (triv : ∀ z : k, U.ord (e (algebraMap k A z))=0) : ∃ W : Place k A, ∀ a, W.ord a = U.ord (e a) := by
  have witness : ∃ a : A, U.ord (e a)=1 := simple.elim (fun h ↦ ⟨f⁻¹,by rw [map_inv₀,U.ord_inv,h,neg_neg]⟩) (fun h ↦ ⟨_,h⟩)
  obtain ⟨a,ha⟩ := witness
  have nz : e a ≠ 0 := fun eq ↦ by simp [eq] at ha
  let v := _root_.Valuation.comap e U.valuation
  have onto : Function.Surjective v := by
    intro γ; rcases eq_or_ne γ 0 with rfl|ng; exact ⟨0,map_zero _⟩
    let m := -WithZero.log γ
    have ord : U.ord ((e a)^m) = m := (Height.Valuation.ord_zpow U.valuation (e a) m).trans (by change m*U.ord (e a)=m; rw [ha,mul_one])
    refine ⟨a^m,?_⟩; change U.valuation (e (a^m))=γ
    rw [map_zpow₀,U.valuation_eq_exp_neg_ord (zpow_ne_zero _ nz),ord,show -m=WithZero.log γ from neg_neg _,WithZero.exp_log ng]
  have base : v.IsTrivialOn k := ⟨fun z hz ↦ by
    change U.valuation (e (algebraMap k A z))=1; rw [U.valuation_eq_exp_neg_ord ((map_ne_zero e).mpr ((map_ne_zero (algebraMap k A)).mpr hz)),triv]; simp⟩
  exact ⟨⟨v,onto,base⟩,fun _ ↦ rfl⟩

variable {P Q : IntermediateField k Ω} {s r : P} {t w : Q}

theorem Slice.restrict_mixed (S : Slice s t)
    (hm : MixedOdd S.L S.R (chord (S.l s) (S.l r) (S.rgt t) (S.rgt w))) : MixedOdd P Q (chord s r t w) := by
  obtain ⟨U,hl,hr,ho⟩ := hm
  let e := inclusion S.joint_le
  have l (x : P) : e (ChordDivisor.left P Q x) = ChordDivisor.left S.L S.R (S.l x) := Subtype.ext rfl
  have b (y : Q) : e (ChordDivisor.right P Q y) = ChordDivisor.right S.L S.R (S.rgt y) := Subtype.ext rfl
  have eq : e (chord s r t w) = chord (S.l s) (S.l r) (S.rgt t) (S.rgt w) := by
    apply (S.L⊔S.R).val.injective; change (P⊔Q).val (chord _ _ _ _) = (S.L⊔S.R).val (chord _ _ _ _); rw [chord_value,chord_value]
  have const (z : k) : U.ord (e (algebraMap k ↥(P⊔Q) z))=0 := by rw [← (ChordDivisor.left P Q).commutes,l,hl]
  obtain ⟨V,hV⟩ := restrict_simple (k := k) (B := ↥(S.L⊔S.R)) (F := S.F) e.toRingHom U (f := chord s r t w) (by change U.ord (e _) = _ ∨ U.ord (e _) = _; rw [eq]; exact ho) const
  refine ⟨V,fun x ↦ (hV _).trans ((congrArg U.ord (l x)).trans (hl (S.l x))),fun y ↦ (hV _).trans ((congrArg U.ord (b y)).trans (hr (S.rgt y))),?_⟩
  rw [hV]; change U.ord (e _) = _ ∨ U.ord (e _) = _; rw [eq]; exact ho

/-- The unit-graph exception is over the original constants, also for
higher-dimensional ambient factors. -/
theorem full_square_iff [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] [IsAlgClosed P] [IsAlgClosed Q]
    (ind : PairFree P Q) (hs : Transcendental k s) (ht : Transcendental k t)
    (hr : Transcendental k r) (hw : Transcendental k w) : IsSquare (chord s r t w) ↔ SharedUnit s r t w := by
  refine ⟨fun sq ↦ ?_,square_of_sharedUnit⟩
  have curves : ¬(Varies (k := k) s r ∨ Varies (k := k) t w) := fun plane ↦ plane_nonsquare ind hs ht plane sq
  push Not at curves
  obtain ⟨v,hv⟩ := spare_empty hs; obtain ⟨u,hu⟩ := spare_empty ht
  obtain ⟨S,_,_⟩ := slice hv hu ind
  exact S.shared_of_square (fun h ↦ hr ((isAlgebraic_algHom_iff P.val P.val.injective).mp h))
    (fun h ↦ hw ((isAlgebraic_algHom_iff Q.val Q.val.injective).mp h)) curves.1 curves.2 (S.map_sq sq)

/-- Complete mixed-place test for nonconstant ends in arbitrary separate
closed marginals. For plane ends the all-sheet theorem is stronger. -/
theorem full_mixed_iff [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] [IsAlgClosed P] [IsAlgClosed Q]
    (ind : PairFree P Q) (hs : Transcendental k s) (ht : Transcendental k t)
    (hr : Transcendental k r) (hw : Transcendental k w) :
    MixedOdd P Q (chord s r t w) ↔ ¬IsSquare (chord s r t w) := by
  refine ⟨MixedOdd.not_square,fun ns ↦ ?_⟩
  by_cases plane : Varies (k := k) s r ∨ Varies (k := k) t w
  · obtain ⟨j,hj⟩ := exists_match hs ht
    obtain ⟨S⟩ := fiber ht ind ((curveField k s).val.comp j)
    exact ⟨_,S.chart.ord_left (S.match_eq j hj),S.chart.ord_right (S.match_eq j hj),.inl (pole_on_sheet j S hj plane)⟩
  push Not at plane
  obtain ⟨v,hv⟩ := spare_empty hs; obtain ⟨u,hu⟩ := spare_empty ht
  obtain ⟨S,_,_⟩ := slice hv hu ind
  have : IsAlgClosed S.F := S.closed; have := Algebra.charZero_of_charZero k S.F
  have hR : Transcendental k (r:Ω) := fun e ↦ hr ((isAlgebraic_algHom_iff P.val P.val.injective).mp e)
  have hW : Transcendental k (w:Ω) := fun e ↦ hw ((isAlgebraic_algHom_iff Q.val Q.val.injective).mp e)
  have pull (L : IntermediateField S.F Ω) (z : L) (h : Transcendental S.F (z:Ω)) : Transcendental S.F z := fun e ↦ h (e.algHom L.val)
  have hy := S.ht.of_tower_top S.F
  apply S.restrict_mixed ∘ (closures_mixed_iff S.hs S.ht (pull _ _ S.hs) (pull _ _ (unary_stays_free _ S.hs hR (unary_val.mpr plane.1)))
    (pull _ _ hy) (pull _ _ (unary_stays_free _ hy hW (unary_val.mpr plane.2)))).mpr
  exact fun sq ↦ ns (square_of_sharedUnit (S.shared_of_square hR hW plane.1 plane.2 sq))

end
end Audit104.PacketPlane
