import Submission.Proof.PacketPlaneSlice
import Submission.Proof.CarrierLiftTransport

/-! # Private classes using independent spare clocks
If another left curve is independent of the tested left curve, freeze both
coordinates of that other pin. Its chord is now a square on the complete
right algebraic closure. A unit graph detected on the tested curve descends
to the *old* constants by differentiating the new constants. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField ChordDivisor RectangleIncidence Set Polynomial
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {P Q : IntermediateField k Ω} {s r : P} {t w : Q}

theorem unary_val {s r : P} : (r:Ω) ∈ curveField k (s:Ω) ↔ r ∈ curveField k s := by
  have h := map_mem_acl_iff P.val {s} r; rwa [image_singleton] at h

theorem mem_of_algebraic (F : IntermediateField k Ω) [IsAlgClosed F] {x : Ω} (h : IsAlgebraic F x) : x∈F := by
  obtain ⟨a,ha⟩ := mem_bot.mp (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F Ω) ▸ mem_algebraicClosure_iff.mpr h)
  exact (show (a:Ω)=x from ha) ▸ a.2

theorem unary_le_of_mem (F : IntermediateField k Ω) [IsAlgClosed F] {x : Ω} (hx : x∈F) : curveField k x ≤ F := by
  intro z hz
  exact mem_of_algebraic F (IsAlgebraic.tower_top_of_subalgebra_le
    (show k⟮x⟯.toSubalgebra ≤ F.toSubalgebra from adjoin_simple_le_iff.mpr hx) (mem_acl.mp hz))

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω]

omit [IsAlgClosed Ω] in
theorem unary_stays_free (F : IntermediateField k Ω) {x y : Ω} (hx : Transcendental F x)
    (hy : Transcendental k y) (yu : y ∈ curveField k x) : Transcendental F y := by
  let A := curveField k x
  have hi := pairFree_of_basis F A (clock_parameter (hx.of_tower_top k))
    ((algebraicIndependent_unique_type_iff (x := A.val ∘ (fun _ : Unit ↦ clock k x))).mpr hx)
  exact (PairFree.indep _ _ hi ((algebraicIndependent_unique_type_iff (x := fun _ : Unit ↦ (⟨y,yu⟩ : A))).2
    (fun h ↦ hy (h.algHom A.val)))).transcendental ()

omit [IsAlgClosed Ω] in
/-- The unit graph on an original unary curve cannot acquire its center
from independent new constants. -/
theorem center_descends (F : IntermediateField k Ω) {x y : Ω} (hx : Transcendental F x)
    (yu : y ∈ curveField k x) {a b : F} (unit : OnUnit x y a b) :
    ∃ A B : k, algebraMap k F A = a ∧ algebraMap k F B = b := by
  have := Algebra.charZero_of_charZero k F
  have := Algebra.charZero_of_charZero k Ω
  have kill (d : Derivation k F F) : d a = 0 ∧ d b = 0 := by
    obtain ⟨D,hd,dx⟩ := JetDeform.extend_killing (L := Ω) d hx
    have dy := stationary D (s := {x}) (by simpa using dx) yu
    have e := congrArg D unit
    change D ((x-algebraMap F Ω a)*(y-algebraMap F Ω b)) = D 1 at e
    simp only [Derivation.leibniz,map_sub,dx,dy,hd,zero_sub,smul_eq_mul,Derivation.map_one_eq_zero] at e
    let f : F[X] := (Polynomial.X-C a)^2*C (d b)+C (d a)
    have zf := transcendental_iff.mp hx f (by
      simp only [f,map_add,map_mul,map_pow,map_sub,aeval_X,aeval_C]
      unfold OnUnit at unit
      linear_combination -(x-algebraMap F Ω a)*e - algebraMap F Ω (d a)*unit)
    have da : d a=0 := by simpa [f] using congrArg (eval a) zf
    exact ⟨da,by simpa [f,da] using congrArg (eval (a+1)) zf⟩
  have old {v : F} (h : ∀ d : Derivation k F F, d v = 0) : ∃ A : k, algebraMap k F A = v := by
    by_contra! ne; obtain ⟨d,hd⟩ := Nonstationary.exists_derivation_one (trans_of_nonconstant (fun c ↦ (ne c).symm))
    exact one_ne_zero (hd.symm.trans (h d))
  obtain ⟨A,hA⟩ := old fun d ↦ (kill d).1
  obtain ⟨B,hB⟩ := old fun d ↦ (kill d).2
  exact ⟨A,B,hA,hB⟩

omit [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] in
theorem chord_value {s r : P} {t w : Q} : (P⊔Q).val (chord s r t w) =
    (4-((s:Ω)-t)*((r:Ω)-w))/(((s:Ω)-t)*((r:Ω)-w)) := by
  simp only [chord,distance,map_div₀,map_sub,map_mul,map_ofNat]; rfl

namespace Slice
variable (S : Slice s t)
abbrev L := curveField S.F (s:Ω)
abbrev R := curveField S.F (t:Ω)
abbrev l (x : P) : S.L := ⟨x,S.left x.2⟩
abbrev rgt (x : Q) : S.R := ⟨x,S.right x.2⟩

omit [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] in
theorem joint_le : P⊔Q ≤ (S.L⊔S.R).restrictScalars k := sup_le
  (fun _ h ↦ (le_sup_left : S.L ≤ S.L⊔S.R) (S.left h))
  (fun _ h ↦ (le_sup_right : S.R ≤ S.L⊔S.R) (S.right h))

omit [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] in
theorem map_sq {r : P} {w : Q} (sq : IsSquare (chord s r t w)) :
    IsSquare (chord (S.l s) (S.l r) (S.rgt t) (S.rgt w)) := by
  obtain ⟨v,e⟩ := sq
  let V : ↥(S.L⊔S.R) := ⟨(v:Ω),S.joint_le v.2⟩
  refine ⟨V,(S.L⊔S.R).val.injective ?_⟩
  have e' := congrArg (P⊔Q).val e
  change (S.L⊔S.R).val (chord _ _ _ _) = (S.L⊔S.R).val (V*V)
  rw [chord_value,map_mul] at e' ⊢
  exact e'

/-- Split after slicing two curve ends implies split *before* slicing. -/
theorem shared_of_square (hr : Transcendental k (r:Ω)) (hw : Transcendental k (w:Ω))
    (ru : r∈curveField k s) (wu : w∈curveField k t)
    (sq : IsSquare (chord (S.l s) (S.l r) (S.rgt t) (S.rgt w))) : SharedUnit s r t w := by
  let _ : IsAlgClosed S.F := S.closed
  have := Algebra.charZero_of_charZero k S.F
  have hy := S.ht.of_tower_top S.F
  have pull (D : IntermediateField S.F Ω) (z : D) (h : Transcendental S.F (z:Ω)) : Transcendental S.F z := fun a ↦ h (a.algHom D.val)
  obtain ⟨a,b,ha,hb⟩ := (closures_iff S.hs S.ht (pull _ _ S.hs) (pull _ _ (unary_stays_free _ S.hs hr (unary_val.mpr ru)))
    (pull _ _ hy) (pull _ _ (unary_stays_free _ hy hw (unary_val.mpr wu)))).mp sq
  have ea : OnUnit (s:Ω) (r:Ω) a b := congrArg Subtype.val ha
  have eb : OnUnit (t:Ω) (w:Ω) a b := congrArg Subtype.val hb
  obtain ⟨A,B,hA,hB⟩ := center_descends _ S.hs (unary_val.mpr ru) ea
  rw [← hA,← hB] at ea eb
  exact ⟨A,B,Subtype.ext (by change OnUnit (s:Ω) (r:Ω) A B; simpa only [OnUnit,← IsScalarTower.algebraMap_apply] using ea),
    Subtype.ext (by change OnUnit (t:Ω) (w:Ω) A B; simpa only [OnUnit,← IsScalarTower.algebraMap_apply] using eb)⟩

/-- A frozen second coordinate on the right plane still gives a pole: the
second coordinate on the independently sliced left curve is not frozen. -/
theorem nonsquare_frozen (hr : Transcendental k (r:Ω)) (ru : r∈curveField k s) (wf : (w:Ω)∈S.F) :
    ¬IsSquare (chord (S.l s) (S.l r) (S.rgt t) (S.rgt w)) := by
  let _ : IsAlgClosed S.F := S.closed
  have := Algebra.charZero_of_charZero k S.F
  have := curveField_closed (k := S.F) (s:Ω)
  have := Algebra.charZero_of_charZero k Ω
  have := Algebra.charZero_of_charZero S.F S.L
  have ht := clock_parameter (S.ht.of_tower_top S.F)
  obtain ⟨b,hb⟩ := exists_sheet ht (clock_parameter S.hs).trans
  obtain ⟨C⟩ := chart S.L S.R ht (separate_closures S.ht) (AlgHom.id S.F S.L) b
  apply C.mismatch (s := S.l s) (t := S.rgt t) (r := S.l r) (w := S.rgt w) hb.symm
  have hw := b.commutes (⟨_,wf⟩ : S.F)
  intro e; have eq : (r:Ω) = w := congrArg Subtype.val (e.trans hw)
  exact unary_stays_free _ S.hs hr (unary_val.mpr ru) (eq ▸ isAlgebraic_algebraMap (⟨_,wf⟩ : S.F))
end Slice
end
end Audit104.PacketPlane
