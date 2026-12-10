import Submission.Proof.PacketPlanePositionRank
import Submission.Proof.PacketPlaneRaw

/-! # Rank one of the actual spokes gives equal classes over endpoint × decoration
Instead of extending a sign automorphism to the ambient complex numbers,
we use its quadratic minimal polynomial: a small-field annihilator of the
selected site must also kill its sibling if that site still has degree two. -/
namespace Audit104.PacketCurve
noncomputable section
open ChordDivisor PacketPlane IntermediateField RectangleIncidence Set Polynomial
open scoped Classical ComplexConjugate
variable {k : Subfield ℂ} {P Q Z : IntermediateField k ℂ}

private theorem quadratic {N : Subfield ℂ} {a b z : ℂ} (A : Holds N a) (B : Holds N b)
    (ab : a≠b) (az : ‖a-z‖=1) (bz : ‖b-z‖=1) :
    ∃ f : N[X], f.Monic ∧ f.natDegree=2 ∧ aeval z f=0 ∧ aeval (a+b-z) f=0 := by
  let x : N := ⟨a,A.1⟩; let y : N := ⟨b,B.1⟩
  let v : N := (x-y)/((⟨_,A.2⟩:N)-⟨_,B.2⟩)
  let q := (X-C x)*(X-C y)
  have lt : (C v).degree < q.degree := degree_C_le.trans_lt (by dsimp [q]; rw [degree_mul,degree_X_sub_C,degree_X_sub_C]; decide)
  have e : (z-a)*(z-b)+(a-b)/(conj a-conj b)=0 := by simpa only [PairRoots.chord,IsRoot,eval_add,eval_mul,eval_sub,eval_X,eval_C] using PairRoots.isRoot_chord_of_unit ab az bz
  refine ⟨q+C v,((monic_X_sub_C x).mul (monic_X_sub_C y)).add_of_left lt,?_,?_,?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt lt,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C]
  · simp only [q,map_add,map_mul,map_sub,aeval_X,aeval_C]; exact e
  · simp only [q,map_add,map_mul,map_sub,aeval_X,aeval_C]; change (a+b-z-a)*(a+b-z-b)+(a-b)/(conj a-conj b)=0
    linear_combination e

private theorem sibling {M N : Subfield ℂ} (inc : M≤N) {a b z : ℂ} (sm : IsAlgebraic M z) (nz : z∉N)
    (A : Holds N a) (B : Holds N b) (ab : a≠b) (az : ‖a-z‖=1) (bz : ‖b-z‖=1) : IsAlgebraic M (a+b-z) := by
  obtain ⟨f,fm,deg,fz,fs⟩ := quadratic A B ab az bz
  have int : IsIntegral N z := ⟨f,fm,fz⟩
  have min : f=minpoly N z := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) fm (minpoly.dvd N z fz)
    (deg ▸ (minpoly.two_le_natDegree_iff int).mpr (fun ⟨v,h⟩ ↦ nz ((show (v:ℂ)=z from h) ▸ v.2)))
  obtain ⟨g,gn,gz⟩ := sm
  let i := Subfield.inclusion inc
  have val (v : ℂ) : aeval v (g.map i) = aeval v g := (eval₂_map i _ v : _)
  have dvd := minpoly.dvd N z ((val z).trans gz); rw [← min] at dvd
  exact ⟨g,gn,(val _).symm.trans (eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ dvd fs)⟩

variable [IsAlgClosed k]
variable (D : PacketPlane.Array P Q Z)

abbrev sideClass (i : Fin 7) := chord (D.a i).p (D.a i).q D.c.p D.c.q
abbrev sideRoot (i : Fin 7) := root (D.a i).pt D.c.pt (D.h i)
abbrev joint (_D : PacketPlane.Array P Q Z) := (P⊔Z).toSubfield

omit [IsAlgClosed k] in
private theorem side_pins (i) : Holds (joint D) (D.a i).pt ∧ Holds (joint D) D.c.pt :=
  ⟨⟨(le_sup_left : P≤P⊔Z) (D.a i).p.2,(le_sup_left : P≤P⊔Z) (D.a i).holds.2⟩,
   ⟨(le_sup_right : Z≤P⊔Z) D.c.p.2,(le_sup_right : Z≤P⊔Z) D.c.holds.2⟩⟩

omit [IsAlgClosed k] in
private theorem side_sq (i) : sideRoot D i ^ 2 = (sideClass D i:ℂ) := by
  change _=disc _ ((D.a i).q:ℂ) _ (D.c.q:ℂ); rw [(D.a i).dual,D.c.dual]; exact root_sq (D.proper.ac i) (D.proper.au i) (D.proper.cu i)

private theorem side_out_closed [IsAlgClosed P] [IsAlgClosed Z] (stab : ∀ z∈k, conj z∈k) (nc : D.c.Nonconstant) {i} (pl : (D.a i).Plane) : D.h i ∉ joint D := by
  intro h
  have ii : Complex.I ∈ joint D := (P⊔Z).algebraMap_mem (⟨_,imag_mem⟩:k)
  have hm := (root_mem_iff ii (side_pins D i).1.1 (side_pins D i).2.1 (D.proper.ac i)).mpr h
  exact plane_nonsquare D.xc ((D.a i).trans ((D.a i).nonconstant_of_plane stab pl)) (D.c.trans nc) (.inl pl)
    ⟨⟨_,hm⟩,Subtype.ext (by change (sideClass D i:ℂ)=sideRoot D i*sideRoot D i; rw [← side_sq,sq])⟩

omit [IsAlgClosed k] in
private theorem sat_closed (U : IntermediateField k ℂ) : IsAlgClosed (saturated U) :=
  (algebraicClosure.isAlgClosure (adjoin k (U : Set ℂ)) ℂ).isAlgClosed

/-- A single plane-end/decoration chord is nonsplit, even on the full
separate closures. In particular the actual site is outside the raw joint. -/
theorem side_out (stab : ∀ z∈k, conj z∈k) (nc : D.c.Nonconstant) {i} (pl : (D.a i).Plane) : D.h i ∉ joint D := by
  have : IsAlgClosed (saturated P) := sat_closed P; have : IsAlgClosed (saturated Z) := sat_closed Z
  have bigger := side_out_closed D.enlarge stab nc ((D.a i).enlarge_plane.mpr pl)
  exact fun h ↦ bigger ((sup_le_sup (show P ≤ saturated P from subset_acl _) (show Z ≤ saturated Z from subset_acl _)) h)

theorem side_nonsquare (stab : ∀ z∈k, conj z∈k) (nc : D.c.Nonconstant) {i} (pl : (D.a i).Plane) :
    ¬ IsSquare (sideClass D i) := by
  rintro ⟨v,hv⟩
  have eq : sideRoot D i^2=(v:ℂ)^2 := (side_sq D i).trans (by rw [sq]; exact congrArg Subtype.val hv)
  apply side_out D stab nc pl ∘ (root_mem_iff (K := joint D) ((P⊔Z).algebraMap_mem (⟨_,imag_mem⟩:k))
    (side_pins D i).1.1 (side_pins D i).2.1 (D.proper.ac i)).mp
  change sideRoot D i ∈ joint D
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · exact e ▸ v.2
  · exact e ▸ (joint D).neg_mem v.2

omit [IsAlgClosed k] in
private theorem span {j} (curve : ¬D.c.Plane) (outside : D.h j∉joint D) [IsAlgClosed Z] :
    entries D.h ⊆ acl k (insert (D.h j) (iso D.c.pt)) := by
  let M := rankMat k; let C := iso D.c.pt; let H := C ∪ entries D.h
  have cm : C⊆curveField k D.c.pt := insert_subset (clock k D.c.pt).2 (singleton_subset_iff.mpr (D.c.dual ▸ unary_val.mpr (not_not.mp curve)))
  have dimC : M.eRk C≤1 := by
    have eq := M.eRk_closure_eq {D.c.pt}; rw [closure_eq_acl] at eq
    exact ((M.eRk_mono cm).trans_eq eq).trans (M.eRk_singleton_le _)
  have CZ : C ⊆ Z := insert_subset D.c.holds.1 (singleton_subset_iff.mpr D.c.holds.2)
  have notCl : D.h j ∉ M.closure C := by
    rw [show M.closure C = _ from closure_eq_acl C]; intro hh
    apply outside; apply (le_sup_right : Z ≤ P⊔Z)
    exact mem_of_algebraic Z (IsAlgebraic.tower_top_of_subalgebra_le (show (adjoin k C).toSubalgebra ≤ Z.toSubalgebra from adjoin_le_iff.mpr CZ) (mem_acl.mp hh))
  have line : M.eRk (insert (D.h j) C) = M.eRk C + 1 := Matroid.eRk_insert_eq_add_one ⟨trivial,notCl⟩
  have sub : insert (D.h j) C ⊆ H := insert_subset (.inr (mem_iUnion.mpr ⟨j,mem_insert ..⟩)) subset_union_left
  have le := (tsub_le_iff_right.mp D.spoke_rank).trans (add_le_add_left dimC _)
  have eq := (M.isRkFinite_of_finite ((toFinite C).insert _)).closure_eq_closure_of_subset_of_eRk_ge_eRk sub (line ▸ (le.trans_eq (add_comm ..)))
  have inc := subset_union_right.trans (M.subset_closure H (subset_univ _)); rw [← eq,show M.closure (insert (D.h j) C)=_ from closure_eq_acl _] at inc
  exact inc

/-- Every actual site lies in the binary closure of the decoration and a
single plane position's selected site. -/
theorem spoke_span (stab : ∀ z∈k, conj z∈k) (nc : D.c.Nonconstant) (curve : ¬D.c.Plane)
    {j} (aj : (D.a j).Plane) : entries D.h ⊆ acl k (insert (D.h j) (iso D.c.pt)) := by
  have : IsAlgClosed (saturated P) := sat_closed P; have : IsAlgClosed (saturated Z) := sat_closed Z
  exact span D.enlarge (fun cp ↦ curve (D.c.enlarge_plane.mp cp)) (side_out_closed D.enlarge stab nc ((D.a j).enlarge_plane.mpr aj))

theorem pin_outside_span (stab : ∀ z∈k, conj z∈k) {i} (ai : (D.a i).Plane) (j : Fin 7)
    (hi : D.h i∈acl k (insert (D.h j) (iso D.c.pt))) : (D.a i).pt∉acl k (insert (D.h j) (iso D.c.pt)) := by
  let S := insert (D.h j) (iso D.c.pt); let M := adjoin k S; let F := acl k S
  have cm : Holds F.toSubfield D.c.pt := ⟨subset_acl _ (.inr (mem_insert ..)),subset_acl _ (.inr (.inr rfl))⟩
  intro pm
  have pM := dual_closed (dual_closed cm hi ((norm_sub_rev ..).trans (D.proper.cu i))) pm (D.proper.au i)
  let U := curveField Z (D.h j)
  have small : M ≤ (Z⟮D.h j⟯).restrictScalars k := adjoin_le_iff.mpr (insert_subset (mem_adjoin_simple_self Z _)
    (insert_subset (Z⟮D.h j⟯.algebraMap_mem D.c.p) (singleton_subset_iff.mpr (D.c.dual ▸ Z⟮D.h j⟯.algebraMap_mem D.c.q))))
  have inc {v : ℂ} (h : v∈F) : v∈U := mem_acl.mpr (IsAlgebraic.tower_top_of_subalgebra_le
    (show M.toSubalgebra ≤ (Z⟮D.h j⟯.restrictScalars k).toSubalgebra from small) (mem_acl.mp h))
  have ind := PairFree.indep Z P D.xc.symm (pair_indep ((D.a i).trans ((D.a i).nonconstant_of_plane stab ai)) (show Transcendental k⟮(D.a i).p⟯ (D.a i).q from fun h ↦ ai (mem_acl.mpr h)))
  have corr : ∀ l : Fin 2, (P.val ∘ ![(D.a i).p,(D.a i).q]) l ∈ acl Z (range (fun _ : Fin 2 ↦ D.h j)) := by
    rw [range_const]; intro l; fin_cases l; exact inc pM.1; change ((D.a i).q:ℂ)∈U; rw [(D.a i).dual]; exact inc pM.2
  exact Fin.zero_ne_one ((independent_of_acl ind corr).injective (a₁ := 0) (a₂ := 1) rfl)

/-- The actual selected roots agree modulo squares over `P ⊔ Z`, not over the
lift field. They are both nonsplit. Only the XY spoke-rank bound and XZ
independence are used on this side. -/
theorem side_classes (stab : ∀ z∈k, conj z∈k) (nc : D.c.Nonconstant) (curve : ¬D.c.Plane)
    {i j} (ai : (D.a i).Plane) (aj : (D.a j).Plane) : IsSquare (sideClass D i/sideClass D j) := by
  let K := joint D
  let E := K⟮D.h j⟯
  let S := insert (D.h j) (iso D.c.pt); let M := adjoin k S
  have J := side_pins D j; have I := side_pins D i
  have liftK {x : ℂ} (h : x∈K) : x∈E := E.algebraMap_mem (⟨_,h⟩:K)
  have liftZ {x : ℂ} (h : x∈Z) : x∈E := liftK ((le_sup_right : Z≤P⊔Z) h)
  have lift {a} (h : Holds K a) : Holds E.toSubfield a := ⟨liftK h.1,liftK h.2⟩
  have jE := mem_adjoin_simple_self K (D.h j)
  have subE : M.toSubfield ≤ E.toSubfield := by
    rw [adjoin_toSubfield,Subfield.closure_le]; refine union_subset (fun _ ⟨v,ev⟩ ↦ ev ▸ liftK ((P⊔Z).algebraMap_mem v)) ?_
    exact insert_subset jE (insert_subset (liftZ D.c.holds.1) (singleton_subset_iff.mpr (liftZ D.c.holds.2)))
  have spans := spoke_span D stab nc curve aj
  have hi : D.h i ∈ acl k S := spans (mem_iUnion.mpr ⟨i,mem_insert ..⟩)
  have hE : D.h i ∈ E := by
    by_contra n
    have flip := sibling subE (mem_acl.mp hi) n (lift I.1) (lift I.2) (D.proper.ac i) (D.proper.au i) (D.proper.cu i)
    let F := acl k S
    have cm : Holds F.toSubfield D.c.pt := ⟨subset_acl _ (.inr (mem_insert ..)),subset_acl _ (.inr (.inr rfl))⟩
    have pm : (D.a i).pt ∈ F := by
      have hm := F.sub_mem (F.add_mem (mem_acl.mpr flip : (D.a i).pt+D.c.pt-D.h i∈F) hi) cm.1
      simpa only [sub_add_cancel,add_sub_cancel_right] using hm
    exact pin_outside_span D stab ai j hi pm
  obtain ⟨f,fm,fd,zero,_⟩ := quadratic J.1 J.2 (D.proper.ac j) (D.proper.au j) (D.proper.cu j)
  have hint : IsIntegral K (D.h j) := ⟨f,fm,zero⟩
  have : FiniteDimensional K E := adjoin.finiteDimensional hint
  have bound : Module.finrank K E≤2 := (adjoin.finrank hint).trans_le (fd ▸ natDegree_le_of_dvd (minpoly.dvd K _ zero) fm.ne_zero)
  have ii : Complex.I∈K := (P⊔Z).algebraMap_mem (⟨_,imag_mem⟩:k)
  have rootE {l} (hl : D.h l ∈ E) : sideRoot D l ∈ E := (root_mem_iff (K := E.toSubfield) (liftK ii) (liftK (side_pins D l).1.1) (liftK I.2.1) (D.proper.ac l)).mpr hl
  let ri : E := ⟨_,rootE hE⟩; let rj : E := ⟨_,rootE jE⟩
  have out {l} (hl : (D.a l).Plane) (m : sideRoot D l∈E) : (⟨_,m⟩ : E)∉range (algebraMap K E) := by
    rintro ⟨u,hu⟩; exact side_out D stab nc hl ((root_mem_iff ii (side_pins D l).1.1 I.2.1 (D.proper.ac l)).mp
      (show sideRoot D l∈K by rw [← (show (u:ℂ)=sideRoot D l from congrArg Subtype.val hu)]; exact u.2))
  have base {l} (m : sideRoot D l∈E) : (⟨_,m⟩ : E)^2 ∈ range (algebraMap K E) := ⟨sideClass D l,Subtype.ext (side_sq D l).symm⟩
  obtain ⟨u,hu⟩ := quotient_in_base (x := ri) (y := rj) bound (out ai _) (out aj _) (base _) (base _)
  refine ⟨u,Subtype.ext ?_⟩; change (sideClass D i:ℂ)/(sideClass D j:ℂ)=(u:ℂ)*(u:ℂ)
  rw [show (u:ℂ)=sideRoot D i/sideRoot D j from congrArg Subtype.val hu,← side_sq,← side_sq,← div_pow,sq]

end
end Audit104.PacketCurve
