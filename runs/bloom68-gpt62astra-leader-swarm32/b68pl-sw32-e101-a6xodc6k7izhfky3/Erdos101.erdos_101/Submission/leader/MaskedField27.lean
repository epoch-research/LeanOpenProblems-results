import Submission.RankField27

/-! A measurable subfamily on just the active coordinate occurrences after rate pruning and
component selection, without conditioning away any previously observed primary facts. -/
namespace Erdos101.MaskedField27
open PrimaryType8 MeasureTheory MvPolynomial Set
noncomputable section
variable {ι Ω : Type*}

open Classical in
/-- Deactivate a variable by substituting literal zero. -/
def keep {B : Type*} [Zero B] (T : Set ι) (x : ι → B) (i : ι) := if i ∈ T then x i else 0
@[simp] lemma keep_in {B : Type*} [Zero B] {T : Set ι} (x : ι → B) {i : ι} (hi : i ∈ T) : keep T x i = x i :=
  if_pos hi
@[simp] lemma keep_out {B : Type*} [Zero B] {T : Set ι} (x : ι → B) {i : ι} (hi : i ∉ T) : keep T x i = 0 :=
  if_neg hi

def cut (T : Set ι) : PrimaryType8.Poly ι →ₐ[ℚ] PrimaryType8.Poly ι := aeval (keep T X)
@[simp] lemma cut_X (T : Set ι) (i : ι) : cut T (X i) = keep T X i := aeval_X _ _

lemma eval_cut {B : Type*} [CommSemiring B] [Algebra ℚ B] (x : ι → B) (T : Set ι) (p : PrimaryType8.Poly ι) :
    aeval x (cut T p) = aeval (keep T x) p := by
  have h : (aeval x).comp (cut T) = aeval (keep T x) := by
    apply MvPolynomial.algHom_ext; intro i
    by_cases hi : i ∈ T <;> simp [hi]
  exact DFunLike.congr_fun h p

lemma cut_congr (p : PrimaryType8.Poly ι) (T U : Set ι) (h : ∀ i ∈ p.vars, i ∈ T ↔ i ∈ U) : cut T p = cut U p := by
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro i hi _
  by_cases ht : i ∈ T
  · simp [ht,(h i hi).mp ht]
  · simp [ht,(h i hi).not.mp ht]

theorem cut_fixed {p : PrimaryType8.Poly ι} {T : Set ι} (h : ∀ i ∈ p.vars, i ∈ T) : cut T p = p := by
  rw [cut_congr p T univ (fun i hi => ⟨fun _ => trivial,fun _ => h i hi⟩)]
  have : keep (univ : Set ι) (X (R:=ℚ)) = X := funext (fun i => keep_in _ (Set.mem_univ i))
  simp only [cut,this,aeval_X_left,AlgHom.id_apply]

/-- The masked diagram is finitely realizable by the *same* real assignments, masking
inactive indices only; this includes assignments to finitely many mixed queries. -/
def diag (D : Diagram ι) (T : Set ι) : Diagram ι where
  zeroSet := (cut T) ⁻¹' D.zeroSet
  consistent P := by
    classical
    obtain ⟨x,h⟩ := D.consistent (P.image (cut T))
    exact ⟨keep T x, fun p hp => by simpa only [eval_cut,mem_preimage] using h _ (Finset.mem_image_of_mem _ hp)⟩

def sign {D : Diagram ι} (S : Signs D) (T : Set ι) : Signs (diag D T) where
  nonnegative := (cut T) ⁻¹' S.nonnegative
  realize P := by
    classical
    obtain ⟨x,h⟩ := S.realize (P.image (cut T))
    exact ⟨keep T x, fun p hp => by simpa only [eval_cut,mem_preimage,diag] using h _ (Finset.mem_image_of_mem _ hp)⟩

section Measurability
variable [MeasurableSpace Ω]
lemma measurable_cut [Countable ι] (T : Ω → Set ι) (hT : ∀ i, MeasurableSet {w | i ∈ T w})
    (f : Ω → Set (PrimaryType8.Poly ι)) (hf : ∀ p, MeasurableSet {w | p ∈ f w}) (p : PrimaryType8.Poly ι) :
    MeasurableSet {w | cut (T w) p ∈ f w} := by
  classical
  suffices {w | cut (T w) p ∈ f w} = ⋃ u : Finset ι,
      {w | (∀ i ∈ p.vars, i ∈ T w ↔ i ∈ u) ∧ cut (u : Set ι) p ∈ f w} by
    rw [this]
    refine MeasurableSet.iUnion fun u => MeasurableSet.inter ?_ (hf _)
    change MeasurableSet {w | ∀ i ∈ p.vars, i ∈ T w ↔ i ∈ u}
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    by_cases hu : i ∈ u
    · simpa only [hu, iff_true] using hT i
    · simp only [hu, iff_false]; exact (hT i).compl
  ext w
  simp only [mem_ofPred_eq,mem_iUnion]
  constructor
  · intro h
    let u := p.vars.filter (· ∈ T w)
    have h' (i : ι) (hi : i ∈ p.vars) : i ∈ T w ↔ i ∈ u := by simp [u,hi]
    exact ⟨u,h', by rwa [← cut_congr p (T w) u h']⟩
  · rintro ⟨u,hu,h⟩
    rwa [cut_congr p _ u hu]

/-- Pull an ambient family to an extension (e.g. uniform component selection) and keep
just retained coordinates. No reconfiguration of the stationary law is required. -/
def family {Ω' : Type*} [MeasurableSpace Ω'] [Countable ι] (A : FieldFamily Ω ι)
    (base : Ω' → Ω) (hb : Measurable base) (T : Ω' → Set ι) (hT : ∀ i, MeasurableSet {w | i ∈ T w}) : FieldFamily Ω' ι where
  D w := diag (A.D (base w)) (T w)
  S w := sign (A.S (base w)) (T w)
  mz := measurable_cut T hT _ (fun p => hb (A.mz p))
  ms := measurable_cut T hT _ (fun p => hb (A.ms p))

end Measurability

section Algebra
variable (D : Diagram ι) (T : Set ι)
private def incl₀ : (diag D T).CoordRing →ₐ[ℚ] D.CoordField :=
  Ideal.Quotient.liftₐ (diag D T).I (aeval (keep T D.x)) (fun p hp => by
    rw [← eval_cut,D.eval_x_zero]; exact hp)

private lemma incl₀_mk (p : PrimaryType8.Poly ι) :
    incl₀ D T (Ideal.Quotient.mk (diag D T).I p) = aeval (keep T D.x) p := rfl

private lemma incl₀_injective : Function.Injective (incl₀ D T) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker,incl₀_mk,← eval_cut,D.eval_x_zero] at hx
  exact (Ideal.mem_bot).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

/-- Quotient field of the masked diagram, identified inside its honest parent field, even
when the entire parent is not finitely generated. -/
def incl : (diag D T).CoordField →ₐ[ℚ] D.CoordField := IsFractionRing.liftAlgHom (incl₀_injective D T)

lemma incl_x (i : ι) : incl D T ((diag D T).x i) = keep T D.x i := by
  simp only [incl, Diagram.x,IsFractionRing.coe_liftAlgHom,IsFractionRing.lift_algebraMap]
  exact (incl₀_mk D T _).trans (aeval_X _ _)

lemma incl_eval (p : PrimaryType8.Poly ι) :
    incl D T (aeval (diag D T).x p) = aeval D.x (cut T p) := by
  rw [eval_cut]
  have hh : (incl D T).comp (aeval (diag D T).x) = aeval (keep T D.x) := by
    apply MvPolynomial.algHom_ext; intro i; simpa only [AlgHom.comp_apply,aeval_X] using incl_x D T i
  exact DFunLike.congr_fun hh _

lemma incl_le (S : Signs D) (x y : (diag D T).CoordField) :
    S.order.le (incl D T x) (incl D T y) ↔ (sign S T).order.le x y := by
  rw [S.order_le_iff, (sign S T).order_le_iff, ← map_sub]
  obtain ⟨p,q,hq,e⟩ := (diag D T).rational (y-x)
  rw [← e, map_div₀,incl_eval,incl_eval]
  have hq' : aeval D.x (cut T q) ≠ 0 := by rw [← incl_eval]; exact (map_ne_zero _).mpr hq
  rw [S.frac_mem _ _ hq', (sign S T).frac_mem _ _ hq]
  change _ ↔ cut T (p*q) ∈ S.nonnegative
  rw [map_mul]

/-- Every *mixed* polynomial supported on active occurrences has exactly the parent value
through the single field embedding, not just an individual real witness. -/
lemma active_polynomial (p : PrimaryType8.Poly ι) (hp : ∀ i ∈ p.vars, i ∈ T) :
    incl D T (aeval (diag D T).x p) = aeval D.x p := by rw [incl_eval,cut_fixed hp]

/-- Join of exactly the surviving raw coordinate occurrences. -/
abbrev active : IntermediateField ℚ D.CoordField := IntermediateField.adjoin ℚ (D.x '' T)

theorem incl_range : (incl D T).fieldRange = active D T := by
  rw [AlgHom.fieldRange_eq_map, ← (diag D T).adjoin_all,IntermediateField.adjoin_map,← Set.range_comp]
  have he : incl D T ∘ (diag D T).x = keep T D.x := funext (incl_x D T)
  rw [he]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i,rfl⟩; by_cases hii : i ∈ T
    · rw [keep_in _ hii]; exact IntermediateField.subset_adjoin _ _ ⟨i,hii,rfl⟩
    · rw [keep_out _ hii]; exact zero_mem _
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨i,keep_in _ hi⟩

def intoActive : (diag D T).CoordField →+* active D T where
  toFun x := ⟨incl D T x,show incl D T x ∈ active D T by rw [← incl_range]; exact ⟨_,rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  map_add' x y := Subtype.ext ((incl D T).map_add _ _)

def equivActive : (diag D T).CoordField ≃ₐ[ℚ] active D T := by
  refine (RingEquiv.ofBijective (intoActive D T) ⟨(intoActive D T).injective, ?_⟩).toRatAlgEquiv
  rintro ⟨x,hx⟩
  rw [← incl_range] at hx
  obtain ⟨v,hv⟩ := hx
  exact ⟨v,Subtype.ext hv⟩

lemma equivActive_apply (v : (diag D T).CoordField) : ((equivActive D T v : active D T) : D.CoordField) = incl D T v := rfl

/-- Finite generation from any finite retained seed spanning all other active coordinates
in the *parent* field. No statement about the unused raw variables is required. -/
theorem fg_seed (seed : Finset ι) (hsub : (seed : Set ι) ⊆ T)
    (h : ∀ i ∈ T, D.x i ∈ IntermediateField.adjoin ℚ (D.x '' (seed : Set ι))) :
    Algebra.EssFiniteType ℚ (diag D T).CoordField ∧ Algebra.EssFiniteType ℚ (active D T) := by
  let U := IntermediateField.adjoin ℚ (D.x '' (seed : Set ι))
  have hU : U = active D T := le_antisymm
    (IntermediateField.adjoin.mono _ _ _ (Set.image_mono hsub))
    (IntermediateField.adjoin_le_iff.mpr (Set.image_subset_iff.mpr h))
  constructor
  · apply (diag D T).essFiniteType_of_seed seed
    intro i
    let V := IntermediateField.adjoin ℚ ((diag D T).x '' (seed : Set ι))
    change (diag D T).x i ∈ V
    have hV : V.map (incl D T) = U := by
      dsimp only [V,U]; rw [IntermediateField.adjoin_map,Set.image_image]
      apply congrArg (IntermediateField.adjoin ℚ)
      exact Set.image_congr fun j hj => (incl_x D T j).trans (keep_in _ (hsub hj))
    have hm : incl D T ((diag D T).x i) ∈ V.map (incl D T) := by
      rw [hV,hU,← incl_range]; exact ⟨_,rfl⟩
    obtain ⟨a,ha,heq⟩ := hm
    rwa [(incl D T).injective heq] at ha
  · have hh := IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_def.mpr ⟨_,seed.finite_toSet.image _,hU⟩)
    rw [show DivisionRing.toRatAlgebra = (active D T).algebra' from Subsingleton.elim _ _]
    exact hh

end Algebra

section Relabel
variable {κ : Type*} {D : Diagram ι} {E : Diagram κ} (e : ι ≃ κ) {T : Set ι} {U : Set κ}

lemma mask_rename (h : ∀ i, i ∈ T ↔ e i ∈ U) (p : PrimaryType8.Poly ι) :
    cut U (rename e p) = rename e (cut T p) := by
  have hh : (cut U).comp (rename e) = (rename e).comp (cut T) := by
    apply MvPolynomial.algHom_ext; intro i
    by_cases hT : i ∈ T <;> simp [hT,←h i]
  exact DFunLike.congr_fun hh p

lemma preserves (hd : D.Preserves E e) (h : ∀ i, i ∈ T ↔ e i ∈ U) :
    (diag D T).Preserves (diag E U) e := by
  intro p
  change cut T p ∈ D.zeroSet ↔ cut U (rename e p) ∈ E.zeroSet
  rw [mask_rename e h,hd]

def relabel (hd : D.Preserves E e) (h : ∀ i, i ∈ T ↔ e i ∈ U) :=
  (diag D T).relabel (diag E U) e (preserves e hd h)

theorem relabel_x (hd : D.Preserves E e) (h : ∀ i, i ∈ T ↔ e i ∈ U) (i : ι) :
  relabel e hd h ((diag D T).x i) = (diag E U).x (e i) := (diag D T).relabel_x _ _ _ _

theorem relabel_le (S : Signs D) (S' : Signs E) (hd : D.Preserves E e)
    (hs : ∀ p, p ∈ S.nonnegative ↔ rename e p ∈ S'.nonnegative) (h : ∀ i, i ∈ T ↔ e i ∈ U)
    (x y : (diag D T).CoordField) : (sign S' U).order.le (relabel e hd h x) (relabel e hd h y) ↔ (sign S T).order.le x y := by
  apply (sign S T).relabel_le _ _ _ _
  intro p
  change cut T p ∈ S.nonnegative ↔ cut U (rename e p) ∈ S'.nonnegative
  rw [mask_rename e h,hs]

/-- The inclusion into the ambient field intertwines the intrinsic coordinate transport
exactly; in particular every closure of algebraic gain products is transported faithfully. -/
theorem relabel_natural (hd : D.Preserves E e) (h : ∀ i, i ∈ T ↔ e i ∈ U) (x : (diag D T).CoordField) :
    incl E U (relabel e hd h x) = D.relabel E e hd (incl D T x) := by
  have hh : (incl E U).comp (relabel e hd h).toAlgHom = (D.relabel E e hd).toAlgHom.comp (incl D T) := by
    apply (diag D T).field_ext; intro i
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,relabel_x,incl_x]
    by_cases hi : i ∈ T
    · simp only [keep_in _ hi,keep_in _ ((h _).mp hi),D.relabel_x]
    · simp only [keep_out _ hi,keep_out _ ((h _).not.mp hi),map_zero]
  exact DFunLike.congr_fun hh x

end Relabel

section Actual
open PrimaryMarks27 StationaryLimit27
variable {A K : Type*} (base : Ω → Space A K) (T : Ω → Set (Rank × K))

abbrev RowField (w : Ω) := (diag (RankField27.diag (base w)) (T w)).CoordField
abbrev rc (w : Ω) := (diag (RankField27.diag (base w)) (T w)).x
abbrev rowOrder (w : Ω) : LinearOrder (RowField base T w) := (sign (RankField27.sig (base w)) (T w)).order

theorem row_ordered (w : Ω) : letI := rowOrder base T w; IsStrictOrderedRing (RowField base T w) :=
  (sign (RankField27.sig _) _).strictOrdered

def rowFamily [MeasurableSpace Ω] [MeasurableSpace A] [Countable K] (hb : Measurable base) (hT : ∀ i, MeasurableSet {w | i ∈ T w}) :=
  family (RankField27.family (A:=A) (K:=K)) base hb T hT

theorem coordinate_section [MeasurableSpace Ω] [MeasurableSpace A] [Countable K] (hb : Measurable base) (hT : ∀ i, MeasurableSet {w | i ∈ T w})
    (i : Rank × K) : (rowFamily base T hb hT).Section (fun w => rc base T w i) := by
  have h := (rowFamily base T hb hT).eval_poly (X i)
  change (rowFamily base T hb hT).Section (fun w => aeval (rc base T w) (X (R:=ℚ) i)) at h
  simpa only [aeval_X] using h

theorem correct (w : Ω) (p : PrimaryMarks27.Poly K) (hp : ∀ i ∈ p.vars, i ∈ T w) :
    (aeval (rc base T w) p = 0 ↔ TotalType27.bit (base w) p = 0) ∧
    ((rowOrder base T w).le 0 (aeval (rc base T w) p) ↔ TotalType27.bit (base w) p ≠ 1) := by
  constructor
  · rw [Diagram.eval_x_zero]; change TotalType27.bit (base w) (cut (T w) p) = 0 ↔ _
    rw [cut_fixed hp]
  · change (sign _ _).order.le _ _ ↔ _
    rw [Signs.poly_nonneg]; change TotalType27.bit (base w) (cut (T w) p) ≠ 1 ↔ _
    rw [cut_fixed hp]

theorem finite_of_seed (w : Ω) (s : Finset (Rank × K)) (hs : (s:Set _) ⊆ T w)
    (h : ∀ i ∈ T w, RankField27.coords (base w) i ∈ IntermediateField.adjoin ℚ (RankField27.coords (base w) '' (s:Set _))) :
    Algebra.EssFiniteType ℚ (RowField base T w) := (fg_seed _ _ _ hs h).1

variable (act : Rank → Ω → Ω) (hbase : ∀ g w, base (act g w) = shift g (base w))
    (hm : ∀ g w i, i ∈ T (act g w) ↔ move g i ∈ T w)
include hbase in
lemma row_preserves (g : Rank) (w : Ω) :
    (RankField27.diag (base (act g w))).Preserves (RankField27.diag (base w)) (RankField27.translate g) := by
  rw [hbase]; exact RankField27.preserves _ _

/-- Even on a larger probability space the field cocycle follows the actual translated
variables, without the selected basis of the seed being a covariant choice. -/
def rowRelabel (g : Rank) (w : Ω) : RowField base T (act g w) ≃ₐ[ℚ] RowField base T w :=
  relabel (RankField27.translate g) (row_preserves base act hbase g w) (hm g w)

theorem rowRelabel_coord (g : Rank) (w : Ω) (i : Rank × K) :
    rowRelabel base T act hbase hm g w (rc base T (act g w) i) = rc base T w (move g i) :=
  relabel_x _ _ _ _

theorem rowRelabel_le (g : Rank) (w : Ω) (x y : RowField base T (act g w)) :
    (rowOrder base T w).le (rowRelabel base T act hbase hm g w x) (rowRelabel base T act hbase hm g w y) ↔
    (rowOrder base T (act g w)).le x y := by
  apply relabel_le (RankField27.translate g) (RankField27.sig _) (RankField27.sig _) _ _ _
  rw [hbase]; exact RankField27.sig_preserves _ _

end Actual
end
end Erdos101.MaskedField27
#print axioms Erdos101.MaskedField27.family
#print axioms Erdos101.MaskedField27.active_polynomial
#print axioms Erdos101.MaskedField27.equivActive
#print axioms Erdos101.MaskedField27.fg_seed
#print axioms Erdos101.MaskedField27.incl_le
#print axioms Erdos101.MaskedField27.relabel_natural
#print axioms Erdos101.MaskedField27.finite_of_seed
#print axioms Erdos101.MaskedField27.rowRelabel_coord
#print axioms Erdos101.MaskedField27.rowRelabel_le
#print axioms Erdos101.MaskedField27.correct
