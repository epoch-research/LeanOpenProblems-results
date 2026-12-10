import FormalConjecturesUtil

/-! # Scalar extension in a ragged field-valued array

A projection `p : E → I` carries its ultrafilter to `I`. Unary data in an
ambient field `L` and arbitrary edge data in varying smaller fields `c (p e)`
are linearly disjoint over the corresponding unary smaller coefficients.
There is no independence hypothesis on the projection or its fibers. -/

noncomputable section
namespace Erdos104.RaggedScalars

open Filter
open scoped TensorProduct

variable {I E ι L : Type*} [Field L]

abbrev UField (U : Ultrafilter I) (L : Type*) := Germ (U : Filter I) L
abbrev row (U : Ultrafilter I) := (Germ.coeRingHom (R := L) (U : Filter I))

/-- The coefficient field allowing an arbitrary `c i`-value at each index. -/
def small (U : Ultrafilter I) (c : I → Subfield L) : Subfield (UField U L) where
  carrier := {x | ∃ f : ∀ i,c i, row U (fun i ↦ (f i : L)) = x}
  add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨f+g,rfl⟩
  neg_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨-f,rfl⟩
  zero_mem' := ⟨0,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨f*g,rfl⟩
  inv_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨f⁻¹,rfl⟩
  one_mem' := ⟨1,rfl⟩

def valRow (U : Ultrafilter I) {c : I → Subfield L} (f : ∀ i, c i) : small U c :=
  ⟨row U (fun i ↦ (f i : L)),f,rfl⟩

private theorem row_sum [Fintype ι] (U : Ultrafilter I) {c : I → Subfield L}
    (b : ι → ∀ i, c i) (x : ι → I → L) :
    ∑ j, valRow U (b j) • row U (x j) = row U (fun i ↦ ∑ j, b j i • x j i) := by
  calc ∑ j, valRow U (b j) • row U (x j) = ∑ j, row U (fun i ↦ b j i • x j i) :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
    _ = _ := by rw [←map_sum]; congr; ext; simp

private theorem valRow_eq_zero {U : Ultrafilter I} {c : I → Subfield L} {f : ∀ i, c i} :
    valRow U f = 0 ↔ ∀ᶠ i in (U : Filter I), f i = 0 := by
  rw [Subtype.ext_iff]
  change (Germ.ofFun (l := (U : Filter I)) (fun i ↦ (f i : L)) = Germ.ofFun (fun _ ↦ 0)) ↔ _
  simp only [Germ.coe_eq, EventuallyEq]
  exact eventually_congr (Eventually.of_forall fun i ↦ by
    change ((f i : L) = ((0 : c i) : L)) ↔ _
    exact Subtype.coe_inj)

/-- An ultraproduct of algebraically closed coefficient subfields is
algebraically closed, including when those subfields vary. -/
theorem small_isAlgClosed (U : Ultrafilter I) (c : I → Subfield L) [∀ i, IsAlgClosed (c i)] :
    IsAlgClosed (small U c) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro P hp hpi
  let d := P.natDegree
  have hd : 0 < d := Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hpi)
  choose a ha using fun j ↦ (P.coeff j).property
  have hval (j : ℕ) : valRow U (a j) = P.coeff j := Subtype.ext (ha j)
  have topc : ∀ᶠ i in (U : Filter I), a d i ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    rw [← valRow_eq_zero,hval]
    exact fun hg ↦ hp.ne_zero (Polynomial.leadingCoeff_eq_zero.mp hg)
  let Q (i : I) := ∑ j ∈ Finset.range (d+1), (Polynomial.monomial j (a j i) : Polynomial (c i))
  have hcoeff (i) : (Q i).coeff d = a d i := by
    simp [Q,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.sum_ite_eq']
  have hh (i) (hi : a d i ≠ 0) : (Q i).degree ≠ 0 := by
    have hpos := Polynomial.le_degree_of_ne_zero ((hcoeff i) ▸ hi : (Q i).coeff d ≠ 0)
    intro hzero
    rw [hzero] at hpos
    exact hd.not_ge (WithBot.coe_le_coe.mp hpos)
  let z (i) : c i := if h : a d i ≠ 0 then (IsAlgClosed.exists_root (Q i) (hh i h)).choose else 0
  have hz : ∀ᶠ i in (U : Filter I), (Q i).IsRoot (z i) := topc.mono fun i hi ↦ by
    simpa [z,hi] using (IsAlgClosed.exists_root (Q i) (hh i hi)).choose_spec
  refine ⟨valRow U z,Subtype.ext ?_⟩
  change (small U c).subtype (P.eval (valRow U z)) = 0
  rw [Polynomial.eval_eq_sum_range,map_sum]
  have heq : (∑ i ∈ Finset.range (P.natDegree+1), (small U c).subtype (P.coeff i * valRow U z ^ i)) =
      row U (fun j ↦ ∑ i ∈ Finset.range (d+1), ↑(a i j * z j ^ i : c j)) := by
    calc _ = ∑ i ∈ Finset.range (d+1), row U (fun j ↦ ↑(a i j * z j ^ i : c j)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [←hval]
            rfl
         _ = _ := by rw [←map_sum]; congr; ext; simp
  rw [heq]
  apply Germ.coe_eq.mpr
  filter_upwards [hz] with i hi
  simp only [Polynomial.IsRoot,Q,Polynomial.eval_finsetSum,Polynomial.eval_monomial] at hi
  simpa using congrArg ((c i).subtype) hi

/-- Linear independence transfers in both directions, with genuinely varying
site coefficient fields. -/
theorem independent_iff [Fintype ι] (U : Ultrafilter I) (c : I → Subfield L) (x : ι → I → L) :
    LinearIndependent (small U c) (fun j ↦ row U (x j)) ↔
      ∀ᶠ i in (U : Filter I), LinearIndependent (c i) (fun j ↦ x j i) := by
  classical
  constructor
  · intro h
    by_contra hf
    have hbad := Ultrafilter.eventually_not.mpr hf
    have pick (i : I) : ∃ b : ι → c i, (∑ j, b j • x j i) = 0 ∧
        (¬LinearIndependent (c i) (fun j ↦ x j i) → ∃ j, b j ≠ 0) := by
      by_cases ht : LinearIndependent (c i) (fun j ↦ x j i)
      · exact ⟨0,by simp,fun hh ↦ (hh ht).elim⟩
      · rw [Fintype.linearIndependent_iff] at ht
        push Not at ht
        obtain ⟨b,hb,j,hj⟩ := ht
        exact ⟨b,hb,fun _ ↦ ⟨j,hj⟩⟩
    choose b hb hj using pick
    have h0 : (∑ j, valRow U (fun i ↦ b i j) • row U (x j)) = 0 := by
      rw [row_sum]
      exact Germ.coe_eq.mpr (Eventually.of_forall hb)
    have ha := Fintype.linearIndependent_iff.mp h _ h0
    have he : ∀ᶠ i in (U : Filter I), ∀ j, b i j = 0 :=
      eventually_all.mpr fun j ↦ valRow_eq_zero.mp (ha j)
    obtain ⟨i,hi1,hi2⟩ := (hbad.and he).exists
    obtain ⟨j,hjb⟩ := hj i hi1
    exact hjb (hi2 j)
  · intro h
    rw [Fintype.linearIndependent_iff]
    intro B hB j
    choose b hb using fun l ↦ (B l).property
    have hval l : valRow U (b l) = B l := Subtype.ext (hb l)
    simp_rw [←hval] at hB ⊢
    rw [row_sum] at hB
    have he : ∀ᶠ i in (U : Filter I), (∑ l, b l i • x l i) = 0 := Germ.coe_eq.mp hB
    apply valRow_eq_zero.mpr
    filter_upwards [h,he] with i hi hi0
    exact Fintype.linearIndependent_iff.mp hi _ hi0 j

/-- Pull back arbitrary unary data. -/
def lift (U : Ultrafilter E) (p : E → I) : UField (U.map p) L →+* UField U L where
  toFun x := x.compTendsto p (by rw [Ultrafilter.coe_map]; exact tendsto_map)
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := Germ.inductionOn₂ x y fun _ _ ↦ rfl
  map_mul' x y := Germ.inductionOn₂ x y fun _ _ ↦ rfl

@[simp] theorem lift_row (U : Ultrafilter E) (p : E → I) (x : I → L) :
    lift U p (row (U.map p) x) = row U (x ∘ p) := rfl

/-- Independent unary tuples stay independent over coefficients indexed by the
full incidence data. -/
theorem lift_independent [Fintype ι] (U : Ultrafilter E) (p : E → I)
    (c : I → Subfield L) (v : ι → UField (U.map p) L)
    (h : LinearIndependent (small (U.map p) c) v) :
    LinearIndependent (small U (c ∘ p)) (fun j ↦ lift U p (v j)) := by
  classical
  choose x hx using fun j ↦ Germ.inductionOn (v j) (p := fun y ↦ ∃ x, row (U.map p) x = y) fun x ↦ ⟨x,rfl⟩
  have eqv : (fun j ↦ row (U.map p) (x j)) = v := funext hx
  rw [←eqv] at h ⊢
  simp only [lift_row]
  rw [independent_iff] at h ⊢
  rwa [Ultrafilter.coe_map, eventually_map] at h


section Maps
variable (U : Ultrafilter E) (p : E → I) (c : I → Subfield L)
local notation "k₀" => small (U.map p) c
local notation "k₁" => small U (c ∘ p)
local notation "K₀" => UField (U.map p) L
local notation "K₁" => UField U L

/-- Pullback restricted to the smaller coefficients. -/
def scalarLift : k₀ →+* k₁ where
  toFun x := ⟨lift U p x.1, by
    obtain ⟨f,h⟩ := x.property
    rw [← h]
    exact ⟨fun e ↦ f (p e),rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

scoped instance scalar_algebra : Algebra k₀ k₁ := (scalarLift U p c).toAlgebra
scoped instance joint_algebra : Algebra k₀ K₁ := ((lift U p).comp (small (U.map p) c).subtype).toAlgebra

def unaryHom : K₀ →ₐ[k₀] K₁ := { lift U p with commutes' _ := rfl }
def markHom : k₁ →ₐ[k₀] K₁ := { (small U (c ∘ p)).subtype with commutes' _ := rfl }

/-- The actual product map into the field of marked data. -/
def joint : k₁ ⊗[k₀] K₀ →ₐ[k₀] K₁ :=
  Algebra.TensorProduct.lift (markHom U p c) (unaryHom U p c) (fun _ _ ↦ Commute.all ..)

private theorem ind_all {σ : Type*} {v : σ → K₀} (h : LinearIndependent k₀ v) :
    LinearIndependent k₁ (fun j ↦ lift U p (v j)) := by
  rw [linearIndependent_iff']
  intro S b hb
  have hI := lift_independent U p c (fun i : S ↦ v i.1) (h.comp _ Subtype.val_injective)
  have hz : (∑ i : S, b i.1 • lift U p (v i.1)) = 0 := by
    rw [Finset.sum_coe_sort S (fun i ↦ b i • lift U p (v i))]
    exact hb
  have hB := Fintype.linearIndependent_iff.mp hI (fun i ↦ b i.1) hz
  exact fun i hi ↦ hB ⟨i,hi⟩

theorem joint_injective : Function.Injective (joint U p c) := by
  classical
  suffices H : ∀ x, joint U p c x = 0 → x = 0 by
    intro x y h
    apply sub_eq_zero.mp
    exact H _ (by rw [map_sub,h,sub_self])
  intro x hx
  let basis := Module.Free.chooseBasis k₀ K₀
  obtain ⟨b,rfl⟩ := TensorProduct.eq_repr_basis_right basis x
  have hh := ind_all U p c basis.linearIndependent
  have hv : ∑ j ∈ b.support, b j • lift U p (basis j) = 0 := by
    simp only [joint, Finsupp.sum,map_sum,Algebra.TensorProduct.lift_tmul] at hx
    convert hx using 1
    apply Finset.sum_congr rfl
    intro i hi
    change ((b i : K₁) * lift U p (basis i)) = _
    rfl
  have hzero : b = 0 := Finsupp.ext fun i ↦ by
    by_cases hi : i ∈ b.support
    · exact linearIndependent_iff'.mp hh _ _ hv i hi
    · exact Finsupp.notMem_support_iff.mp hi
  simp [hzero]

variable (A : IntermediateField (small (U.map p) c) (small U (c ∘ p)))
  (B : IntermediateField (small (U.map p) c) (UField (U.map p) L))

/-- One can take the moving factor to be a *fixed finitely generated* subfield,
and retain arbitrary chosen static mark data on the other factor. -/
def subJoint : A ⊗[k₀] B →ₐ[k₀] K₁ :=
  (joint U p c).comp (Algebra.TensorProduct.map A.val B.val)

theorem subJoint_injective : Function.Injective (subJoint U p c A B) := by
  let _ : Module.Free k₀ k₁ := Module.Free.of_divisionRing ..
  let _ : Module.Free k₀ B := Module.Free.of_divisionRing ..
  let _ : Module.Flat k₀ k₁ := Module.Flat.of_free
  let _ : Module.Flat k₀ B := Module.Flat.of_free
  exact (joint_injective U p c).comp
    (TensorProduct.map_injective_of_flat_flat A.val.toLinearMap B.val.toLinearMap A.val.injective B.val.injective)

lemma subJoint_tmul (a : A) (b : B) : subJoint U p c A B (a ⊗ₜ[k₀] b) =
    (a.1.1 : K₁) * lift U p b.1 := rfl

end Maps

/-- If the joint square root belongs to the compositum (not just to the
ambient field), the observed value is already square in the generic product
function field. This lemma applies to `subJoint` by `subJoint_injective`. -/
theorem square_in_product {k A B L : Type*} [Field k] [Field A] [Field B] [Field L]
    [Algebra k A] [Algebra k B] (fg : (A ⊗[k] B) →+* L) (fi : Function.Injective fg)
    (F : Type*) [Field F] [Algebra (A ⊗[k] B) F] [IsFractionRing (A ⊗[k] B) F]
    {x : A ⊗[k] B} {u : L} (hu : u ∈ Subfield.closure
      (Set.range (fun a : A ↦ fg (a ⊗ₜ[k] (1:B))) ∪ Set.range (fun b : B ↦ fg ((1:A) ⊗ₜ[k] b))))
    (h2 : fg x = u*u) : IsSquare (algebraMap (A ⊗[k] B) F x) := by
  let g : F →+* L := IsFractionRing.lift fi
  have he (r : A ⊗[k] B) : g (algebraMap _ F r) = fg r := IsFractionRing.lift_algebraMap fi r
  have hc : Subfield.closure
      (Set.range (fun a : A ↦ fg (a ⊗ₜ[k] (1:B))) ∪ Set.range (fun b : B ↦ fg ((1:A) ⊗ₜ[k] b))) ≤ g.fieldRange := by
    rw [Subfield.closure_le]
    rintro _ (⟨a,rfl⟩|⟨b,rfl⟩)
    · exact ⟨_,he _⟩
    · exact ⟨_,he _⟩
  obtain ⟨y,rfl⟩ := RingHom.mem_fieldRange.mp (hc hu)
  exact ⟨y, g.injective (by rw [he,map_mul]; exact h2)⟩

end Erdos104.RaggedScalars
