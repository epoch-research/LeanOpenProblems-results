import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-! .                                                 

                                                                                      
                                                                                       
                                                             

                                                                                              
                                                                                              
                                                                                                 
                                                                                              
-/

noncomputable section

namespace Erdos1083.DefiniteCore

open LinearMap (BilinForm)
open Module (Dual)
open scoped LinearAlgebra.Projectivization

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : BilinForm ℝ E) (K : Submodule ℝ E)

abbrev W := B.orthogonal K
abbrev F := K ⊓ W B K
abbrev FW := K.comap (W B K).subtype

@[simp] theorem mem_FW_iff (w : W B K) : w ∈ FW B K ↔ (w : E) ∈ F B K :=
  ⟨fun h ↦ ⟨h, w.property⟩, And.left⟩

/-- .                                                                 -/
def test : E →ₗ[ℝ] Dual ℝ (W B K) := (W B K).dualRestrict.comp B

@[simp] theorem test_apply (v : E) (b : W B K) : test B K v b = B v b := rfl

theorem orthogonal_sup (P S : Submodule ℝ E) :
    B.orthogonal (P ⊔ S) = B.orthogonal P ⊓ B.orthogonal S := by
  refine le_antisymm (le_inf (BilinForm.orthogonal_le le_sup_left)
    (BilinForm.orthogonal_le le_sup_right)) ?_
  intro x hx y hy
  obtain ⟨p, hp, s, hs, rfl⟩ := Submodule.mem_sup.mp hy
  rw [BilinForm.add_left, hx.1 p hp, hx.2 s hs, zero_add]

theorem quadratic_add (hs : B.IsSymm) (k : K) (w : W B K) :
    B.toQuadraticMap ((k : E) + w) =
      (B.restrict K).toQuadraticMap k + (B.restrict (W B K)).toQuadraticMap w := by
  have hkw : B k w = 0 := w.property k k.property
  change B ((k : E) + w) ((k : E) + w) = B k k + B w w
  simp only [map_add, LinearMap.add_apply, hkw, hs.isRefl _ _ hkw, add_zero, zero_add]

theorem negative_right (hs : B.IsSymm) (hK : (B.restrict K).IsPosSemidef)
    (k : K) (w : W B K) (hn : B.toQuadraticMap ((k : E) + w) < 0) :
    (B.restrict (W B K)).toQuadraticMap w < 0 := by
  rw [quadratic_add B K hs] at hn
  exact (le_add_of_nonneg_left (hK.isNonneg.nonneg k)).trans_lt hn

variable [FiniteDimensional ℝ E]

theorem orthogonal_F (hs : B.IsSymm) (hd : B.Nondegenerate) :
    B.orthogonal (F B K) = K ⊔ W B K := by
  have h : B.orthogonal (K ⊔ W B K) = F B K := by
    rw [orthogonal_sup, show B.orthogonal (W B K) = K from
      BilinForm.orthogonal_orthogonal hd hs.isRefl K, inf_comm]
  rw [← h, BilinForm.orthogonal_orthogonal hd hs.isRefl]

theorem mem_orthogonal_F_iff (hs : B.IsSymm) (hd : B.Nondegenerate) (v : E) :
    v ∈ B.orthogonal (F B K) ↔ ∃ (k : K) (w : W B K), v = (k : E) + w := by
  rw [orthogonal_F B K hs hd, Submodule.mem_sup]
  exact ⟨fun ⟨k, hk, w, hw, h⟩ ↦ ⟨⟨k, hk⟩, ⟨w, hw⟩, h.symm⟩,
    fun ⟨k, w, h⟩ ↦ ⟨k, k.property, w, w.property, h.symm⟩⟩

theorem ker_test (hs : B.IsSymm) (hd : B.Nondegenerate) : (test B K).ker = K := by
  calc
    _ = B.orthogonal (W B K) := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.ext_iff, BilinForm.mem_orthogonal_iff]
      exact ⟨fun h y hy ↦ hs.isRefl _ _ (h ⟨y, hy⟩),
        fun h y ↦ hs.isRefl _ _ (h y y.property)⟩
    _ = K := BilinForm.orthogonal_orthogonal hd hs.isRefl K

theorem test_eq_iff (hs : B.IsSymm) (hd : B.Nondegenerate) (v v' : E) :
    test B K v = test B K v' ↔ v - v' ∈ K := by
  calc
    _ ↔ v - v' ∈ (test B K).ker := by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    _ ↔ _ := by rw [ker_test B K hs hd]

theorem test_eq_iff_decomposition (hs : B.IsSymm) (hd : B.Nondegenerate) (v : E) (w : W B K) :
    test B K v = test B K w ↔ ∃ k : K, v = (k : E) + w := by
  rw [test_eq_iff B K hs hd]
  refine ⟨fun h ↦ ⟨⟨v - w, h⟩, (sub_add_cancel v _).symm⟩, ?_⟩
  rintro ⟨k, rfl⟩
  simpa only [add_sub_cancel_right] using k.property

/-- .                                                                               -/
theorem test_eq_iff_sub_mem_F (hs : B.IsSymm) (hd : B.Nondegenerate) (w u : W B K) :
    test B K w = test B K u ↔ (w : E) - u ∈ F B K := by
  rw [test_eq_iff B K hs hd]
  exact ⟨fun h ↦ ⟨h, (W B K).sub_mem w.property u.property⟩, And.left⟩

/-- .                                                                                       -/
theorem negative_decomposition (hs : B.IsSymm) (hd : B.Nondegenerate)
    (hK : (B.restrict K).IsPosSemidef) {v : E} (hv : v ∈ B.orthogonal (F B K))
    (hn : B.toQuadraticMap v < 0) :
    ∃ (k : K) (w : W B K), v = (k : E) + w ∧ (B.restrict (W B K)).toQuadraticMap w < 0 ∧
      test B K v = test B K w := by
  obtain ⟨k, w, h⟩ := (mem_orthogonal_F_iff B K hs hd v).mp hv
  exact ⟨k, w, h, negative_right B K hs hK k w (h ▸ hn),
    (test_eq_iff_decomposition B K hs hd v w).mpr ⟨k, h⟩⟩

/-- .                                                                                  -/
theorem existsUnique_complement (hs : B.IsSymm) (hd : B.Nondegenerate)
    (C : Submodule ℝ (W B K)) (hC : IsCompl (FW B K) C) {v : E}
    (hv : v ∈ B.orthogonal (F B K)) : ∃! c : C, test B K v = test B K (c : W B K) := by
  obtain ⟨k, w, h⟩ := (mem_orthogonal_F_iff B K hs hd v).mp hv
  have hw := (test_eq_iff_decomposition B K hs hd v w).mpr ⟨k, h⟩
  obtain ⟨f, c, hf, hc, hfc⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hC.codisjoint w
  have hvc : test B K v = test B K c := hw.trans <| (test_eq_iff B K hs hd _ _).mpr <| by
    rw [← hfc, Submodule.coe_add, add_sub_cancel_right]; exact hf
  refine ⟨⟨c, hc⟩, hvc, fun z hz ↦ Subtype.ext (sub_eq_zero.mp ?_)⟩
  exact Submodule.disjoint_def.mp hC.disjoint (z.val - c)
    ((test_eq_iff B K hs hd _ _).mp (hz.symm.trans hvc)) (C.sub_mem z.property hc)

theorem existsUnique_negative_complement (hs : B.IsSymm) (hd : B.Nondegenerate)
    (hK : (B.restrict K).IsPosSemidef) (C : Submodule ℝ (W B K)) (hC : IsCompl (FW B K) C)
    {v : E} (hv : v ∈ B.orthogonal (F B K)) (hn : B.toQuadraticMap v < 0) :
    ∃! c : C, (∃ k : K, v = (k : E) + (c : W B K)) ∧
      (B.restrict (W B K)).toQuadraticMap (c : W B K) < 0 ∧ test B K v = test B K (c : W B K) := by
  obtain ⟨c, hc, hu⟩ := existsUnique_complement B K hs hd C hC hv
  obtain ⟨k, hk⟩ := (test_eq_iff_decomposition B K hs hd v c).mp hc
  exact ⟨c, ⟨⟨k, hk⟩, negative_right B K hs hK k c (hk ▸ hn), hc⟩, fun z hz ↦ hu z hz.2.2⟩

/-- .                                                                                       -/
theorem test_surjective (hd : B.Nondegenerate) : Function.Surjective (test B K) :=
  Subspace.dualRestrict_surjective.comp (B.toDual hd).surjective

/-- .                                                                                        -/
def quotientTest (hs : B.IsSymm) (hd : B.Nondegenerate) : (E ⧸ K) ≃ₗ[ℝ] Dual ℝ (W B K) :=
  (K.quotEquivOfEq _ (ker_test B K hs hd).symm).trans <|
    (test B K).quotKerEquivOfSurjective (test_surjective B K hd)

@[simp] theorem quotientTest_mk (hs : B.IsSymm) (hd : B.Nondegenerate) (v : E) :
    quotientTest B K hs hd (K.mkQ v) = test B K v := rfl

theorem ker_restrict_W (hs : B.IsSymm) (hd : B.Nondegenerate) :
    (B.restrict (W B K)).ker = FW B K := by
  ext w
  change (w : E) ∈ (test B K).ker ↔ (w : E) ∈ K
  rw [ker_test B K hs hd]

theorem radical_restrict_W (hs : B.IsSymm) (hd : B.Nondegenerate) :
    (B.restrict (W B K)).toQuadraticMap.radical = FW B K := by
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [QuadraticMap.radical_eq_ker_associated, ← ker_restrict_W B K hs hd]
  exact congrArg LinearMap.ker (QuadraticMap.associated_left_inverse ℝ (hs.restrict _).eq)

section Descent

omit [FiniteDimensional ℝ E]

/-- .                                                      -/
theorem test_mem_annihilator_iff (hs : B.IsSymm) (v : E) :
    test B K v ∈ (FW B K).dualAnnihilator ↔ v ∈ B.orthogonal (F B K) := by
  rw [Submodule.mem_dualAnnihilator, BilinForm.mem_orthogonal_iff]
  exact ⟨fun h f hf ↦ hs.isRefl _ _ (h ⟨f, hf.2⟩ hf.1),
    fun h f hf ↦ hs.isRefl _ _ (h f ⟨hf, f.property⟩)⟩

abbrev Reduced := W B K ⧸ FW B K

/-- .                                                                                -/
def reducedForm (hs : B.IsSymm) : BilinForm ℝ (Reduced B K) :=
  (B.restrict (W B K)).liftQ₂ (FW B K) (FW B K)
    (fun f hf ↦ LinearMap.ext fun b ↦ b.property f hf)
    (fun f hf ↦ LinearMap.ext fun b ↦ hs.isRefl _ _ (b.property f hf))

@[simp] theorem reducedForm_mk (hs : B.IsSymm) (x y : W B K) :
    reducedForm B K hs ((FW B K).mkQ x) ((FW B K).mkQ y) = B x y := rfl

@[simp] theorem reducedQuadratic_mk (hs : B.IsSymm) (x : W B K) :
    (reducedForm B K hs).toQuadraticMap ((FW B K).mkQ x) = (B.restrict (W B K)).toQuadraticMap x :=
  rfl

theorem reducedForm_symm (hs : B.IsSymm) : (reducedForm B K hs).IsSymm := by
  constructor
  intro x y
  obtain ⟨w, rfl⟩ := (FW B K).mkQ_surjective x
  obtain ⟨u, rfl⟩ := (FW B K).mkQ_surjective y
  exact hs.eq w u

/-- .                                                                          -/
def descendedTest (hs : B.IsSymm) : B.orthogonal (F B K) →ₗ[ℝ] Dual ℝ (Reduced B K) :=
  (FW B K).dualQuotEquivDualAnnihilator.symm.toLinearMap.comp <|
    ((test B K).domRestrict (B.orthogonal (F B K))).codRestrict (FW B K).dualAnnihilator
      fun v ↦ (test_mem_annihilator_iff B K hs v).mpr v.property

@[simp] theorem descendedTest_mk (hs : B.IsSymm) (v : B.orthogonal (F B K)) (b : W B K) :
    descendedTest B K hs v ((FW B K).mkQ b) = B v b := rfl

/-- .                                                                                     -/
theorem extension_test_iff (v : E) (b : W B K) :
    (b : E) ∈ B.orthogonal (K ⊔ ℝ ∙ v) ↔ test B K v b = 0 := by
  rw [orthogonal_sup, Submodule.mem_inf, and_iff_right b.property,
    BilinForm.orthogonal_span_singleton_eq_toLin_ker, LinearMap.mem_ker]
  rfl

end Descent

theorem reducedForm_nondegenerate (hs : B.IsSymm) (hd : B.Nondegenerate) :
    (reducedForm B K hs).Nondegenerate := by
  have sep : ∀ x, (∀ y, reducedForm B K hs x y = 0) → x = 0 := by
    intro x hx
    obtain ⟨w, rfl⟩ := (FW B K).mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← ker_restrict_W B K hs hd]
    exact LinearMap.ext fun b ↦ hx ((FW B K).mkQ b)
  exact ⟨sep, fun x h ↦ sep x fun y ↦ (reducedForm_symm B K hs).isRefl y x (h y)⟩

/-- .                                                                         -/
theorem range_restrict_W (hs : B.IsSymm) (hd : B.Nondegenerate) :
    (B.restrict (W B K)).range = (FW B K).dualAnnihilator := by
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun f hf ↦ hs.isRefl _ _ (w.property f hf)
  · obtain ⟨v, rfl⟩ := test_surjective B K hd q
    intro hq
    obtain ⟨k, w, h⟩ := (mem_orthogonal_F_iff B K hs hd v).mp ((test_mem_annihilator_iff B K hs v).mp hq)
    exact ⟨w, ((test_eq_iff_decomposition B K hs hd v w).mpr ⟨k, h⟩).symm⟩

/-- .                                                                                   -/
theorem negative_dual (hs : B.IsSymm) (hd : B.Nondegenerate) (hK : (B.restrict K).IsPosSemidef)
    (v : B.orthogonal (F B K)) (hn : B.toQuadraticMap v < 0) :
    (reducedForm B K hs).toQuadraticMap
      (((reducedForm B K hs).toDual (reducedForm_nondegenerate B K hs hd)).symm
        (descendedTest B K hs v)) < 0 := by
  obtain ⟨_, w, _, hw, ht⟩ := negative_decomposition B K hs hd hK v.property hn
  have he : (reducedForm B K hs).toDual (reducedForm_nondegenerate B K hs hd) ((FW B K).mkQ w) =
      descendedTest B K hs v := by
    apply LinearMap.ext
    intro b
    obtain ⟨b, rfl⟩ := (FW B K).mkQ_surjective b
    exact (LinearMap.congr_fun ht b).symm
  rw [← he, LinearEquiv.symm_apply_apply]; exact hw

section Projective

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]

/-- .                                                                                                -/
def Incident (q : ℙ ℝ (Dual ℝ V)) (p : ℙ ℝ V) : Prop := q.submodule ≤ p.submodule.dualAnnihilator

@[simp] theorem incident_mk {q : Dual ℝ V} {p : V} (hq : q ≠ 0) (hp : p ≠ 0) :
    Incident (.mk ℝ q hq) (.mk ℝ p hp) ↔ q p = 0 := by
  rw [Incident, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_dualAnnihilator, Projectivization.submodule_mk]
  exact Submodule.span_singleton_le_iff_mem p q.ker

/-- .                                                                       -/
def projectiveEquiv (e : V ≃ₗ[ℝ] Z) : ℙ ℝ V ≃ ℙ ℝ Z where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv p := by
    induction p with | h x hx => simp [Projectivization.map_mk]
  right_inv p := by
    induction p with | h x hx => simp [Projectivization.map_mk]

@[simp] theorem projectiveEquiv_mk (e : V ≃ₗ[ℝ] Z) (v : V) (hv : v ≠ 0) :
    projectiveEquiv e (.mk ℝ v hv) = .mk ℝ (e v) (e.map_ne_zero_iff.mpr hv) := rfl

/-- .                                                                                  -/
def projectAway (S : Submodule ℝ V) (p : ℙ ℝ V) (hp : ¬p.submodule ≤ S) : ℙ ℝ (V ⧸ S) :=
  .mk ℝ (S.mkQ p.rep) fun h ↦ hp <| by
    rw [p.submodule_eq, Submodule.span_singleton_le_iff_mem]
    exact (Submodule.Quotient.mk_eq_zero S).mp h

@[simp] theorem projectAway_mk (S : Submodule ℝ V) (p : V) (hp : p ≠ 0)
    (ho : ¬(Projectivization.mk ℝ p hp).submodule ≤ S) :
    projectAway S (.mk ℝ p hp) ho = .mk ℝ (S.mkQ p) (by
      exact fun hz ↦ ho ((Submodule.span_singleton_le_iff_mem p S).mpr
        ((Submodule.Quotient.mk_eq_zero S).mp hz))) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ p hp
  apply (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr
  refine ⟨a, ?_⟩
  simpa only [Units.smul_def, map_smul] using congrArg S.mkQ ha

theorem projectAway_surjective (S : Submodule ℝ V) :
    Function.Surjective (fun p : {p : ℙ ℝ V // ¬p.submodule ≤ S} ↦ projectAway S p.1 p.2) := by
  intro p
  induction p with | h b hb =>
  obtain ⟨w, rfl⟩ := S.mkQ_surjective b
  have hw : w ≠ 0 := fun he ↦ hb (by rw [he, map_zero])
  have ho : ¬(Projectivization.mk ℝ w hw).submodule ≤ S :=
    fun h ↦ hb ((Submodule.Quotient.mk_eq_zero S).mpr ((Submodule.span_singleton_le_iff_mem w S).mp h))
  exact ⟨⟨.mk ℝ w hw, ho⟩, projectAway_mk S w hw ho⟩

/-- .                                                                               -/
def NullPoint (Q : QuadraticForm ℝ V) (p : ℙ ℝ V) : Prop := ∀ x ∈ p.submodule, Q x = 0

@[simp] theorem nullPoint_mk (Q : QuadraticForm ℝ V) (x : V) (hx : x ≠ 0) :
    NullPoint Q (.mk ℝ x hx) ↔ Q x = 0 := by
  refine ⟨fun h ↦ h x (Submodule.mem_span_singleton_self x), fun h y hy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [QuadraticMap.map_smul, h, smul_zero]

/-- .                                                                                      -/
def descendParameter (S : Submodule ℝ V) : ℙ ℝ S.dualAnnihilator ≃ ℙ ℝ (Dual ℝ (V ⧸ S)) :=
  projectiveEquiv S.dualQuotEquivDualAnnihilator.symm

/-- .                                                                                   -/
def ambientParameter (S : Submodule ℝ V) : ℙ ℝ S.dualAnnihilator ↪ ℙ ℝ (Dual ℝ V) :=
  ⟨Projectivization.map S.dualAnnihilator.subtype S.dualAnnihilator.injective_subtype,
    Projectivization.map_injective _ _⟩

theorem mem_range_ambientParameter (S : Submodule ℝ V) (q : ℙ ℝ (Dual ℝ V)) :
    q ∈ Set.range (ambientParameter S) ↔ q.submodule ≤ S.dualAnnihilator := by
  constructor
  · rintro ⟨a, rfl⟩
    induction a with | h f hf => exact (Submodule.span_singleton_le_iff_mem _ _).mpr f.property
  · intro h
    rw [q.submodule_eq, Submodule.span_singleton_le_iff_mem] at h
    exact ⟨.mk ℝ (⟨q.rep, h⟩ : S.dualAnnihilator) (fun he ↦ q.rep_nonzero (congrArg Subtype.val he)),
      q.mk_rep⟩

/-- .                                                                                                
                                                                                         -/
theorem projective_incidence_iff (S : Submodule ℝ V) (q : ℙ ℝ S.dualAnnihilator) (p : ℙ ℝ V)
    (hp : ¬p.submodule ≤ S) :
    Incident (ambientParameter S q) p ↔ Incident (descendParameter S q) (projectAway S p hp) := by
  induction q with | h q hq =>
  induction p with | h p h =>
  rw [projectAway_mk, descendParameter, projectiveEquiv_mk, incident_mk]
  exact incident_mk (q := (q : Dual ℝ V)) (fun hz ↦ hq (Subtype.ext hz)) h

/-- .                                                                                         -/
theorem incident_in_center (S : Submodule ℝ V) (q : ℙ ℝ S.dualAnnihilator) (p : ℙ ℝ V)
    (hp : p.submodule ≤ S) : Incident (ambientParameter S q) p := by
  induction q with | h f hf =>
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  exact (Submodule.mem_dualAnnihilator _).mpr fun x hx ↦
    (Submodule.mem_dualAnnihilator _).mp f.property x (hp hx)

end Projective

omit [FiniteDimensional ℝ E] in
/-- .                                                                                      -/
theorem projectAway_null_iff (hs : B.IsSymm) (p : ℙ ℝ (W B K)) (hp : ¬p.submodule ≤ FW B K) :
    NullPoint (reducedForm B K hs).toQuadraticMap (projectAway (FW B K) p hp) ↔
      NullPoint (B.restrict (W B K)).toQuadraticMap p := by
  induction p with | h w hw => rw [projectAway_mk, nullPoint_mk, nullPoint_mk, reducedQuadratic_mk]

/-- .                                                                   -/
def projectiveTest (hs : B.IsSymm) (hd : B.Nondegenerate) : ℙ ℝ (E ⧸ K) ≃ ℙ ℝ (Dual ℝ (W B K)) :=
  projectiveEquiv (quotientTest B K hs hd)

theorem projectiveTest_incident_iff (hs : B.IsSymm) (hd : B.Nondegenerate) (v : E)
    (hv : K.mkQ v ≠ 0) (b : W B K) (hb : b ≠ 0) :
    Incident (projectiveTest B K hs hd (.mk ℝ (K.mkQ v) hv)) (.mk ℝ b hb) ↔
      (b : E) ∈ B.orthogonal (K ⊔ ℝ ∙ v) := by
  rw [projectiveTest, projectiveEquiv_mk, incident_mk, quotientTest_mk, extension_test_iff]

/-- .                                                                                        -/
theorem projective_test_eq_iff (hs : B.IsSymm) (hd : B.Nondegenerate) (v u : E)
    (hv : test B K v ≠ 0) (hu : test B K u ≠ 0) :
    Projectivization.mk ℝ (test B K v) hv = .mk ℝ (test B K u) hu ↔ K ⊔ ℝ ∙ v = K ⊔ ℝ ∙ u := by
  have carrier (x : E) : (ℝ ∙ test B K x).comap (test B K) = K ⊔ ℝ ∙ x := by
    have h : (ℝ ∙ x).map (test B K) = ℝ ∙ test B K x := by rw [Submodule.map_span, Set.image_singleton]
    rw [← h, Submodule.comap_map_eq, ker_test B K hs hd, sup_comm]
  rw [← carrier v, ← carrier u, (Submodule.comap_injective_of_surjective (test_surjective B K hd)).eq_iff]
  exact Projectivization.submodule_injective.eq_iff.symm

theorem descendedTest_ne_zero_of_negative (hs : B.IsSymm) (hd : B.Nondegenerate)
    (hK : (B.restrict K).IsPosSemidef) (v : B.orthogonal (F B K)) (hn : B.toQuadraticMap v < 0) :
    descendedTest B K hs v ≠ 0 := by
  intro h
  have hneg := negative_dual B K hs hd hK v hn
  simp [h] at hneg

/-- .                                                                                -/
theorem negative_projective_incidence_iff (hs : B.IsSymm) (hd : B.Nondegenerate)
    (hK : (B.restrict K).IsPosSemidef) (v : B.orthogonal (F B K)) (hn : B.toQuadraticMap v < 0)
    (b : W B K) (hb : b ∉ FW B K) :
    Incident (.mk ℝ (descendedTest B K hs v) (descendedTest_ne_zero_of_negative B K hs hd hK v hn))
      (.mk ℝ ((FW B K).mkQ b) (fun h ↦ hb ((Submodule.Quotient.mk_eq_zero _).mp h))) ↔
      (b : E) ∈ B.orthogonal (K ⊔ ℝ ∙ (v : E)) := by
  rw [incident_mk, descendedTest_mk, extension_test_iff, test_apply]

end Erdos1083.DefiniteCore
