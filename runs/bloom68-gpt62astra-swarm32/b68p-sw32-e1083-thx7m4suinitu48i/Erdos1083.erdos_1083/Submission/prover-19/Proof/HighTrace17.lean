import Submission.Proof.TQ17Equation
import Submission.Proof.QuadSec17
import Submission.Proof.ConeDep17

/-! .                                            

                                                                             
                                                                           
                                                                          
                                                                     
-/

noncomputable section
namespace Erdos1083.HighTrace17
open Module MvPolynomial LinearMap QuadSec17 TopQuad17

variable {K : Type*} [Field K] {n : ℕ}

/-- .                                             -/
def VanishingDense {ι : Type*} (S : Set (ι → K)) : Prop :=
  ∀ p : MvPolynomial ι K, (∀ x ∈ S, eval x p = 0) → p = 0

/-- .                                                                          
                                                              -/
theorem exists_eliminant {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    {q f : Polynomial R} (hi : Irreducible q) (hd : q.natDegree ≠ 0) (hf : ¬q ∣ f) :
    ∃ r : R, r ≠ 0 ∧ ∃ a b, q * a + f * b = Polynomial.C r := by
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hp := hi.isPrimitive hd
  have hq : Irreducible (q.map φ) := hp.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hn : ¬q.map φ ∣ f.map φ := (hp.dvd_iff_fraction_map_dvd_fraction_map _).not.mp hf
  have hR := Polynomial.resultant_ne_zero _ _ (hq.coprime_iff_not_dvd.mpr hn)
  rw [Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.natDegree_map_eq_of_injective hφ,
    Polynomial.resultant_map_map] at hR
  obtain ⟨a,b,_,_,he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant q f le_rfl le_rfl (Or.inl hd)
  exact ⟨q.resultant f,fun hz ↦ hR (by rw [hz, map_zero]),a,b,he⟩

/-- .                                                                        
                                                                         -/
theorem dvd_of_dense_tail {Z : Set (Fin (n+1) → K)} (hdense : VanishingDense (Fin.tail '' Z))
    {q f : MvPolynomial (Fin (n+1)) K} (hi : Irreducible q)
    (hq : ∀ x ∈ Z, eval x q = 0) (hf : ∀ x ∈ Z, eval x f = 0) : q ∣ f := by
  let E := MvPolynomial.finSuccEquiv K n
  have hi' : Irreducible (E q) := (MulEquiv.irreducible_iff E).mpr hi
  let ev (x : Fin (n+1) → K) := Polynomial.eval₂RingHom (eval (Fin.tail x)) (x 0)
  have hev (p) (x : Fin (n+1) → K) : ev x (E p) = eval x p := by
    change Polynomial.eval₂ _ _ ((MvPolynomial.finSuccEquiv K n) p) = _
    rw [← Polynomial.eval_map, ← eval_eq_eval_mv_eval', Fin.cons_self_tail]
  have hC (c) (x : Fin (n+1) → K) : ev x (Polynomial.C c) = eval (Fin.tail x) c := Polynomial.eval₂_C ..
  have hd : (E q).natDegree ≠ 0 := by
    intro h
    obtain ⟨c,hc⟩ := Polynomial.natDegree_eq_zero.mp h
    have hz := hdense c (by rintro _ ⟨x,hx,rfl⟩; rw [← hC,hc,hev,hq x hx])
    exact hi'.ne_zero (by rw [← hc,hz,map_zero])
  apply (map_dvd_iff E).mp
  by_contra h
  obtain ⟨r,hr,a,b,he⟩ := exists_eliminant hi' hd h
  apply hr (hdense r ?_)
  rintro _ ⟨x,hx,rfl⟩
  rw [← hC, ← he, map_add, map_mul, map_mul, hev, hev, hq x hx, hf x hx, zero_mul, zero_mul, zero_add]

variable {V σ : Type*} [AddCommGroup V] [Module K V]

/-- .                                                      -/
def prepend (g : Dual K V) (P : V →ₗ[K] (Fin n → K)) : V →ₗ[K] (Fin (n+1) → K) :=
  LinearMap.pi (Fin.cons g (fun i ↦ (LinearMap.proj i).comp P))

@[simp] theorem prepend_apply (g : Dual K V) (P : V →ₗ[K] (Fin n → K)) (x : V) :
    prepend g P x = Fin.cons (g x) (P x) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem surjective_of_dense_image (P : V →ₗ[K] (Fin n → K)) {Y : Set V}
    (hd : VanishingDense (P '' Y)) : Function.Surjective P := by
  apply range_eq_top.mp
  by_contra h
  obtain ⟨l,hl,hm⟩ := P.range.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr h) inferInstance
  apply linPoly_ne_zero hl (hd _ ?_)
  rintro _ ⟨x,_,rfl⟩
  rw [eval_linPoly, ← Submodule.mem_bot K, ← hm]
  exact Submodule.mem_map_of_mem (LinearMap.mem_range_self P x)

private theorem exists_equiv_tail [FiniteDimensional K V] (P : V →ₗ[K] (Fin n → K))
    (hP : Function.Surjective P) (hm : finrank K V = n+1) :
    ∃ E : V ≃ₗ[K] (Fin (n+1) → K), ∀ x, Fin.tail (E x) = P x := by
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := P) (by rw [finrank_fin_fun, hm]; omega)
  obtain ⟨v,hv,hv0⟩ := P.ker.ne_bot_iff.mp hk
  change P v = 0 at hv
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hv0
  have hs : Function.Surjective (prepend l P) := by
    intro y
    obtain ⟨x,hx⟩ := hP (Fin.tail y)
    exact ⟨x + (y 0 - l x) • v, by simp [hl,hv,hx]⟩
  have hi := (injective_iff_surjective_of_finrank_eq_finrank (hm.trans (finrank_fin_fun K).symm)).mpr hs
  exact ⟨LinearEquiv.ofBijective (prepend l P) ⟨hi,hs⟩, fun x ↦ by
    change Fin.tail (prepend l P x) = P x; rw [prepend_apply,Fin.tail_cons]⟩

/-- .                                                                       
                                                                            -/
theorem full_of_dense_projection [Infinite K] [NeZero (2 : K)] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (hc : NullChart B)
    (A : V →ₗ[K] (σ → K)) (P : V →ₗ[K] (Fin n → K)) (hm : finrank K V = n+1)
    (Y : Set V) (hq : ∀ x ∈ Y, B x x = 0) (hd : VanishingDense (P '' Y))
    (f : MvPolynomial σ K) (hf : ∀ x ∈ Y, eval (A x) f = 0) :
    ∀ x, B x x = 0 → eval (A x) f = 0 := by
  obtain ⟨E,hE⟩ := exists_equiv_tail P (surjective_of_dense_image P hd) hm
  let B' := B.compl₁₂ E.symm.toLinearMap E.symm.toLinearMap
  have hc' : NullChart B' := hc.comap_equiv E.symm
  have hp := (hc'.traceEquation ⟨fun x y ↦ hs.eq (E.symm x) (E.symm y)⟩).prime
  have hd' : VanishingDense (Fin.tail '' (E '' Y)) := by
    simpa only [Set.image_image,hE] using hd
  let A' := A.comp E.symm.toLinearMap
  have hdvd : quadPoly B' ∣ pull A' f := dvd_of_dense_tail hd' hp.irreducible
    (by rintro _ ⟨x,hx,rfl⟩; simpa [B'] using hq x hx)
    (by rintro _ ⟨x,hx,rfl⟩; simpa [A'] using hf x hx)
  intro x hx
  simpa [A'] using eval_zero_of_dvd hdvd (E x) (by simpa [B'] using hx)

open scoped Pointwise

/-- .                                                                                -/
private def slice (p : MvPolynomial (Fin (n+1)) K) (t : K) : MvPolynomial (Fin n) K :=
  bind₁ (Fin.cons (C t) (fun i ↦ C t * X i)) p

private theorem eval_slice (p : MvPolynomial (Fin (n+1)) K) (t : K) (z : Fin n → K) :
    eval z (slice p t) = eval (Fin.cons t (t • z)) p := by
  have he := aeval_bind₁ z (Fin.cons (C t) (fun i ↦ C t * X i)) p
  simp only [aeval_eq_eval] at he
  rw [slice, he]
  apply congrArg (fun w : Fin (n+1) → K ↦ eval w p)
  funext i
  cases i using Fin.cases <;> simp

/-- .                                                                  
                                                                           -/
theorem dense_cone_image [Infinite K] (grade : Dual K V) (π : V →ₗ[K] (Fin n → K))
    (Z : Set V) (hg : ∀ x ∈ Z, grade x = 1) (hd : VanishingDense (π '' Z)) :
    VanishingDense (prepend grade π '' ((Set.univ : Set K) • Z)) := by
  intro p hp
  have ht (t : K) : slice p t = 0 := hd _ (by
    rintro _ ⟨x,hx,rfl⟩
    rw [eval_slice]
    have h := hp _ ⟨t • x, Set.smul_mem_smul (Set.mem_univ t) hx, rfl⟩
    rw [prepend_apply] at h
    simpa only [map_smul, hg x hx, smul_eq_mul, mul_one] using h)
  have hv (y : Fin (n+1) → K) (hy : y 0 ≠ 0) : eval y p = 0 := by
    simpa only [eval_slice, smul_smul, mul_inv_cancel₀ hy, one_smul, Fin.cons_self_tail, map_zero]
      using congrArg (eval ((y 0)⁻¹ • Fin.tail y)) (ht (y 0))
  suffices hh : X 0 * p = 0 from (mul_eq_zero.mp hh).resolve_left (X_ne_zero _)
  apply MvPolynomial.funext
  intro y
  by_cases h : y 0 = 0
  · simp [h]
  · simp [hv y h]

/-- .                                                                     
                                                                        
                                                       -/
theorem normalized_full [Infinite K] [NeZero (2 : K)] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (hc : NullChart B)
    (A : V →ₗ[K] (σ → K)) (grade : Dual K V) (π : V →ₗ[K] (Fin n → K))
    (hm : finrank K V = n+2) (Z : Set V) (hg : ∀ x ∈ Z, grade x = 1)
    (hq : ∀ x ∈ Z, B x x = 0) (hd : VanishingDense (π '' Z))
    {d : ℕ} (f : MvPolynomial σ K) (hh : f.IsHomogeneous d) (hf : ∀ x ∈ Z, eval (A x) f = 0) :
    ∀ x, B x x = 0 → eval (A x) f = 0 := by
  refine full_of_dense_projection B hs hc A (prepend grade π) hm ((Set.univ : Set K) • Z) ?_
    (dense_cone_image grade π Z hg hd) f ?_
  · rintro _ ⟨t,_,x,hx,rfl⟩
    change B (t • x) (t • x) = 0
    simp [hq x hx]
  · rintro _ ⟨t,_,x,hx,rfl⟩
    rw [map_smul, ConeDep17.eval_smul_point hh, hf x hx, mul_zero]

/-- .                                                                       
                                                                           -/
theorem normalized_flat [Infinite K] [FiniteDimensional K V] (A : V →ₗ[K] (σ → K))
    (grade : Dual K V) (π : V →ₗ[K] (Fin n → K)) (hm : finrank K V = n+1)
    (Z : Set V) (hg : ∀ x ∈ Z, grade x = 1) (hd : VanishingDense (π '' Z))
    {d : ℕ} (f : MvPolynomial σ K) (hh : f.IsHomogeneous d) (hf : ∀ x ∈ Z, eval (A x) f = 0) :
    ∀ x, eval (A x) f = 0 := by
  let P := prepend grade π
  have hd' := dense_cone_image grade π Z hg hd
  have hs : Function.Surjective P := surjective_of_dense_image P hd'
  let E := LinearEquiv.ofBijective P ⟨(injective_iff_surjective_of_finrank_eq_finrank
    (hm.trans (finrank_fin_fun K).symm)).mpr hs, hs⟩
  let A' := A.comp E.symm.toLinearMap
  have hzero : pull A' f = 0 := hd' _ (by
    rintro _ ⟨_,⟨t,_,x,hx,rfl⟩,rfl⟩
    change eval (E (t • x)) (pull A' f) = 0
    simp only [eval_pull, A', LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, map_smul, ConeDep17.eval_smul_point hh, hf x hx, mul_zero])
  intro x
  simpa [A'] using congrArg (eval (E x)) hzero

/-- .                                                                   
                                                          -/
theorem VanishingDense.of_interior {k ι : Type*} [NontriviallyNormedField k] [Fintype ι]
    {S : Set (ι → k)} (h : (interior S).Nonempty) : VanishingDense S := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  rw [ball_pi _ hr] at hrS
  intro p hp
  exact MvPolynomial.funext_set _ (fun i ↦ infinite_of_mem_nhds (x i) (Metric.ball_mem_nhds _ hr))
    (fun z hz ↦ (hp z (hrS hz)).trans (map_zero _).symm)

section Real
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {m d : ℕ}

/-- .                                                                     
                                                                           -/
theorem real_normalized_full (B : LinearMap.BilinForm ℝ W) (hs : B.IsSymm)
    (hm : finrank ℝ W = m) (hr : 3 ≤ finrank ℝ B.range)
    (hp : ∃ x : W, 0 < B x x) (hn : ∃ x : W, B x x < 0)
    (A : W →ₗ[ℝ] (σ → ℝ)) (grade : Dual ℝ W) (π : W →ₗ[ℝ] (Fin (m-2) → ℝ))
    (Z : Set W) (hg : ∀ x ∈ Z, grade x = 1) (hq : ∀ x ∈ Z, B x x = 0)
    (ho : (interior (π '' Z)).Nonempty) (f : MvPolynomial σ ℝ) (hh : f.IsHomogeneous d)
    (hf : ∀ x ∈ Z, eval (A x) f = 0) : ∀ x, B x x = 0 → eval (A x) f = 0 :=
  normalized_full B hs (.of_sectionCondition (.of_rank_signs hs hr hp hn)) A grade π
    (by have := B.finrank_range_le; omega) Z hg hq (.of_interior ho) f hh hf

/-- .                                                   -/
theorem real_quadratic_full (q : QuadraticForm ℝ W) (hm : finrank ℝ W = m)
    (hr : 3 ≤ finrank ℝ (QuadraticMap.associated q).range)
    (hp : ∃ x : W, 0 < q x) (hn : ∃ x : W, q x < 0)
    (A : W →ₗ[ℝ] (σ → ℝ)) (grade : Dual ℝ W) (π : W →ₗ[ℝ] (Fin (m-2) → ℝ))
    (Z : Set W) (hg : ∀ x ∈ Z, grade x = 1) (hq : ∀ x ∈ Z, q x = 0)
    (ho : (interior (π '' Z)).Nonempty) (f : MvPolynomial σ ℝ) (hh : f.IsHomogeneous d)
    (hf : ∀ x ∈ Z, eval (A x) f = 0) : ∀ x, q x = 0 → eval (A x) f = 0 := by
  have H := real_normalized_full (QuadraticMap.associated q) ⟨QuadraticMap.associated_isSymm ℝ q⟩
    hm hr (by simpa only [QuadraticMap.associated, QuadraticMap.associated_eq_self_apply] using hp)
    (by simpa only [QuadraticMap.associated, QuadraticMap.associated_eq_self_apply] using hn)
    A grade π Z hg (by simpa only [QuadraticMap.associated, QuadraticMap.associated_eq_self_apply] using hq)
    ho f hh hf
  simpa only [QuadraticMap.associated, QuadraticMap.associated_eq_self_apply] using H

/-- .                                                                      
                                                                            -/
theorem real_submodule_full [Finite σ] (B : LinearMap.BilinForm ℝ (σ → ℝ)) (hs : B.IsSymm)
    (L : Submodule ℝ (σ → ℝ)) (hm : finrank ℝ L = m) (hr : 3 ≤ finrank ℝ (B.restrict L).range)
    (hp : ∃ x ∈ L, 0 < B x x) (hn : ∃ x ∈ L, B x x < 0)
    (grade : Dual ℝ (σ → ℝ)) (π : (σ → ℝ) →ₗ[ℝ] (Fin (m-2) → ℝ))
    (Z : Set (σ → ℝ)) (hL : Z ⊆ L) (hg : ∀ x ∈ Z, grade x = 1) (hq : ∀ x ∈ Z, B x x = 0)
    (ho : (interior (π '' Z)).Nonempty) (f : MvPolynomial σ ℝ) (hh : f.IsHomogeneous d)
    (hf : ∀ x ∈ Z, eval x f = 0) : ∀ x ∈ L, B x x = 0 → eval x f = 0 := by
  let Z' : Set L := L.subtype ⁻¹' Z
  have he : (π.domRestrict L) '' Z' = π '' Z := by
    ext z
    exact ⟨fun ⟨x,hx,he⟩ ↦ ⟨x.val,hx,he⟩, fun ⟨x,hx,he⟩ ↦ ⟨⟨x,hL hx⟩,hx,he⟩⟩
  obtain ⟨a,ha,hpa⟩ := hp
  obtain ⟨b,hb,hnb⟩ := hn
  have H := real_normalized_full (B.restrict L) ⟨fun x y ↦ hs.eq x.val y.val⟩ hm hr
    ⟨⟨a,ha⟩,hpa⟩ ⟨⟨b,hb⟩,hnb⟩ L.subtype (grade.domRestrict L) (π.domRestrict L) Z'
    (fun x hx ↦ hg x.val hx) (fun x hx ↦ hq x.val hx) (he.symm ▸ ho) f hh (fun x hx ↦ hf x.val hx)
  exact fun x hx ↦ H ⟨x,hx⟩

end Real
end Erdos1083.HighTrace17
