import Mathlib

/-! .                                                     

                                                                          
                                                                            
                                                                        
                                                                         
                                                                    
                                                                          
                                                                        
                                                         
-/

namespace Erdos1083.ConeDep17
noncomputable section
open MvPolynomial MonomialOrder Module Submodule

variable {K σ : Type*} [Field K]

/-- .                                                                              
                                                             -/
abbrev ProjectionCertificate (t D : ℕ) (s : Set (σ → K)) : Prop :=
  ∀ j : Fin t ↪ σ, ∃ p : MvPolynomial (Fin t) K,
    p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ x ∈ s, eval (x ∘ j) p = 0

/-- .                                                             -/
def radialCone (s : Set (σ → K)) : Set (σ → K) :=
  {y | ∃ c : K, ∃ x ∈ s, c • x = y}

/-- .                                                                             -/
private def positions (h D : ℕ) : ℕ := (h+2) * (h+1) * D * D

private def width (h D : ℕ) : ℕ := positions h D * (h+1)^h

/-- .                                                                     -/
def bound (h D : ℕ) : ℕ := (h+1) * width h D

private abbrev Code (h D k : ℕ) :=
  Fin (h+2) × Fin (h+1) × Fin D × Fin D × (Fin h → Fin (k+1))

private def decode {h D k : ℕ} : Code h D k → (Fin (h+2) →₀ ℕ)
  | ⟨u,v,a,b,g⟩ => Finsupp.equivFunOnFinite.symm
      (u.insertNth (α := fun _ ↦ ℕ) a.val (v.insertNth (α := fun _ ↦ ℕ) b.val (fun i ↦ (g i).val)))

/-- .                                                                   
                                                                         -/
private theorem exists_code {h D k : ℕ} (a : Fin (h+2) → (Fin (h+2) →₀ ℕ))
    (ha0 : ∀ i, a i i = 0) (haD : ∀ i j, a i j ≤ D) (c : Fin (h+2) →₀ ℕ)
    (hk : ∀ j, c j ≤ k) (hn : ∀ i, ¬ a i ≤ c) : ∃ q : Code h D k, decode q = c := by
  have small (i : Fin (h+2)) : ∃ v, c (i.succAbove v) < D := by
    by_contra! hh
    apply hn i
    apply Finsupp.le_def.mpr
    exact (Fin.forall_iff_succAbove i).mpr
      ⟨by simp [ha0], fun v ↦ (haD i _).trans (hh v)⟩
  obtain ⟨w, hw⟩ := small 0
  let u := (0 : Fin (h+2)).succAbove w
  obtain ⟨v, hv⟩ := small u
  refine ⟨⟨u, v, ⟨_,hw⟩, ⟨_,hv⟩, fun j ↦ ⟨_, Nat.lt_succ_of_le (hk (u.succAbove (v.succAbove j)))⟩⟩, ?_⟩
  apply Finsupp.equivFunOnFinite.injective
  rw [decode, Equiv.apply_symm_apply]
  exact Fin.insertNth_eq_iff.mpr ⟨rfl, Fin.insertNth_eq_iff.mpr ⟨rfl,rfl⟩⟩

/-- .                                                                   
                                                                            -/
private def testExp {h L : ℕ} (a : Fin (h+1) → Fin (L+1)) : Fin (h+2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons ((h+1)*L - ∑ i, (a i).val) (fun i ↦ (a i).val))

private theorem testExp_injective {h L : ℕ} : Function.Injective (@testExp h L) := by
  intro a b he
  funext i
  apply Fin.ext
  exact congrArg (fun d : Fin (h+2) →₀ ℕ ↦ d i.succ) he

private theorem testExp_degree {h L : ℕ} (a : Fin (h+1) → Fin (L+1)) :
    (testExp a).degree = (h+1)*L := by
  have hs : ∑ i, (a i).val ≤ (h+1)*L := calc
    _ ≤ ∑ _ : Fin (h+1), L := Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (a i).isLt
    _ = _ := by simp
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  exact Nat.sub_add_cancel hs

private theorem code_lt_tests (h D : ℕ) :
    Fintype.card (Code h D (bound h D)) < Fintype.card (Fin (h+1) → Fin (width h D+1)) := by
  let L := width h D
  have hk : bound h D + 1 ≤ (h+1)*(L+1) := by dsimp [bound,L]; rw [Nat.mul_add_one]; omega
  suffices positions h D * (bound h D+1)^h < (L+1)^(h+1) by
    simpa only [Code, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, positions,
      mul_assoc, L] using this
  calc
    _ ≤ positions h D * ((h+1)*(L+1))^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk h)
    _ = L * (L+1)^h := by rw [mul_pow, ← mul_assoc]; rfl
    _ < (L+1) * (L+1)^h := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = _ := by rw [pow_succ']

/-- .                                                                -/
private def evalOn {A : Type*} (X : A → (σ → K)) : MvPolynomial σ K →ₗ[K] (A → K) :=
  LinearMap.pi fun z ↦ (aeval (X z)).toLinearMap

/-- .                                                                     
                                                               -/
private theorem remainder {n : ℕ} {A ι : Type*} (X : A → (Fin n → K))
    (b : ι → MvPolynomial (Fin n) K) (hb : ∀ i, b i ≠ 0)
    (hz : ∀ i z, eval (X z) (b i) = 0) (p : MvPolynomial (Fin n) K) :
    ∃ r : MvPolynomial (Fin n) K, evalOn X p = evalOn X r ∧ r.totalDegree ≤ p.totalDegree ∧
      ∀ c ∈ r.support, ∀ i, ¬ degLex.degree (b i) ≤ c := by
  classical
  obtain ⟨g,r,he,hg,hn⟩ := degLex.div (b := b)
    (fun i ↦ isUnit_iff_ne_zero.mpr (degLex.leadingCoeff_eq_zero_iff.not.mpr (hb i))) p
  let t := ∑ i ∈ g.support, g i * b i
  have he' : p = t + r := by simpa [t,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul] using he
  have ht : t.totalDegree ≤ p.totalDegree := totalDegree_finsetSum_le fun i _ ↦ by
    rw [mul_comm (g i)]; exact degLex_totalDegree_monotone (hg i)
  refine ⟨r, ?_, ?_, hn⟩
  · funext z
    change eval (X z) p = eval (X z) r
    rw [he']; simp [t,hz]
  · have hr : r = p - t := by rw [he']; abel
    rw [hr]; exact (totalDegree_sub _ _).trans (max_le le_rfl ht)

private def normalEval {h D k : ℕ} {A : Type*} (X : A → (Fin (h+2) → K))
    (q : Code h D k) : A → K := evalOn X (monomial (decode q) 1)

/-- .                                                                       
                                                                        -/
private theorem eval_mem_normal_span {h D k : ℕ} {A : Type*} (X : A → (Fin (h+2) → K))
    (b : Fin (h+2) → MvPolynomial (Fin (h+2)) K) (hb : ∀ i, b i ≠ 0)
    (hmiss : ∀ i, degLex.degree (b i) i = 0) (hd : ∀ i, (b i).totalDegree ≤ D)
    (hz : ∀ i z, eval (X z) (b i) = 0) (p : MvPolynomial (Fin (h+2)) K) (hk : p.totalDegree ≤ k) :
    evalOn X p ∈ span K (Set.range (normalEval (D := D) (k := k) X)) := by
  classical
  obtain ⟨r,he,hr,hn⟩ := remainder X b hb hz p
  have hlead (i j : Fin (h+2)) : degLex.degree (b i) j ≤ D :=
    (le_degreeOf_of_mem_support j (degLex.degree_mem_support (hb i))).trans
      ((degreeOf_le_totalDegree _ _).trans (hd i))
  rw [he,r.as_sum,map_sum]
  apply Submodule.sum_mem
  intro c hc
  obtain ⟨q,hq⟩ := exists_code (fun i ↦ degLex.degree (b i)) hmiss hlead c
    (fun j ↦ (le_degreeOf_of_mem_support j hc).trans ((degreeOf_le_totalDegree _ _).trans (hr.trans hk)))
    (hn c hc)
  have hscalar : coeff c r • monomial c (1 : K) = monomial c (coeff c r) := by simp [smul_monomial]
  rw [← hscalar,map_smul]
  apply Submodule.smul_mem
  exact subset_span ⟨q, by rw [normalEval,hq]⟩

/-- .                                                        -/
private theorem homogeneous_dependence {h D : ℕ} {A : Type*} (X : A → (Fin (h+2) → K))
    (p : Fin (h+2) → MvPolynomial (Fin (h+1)) K) (hp : ∀ i, p i ≠ 0)
    (hd : ∀ i, (p i).totalDegree ≤ D) (hz : ∀ i z, eval (X z ∘ i.succAbove) (p i) = 0) :
    ∃ f : MvPolynomial (Fin (h+2)) K, f ≠ 0 ∧ f.IsHomogeneous (bound h D) ∧ evalOn X f = 0 := by
  classical
  let b (i : Fin (h+2)) := rename i.succAbove (p i)
  have hb i : b i ≠ 0 := (rename_eq_zero_iff_of_injective _ Fin.succAbove_right_injective).not.mpr (hp i)
  have hmiss (i : Fin (h+2)) : degLex.degree (b i) i = 0 := by
    have hm := degLex.degree_mem_support (hb i)
    change _ ∈ (rename i.succAbove (p i)).support at hm
    rw [support_rename_of_injective Fin.succAbove_right_injective] at hm
    obtain ⟨d,_,he⟩ := Finset.mem_image.mp hm
    rw [← he]; exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  let T := Fin (h+1) → Fin (width h D + 1)
  let m (q : T) : MvPolynomial (Fin (h+2)) K := monomial (testExp q) 1
  have hmi : LinearIndependent K m :=
    (basisMonomials _ K).linearIndependent.comp _ testExp_injective
  have hm q : (m q).IsHomogeneous (bound h D) := isHomogeneous_monomial _ (testExp_degree q)
  let E := evalOn X
  let N := normalEval (D := D) (k := bound h D) X
  have hs : span K (Set.range (E ∘ m)) ≤ span K (Set.range N) := by
    apply span_le.mpr
    rintro _ ⟨q,rfl⟩
    exact eval_mem_normal_span X b hb hmiss (fun i ↦ (totalDegree_rename_le _ _).trans (hd i))
      (fun i z ↦ (eval_rename _ _ _).trans (hz i z)) (m q) (hm q).totalDegree_le
  let := Module.Finite.span_of_finite K (Set.finite_range N)
  have hl : ¬ LinearIndependent K (E ∘ m) := fun H ↦ (code_lt_tests h D).not_ge
    (((linearIndependent_iff_card_le_finrank_span.mp H).trans (Submodule.finrank_mono hs)).trans
      (finrank_range_le_card N))
  obtain ⟨a,ha,q,hq⟩ := Fintype.not_linearIndependent_iff.mp hl
  refine ⟨∑ i, a i • m i, fun h0 ↦ hq (Fintype.linearIndependent_iff.mp hmi a h0 q), ?_, ?_⟩
  · exact (homogeneousSubmodule _ K _).sum_mem fun i _ ↦ (homogeneousSubmodule _ K _).smul_mem _ (hm i)
  · simpa only [map_sum,map_smul,Function.comp_apply,E] using ha

/-- .                                                                     
                             -/
theorem eval_smul_point {k : ℕ} {p : MvPolynomial σ K} (hp : p.IsHomogeneous k) (c : K) (x : σ → K) :
    eval (c • x) p = c^k * eval x p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [eval_monomial,Pi.smul_apply,smul_eq_mul,mul_pow,Finsupp.prod,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hd]
  ac_rfl

/-- .                                                                      
                                                                          -/
theorem cone_equation {h D : ℕ} {s : Set (σ → K)} (hs : ProjectionCertificate (h+1) D s)
    (j : Fin (h+2) ↪ σ) : ∃ p : MvPolynomial (Fin (h+2)) K,
      p ≠ 0 ∧ p.IsHomogeneous (bound h D) ∧ ∀ y ∈ radialCone s, eval (y ∘ j) p = 0 := by
  let X (z : s) := z.val ∘ j
  choose p h0 hd hz using fun i : Fin (h+2) ↦ hs (i.succAboveEmb.trans j)
  obtain ⟨f,hf,hh,he⟩ := homogeneous_dependence X p h0 hd (fun i z ↦ hz i z.val z.property)
  refine ⟨f,hf,hh,?_⟩
  rintro _ ⟨c,x,hx,rfl⟩
  change eval (c • (x ∘ j)) f = 0
  have hx0 : eval (x ∘ j) f = 0 := congrFun he ⟨x,hx⟩
  rw [eval_smul_point hh, hx0, mul_zero]

/-- .                                                                        
                                                                     -/
theorem uniform_cone_projection (h D : ℕ) : ∃ B : ℕ, ∀ s : Set (σ → K),
    ProjectionCertificate (h+1) D s → ∀ j : Fin (h+2) ↪ σ, ∃ p : MvPolynomial (Fin (h+2)) K,
      p ≠ 0 ∧ p.IsHomogeneous B ∧ p.totalDegree ≤ B ∧ ∀ y ∈ radialCone s, eval (y ∘ j) p = 0 := by
  refine ⟨bound h D, fun _ hs j ↦ ?_⟩
  obtain ⟨p,hp,hh,hz⟩ := cone_equation hs j
  exact ⟨p,hp,hh,hh.totalDegree_le,hz⟩

/-- .                                                                         -/
theorem bound_eq (h D : ℕ) : bound h D = (h+2) * (h+1)^(h+2) * D^2 := by
  simp only [bound,width,positions,pow_add,pow_two]
  ring

/-- .                                                                    -/
theorem cone_certificate {h D : ℕ} {s : Set (σ → K)} (hs : ProjectionCertificate (h+1) D s) :
    ProjectionCertificate (h+2) (bound h D) (radialCone s) := by
  intro j
  obtain ⟨p,hp,hh,hz⟩ := cone_equation hs j
  exact ⟨p,hp,hh.totalDegree_le,hz⟩

/-- .                                                -/
def zeroSet (E : Set (MvPolynomial σ K)) : Set (σ → K) := {y | ∀ p ∈ E, eval y p = 0}

/-- .                                                                       
                                                                            
                                                                              -/
theorem support_equations [Fintype σ] {h D : ℕ} {s : Set (σ → K)}
    (hs : ProjectionCertificate (h+1) D s) :
    ∃ F : Finset (MvPolynomial σ K), F.card ≤ (Fintype.card σ).descFactorial (h+2) ∧
      (∀ p ∈ F, p ≠ 0 ∧ p.IsHomogeneous (bound h D) ∧ p.totalDegree ≤ bound h D) ∧
      radialCone s ⊆ zeroSet (F : Set (MvPolynomial σ K)) ∧
      ∀ E : Set (MvPolynomial σ K), ↑F ⊆ E → ProjectionCertificate (h+2) (bound h D) (zeroSet E) := by
  classical
  choose p hp hh hz using cone_equation hs
  let lift (j : Fin (h+2) ↪ σ) := rename j (p j)
  let F := Finset.univ.image lift
  have hmem j : lift j ∈ F := Finset.mem_image_of_mem lift (Finset.mem_univ j)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · calc
      F.card ≤ (Finset.univ : Finset (Fin (h+2) ↪ σ)).card := Finset.card_image_le
      _ = _ := by rw [Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin]
  · intro q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    have hhom : (lift j).IsHomogeneous (bound h D) := (hh j).rename_isHomogeneous
    exact ⟨(rename_eq_zero_iff_of_injective _ j.injective).not.mpr (hp j), hhom, hhom.totalDegree_le⟩
  · intro y hy q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact (eval_rename _ _ _).trans (hz j y hy)
  · intro E hE j
    refine ⟨p j, hp j, (hh j).totalDegree_le, fun y hy ↦ ?_⟩
    exact (eval_rename _ _ _).symm.trans (hy (lift j) (hE (hmem j)))

/-- .                                                                                      -/
def gradeOne (x : σ → K) (j : Option σ) : K := j.elim 1 x

/-- .                                                                         
                                                                                 -/
theorem gradeOne_certificate {t D : ℕ} {s : Set (σ → K)} (hs : ProjectionCertificate t D s) :
    ProjectionCertificate t (max D 1) (gradeOne '' s) := by
  classical
  intro j
  by_cases hj : ∃ i, j i = none
  · obtain ⟨i,hi⟩ := hj
    refine ⟨X i - 1, ?_, ?_, ?_⟩
    · intro he
      have he' := congrArg (eval (fun _ : Fin t ↦ (0 : K))) he
      simp at he'
    · exact (totalDegree_sub _ _).trans (by simp)
    · rintro _ ⟨x,_,rfl⟩
      simp [gradeOne,hi]
  · have hn (i) : j i ≠ none := fun hi ↦ hj ⟨i,hi⟩
    let k (i : Fin t) := (j i).get (Option.isSome_iff_ne_none.mpr (hn i))
    have hk (i) : some (k i) = j i := Option.some_get _
    have hk' : Function.Injective k := fun i l e ↦
      j.injective ((hk i).symm.trans ((congrArg some e).trans (hk l)))
    obtain ⟨p,hp,hd,hz⟩ := hs ⟨k,hk'⟩
    refine ⟨p,hp,hd.trans (le_max_left _ _), ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have he : gradeOne x ∘ j = x ∘ k := by
      funext i
      change (j i).elim 1 x = x (k i)
      rw [← hk]; rfl
    rw [he]; exact hz x hx

end
end Erdos1083.ConeDep17
