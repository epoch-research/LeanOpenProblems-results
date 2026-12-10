import Submission.Proof.TopFlat17
import Submission.Proof.TQ17Lifts
import Submission.Proof.QuadSec17

/-! .                                                             

                                                                          
                                                                          
                                                                            
                                                                                
                                                                  
                                                                             

                                                                               
                                                                             
                                                                            
-/
noncomputable section
namespace Erdos1083.TopQuad17
open Module LinearMap Submodule MvPolynomial QuadSec17
variable {K σ ι : Type*} [Field K] [Fintype σ] {m D : ℕ}

/-- .                                                                             -/
def ProjectionCertificate (t D : ℕ) (S : Set (σ → K)) : Prop :=
  ∀ j : Fin t ↪ σ, ∃ p : MvPolynomial (Fin t) K,
    p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ z ∈ S, eval (z ∘ j) p = 0

/-- .                                                                          -/
def bound (n D : ℕ) : ℕ := n.factorial * (D / 2 * D ^ n)

/-- .                                                                         -/
theorem NullChart.mono {V : Type*} [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
    {L W : Submodule K V} (hc : NullChart (B.restrict L)) (hle : L ≤ W) :
    NullChart (B.restrict W) := by
  obtain ⟨e,v,z,hee,hev,hez,hzz⟩ := hc
  exact ⟨⟨e.val,hle e.property⟩,⟨v.val,hle v.property⟩,⟨z.val,hle z.property⟩,hee,hev,hez,hzz⟩

section FiniteFamily
variable [Fintype ι]

/-- .                                                                     
                                                                           -/
theorem count_lifts (S : Set (σ → K)) (cert : ProjectionCertificate (m+1) D S)
    (I : Fin (m+1) ↪ σ) (q : MvPolynomial (Fin (m+1)) K) (hq : TraceEquation q)
    (A : ι → ((Fin (m+1) → K) →ₗ[K] (σ → K))) (hA : Function.Injective A)
    (hpiv : ∀ i x, A i x ∘ I = x) (hS : ∀ i x, eval x q = 0 → A i x ∈ S) :
    Fintype.card ι ≤ D ^ (Fintype.card σ - (m+1)) := by
  classical
  obtain ⟨u,hu⟩ : q.vars.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    have hd := totalDegree_eq_zero_iff_eq_C.mpr (vars_eq_empty_iff_eq_C.mp h)
    rw [hq.degree] at hd
    contradiction
  let T := (Set.range I)ᶜ
  let l (k : T) (i : ι) : Dual K (Fin (m+1) → K) := (LinearMap.proj k.val).comp (A i)
  let M (k : T) := Finset.univ.image (l k)
  let code (i : ι) (k : T) : M k := ⟨l k i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hinj : Function.Injective code := by
    intro i j he
    apply hA
    apply LinearMap.ext
    intro x
    funext k
    by_cases hk : k ∈ Set.range I
    · obtain ⟨a,rfl⟩ := hk
      exact (congrFun (hpiv i x) a).trans (congrFun (hpiv j x) a).symm
    · exact DFunLike.congr_fun (congrArg Subtype.val (congrFun he (⟨k,hk⟩ : T))) x
  have hM (k : T) : Fintype.card (M k) ≤ D := by
    let J := I ∘ u.succAbove
    have he : Function.Injective (Fin.cons k.val J) := Fin.cons_injective_of_injective
      (fun ⟨i,hi⟩ ↦ k.property ⟨u.succAbove i,hi⟩) (I.injective.comp Fin.succAbove_right_injective)
    obtain ⟨p,hp,hd,hz⟩ := cert ⟨_,he⟩
    refine (linear_graphs_le hq u hu (fun a : M k ↦ a.val) Subtype.val_injective p hp ?_).trans hd
    rintro ⟨a,ha⟩ x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    have hh := hz _ (hS i x hx)
    change eval (A i x ∘ Fin.cons k.val J) p = 0 at hh
    rw [Fin.comp_cons, show A i x ∘ J = x ∘ u.succAbove from congrArg (· ∘ u.succAbove) (hpiv i x)] at hh
    exact hh
  calc
    Fintype.card ι ≤ Fintype.card (∀ k, M k) := Fintype.card_le_of_injective code hinj
    _ = ∏ k, Fintype.card (M k) := Fintype.card_pi
    _ ≤ ∏ _k : T, D := Finset.prod_le_prod (by simp) (fun k _ ↦ hM k)
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ]
      change D ^ Fintype.card ↥(Set.range I)ᶜ = _
      rw [Fintype.card_compl_set, Set.card_range_of_injective I.injective, Fintype.card_fin]

/-- .                                                           -/
private lemma card_le_fibers {β : Type*} [Fintype β] (f : ι → β) (N : ℕ)
    [∀ b, Fintype {i // f i = b}] (h : ∀ b, Fintype.card {i // f i = b} ≤ N) :
    Fintype.card ι ≤ Fintype.card β * N := by
  calc
    Fintype.card ι = ∑ b, Fintype.card {i // f i = b} := by
      rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv f)]
    _ ≤ ∑ _ : β, N := Finset.sum_le_sum fun b _ ↦ h b
    _ = _ := by simp

/-- .                                                                           
                                                                                  -/
theorem count_at_pivot (S : Set (σ → K)) (cert : ProjectionCertificate (m+1) D S)
    (I : Fin (m+1) ↪ σ) (A : ι → ((Fin (m+1) → K) →ₗ[K] (σ → K))) (hA : Function.Injective A)
    (hpiv : ∀ i x, A i x ∘ I = x) (q : ι → MvPolynomial (Fin (m+1)) K)
    (hq : ∀ i, TraceEquation (q i)) (hS : ∀ i x, eval x (q i) = 0 → A i x ∈ S) :
    Fintype.card ι ≤ D / 2 * D ^ (Fintype.card σ - (m+1)) := by
  classical
  let M := Finset.univ.image (fun i ↦ Associates.mk (q i))
  let c (i : ι) : M := ⟨Associates.mk (q i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hm (b : M) : ∃ i, c i = b := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp b.property
    exact ⟨i,Subtype.ext hi⟩
  choose r hr using hm
  have hval (b : M) : Associates.mk (q (r b)) = b.val := congrArg Subtype.val (hr b)
  obtain ⟨p,hp,hd,hz⟩ := cert I
  have hcard : Fintype.card M ≤ D / 2 := by
    refine (quadratic_factors_le (q ∘ r) (fun b ↦ hq (r b)) ?_ p hp ?_).trans (Nat.div_le_div_right hd)
    · intro b b' he
      exact Subtype.ext ((hval b).symm.trans (he.trans (hval b')))
    · intro b
      apply (hq (r b)).principal
      intro x hx
      simpa only [hpiv] using hz _ (hS _ x hx)
  refine (card_le_fibers c _ fun b ↦ ?_).trans (Nat.mul_le_mul_right _ hcard)
  apply count_lifts S cert I (q (r b)) (hq _) (A ∘ Subtype.val) (hA.comp Subtype.val_injective)
    (fun i ↦ hpiv i.val)
  rintro ⟨i,hi⟩ x hx
  have he : Associates.mk (q (r b)) = Associates.mk (q i) := (hval b).trans (congrArg Subtype.val hi).symm
  exact hS i x (eval_zero_of_dvd (Associates.mk_eq_mk_iff_associated.mp he).dvd x hx)

variable [Infinite K] [NeZero (2 : K)]

/-- .                                                                         
                                                                                    -/
theorem spaces_at_pivot (S : Set (σ → K)) (cert : ProjectionCertificate (m+1) D S)
    (I : Fin (m+1) ↪ σ) (B : LinearMap.BilinForm K (σ → K)) (hs : B.IsSymm)
    (W : ι → Submodule K (σ → K)) (hW : Function.Injective W)
    (hpiv : ∀ i, Function.Bijective ((LinearMap.funLeft K K I).domRestrict (W i)))
    (hc : ∀ i, NullChart (B.restrict (W i))) (hS : ∀ i x, x ∈ W i → B x x = 0 → x ∈ S) :
    Fintype.card ι ≤ D / 2 * D ^ (Fintype.card σ - (m+1)) := by
  let E i := LinearEquiv.ofBijective ((LinearMap.funLeft K K I).domRestrict (W i)) (hpiv i)
  let A i := (W i).subtype.comp (E i).symm.toLinearMap
  let C i := (B.restrict (W i)).compl₁₂ (E i).symm.toLinearMap (E i).symm.toLinearMap
  have hR (i : ι) : (A i).range = W i := by simp [A,LinearMap.range_comp]
  have hEq i : TraceEquation (quadPoly (C i)) := ((hc i).comap_equiv (E i).symm).traceEquation
    ⟨fun x y ↦ hs.eq (A i x) (A i y)⟩
  refine count_at_pivot S cert I A (fun i j he ↦ hW (by rw [←hR i,←hR j,he]))
    (fun i x ↦ (E i).apply_symm_apply x) (fun i ↦ quadPoly (C i)) hEq ?_
  intro i x hx
  apply hS i _ ((E i).symm x).property
  change C i x x = 0
  simpa only [eval_quadPoly] using hx

/-- .                                                                      
                                                                         -/
theorem top_count (S : Set (σ → K)) (B : LinearMap.BilinForm K (σ → K)) (hs : B.IsSymm)
    (W : ι → Submodule K (σ → K)) (hW : Function.Injective W) (hd : ∀ i, finrank K (W i) = m+1)
    (hc : ∀ i, NullChart (B.restrict (W i))) (hS : ∀ i x, x ∈ W i → B x x = 0 → x ∈ S)
    (cert : ProjectionCertificate (m+1) D S) :
    Fintype.card ι ≤ (Fintype.card σ).descFactorial (m+1) * (D / 2 * D ^ (Fintype.card σ - (m+1))) := by
  classical
  choose I hI using fun i ↦ FlatDivisor.exists_coordinate_pivot (W i) (m+1) (hd i)
  refine (card_le_fibers I (D / 2 * D ^ (Fintype.card σ - (m+1))) (fun J ↦ ?_)).trans ?_
  · exact spaces_at_pivot S cert J B hs (W ∘ Subtype.val) (hW.comp Subtype.val_injective)
      (by rintro ⟨i,hi⟩; subst J; exact hI i) (fun i ↦ hc i.val) (fun i ↦ hS i.val)
  · simp only [Fintype.card_embedding_eq, Fintype.card_fin, le_refl]

end FiniteFamily

private theorem chart_bound_le (n t D : ℕ) : n.descFactorial t * (D / 2 * D ^ (n-t)) ≤ bound n D := by
  by_cases h : t ≤ n
  · have hc : n.descFactorial t ≤ n.factorial := (Nat.descFactorial_eq_div h).symm ▸ Nat.div_le_self ..
    rcases eq_or_ne D 0 with rfl | hD
    · simp [bound]
    · exact Nat.mul_le_mul hc (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hD) (Nat.sub_le n t)))
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]

/-- .                                                                         
                                                                           
                                                                -/
theorem top_cardinal [Infinite K] [NeZero (2 : K)]
    (S : Set (σ → K)) (B : LinearMap.BilinForm K (σ → K)) (hs : B.IsSymm)
    (W : ι → Submodule K (σ → K)) (hW : Function.Injective W) (hd : ∀ i, finrank K (W i) = m+1)
    (hc : ∀ i, NullChart (B.restrict (W i))) (hS : ∀ i x, x ∈ W i → B x x = 0 → x ∈ S)
    (cert : ProjectionCertificate (m+1) D S) : Cardinal.mk ι ≤ bound (Fintype.card σ) D := by
  apply Cardinal.card_le_of
  intro s
  simpa using (top_count S B hs (fun i : s ↦ W i.val) (hW.comp Subtype.val_injective)
    (fun i ↦ hd i.val) (fun i ↦ hc i.val) (fun i ↦ hS i.val) cert).trans (chart_bound_le ..)

private theorem bounded_list {α : Type*} (M : Set α) (N : ℕ) (hc : Cardinal.mk M ≤ N) :
    ∃ Z : Finset α, Z.card ≤ N ∧ ∀ a, a ∈ Z ↔ a ∈ M := by
  classical
  have hfin : M.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hc.trans_lt Cardinal.natCast_lt_aleph0)
  let := hfin.fintype
  refine ⟨M.toFinset, ?_, fun _ ↦ Set.mem_toFinset⟩
  rw [Set.toFinset_card]
  rw [Cardinal.mk_fintype] at hc
  exact_mod_cast hc

/-- .                                                                            
                                                                                
                                                              -/
theorem packages [Infinite K] [NeZero (2 : K)] (m D : ℕ) (S : Set (σ → K))
    (B : LinearMap.BilinForm K (σ → K)) (hs : B.IsSymm) (cert : ProjectionCertificate (m+1) D S) :
    ∃ Z : Finset (Submodule K (σ → K)), Z.card ≤ bound (Fintype.card σ) D ∧ ∀ W, W ∈ Z ↔
      finrank K W = m+1 ∧ NullChart (B.restrict W) ∧ (∀ x ∈ W, B x x = 0 → x ∈ S) := by
  let M := {W : Submodule K (σ → K) | finrank K W = m+1 ∧ NullChart (B.restrict W) ∧
    ∀ x ∈ W, B x x = 0 → x ∈ S}
  exact bounded_list M _ <| top_cardinal S B hs (Subtype.val : M → _) Subtype.val_injective
    (fun i ↦ i.property.1) (fun i ↦ i.property.2.1) (fun i ↦ i.property.2.2) cert

/-- .                                                                               
                                                                        -/
theorem real_top_cardinal (S : Set (σ → ℝ)) (B : LinearMap.BilinForm ℝ (σ → ℝ)) (hs : B.IsSymm)
    (W : ι → Submodule ℝ (σ → ℝ)) (hW : Function.Injective W) (hd : ∀ i, finrank ℝ (W i) = m+1)
    (hr : ∀ i, 3 ≤ finrank ℝ (B.restrict (W i)).range) (hp : ∀ i, ∃ x ∈ W i, 0 < B x x)
    (hn : ∀ i, ∃ x ∈ W i, B x x < 0) (hS : ∀ i x, x ∈ W i → B x x = 0 → x ∈ S)
    (cert : ProjectionCertificate (m+1) D S) : Cardinal.mk ι ≤ bound (Fintype.card σ) D := by
  apply top_cardinal S B hs W hW hd _ hS cert
  intro i
  obtain ⟨p,hpW,hpp⟩ := hp i
  obtain ⟨n,hnW,hnn⟩ := hn i
  exact NullChart.of_sectionCondition <| SectionCondition.of_rank_signs ⟨fun x y ↦ hs.eq x.val y.val⟩
    (hr i) ⟨⟨p,hpW⟩,hpp⟩ ⟨⟨n,hnW⟩,hnn⟩

/-- .                                                                          -/
theorem real_top_count [Fintype ι] (S : Set (σ → ℝ)) (B : LinearMap.BilinForm ℝ (σ → ℝ)) (hs : B.IsSymm)
    (W : ι → Submodule ℝ (σ → ℝ)) (hW : Function.Injective W) (hd : ∀ i, finrank ℝ (W i) = m+1)
    (hr : ∀ i, 3 ≤ finrank ℝ (B.restrict (W i)).range) (hp : ∀ i, ∃ x ∈ W i, 0 < B x x)
    (hn : ∀ i, ∃ x ∈ W i, B x x < 0) (hS : ∀ i x, x ∈ W i → B x x = 0 → x ∈ S)
    (cert : ProjectionCertificate (m+1) D S) : Fintype.card ι ≤ bound (Fintype.card σ) D := by
  have h := real_top_cardinal S B hs W hW hd hr hp hn hS cert
  rw [Cardinal.mk_fintype] at h
  exact_mod_cast h

open QuadraticMap

/-- .                                                      -/
theorem quadratic_top_cardinal (S : Set (σ → ℝ)) (Q : QuadraticForm ℝ (σ → ℝ))
    (W : ι → Submodule ℝ (σ → ℝ)) (hW : Function.Injective W) (hd : ∀ i, finrank ℝ (W i) = m+1)
    (hr : ∀ i, 3 ≤ finrank ℝ (associated (Q.restrict (W i))).range)
    (hp : ∀ i, ∃ x ∈ W i, 0 < Q x) (hn : ∀ i, ∃ x ∈ W i, Q x < 0)
    (hS : ∀ i x, x ∈ W i → Q x = 0 → x ∈ S) (cert : ProjectionCertificate (m+1) D S) :
    Cardinal.mk ι ≤ bound (Fintype.card σ) D := by
  have hres (H : Submodule ℝ (σ → ℝ)) : LinearMap.BilinForm.restrict (associated Q) H = associated (Q.restrict H) := by
    ext x y; rfl
  apply real_top_cardinal S (associated Q) ⟨associated_isSymm ℝ Q⟩ W hW hd (fun i ↦ hres (W i) ▸ hr i)
    _ _ _ cert
  · simpa only [associated, associated_eq_self_apply] using hp
  · simpa only [associated, associated_eq_self_apply] using hn
  · simpa only [associated, associated_eq_self_apply] using hS

/-- .                                                                             -/
theorem quadratic_top_count [Fintype ι] (S : Set (σ → ℝ)) (Q : QuadraticForm ℝ (σ → ℝ))
    (W : ι → Submodule ℝ (σ → ℝ)) (hW : Function.Injective W) (hd : ∀ i, finrank ℝ (W i) = m+1)
    (hr : ∀ i, 3 ≤ finrank ℝ (associated (Q.restrict (W i))).range)
    (hp : ∀ i, ∃ x ∈ W i, 0 < Q x) (hn : ∀ i, ∃ x ∈ W i, Q x < 0)
    (hS : ∀ i x, x ∈ W i → Q x = 0 → x ∈ S) (cert : ProjectionCertificate (m+1) D S) :
    Fintype.card ι ≤ bound (Fintype.card σ) D := by
  have h := quadratic_top_cardinal S Q W hW hd hr hp hn hS cert
  rw [Cardinal.mk_fintype] at h
  exact_mod_cast h

/-- .                                                              -/
structure IsPackage (m : ℕ) (S : Set (σ → ℝ)) (Q : QuadraticForm ℝ (σ → ℝ))
    (W : Submodule ℝ (σ → ℝ)) : Prop where
  dimension : finrank ℝ W = m+1
  polarRank : 3 ≤ finrank ℝ (associated (Q.restrict W)).range
  positive : ∃ x ∈ W, 0 < Q x
  negative : ∃ x ∈ W, Q x < 0
  supported : ∀ x ∈ W, Q x = 0 → x ∈ S

/-- .                                                                            -/
theorem quadratic_packages (m D : ℕ) (S : Set (σ → ℝ)) (Q : QuadraticForm ℝ (σ → ℝ))
    (cert : ProjectionCertificate (m+1) D S) :
    ∃ Z : Finset (Submodule ℝ (σ → ℝ)), Z.card ≤ bound (Fintype.card σ) D ∧
      ∀ W, W ∈ Z ↔ IsPackage m S Q W := by
  let M := {W | IsPackage m S Q W}
  exact bounded_list M _ <| quadratic_top_cardinal S Q (Subtype.val : M → _) Subtype.val_injective
    (fun i ↦ i.property.dimension) (fun i ↦ i.property.polarRank) (fun i ↦ i.property.positive)
    (fun i ↦ i.property.negative) (fun i ↦ i.property.supported) cert

end Erdos1083.TopQuad17
