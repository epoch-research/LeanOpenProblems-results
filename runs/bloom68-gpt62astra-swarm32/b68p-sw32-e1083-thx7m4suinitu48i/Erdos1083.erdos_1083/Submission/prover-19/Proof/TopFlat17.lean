import Submission.Proof.FlatDivisor17

/-! .                                                          

                                                                           
                                                                            
                                                                          
                                                                          
                                                                           
-/

namespace Erdos1083.FlatDivisor
open Module Submodule
noncomputable section
variable {K σ : Type*} [Field K] [Fintype σ]

/-- .                                            -/
theorem exists_coordinate_pivot (T : Submodule K (σ → K)) (t : ℕ) (hr : finrank K T = t) :
    ∃ I : Fin t ↪ σ, Function.Bijective ((LinearMap.funLeft K K I).domRestrict T) := by
  classical
  let a (j : σ) : Dual K T := (LinearMap.proj j).domRestrict T
  have hs : span K (Set.range a) = ⊤ := by
    apply top_unique
    intro l _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    have h0 : x = 0 := by
      apply Subtype.ext; funext j
      exact ((iInf_le (fun i ↦ (a i).ker) j) hx : x.val j = 0)
    simp [h0]
  have hd : finrank K (span K (Set.range a)) = t := by rw [hs, finrank_top, Subspace.dual_finrank_eq, hr]
  have h := Submodule.exists_fun_fin_finrank_span_eq K (Set.range a)
  rw [hd] at h
  obtain ⟨b, hb, hbs, hbli⟩ := h
  choose I hI using hb
  have hi : Function.Injective I := fun i j e ↦ hbli.injective ((hI i).symm.trans ((congrArg a e).trans (hI j)))
  let e : Fin t ↪ σ := ⟨I,hi⟩
  have hinj : Function.Injective ((LinearMap.funLeft K K e).domRestrict T) := by
    intro x y he
    apply Subtype.ext; funext k
    have hm : a k ∈ span K (Set.range b) := hbs.symm ▸ subset_span (Set.mem_range_self _)
    apply Submodule.span_induction (p := fun c _ ↦ c x = c y) ?_ ?_ ?_ ?_ hm
    · rintro f ⟨j,rfl⟩
      rw [← hI]; exact congrFun he j
    · simp
    · intro u v _ _ hu hv; simp [hu, hv]
    · intro c u _ hu; simp [hu]
  exact ⟨e, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hr)).mp hinj⟩

section Count
variable [Infinite K] {ι : Type*} [Fintype ι] {t D : ℕ}

/-- .                                                                             
                                                     -/
theorem top_count_at_pivot (T : ι → Submodule K (σ → K)) (I : Fin t → σ)
    (ht : Function.Injective T) (hr : ∀ i, finrank K (T i) = t)
    (hI : ∀ i, Function.Bijective ((LinearMap.funLeft K K I).domRestrict (T i)))
    (hvan : ∀ k : σ, ∃ p : MvPolynomial (Fin (t+1)) K, p ≠ 0 ∧ p.totalDegree ≤ D ∧
      ∀ i, ∀ x ∈ T i, MvPolynomial.eval (x ∘ Fin.snoc I k) p = 0) :
    Fintype.card ι ≤ D^(Fintype.card σ) := by
  classical
  let r (k : σ) := LinearMap.funLeft K K (Fin.snoc I k)
  let A (k : σ) := Finset.univ.image (fun i ↦ (T i).map (r k))
  have hmk (i : ι) (k : σ) : (T i).map (r k) ∈ A k := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let code (i : ι) (k : σ) : A k := ⟨(T i).map (r k), hmk i k⟩
  have sub_le {i j : ι} (hc : code i = code j) : T i ≤ T j := by
    intro x hx
    obtain ⟨y, hy⟩ := (hI j).2 (x ∘ I)
    suffices y.val = x from this ▸ y.property
    funext k
    have he : (T i).map (r k) = (T j).map (r k) := congrArg Subtype.val (congrFun hc k)
    have hm : r k x ∈ (T j).map (r k) := he ▸ Submodule.mem_map_of_mem hx
    obtain ⟨w, hw, hwe⟩ := hm
    have hyw : y = ⟨w, hw⟩ := (hI j).1 <| hy.trans (by
      funext l
      simpa [r, LinearMap.funLeft_apply] using (congrFun hwe l.castSucc).symm)
    have hlast : w k = x k := by simpa [r, LinearMap.funLeft_apply] using congrFun hwe (Fin.last t)
    exact (congrArg (fun z : T j ↦ z.val k) hyw).trans hlast
  have hc : Function.Injective code := fun i j h ↦ ht (le_antisymm (sub_le h) (sub_le h.symm))
  have ha (k : σ) : Fintype.card (A k) ≤ D := by
    obtain ⟨p, hp, hd, hz⟩ := hvan k
    apply le_trans (b := p.totalDegree) _ hd
    refine hyperplanes_le p ⊤ ?_ (fun a : A k ↦ a.val) Subtype.val_injective (fun _ ↦ le_top) ?_ ?_
    · by_contra! h
      apply hp
      exact MvPolynomial.funext fun x ↦ by simpa using h x
    · rintro ⟨a, ha⟩
      change finrank K a + 1 = _
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      have hinj : Function.Injective ((r k).domRestrict (T i)) := by
        intro x y hxy
        apply (hI i).1; funext l
        simpa [r, LinearMap.funLeft_apply] using congrFun hxy l.castSucc
      rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, hr]
      simp
    · rintro ⟨a, ha⟩ z hz'
      change z ∈ a at hz'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨x, hx, rfl⟩ := hz'
      exact hz i x hx
  calc
    Fintype.card ι ≤ Fintype.card (∀ k, A k) := Fintype.card_le_of_injective code hc
    _ = ∏ k, Fintype.card (A k) := Fintype.card_pi
    _ ≤ ∏ _k : σ, D := Finset.prod_le_prod (by simp) (fun k _ ↦ ha k)
    _ = D ^ Fintype.card σ := by simp

/-- .                                                                                   
                                                                                       
                                            -/
theorem top_count (S : Set (σ → K)) (T : ι → Submodule K (σ → K))
    (ht : Function.Injective T) (hr : ∀ i, finrank K (T i) = t) (hT : ∀ i, ↑(T i) ⊆ S)
    (cert : ∀ j : Fin (t+1) ↪ σ, ∃ p : MvPolynomial (Fin (t+1)) K,
      p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ z ∈ S, MvPolynomial.eval (z ∘ j) p = 0) :
    Fintype.card ι ≤ (Fintype.card σ)^t * (max D 1)^(Fintype.card σ) := by
  classical
  choose I hI using fun i ↦ exists_coordinate_pivot (T i) t (hr i)
  let f (i : ι) : Fin t → σ := I i
  have hpart (J : Fin t → σ) : Fintype.card {i // f i = J} ≤ (max D 1)^(Fintype.card σ) := by
    apply top_count_at_pivot (T ∘ Subtype.val) J (ht.comp Subtype.val_injective) (fun i ↦ hr i.val)
      (by rintro ⟨i, hi⟩; subst J; exact hI i)
    intro k
    let e : Fin (t+1) → σ := Fin.snoc J k
    by_cases hj : Function.Injective e
    · obtain ⟨p,hp,hd,hz⟩ := cert ⟨e,hj⟩
      exact ⟨p,hp,hd.trans (le_max_left ..),fun i z h ↦ hz z (hT i.val h)⟩
    · obtain ⟨u,v,hu,hne⟩ := Function.not_injective_iff.mp hj
      refine ⟨MvPolynomial.X u - MvPolynomial.X v, sub_ne_zero.mpr (MvPolynomial.X_injective.ne hne),
        (MvPolynomial.totalDegree_sub ..).trans (by simp), ?_⟩
      intro i z hz
      simp only [map_sub, MvPolynomial.eval_X, Function.comp_apply, sub_eq_zero]
      exact congrArg z hu
  calc
    Fintype.card ι = ∑ J, Fintype.card {i // f i = J} := by
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f)]
    _ ≤ ∑ _ : Fin t → σ, (max D 1)^Fintype.card σ := Finset.sum_le_sum fun J _ ↦ hpart J
    _ = _ := by simp

end Count

open scoped Classical in
/-- .                                                                                  
                                                                                    
                                                                                -/
theorem flat_divisor_packages [Infinite K] {α ι : Type*} [Fintype α] [Fintype ι]
    (D E h : ℕ) (S : Set (MvPolynomial σ K)) (deg : ∀ p ∈ S, p.totalDegree ≤ D)
    (x : α → σ → K) (L : ι → Submodule K (σ → K)) (hinj : Function.Injective L)
    (hL : ∀ i, ∀ z ∈ L i, ∀ p ∈ S, MvPolynomial.eval z p = 0)
    (hr : ∀ i, finrank K (L i) = h) (ht : ∀ i, finrank K (tangent S (x i)) ≤ h+1)
    (cert : ∀ j : Fin ((h+1)+1) ↪ σ, ∃ p : MvPolynomial (Fin ((h+1)+1)) K,
      p ≠ 0 ∧ p.totalDegree ≤ E ∧ ∀ z, (∀ q ∈ S, MvPolynomial.eval z q = 0) →
      MvPolynomial.eval (z ∘ j) p = 0) :
    ∃ Z : Finset (Submodule K (σ → K)),
      Z.card ≤ (Fintype.card σ)^(h+1) * (max E 1)^(Fintype.card σ) ∧
      (∀ T ∈ Z, finrank K T = h+1 ∧ ∀ z ∈ T, ∀ p ∈ S, MvPolynomial.eval z p = 0) ∧
      ∀ a, (Finset.univ.filter (fun i ↦ x a ∈ L i)).card ≤ max D 1 ∨
        ∃ T ∈ Z, x a ∈ T ∧ ∀ i, x a ∈ L i → L i ≤ T := by
  classical
  let inc a := Finset.univ.filter (fun i ↦ x a ∈ L i)
  let H := Finset.univ.filter (fun a ↦ max D 1 < (inc a).card)
  let T (a : α) := tangent S (x a)
  let Z := H.image T
  have parts a (ha : a ∈ H) : finrank K (T a) = h+1 ∧
      (∀ z ∈ T a, ∀ p ∈ S, MvPolynomial.eval z p = 0) ∧ x a ∈ T a := by
    have he : max D 1 < (inc a).card := (Finset.mem_filter.mp ha).2
    have ht' j (hj : j ∈ inc a) : L j ≤ T a := le_tangent _ (hL j) (Finset.mem_filter.mp hj).2
    have hone : 1 < (inc a).card := (le_max_right D 1).trans_lt he
    obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hone
    have rank' : h < finrank K (T a) := by
      by_contra! hc
      have hbc j (hj : j ∈ inc a) : L j = T a := Submodule.eq_of_le_of_finrank_le (ht' j hj) (hr j ▸ hc)
      exact hne (hinj ((hbc u hu).trans (hbc v hv).symm))
    have htop := flat_divisors_or_tangent D h S deg (x a) (L ∘ (Subtype.val : inc a → ι))
      (hinj.comp Subtype.val_injective) (fun i ↦ (Finset.mem_filter.mp i.property).2)
      (fun i ↦ hL i.val) (fun i ↦ hr i.val) (ht a)
    refine ⟨le_antisymm (ht a) rank', htop.resolve_left ?_, ht' u hu (Finset.mem_filter.mp hu).2⟩
    simpa using (not_le.mpr (lt_of_le_of_lt (le_max_left D 1) he))
  have hinfo U (hU : U ∈ Z) : finrank K U = h+1 ∧ ∀ z ∈ U, ∀ p ∈ S, MvPolynomial.eval z p = 0 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨(parts a ha).1,(parts a ha).2.1⟩
  refine ⟨Z, ?_, hinfo, fun a ↦ ?_⟩
  · have hbound := top_count {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
      (Subtype.val : Z → Submodule K (σ → K)) Subtype.val_injective
      (fun u ↦ (hinfo u u.property).1) (fun u ↦ (hinfo u u.property).2) cert
    simpa using hbound
  · by_cases ha : max D 1 < (inc a).card
    · have hm : a ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      exact Or.inr ⟨T a, Finset.mem_image_of_mem _ hm, (parts a hm).2.2,
        fun i hi ↦ le_tangent _ (hL i) hi⟩
    · exact Or.inl (not_lt.mp ha)

end
end Erdos1083.FlatDivisor
