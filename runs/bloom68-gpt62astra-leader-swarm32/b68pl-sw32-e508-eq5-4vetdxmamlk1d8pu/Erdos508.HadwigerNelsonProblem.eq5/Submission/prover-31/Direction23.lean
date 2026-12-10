import Mathlib

/-! General position for the rational directions of a finite complex number field. -/
noncomputable section
open ComplexConjugate Polynomial Set Submodule
namespace HN.Direction

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]

def unitsK : Submonoid K where
  carrier := {x | ‖(x:ℂ)‖ = 1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change ‖(x:ℂ) * (y:ℂ)‖ = 1
    simp [show ‖(x:ℂ)‖=1 from hx, show ‖(y:ℂ)‖=1 from hy]

theorem span_units_eq_top (hI : Complex.I ∈ K)
    (hc : ∀ x ∈ K, conj x ∈ K) : span ℚ (unitsK K : Set K) = ⊤ := by
  let S := Algebra.adjoin ℚ (unitsK K : Set K)
  have hAlg : S.IsAlgebraic := fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  let E := hAlg.toIntermediateField
  have hunit (z : K) (h : ‖(z:ℂ)‖ = 1) : z ∈ E :=
    Algebra.subset_adjoin (show z ∈ (unitsK K : Set K) from h)
  let j : K := ⟨Complex.I, hI⟩
  have hj : j ∈ E := hunit j (by simp [j])
  have pure (z : K) (hz : conj (z:ℂ) = -(z:ℂ)) : z ∈ E := by
    have h1 : z ≠ 1 := by intro h; subst z; norm_num at hz
    let u := (z+1)/(z-1)
    have hu : u ∈ E := by
      apply hunit
      change ‖((z:ℂ) + 1) / ((z:ℂ) - 1)‖ = 1
      have hnorm : ‖(z:ℂ)+1‖ = ‖(z:ℂ)-1‖ := by
        rw [← Complex.norm_conj ((z:ℂ)+1), map_add, hz, map_one]
        rw [show (-(z:ℂ)+1) = -((z:ℂ)-1) by ring, norm_neg]
      rw [norm_div, hnorm, div_self]
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => h1 (Subtype.ext h))
    have h2 : u ≠ 1 := by
      dsimp [u]; intro H
      have := (div_eq_iff (sub_ne_zero.mpr h1)).mp H
      exact two_ne_zero (show (2:K)=0 by linear_combination this)
    convert E.div_mem (E.add_mem hu E.one_mem) (E.sub_mem hu E.one_mem) using 1
    dsimp [u] at h2 ⊢
    field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr h2]; ring
  have hE : E = ⊤ := by
    apply top_unique; intro z _
    let w : K := ⟨conj (z:ℂ), hc _ z.property⟩
    have ha : z-w ∈ E := pure _ (by change conj ((z:ℂ)-conj (z:ℂ))=_; simp [w])
    have hb : j*(z+w) ∈ E := pure _ (by change conj (Complex.I * ((z:ℂ)+conj (z:ℂ)))=_; simp [j,w]; ring)
    have H := E.div_mem (E.sub_mem ha (E.mul_mem hj hb)) (show (2:K)∈E by norm_num)
    convert H using 1
    have hjs : j*j = -1 := Subtype.ext Complex.I_mul_I
    calc z = ((z - w) - (j*j) * (z+w))/2 := by rw [hjs]; ring
      _ = _ := by ring
  have hS : S = ⊤ := congrArg IntermediateField.toSubalgebra hE
  rw [← (unitsK K).closure_eq, ← Algebra.adjoin_eq_span]
  exact congrArg Subalgebra.toSubmodule hS

private def projPoly {L : Type*} [Field L] [Algebra ℚ L] (f : L →ₗ[ℚ] ℚ) (p : L[X]) : ℚ[X] :=
  ∑ i ∈ Finset.range (p.natDegree+1), C (f (p.coeff i)) * X^i

private theorem projPoly_eval {L : Type*} [Field L] [Algebra ℚ L]
    (f : L →ₗ[ℚ] ℚ) (p : L[X]) (x : ℚ) :
    (projPoly f p).eval x = f (p.eval (algebraMap ℚ L x)) := by
  rw [projPoly, eval_finsetSum, eval_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [eval_mul,eval_pow,eval_C,eval_X,←map_pow]
  rw [mul_comm (p.coeff i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem projPoly_coeff {L : Type*} [Field L] [Algebra ℚ L]
    (f : L →ₗ[ℚ] ℚ) (p : L[X]) {i : ℕ} (hi : i ≤ p.natDegree) :
    (projPoly f p).coeff i = f (p.coeff i) := by
  classical
  simp [projPoly, Nat.lt_succ_iff.mpr hi]

private theorem eval_mem_finite {L : Type*} [Field L] [Algebra ℚ L]
    (W : Submodule ℚ L) (p : L[X]) {i : ℕ} (hne : p.coeff i ∉ W) :
    {x : ℚ | p.eval (algebraMap ℚ L x) ∈ W}.Finite := by
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  have hi : i ≤ p.natDegree := le_of_not_gt fun h => hne <| (coeff_eq_zero_of_natDegree_lt h) ▸ W.zero_mem
  have hp : projPoly f p ≠ 0 := by
    intro h
    have := projPoly_coeff f p hi
    rw [h,coeff_zero] at this
    exact hf this.symm
  refine (finite_setOfPred_isRoot hp).subset ?_
  intro t ht
  change (projPoly f p).IsRoot t
  rw [IsRoot.def,projPoly_eval]
  simpa [hmap] using (Submodule.mem_map_of_mem ht : f _ ∈ W.map f)

private theorem conj_unit {z : ℂ} (h : ‖z‖=1) : conj z = z⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,h]; norm_num

/-- No finite union of proper rational subspaces covers the field's unit circle. -/
theorem exists_avoiding (hI : Complex.I ∈ K) (hc : ∀ x ∈ K, conj x ∈ K)
    (Ws : Finset (Submodule ℚ K)) (hw : ∀ W ∈ Ws, W ≠ ⊤) :
    ∃ u : K, ‖(u:ℂ)‖ = 1 ∧ ∀ W ∈ Ws, u ∉ W := by
  classical
  induction Ws using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert W Ws hn ih =>
    obtain ⟨r,hr,hrW⟩ := ih (fun V hV => hw V (Finset.mem_insert_of_mem hV))
    by_cases h : r ∈ W
    · obtain ⟨s,hs,hsW⟩ : ∃ s : K, ‖(s:ℂ)‖=1 ∧ s ∉ W := by
        by_contra! H
        have ht : span ℚ (unitsK K : Set K) ≤ W := span_le.mpr (fun z hz => H z hz)
        rw [span_units_eq_top K hI hc] at ht
        exact hw W (Finset.mem_insert_self _ _) (top_unique ht)
      have hr0 : r ≠ 0 := by intro H; subst r; norm_num at hr
      have hs0 : s ≠ 0 := by intro H; subst s; norm_num at hs
      have hrs : r + s ≠ 0 := by
        intro H
        have H' : s = -r := by linear_combination H
        exact hsW (H' ▸ W.neg_mem h)
      let a := (r+s)/r
      let b := (r+s)/s
      have hb : b ≠ 0 := div_ne_zero hrs hs0
      have hab : r*a = s*b := by dsimp [a,b]; field_simp
      have hbar : conj (a:ℂ) = (b:ℂ) := by
        change conj (((r:ℂ)+(s:ℂ))/(r:ℂ)) = ((r:ℂ)+(s:ℂ))/(s:ℂ)
        rw [map_div₀,map_add,conj_unit hr,conj_unit hs]
        have h1 : (r:ℂ) ≠ 0 := fun h => hr0 (Subtype.ext h)
        have h2 : (s:ℂ) ≠ 0 := fun h => hs0 (Subtype.ext h)
        field_simp; ring
      let d := minpoly ℚ (-b)
      have hi : IsIntegral ℚ (-b) := Algebra.IsIntegral.isIntegral _
      have hd : d.Monic := minpoly.monic hi
      have hroot : (d.map (algebraMap ℚ K)).IsRoot (-b) := by
        rw [IsRoot.def,eval_map_algebraMap]; exact minpoly.aeval ℚ _
      obtain ⟨q,hq'⟩ := dvd_iff_isRoot.mpr hroot
      have hq : d.map (algebraMap ℚ K) = (X + C b)*q := by simpa using hq'
      have hmon : q.Monic := (monic_X_add_C b).of_mul_monic_left (hq ▸ hd.map _)
      let p : K[X] := C r * ((X + C a)*q)
      have hlead : p.leadingCoeff = r := by
        dsimp [p]; rw [leadingCoeff_mul,leadingCoeff_C,((monic_X_add_C a).mul hmon).leadingCoeff, mul_one]
      have hval (t : ℚ) : (algebraMap ℚ K) (d.eval t) = ((t:K)+b)*q.eval (t:K) := by
        rw [← eval₂_at_apply, ← eval_map, hq]; simp
      have hrel (t : ℚ) :
          p.eval (t:K) * ((t:K)+b) = ((d.eval t : ℚ):K) * (r*((t:K)+a)) := by
        change _ = algebraMap ℚ K _ * _
        rw [hval]; simp [p]; ring
      have hd0 : d.eval 0 ≠ 0 := by
        rw [← coeff_zero_eq_eval_zero]; exact minpoly.coeff_zero_ne_zero hi (neg_ne_zero.mpr hb)
      have hp0 : p.coeff 0 = (d.eval 0) • s := by
        apply mul_right_cancel₀ hb
        simpa [coeff_zero_eq_eval_zero, hab, Algebra.smul_def, mul_assoc] using hrel 0
      have hbad : {t : ℚ | p.eval (t:K) ∈ W}.Finite := eval_mem_finite W p (i:=0) (by
        rw [hp0]; intro H; exact hsW ((W.smul_mem_iff hd0).mp H))
      have hbad' : (⋃ V∈Ws, {t : ℚ | p.eval (t:K) ∈ V}).Finite :=
        Ws.finite_toSet.biUnion fun V hV => eval_mem_finite V p (i:=p.natDegree) (by
          rw [← leadingCoeff,hlead]; exact hrW V hV)
      obtain ⟨t, ht⟩ := ((hbad.union hbad').union (finite_setOfPred_isRoot hd.ne_zero)).exists_notMem
      simp only [Set.mem_union,Set.mem_ofPred_eq,Set.mem_iUnion,not_or,not_exists,IsRoot.def] at ht
      have hv : ((d.eval t:ℚ):K) ≠ 0 := by exact_mod_cast ht.2
      have hb' : (t:K)+b ≠ 0 := by intro HH; exact hv ((hval t).trans (by rw [HH, zero_mul]))
      let u := r*((t:K)+a)/((t:K)+b)
      have hnorm : ‖(u:ℂ)‖=1 := by
        have he : conj ((t:ℂ)+(a:ℂ)) = (t:ℂ)+(b:ℂ) := by simp [hbar]
        have he' := congrArg norm he
        rw [Complex.norm_conj] at he'
        have he0 : (t:ℂ)+(b:ℂ) ≠ 0 := fun hh => hb' (Subtype.ext hh)
        change ‖(r:ℂ)*((t:ℂ)+(a:ℂ))/((t:ℂ)+(b:ℂ))‖ = 1
        rw [norm_div, norm_mul, hr, one_mul, he', div_self (norm_ne_zero_iff.mpr he0)]
      have hu : p.eval (t:K) = (d.eval t) • u := by
        dsimp [u]; rw [Algebra.smul_def,←mul_div_assoc,eq_div_iff hb']; exact hrel t
      refine ⟨u, hnorm, ?_⟩
      intro V hV hmem
      have H : p.eval (t:K) ∈ V := hu ▸ V.smul_mem _ hmem
      rcases Finset.mem_insert.mp hV with rfl|hV
      · exact ht.1.1 H
      · exact ht.1.2 V hV H
    · exact ⟨r,hr, fun V hV => (Finset.mem_insert.mp hV).elim (fun he => he ▸ h) (hrW V)⟩

open scoped Classical
/-- In an arbitrarily large finite sample, any proper rational subspace can contain at most
its dimension in sample points (counting indices, not just distinct values). -/
public theorem exists_generalPosition_nat (hI : Complex.I ∈ K)
    (hc : ∀ x ∈ K, conj x ∈ K) (n : ℕ) :
    ∃ u : ℕ → K, (∀ j, ‖(u j : ℂ)‖ = 1) ∧
      ∀ W : Submodule ℚ K, W ≠ ⊤ →
        ((Finset.range n).filter fun j => u j ∈ W).card ≤ Module.finrank ℚ W := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,hg⟩ := ih
    let S := Finset.range n
    let V (s : Finset ℕ) := span ℚ (u '' (s : Set ℕ))
    let Ws := ((S.powerset.image V).filter (· ≠ ⊤))
    obtain ⟨z,hz,hzW⟩ := exists_avoiding K hI hc Ws (fun W hW => (Finset.mem_filter.mp hW).2)
    let v := Function.update u n z
    refine ⟨v,fun j => ?_,fun W hW => ?_⟩
    · by_cases h : j=n <;> simp [v,h,hz,hu]
    · let s := S.filter (fun j => u j ∈ W)
      have hs : s ⊆ S := Finset.filter_subset _ _
      have hVW : V s ≤ W := span_le.mpr (by
        rintro _ ⟨j,hj,rfl⟩; exact (Finset.mem_filter.mp hj).2)
      have hVne : V s ≠ ⊤ := fun h => hW (top_unique (h ▸ hVW))
      have hs' : S.filter (fun j => u j ∈ V s) = s := by
        ext j
        simp only [Finset.mem_filter,s]
        refine ⟨fun ⟨hj,H⟩ => ⟨hj,hVW H⟩,fun ⟨hj,H⟩ => ⟨hj,?_⟩⟩
        exact subset_span (Set.mem_image_of_mem u (show j∈(s:Set ℕ) from Finset.mem_filter.mpr ⟨hj,H⟩))
      have hcard : s.card ≤ Module.finrank ℚ (V s) := calc
        s.card = (S.filter fun j => u j ∈ V s).card := congrArg Finset.card hs'.symm
        _ ≤ _ := hg (V s) hVne
      have hdiff (j : ℕ) (hj : j ∈ S) : v j = u j := by
        have := Finset.mem_range.mp hj
        exact Function.update_of_ne (Nat.ne_of_lt this) _ _
      have hv' : S.filter (fun j => v j ∈ W) = s := by
        ext j; simp only [Finset.mem_filter,s]; exact and_congr_right (fun hj => by rw [hdiff j hj])
      have hnew : v n = z := Function.update_self ..
      rw [Finset.range_add_one,Finset.filter_insert]
      change (if v n ∈ W then insert n (S.filter _) else S.filter _).card ≤ _
      rw [hv',hnew]
      by_cases hzmem : z ∈ W
      · rw [if_pos hzmem, Finset.card_insert_of_notMem (fun hh => Finset.notMem_range_self (hs hh))]
        have hznot : z ∉ V s := hzW (V s) (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨s,Finset.mem_powerset.mpr hs,rfl⟩,hVne⟩)
        have hlt : V s < W := lt_of_le_of_ne hVW fun Heq => hznot (Heq ▸ hzmem)
        exact Nat.succ_le_of_lt (hcard.trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))
      · rw [if_neg hzmem]; exact hcard.trans (Submodule.finrank_mono hVW)

/-- Every subfamily of at least `[K:ℚ]` distinct indices spans, also after multiplication by any
fixed nonzero element `v`. -/
theorem exists_generalPosition (hI : Complex.I ∈ K) (hc : ∀ x ∈ K, conj x ∈ K) (n : ℕ) :
    ∃ u : Fin n → K, (∀ j, ‖(u j:ℂ)‖ = 1) ∧
      ∀ (s : Finset (Fin n)), Module.finrank ℚ K ≤ s.card → ∀ v : K, v ≠ 0 →
        span ℚ ((fun i => u i * v) '' (s : Set (Fin n))) = ⊤ := by
  classical
  obtain ⟨g,hg,hr⟩ := exists_generalPosition_nat K hI hc n
  let u (j : Fin n) := g (j:ℕ)
  refine ⟨u,fun j => hg j.val,?_⟩
  intro s hs v hv
  let W := span ℚ (u '' (s:Set (Fin n)))
  have htop : W = ⊤ := by
    by_contra hne
    have hcard := Finset.card_le_card_of_injOn (fun j : Fin n => j.val) (s:=s)
      (t:=((Finset.range n).filter fun j => g j ∈ W))
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,subset_span (Set.mem_image_of_mem u hj)⟩)
      Fin.val_injective.injOn
    exact (Submodule.finrank_lt hne).not_ge (hs.trans (hcard.trans (hr _ hne)))
  let f := LinearMap.mulRight ℚ v
  calc
    _ = span ℚ (f '' (u '' (s:Set (Fin n)))) := by rw [Set.image_image]; rfl
    _ = W.map f := (Submodule.map_span f _).symm
    _ = ⊤ := by
      rw [htop,Submodule.map_top,LinearMap.range_eq_top]
      exact fun x => ⟨x/v,div_mul_cancel₀ x hv⟩
end HN.Direction
#print axioms HN.Direction.exists_generalPosition
