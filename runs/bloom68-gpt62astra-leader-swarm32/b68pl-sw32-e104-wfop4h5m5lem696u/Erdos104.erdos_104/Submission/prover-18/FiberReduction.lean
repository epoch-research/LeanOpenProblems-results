import Submission.FiberIsolation

/-! # Bounded generic-generator reduction at one polynomial fiber

Over an infinite ground field, scalar linear combinations of the given equations can be
chosen to retain a chosen isolated point. A nonsingular auxiliary system gives a height
bound in the quotient by the rows one wants to keep; it does not posit that the entire
original system is reduced or has full Jacobian at the point.
-/

namespace Erdos104.FiberReduction
open Finset MvPolynomial

variable {F A : Type*} [Field F] [Infinite F] [CommRing A] [Algebra F A] [IsNoetherianRing A]

omit [IsNoetherianRing A] in
private theorem avoid (W : Submodule F A) (P : Set (Ideal A)) (hP : P.Finite)
    (hp : ∀ p ∈ P, ¬ W ≤ p.restrictScalars F) : ∃ x ∈ W, ∀ p ∈ P, x ∉ p := by
  classical
  let _ : Finite P := hP.to_subtype
  let U (p : P) := Submodule.comap W.subtype (p.1.restrictScalars F)
  have hU (p : P) : U p ≠ ⊤ := by
    intro h
    apply hp p p.2
    intro a ha
    have : (⟨a,ha⟩ : W) ∈ U p := h ▸ Submodule.mem_top
    exact this
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U hU
  exact ⟨x, x.2, fun p hp ↦ hx ⟨p,hp⟩⟩

/-- Compress a linear system at a chosen prime into `B` equations without changing its
minimality, provided the prime has height at most `B`. The linear combinations are over `F`,
which need not be algebraically closed and can be much smaller than the coefficient ring `A`. -/
theorem reduce_at_prime (W : Submodule F A) (q : Ideal A) (B : ℕ) (hq : q.height ≤ B)
    (hmin : (Ideal.span (W : Set A)).IsMinimalPrime q) :
    ∃ b : Fin B → A, (∀ j, b j ∈ W) ∧ (Ideal.span (Set.range b)).IsMinimalPrime q := by
  classical
  have := hmin.isPrime
  have step (m : ℕ) : ∃ b : Fin m → A, (∀ j, b j ∈ W) ∧
      ∀ p : Ideal A, p.IsPrime → p < q → Ideal.span (Set.range b) ≤ p → (m : ℕ∞) ≤ p.height := by
    induction m with
    | zero => exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp⟩
    | succ m ih =>
      obtain ⟨b, hb, hprev⟩ := ih
      let J := Ideal.span (Set.range b)
      let P := {p : Ideal A | J.IsMinimalPrime p ∧ p < q}
      have hp : P.Finite := J.finite_minimalPrimes_of_isNoetherianRing.subset fun _ h ↦ h.1
      obtain ⟨f,hf,ha⟩ := avoid W P hp (by
        intro p ⟨hJ,hlt⟩ hW
        apply hlt.not_ge
        exact hmin.2 ⟨hJ.isPrime, Ideal.span_le.mpr hW⟩ hlt.le)
      refine ⟨Fin.cons f b, Fin.forall_fin_succ.mpr ⟨hf,hb⟩, ?_⟩
      intro p hpq hpQ hspan
      have := hpq
      rw [Fin.range_cons, ← Set.singleton_union, Ideal.span_union, sup_le_iff] at hspan
      obtain ⟨v,hv,hvp⟩ := Ideal.exists_minimalPrimes_le hspan.2
      have := hv.isPrime
      have hvQ := lt_of_le_of_lt hvp hpQ
      have hvp' : v < p := lt_of_le_of_ne hvp (by
        rintro rfl
        apply ha v ⟨hv,hvQ⟩
        exact hspan.1 (Ideal.subset_span (Set.mem_singleton f)))
      calc
        ↑(m+1) = (m : ℕ∞) + 1 := by simp
        _ ≤ v.height + 1 := add_le_add (hprev v hv.isPrime hvQ hv.le) le_rfl
        _ ≤ p.height := Ideal.height_add_one_le_of_lt_of_isPrime hvp'
  obtain ⟨b, hb, hl⟩ := step B
  refine ⟨b,hb,⟨⟨hmin.isPrime, Ideal.span_le.mpr ?_⟩, ?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact hmin.le (Ideal.subset_span (hb i))
  · intro p hp hpq
    have := hp.1
    by_contra hn
    have hlt : p < q := lt_of_le_not_ge hpq hn
    have hk : (B : ℕ∞) + 1 ≤ B := (add_le_add (hl p hp.1 hlt hp.2) (le_rfl (a := (1 : ℕ∞)))).trans
      ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hq)
    have hbad : B + 1 ≤ B := by exact_mod_cast hk
    omega

private theorem min_mod {T : Type*} [CommRing T] (I J q : Ideal T) (hi : I ≤ q)
    (h : J.IsMinimalPrime q) :
    (J.map (Ideal.Quotient.mk I)).IsMinimalPrime (q.map (Ideal.Quotient.mk I)) := by
  let f := Ideal.Quotient.mk I
  have := h.isPrime
  refine ⟨⟨Ideal.map_isPrime_of_surjective (Ideal.Quotient.mk_surjective (I := I)) (by rwa [Ideal.mk_ker]),
    Ideal.map_mono h.le⟩, ?_⟩
  intro p hp hpq
  have := hp.1
  apply Ideal.map_le_iff_le_comap.mpr
  apply h.2 ⟨Ideal.IsPrime.comap f, Ideal.map_le_iff_le_comap.mp hp.2⟩
  have := Ideal.comap_mono (f := f) hpq
  rwa [show f = Ideal.Quotient.mk I from rfl, Ideal.comap_map_quotientMk, sup_eq_right.mpr hi] at this

/-- Keep the ideal `I` of the sparse rows unchanged. A nonsingular auxiliary completion, or
any other minimal-prime witness with `B` additional generators, suffices for the rank-defect
budget. The `B` output equations are actual scalar combinations in the prescribed space `W`. -/
theorem reduce_mod (W : Submodule F A) (I q : Ideal A) (B : ℕ) (a : Fin B → A)
    (hw : (I ⊔ Ideal.span (W : Set A)).IsMinimalPrime q)
    (ha : (I ⊔ Ideal.span (Set.range a)).IsMinimalPrime q) :
    ∃ b : Fin B → A, (∀ j, b j ∈ W) ∧ (I ⊔ Ideal.span (Set.range b)).IsMinimalPrime q := by
  classical
  let f := Ideal.Quotient.mk I
  let W' := W.map (Ideal.Quotient.mkₐ F I).toLinearMap
  have hi : I ≤ q := le_sup_left.trans ha.le
  have hs := min_mod I _ q hi ha
  have ht := min_mod I _ q hi hw
  simp only [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span] at hs ht
  have hht : (q.map f).height ≤ B := by
    apply (Ideal.height_le_card_of_mem_minimalPrimes_span ((Set.finite_range a).image f) hs).trans
    rw [← Set.range_comp, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
    exact_mod_cast (Finset.card_image_le.trans_eq (card_univ.trans (Fintype.card_fin B)))
  have hW' : (Ideal.span (W' : Set (A ⧸ I))).IsMinimalPrime (q.map f) := by
    rw [show (W' : Set (A ⧸ I)) = f '' (W : Set A) from rfl]
    exact ht
  obtain ⟨z,hz,hm⟩ := reduce_at_prime W' _ _ hht hW'
  choose b hb he using hz
  have hh : f ∘ b = z := funext he
  refine ⟨b,hb,?_⟩
  rw [← hh, Set.range_comp] at hm
  change q.map f ∈ (Ideal.span (f '' Set.range b)).minimalPrimes at hm
  rw [← Ideal.map_span] at hm
  have hh := Ideal.minimalPrimes_comap_of_surjective (Ideal.Quotient.mk_surjective (I := I)) hm
  change q ∈ (I ⊔ Ideal.span (Set.range b)).minimalPrimes
  simpa only [f, Ideal.comap_map_quotientMk, sup_eq_right.mpr hi] using hh

variable {s L : Type*} [Fintype s] [DecidableEq s] [Field L]

/-- Full-rank Jacobian is an isolation certificate even without any information about the
other components of the zero set. Used after adding `B` artificial coordinate rows. -/
theorem minimalPrime_of_jacobian (P : s → MvPolynomial s L) (y : s → L)
    (hzero : ∀ i, eval y (P i) = 0) (hreg : (FiberSeparator.jacobian P y).det ≠ 0) :
    (Ideal.span (Set.range P)).IsMinimalPrime (RingHom.ker (eval y)) := by
  classical
  refine ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.mpr (Set.range_subset_iff.mpr hzero)⟩, ?_⟩
  intro q hq hqp
  have := hq.1
  let f := Ideal.Quotient.mk q
  let v : s → MvPolynomial s L ⧸ q := fun j ↦ f (X j - C (y j))
  choose D hD _ hJ using fun i ↦ FiberSeparator.exists_divided_row (P i) y
  let H : Matrix s s (MvPolynomial s L) := D
  have hd : eval y H.det ≠ 0 := by
    rw [RingHom.map_det]
    convert hreg using 1
    congr 2
    ext i j
    exact hJ i j
  have hmul : (f.mapMatrix H).mulVec v = 0 := by
    funext i
    have hi : P i ∈ q := hq.2 (Ideal.subset_span (Set.mem_range_self i))
    have h := congrArg f (hD i)
    change ∑ j, f (D i j) * f (X j - C (y j)) = 0
    simpa only [hzero, map_zero, sub_zero, map_mul, map_sum,
      show f (P i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hi] using h.symm
  have hv : v = 0 := by
    by_contra hn
    have hz := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hn, hmul⟩
    rw [← RingHom.map_det] at hz
    exact hd (hqp (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  intro p hp
  obtain ⟨B,hB,_⟩ := FiberSeparator.exists_divided_row p y
  rw [RingHom.mem_ker.mp hp, map_zero, sub_zero] at hB
  rw [hB]
  exact q.sum_mem (fun j _ ↦ q.mul_mem_left _ (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hv j)))

section Partial
variable {u v E : Type*} [Fintype u] [Fintype v] [Fintype E] [DecidableEq u]
    [Algebra F L]

/-- Coefficient-field matrix for a prescribed `u`-by-`u` minor in the sparse equations. -/
noncomputable def pivot (P : u → MvPolynomial (u ⊕ v) F) (y : u ⊕ v → L) : Matrix u u L :=
  fun i j ↦ eval₂ (algebraMap F L) y (pderiv (.inl j) (P i))

/-- Compress the supplementary rows without losing any of the given independent sparse rows.
The added `#v` rows use *constant `F`-linear combinations of the original equations*. -/
theorem partial_system (P : u → MvPolynomial (u ⊕ v) F) (Q : E → MvPolynomial (u ⊕ v) F)
    (y : u ⊕ v → L) (hz : ∀ i, eval₂ (algebraMap F L) y (P i) = 0)
    (hr : (pivot P y).det ≠ 0)
    (hmin : (Ideal.span (Set.range (MvPolynomial.map (algebraMap F L) ∘ Q))).IsMinimalPrime
      (RingHom.ker (eval y))) :
    ∃ c : v → E → F,
      (Ideal.span (Set.range (MvPolynomial.map (algebraMap F L) ∘
        Sum.elim P (fun j ↦ ∑ e, C (c j e) * Q e)))).IsMinimalPrime (RingHom.ker (eval y)) := by
  classical
  let A := MvPolynomial (u ⊕ v) L
  let f := MvPolynomial.map (σ := u ⊕ v) (algebraMap F L)
  let V : v → A := fun j ↦ X (.inr j) - C (y (.inr j))
  let H : (u ⊕ v) → A := Sum.elim (f ∘ P) V
  let B : Matrix u v L := fun i j ↦ eval y (pderiv (.inr j) (f (P i)))
  have hJ : FiberSeparator.jacobian H y = Matrix.fromBlocks (pivot P y) B 0 1 := by
    ext (i|i) (j|j)
    · change eval y (pderiv (.inl j) (f (P i))) = _
      rw [show f = MvPolynomial.map (σ := u ⊕ v) (algebraMap F L) from rfl, pderiv_map]
      exact (eval₂_eq_eval_map ..).symm
    · rfl
    · simp [H, V, FiberSeparator.jacobian, Matrix.fromBlocks]
    · by_cases hh : i = j
      · subst j
        simp [H, V, FiberSeparator.jacobian, Matrix.fromBlocks]
      · simp [H, V, FiberSeparator.jacobian, Matrix.fromBlocks, hh]
  have hh := minimalPrime_of_jacobian H y (by
    rintro (i|j)
    · exact (eval₂_eq_eval_map ..).symm.trans (hz i)
    · simp [H,V]) (by rw [hJ, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]; exact hr)
  let W := Submodule.span F (Set.range (f ∘ Q))
  let I := Ideal.span (Set.range (f ∘ P))
  have hI : I ≤ RingHom.ker (eval y) := Ideal.span_le.mpr (Set.range_subset_iff.mpr
    fun i ↦ (eval₂_eq_eval_map ..).symm.trans (hz i))
  have hw : (I ⊔ Ideal.span (W : Set A)).IsMinimalPrime (RingHom.ker (eval y)) := by
    rw [show Ideal.span (W : Set A) = Ideal.span (Set.range (f ∘ Q)) from
      Submodule.span_span_of_tower F A _]
    exact ⟨⟨hmin.isPrime, sup_le hI hmin.le⟩, fun _ h hp ↦ hmin.2 ⟨h.1,le_sup_right.trans h.2⟩ hp⟩
  let e := Fintype.equivFin v
  have ha : (I ⊔ Ideal.span (Set.range (V ∘ e.symm))).IsMinimalPrime (RingHom.ker (eval y)) := by
    simpa only [H, Set.Sum.elim_range, Ideal.span_union, EquivLike.range_comp, I] using hh
  obtain ⟨b,hb,hm⟩ := reduce_mod W I _ _ _ hw ha
  choose c hc using fun j ↦ (Submodule.mem_span_range_iff_exists_fun F).mp (hb (e j))
  refine ⟨c, ?_⟩
  have hid : f ∘ Sum.elim P (fun j ↦ ∑ d, C (c j d) * Q d) =
      Sum.elim (f ∘ P) (b ∘ e) := by
    funext i
    rcases i with i | j
    · rfl
    · change f (∑ d, C (c j d) * Q d) = b (e j)
      rw [← hc j, map_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply F L (MvPolynomial (u ⊕ v) L)]
      simp only [f, map_C, Function.comp_apply, algebraMap_eq]
  change (Ideal.span (Set.range (f ∘ Sum.elim P _))).IsMinimalPrime _
  simpa only [hid, Set.Sum.elim_range, Ideal.span_union, EquivLike.range_comp] using hm

/-- Exact input to a local socle separator at a not-necessarily-simple isolated point. -/
theorem local_certificates (P : u → MvPolynomial (u ⊕ v) F) (Q : E → MvPolynomial (u ⊕ v) F)
    (y : u ⊕ v → L) (hz : ∀ i, eval₂ (algebraMap F L) y (P i) = 0)
    (hr : (pivot P y).det ≠ 0)
    (hmin : (Ideal.span (Set.range (MvPolynomial.map (algebraMap F L) ∘ Q))).IsMinimalPrime
      (RingHom.ker (eval y))) :
    ∃ c : v → E → F, ∃ N : ℕ, 0 < N ∧ ∀ j, ∃ d : MvPolynomial (u ⊕ v) L, eval y d ≠ 0 ∧
      d * (X j - C (y j))^N ∈ Ideal.span (Set.range (MvPolynomial.map (algebraMap F L) ∘
        Sum.elim P (fun j ↦ ∑ e, C (c j e) * Q e))) := by
  obtain ⟨c, hc⟩ := partial_system P Q y hz hr hmin
  exact ⟨c, FiberIsolation.uniform_local_power _ _ hc⟩

omit [Infinite F] [Fintype u] [Fintype v] [DecidableEq u] in
/-- Every supplementary equation lies in the coordinatewise maximum degree box of the originals. -/
theorem supplementary_degree (Q : E → MvPolynomial (u ⊕ v) F) (w : E → F) (l : u ⊕ v) :
    degreeOf l (∑ e, C (w e) * Q e) ≤ univ.sup (fun e ↦ degreeOf l (Q e)) :=
  (degreeOf_sum_le ..).trans <| Finset.sup_mono_fun fun _ _ ↦ degreeOf_C_mul_le ..

end Partial
end Erdos104.FiberReduction
