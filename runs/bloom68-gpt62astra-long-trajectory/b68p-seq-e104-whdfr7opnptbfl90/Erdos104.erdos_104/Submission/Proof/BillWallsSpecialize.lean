import Submission.Proof.BillWallsField

/-! # Specialization on a finite jet list at a regular-subring reading
A composite physical mark need not be a single complex place. Nor need
its domain contain the coefficients of either wall. Instead of reducing
coefficients, specialize a full evaluation minor **if there is no physical
wall**. This transfers all the specified zeros simultaneously. -/
namespace BillWalls
noncomputable section
open MixedMinor MinorExtract MvPolynomial Finset Audit104.SpanWall Audit104.PoleLayer Audit104.FollowLocal
open scoped Classical ComplexConjugate
variable {F K I E : Type*} [Field F] [Field K]

private theorem zero_of_columns {d : ℕ} (x : I → Pt F) (indep : LinearIndependent F (monomialColumn x (d := d)))
    {p : Plane F} (dp : p.totalDegree ≤ d) (hz : ∀ i, atPt (x i) p = 0) : p = 0 := by
  let lift (m : p.support) : Mono d := ⟨m.val,(le_totalDegree m.prop).trans dp⟩
  have hi := indep.comp lift (fun i j he ↦ Subtype.ext (congrArg (fun x : Mono d ↦ x.val) he))
  let c (m : p.support) := coeff m.val p
  have hc : ∑ m : p.support, c m • monomialColumn x (lift m) = 0 := by
    funext i; have he := congrArg (atPt (x i)) p.as_sum
    rw [hz,map_sum,← Finset.sum_attach,← Finset.univ_eq_attach] at he
    simpa only [c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,monomialColumn,lift,atPt,
      eval_monomial,one_mul,Pi.zero_apply] using he.symm
  have all := Fintype.linearIndependent_iff.mp hi c hc
  ext m; by_cases hm : m ∈ p.support
  · exact (all ⟨m,hm⟩).trans (coeff_zero _).symm
  · simpa using notMem_support_iff.mp hm

private theorem map_matrix {A : Type*} [CommRing A] (φ : A →+* K) {d : ℕ} (x y : Index d → A) :
    φ.mapMatrix (evaluation (fun i ↦ (x i,y i))) = evaluation (fun i ↦ (φ (x i),φ (y i))) := by
  ext i j; change φ (_^_ * _^_) = _^_ * _^_; simp only [map_mul,map_pow]

/-- Only the input jets have to belong to the one reading. The degree is
not multiplied by the number of zeros, the extension degree, or the number
of places in the composite specialization. -/
theorem regular_wall (R : Subring F) (ev : R →+* K) (up : I → Pt F) (lo : I → Pt K) (S : Finset I)
    (matched : ∀ i ∈ S, ∃ x y : R, ((x:F),(y:F)) = up i ∧ (ev x,ev y) = lo i)
    {p : Plane F} (ne : p ≠ 0) (zero : ∀ i ∈ S, atPt (up i) p = 0) :
    ∃ q : Plane K, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧ ∀ i ∈ S, atPt (lo i) q = 0 := by
  by_contra no
  obtain ⟨r,hr,_,nd⟩ := basis_rows lo S p.totalDegree (fun q dq zq ↦ by
    by_contra hq; exact no ⟨q,hq,dq,zq⟩)
  choose x y hx hy using fun j ↦ matched (r j) (hr j)
  let M := evaluation (fun j ↦ (x j,y j))
  have read : ev.mapMatrix M = evaluation (lo ∘ r) := (map_matrix ev x y).trans (congrArg evaluation (funext hy))
  have inject : R.subtype.mapMatrix M = evaluation (up ∘ r) :=
    (map_matrix R.subtype x y).trans (congrArg evaluation (funext hx))
  rw [← read,← RingHom.map_det] at nd
  have lift : (evaluation (up ∘ r)).det ≠ 0 := by
    rw [← inject,← RingHom.map_det]; intro h; have h0 : M.det = 0 := Subtype.ext h; exact nd (by rw [h0,map_zero])
  exact ne (zero_of_columns (up ∘ r) (full_columns lift) le_rfl (fun i ↦ zero _ (hr i)))

/-- No new subset selection in this step. -/
theorem Carries.regular {T : Table I E} {S : Finset E} {d : ℕ} {u w : I → F} (h : Carries T S d u w)
    (R : Subring F) (ev : R →+* K) (z v : I → K)
    (matched : ∀ i ∈ T.ends, ∃ x y : R, ((x:F),(y:F)) = (u i,w i) ∧ (ev x,ev y) = (z i,v i)) : Carries T S d z v := by
  obtain ⟨p,q,hp,hq,dp,dq,on⟩ := h
  obtain ⟨p',hp',dp',onp⟩ := regular_wall R ev (fun i ↦ (u i,w i)) (fun i ↦ (z i,v i)) (S.image T.q)
    (fun i hi ↦ by obtain ⟨e,_,rfl⟩ := mem_image.mp hi; exact matched _ (T.q_end e)) hp
    (fun i hi ↦ by obtain ⟨e,he,rfl⟩ := mem_image.mp hi; exact (on _ he).1)
  obtain ⟨q',hq',dq',onq⟩ := regular_wall R ev (fun i ↦ (u i,w i)) (fun i ↦ (z i,v i)) (S.image T.r)
    (fun i hi ↦ by obtain ⟨e,_,rfl⟩ := mem_image.mp hi; exact matched _ (T.r_end e)) hq
    (fun i hi ↦ by obtain ⟨e,he,rfl⟩ := mem_image.mp hi; exact (on _ he).2)
  exact ⟨p',q',hp',hq',dp'.trans dp,dq'.trans dq,fun e he ↦
    ⟨onp _ (mem_image_of_mem _ he),onq _ (mem_image_of_mem _ he)⟩⟩

/-- Undo an orientation by mapping coefficients, **only over the ordinary
complex numbers**. No conjugation endomorphism of the slice is used. -/
theorem Carries.map {T : Table I E} {S : Finset E} {d : ℕ} {z v : I → F} (h : Carries T S d z v)
    (φ : F →+* K) : Carries T S d (φ ∘ z) (φ ∘ v) := by
  obtain ⟨p,q,hp,hq,dp,dq,on⟩ := h
  have one (p : PlanePoly F) {x y : F} (hz : atPoint p x y = 0) : atPoint (p.map φ) (φ x) (φ y) = 0 := by
    have eq : φ ∘ ![x,y] = ![φ x,φ y] := by funext a; fin_cases a <;> rfl
    simpa only [atPoint,map_eval,eq,map_zero] using congrArg φ hz
  exact ⟨p.map φ,q.map φ,by simpa only [map_zero] using (MvPolynomial.map_injective φ φ.injective).ne hp,
    by simpa only [map_zero] using (MvPolynomial.map_injective φ φ.injective).ne hq,
    (Finset.sup_mono (support_map_subset ..)).trans dp,(Finset.sup_mono (support_map_subset ..)).trans dq,
    fun e he ↦ ⟨one _ (on e he).1,one _ (on e he).2⟩⟩

end
end BillWalls
