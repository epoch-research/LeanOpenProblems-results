import Submission.CarrierDegree

/-! # Spreading mark-filter certificates from a subfield of scalar germs -/
namespace Erdos104.PolynomialSpread
open Filter MvPolynomial
open scoped Polynomial.Bivariate

section Present
variable {I S L : Type*} [Field S] [Field L] {K : I → Type*} [(i:I) → Field (K i)]
  (U : Ultrafilter I) (f : S →+* Germ (U:Filter I) L) (e : ∀ i,K i →+* L)

/-- The unary coefficient field may be any isomorphic embedded field model.
Membership in it is tested on representatives in the ambient field. -/
theorem rows_of_range
    (h : ∀ g : I → L, (Germ.ofFun g ∈ f.fieldRange ↔ ∀ᶠ i in U, g i ∈ (e i).fieldRange)) :
    ∃ M : Rows U K S, ∀ a, f (M.mk' a) = Germ.ofFun (fun i => e i (a i)) := by
  classical
  let u : (∀ i,K i) →+* Germ (U:Filter I) L := (Germ.coeRingHom _).comp
    (RingHom.pi (fun i => (e i).comp (Pi.evalRingHom K i)))
  have hu (a : ∀ i,K i) : u a ∈ f.fieldRange := (h _).mpr (.of_forall (fun i => ⟨_,rfl⟩))
  let m : (∀ i,K i) →+* S := (f.rangeRestrictFieldEquiv.symm.toRingHom).comp (u.codRestrict f.fieldRange hu)
  have hm (a : ∀ i,K i) : f (m a) = Germ.ofFun (fun i => e i (a i)) :=
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  refine ⟨⟨m,?_,?_⟩,hm⟩
  · intro y
    obtain ⟨g,hg⟩ : ∃ g : I → L, Germ.ofFun g = f y := Germ.inductionOn (f y) (fun g => ⟨g,rfl⟩)
    have hy := (h g).mp (hg ▸ (show f y ∈ f.fieldRange from ⟨y,rfl⟩))
    let a (i:I) := if hi : ∃ z, e i z = g i then hi.choose else 0
    refine ⟨a, f.injective ?_⟩
    rw [hm,← hg]; apply Germ.coe_eq.mpr
    filter_upwards [hy] with i hi
    have hi' := RingHom.mem_fieldRange.mp hi
    dsimp [a]; simpa only [dif_pos hi'] using hi'.choose_spec
  · intro a b
    rw [← f.injective.eq_iff,hm,hm,Germ.coe_eq]
    exact eventually_congr <| .of_forall (fun i => (e i).injective.eq_iff)

/-- Substitute arbitrary pairs in the larger unary or marked field. Supports
of the descended polynomials live *in the smaller unary fields*, with the
same degree bound for every original row. -/
theorem ambient_carrier
    (h : ∀ g : I → L, (Germ.ofFun g ∈ f.fieldRange ↔ ∀ᶠ i in U, g i ∈ (e i).fieldRange))
    (p : S[X][Y]) (hp : Irreducible p) :
    ∃ (D : ℕ) (Q : ∀ i,MvPolynomial (Fin 2) (K i)),
      (∀ i, Irreducible (Q i) ∧ (Q i).totalDegree ≤ D ∧ (Q i).degreeOf 1 ≤ p.natDegree) ∧
      ∀ {J : Type*} (V : Ultrafilter J) (r : J → I) (hr : Tendsto r V U) (x y : J → L),
        Polynomial.eval₂ (Polynomial.eval₂RingHom ((pull r hr (RingHom.id L)).comp f) (Germ.ofFun x))
          (Germ.ofFun y) p = 0 ↔ ∀ᶠ j in V, eval₂ (e (r j)) ![x j,y j] (Q (r j)) = 0 := by
  classical
  obtain ⟨M,hM⟩ := rows_of_range U f e h
  let P := Polynomial.Bivariate.equivMvPolynomial _ p
  obtain ⟨Q,hQ,hrep⟩ := M.roster_degree p hp
  refine ⟨_,Q,hQ,?_⟩
  intro J V r hr x y
  let N := Rows.germ V L
  let ψ := (pull r hr (RingHom.id L)).comp f
  have hC (a : ∀ i, K i) : N.mk' (fun j => e (r j) (a (r j))) = ψ (M.mk' a) := by
    change _ = pull r hr (RingHom.id L) (f (M.mk' a)); rw [hM a]; rfl
  have hh := M.evaluate_zero_iff N r (fun j => e (r j)) ψ hC P (fun j => ![x j,y j])
  have hvec : (fun s => N.mk' (fun j => ![x j,y j] s)) = ![Germ.ofFun x,Germ.ofFun y] := by
    funext s; fin_cases s <;> rfl
  rw [hvec,show P = Polynomial.Bivariate.equivMvPolynomial _ p from rfl,eval₂_equivMvPolynomial] at hh
  apply hh.trans
  apply Filter.eventually_congr
  filter_upwards [hr.eventually hrep] with j hj
  rw [hj]

end Present

end Erdos104.PolynomialSpread
