import Submission.UnaryTrisecant

/-! A bounded bivariate carrier yields a rank-one split quartic lift; its first two
transcendental coordinates rule out any affine line over the parameter field. -/

noncomputable section
namespace Erdos104.QuarticCarrier
open Polynomial Matrix IntermediateField CurveTrisecant
open scoped Matrix

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- The spatial quartic map in split coordinates, algebraic over the original base. -/
def lift {F : Type*} [CommRing F] (z w : F) : Fin 3 → F := ![z^2,w^2,z^2*w^2-2*z*w]

theorem surface {F : Type*} [CommRing F] (z w : F) :
    let p := lift z w; (p 0*p 1-p 2)^2 = 4*p 0*p 1 := by
  dsimp [lift]; ring

/-- The coefficient rectangle has uniformly bounded side length; the coefficients themselves
may be arbitrary. First index is the power of `w`, second the power of `z`. -/
def evalTable {F : Type*} [CommSemiring F] {m : ℕ} (d : Fin m → Fin m → F) (z w : F) : F :=
  ∑ j, (∑ i, d j i * z^(i:ℕ))*w^(j:ℕ)

private lemma alg_of_table {m : ℕ} (d : Fin m → Fin m → k) (hd : ∃ j i, d j i ≠ 0)
    {z w : E} (hz : Transcendental k z)
    (h : evalTable (fun j i ↦ algebraMap k E (d j i)) z w = 0) : IsAlgebraic k⟮z⟯ w := by
  classical
  let z' := AdjoinSimple.gen k z
  let A (j : Fin m) := ofFn m (d j)
  let b (j : Fin m) := aeval z' (A j)
  refine ⟨ofFn m b, ?_, ?_⟩
  · intro hb
    obtain ⟨j,i,hi⟩ := hd
    have hb' : b=0 := injective_ofFn m (hb.trans (ofFn_zero (R:=k⟮z⟯) m).symm)
    have tr : Transcendental k z' := fun h ↦ hz (h.algHom k⟮z⟯.val)
    have h0 : A j = 0 := (transcendental_iff.mp tr) (A j) (congrFun hb' j)
    have hc := congrArg (fun p : k[X] ↦ p.coeff i) h0
    simp [A,i.isLt,hi] at hc
  · rw [ofFn_eq_sum_monomial, map_sum]
    simpa [b,A,ofFn_eq_sum_monomial,aeval_monomial,z',evalTable,IntermediateField.AdjoinSimple.gen,Finset.sum_mul] using h

private lemma alg_param (z : E) : IsAlgebraic k⟮z⟯ z :=
  isAlgebraic_algebraMap (A:=E) (AdjoinSimple.gen k z)

/-- A single nonzero bounded-degree bivariate carrier equation supplies all algebraicity
hypotheses needed for the lift as a point over the unary parameter `z`. -/
theorem alg_lift {m : ℕ} (d : Fin m → Fin m → k) (hd : ∃ j i, d j i ≠ 0)
    {z w : E} (hz : Transcendental k z)
    (h : evalTable (fun j i ↦ algebraMap k E (d j i)) z w = 0) :
    ∀ i, IsAlgebraic k⟮z⟯ (lift z w i) := by
  have ha := alg_of_table d hd hz h
  have h0 := alg_param (k:=k) z
  intro i
  fin_cases i
  · exact h0.pow 2
  · exact ha.pow 2
  · exact ((h0.pow 2).mul (ha.pow 2)).sub (((isAlgebraic_natCast 2).mul h0).mul ha)

/-- The surface has no line for which the first two coordinates both move.
This is over an arbitrary base, with no analytic reality test or no-line assumption. -/
theorem nonlinear {z w : E} (hz : Transcendental k z) (hw : Transcendental k w) :
    ¬ ∃ (p r : V k) (v : E), ∀ i, lift z w i = algebraMap k E (p i) + algebraMap k E (r i)*v := by
  rintro ⟨p,r,v,hv⟩
  have h0 := hz.pow (by decide : 0<2)
  have h1 := hw.pow (by decide : 0<2)
  have htr : Transcendental k v := by
    intro e; apply h0; change IsAlgebraic k (lift z w 0); rw [hv]
    exact (isAlgebraic_algebraMap _).add ((isAlgebraic_algebraMap _).mul e)
  have build (i) (hi : Transcendental k (lift z w i)) : r i ≠ 0 := by
    intro hr; apply hi; rw [hv i,hr,map_zero,zero_mul,add_zero]; exact isAlgebraic_algebraMap _
  let L (i : Fin 3) := C (p i) + C (r i)*X
  have ev (i : Fin 3) : aeval v (L i) = lift z w i := by simp [L,hv]
  let F := (L 0*L 1-L 2)^2 - 4*L 0*L 1
  have Z : F=0 := transcendental_iff.mp htr F (by simp only [F,map_sub,map_pow,map_mul,map_ofNat,ev,surface,sub_self])
  have deg (i) (h : r i ≠ 0) : (L i).natDegree = 1 := by simp [L,natDegree_C_mul_X _ h]
  have d0 := deg 0 (build _ h0); have d1 := deg 1 (build _ h1)
  have nz (i) (h : (L i).natDegree=1) : L i ≠ 0 := by intro he; simp [he] at h
  have d01 : (L 0 * L 1).natDegree=2 := by rw [natDegree_mul (nz 0 d0) (nz 1 d1), d0, d1]
  have d2 : (L 2).natDegree ≤ 1 := by unfold L; rw [natDegree_C_add]; exact (natDegree_C_mul_le ..).trans natDegree_X_le
  have dF : ((L 0*L 1-L 2)^2).natDegree = 4 := by
    have hs : (L 2).natDegree < (L 0*L 1).natDegree := by omega
    rw [natDegree_pow,natDegree_sub_eq_left_of_natDegree_lt hs,d01]
  have dG : (4*L 0*L 1).natDegree ≤ 2 := by
    rw [mul_assoc,← map_ofNat C]; exact (natDegree_C_mul_le 4 _).trans d01.le
  have hs : (4*L 0*L 1).natDegree < ((L 0*L 1-L 2)^2).natDegree := by omega
  have d := natDegree_sub_eq_left_of_natDegree_lt hs
  change F.natDegree=_ at d; rw [Z,natDegree_zero,dF] at d; contradiction

end Erdos104.QuarticCarrier
