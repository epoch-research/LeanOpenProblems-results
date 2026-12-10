import Submission.Proof.CarrierLiftFactor
import Submission.Proof.CarrierLiftPlanar
import Submission.Proof.CarrierLiftBase

/-! # The signed lift and its last two roots

`R` is the ordered field of the real corner and `j` embeds it into the common
algebraically closed function field. The two field presentations can use the
usual real and algebraically closed constants. No flip construction is imported.
-/
namespace Audit104.CarrierLift
noncomputable section
open Matrix IntermediateField RectangleIncidence KaehlerDifferential
variable {r R k L : Type*} [Field r] [Field R] [Algebra r R] [Field k] [Field L] [Algebra k L]

private theorem separated_swap {x y z : L} (h : Separated k x y z) : Separated k y x z := by
  obtain ⟨a,b,c,ha,hb,hc,na,nb,nc,eq⟩ := h
  exact ⟨b,a,c,hb,ha,hc,nb,na,nc,(add_comm ..).trans eq⟩

private theorem separated_cycle {x y z : L} (h : Separated k x y z) : Separated k y z x := by
  obtain ⟨a,b,c,ha,hb,hc,na,nb,nc,eq⟩ := h
  refine ⟨b,-c,-a,hb,(Pure k z).neg_mem hc,(Pure k x).neg_mem ha,nb,neg_ne_zero.mpr nc,neg_ne_zero.mpr na,?_⟩
  rw [neg_smul,neg_smul,← eq]; abel

/-- A separated differential gives the required setwise preservation in *all*
orders, without choosing extensions of particular automorphisms. -/
theorem separated_all [CharZero L] {u : Fin 3 → L} (h : Separated k (u 0) (u 1) (u 2)) : AllStable k u := by
  have h' := separated_cycle h; have h'' := separated_cycle h'
  intro i j t d
  fin_cases i <;> fin_cases j <;> fin_cases t <;> simp [Distinct] at d <;> first
    | exact separated_stable h | exact separated_stable h' | exact separated_stable h''
    | exact separated_stable (separated_swap h) | exact separated_stable (separated_swap h') | exact separated_stable (separated_swap h'')

variable [LinearOrder R] [IsStrictOrderedRing R] [Algebra r k] [Algebra r L] [IsScalarTower r k L]
variable [IsAlgClosed k] [CharZero k] [IsAlgClosed L]

/-- **Signed-corner obstruction.** A real generic two-clock field and a
compatible algebraically closed corner. `Trio` says precisely that the image
clocks are pairwise independent and the ambient field is algebraic over each
pair. The coordinates of the original pins and their clocks recover one
another algebraically, not necessarily rationally. -/
theorem signed_unstable (j : R →ₐ[r] L) (u : Fin 3 → R) (p : Fin 3 → P2 R) (h : P2 R)
    [Algebra.IsAlgebraic (adjoin r {u 0,u 1}) R] (hi : AlgebraicIndependent r ![u 0,u 1]) (corn : Corner r (u 0) (u 1) (u 2))
    (T : Trio k (j ∘ u)) (pins : ∀ i, ClockPin r (u i) (p i)) (units : ∀ i, Q (p i-h)=1) (last : Q (p 0+p 1+p 2-h)=1) :
    ¬ AllStable k (j ∘ u) := by
  let P i := lift (p i); let C i := j ∘ P i
  obtain ⟨l,n,t,l0,l1,line,nn,hn,ht,h₀,h₁,h₂⟩ := signed_plane hi corn (pins 0) (pins 1) (pins 2) (units 0) (units 1) (units 2) last
  have plane (i) : P i ⬝ᵥ n = t := by fin_cases i <;> assumption
  have surf (i) : surface (P i 0) (P i 1) (P i 2) = 0 := surface_lift _
  have pure (i q) : C i q ∈ Pure k (j (u i)) := by simpa only [Set.image_singleton,P,C,Function.comp_apply,Pure] using map_acl (k := k) j (lift_mem (pins i).unary q)
  have rcov (i) : j (u i) ∈ acl k (Set.range (C i)) := by simpa only [Set.range_comp,P,C] using map_acl (k := k) j (pins i).lift_recovers
  have apart (i b : Fin 3) (ne : i ≠ b) (inc : ∀ q, C i q ∈ Pure k (j (u b))) : False :=
    T.independent b i ne.symm (mem_acl.mp ((acl_le (s := Set.range (C i)) (fun _ ⟨q,e⟩ ↦ e ▸ inc q)) (rcov i)))
  have pz (i) : P i ≠ 0 := by
    intro e; obtain ⟨b,ne⟩ := exists_ne i
    apply apart i b ne.symm; intro q; change j (P i q) ∈ _; simp [e]
  have ne : P 1 ≠ P 0 := fun e ↦ apart 1 0 (by decide) (fun q ↦ by simpa only [C,e] using pure 0 q)
  have guard := real_plane_guard nn plane surf pz ne l0 l1 line
  choose N eqN using fun i ↦ constant_coord (k := k) j (hn i)
  obtain ⟨c,ec⟩ := constant_coord (k := k) j ht
  have Nn : N ≠ 0 := fun e ↦ nn (funext fun i ↦ j.injective (by change j (n i) = j 0; rw [← eqN,e]; simp))
  have gd : PlaneGuard N c := by
    rcases guard with g|⟨e₀,e₁,nc⟩
    · refine .inl fun e ↦ g (j.injective ?_); have eq := congrArg (algebraMap k L) e
      change j (n 0^2+n 1^2) = j 0; simpa only [map_zero,map_add,map_pow,eqN] using eq
    · refine .inr ⟨(algebraMap k L).injective ?_,(algebraMap k L).injective ?_,fun e ↦ nc (j.injective ?_)⟩
      · simp [eqN,e₀]
      · simp [eqN,e₁]
      · simp [← ec,e]
  apply planar_unstable T pure rcov Nn gd
  · intro i; simpa only [dotProduct,map_sum,map_mul,Function.comp_apply,C,eqN,ec] using congrArg j (plane i)
  · intro i; simpa only [surface,map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero,C,Function.comp_apply] using congrArg j (surf i)
  · apply funext; intro q; have e : P 2 q = P 0 q+l*(P 1 q-P 0 q) := congrFun line q
    exact (congrArg j e).trans (by rw [map_add,map_mul,map_sub]; rfl)

/-- In particular the three unary Kähler coefficients cannot exist. -/
theorem signed_no_web (j : R →ₐ[r] L) (u : Fin 3 → R) (p : Fin 3 → P2 R) (h : P2 R)
    [Algebra.IsAlgebraic (adjoin r {u 0,u 1}) R] (hi : AlgebraicIndependent r ![u 0,u 1]) (corn : Corner r (u 0) (u 1) (u 2))
    (T : Trio k (j ∘ u)) (pins : ∀ i, ClockPin r (u i) (p i)) (units : ∀ i, Q (p i-h)=1) (last : Q (p 0+p 1+p 2-h)=1) :
    ¬ Separated k (j (u 0)) (j (u 1)) (j (u 2)) := by
  have : CharZero L := charZero_of_injective_ringHom ((algebraMap k L).injective)
  exact fun e ↦ signed_unstable j u p h hi corn T pins units last (separated_all e)

variable [Algebra R L] [IsScalarTower r R L] [Algebra.IsAlgebraic R L] [Algebra.IsAlgebraic r k]

/-- In an algebraic closure of the given corner, all independence and spanning
conditions after complexification follow from the real two-clock basis. -/
theorem closure_obstruction (u : Fin 3 → R) (p : Fin 3 → P2 R) (h : P2 R)
    [Algebra.IsAlgebraic (adjoin r {u 0,u 1}) R] (hi : AlgebraicIndependent r ![u 0,u 1]) (corn : Corner r (u 0) (u 1) (u 2))
    (pins : ∀ i, ClockPin r (u i) (p i)) (units : ∀ i, Q (p i-h)=1) (last : Q (p 0+p 1+p 2-h)=1) :
    ¬ AllStable k (algebraMap R L ∘ u) ∧ ¬ Separated k (algebraMap R L (u 0)) (algebraMap R L (u 1)) (algebraMap R L (u 2)) := by
  have : CharZero L := charZero_of_injective_ringHom ((algebraMap k L).injective)
  have T := complex_trio (k := k) (L := L) u hi corn
  have unstable := signed_unstable (IsScalarTower.toAlgHom r R L) u p h hi corn T pins units last
  exact ⟨unstable,fun e ↦ unstable (separated_all e)⟩

section Canonical
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [LinearOrder E] [IsStrictOrderedRing E]

/-- **Real-input endpoint.** The ambient closed field and its closed constant
field are constructed; there are no hypotheses on complex axes, factors,
tangents, ramification, or stability after extension of constants. -/
theorem real_obstruction (u : Fin 3 → E) (p : Fin 3 → P2 E) (h : P2 E)
    [Algebra.IsAlgebraic (adjoin F {u 0,u 1}) E] (hi : AlgebraicIndependent F ![u 0,u 1]) (corn : Corner F (u 0) (u 1) (u 2))
    (pins : ∀ i, ClockPin F (u i) (p i)) (units : ∀ i, Q (p i-h)=1) (last : Q (p 0+p 1+p 2-h)=1) :
    let Ω := AlgebraicClosure E; let K := algebraicClosure F Ω; let v := algebraMap E Ω ∘ u
    ¬ AllStable K v ∧ ¬ Separated K (v 0) (v 1) (v 2) := by
  let Ω := AlgebraicClosure E; let K := algebraicClosure F Ω
  have : CharZero Ω := charZero_of_injective_ringHom ((algebraMap E Ω).injective)
  have : CharZero K := inferInstanceAs (CharZero (algebraicClosure F Ω))
  have : IsAlgClosed K := (algebraicClosure.isAlgClosure F Ω).isAlgClosed
  exact closure_obstruction (k := K) (L := Ω) u p h hi corn pins units last
end Canonical
end
end Audit104.CarrierLift
