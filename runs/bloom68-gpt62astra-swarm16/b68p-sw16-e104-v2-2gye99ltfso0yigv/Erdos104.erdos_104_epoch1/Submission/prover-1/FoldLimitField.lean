import Submission.FoldLimitEval
noncomputable section
open Filter Polynomial
namespace Erdos104.FoldLimit
variable {I : Type*}
def constantMap (l : Filter I) (R : Type*) [CommSemiring R] : R →+* Germ l R :=
  (Germ.coeRingHom l).comp (Pi.constRingHom I R)
scoped instance baseCharZero (u : Ultrafilter I) (k : Type*) [Field k] [CharZero k] :
    CharZero (Base u k) := charZero_of_injective_ringHom (constantMap (u : Filter I) k).injective
theorem Presentation.isAlgClosed {u : Ultrafilter I} {D S : Type*} {R : I → Type*}
    [CommRing D] [Field S] [∀ i, Field (R i)] [∀ i, IsAlgClosed (R i)]
    (P : Presentation (u : Filter I) D S R)
    (full : ∀ x : ∀ i, R i, ∃ y : D, ∀ i, P.slice i y = x i) : IsAlgClosed S := by
  apply IsAlgClosed.of_exists_root
  intro q _ hq
  obtain ⟨p, rfl⟩ := P.poly.onto q
  have hr : ∀ᶠ i in u, ∃ x : R i, (p.map (P.slice i)).eval x = 0 := by
    filter_upwards [P.eventually_natDegree p] with i hi
    exact IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp (hi ▸ hq.natDegree_pos)).ne'
  obtain ⟨x, hx⟩ := Filter.skolem.mp hr
  obtain ⟨y, hy⟩ := full x
  refine ⟨P.quotient y, ?_⟩
  change (p.map P.quotient).eval (P.quotient y) = 0
  rw [eval_map, eval₂_hom, ← P.quotient.map_zero]
  apply (P.eq_iff _ _).mpr
  filter_upwards [hx] with i hi
  rw [← hy i, eval_map, eval₂_hom] at hi
  simpa only [map_zero] using hi
scoped instance baseIsAlgClosed (u : Ultrafilter I) (k : Type*) [Field k] [IsAlgClosed k] :
    IsAlgClosed (Base u k) := (germPresentation (u : Filter I) k).isAlgClosed fun x => ⟨x, fun _ => rfl⟩
abbrev fixedAlgebra (l : Filter I) (k K : Type*) [CommSemiring k] [CommSemiring K] [Algebra k K] :
    Algebra (Germ l k) (Germ l K) := (germMap l (algebraMap k K)).toAlgebra
def fiberCong (u : Ultrafilter I) (R : I → Type*) [∀ i, CommSemiring (R i)] :
    RingCon (∀ i, R i) where
  toSetoid := Filter.productSetoid (u : Filter I) R
  mul' h₁ h₂ := (h₁.and h₂).mono fun _ ⟨ha, hb⟩ => congrArg₂ (· * ·) ha hb
  add' h₁ h₂ := (h₁.and h₂).mono fun _ ⟨ha, hb⟩ => congrArg₂ (· + ·) ha hb
variable (u : Ultrafilter I) (K : I → Type*) [∀ i, Field (K i)]
abbrev Fiber := (fiberCong u K).Quotient
abbrev fiberMk : (∀ i, K i) →+* Fiber u K := (fiberCong u K).mk'
lemma fiberMk_eq_iff (x y : ∀ i, K i) :
    fiberMk u K x = fiberMk u K y ↔ ∀ᶠ i in u, x i = y i := (fiberCong u K).eq
lemma fiberMk_eq_zero (x : ∀ i, K i) :
    fiberMk u K x = 0 ↔ ∀ᶠ i in u, x i = 0 := fiberMk_eq_iff u K x 0
instance fiberField : Field (Fiber u K) := by
  apply IsField.toField
  constructor
  · refine ⟨0, 1, ?_⟩
    intro he
    obtain ⟨i, hi⟩ := ((fiberMk_eq_iff u K 0 1).mp he).exists
    exact zero_ne_one (α := K i) hi
  · exact mul_comm
  · intro a ha
    obtain ⟨x, rfl⟩ := (fiberCong u K).mk'_surjective a
    refine ⟨fiberMk u K (fun i => (x i)⁻¹), ?_⟩
    apply (fiberMk_eq_iff u K (x * (fun i => (x i)⁻¹)) 1).mpr
    filter_upwards [Ultrafilter.eventually_not.mpr (mt (fiberMk_eq_zero u K x).mpr ha)] with i hi
    exact mul_inv_cancel₀ hi
def fiberPresentation : Presentation (u : Filter I) (∀ i, K i) (Fiber u K) K where
  quotient := fiberMk u K
  slice := Pi.evalRingHom K
  onto := (fiberCong u K).mk'_surjective
  eq_iff := fiberMk_eq_iff u K
instance fiberIsAlgClosed [∀ i, IsAlgClosed (K i)] : IsAlgClosed (Fiber u K) :=
  (fiberPresentation u K).isAlgClosed fun x => ⟨x, fun _ => rfl⟩
instance fiberCharZero [∀ i, CharZero (K i)] : CharZero (Fiber u K) where
  cast_injective a b h := by
    obtain ⟨i, hi⟩ := ((fiberMk_eq_iff u K (fun _ => a) (fun _ => b)).mp h).exists
    exact Nat.cast_inj (R := K i) |>.mp hi
def fiberMap (k : Type*) [CommSemiring k] [∀ i, Algebra k (K i)] : Base u k →+* Fiber u K where
  toFun x := Germ.liftOn x (fun a => fiberMk u K (fun i => algebraMap k (K i) (a i)))
    (fun _ _ he => (fiberMk_eq_iff u K _ _).mpr <| he.mono fun i hi => congrArg (algebraMap k (K i)) hi)
  map_zero' := (fiberMk_eq_iff u K _ 0).mpr <| .of_forall fun i => map_zero (algebraMap k (K i))
  map_one' := (fiberMk_eq_iff u K _ 1).mpr <| .of_forall fun i => map_one (algebraMap k (K i))
  map_add' x y := Germ.inductionOn₂ x y fun a b => (fiberMk_eq_iff u K _ _).mpr <|
    .of_forall fun i => map_add (algebraMap k (K i)) (a i) (b i)
  map_mul' x y := Germ.inductionOn₂ x y fun a b => (fiberMk_eq_iff u K _ _).mpr <|
    .of_forall fun i => map_mul (algebraMap k (K i)) (a i) (b i)
instance fiberAlgebra (k : Type*) [CommSemiring k] [∀ i, Algebra k (K i)] :
    Algebra (Base u k) (Fiber u K) := (fiberMap u K k).toAlgebra
@[simp] lemma fiber_algebraMap_rep {k : Type*} [CommSemiring k] [∀ i, Algebra k (K i)] (a : I → k) :
    algebraMap (Base u k) (Fiber u K) (Germ.ofFun a) =
      fiberMk u K (fun i => algebraMap k (K i) (a i)) := rfl
theorem eval₂_fiber_rep {k : Type*} [CommSemiring k] [∀ i, Algebra k (K i)]
    (p : (I → k)[X]) (x : ∀ i, K i) :
    (p.map (Germ.coeRingHom (u : Filter I))).eval₂ (algebraMap (Base u k) (Fiber u K)) (fiberMk u K x) =
    fiberMk u K (fun i => (p.map (Pi.evalRingHom _ i)).eval₂ (algebraMap k (K i)) (x i)) := by
  let e := scalars (I := I) id (fun i => algebraMap k (K i))
  have comm : (fiberMk u K).comp e = (algebraMap (Base u k) (Fiber u K)).comp (Germ.coeRingHom (u : Filter I)) :=
    RingHom.ext fun _ => rfl
  refine (DFunLike.congr_fun (evalSquare _ _ _ _ comm x) p).symm.trans ?_
  apply congrArg (fiberMk u K)
  funext i
  exact DFunLike.congr_fun (evalSquare (Pi.evalRingHom _ i) (Pi.evalRingHom K i) e
    (algebraMap k (K i)) rfl x) p
theorem transcendental_fiber {k : Type*} [Field k] [∀ i, Algebra k (K i)]
    (x : ∀ i, K i) (hx : ∀ᶠ i in u, Transcendental k (x i)) :
    Transcendental (Base u k) (fiberMk u K x) := by
  rw [transcendental_iff]
  intro q hq
  let P := germPresentation (u : Filter I) k
  obtain ⟨p, rfl⟩ := P.poly.onto q
  rw [aeval_def] at hq
  have h := (fiberMk_eq_zero u K _).mp ((eval₂_fiber_rep u K p x).symm.trans hq)
  rw [← map_zero P.poly.quotient]
  apply (P.poly.eq_iff _ _).mpr
  filter_upwards [hx, h] with i hi hz
  have ht := (transcendental_iff.mp hi) (p.map (Pi.evalRingHom _ i)) (by simpa only [aeval_def] using hz)
  simpa only [map_zero, P, Presentation.poly, germPresentation, coe_mapRingHom] using ht
end Erdos104.FoldLimit
