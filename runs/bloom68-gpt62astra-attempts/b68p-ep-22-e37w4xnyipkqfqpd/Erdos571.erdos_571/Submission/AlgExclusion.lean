import Submission.AlgGrid
import Submission.AlgRelation

/-! Generic algebraic exclusion. No point estimates for varieties are used:
a prime-ideal elimination polynomial, and ordinary polynomial evaluation on
Cartesian grids, suffice. -/
namespace E571.Alg
open Function SimpleGraph MvPolynomial
noncomputable section

private def blockSize (P : Rooted) (n : ℕ) := n ^ Fintype.card (W P) + 1

/-- Split the petals into `s` disjoint blocks. In each block one coordinate
of the chosen unroot has many distinct values. Every point of the product
grid is therefore realized on a restriction to `s` petals. -/
private theorem copy_grid (P : Rooted) (u : P.U) (n : ℕ) {K : Type*} [Field K] (θ : I P → K)
    (f : Copy (P.power (s P * blockSize P n)).graph (graph P θ)) :
    ∃ T : Fin (s P) → Finset K, (∀ i, n < (T i).card) ∧
    ∀ x : Fin (s P) → K, (∀ i, x i ∈ T i) →
      ∃ (F : Copy (P.power (s P)).graph (graph P θ)) (w : Fin (s P) → P.PV (s P) × W P),
        ∀ i, coord P (F (w i).1) (w i).2 = x i := by
  classical
  let B := Fin (blockSize P n)
  let pos (i : Fin (s P)) (j : B) : P.PV (s P * blockSize P n) := .inr (finProdFinEquiv (i,j),u)
  let g (i : Fin (s P)) (j : B) := coord P (f (pos i j))
  have hg (i) : Injective (g i) := by
    intro j k h
    have eqv : f (pos i j) = f (pos i k) := Prod.ext (funext fun z => congrFun h (.inl z))
      (funext fun z => congrFun h (.inr z))
    have eqp := (Prod.mk.inj (Sum.inr.inj (f.injective eqv))).1
    exact (Prod.mk.inj (finProdFinEquiv.injective eqp)).2
  have hbig : n ^ Fintype.card (W P) < Fintype.card B := by simp [B,blockSize]
  choose k T hcard hT using fun i => large_coordinate n hbig (g i) (hg i)
  refine ⟨T,hcard,?_⟩
  intro x hx
  choose j hj using fun i => hT i (x i) (hx i)
  let emb : Fin (s P) ↪ Fin (s P * blockSize P n) := ⟨fun i => finProdFinEquiv (i,j i),
    fun _ _ he => (Prod.mk.inj (finProdFinEquiv.injective he)).1⟩
  exact ⟨f.comp (petalCopy P emb), fun i => (Sum.inr (i,u), k i), hj⟩

/-- For generic parameters in characteristic two, a fixed positive power
of the rooted shape is excluded over *every* field extension. -/
theorem exclusion (P : Rooted) (ha : 0 < P.a) (hab : P.a < P.b) :
    ∃ t : ℕ, 0 < t ∧ ∃ Q : MvPolynomial (I P) (ZMod 2), Q ≠ 0 ∧
    ∀ (K : Type*) [Field K] [Algebra (ZMod 2) K] (θ : I P → K),
      aeval θ Q ≠ 0 → (P.power t).graph.Free (graph P θ) := by
  classical
  obtain ⟨p,hp,hr⟩ := petal_relation P hab
  let p' := sumAlgEquiv (ZMod 2) (Fin (s P)) (I P) p
  have hn : p' ≠ 0 := by simpa [p'] using hp
  obtain ⟨m,hm⟩ := exists_coeff_ne_zero hn
  obtain ⟨u⟩ : Nonempty P.U := (Nat.card_pos_iff.mp ha).1
  let t := s P * blockSize P p'.totalDegree
  have ht : 0 < t := Nat.mul_pos (by simp [s]) (by simp [blockSize])
  refine ⟨t,ht,p'.coeff m,hm,?_⟩
  rintro K _ _ θ hQ ⟨f⟩
  obtain ⟨T,hT,hh⟩ := copy_grid P u p'.totalDegree θ f
  let pK := map (aeval θ).toRingHom p'
  have hzero : pK = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset pK T
    · exact fun i => (map_degree_bound _ p' i).trans_lt (hT i)
    · intro x hx
      obtain ⟨F,w,hw⟩ := hh x hx
      rw [show eval x pK = _ from eval_split p x θ]
      simpa only [funext hw] using hr K θ F w
  exact hQ (by simpa [pK,coeff_map] using congrArg (coeff m) hzero)

/-- Finite-field specialization with a single threshold, not dependent on the
field. This can be used directly without carrying the parameter polynomial. -/
theorem finite_exclusion (P : Rooted) (ha : 0 < P.a) (hab : P.a < P.b) :
    ∃ t : ℕ, 0 < t ∧ ∃ N : ℕ, ∀ (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K],
      N < Fintype.card K → ∃ θ : I P → K, (P.power t).graph.Free (graph P θ) := by
  classical
  obtain ⟨t,ht,Q,hQ,H⟩ := exclusion P ha hab
  refine ⟨t,ht,Q.totalDegree,?_⟩
  intro K _ _ _ hn
  suffices ∃ θ : I P → K, aeval θ Q ≠ 0 by
    obtain ⟨θ,hθ⟩ := this; exact ⟨θ,H K θ hθ⟩
  by_contra! heval
  let f := algebraMap (ZMod 2) K
  have hz : map f Q = 0 := eq_zero_of_eval_zero_at_prod_finset _ (fun _ => Finset.univ)
    (fun i => by simpa using (map_degree_bound f Q i).trans_lt hn)
    (fun x _ => by rw [← eval₂_eq_eval_map]; exact heval x)
  exact hQ ((map_injective f f.injective) (hz.trans (map_zero _).symm))

end
end E571.Alg
