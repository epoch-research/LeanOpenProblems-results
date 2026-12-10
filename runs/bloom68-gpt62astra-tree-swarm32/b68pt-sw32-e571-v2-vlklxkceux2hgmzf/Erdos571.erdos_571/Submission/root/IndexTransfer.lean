import Submission.RouteOrientation
import Submission.UpperAnalytic

namespace Erdos571
open SimpleGraph
open scoped Classical

/-- Abstract combinatorial estimate for routing an oriented list of edges. -/
def RouteBound {V E : Type*} (F : SimpleGraph V) (src dst : E → V) (col : V → Bool) (k : ℕ) : Prop :=
  ∀ K : ℕ, 0 < K → ∃ A D : ℕ, ∀ n : ℕ, 0 < n → ∀ (G : SimpleGraph (Fin n)) (d : ℕ),
    G.IsBipartite → D ≤ d → 0 < d →
    (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
    Nonempty (AnchoredRoutes G src dst col k) ∨ ∃ m : ℕ, m ≤ 2*K*d ∧ d^(k+2) ≤ A*n*extremalNumber m F

/-- Discard the orientation assumption, as the choice of direction of a routed
edge only determines the direction in which to read the route. -/
theorem reroute_bound {V E : Type*} {F : SimpleGraph V} {s t : E → V} {c : V → Bool} {k : ℕ}
    (ha : ∀ i, F.Adj (s i) (t i)) (hc : ∀ v w, F.Adj v w → c v ≠ c w)
    (hinj : ∀ i j, ((s i = s j ∧ t i = t j) ∨ (s i = t j ∧ t i = s j)) → i = j)
    (hyp : ∀ (s' t' : E → V), (∀ i, F.Adj (s' i) (t' i)) →
      (∀ i, c (s' i) = false) → (∀ i, c (t' i) = true) → Function.Injective (fun i => (s' i, t' i)) →
      RouteBound F s' t' c k) : RouteBound F s t c k := by
  let flag i := c (s i)
  let s' i := if flag i then t i else s i
  let t' i := if flag i then s i else t i
  have hcolor (i : E) := hc _ _ (ha i)
  have hs (i : E) : c (s' i) = false := by
    specialize hcolor i
    cases hs : c (s i) <;> cases ht : c (t i) <;> simp_all [s',flag]
  have ht (i : E) : c (t' i) = true := by
    specialize hcolor i
    cases hs : c (s i) <;> cases ht : c (t i) <;> simp_all [t',flag]
  have ha' (i : E) : F.Adj (s' i) (t' i) := by
    cases e : flag i
    · simpa only [s', t', e, Bool.false_eq_true, ↓reduceIte] using ha i
    · simpa only [s', t', e, ↓reduceIte] using (ha i).symm
  have hj : Function.Injective (fun i => (s' i, t' i)) := by
    intro i j heq
    apply hinj
    cases ei : flag i <;> cases ej : flag j <;> simp [s',t',ei,ej,Prod.ext_iff] at heq <;> tauto
  have old := hyp s' t' ha' hs ht hj
  intro K hK
  obtain ⟨A,D,h⟩ := old K hK
  refine ⟨A,D,fun n hn G d bip hd hd' hmin hmax => ?_⟩
  rcases h n hn G d bip hd hd' hmin hmax with a | h
  · obtain ⟨routes⟩ := a
    exact Or.inl ⟨AnchoredRoutes.unswap flag routes⟩
  · exact Or.inr h

theorem RegAlternative.of_routeBound {V E X : Type*} (F : SimpleGraph V) (H : SimpleGraph X)
    {s t : E → V} {c : V → Bool} {k : ℕ}
    (hh : ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, AnchoredRoutes G s t c k → H ⊑ G)
    (alt : RouteBound F s t c k) : RegAlternative F H k := by
  intro K hK
  obtain ⟨A,D,h⟩ := alt K hK
  refine ⟨A,D,fun n hn G d bip hd hd' hmin hmax => ?_⟩
  exact (h n hn G d bip hd hd' hmin hmax).imp (fun ⟨R⟩ => hh R) id

end Erdos571
