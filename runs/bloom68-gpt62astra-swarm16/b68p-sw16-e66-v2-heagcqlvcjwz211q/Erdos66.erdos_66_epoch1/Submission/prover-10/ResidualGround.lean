import Submission.StreamResidual
import Submission.GraphGround

/-! # Support bounds for the actual near graph in the residual estimate

The graph is oriented by *key* order; the list of physical stage pairs used for
row costs need only cover representations sorted by *summand* order.  Ground
cardinality in the tail estimate concerns the roots of the tested graph, not
the (possibly much larger) ground on which Bernoulli selection takes place.
-/

namespace Erdos66.Stream
open Finset

namespace Configuration
variable (C : Configuration)

/-- The two stage orders have identical families of unordered selector supports. -/
theorem supports_swap (i k n : ℕ) : C.supports i k n = C.supports k i n :=
  Ground.rowSupports_swap

/-- It suffices to cover retained, accepted pairs of summands in increasing order.
No assumption on `j` outside those pairs, no diagonal exception, and no converse
from membership in `T` to `R` is needed. -/
theorem graphKeys_subset_supports (j : ℕ → ℕ) (R : ℕ × ℕ → Prop) (n : ℕ)
    (T : Finset (ℕ × ℕ)) (hR : ∀ i k, R (i,k) → R (k,i))
    (hcover : ∀ x y, x ≤ y → x+y=n → C.accept (j x) x → C.accept (j y) y →
      R (j x,j y) → (j x,j y) ∈ T) :
    C.graphKeys j R n ⊆ T.biUnion (fun ij => C.supports ij.1 ij.2 n) := by
  intro e he
  obtain ⟨⟨x,y⟩,_,hz,hr,rfl⟩ := Ground.graph_witness he
  have hs : C.support (j x) (j y) (x,y) ∈ C.supports (j x) (j y) n := mem_image_of_mem _ hz
  obtain ⟨hn,hx,hy⟩ := mem_rawPairs.mp hz
  rcases le_total x y with hxy | hyx
  · exact mem_biUnion.mpr ⟨(j x,j y),hcover x y hxy hn hx hy hr,hs⟩
  · have hT := hcover y x hyx ((Nat.add_comm y x).trans hn) hy hx (hR _ _ hr)
    rw [C.supports_swap (j x) (j y) n] at hs
    exact mem_biUnion.mpr ⟨(j y,j x),hT,hs⟩

/-- One may retain all diagonals for reflexivity, even if the list includes
only *live* diagonals (and just one orientation of the other live rows). -/
theorem graphKeys_subset_supports_of_diag (j : ℕ → ℕ) {R : ℕ × ℕ → Prop} {n : ℕ}
    {T : Finset (ℕ × ℕ)}
    (hR : ∀ i k, R (i,k) → (i,k) ∈ T ∨ (k,i) ∈ T ∨ i=k)
    (hdiag : ∀ i, (C.rawPairs i i n).Nonempty → (i,i) ∈ T) :
    C.graphKeys j R n ⊆ T.biUnion (fun ij => C.supports ij.1 ij.2 n) := by
  apply Ground.graph_in_rows
  intro i k hr hlive
  rcases hR i k hr with h | h | rfl
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl (hdiag i hlive)

end Configuration

namespace Residual
variable (C : Configuration)

/-- Every root of any graph covered by post-cut rows up to target `n` belongs
to the actual finite Bernoulli ground at any horizon `N ≥ n`. -/
theorem roots_subset_ground {T : Finset (ℕ × ℕ)} {E : Finset (Finset Key)} {cut n N : ℕ}
    (hE : E ⊆ T.biUnion (fun ij => C.supports ij.1 ij.2 n))
    (hcut : ∀ ij ∈ T, cut ≤ ij.1 ∧ cut ≤ ij.2) (hn : n ≤ N) :
    E.biUnion id ⊆ Ground.ground C cut N := by
  apply biUnion_subset.mpr
  intro e he
  obtain ⟨ij,hij,hs⟩ := mem_biUnion.mp (hE he)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
  obtain ⟨hl,hr⟩ := Ground.pair_support hz (hcut ij hij).1 (hcut ij hij).2 hn
  exact insert_subset hl (singleton_subset_iff.mpr hr)

/-- The real root-cardinality premise of `Residual.stage_bound` for the
actual graph. In particular it does not require a cutoff hypothesis. -/
theorem graph_size (j : ℕ → ℕ) (R : ℕ × ℕ → Prop) (n : ℕ) {Y : ℝ}
    (hsize : (n : ℝ)+1 ≤ Y) : (((C.graphKeys j R n).biUnion id).card : ℝ) ≤ Y := by
  refine le_trans ?_ hsize
  exact_mod_cast (Ground.graph_roots_le (C:=C) (j:=j) (R:=R) (n:=n))

open ProductBernoulli

/-- The conditional neighbor estimate for `C.graphKeys` itself. `hE` can be
`C.graphKeys_subset_supports ...`, or directly `Ground.graph_in_symmetrization T`
when the predicate is membership in either orientation of `T`. -/
theorem near_neighbor (U : Finset Key) (p : Key → ℝ) (hp : Legal p)
    {j : ℕ → ℕ} {R : ℕ × ℕ → Prop} {T : Finset (ℕ × ℕ)} {n : ℕ}
    (hE : C.graphKeys j R n ⊆ T.biUnion (fun ij => C.supports ij.1 ij.2 n))
    (θ : ℕ → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hpl : ∀ ij ∈ T, ∀ z ∈ C.rawPairs ij.1 ij.2 n, p (C.key ij.1 z.1) ≤ θ ij.1)
    (hpr : ∀ ij ∈ T, ∀ z ∈ C.rawPairs ij.1 ij.2 n, p (C.key ij.2 z.2) ≤ θ ij.2)
    (X : ℝ) (hX : 1 ≤ X) (hrows : 2*(T.card : ℝ) ≤ X^7)
    (hcl : ∀ ij ∈ T, ∀ v, ((C.rawPairs ij.1 ij.2 n).filter (fun z => C.key ij.1 z.1 = v)).card * θ ij.2 ≤ (X^10)⁻¹)
    (hcr : ∀ ij ∈ T, ∀ v, ((C.rawPairs ij.1 ij.2 n).filter (fun z => C.key ij.2 z.2 = v)).card * θ ij.1 ≤ (X^10)⁻¹)
    (v : Key) : (selLaw U p hp).neighbor (C.graphKeys j R n) id v ≤ (X^3)⁻¹ :=
  near_cost C U p hp hE (fun _ he => C.edge_size j R n he) θ hθ hpl hpr X hX hrows hcl hcr v

end Residual
end Erdos66.Stream
