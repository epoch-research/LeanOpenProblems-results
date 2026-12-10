import Submission.Disjoint
import Submission.Sprout
import Submission.Mean

/-! Sum the rank of each rooted shape over all directed edges of the host.
For an arc `u → v`, the two endpoints are unavailable to nonroot vertices.
Adding a branch costs at most one unit per vertex plus the budget of the
branch at the other end of the arc. Branches at a common root require disjoint
witness sets; `rank_box` allows their budgets to be added. Thus a rooted
shape with `s` edges has total failure rank at most `s * |V|`.

Finally split the prescribed tree at one edge. If no copy exists, at each
oriented host edge the two sides cannot have disjoint witnesses. Their ranks
sum to at least one there. Summing gives `2|E| ≤ (k - 1)|V|`. -/

namespace ES548
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

private noncomputable def arcSum (G : SimpleGraph V) (f : V → V → ℚ) : ℚ :=
  ∑ u, ∑ v ∈ G.neighborFinset u, f u v

private lemma arcSum_mono (G : SimpleGraph V) {f g : V → V → ℚ}
    (h : ∀ u v, G.Adj u v → f u v ≤ g u v) : arcSum G f ≤ arcSum G g :=
  sum_le_sum fun u _ => sum_le_sum fun v hv => h u v ((G.mem_neighborFinset _ _).mp hv)

private lemma arcSum_add (G : SimpleGraph V) (f g : V → V → ℚ) :
    arcSum G (fun u v => f u v + g u v) = arcSum G f + arcSum G g := by
  simp only [arcSum, sum_add_distrib]

private lemma arcSum_swap (G : SimpleGraph V) (f : V → V → ℚ) :
    arcSum G (fun u v => f v u) = arcSum G f := by
  classical
  simp only [arcSum, G.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [G.adj_comm]

private lemma arcSum_one (G : SimpleGraph V) :
    arcSum G (fun _ _ => 1) = 2 * (G.edgeSet.ncard : ℚ) := by
  classical
  have he : G.edgeSet.ncard = G.edgeFinset.card := by
    change Nat.card G.edgeSet = _
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  simp only [arcSum, sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree, he]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private noncomputable def ground (u v : V) : Finset V := ((univ : Finset V).erase u).erase v

private lemma ground_swap (u v : V) : ground u v = ground v u := by
  ext; simp [ground, and_comm]

private noncomputable def cost (G : SimpleGraph V) (m : OrderMean V)
    (A : V → Finset V → Prop) : ℚ :=
  arcSum G (fun u v => rank m (ground u v) (A u))

/-- At a fixed `u`, consider each neighbor `v` as the marker. When a child
can already be placed at `v`, inserting `v` makes the new branch possible.
The rank drop for inserting a marker sums to at most one. -/
private lemma cost_branch (G : SimpleGraph V) (m : OrderMean V) (A : V → Finset V → Prop)
    (hm : ∀ v, Monotone (A v)) : cost G m (branch G A) ≤ Fintype.card V + cost G m A := by
  classical
  have loc (u : V) : (∑ v ∈ G.neighborFinset u, rank m (ground u v) (branch G A u)) ≤
      1 + ∑ v ∈ G.neighborFinset u, rank m (ground v u) (A v) := by
    have hN : G.neighborFinset u ⊆ univ.erase u := by
      intro v hv
      simp only [mem_erase, mem_univ, and_true]
      exact ((G.mem_neighborFinset _ _).mp hv).ne.symm
    have hh := rank_pivot m (univ.erase u) (G.neighborFinset u) hN (branch G A u) A
      (mono_branch G hm u) (by
        intro v hv I hI ha
        have hvI : v ∉ I := fun hv' => (notMem_erase v _) (hI hv')
        have huI : u ∉ I := fun hu' => (notMem_erase u _) (mem_of_mem_erase (hI hu'))
        refine ⟨v, mem_insert_self _ _, (G.mem_neighborFinset _ _).mp hv, ?_⟩
        simpa [erase_insert hvI, erase_eq_of_notMem huI] using ha)
    exact hh.trans_eq (congrArg (1 + ·) (sum_congr rfl fun v _ =>
      congrArg (fun X => rank m X (A v)) (ground_swap u v)))
  calc
    _ ≤ ∑ u, (1 + ∑ v ∈ G.neighborFinset u, rank m (ground v u) (A v)) := sum_le_sum fun u _ => loc u
    _ = Fintype.card V + arcSum G (fun u v => rank m (ground v u) (A v)) := by
      simp [arcSum, sum_add_distrib]
    _ = _ := by rw [arcSum_swap G (fun u v => rank m (ground u v) (A u))]; rfl

private theorem budget (G : SimpleGraph V) (m : OrderMean V) (s : Shape) :
    cost G m (fits G s) ≤ (s.edges : ℚ) * Fintype.card V := by
  induction s with
  | tip => simp [Shape.edges, fits, cost, arcSum, rank_true]
  | join a b ia ib =>
    have hb := cost_branch G m (fits G b) (mono_fits G b)
    have h₁ : cost G m (fits G (.join a b)) ≤ cost G m (fits G a) + cost G m (branch G (fits G b)) :=
      (arcSum_mono G (fun u v _ => rank_box m (ground u v) _ _)).trans_eq (arcSum_add G _ _)
    simp only [Shape.edges, Nat.cast_add, Nat.cast_one]
    linarith only [ia, ib, h₁, hb]

/-- A join can be fitted as soon as the sum of the two smaller budgets is
strictly less than the number of directed edges. -/
theorem fit_join_of_density (G : SimpleGraph V) (a b : Shape)
    (h : ((a.edges : ℚ) + b.edges) * Fintype.card V < 2 * (G.edgeSet.ncard : ℚ)) :
    ∃ u : V, fits G (.join a b) u (univ.erase u) := by
  classical
  let m := markerMean V
  by_contra! hno
  have hbad (u v : V) (hadj : G.Adj u v) :
      ¬ box (fits G a u) (fits G b v) (ground u v) := by
    rintro ⟨I, hI, J, hJ, hIJ, ha, hb⟩
    have hIs : I ⊆ univ.erase u := hI.trans (erase_subset _ _)
    have hJs : J ⊆ univ.erase u := hJ.trans (erase_subset _ _)
    have hvJ : v ∉ J := fun hv => (notMem_erase v _) (hJ hv)
    have huJ : u ∉ J := fun hu => (notMem_erase u _) (hJs hu)
    have hvI : v ∉ I := fun hv => (notMem_erase v _) (hI hv)
    apply hno u
    refine ⟨I, hIs, insert v J, insert_subset (by simpa using hadj.ne.symm) hJs,
      disjoint_insert_right.mpr ⟨hvI, hIJ⟩, ha, v, mem_insert_self _ _, hadj, ?_⟩
    simpa [erase_insert hvJ, erase_eq_of_notMem huJ] using hb
  have hp (u v : V) (hadj : G.Adj u v) :
      1 ≤ rank m (ground u v) (fits G a u) + rank m (ground v u) (fits G b v) := by
    have hx := rank_box m (ground u v) (fits G a u) (fits G b v)
    rw [rank_false m _ (fun I hI hfit => hbad u v hadj (mono_box _ _ hI hfit))] at hx
    rwa [ground_swap v u]
  have hs := (arcSum_mono G hp).trans_eq (arcSum_add G _ _)
  rw [arcSum_one, arcSum_swap G (fun v u => rank m (ground v u) (fits G b v))] at hs
  change 2 * (G.edgeSet.ncard : ℚ) ≤ cost G m (fits G a) + cost G m (fits G b) at hs
  linarith only [hs, budget G m a, budget G m b, h]

end ES548
