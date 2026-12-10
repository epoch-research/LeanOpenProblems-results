import Submission.FoldLiftStrand

/-! # Physical payload and ports of an arbitrary child piece

At cyclic position `j` the physical payload edge goes from `leave j` to
`enter (finRotate _ j)`. The missing connection **within** position `j` is
from `enter j` to `leave j`. In particular equal ports are not identified
across different visits or pieces in the edge ledger.
-/
namespace EG184.FoldLift

open Finset SimpleGraph

universe u w
variable {V : Type u} {W : Type w} {J : SimpleGraph V} {f : V → W}

/-- A decorated child circle prior to routing. -/
structure Circle (J : SimpleGraph V) (f : V → W) where
  n : ℕ
  long : 3 ≤ n+1
  vertex : Fin (n+1) → W
  distinct : Function.Injective vertex
  enter : Fin (n+1) → V
  leave : Fin (n+1) → V
  enter_eq : ∀ j, f (enter j) = vertex j
  leave_eq : ∀ j, f (leave j) = vertex j
  link : ∀ j, J.Adj (leave j) (enter (finRotate _ j))

/-- Exactly the physical edges, without any connectors. -/
def Circle.payload (c : Circle J f) : Multiset (Sym2 V) :=
  ∑ j, {s(c.leave j, c.enter (finRotate _ j))}

/-- Prepared child piece. Singletons have one physical edge and no visits. -/
inductive Piece (J : SimpleGraph V) (f : V → W) where
  | edge (x y : V) (adj : J.Adj x y)
  | circle (c : Circle J f)

def Piece.payload : Piece J f → Multiset (Sym2 V)
  | .edge x y _ => {s(x,y)}
  | .circle c => c.payload

theorem Piece.payload_mem (p : Piece J f) {e : Sym2 V} (he : e ∈ p.payload) : e ∈ J.edgeSet := by
  cases p with
  | edge x y h => exact Multiset.mem_singleton.mp he ▸ J.mem_edgeSet.mpr h
  | circle c =>
    rw [Piece.payload, Circle.payload] at he
    obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp he
    exact Multiset.mem_singleton.mp hj ▸ J.mem_edgeSet.mpr (c.link j)

/-- The two ports of an active visit both lie in the router; at an inactive
visit the two ports are the same genuine vertex. -/
theorem Circle.ports (c : Circle J f) {D : Finset V} {m : ℕ} [Fintype V]
    (model : FoldModel J D f m) (j : Fin (c.n+1)) :
    (c.enter j ∈ D ↔ c.leave j ∈ D) ∧ (c.enter j ∉ D → c.enter j = c.leave j) := by
  by_cases h : c.enter j = c.leave j
  · simp [h]
  · have hd := model.fiber ((c.enter_eq j).trans (c.leave_eq j).symm) h
    simp [hd.1, hd.2]

theorem Circle.ports_disjoint [DecidableEq V] (c : Circle J f) {i j : Fin (c.n+1)} (hne : i ≠ j) :
    Disjoint ({c.enter i, c.leave i} : Finset V) {c.enter j, c.leave j} := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hcol (k) (hk : x ∈ ({c.enter k, c.leave k} : Finset V)) : f x = c.vertex k := by
    rcases (by simpa only [mem_insert, mem_singleton] using hk : x = _ ∨ x = _) with h | h
    · exact h ▸ c.enter_eq k
    · exact h ▸ c.leave_eq k
  exact hne (c.distinct ((hcol i hx).symm.trans (hcol j hy)))

/-- Orient a real preimage in the child's traversal direction, not in some
fixed ordering on the physical endpoints. -/
private theorem oriented [Fintype J.edgeSet] [DecidableEq (Sym2 W)] {x y : W}
    (he : s(x,y) ∈ J.edgeFinset.image (Sym2.map f)) :
    ∃ a b : V, J.Adj a b ∧ f a = x ∧ f b = y := by
  obtain ⟨e, he, hm⟩ := mem_image.mp he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab := J.mem_edgeSet.mp (mem_edgeFinset.mp he)
    rcases Sym2.eq_iff.mp (show s(f a,f b) = s(x,y) from hm) with h | h
    · exact ⟨a, b, hab, h⟩
    · exact ⟨b, a, hab.symm, h.2, h.1⟩

theorem map_sum_bags {α β ι : Type*} [Fintype ι] (g : α → β) (A : ι → Multiset α) :
    (∑ i, A i).map g = ∑ i, (A i).map g := map_sum (Multiset.mapAddMonoidHom g) _ _

/-- Read the given `GoodPiece`, not a decomposition computed by a new packing
algorithm. The physical edges map back with their exact multiplicities. -/
theorem prepare [Fintype J.edgeSet] [DecidableEq (Sym2 W)] {M : Multiset (Sym2 W)} (good : GoodPiece M)
    (sub : ∀ e ∈ M, e ∈ J.edgeFinset.image (Sym2.map f)) :
    ∃ p : Piece J f, p.payload.map (Sym2.map f) = M := by
  obtain ⟨x, y, _, rfl⟩ | ⟨s, hs, hl, rfl⟩ := good
  · obtain ⟨a, b, hab, ha, hb⟩ := oriented (sub _ (Multiset.mem_singleton_self _))
    exact ⟨.edge a b hab, by simp [Piece.payload, ha, hb]⟩
  · obtain ⟨n, w, rfl⟩ := exists_row s
    rw [vertices_point_row, List.nodup_ofFn] at hs
    rw [vertices_point_row, List.length_ofFn] at hl
    simp only [circuit_point_row] at sub ⊢
    have lift (j : Fin (n+1)) := oriented (sub s(w j, w (finRotate _ j))
      (Multiset.mem_sum.mpr ⟨j, mem_univ _, Multiset.mem_singleton_self _⟩))
    choose a b hab ha hb using lift
    let c : Circle J f := {
      n := n, long := hl, vertex := w, distinct := hs
      enter := fun j => b ((finRotate _).symm j), leave := a
      enter_eq := fun j => (hb _).trans (congrArg w ((finRotate _).apply_symm_apply j))
      leave_eq := ha
      link := fun j => by simpa only [Equiv.symm_apply_apply] using hab j }
    refine ⟨.circle c, ?_⟩
    rw [Piece.payload, Circle.payload, map_sum_bags]
    apply sum_congr rfl
    intro j _
    simp only [Multiset.map_singleton, Sym2.map_mk, c.leave_eq, c.enter_eq]
    rfl

/-- Cancel a relabeling which is injective just on the common payload support.
No default physical edge or inhabitance hypothesis is required. -/
private theorem cancel_map_on {α β : Type*} {g : α → β} {S : Set α} {A B : Multiset α}
    (hinj : S.InjOn g) (ha : ∀ e ∈ A, e ∈ S) (hb : ∀ e ∈ B, e ∈ S)
    (hm : A.map g = B.map g) : A = B := by
  classical
  apply Multiset.ext.mpr
  intro e
  let : Nonempty α := ⟨e⟩
  have cancel (T : Multiset α) (hT : ∀ a ∈ T, a ∈ S) :
      (T.map g).map (Function.invFunOn g S) = T := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl (g := id) fun x hx => hinj.leftInvOn_invFunOn (hT x hx)).trans
      (Multiset.map_id T)
  rw [← cancel A ha, hm, cancel B hb]

/-- Exact global charge of an indexed preparation. Injectivity on undirected
payload edges is essential here, not vertex-injectivity of the fold. -/
theorem payload_sum [Fintype V] [Fintype J.edgeSet] [DecidableEq (Sym2 W)] {D : Finset V} {m : ℕ} (model : FoldModel J D f m)
    {I : Type*} [Fintype I] (p : I → Piece J f)
    (hm : ∑ i, (p i).payload.map (Sym2.map f) = (J.edgeFinset.image (Sym2.map f)).val) :
    ∑ i, (p i).payload = J.edgeFinset.val := by
  apply cancel_map_on model.edge_inj _ (fun _ he => mem_edgeFinset.mp he)
  · rw [map_sum_bags, hm, Finset.image_val_of_injOn (by simpa only [coe_edgeFinset] using model.edge_inj)]
  · intro e he
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp he
    exact (p i).payload_mem hi

theorem countP_sum_bags {α ι : Type*} [Fintype ι] (P : α → Prop) [DecidablePred P]
    (A : ι → Multiset α) : (∑ i, A i).countP P = ∑ i, (A i).countP P := by
  classical
  suffices ∀ t : Finset ι, (∑ i ∈ t, A i).countP P = ∑ i ∈ t, (A i).countP P from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, Multiset.countP_add, ih]

/-- Exact port-incidence identity before restricting to slots. The incoming
ends are a rotation of the second ends of the physical links. -/
theorem Circle.incidences [DecidableEq V] (c : Circle J f) (v : V) :
    ∑ j, Routing.endsAt (c.enter j) (c.leave j) v = c.payload.countP (v ∈ ·) := by
  classical
  let δ (x : V) : ℕ := if v = x then 1 else 0
  have link_count (j : Fin (c.n+1)) :
      ({s(c.leave j, c.enter (finRotate _ j))} : Multiset _).countP (v ∈ ·) =
        δ (c.leave j) + δ (c.enter (finRotate _ j)) := by
    have hn := (c.link j).ne
    by_cases hx : v = c.leave j <;> by_cases hy : v = c.enter (finRotate _ j) <;>
      simp_all [δ, Multiset.countP_eq_card_filter, Multiset.filter_singleton, Sym2.mem_iff]
  rw [Circle.payload, countP_sum_bags, sum_congr rfl (fun j _ => link_count j), sum_add_distrib,
    Equiv.sum_comp (finRotate _) (fun j => δ (c.enter j))]
  have ends (j) : Routing.endsAt (c.enter j) (c.leave j) v = δ (c.enter j) + δ (c.leave j) := by
    by_cases hx : v = c.enter j <;> by_cases hy : v = c.leave j <;> simp [Routing.endsAt, δ, hx, hy]
  rw [sum_congr rfl (fun j _ => ends j), sum_add_distrib, add_comm]

end EG184.FoldLift
