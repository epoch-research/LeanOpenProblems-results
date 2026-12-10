import Submission.E713.PackCore

/-! # Finite trimming for a power-law extremal graph

Edges touching a set of at most one block's worth of vertices can be covered
by `B` induced graphs of order `2*m`. A maximum degree-and-edge-capped
subgraph either fills its edge budget or misses only edges of this kind.
Lastly, peeling low positive degrees costs at most one low-degree budget
per vertex; all graphs remain on the original vertex type.
-/

namespace E713.Law
open SimpleGraph Finset

variable {V : Type*} [Fintype V]

open Classical in
private theorem block_bound (G J : SimpleGraph V) (free : H.Free G) {B m : ℕ}
    (ord : Fintype.card V = B*m) (hB : 2 ≤ B) (S : Finset V) (hS : S.card ≤ m)
    (touch : ∀ x y, G.Adj x y → ¬ J.Adj x y → x ∈ S ∨ y ∈ S) :
    G.edgeFinset.card ≤ J.edgeFinset.card + B * extremalNumber (2*m) H := by
  let e : V ≃ Fin B × Fin m := Fintype.equivOfCardEq (by simpa using ord)
  let C (b : Fin B) := univ.image (fun j : Fin m => e.symm (b,j))
  have size (b : Fin B) : (C b).card ≤ m := card_image_le.trans (by simp)
  have cover (v : V) : v ∈ C (e v).1 := mem_image.mpr ⟨(e v).2, mem_univ _, by simp⟩
  have enlarge (b : Fin B) : ∃ T : Finset V, S ∪ C b ⊆ T ∧ T.card = 2*m := by
    apply exists_superset_card_eq
    · exact (card_union_le _ _).trans (by have := size b; omega)
    · rw [ord]; exact Nat.mul_le_mul_right _ hB
  choose T hT cardT using enlarge
  let E (b : Fin B) := G.edgeFinset.filter (fun a => a.toFinset ⊆ T b)
  have budget (b : Fin B) : (E b).card ≤ extremalNumber (2*m) H := by
    have hfree : H.Free (G.induce (T b : Set V)) :=
      fun h => free (h.trans ⟨Copy.induce G _⟩)
    have h := card_edgeFinset_le_extremalNumber hfree
    have cb : Fintype.card (T b : Set V) = 2*m := (Fintype.card_coe (T b)).trans (cardT b)
    simpa only [E, card_filter_edgeFinset_toFinset_subset, cb] using h
  have sub : G.edgeFinset ⊆ J.edgeFinset ∪ univ.biUnion E := by
    intro a
    induction a using Sym2.inductionOn with
    | _ x y =>
      intro he
      by_cases hj : J.Adj x y
      · exact mem_union_left _ (mem_edgeFinset.mpr hj)
      apply mem_union_right
      have both (b : Fin B) (hx : x ∈ S ∪ C b) (hy : y ∈ S ∪ C b) : s(x,y) ∈ univ.biUnion E :=
        mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨he, by
          simpa only [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff] using And.intro (hT b hx) (hT b hy)⟩⟩
      rcases touch x y (mem_edgeFinset.mp he) hj with hx | hy
      · exact both (e y).1 (mem_union_left _ hx) (mem_union_right _ (cover y))
      · exact both (e x).1 (mem_union_right _ (cover x)) (mem_union_left _ hy)
  refine (card_le_card sub).trans <| (card_union_le _ _).trans <| Nat.add_le_add_left ?_ _
  exact card_biUnion_le.trans (by simpa using sum_le_sum (s := univ) (fun b _ => budget b))

open Classical in
/-- Adding an edge between two unsaturated vertices preserves the degree cap. -/
private theorem can_add (J : SimpleGraph V) {x y : V} (hne : x ≠ y) {D : ℕ}
    (bound : ∀ z, J.degree z ≤ D) (hx : J.degree x < D) (hy : J.degree y < D) (z : V) :
    (J ⊔ edge x y).degree z ≤ D := by
  let N : Finset V := if z = x then {y} else if z = y then {x} else ∅
  have sub : (edge x y).neighborFinset z ⊆ N := by
    intro w hw
    rcases ((edge_adj ..).mp (((edge x y).mem_neighborFinset z w).mp hw)).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp_all [N]
  calc
    _ = (J.neighborFinset z ∪ (edge x y).neighborFinset z).card := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_sup]
    _ ≤ (J.neighborFinset z).card + ((edge x y).neighborFinset z).card := card_union_le ..
    _ ≤ J.degree z + N.card := Nat.add_le_add_left (card_le_card sub) _
    _ ≤ D := by
      dsimp only [N]
      split_ifs with zx zy
      · rw [zx, card_singleton]; exact hx
      · rw [zy, card_singleton]; exact hy
      · simpa using bound z

open Classical in
/-- Trim under degree cap `D` and edge cap `L`. If the edge cap is not
attained, the number of discarded edges is at most `B*ex(2m)`. -/
theorem cap_edges (G : SimpleGraph V) (free : H.Free G) {B m D L : ℕ}
    (ord : Fintype.card V = B*m) (hB : 2 ≤ B) (hD : 0 < D) (mass : 2*L ≤ m*D) :
    ∃ J : SimpleGraph V, J ≤ G ∧ (∀ x, J.degree x ≤ D) ∧ J.edgeFinset.card ≤ L ∧
      (J.edgeFinset.card = L ∨ G.edgeFinset.card ≤ J.edgeFinset.card + B*extremalNumber (2*m) H) := by
  let p (J : SimpleGraph V) := J ≤ G ∧ (∀ x, J.degree x ≤ D) ∧ J.edgeFinset.card ≤ L
  obtain ⟨J, hm, best⟩ := exists_max_image (univ.filter p) (fun J => J.edgeFinset.card) (by
    refine ⟨⊥,mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    refine ⟨bot_le, fun _ => by simp, ?_⟩
    convert! (show (⊥ : SimpleGraph V).edgeFinset.card ≤ L by simp))
  obtain ⟨hle, hdeg, hedge⟩ := (mem_filter.mp hm).2
  refine ⟨J,hle,hdeg,hedge,?_⟩
  rcases hedge.eq_or_lt with h | h
  · exact Or.inl h
  right
  let S := univ.filter (fun v => J.degree v = D)
  have sat (v : V) : v ∈ S ↔ J.degree v = D := by simp [S]
  have hS : S.card * D ≤ 2*L := calc
    _ = ∑ v ∈ S, J.degree v := (sum_const_nat (fun v hv => (sat v).mp hv)).symm
    _ ≤ ∑ v, J.degree v := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 2*J.edgeFinset.card := J.sum_degrees_eq_twice_card_edges
    _ ≤ 2*L := by omega
  apply block_bound G J free ord hB S (Nat.le_of_mul_le_mul_right (hS.trans mass) hD)
  intro x y hg hj
  by_contra! hn
  have ltdeg (z : V) (hz : z ∉ S) : J.degree z < D := lt_of_le_of_ne (hdeg z) (hz ∘ (sat z).mpr)
  have ed := J.card_edgeFinset_sup_edge hj hg.ne
  have prop : p (J ⊔ edge x y) := by
    refine ⟨sup_le hle (G.edge_le_iff.mpr (Or.inr hg)), fun z => ?_, ?_⟩
    · convert! can_add J hg.ne hdeg (ltdeg x hn.1) (ltdeg y hn.2) z
    · convert! ed.trans_le h
  have bad := best _ (mem_filter.mpr ⟨mem_univ _,prop⟩)
  have bad' : (J ⊔ edge x y).edgeFinset.card ≤ J.edgeFinset.card := by convert! bad
  omega

open Classical in
/-- Peel vertices of positive degree below the window, charging the edges
to the vertex when it leaves the support. -/
theorem peel (G : SimpleGraph V) (R K : ℕ) : ∃ J : SimpleGraph V, J ≤ G ∧
    (∀ x, 0 < J.degree x → R ≤ K * J.degree x) ∧
    K * G.edgeFinset.card ≤ K * J.edgeFinset.card + R * Fintype.card G.support := by
  by_cases good : ∀ x, 0 < G.degree x → R ≤ K * G.degree x
  · exact ⟨G,le_rfl,good,Nat.le_add_right _ _⟩
  push Not at good
  obtain ⟨x, hx, hsmall⟩ := good
  let G' := G.deleteIncidenceSet x
  have mem := (G.degree_pos_iff_mem_support x).mp hx
  have hp : 0 < Fintype.card G.support := Fintype.card_pos_iff.mpr ⟨⟨x,mem⟩⟩
  have dec : Fintype.card G'.support < Fintype.card G.support := by
    have h : Fintype.card G'.support ≤ Fintype.card G.support - 1 := G.card_support_deleteIncidenceSet mem
    omega
  obtain ⟨J, leJ, minJ, loss⟩ := peel G' R K
  refine ⟨J, leJ.trans (G.deleteIncidenceSet_le x), minJ, ?_⟩
  have ed : G'.edgeFinset.card + G.degree x = G.edgeFinset.card := by
    dsimp only [G']
    rw [card_edgeFinset_deleteIncidenceSet, Nat.sub_add_cancel (G.degree_le_card_edgeFinset _)]
  calc
    _ = K * G'.edgeFinset.card + K * G.degree x := by rw [← Nat.mul_add, ed]
    _ ≤ K * J.edgeFinset.card + R * Fintype.card G'.support + R := by
      convert! Nat.add_le_add loss hsmall.le
    _ = K * J.edgeFinset.card + R * (Fintype.card G'.support + 1) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ dec) _
termination_by Fintype.card G.support
decreasing_by convert! dec

end E713.Law
