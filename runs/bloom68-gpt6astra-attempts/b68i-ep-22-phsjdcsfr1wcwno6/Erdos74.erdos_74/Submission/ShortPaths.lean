import Submission.FiniteBipartite

/-!
# Short walks after deleting finitely many edges

A bounded-radius set of roots, together with the endpoints of deleted edges, still
covers every relevant component by balls of the same radius. Sampling a shortest
walk at intervals of `2 * r + 1` then bounds its length in terms of the number of
these anchors, independently of the size of the ambient graph.
-/

namespace E74

open SimpleGraph

/-- A uniform walk-length bound after deleting `j` edges from a graph of radius
`r` about `s` terminals. -/
def pathBound (s r j : Nat) : Nat := (2 * r + 1) * (s + 2 * j + 1)

@[gcongr]
theorem pathBound_mono {s r i j : Nat} (h : i ≤ j) :
    pathBound s r i ≤ pathBound s r j := by
  unfold pathBound
  exact Nat.mul_le_mul_left _ (by omega)

theorem pathBound_monotone (s r : Nat) : Monotone (pathBound s r) :=
  fun _ _ h => pathBound_mono h

/-- An old walk either survives edge deletion, or has a surviving suffix starting
at an endpoint of a deleted edge. In either case the new walk is no longer than
the old one. -/
theorem walk_after_delete_or_endpoint {V : Type*} [Fintype V]
    (A : SimpleGraph V) (F : Finset (Sym2 V)) {s v : V} (p : A.Walk s v) :
    (∃ q : (A.deleteEdges (F : Set (Sym2 V))).Walk s v, q.length ≤ p.length) ∨
      ∃ a ∈ endpoints F,
        ∃ q : (A.deleteEdges (F : Set (Sym2 V))).Walk a v, q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact Or.inl ⟨.nil, by simp⟩
  | @cons a b c hab p ih =>
    rcases ih with ⟨q, hq⟩ | ⟨x, hx, q, hq⟩
    · by_cases hf : s(a, b) ∈ F
      · right
        refine ⟨b, ?_, q, ?_⟩
        · exact (mem_endpoints F b).mpr ⟨s(a, b), hf, by simp⟩
        · simp only [Walk.length_cons]
          omega
      · left
        refine ⟨.cons (deleteEdges_adj.mpr ⟨hab, hf⟩) q, ?_⟩
        simpa only [Walk.length_cons] using Nat.add_le_add_right hq 1
    · right
      refine ⟨x, hx, q, ?_⟩
      simp only [Walk.length_cons]
      omega

/-- A component covered by radius-`r` balls about finitely many anchors has
uniformly short walks. No finiteness assumption on the ambient vertex type is
needed. -/
theorem short_walk_of_finite_radius {V : Type*} (G : SimpleGraph V)
    (T : Finset V) (r : Nat) {u v : V}
    (radius : ∀ x, G.Reachable u x → ∃ a ∈ T, ∃ q : G.Walk a x, q.length ≤ r)
    (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, p.length ≤ (2 * r + 1) * (T.card + 1) := by
  classical
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  refine ⟨p, ?_⟩
  by_contra hlong
  have hindex (i : Fin (T.card + 1)) : i.val * (2 * r + 1) ≤ p.length := by
    calc
      i.val * (2 * r + 1) ≤ (T.card + 1) * (2 * r + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt i.isLt)
      _ ≤ p.length := by rw [Nat.mul_comm]; omega
  have hcover (i : Fin (T.card + 1)) :
      ∃ a : T, ∃ q : G.Walk a (p.getVert (i.val * (2 * r + 1))), q.length ≤ r := by
    obtain ⟨a, ha, q, hq⟩ := radius _ (p.take (i.val * (2 * r + 1))).reachable
    exact ⟨⟨a, ha⟩, q, hq⟩
  choose anchor route hroute using hcover
  have separated (i j : Fin (T.card + 1)) (hij : i.val < j.val) :
      anchor i ≠ anchor j := by
    intro heq
    let q : G.Walk (p.getVert (i.val * (2 * r + 1)))
        (p.getVert (j.val * (2 * r + 1))) :=
      (route i).reverse.append ((route j).copy (congrArg Subtype.val heq).symm rfl)
    have hq : q.length ≤ 2 * r := by
      simp only [q, Walk.length_append, Walk.length_reverse, Walk.length_copy]
      have hi := hroute i
      have hj := hroute j
      omega
    have hshort := G.dist_le
      ((p.take (i.val * (2 * r + 1))).append
        (q.append (p.drop (j.val * (2 * r + 1)))))
    rw [← hp, Walk.length_append, Walk.take_length,
      inf_eq_left.mpr (hindex i), Walk.length_append, Walk.drop_length] at hshort
    have hstep := Nat.mul_le_mul_right (2 * r + 1) (Nat.succ_le_of_lt hij)
    rw [Nat.succ_mul] at hstep
    have hj := hindex j
    omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt anchor (by simp)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact separated i j hlt heq
  · exact separated j i hgt heq.symm

/-- Deleting `F` preserves short walks between reachable terminals, provided
all vertices accessible from the terminal set originally had radius at most `r`.
Only components accessible from `S` need satisfy this radius assumption. -/
theorem short_walk_after_delete {V : Type*} [Fintype V]
    (A : SimpleGraph V) (S : Finset V) (r : Nat)
    (radius : ∀ v, (∃ s ∈ S, A.Reachable s v) →
      ∃ s ∈ S, ∃ p : A.Walk s v, p.length ≤ r)
    (F : Finset (Sym2 V)) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hr : (A.deleteEdges (F : Set (Sym2 V))).Reachable u v) :
    ∃ p : (A.deleteEdges (F : Set (Sym2 V))).Walk u v,
      p.length ≤ pathBound S.card r F.card := by
  classical
  -- Retain the terminal-to-terminal API; the proof only needs the first membership.
  have _ := hv
  have hcover (x : V) (hx : (A.deleteEdges (F : Set (Sym2 V))).Reachable u x) :
      ∃ a ∈ S ∪ endpoints F,
        ∃ q : (A.deleteEdges (F : Set (Sym2 V))).Walk a x, q.length ≤ r := by
    obtain ⟨s, hs, p, hp⟩ := radius x ⟨u, hu, hx.mono (A.deleteEdges_le _)⟩
    rcases walk_after_delete_or_endpoint A F p with ⟨q, hq⟩ | ⟨a, ha, q, hq⟩
    · exact ⟨s, Finset.mem_union_left _ hs, q, hq.trans hp⟩
    · exact ⟨a, Finset.mem_union_right _ ha, q, hq.trans hp⟩
  obtain ⟨p, hp⟩ := short_walk_of_finite_radius
    (A.deleteEdges (F : Set (Sym2 V))) (S ∪ endpoints F) r hcover hr
  refine ⟨p, hp.trans ?_⟩
  have hcard : (S ∪ endpoints F).card ≤ S.card + 2 * F.card :=
    (Finset.card_union_le S (endpoints F)).trans
      (Nat.add_le_add_left (endpoints_card F) S.card)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hcard 1)

end E74
