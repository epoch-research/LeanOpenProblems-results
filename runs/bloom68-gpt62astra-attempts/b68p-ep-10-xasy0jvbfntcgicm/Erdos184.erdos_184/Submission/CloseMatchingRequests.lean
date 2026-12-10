import Submission.RoutingDefs

/-! # The alternating return requests for an even matching -/

open SimpleGraph Finset Function

namespace EGSolve.Pool.CloseMatching

variable {V : Type*}

open Classical in
/-- After orienting a matching, any permutation of the starts can be paired
with the ends: no terminal is used twice. -/
private lemma permute_starts {I : Type*} {s t : I → V} (r : Equiv.Perm I)
    (hne : ∀ i, s i ≠ t i)
    (sep : Pairwise fun i j => Disjoint ({s i, t i} : Finset V) {s j, t j}) :
    (∀ i j, t i ≠ s j) ∧
      Pairwise fun i j => Disjoint ({t i, s (r i)} : Finset V) {t j, s (r j)} := by
  have owner {i j : I} {v : V} (hi : v ∈ ({s i, t i} : Finset V))
      (hj : v ∈ ({s j, t j} : Finset V)) : i = j := by
    by_contra hij
    exact Finset.disjoint_left.mp (sep hij) hi hj
  have cross (i j : I) : t i ≠ s j := by
    intro he
    have hij : i = j := owner (v := t i) (by simp) (by rw [he]; simp)
    subst j
    exact hne i he.symm
  have hs : Injective s := fun {i j} he => owner (v := s i) (by simp) (by rw [he]; simp)
  have ht : Injective t := fun {i j} he => owner (v := t i) (by simp) (by rw [he]; simp)
  refine ⟨cross, fun i j hij => Finset.disjoint_left.mpr ?_⟩
  intro z hi hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact hij (ht (hi.symm.trans hj))
  · exact cross _ _ (hi.symm.trans hj)
  · exact cross _ _ (hj.symm.trans hi)
  · exact hij (r.injective (hs (hi.symm.trans hj)))

/-- On an even ring, including at the wraparound, the successor has the
opposite parity. -/
private lemma rotate_parity {n : ℕ} (heven : (n+1) % 2 = 0) (i : Fin (n+1)) :
    (finRotate (n+1) i).val % 2 = 0 ↔ i.val % 2 ≠ 0 := by
  rw [coe_finRotate]
  split_ifs with h
  · subst i
    simp only [Fin.val_last, true_iff]
    omega
  · omega

variable [Fintype V] {G F : SimpleGraph V} {R B C : Finset V} {P : Finset (Finset V)}
  {D cap : ℕ}

open Classical in
/-- Orient the physical edges alternately from and to `B`. Route, in one
batch, a link from each oriented tip to the next oriented start. The two
block memberships suffice; no disjointness or inequality of `B,C` is used. -/
lemma route_even (route : CanRoute G R P D cap) (hF : F.maxDegree ≤ D/100) {n : ℕ}
    (heven : (n+1) % 2 = 0) (hcap : n+1 ≤ cap) (x y : Fin (n+1) → V)
    (phys : ∀ i, G.Adj (x i) (y i)) (hB : B ∈ P) (hC : C ∈ P)
    (loc : ∀ i, x i ∈ B ∧ y i ∈ C ∧ x i ∉ R ∧ y i ∉ R)
    (sep : Pairwise fun i j => Disjoint ({x i, y i} : Finset V) {x j, y j}) :
    ∃ s t : Fin (n+1) → V, (∀ i, G.Adj (s i) (t i)) ∧
      (∀ i, edge (s i) (t i) = edge (x i) (y i)) ∧ (∀ i, t i ≠ s (finRotate _ i)) ∧
      Nonempty (Links G F R t (fun i => s (finRotate _ i))) := by
  let s (i : Fin (n+1)) := if i.val % 2 = 0 then x i else y i
  let t (i : Fin (n+1)) := if i.val % 2 = 0 then y i else x i
  have adj (i) : G.Adj (s i) (t i) := by
    by_cases h : i.val % 2 = 0 <;> simp only [s, t, h, if_true, if_false]
    · exact phys i
    · exact (phys i).symm
  have edges (i) : edge (s i) (t i) = edge (x i) (y i) := by
    by_cases h : i.val % 2 = 0 <;> simp only [s, t, h, if_true, if_false]
    exact edge_comm ..
  have ends (i) : ({s i, t i} : Finset V) = {x i, y i} := by
    by_cases h : i.val % 2 = 0 <;> simp only [s, t, h, if_true, if_false]
    exact Finset.pair_comm ..
  obtain ⟨cross, separate⟩ := permute_starts (finRotate (n+1)) (fun i => (adj i).ne) (by
    intro i j hij
    rw [ends, ends]
    exact sep hij)
  refine ⟨s, t, adj, edges, fun i => cross i _, route F hF (n+1) hcap _ _ ?_ separate⟩
  intro i
  obtain ⟨hx, hy, hxR, hyR⟩ := loc i
  obtain ⟨hx', hy', hxR', hyR'⟩ := loc (finRotate _ i)
  by_cases h : i.val % 2 = 0
  · have hj : (finRotate _ i).val % 2 ≠ 0 := fun he => (rotate_parity heven i).mp he h
    refine ⟨?_, ?_, cross i _, C, hC, ?_, ?_⟩ <;> simp only [s, t, if_pos h, if_neg hj] <;> assumption
  · have hj := (rotate_parity heven i).mpr h
    refine ⟨?_, ?_, cross i _, B, hB, ?_, ?_⟩ <;> simp only [s, t, if_neg h, if_pos hj] <;> assumption

end EGSolve.Pool.CloseMatching
