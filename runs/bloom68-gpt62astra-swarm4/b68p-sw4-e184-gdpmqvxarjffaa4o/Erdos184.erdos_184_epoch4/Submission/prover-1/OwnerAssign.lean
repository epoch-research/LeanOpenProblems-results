import Submission.PathFamily
import Submission.OwnerCycle

/-!
# Assigning owner spokes to packet paths

Within a packet, each endpoint vertex gets a separate injection from its path
indices to its available owners. Clients may overlap within the packet; only
spokes and internal edges need to be disjoint. Between packets, client
disjointness already separates the augmented edge sets.
-/

namespace EGApprox
open SimpleGraph Finset

universe u
variable {V : Type u}

open scoped Classical in
private theorem assign_packet [Fintype V] [d : DecidableEq V] (h : FewPaths.{u})
    (G : SimpleGraph V) (Q Z : Finset V) (hZ : Disjoint Q Z)
    (hN : ∀ v ∈ Q, 2 ≤ (G.neighborFinset v ∩ Z).card) :
    ∃ (n : ℕ) (P : Fin n → OwnerPath G), n ≤ Q.card ∧
      (∀ i, (P i).OwnedBy Z) ∧ (∀ i, (P i).clients ⊆ Q) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y → ∃ i, s(x,y) ∈ (P i).path.edges) ∧
      (Set.univ : Set (Fin n)).PairwiseDisjoint (fun i ↦ (P i).edges) := by
  -- FewPaths is stated using the classical equality decider.
  cases Subsingleton.elim (fun a b : V ↦ Classical.propDecidable (a = b)) d
  classical
  obtain ⟨n, p, hn, hs, hd, hcover, hload⟩ := h G Q
  -- Nontriviality of the paths means an index is at most one occurrence at v.
  let occ (v : V) := univ.filter fun i : Fin n ↦ (p i).x = v ∨ (p i).y = v
  let avail (v : V) := G.neighborFinset v ∩ Z
  have client {i v} (hi : i ∈ occ v) : v ∈ Q := by
    rcases (mem_filter.mp hi).2 with h | h
    · exact h ▸ hs i (List.mem_toFinset.mpr (p i).walk.start_mem_support)
    · exact h ▸ hs i (List.mem_toFinset.mpr (p i).walk.end_mem_support)
  have cap (v : V) : (occ v).card ≤ (avail v).card := by
    by_cases he : (occ v).Nonempty
    · obtain ⟨i, hi⟩ := he
      exact (hload v).trans (hN v (client hi))
    · simp [not_nonempty_iff_eq_empty.mp he]
  let alloc (v : V) : (occ v) ↪ (avail v) := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using cap v))
  let owner (v : V) (i : Fin n) (hi : i ∈ occ v) : V := alloc v ⟨i, hi⟩
  have ok (v i) (hi : i ∈ occ v) : G.Adj v (owner v i hi) ∧ owner v i hi ∈ Z := by
    obtain ⟨ha, hz⟩ := mem_inter.mp (alloc v ⟨i, hi⟩).property
    exact ⟨(G.mem_neighborFinset v _).mp ha, hz⟩
  have hx (i : Fin n) : i ∈ occ (p i).x := mem_filter.mpr ⟨mem_univ i, Or.inl rfl⟩
  have hy (i : Fin n) : i ∈ occ (p i).y := mem_filter.mpr ⟨mem_univ i, Or.inr rfl⟩
  let P (i : Fin n) : OwnerPath G := {
    first := (p i).x, last := (p i).y, path := (p i).walk
    isPath := (p i).simple, nontrivial := (p i).ne
    leftOwner := owner _ i (hx i), rightOwner := owner _ i (hy i)
    leftSpoke := (ok _ i (hx i)).1.symm, rightSpoke := (ok _ i (hy i)).1 }
  have hcli (i : Fin n) : (P i).clients ⊆ Q := hs i
  refine ⟨n, P, hn, fun i ↦ ⟨(ok _ i (hx i)).2, (ok _ i (hy i)).2,
    hZ.mono_left (hcli i)⟩, hcli, hcover, ?_⟩
  -- Always write a spoke as (client, owner), independently of the path orientation.
  have cases_edge {i : Fin n} {e : Sym2 V} (he : e ∈ (P i).edges) :
      (∃ (v : V) (hi : i ∈ occ v), e = s(v, owner v i hi)) ∨ e ∈ (p i).walk.edges.toFinset := by
    rw [(P i).edges_eq] at he
    rcases mem_insert.mp he with hl | he
    · exact Or.inl ⟨_, hx i, hl.trans Sym2.eq_swap⟩
    rcases mem_insert.mp he with hr | he
    · exact Or.inl ⟨_, hy i, hr⟩
    · exact Or.inr he
  have not_internal {v i} (hi : i ∈ occ v) (j : Fin n) :
      s(v, owner v i hi) ∉ (p j).walk.edges.toFinset := by
    intro he
    have hQ := hs j (List.mem_toFinset.mpr ((p j).walk.snd_mem_support_of_mem_edges
      (List.mem_toFinset.mp he)))
    exact disjoint_left.mp hZ hQ (ok v i hi).2
  have eq_of_spoke {v w i j} (hi : i ∈ occ v) (hj : j ∈ occ w)
      (he : s(v, owner v i hi) = s(w, owner w j hj)) : i = j := by
    rcases Sym2.eq_iff.mp he with ⟨rfl, heq⟩ | ⟨heq, _⟩
    · exact congrArg Subtype.val ((alloc v).injective (Subtype.ext heq))
    · exact False.elim (disjoint_left.mp hZ (client hi) (heq ▸ (ok w j hj).2))
  intro i _ j _ hij
  refine disjoint_left.mpr fun e hei hej ↦ ?_
  rcases cases_edge hei with ⟨v, hi, rfl⟩ | hi
  · rcases cases_edge hej with ⟨w, hj, he⟩ | hj
    · exact hij (eq_of_spoke hi hj he)
    · exact not_internal hi j hj
  · rcases cases_edge hej with ⟨w, hj, rfl⟩ | hj
    · exact not_internal hj i hi
    · exact disjoint_left.mp (hd (Set.mem_univ i) (Set.mem_univ j) hij) hi hj

private theorem separate_packets [DecidableEq V] {G : SimpleGraph V} {Z : Finset V}
    {P R : OwnerPath G} (hp : P.OwnedBy Z) (hr : R.OwnedBy Z) (hd : Disjoint P.clients R.clients) :
    Disjoint P.edges R.edges := by
  refine disjoint_left.mpr fun e hP hR ↦ ?_
  obtain ⟨v, hv, hve⟩ := P.exists_client_mem_edge hP
  rcases R.client_or_owner_of_mem_edge hr hR hve with h | h
  · exact disjoint_left.mp hd hv h
  · exact disjoint_left.mp hp.2.2 hv h

open scoped Classical in
/-- Cover the packet-internal edges by nontrivial client paths, assigning two
owner spokes per path so that the full augmented edge blocks are pairwise disjoint. -/
theorem owner_assign [Fintype V] [DecidableEq V]
    (h : FewPaths.{u}) (G : SimpleGraph V) (T : Finset (Finset V)) (Z : Finset V)
    (hT : (T : Set (Finset V)).PairwiseDisjoint id)
    (hZ : ∀ Q ∈ T, Disjoint Q Z)
    (hN : ∀ Q ∈ T, ∀ x ∈ Q, 2 ≤ (G.neighborFinset x ∩ Z).card) :
    ∃ (m : ℕ) (P : Fin m → OwnerPath G) (c : Fin m → Finset V),
      m ≤ ∑ Q ∈ T, Q.card ∧ (∀ i, c i ∈ T) ∧
      (∀ Q ∈ T, ∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y →
        ∃ i, c i = Q ∧ s(x,y) ∈ (P i).path.edges) ∧
      (∀ i, (P i).OwnedBy Z) ∧ (∀ i, (P i).clients ⊆ c i) ∧
      (Set.univ : Set (Fin m)).PairwiseDisjoint (fun i ↦ (P i).edges) := by
  classical
  choose n p hn ho hs hc hd using fun q : T ↦
    assign_packet h G q.val Z (hZ q q.property) (hN q q.property)
  -- Flatten the disjoint sum of packet index types without adding padding paths.
  let K := Σ q : T, Fin (n q)
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let P (i : Fin (Fintype.card K)) := p (e i).1 (e i).2
  let c (i : Fin (Fintype.card K)) : Finset V := (e i).1.val
  refine ⟨Fintype.card K, P, c, ?_, fun i ↦ (e i).1.property, ?_,
    fun i ↦ ho _ _, fun i ↦ hs _ _, ?_⟩
  · calc
      Fintype.card K = ∑ q : T, n q := by simp [K]
      _ ≤ ∑ q : T, (q : Finset V).card := sum_le_sum (fun q _ ↦ hn q)
      _ = ∑ Q ∈ T, Q.card := sum_attach T Finset.card
  · intro Q hQ x hx y hy hxy
    let q : T := ⟨Q, hQ⟩
    obtain ⟨i, hi⟩ := hc q x hx y hy hxy
    obtain ⟨j, hj⟩ := e.surjective (⟨q, i⟩ : K)
    refine ⟨j, by simp [c, hj, q], ?_⟩
    change s(x,y) ∈ (p (e j).1 (e j).2).path.edges
    rw [hj]
    exact hi
  · have pair (a b : K) (hab : a ≠ b) : Disjoint (p a.1 a.2).edges (p b.1 b.2).edges := by
      obtain ⟨q, i⟩ := a
      obtain ⟨r, j⟩ := b
      by_cases heq : q = r
      · subst r
        exact hd q (Set.mem_univ i) (Set.mem_univ j) (ne_of_apply_ne (Sigma.mk q) hab)
      · have hqr : q.val ≠ r.val := fun h ↦ heq (Subtype.ext h)
        exact separate_packets (ho q i) (ho r j)
          ((hT q.property r.property hqr).mono (hs q i) (hs r j))
    intro i _ j _ hij
    exact pair _ _ (e.injective.ne hij)

end EGApprox
