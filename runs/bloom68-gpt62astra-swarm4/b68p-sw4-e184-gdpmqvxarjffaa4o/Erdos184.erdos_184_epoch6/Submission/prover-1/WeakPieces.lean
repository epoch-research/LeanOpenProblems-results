import Submission.BatchDefs

/-! # Extracting short demands from edges joining different labels

Partition the edges by their smaller endpoint label, so that one bipartite packing
suffices per label. Keep long cycles intact and split only the short pieces into
nonempty paths. Count occurrences of a vertex by charging distinct incident edges.
-/

namespace EG184
open SimpleGraph

variable {V J : Type*} {G : SimpleGraph V}

/-- Assemble packs of disjoint fibers, paying the given bound once per index. -/
private theorem assemble_fibers [DecidableEq J] (key : Sym2 V → J) (S : Finset (Sym2 V))
    (C : ℕ) (fib : ∀ j, ∃ A : List (Piece G), IsPack A ∧
      covered A = S.filter (fun e => key e = j) ∧ A.length ≤ C) (I : Finset J) :
    ∃ L : List (Piece G), IsPack L ∧ covered L = S.filter (fun e => key e ∈ I) ∧
      L.length ≤ I.card * C := by
  induction I using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | insert j I hj ih =>
    obtain ⟨A, ha, ea, na⟩ := fib j
    obtain ⟨B, hb, eb, nb⟩ := ih
    have hd : Disjoint (covered A) (covered B) := by
      rw [ea, eb, Finset.disjoint_left]
      intro e he hf
      exact hj ((Finset.mem_filter.mp he).2 ▸ (Finset.mem_filter.mp hf).2)
    refine ⟨A ++ B, isPack_append.mpr ⟨ha, hb, hd⟩, ?_, ?_⟩
    · ext e
      simp only [covered_append, ea, eb, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      tauto
    · rw [List.length_append, Finset.card_insert_of_notMem hj, Nat.succ_mul]
      omega

/-- Each edge goes to the fiber of the minimum of its two distinct labels. -/
private theorem pack_min_labels [Fintype V] [Fintype J] [LinearOrder J] (oracle : BipOracle G)
    (lab : V → J) (S : Finset (Sym2 V))
    (hS : ∀ u v, s(u,v) ∈ S → G.Adj u v ∧ lab u ≠ lab v) :
    ∃ A : List (Piece G), IsPack A ∧ covered A = S ∧
      A.length ≤ Fintype.card J * (2 * Fintype.card V) := by
  let key : Sym2 V → J := Sym2.lift ⟨fun u v => min (lab u) (lab v), fun u v => min_comm ..⟩
  have fib (j : J) : ∃ A : List (Piece G), IsPack A ∧
      covered A = S.filter (fun e => key e = j) ∧ A.length ≤ 2 * Fintype.card V := by
    rw [← Finset.card_univ (α := V)]
    apply oracle _ Finset.univ (fun v => decide (lab v = j))
    · exact fun u v h => (hS u v (Finset.mem_filter.mp h).1).1
    · simp
    · intro u v h
      obtain ⟨he, hmin⟩ := Finset.mem_filter.mp h
      have hne := (hS u v he).2
      change min (lab u) (lab v) = j at hmin
      rcases le_total (lab u) (lab v) with hle | hle
      · rw [min_eq_left hle] at hmin
        subst j
        simp [hne.symm]
      · rw [min_eq_right hle] at hmin
        subst j
        simp [hne]
  simpa using assemble_fibers key S _ fib Finset.univ

/-- In a pack of long pieces, each occurrence pays `d` distinct edges. -/
private theorem long_budget (L : List (Piece G)) (d : ℕ) (hp : IsPack L)
    (hl : ∀ p ∈ L, d ≤ p.edges.card) : L.length * d ≤ (covered L).card := by
  classical
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hd, ht⟩ := isPack_cons.mp hp
    have hn := ih ht (fun q hq => hl q (.tail _ hq))
    have hm := hl p (.head _)
    rw [List.length_cons, Nat.succ_mul, covered_cons, Finset.card_union_of_disjoint hd]
    omega

/-- Filtering keeps occurrence-level packing and gives an exact disjoint partition. -/
private theorem split_pack [DecidableEq V] (A : List (Piece G)) (d : ℕ) (hp : IsPack A) :
    ∃ R L : List (Piece G), IsPack R ∧ IsPack L ∧ Disjoint (covered R) (covered L) ∧
      covered R ∪ covered L = covered A ∧ L.length * d ≤ (covered A).card ∧ R.length ≤ A.length ∧
      (∀ p ∈ R, p.edges.card < d) ∧ (∀ p ∈ L, d ≤ p.edges.card) := by
  let small (p : Piece G) := decide (p.edges.card < d)
  let R := A.filter small
  let L := A.filter (fun p => !small p)
  have e : (R ++ L).Perm A := List.filter_append_perm small A
  have hp' : IsPack (R ++ L) := (e.pairwise_iff (fun h => Disjoint.symm h)).mpr hp
  obtain ⟨hR, hL, hsep⟩ := isPack_append.mp hp'
  have hc : covered (R ++ L) = covered A := by ext; simp only [mem_covered, e.mem_iff]
  have hcov : covered R ∪ covered L = covered A := Finset.ext fun x => by
    simpa only [covered_append, Finset.mem_union] using (Finset.ext_iff.mp hc x)
  have hlong (p) (hm : p ∈ L) : d ≤ p.edges.card := by
    simpa [small] using (List.mem_filter.mp hm).2
  have hsub : covered L ⊆ covered A := hcov ▸ Finset.subset_union_right
  exact ⟨R, L, hR, hL, hsep, hcov, (long_budget L d hL hlong).trans (Finset.card_le_card hsub),
    List.length_filter_le .., fun p hm => of_decide_eq_true (List.mem_filter.mp hm).2, hlong⟩

/-- For a simple path, the vertex count is one more than the number of *distinct* edges. -/
private theorem demand_verts_card_edges (p : Demand G) : p.verts.card = p.edges.card + 1 := by
  classical
  have he : p.edges.card = p.walk.length :=
    (List.toFinset_card_of_nodup p.simple.isTrail.edges_nodup).trans p.walk.length_edges
  rw [he]
  exact (List.toFinset_card_of_nodup p.simple.support_nodup).trans p.walk.length_support

/-- Use the per-piece conversion underlying `pack_to_demands`, so that every new path
is covered by just one (short) piece. -/
private theorem short_demands (R : List (Piece G)) (d : ℕ) (hp : IsPack R)
    (hs : ∀ p ∈ R, p.edges.card < d) :
    ∃ P : List (Demand G), DemandPack P ∧ demandCover P = covered R ∧
      P.length ≤ 2 * R.length ∧ ∀ p ∈ P, p.verts.card ≤ d := by
  induction R with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | cons r R ih =>
    obtain ⟨hr, ht⟩ := isPack_cons.mp hp
    obtain ⟨A, ha, ea, na⟩ := r.exists_demands
    obtain ⟨B, hb, eb, nb, sb⟩ := ih ht (fun p h => hs p (.tail _ h))
    refine ⟨A ++ B, demandPack_append.mpr ⟨ha, hb, by simpa only [ea, eb] using hr⟩,
      by simp [ea, eb], ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · intro p h
      rcases List.mem_append.mp h with hm | hm
      · have sub : p.edges ⊆ r.edges := fun _ he => ea ▸ mem_demandCover.mpr ⟨p, hm, he⟩
        rw [demand_verts_card_edges]
        exact Nat.succ_le_of_lt ((Finset.card_le_card sub).trans_lt (hs r (.head _)))
      · exact sb p hm

/-- A vertex occurrence in a pack of nonempty paths costs at least one incident edge
in its own path. Disjointness makes these charges add, even for internal vertices. -/
theorem vertexCount_le_incidence [DecidableEq V] (P : List (Demand G)) (hpack : DemandPack P)
    (v : V) : P.countP (fun p => decide (v ∈ p.verts)) ≤
      ((demandCover P).filter (fun e => v ∈ e)).card := by
  induction P with
  | nil => simp
  | cons p P ih =>
    obtain ⟨hd, hp⟩ := demandPack_cons.mp hpack
    have ht := ih hp
    have hc : demandCover (p :: P) = p.edges ∪ demandCover P := by
      ext e; simp only [demandCover_cons, Finset.mem_union]
    rw [List.countP_cons, hc, Finset.filter_union, Finset.card_union_of_disjoint]
    · by_cases h : v ∈ p.verts
      · obtain ⟨e, he, hv⟩ := p.mem_verts_iff.mp h
        have pos : 0 < (p.edges.filter (fun e => v ∈ e)).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
        simp only [decide_eq_true h, if_true]
        omega
      · simp only [decide_eq_false h, Bool.false_eq_true, if_false, Nat.add_zero]
        omega
    · exact Finset.disjoint_filter_filter hd

private theorem long_cycle {p : Piece G} {d : ℕ} (hd : 2 ≤ d) (hp : d ≤ p.edges.card) :
    ∃ (v : V) (w : G.Walk v v) (hw : w.IsCycle), p = .cycle w hw ∧ d ≤ w.length := by
  classical
  cases p with
  | single h => simp at hp; omega
  | cycle w hw =>
    exact ⟨_, w, hw, rfl, hp.trans_eq ((List.toFinset_card_of_nodup hw.isTrail.edges_nodup).trans
      w.length_edges)⟩

/-- Extract the input for weak grouping. The short paths and retained long cycles
partition `S` exactly, and the load counts all path occurrences through a vertex,
not only occurrences where the vertex is a port. No order on the input labels is needed. -/
theorem weak_pieces [Fintype V] [DecidableEq V] [Fintype J] (oracle : BipOracle G)
    (lab : V → J) (S : Finset (Sym2 V)) (d Δ : ℕ) (hd : 2 ≤ d)
    (hS : ∀ u v, s(u,v) ∈ S → G.Adj u v ∧ lab u ≠ lab v)
    (hdeg : ∀ v : V, (S.filter (fun e => v ∈ e)).card ≤ Δ) :
    ∃ (P : List (Demand G)) (L : List (Piece G)),
      DemandPack P ∧ IsPack L ∧ Disjoint (demandCover P) (covered L) ∧
      demandCover P ∪ covered L = S ∧ L.length * d ≤ S.card ∧
      P.length ≤ 4 * Fintype.card J * Fintype.card V ∧
      (∀ p ∈ P, p.verts.card ≤ d + 1) ∧ (∀ v : V, P.countP (fun p => decide (v ∈ p.verts)) ≤ Δ) ∧
      ∀ q ∈ L, ∃ (v : V) (w : G.Walk v v) (hw : w.IsCycle), q = .cycle w hw ∧ d ≤ w.length := by
  let : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  obtain ⟨A, ha, ea, na⟩ := pack_min_labels oracle lab S hS
  obtain ⟨R, L, hr, hl, sep, cov, nl, nr, sr, ll⟩ := split_pack A d ha
  obtain ⟨P, hp, ep, np, sp⟩ := short_demands R d hr sr
  have hcov : demandCover P ∪ covered L = S := by rw [ep, cov, ea]
  have hsub : demandCover P ⊆ S := hcov ▸ Finset.subset_union_left
  refine ⟨P, L, hp, hl, by rwa [ep], hcov, ea ▸ nl, ?_,
    fun p hm => (sp p hm).trans (Nat.le_succ d), ?_, fun q hm => long_cycle hd (ll q hm)⟩
  · calc P.length ≤ 2 * A.length := np.trans (Nat.mul_le_mul_left 2 nr)
         _ ≤ 2 * (Fintype.card J * (2 * Fintype.card V)) := Nat.mul_le_mul_left 2 na
         _ = 4 * Fintype.card J * Fintype.card V := by ring
  · intro v
    exact (vertexCount_le_incidence P hp v).trans
      ((Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg v))

end EG184
