import Submission.Basic
import Submission.Cost

/-!
# Bounded-radius cost witnesses

We use finite binary-cut certificates in place of short odd cycles.  A
nonbipartite graph covered by finitely many radius-bounded balls has a bounded
edge certificate: retain one violated edge, and two paths to centers, for each
binary assignment on the centers.  Branching on its edges raises the certified
cost one unit at a time.  Finally a finite graph on the centers bounds the
lengths of connecting walks.
-/

namespace BipartiteProfile

open SimpleGraph

universe u

variable {V : Type u}

private def WitnessMono (b : V → Bool) (e : Sym2 V) : Prop :=
  (e.map b).IsDiag

@[simp] private lemma witnessMono_pair (b : V → Bool) (x y : V) :
    WitnessMono b s(x, y) ↔ b x = b y := by
  simp [WitnessMono]

private noncomputable def witnessBad (E : Finset (Sym2 V)) (b : V → Bool) :
    Finset (Sym2 V) := by
  classical
  exact E.filter (WitnessMono b)

@[simp] private lemma mem_witnessBad (E : Finset (Sym2 V)) (b : V → Bool) (e : Sym2 V) :
    e ∈ witnessBad E b ↔ e ∈ E ∧ WitnessMono b e := by
  classical
  simp [witnessBad]

private lemma witness_walk_parity {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (b : V → Bool)
    (h : ∀ e ∈ p.edges, ¬ WitnessMono b e) :
    b x = if Even p.length then b y else !(b y) := by
  induction p with
  | nil => simp
  | @cons x z y hx p ih =>
    have hxz : b x ≠ b z := by
      simpa using h s(x, z) (by simp)
    have hp := ih (fun e he => h e (by simp [he]))
    simp only [Walk.length_cons, Nat.even_add_one]
    by_cases he : Even p.length
    · simp only [he, if_true, not_true_eq_false, if_false] at hp ⊢
      cases hbx : b x <;> cases hbz : b z <;> cases hby : b y <;> simp_all
    · simp only [he, if_false, not_false_eq_true, if_true] at hp ⊢
      cases hbx : b x <;> cases hbz : b z <;> cases hby : b y <;> simp_all

private lemma witness_cost_delete_one [Finite V] (G : SimpleGraph V) (e : Sym2 V) :
    cost G ≤ cost (G.deleteEdges {e}) + 1 := by
  obtain ⟨b, hb⟩ := exists_optimal (G.deleteEdges {e})
  refine (cost_le_defect G b).trans ?_
  have hsub : (badGraph G b).edgeSet ⊆ insert e (badGraph (G.deleteEdges {e}) b).edgeSet := by
    intro f hf
    by_cases hfe : f = e
    · exact Or.inl hfe
    · right
      induction f using Sym2.ind with
      | h x y =>
        exact ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hf.1, by simpa using hfe⟩, hf.2⟩
  have h := (Set.ncard_le_ncard hsub).trans
    (Set.ncard_insert_le e (badGraph (G.deleteEdges {e}) b).edgeSet)
  change defect G b ≤ defect (G.deleteEdges {e}) b + 1 at h
  rwa [hb] at h

private lemma witness_delete_radius_aux {G : SimpleGraph V} {x s : V}
    (p : G.Walk x s) (e : Sym2 V) :
    ∃ z, (z = s ∨ z ∈ e) ∧
      ∃ q : (G.deleteEdges {e}).Walk x z, q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, Or.inl rfl, Walk.nil, by simp⟩
  | @cons x y s hxy p ih =>
    by_cases he : s(x, y) = e
    · exact ⟨x, Or.inr (by rw [← he]; simp), Walk.nil, by simp⟩
    · obtain ⟨z, hz, q, hq⟩ := ih
      refine ⟨z, hz, Walk.cons (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩) q, ?_⟩
      · simpa using he
      · simpa using Nat.add_le_add_right hq 1

private lemma witness_delete_radius [DecidableEq V] {G : SimpleGraph V} (T : Finset V) (R : ℕ)
    (hT : ∀ v, ∃ s ∈ T, ∃ p : G.Walk v s, p.length ≤ R) (e : Sym2 V) :
    ∀ v, ∃ s ∈ T ∪ e.toFinset,
      ∃ p : (G.deleteEdges {e}).Walk v s, p.length ≤ R := by
  classical
  intro v
  obtain ⟨s, hs, p, hp⟩ := hT v
  obtain ⟨z, hz, q, hq⟩ := witness_delete_radius_aux p e
  refine ⟨z, ?_, q, hq.trans hp⟩
  rcases hz with rfl | hz
  · exact Finset.mem_union_left _ hs
  · exact Finset.mem_union_right _ (Sym2.mem_toFinset.mpr hz)

private lemma witness_endpoints_card [DecidableEq V] (e : Sym2 V) : e.toFinset.card ≤ 2 := by
  classical
  rw [Sym2.card_toFinset]
  split <;> omega

/-- A nonbipartite radius-covered graph has a bounded edge obstruction. -/
private lemma witness_one_certificate (G : SimpleGraph V) (T : Finset V) (R : ℕ)
    (hT : ∀ v, ∃ s ∈ T, ∃ p : G.Walk v s, p.length ≤ R)
    (hG : ¬ G.IsBipartite) :
    ∃ E : Finset (Sym2 V), (↑E : Set (Sym2 V)) ⊆ G.edgeSet ∧
      E.card ≤ 2 ^ T.card * (2 * R + 1) ∧
      ∀ b : V → Bool, ∃ e ∈ E, WitnessMono b e := by
  classical
  choose c hc p hp using hT
  let center (v : V) : T := ⟨c v, hc v⟩
  let extend (a : T → Bool) (v : V) : Bool :=
    if Even (p v).length then a (center v) else !(a (center v))
  have hbad (a : T → Bool) : ∃ x y, G.Adj x y ∧ extend a x = extend a y := by
    by_contra hn
    apply hG
    apply (isBipartite_iff_exists_bool G).mpr
    refine ⟨extend a, ?_⟩
    intro x y hxy heq
    exact hn ⟨x, y, hxy, heq⟩
  choose x y hxy heq using hbad
  let F (a : T → Bool) : Finset (Sym2 V) :=
    insert s(x a, y a) ((p (x a)).edges.toFinset ∪ (p (y a)).edges.toFinset)
  let E : Finset (Sym2 V) := Finset.univ.biUnion F
  have hF (a : T → Bool) : F a ⊆ E := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, he⟩
  refine ⟨E, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp he
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hxy a
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact (p (x a)).edges_subset_edgeSet (List.mem_toFinset.mp ha)
      · exact (p (y a)).edges_subset_edgeSet (List.mem_toFinset.mp ha)
  · have hcard (a : T → Bool) : (F a).card ≤ 2 * R + 1 := by
      have hx := List.toFinset_card_le (p (x a)).edges
      have hy := List.toFinset_card_le (p (y a)).edges
      simp only [Walk.length_edges] at hx hy
      have hi := Finset.card_insert_le s(x a, y a)
        ((p (x a)).edges.toFinset ∪ (p (y a)).edges.toFinset)
      have hu := Finset.card_union_le (p (x a)).edges.toFinset (p (y a)).edges.toFinset
      have := hp (x a)
      have := hp (y a)
      dsimp only [F]
      omega
    calc E.card ≤ ∑ a : T → Bool, (F a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : T → Bool, (2 * R + 1) := Finset.sum_le_sum (fun a _ => hcard a)
      _ = 2 ^ T.card * (2 * R + 1) := by simp
  · intro b
    by_contra hn
    have hproper : ∀ e ∈ E, ¬ WitnessMono b e := by
      intro e he hm
      exact hn ⟨e, he, hm⟩
    let a : T → Bool := fun s => b s.val
    have hpath (v : V) (hv : v = x a ∨ v = y a) :
        b v = extend a v := by
      apply witness_walk_parity (p v) b
      intro e he
      apply hproper e
      apply hF a
      apply Finset.mem_insert_of_mem
      rcases hv with rfl | rfl
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr he)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr he)
    apply hproper s(x a, y a) (hF a (Finset.mem_insert_self _ _))
    apply (witnessMono_pair b _ _).mpr
    exact (hpath _ (Or.inl rfl)).trans ((heq a).trans (hpath _ (Or.inr rfl)).symm)

/-- A deliberately loose bound for the branching edge certificate. -/
def radiusEdgeBound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, t, R => (2 ^ t * (2 * R + 1)) * (radiusEdgeBound k (t + 2) R + 1)

private theorem witness_edge_certificate [Finite V] (k t R : ℕ)
    (G : SimpleGraph V) (T : Finset V) (hcard : T.card ≤ t)
    (hT : ∀ v, ∃ s ∈ T, ∃ p : G.Walk v s, p.length ≤ R)
    (hk : k ≤ cost G) :
    ∃ E : Finset (Sym2 V), (↑E : Set (Sym2 V)) ⊆ G.edgeSet ∧
      E.card ≤ radiusEdgeBound k t R ∧
      ∀ b : V → Bool, k ≤ (witnessBad E b).card := by
  classical
  induction k generalizing t G T with
  | zero => exact ⟨∅, by simp, by simp [radiusEdgeBound], fun _ => Nat.zero_le _⟩
  | succ k ih =>
    have hnb : ¬ G.IsBipartite := by
      intro hb
      have := (cost_zero_iff_bipartite G).mpr hb
      omega
    obtain ⟨E₀, hE₀, hsize, hbad⟩ := witness_one_certificate G T R hT hnb
    have hsize' : E₀.card ≤ 2 ^ t * (2 * R + 1) := by
      refine hsize.trans ?_
      gcongr
      norm_num
    have hchildren (e : E₀) :
        ∃ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ (G.deleteEdges {e.val}).edgeSet ∧
          F.card ≤ radiusEdgeBound k (t + 2) R ∧
          ∀ b : V → Bool, k ≤ (witnessBad F b).card := by
      apply ih (t := t + 2) (G := G.deleteEdges {e.val}) (T := T ∪ e.val.toFinset)
      · exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add hcard (witness_endpoints_card e.val))
      · exact witness_delete_radius T R hT e.val
      · have := witness_cost_delete_one G e.val
        omega
    choose F hF hFsize hFbad using hchildren
    let E : Finset (Sym2 V) := E₀ ∪ Finset.univ.biUnion F
    have hEin : E₀ ⊆ E := Finset.subset_union_left
    have hFin (e : E₀) : F e ⊆ E := by
      intro f hf
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hf⟩)
    refine ⟨E, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hE₀ he
      · obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp he
        exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) (hF f hf)
    · have hsum : (Finset.univ.biUnion F).card ≤ E₀.card * radiusEdgeBound k (t + 2) R := by
        calc (Finset.univ.biUnion F).card ≤ ∑ e : E₀, (F e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e : E₀, radiusEdgeBound k (t + 2) R :=
            Finset.sum_le_sum (fun e _ => hFsize e)
          _ = _ := by simp
      calc E.card ≤ E₀.card + (Finset.univ.biUnion F).card := Finset.card_union_le _ _
        _ ≤ E₀.card + E₀.card * radiusEdgeBound k (t + 2) R := Nat.add_le_add_left hsum _
        _ = E₀.card * (radiusEdgeBound k (t + 2) R + 1) := by ring
        _ ≤ (2 ^ t * (2 * R + 1)) * (radiusEdgeBound k (t + 2) R + 1) :=
          Nat.mul_le_mul_right _ hsize'
    · intro b
      obtain ⟨e, he, hm⟩ := hbad b
      let i : E₀ := ⟨e, he⟩
      have hn : e ∉ witnessBad (F i) b := by
        intro h
        have hf := hF i (mem_witnessBad _ _ _ |>.mp h).1
        simp [i] at hf
      have hsub : insert e (witnessBad (F i) b) ⊆ witnessBad E b := by
        intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact (mem_witnessBad _ _ _).mpr ⟨hEin he, hm⟩
        · obtain ⟨hf, hmf⟩ := (mem_witnessBad _ _ _).mp hf
          exact (mem_witnessBad _ _ _).mpr ⟨hFin i hf, hmf⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hn] at hc
      exact (Nat.add_le_add_right (hFbad i b) 1).trans hc

private lemma witness_lift_walk {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : W → V) (L : ℕ)
    (hf : ∀ ⦃a b⦄, H.Adj a b → ∃ p : G.Walk (f a) (f b), p.length ≤ L)
    {a b : W} (p : H.Walk a b) :
    ∃ q : G.Walk (f a) (f b), q.length ≤ p.length * L := by
  induction p with
  | nil => exact ⟨Walk.nil, by simp⟩
  | cons hab p ih =>
    obtain ⟨q, hq⟩ := hf hab
    obtain ⟨r, hr⟩ := ih
    refine ⟨q.append r, ?_⟩
    simp only [Walk.length_append, Walk.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Radius-covering gives a uniform bound for lengths of connecting walks.
The finite auxiliary graph on the centers has edges realized by short walks. -/
private lemma witness_bounded_walks (G : SimpleGraph V) (hG : G.Connected)
    (T : Finset V) (t R : ℕ) (hcard : T.card ≤ t)
    (hT : ∀ v, ∃ s ∈ T, ∃ p : G.Walk v s, p.length ≤ R) :
    ∀ x y, ∃ p : G.Walk x y, p.length ≤ 2 * R + t * (2 * R + 1) := by
  classical
  choose c hc p hp using hT
  let f (v : V) : T := ⟨c v, hc v⟩
  let H : SimpleGraph T :=
    { Adj := fun a b => a ≠ b ∧ ∃ q : G.Walk a.val b.val, q.length ≤ 2 * R + 1
      symm := ⟨by
        intro a b h
        obtain ⟨hne, q, hq⟩ := h
        exact ⟨hne.symm, q.reverse, by simpa using hq⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hreach (a b : T) (q : G.Walk a.val b.val) (hq : q.length ≤ 2 * R + 1) :
      H.Reachable a b := by
    by_cases hab : a = b
    · subst b; exact .rfl
    · exact (show H.Adj a b from ⟨hab, q, hq⟩).reachable
  have hstep {x y : V} (hxy : G.Adj x y) : H.Reachable (f x) (f y) := by
    apply hreach _ _ ((p x).reverse.append (hxy.toWalk.append (p y)))
    simp only [Walk.length_append, Walk.length_reverse, Adj.toWalk, Walk.length_cons, Walk.length_nil]
    have := hp x
    have := hp y
    omega
  have hmap {x y : V} (q : G.Walk x y) : H.Reachable (f x) (f y) := by
    induction q with
    | nil => exact .rfl
    | cons hxy q ih => exact (hstep hxy).trans ih
  have hcenters (a b : T) : H.Reachable a b := by
    have ha : H.Reachable a (f a.val) := hreach a (f a.val) (p a.val) (by have := hp a.val; omega)
    have hb : H.Reachable b (f b.val) := hreach b (f b.val) (p b.val) (by have := hp b.val; omega)
    exact ha.trans ((hmap (hG a.val b.val).some).trans hb.symm)
  intro x y
  obtain ⟨q, hq⟩ := (hcenters (f x) (f y)).exists_isPath
  obtain ⟨w, hw⟩ := witness_lift_walk (H := H) (G := G) (fun a : T => a.val) (2 * R + 1)
    (fun _ _ h => h.2) q
  have hlen : q.length ≤ t := by
    have h := hq.length_lt
    simp only [Fintype.card_coe] at h
    omega
  refine ⟨(p x).append (w.append (p y).reverse), ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  have hmul := Nat.mul_le_mul_right (2 * R + 1) hlen
  have := hp x
  have := hp y
  omega

private lemma witness_connected_enlargement (G : SimpleGraph V) (hG : G.Connected)
    (D : ℕ) (hD : ∀ x y, ∃ p : G.Walk x y, p.length ≤ D) (U : Finset V) :
    ∃ S : Finset V, U ⊆ S ∧ S.card ≤ (U.card + 1) * (D + 1) ∧
      (G.induce (↑S : Set V)).Connected := by
  classical
  let r : V := Classical.choice hG.nonempty
  choose p hp using hD r
  let F : Finset V := insert r U
  let S : Finset V := F.biUnion (fun v => (p v).support.toFinset)
  have hmem (v : V) (hv : v ∈ F) {w : V} (hw : w ∈ (p v).support) : w ∈ S :=
    Finset.mem_biUnion.mpr ⟨v, hv, List.mem_toFinset.mpr hw⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · intro v hv
    exact hmem v (Finset.mem_insert_of_mem hv) (p v).end_mem_support
  · have hpcard (v : V) : (p v).support.toFinset.card ≤ D + 1 := by
      have h := List.toFinset_card_le (p v).support
      rw [Walk.length_support] at h
      exact h.trans (Nat.add_le_add_right (hp v) 1)
    calc S.card ≤ ∑ v ∈ F, (p v).support.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ F, (D + 1) := Finset.sum_le_sum (fun v _ => hpcard v)
      _ = F.card * (D + 1) := by simp
      _ ≤ (U.card + 1) * (D + 1) := Nat.mul_le_mul_right _ (Finset.card_insert_le _ _)
  · apply G.induce_connected_of_patches r
      (hmem r (Finset.mem_insert_self _ _) (p r).start_mem_support)
    intro v hv
    obtain ⟨w, hw, hv⟩ := Finset.mem_biUnion.mp hv
    have hv' := List.mem_toFinset.mp hv
    refine ⟨{x | x ∈ (p w).support}, ?_, (p w).start_mem_support, hv', ?_⟩
    · intro x hx
      exact hmem w hw hx
    · exact (p w).connected_induce_support _ _

private lemma witness_cost_of_certificate [Finite V] (G : SimpleGraph V)
    (k : ℕ) (E : Finset (Sym2 V)) (hE : (↑E : Set (Sym2 V)) ⊆ G.edgeSet)
    (hbad : ∀ b : V → Bool, k ≤ (witnessBad E b).card)
    (S : Set V) (hS : ∀ e ∈ E, ∀ x ∈ e, x ∈ S) :
    k ≤ cost (G.induce S) := by
  classical
  obtain ⟨b, hb⟩ := exists_optimal (G.induce S)
  let b' : V → Bool := fun x => if hx : x ∈ S then b ⟨x, hx⟩ else false
  have hsub : (↑(witnessBad E b') : Set (Sym2 V)) ⊆
      Sym2.map (Subtype.val : S → V) '' (badGraph (G.induce S) b).edgeSet := by
    intro e he
    obtain ⟨he, hm⟩ := (mem_witnessBad E b' e).mp he
    induction e using Sym2.ind with
    | h x y =>
      have hx : x ∈ S := hS s(x, y) he x (by simp)
      have hy : y ∈ S := hS s(x, y) he y (by simp)
      have hxy : G.Adj x y := hE he
      have hmono : b ⟨x, hx⟩ = b ⟨y, hy⟩ := by
        have hm' := (witnessMono_pair b' x y).mp hm
        simpa [b', hx, hy] using hm'
      exact ⟨s((⟨x, hx⟩ : S), (⟨y, hy⟩ : S)), ⟨hxy, hmono⟩, rfl⟩
  have hc : (witnessBad E b').card ≤ defect (G.induce S) b := by
    have h := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset,
      sym2_ncard_image Subtype.val Subtype.val_injective] at h
    exact h
  exact (hbad b').trans (hc.trans_eq hb)

/-- A uniform order bound for connected cost witnesses under a bounded-radius cover. -/
def radiusWitnessBound (k t R : ℕ) : ℕ :=
  (2 * radiusEdgeBound k t R + 1) * (2 * R + t * (2 * R + 1) + 1)

/-- The bounded-radius witness with its explicit recursive order bound. -/
theorem bounded_radius_witness_explicit [Finite V] (k t R : ℕ)
    (G : SimpleGraph V) (hG : G.Connected) (hk : k ≤ cost G)
    (T : Finset V) (hcard : T.card ≤ t)
    (hT : ∀ v, ∃ s ∈ T, ∃ p : G.Walk v s, p.length ≤ R) :
    ∃ S : Set V, S.Finite ∧ S.ncard ≤ radiusWitnessBound k t R ∧
      (G.induce S).Connected ∧ k ≤ cost (G.induce S) := by
  classical
  obtain ⟨E, hE, hsize, hbad⟩ := witness_edge_certificate k t R G T hcard hT hk
  let U : Finset V := E.biUnion Sym2.toFinset
  have hU : U.card ≤ 2 * radiusEdgeBound k t R := by
    calc U.card ≤ ∑ e ∈ E, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum (fun e _ => witness_endpoints_card e)
      _ = 2 * E.card := by simp [Nat.mul_comm]
      _ ≤ 2 * radiusEdgeBound k t R := Nat.mul_le_mul_left _ hsize
  obtain ⟨S, hUS, hScard, hconn⟩ := witness_connected_enlargement G hG
    (2 * R + t * (2 * R + 1)) (witness_bounded_walks G hG T t R hcard hT) U
  refine ⟨S, S.finite_toSet, ?_, hconn, ?_⟩
  · rw [Set.ncard_coe_finset]
    exact hScard.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hU 1))
  · apply witness_cost_of_certificate G k E hE hbad (S : Set V)
    intro e he x hx
    exact hUS (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx⟩)

/-- A finite connected graph of cost at least `k`, covered by at most `t`
radius-`R` balls, contains a uniformly bounded connected induced graph of cost
at least `k`.  The bound does not depend on the graph or its vertex type.
No positivity assumption on `k` is needed. -/
theorem bounded_radius_witness (k t R : ℕ) :
    ∃ N : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      G.Connected → k ≤ cost G → ∀ T : Finset V, T.card ≤ t →
      (∀ v, ∃ s ∈ T, ∃ p : G.Walk v s, p.length ≤ R) →
      ∃ S : Set V, S.Finite ∧ S.ncard ≤ N ∧
        (G.induce S).Connected ∧ k ≤ cost (G.induce S) := by
  refine ⟨radiusWitnessBound k t R, ?_⟩
  intro V _ G hG hk T hcard hT
  exact bounded_radius_witness_explicit k t R G hG hk T hcard hT

end BipartiteProfile
