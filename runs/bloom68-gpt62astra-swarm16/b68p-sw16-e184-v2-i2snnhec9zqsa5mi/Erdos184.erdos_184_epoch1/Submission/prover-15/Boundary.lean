import Submission.BoundaryPair
import Submission.PackedPath

/-! # Chopping and pairing a weak boundary path partition -/
namespace Erdos184.Boundary
open SimpleGraph
open scoped Classical
variable {V τ : Type*} {G : SimpleGraph V}

noncomputable def pEdges (P : PackedPath G) : Finset (Sym2 V) := P.walk.edges.toFinset

@[simp] lemma mem_pEdges (P : PackedPath G) {e : Sym2 V} : e ∈ pEdges P ↔ e ∈ P.walk.edgeSet :=
  List.mem_toFinset

@[simp] lemma card_pEdges (P : PackedPath G) : (pEdges P).card = P.walk.length := by
  rw [pEdges, List.toFinset_card_of_nodup P.isPath.isTrail.edges_nodup, Walk.length_edges]

lemma split_to_len (L : ℕ) (hL : 0 < L) (P : PackedPath G) :
    ∃ t : Finset (PackedPath G),
      (t : Set (PackedPath G)).PairwiseDisjoint pEdges ∧ t.biUnion pEdges = pEdges P ∧
      (∀ p ∈ t, p.walk.length ≤ L) ∧ t.card * L ≤ P.walk.length + L := by
  classical
  generalize hn : P.walk.length = n
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases h : n ≤ L
    · exact ⟨{P}, by simp, by simp, by simpa [hn], by simp⟩
    have hlen : L < P.walk.length := by omega
    have hp : (P.walk.take L).length = L := by simp [Walk.take_length, hlen.le]
    have hq : (P.walk.drop L).length = P.walk.length - L := by simp
    let p : PackedPath G := ⟨P.src, P.walk.getVert L, P.walk.take L, P.isPath.take _, by rwa [hp]⟩
    let q : PackedPath G := ⟨P.walk.getVert L, P.dst, P.walk.drop L, P.isPath.drop _, by omega⟩
    have hp' : p.walk.length = L := hp
    have hq' : q.walk.length = P.walk.length - L := hq
    obtain ⟨ts,htsU,htsE,htsL,htsK⟩ := ih q.walk.length (by omega) q rfl
    have hu : pEdges p ∪ pEdges q = pEdges P := by
      rw [pEdges, pEdges, ← List.toFinset_append, ← Walk.edges_append]
      change ((P.walk.take L).append (P.walk.drop L)).edges.toFinset = _
      rw [Walk.append_take_drop_eq]
      rfl
    have hdis : Disjoint (pEdges p) (pEdges q) := by
      have trail : (p.walk.append q.walk).IsTrail := by
        change ((P.walk.take L).append (P.walk.drop L)).IsTrail
        rw [Walk.append_take_drop_eq]
        exact P.isPath.isTrail
      have dd := (Walk.isTrail_append p.walk q.walk).mp trail |>.2.2
      apply Finset.disjoint_left.mpr
      intro e he he'
      exact dd (List.mem_toFinset.mp he) (List.mem_toFinset.mp he')
    have ht (t) (ht' : t ∈ ts) : Disjoint (pEdges p) (pEdges t) :=
      hdis.mono_right (htsE ▸ Finset.subset_biUnion_of_mem pEdges ht')
    refine ⟨insert p ts, ?_, by simp [htsE,hu], ?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
      · exact (hab rfl).elim
      · exact ht b hb
      · exact (ht a ha).symm
      · exact htsU ha hb hab
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hp'.le
      · exact htsL a ha
    · have c := Nat.mul_le_mul_right L (Finset.card_insert_le p ts)
      rw [Nat.add_mul, one_mul] at c
      omega

lemma chop (L : ℕ) (hL : 0 < L) (D : Finset (PackedPath G))
    (hd : (D : Set (PackedPath G)).PairwiseDisjoint pEdges) :
    ∃ F : Finset (PackedPath G),
      (F : Set (PackedPath G)).PairwiseDisjoint pEdges ∧ F.biUnion pEdges = D.biUnion pEdges ∧
      (∀ p ∈ F, p.walk.length ≤ L) ∧ F.card ≤ D.card + (D.biUnion pEdges).card / L := by
  classical
  choose t td te ts tc using split_to_len (G := G) L hL
  let F := D.biUnion t
  have sub {p q : PackedPath G} (h : p ∈ t q) : pEdges p ⊆ pEdges q := te q ▸ Finset.subset_biUnion_of_mem pEdges h
  refine ⟨F,?_,?_,?_,?_⟩
  · intro p hp r hr hne
    obtain ⟨q,hq,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨b,hb,hr⟩ := Finset.mem_biUnion.mp hr
    by_cases h : q=b
    · subst b; exact td _ hp hr hne
    · exact (hd hq hb h).mono (sub hp) (sub hr)
  · ext e
    simp only [F,Finset.mem_biUnion]
    constructor
    · rintro ⟨p,⟨q,hq,hp⟩,he⟩
      exact ⟨q,hq,sub hp he⟩
    · rintro ⟨q,hq,he⟩
      rw [← te q] at he
      obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp he
      exact ⟨p,⟨q,hq,hp⟩,he⟩
  · intro p hp
    obtain ⟨q,hq,hp⟩ := Finset.mem_biUnion.mp hp
    exact ts q p hp
  · have cm : F.card * L ≤ (D.biUnion pEdges).card + D.card * L := calc
      _ ≤ (∑ p ∈ D, (t p).card) * L := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ p ∈ D, (t p).card * L := Finset.sum_mul _ _ _
      _ ≤ ∑ p ∈ D, (p.walk.length + L) := Finset.sum_le_sum fun p _ => tc p
      _ = _ := by rw [Finset.sum_add_distrib, Finset.card_biUnion hd]; simp
    have cd := (Nat.le_div_iff_mul_le hL).mpr cm
    rwa [Nat.add_mul_div_right _ _ hL, Nat.add_comm] at cd

lemma vertex_load [Fintype V] (F : Finset (PackedPath G))
    (hd : (F : Set (PackedPath G)).PairwiseDisjoint pEdges) (v : V) :
    (F.filter (fun p => v ∈ p.walk.support)).card ≤ G.degree v := by
  classical
  let S := F.filter (fun p => v ∈ p.walk.support)
  have ex (p : S) : ∃ e ∈ pEdges p.val, v ∈ e := by
    obtain ⟨e,he,he'⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Walk.not_nil_iff_lt_length.mpr p.val.pos)).mp
      (by exact (Finset.mem_filter.mp p.prop).2)
    exact ⟨e, List.mem_toFinset.mpr he, he'⟩
  let f (p : S) : G.incidenceFinset v := ⟨(ex p).choose, by
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨p.val.walk.edges_subset_edgeSet ((mem_pEdges p.val).mp (ex p).choose_spec.1), (ex p).choose_spec.2⟩⟩
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    by_contra ne
    apply Finset.disjoint_left.mp (hd (Finset.mem_filter.mp x.prop).1 (Finset.mem_filter.mp y.prop).1 ne) (ex x).choose_spec.1
    have hh : (ex x).choose = (ex y).choose := congrArg Subtype.val h
    rw [hh]
    exact (ex y).choose_spec.1
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe, Fintype.card_coe, card_incidenceFinset_eq_degree] at h
  exact h

noncomputable def supp (P : PackedPath G) : Finset V := P.walk.support.toFinset

def compatible (tag : V → τ) (p q : PackedPath G) : Prop :=
  (tag p.src, tag p.dst) = (tag q.src, tag q.dst) ∧ Disjoint (supp p) (supp q)

lemma pairwiseEdges_iff (t : Finset (PackedPath G)) :
    (t : Set _).PairwiseDisjoint (pEdges (G := G)) ↔
      (t : Set (PackedPath G)).PairwiseDisjoint (fun p => p.walk.edgeSet) := by
  constructor
  · intro h a ha b hb ne
    apply Set.disjoint_left.mpr
    intro e he he'
    exact Finset.disjoint_left.mp (h ha hb ne) ((mem_pEdges a).mpr he) ((mem_pEdges b).mpr he')
  · intro h a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact Set.disjoint_left.mp (h ha hb ne) ((mem_pEdges a).mp he) ((mem_pEdges b).mp he')

lemma coverEdges_iff [Fintype V] (t : Finset (PackedPath G)) :
    t.biUnion pEdges = G.edgeFinset ↔ (⋃ p ∈ t, p.walk.edgeSet) = G.edgeSet := by
  constructor
  · intro h
    ext e
    change (e ∈ ⋃ p ∈ t, p.walk.edgeSet) ↔ _
    rw [← SimpleGraph.mem_edgeFinset, ← h]
    simp only [Set.mem_iUnion, Finset.mem_biUnion, mem_pEdges, exists_prop]
  · intro h
    ext e
    rw [SimpleGraph.mem_edgeFinset, ← h]
    simp only [Set.mem_iUnion, Finset.mem_biUnion, mem_pEdges, exists_prop]

/-- Prepare the weak boundary for routing. -/
theorem prepare [Fintype V] (G : SimpleGraph V) (tag : V → τ) (L Δ : ℕ)
    (hL : 0 < L) (hΔ : ∀ v, G.degree v ≤ Δ) (D : Finset (PackedPath G))
    (hd : (D : Set (PackedPath G)).PairwiseDisjoint (fun p => p.walk.edgeSet))
    (cov : (⋃ p ∈ D, p.walk.edgeSet) = G.edgeSet) :
    ∃ F : Finset (PackedPath G),
      (F : Set (PackedPath G)).PairwiseDisjoint (fun p => p.walk.edgeSet) ∧
      (⋃ p ∈ F, p.walk.edgeSet) = G.edgeSet ∧ F.card ≤ D.card + G.edgeFinset.card / L ∧
      (∀ p ∈ F, p.walk.length ≤ L) ∧ (∀ v, (F.filter (fun p => v ∈ p.walk.support)).card ≤ G.degree v) ∧
      ∃ Q : Pairing F (compatible tag),
        (Q.rest.biUnion pEdges).card ≤ (Finset.univ.image tag).card ^ 2 * (L+1) * Δ * L := by
  classical
  letI : DecidableEq (τ × τ) := Classical.decEq _
  have cov' := (coverEdges_iff _).mpr cov
  obtain ⟨F, hF, covF, short, hFC⟩ := chop L hL D ((pairwiseEdges_iff _).mpr hd)
  have hV := vertex_load F hF
  obtain ⟨Q⟩ := pairing_exists F (compatible (G := G) tag)
  refine ⟨F,(pairwiseEdges_iff _).mp hF,(coverEdges_iff _).mp (covF.trans cov'), by rwa [cov'] at hFC,short,hV, Q, ?_⟩
  let tg : PackedPath G → τ × τ := fun p => (tag p.src, tag p.dst)
  have nemp (p : PackedPath G) (_ : p ∈ F) : (supp p).Nonempty :=
    ⟨p.src,List.mem_toFinset.mpr p.walk.start_mem_support⟩
  have ss (p : PackedPath G) (hp : p ∈ F) : (supp p).card ≤ L+1 := by
    simp [supp, List.toFinset_card_of_nodup p.isPath.support_nodup, Nat.succ_le_succ (short _ hp)]
  have ld (v : V) : (F.filter (fun p => v ∈ supp p)).card ≤ Δ := by
    simpa only [supp,List.mem_toFinset] using (hV v).trans (hΔ v)
  have hrest := rest_card_le F tg supp (L+1) Δ nemp ss ld Q
  have si : F.image tg ⊆ (Finset.univ.image tag) ×ˢ (Finset.univ.image tag) := by
    intro c hc
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p.src),Finset.mem_image_of_mem _ (Finset.mem_univ p.dst)⟩
  have cc : (F.image tg).card ≤ (Finset.univ.image tag).card ^ 2 := by
    simpa only [Finset.card_product,pow_two] using Finset.card_le_card si
  calc
    _ ≤ ∑ p ∈ Q.rest, (pEdges p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Q.rest, L := Finset.sum_le_sum fun p hp => by simpa using short p (Q.rest_subset hp)
    _ = Q.rest.card * L := by simp
    _ ≤ _ := Nat.mul_le_mul_right L <| hrest.trans <| Nat.mul_le_mul_right Δ (Nat.mul_le_mul_right (L+1) cc)

end Erdos184.Boundary
