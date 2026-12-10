import Submission.DemandBasic

/-!
# Pairing short paths into requests

A greedy packing removes one admissible block of paths at a time. A same-host
path forms a singleton block, and two vertex-disjoint paths with the same
ordered pair of distinct endpoint hosts form a double block. At termination,
all remaining paths of any one type meet a single path of that type. Counting
support incidences along this path bounds the number of leftover edges.
-/

namespace Erdos184.Highmin
open SimpleGraph Finset

open scoped Classical in
/-- Requests and orphan edges partitioning the edges of `P`, with budgets on
endpoint multiplicity and the number of orphan edges. -/
structure ReqPack {V ι : Type*} {G : SimpleGraph V} (P : Finset (Stroke G)) (c : V → ι)
    (b loss : ℕ) where
  T : Finset (Req G)
  O : Finset (Sym2 V)
  ok : ∀ r ∈ T, r.ok c
  disj : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → Disjoint r.edges s.edges
  orphan_disj : Disjoint O (T.biUnion Req.edges)
  cover : O ∪ T.biUnion Req.edges = P.biUnion Stroke.edges
  endLoad : ∀ v, (T.filter (fun r => v ∈ r.ends)).card ≤ b
  card_le : T.card ≤ P.card
  orphan_le : O.card ≤ loss

namespace DemandPair

/-- A maximal disjoint packing of allowed nonempty blocks, recording the
unused elements as well. No finiteness assumption on the type of blocks. -/
private structure Packing {α β : Type*} [DecidableEq α] (P : Finset α) (block : β → Finset α)
    (allowed : β → Prop) where
  chosen : Finset β
  rest : Finset α
  valid : ∀ i ∈ chosen, allowed i
  separate : ∀ i ∈ chosen, ∀ j ∈ chosen, i ≠ j → Disjoint (block i) (block j)
  unused : Disjoint rest (chosen.biUnion block)
  partition : rest ∪ chosen.biUnion block = P
  stuck : ∀ i, allowed i → ¬ block i ⊆ rest

namespace Packing
variable {α β : Type*} [DecidableEq α] {P : Finset α} {block : β → Finset α} {allowed : β → Prop}
variable (M : Packing P block allowed)

private lemma rest_subset : M.rest ⊆ P :=
  calc M.rest ⊆ M.rest ∪ M.chosen.biUnion block := subset_union_left
       _ = P := M.partition

private lemma used_subset : M.chosen.biUnion block ⊆ P :=
  calc M.chosen.biUnion block ⊆ M.rest ∪ M.chosen.biUnion block := subset_union_right
       _ = P := M.partition

private lemma block_subset {i : β} (hi : i ∈ M.chosen) : block i ⊆ P :=
  (subset_biUnion_of_mem block hi).trans M.used_subset

/-- Choose one representative from the hit set for each block; since the blocks
are disjoint, the representatives are distinct. -/
private lemma card_le_of_hits (S : Finset β) (A : Finset α) (hS : S ⊆ M.chosen)
    (hit : ∀ i ∈ S, ∃ a ∈ A, a ∈ block i) : S.card ≤ A.card := by
  classical
  have pick (i : S) : ∃ a : A, a.val ∈ block i.val := by
    obtain ⟨a, ha, hai⟩ := hit i.val i.property
    exact ⟨⟨a, ha⟩, hai⟩
  choose f hf using pick
  refine card_le_card_of_injective (f := f) ?_
  intro i j he
  apply Subtype.ext
  by_contra hn
  apply Finset.disjoint_left.mp (M.separate _ (hS i.property) _ (hS j.property) hn) (hf i)
  rw [he]
  exact hf j

end Packing

/-- Remove an entire allowed block, and recurse on the strict subset left. -/
private theorem greedy {α β : Type*} [DecidableEq α] (P : Finset α) (block : β → Finset α)
    (allowed : β → Prop) (hne : ∀ i, (block i).Nonempty) :
    Nonempty (Packing P block allowed) := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : ∃ i, allowed i ∧ block i ⊆ P
    · obtain ⟨i, hi, hsub⟩ := h
      obtain ⟨M⟩ := ih (P \ block i) (sdiff_ssubset hsub (hne i))
      have hd : Disjoint (P \ block i) (block i) := sdiff_disjoint
      have apart (j) (hj : j ∈ M.chosen) : Disjoint (block i) (block j) :=
        (hd.mono_left (M.block_subset hj)).symm
      refine ⟨{ chosen := insert i M.chosen, rest := M.rest, valid := ?_, separate := ?_,
                unused := ?_, partition := ?_, stuck := M.stuck }⟩
      · exact (forall_mem_insert ..).mpr ⟨hi, M.valid⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with h | ha
        · subst a
          exact apart b ((mem_insert.mp hb).resolve_left hab.symm)
        rcases mem_insert.mp hb with h | hb
        · subst b
          exact (apart a ha).symm
        · exact M.separate a ha b hb hab
      · rw [biUnion_insert, disjoint_union_right]
        exact ⟨hd.mono_left M.rest_subset, M.unused⟩
      · rw [biUnion_insert, Finset.union_left_comm, M.partition, union_sdiff_of_subset hsub]
    · exact ⟨⟨∅, P, by simp, by simp, by simp, by simp, fun i hi hs => h ⟨i, hi, hs⟩⟩⟩

variable {V ι : Type*} {G : SimpleGraph V}

open scoped Classical in
private noncomputable def pieces : Req G → Finset (Stroke G)
  | .single p => {p}
  | .double p q => {p, q}

private lemma pieces_nonempty (r : Req G) : (pieces r).Nonempty := by
  classical
  cases r <;> simp [pieces]

open scoped Classical in
private lemma pieces_edges (r : Req G) : (pieces r).biUnion Stroke.edges = r.edges := by
  cases r <;> simp [pieces, Req.edges]

open scoped Classical in
private lemma pieces_ends (r : Req G) : (pieces r).biUnion Stroke.ends = r.ends := by
  cases r <;> simp [pieces, Req.ends]

private def allowedReq (c : V → ι) : Req G → Prop
  | .single p => c p.s = c p.t
  | .double p q => c p.s ≠ c p.t ∧ (Req.double p q).ok c

private lemma allowed_ok {c : V → ι} {r : Req G} (hr : allowedReq c r) : r.ok c := by
  cases r with
  | single p => exact hr
  | double p q => exact hr.2

open scoped Classical in
private abbrev Matching (P : Finset (Stroke G)) (c : V → ι) := Packing P pieces (allowedReq c)

private theorem matching_exists (P : Finset (Stroke G)) (c : V → ι) : Nonempty (Matching P c) := by
  classical
  exact greedy P pieces (allowedReq c) pieces_nonempty

private lemma disjoint_unions {α γ : Type*} [DecidableEq γ] {P A B : Finset α} (f : α → Finset γ)
    (hd : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (f a) (f b))
    (hA : A ⊆ P) (hB : B ⊆ P) (hab : Disjoint A B) :
    Disjoint (A.biUnion f) (B.biUnion f) :=
  (disjoint_biUnion_left ..).mpr fun a ha => (disjoint_biUnion_right ..).mpr fun b hb =>
    hd a (hA ha) b (hB hb) (hab.forall_ne_finset ha hb)

private def hostPair (c : V → ι) (p : Stroke G) := (c p.s, c p.t)

namespace Matching
variable {P : Finset (Stroke G)} {c : V → ι} (M : Matching P c)

open scoped Classical in
private lemma diff_hosts {p : Stroke G} (hp : p ∈ M.rest) : c p.s ≠ c p.t :=
  fun h => M.stuck (.single p) h (by simpa [pieces] using hp)

open scoped Classical in
/-- Same-host paths cannot be in a double or in the remainder. -/
private lemma single_iff (p : Stroke G) : Req.single p ∈ M.chosen ↔ p ∈ P ∧ c p.s = c p.t := by
  constructor
  · intro h
    exact ⟨M.block_subset h (mem_singleton_self p), M.valid _ h⟩
  · rintro ⟨hp, he⟩
    obtain h | h := mem_union.mp (M.partition.symm ▸ hp)
    · exact (M.diff_hosts h he).elim
    obtain ⟨r, hr, hpr⟩ := mem_biUnion.mp h
    cases r with
    | single a =>
      obtain rfl : p = a := mem_singleton.mp hpr
      exact hr
    | double a b =>
      obtain ⟨hne, h₁, h₂, _⟩ := M.valid _ hr
      rcases (show p = a ∨ p = b by simpa [pieces] using hpr) with rfl | rfl
      · exact (hne he).elim
      · exact (hne (h₁.trans (he.trans h₂.symm))).elim

open scoped Classical in
/-- Otherwise these two orphans would themselves be an admissible double. -/
private lemma intersect {p q : Stroke G} (hp : p ∈ M.rest) (hq : q ∈ M.rest)
    (h : hostPair c p = hostPair c q) : ¬ Disjoint p.vert q.vert :=
  fun hd => M.stuck (.double p q) ⟨M.diff_hosts hp, congrArg Prod.fst h, congrArg Prod.snd h, hd⟩
    (insert_subset hp (singleton_subset_iff.mpr hq))

open scoped Classical in
/-- In a nonempty orphan fiber, the vertices of one orphan hit the entire fiber. -/
private lemma fiber_le {L d : ℕ} (hlen : ∀ p ∈ P, p.walk.length ≤ L)
    (hsupp : ∀ v, (P.filter (fun p => v ∈ p.vert)).card ≤ d) (k : ι × ι) :
    (M.rest.filter (fun p => hostPair c p = k)).card ≤ (L + 1) * d := by
  let F := M.rest.filter (fun p => hostPair c p = k)
  change F.card ≤ _
  obtain h | ⟨p, hp⟩ := F.eq_empty_or_nonempty
  · simp [h]
  have ⟨hpR, hpk⟩ := mem_filter.mp hp
  have cover : F ⊆ p.vert.biUnion (fun v => P.filter (fun q => v ∈ q.vert)) := by
    intro q hq
    obtain ⟨hqR, hqk⟩ := mem_filter.mp hq
    obtain ⟨v, hvp, hvq⟩ := Finset.not_disjoint_iff.mp (M.intersect hpR hqR (hpk.trans hqk.symm))
    exact mem_biUnion.mpr ⟨v, hvp, mem_filter.mpr ⟨M.rest_subset hqR, hvq⟩⟩
  calc
    F.card ≤ _ := card_le_card cover
    _ ≤ p.vert.card * d := card_biUnion_le_card_mul _ _ _ fun v _ => hsupp v
    _ ≤ (L + 1) * d := Nat.mul_le_mul_right _ (by
      rw [p.vert_card]
      exact Nat.add_le_add_right (hlen p (M.rest_subset hpR)) 1)

open scoped Classical in
private lemma orphan_edges_le {L d : ℕ} (H : Finset ι)
    (hlen : ∀ p ∈ P, p.walk.length ≤ L) (hhost : ∀ p ∈ P, c p.s ∈ H ∧ c p.t ∈ H)
    (hsupp : ∀ v, (P.filter (fun p => v ∈ p.vert)).card ≤ d) :
    (M.rest.biUnion Stroke.edges).card ≤ H.card ^ 2 * (L + 1) ^ 2 * d := by
  have hosts (p) (hp : p ∈ M.rest) : hostPair c p ∈ H ×ˢ H :=
    mem_product.mpr (hhost _ (M.rest_subset hp))
  have hrest : M.rest.card ≤ ((L + 1) * d) * (H ×ˢ H).card :=
    card_le_mul_card_image_of_maps_to hosts _ fun k _ => M.fiber_le hlen hsupp k
  calc
    (M.rest.biUnion Stroke.edges).card ≤ M.rest.card * (L + 1) :=
      card_biUnion_le_card_mul _ _ _ fun p hp => by
        rw [p.edges_card]
        exact (hlen p (M.rest_subset hp)).trans (Nat.le_succ L)
    _ ≤ (((L + 1) * d) * (H ×ˢ H).card) * (L + 1) := Nat.mul_le_mul_right _ hrest
    _ = _ := by rw [card_product, pow_two, pow_two]; ac_rfl

end Matching
end DemandPair

section
open DemandPair
variable {V ι : Type*} {G : SimpleGraph V} {L d b : ℕ}
variable (P : Finset (Stroke G)) (c : V → ι) (H : Finset ι)
  (hlen : ∀ p ∈ P, p.walk.length ≤ L)
  (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p.edges q.edges)
  (hhost : ∀ p ∈ P, c p.s ∈ H ∧ c p.t ∈ H)
  (hsupp : open scoped Classical in ∀ v, (P.filter (fun p => v ∈ p.vert)).card ≤ d)
  (hend : open scoped Classical in ∀ v, (P.filter (fun p => v ∈ p.ends)).card ≤ b)
include hlen hdisj hhost hsupp hend

/-- The pairing construction, with an exact characterization of its single requests. -/
theorem pair_requests_with_singles :
    ∃ K : ReqPack P c b (H.card ^ 2 * (L + 1) ^ 2 * d),
      ∀ p, Req.single p ∈ K.T ↔ p ∈ P ∧ c p.s = c p.t := by
  classical
  obtain ⟨M⟩ := matching_exists P c
  refine ⟨{ T := M.chosen
            O := M.rest.biUnion Stroke.edges
            ok := fun r hr => allowed_ok (M.valid r hr)
            disj := ?_
            orphan_disj := ?_
            cover := ?_
            endLoad := ?_
            card_le := ?_
            orphan_le := M.orphan_edges_le H hlen hhost hsupp }, M.single_iff⟩
  · intro r hr s hs hne
    simpa only [pieces_edges] using disjoint_unions Stroke.edges hdisj
      (M.block_subset hr) (M.block_subset hs) (M.separate r hr s hs hne)
  · simpa only [biUnion_biUnion, pieces_edges] using disjoint_unions Stroke.edges hdisj
      M.rest_subset M.used_subset M.unused
  · simpa only [union_biUnion, biUnion_biUnion, pieces_edges] using
      congrArg (fun S : Finset (Stroke G) => S.biUnion Stroke.edges) M.partition
  · intro v
    apply le_trans ?_ (hend v)
    refine M.card_le_of_hits _ _ (filter_subset ..) ?_
    intro r hr
    obtain ⟨hr, hv⟩ := mem_filter.mp hr
    rw [← pieces_ends r] at hv
    obtain ⟨p, hp, he⟩ := mem_biUnion.mp hv
    exact ⟨p, mem_filter.mpr ⟨M.block_subset hr hp, he⟩, hp⟩
  · refine M.card_le_of_hits _ _ Subset.rfl ?_
    intro r hr
    obtain ⟨p, hp⟩ := pieces_nonempty r
    exact ⟨p, M.block_subset hr hp, hp⟩

/-- Pack short paths by their ordered endpoint hosts. Each request uses either
one same-host path or two vertex-disjoint paths of the same distinct-host type.
The unpacked edges cost at most `|H|² (L + 1)² d`, without increasing end load. -/
theorem pair_requests : Nonempty (ReqPack P c b (H.card ^ 2 * (L + 1) ^ 2 * d)) := by
  obtain ⟨K, _⟩ := pair_requests_with_singles P c H hlen hdisj hhost hsupp hend
  exact ⟨K⟩

end
end Erdos184.Highmin
