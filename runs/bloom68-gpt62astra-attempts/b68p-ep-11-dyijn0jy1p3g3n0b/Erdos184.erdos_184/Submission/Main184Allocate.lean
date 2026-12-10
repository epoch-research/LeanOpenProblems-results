import Submission.Find184
import Submission.JourneySeal184

/-! # Allocating return links across all retained main paths

Keep the ordered core pair attached to every selected channel. A journey
uses each pair at most once, so the number of words blocked in one pair
is at most the number of paths already processed, not the total number of
links in their journeys.
-/

namespace EG184.Routing.MainPaths

variable {I V : Type*}

open scoped Classical in
/-- Forget the tags only after restricting to the requested pair. -/
private noncomputable def blocked (A : Finset ((I × I) × List V)) (ij : I × I) : Finset (List V) :=
  (A.filter fun z ↦ ij = z.1).image Prod.snd

private theorem mem_blocked {A : Finset ((I × I) × List V)} {z : (I × I) × List V} (hz : z ∈ A) :
    z.2 ∈ blocked A z.1 := by
  classical
  exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩, rfl⟩

open scoped Classical in
private theorem card_blocked_le (A : Finset ((I × I) × List V)) (ij : I × I) :
    (blocked A ij).card ≤ (A.val.map Prod.fst).count ij := by
  rw [Multiset.count_map]
  exact Finset.card_image_le

variable [Fintype I]

/-- The raw-edge and terminal accounts for one job per processed path.
`A` contains exactly the typed links chosen for those jobs. -/
structure Allocation (C : I → Finset V) (B : Batch I V) (lab : V → Label)
    (P : Multiset (Colored V)) (J : Multiset (Job I V)) (A : Finset ((I × I) × List V)) : Prop where
  packed : ∀ z ∈ A, z.2 ∈ B z.1
  perPair : open scoped Classical in ∀ ij, (A.val.map Prod.fst).count ij ≤ P.card
  ready : ∀ j ∈ J, Ready C lab j
  size : J.card = P.card
  edges : labor J = coloredSum P + wordSum (A.val.map Prod.snd)
  tips : bills J ≤ coloredEnds P + (A.val.map Prod.snd).bind ends

/-- Select journeys against the current blocked family and seal them into
ready jobs. The disjoint union retains every chosen word with its tag. -/
theorem allocate {s : ℕ} (hs : 2 ≤ s) {U bad : Finset V} {E : Finset (Sym2 V)}
    {C : I → Finset V} {H : I → Col → Finset (Sym2 V)} {B : Batch I V} {lab : V → Label}
    (hlo : s^1000 ≤ U.card) (hI : Fintype.card I ≤ s^2)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (pack : Packed C E U B bad s)
    (ports : Ports B lab U.card) (P : Multiset (Colored V))
    (hp : ∀ cp ∈ P, Clean (mainNet E C H B bad) lab cp ∧ terminalIn (scope C) cp.2)
    (hn : P.card ≤ 3 * U.card) : ∃ J A, Allocation C B lab P J A := by
  classical
  induction P using Multiset.induction with
  | empty =>
    refine ⟨0, ∅, ?_⟩
    constructor <;> simp [labor, bills, coloredSum, coloredEnds, wordSum]
  | cons cp P ih =>
    obtain ⟨⟨hc, ht⟩, hP⟩ := Multiset.forall_mem_cons.mp hp
    have nP : P.card ≤ 3 * U.card := (Multiset.card_le_card (Multiset.le_cons_self P cp)).trans hn
    obtain ⟨J, A, old⟩ := ih hP nP
    obtain ⟨r, hj, links, tags⟩ := find_journey_of_large hs U E C B bad lab hlo hI hd pack ports
      H cp hc ht (blocked A) (fun ij ↦ (card_blocked_le A ij).trans ((old.perPair ij).trans nP))
    obtain ⟨j, ready, raw, tips⟩ := job_of_journey hd hc hj
    let T : Finset ((I × I) × List V) :=
      ⟨taggedLinks r, Multiset.coe_nodup.mpr (List.Nodup.of_map Prod.fst tags)⟩
    have once : (T.val.map Prod.fst).Nodup := Multiset.coe_nodup.mpr tags
    have sep : Disjoint T A := Finset.disjoint_left.mpr fun z hz ha ↦
      (links z hz).2 (mem_blocked ha)
    have words : (T.disjUnion A sep).val.map Prod.snd = linkWords r + A.val.map Prod.snd :=
      Multiset.map_add Prod.snd T.val A.val
    refine ⟨j ::ₘ J, T.disjUnion A sep, ?_⟩
    constructor
    · intro z hz
      exact (Finset.mem_disjUnion.mp hz).elim (fun h ↦ (links z h).1) (old.packed z)
    · intro ij
      have one := Multiset.nodup_iff_count_le_one.mp once ij
      have prev := old.perPair ij
      simp only [Finset.disjUnion_val, Multiset.map_add, Multiset.count_add, Multiset.card_cons]
      exact (Nat.add_le_add one prev).trans_eq (Nat.add_comm 1 _)
    · exact Multiset.forall_mem_cons.mpr ⟨ready, old.ready⟩
    · simp only [Multiset.card_cons, old.size]
    · simp only [words, labor, coloredSum, Multiset.cons_bind]
      change j.raw + labor J = (wordEdges cp.2 + coloredSum P) + wordSum (linkWords r + A.val.map Prod.snd)
      rw [raw, old.edges, show wordSum (linkWords r + A.val.map Prod.snd) =
        wordSum (linkWords r) + wordSum (A.val.map Prod.snd) from Multiset.add_bind ..]
      ac_rfl
    · simp only [words, Multiset.add_bind, bills, coloredEnds, Multiset.cons_bind]
      change j.tips + bills J ≤ (ends cp.2 + coloredEnds P) + ((linkWords r).bind ends + _)
      exact (add_le_add tips old.tips).trans_eq (by ac_rfl)

end EG184.Routing.MainPaths
