import Submission.EarPackDefs
import Submission.BatchRing

/-! # Packing a tagged family of short ears

Partition each tag class into small matching batches. Append the batch plans within
classes and then across classes. Edges and endpoint counts are sums over the original
indices: ears with the same edge or endpoint are not identified.
-/

namespace EG.EarPlan

open Finset

universe u c i j
variable {V : Type u} {C : Type c} {I : Type i} {T : Type j}

private abbrev inputEdges (S : Finset I) (A : I → Segment V) : Multiset (Sym2 V) :=
  ∑ i ∈ S, (↑(A i).edges : Multiset (Sym2 V))

private def HasPlan [DecidableEq V] (K : C → Finset V) (R : ℕ) (E : Multiset (Sym2 V))
    (k n : ℕ) (L : V → ℕ) : Prop :=
  ∃ p : EarPlan V C, OK K R p ∧ p.edges = E ∧ p.cost ≤ k ∧ p.jobs ≤ n ∧ ∀ v, p.load v ≤ L v

/-- Combine plans without imposing disjointness between their edge multisets. -/
private theorem collect [DecidableEq V] {K : C → Finset V} {R : ℕ} (S : Finset T)
    (E : T → Multiset (Sym2 V)) (k n : T → ℕ) (L : T → V → ℕ)
    (h : ∀ t ∈ S, HasPlan K R (E t) (k t) (n t) (L t)) :
    HasPlan K R (∑ t ∈ S, E t) (∑ t ∈ S, k t) (∑ t ∈ S, n t) (fun v => ∑ t ∈ S, L t v) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨empty, ok_empty .., by simp, by simp, by simp, by simp⟩
  | @insert t S ht ih =>
    obtain ⟨p, hp, he, hk, hn, hl⟩ := h t (mem_insert_self ..)
    obtain ⟨q, hq, he', hk', hn', hl'⟩ := ih (fun a ha => h a (mem_insert_of_mem ha))
    refine ⟨p.append q, hp.append hq, ?_, ?_, ?_, ?_⟩
    · rw [edges_append, he, he', sum_insert ht]
    · simpa only [cost_append, sum_insert ht] using add_le_add hk hk'
    · simpa only [jobs_append, sum_insert ht] using add_le_add hn hn'
    · intro v
      simpa only [load_append, sum_insert ht] using add_le_add (hl v) (hl' v)

private theorem endCount_as_sum [DecidableEq V] (S : Finset I) (A : I → Segment V) (v : V) :
    EarExtract.endCount S A v = ∑ i ∈ S,
      ((if (A i).src = v then 1 else 0) + (if (A i).dst = v then 1 else 0)) := by
  simp only [EarExtract.endCount, card_filter, sum_add_distrib]

private theorem sum_parts [DecidableEq I] {M : Type*} [AddCommMonoid M] {S : Finset I}
    (P : Finpartition S) (g : I → M) : (∑ b ∈ P.parts, ∑ i ∈ b, g i) = ∑ i ∈ S, g i := calc
  _ = ∑ i ∈ P.parts.biUnion id, g i := (sum_biUnion P.disjoint).symm
  _ = _ := by rw [P.biUnion_parts]

/-- One matching batch, keeping the cyclic load certificate (not counting paid edges as jobs). -/
private theorem pack_batch [DecidableEq V] (K : C → Finset V) (c d : C) (S : Finset I)
    (A : I → Segment V) {R : ℕ} (hcap : S.card ≤ R)
    (hs : ∀ i ∈ S, (A i).Short)
    (hm : (S : Set I).Pairwise (fun i j => Disjoint (A i).support (A j).support))
    (hd : ∀ i ∈ S, (A i).src ∈ K c ∧ (A i).dst ∈ K d) :
    HasPlan K R (inputEdges S A) 4 S.card (EarExtract.endCount S A) := by
  classical
  let B := S.toList.map A
  let p : EarPlan V C := ⟨BatchRing.rings c d B, BatchRing.leftovers c d B⟩
  have h : BatchRing.Spec K c d B p.rings p.paid := BatchRing.pack_finset K c d S A hs hm hd
  have hu : BatchRing.used c d B.length ≤ S.card :=
    (BatchRing.used_le c d B.length).trans_eq (by simp [B])
  refine ⟨p, ⟨h.good, fun _ hr => (h.n_eq hr).le.trans (hu.trans hcap), h.legal⟩,
    h.edges.trans (BatchRing.edges_toList S A), h.budget, h.request_count.le.trans hu, ?_⟩
  intro v
  simpa only [load, B, List.map_map, Function.comp_def, BatchRing.count_map_toList,
    EarExtract.endCount] using h.sum_endpoint_load v

/-- The color classes from `EarColor.partition` are actual disjoint parts of the index set. -/
private theorem pack_class [DecidableEq V] (K : C → Finset V) (c d : C) (S : Finset I)
    (A : I → Segment V) {F R : ℕ} (hF : 0 < F) (hR : 0 < R)
    (ha : ∀ i ∈ S, (A i).Short ∧ (A i).src ∈ K c ∧ (A i).dst ∈ K d)
    (hconf : ∀ i ∈ S, (EarColor.conflicts S (fun j => (A j).support) i).card ≤ F) :
    HasPlan K R (inputEdges S A) (4 * (F + S.card / R)) S.card (EarExtract.endCount S A) := by
  classical
  obtain ⟨P, hP, hnum⟩ := EarColor.partition S _ hF hR hconf
  have hb (b : Finset I) (h : b ∈ P.parts) :
      HasPlan K R (inputEdges b A) 4 b.card (EarExtract.endCount b A) :=
    pack_batch K c d b A (hP b h).1 (fun i hi => (ha i (P.subset h hi)).1)
      (hP b h).2 (fun i hi => (ha i (P.subset h hi)).2)
  obtain ⟨p, hp, he, hk, hn, hl⟩ := collect P.parts (fun b => inputEdges b A) (fun _ => 4)
    card (fun b => EarExtract.endCount b A) hb
  refine ⟨p, hp, he.trans (sum_parts P _), ?_, hn.trans_eq P.sum_card_parts, ?_⟩
  · calc
      p.cost ≤ P.parts.card * 4 := by simpa using hk
      _ ≤ 4 * (F + S.card / R) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 4 hnum
  · intro v
    apply (hl v).trans_eq
    simp only [endCount_as_sum, sum_parts]

/-- Pack each ordered tag class separately, charging the sum of the class floor quotients
against a single quotient of the total number of input ears. -/
theorem packInstance [DecidableEq V] [DecidableEq T] (K : C → Finset V) (I₀ : Finset I)
    (A : I → Segment V) (T₀ : Finset T) (tag : I → T) (l r : T → C) (f : T → ℕ) (R : ℕ) :
    PackInstance K I₀ A T₀ tag l r f R := by
  classical
  intro hR hf htag ha hconf
  let S := classSet I₀ tag
  have one (t : T) (ht : t ∈ T₀) : HasPlan K R (inputEdges (S t) A)
      (4 * (f t + (S t).card / R)) (S t).card (EarExtract.endCount (S t) A) := by
    apply pack_class K (l t) (r t) (S t) A (hf t ht) hR _ (hconf t ht)
    intro i hi
    obtain ⟨hi₀, hit⟩ := (mem_filter.mp hi : i ∈ I₀ ∧ tag i = t)
    simpa only [hit] using ha i hi₀
  obtain ⟨p, hp, he, hk, hn, hl⟩ := collect T₀ (fun t => inputEdges (S t) A)
    (fun t => 4 * (f t + (S t).card / R)) (fun t => (S t).card) (fun t => EarExtract.endCount (S t) A) one
  have hcard : (∑ t ∈ T₀, (S t).card) = I₀.card :=
    (card_eq_sum_card_fiberwise (f := tag) (s := I₀) (t := T₀) htag).symm
  have hfloor : (∑ t ∈ T₀, (S t).card / R) ≤ I₀.card / R := by
    apply (Nat.le_div_iff_mul_le hR).2
    rw [sum_mul, ← hcard]
    exact sum_le_sum fun _ _ => Nat.div_mul_le_self ..
  refine ⟨p, hp, he.trans (sum_fiberwise_of_maps_to htag _), ?_, hn.trans_eq hcard, ?_⟩
  · calc
      p.cost ≤ _ := hk
      _ = 4 * ((∑ t ∈ T₀, f t) + ∑ t ∈ T₀, (S t).card / R) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.add_le_add_left hfloor _)
  · intro v
    apply (hl v).trans_eq
    simp only [endCount_as_sum, S, classSet, sum_fiberwise_of_maps_to htag]

end EG.EarPlan
