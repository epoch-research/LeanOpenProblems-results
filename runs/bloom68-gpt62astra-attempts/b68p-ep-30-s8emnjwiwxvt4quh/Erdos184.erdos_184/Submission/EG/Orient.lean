import Submission.EG.CutDefs
import Submission.EG.Init
import Submission.EG.OrientCuts
import Submission.EG.OrientRoles

/-! # Balanced orientation with separate left- and right-role prefix bounds -/

namespace EG184
open SimpleGraph Finset Orient

open Classical in
/-- Given the loose incidences, orient all edges at once. At each level the
remaining neighbors form consecutive opposite-sign pairs in coordinate order.
In either role every leaf-to-root divergence prefix has magnitude at most one,
and the unrestricted divergence at each vertex is zero. -/
theorem exists_cut_orientation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (K : ℕ) (x : V → ℕ) (hx : Function.Injective x) (hbound : ∀ v, x v < 2^K)
    (hev : ∀ v, Even (G.degree v)) (skip : ℕ → V → Option V)
    (hskip : ∀ l < K, GoodLoose G x l (skip l)) :
    ∃ d : V → V → Bool,
      (∀ u v, G.Adj u v → d v u = !(d u v)) ∧
      (∀ l < K, LocalPairs G x l (skip l) d) ∧
      (∀ v j, j ≤ K →
        (|∑ l ∈ range j, if leftAt x l v then divAt G x d l v else 0| ≤ 1) ∧
        (|∑ l ∈ range j, if leftAt x l v then 0 else divAt G x d l v| ≤ 1)) ∧
      (∀ v, ∑ l ∈ range K, divAt G x d l v = 0) := by
  classical
  choose rows hrows using fun l (hl : l < K) v => cut_pairs G x hx l (skip l) (hskip l hl) v
  let P (l : ℕ) (v : V) := if hl : l < K then rows l hl v else []
  have hP (l v) (hl : l < K) :
      (slots (P l v)).Pairwise (fun a b => x a < x b) ∧
      (∀ w, w ∈ slots (P l v) ↔ w ∈ group G x l v ∧ skip l v ≠ some w) ∧
      (slots (P l v) : Multiset V) + ((skip l v).toList : Multiset V) = (group G x l v).val := by
    simpa only [P, dif_pos hl] using hrows l hl v
  have cover (v : V) :
      (∑ l ∈ range K, ((slots (P l v) : Multiset V) + ((skip l v).toList : Multiset V))) =
        (G.neighborFinset v).val := by
    rw [← sum_groups G K x hx hbound v]
    exact sum_congr rfl fun l hl => (hP l v (mem_range.mp hl)).2.2
  have evenN (v : V) : Even (G.neighborFinset v).val.card := hev v
  choose Q hQ hinc hrole using fun v => vertex_matching K (fun l => P l v)
    (fun l => skip l v) (fun l => leftAt x l v) _ (evenN v) (cover v)
  obtain ⟨d,hrev,hopp⟩ := orient_lists G Q hQ
  have paired (l v) (hl : l < K) : ∀ p ∈ P l v, d v p.1 ≠ d v p.2 :=
    fun p hp => hopp v p (hinc v l hl hp)
  have div_eq (v l) : divAt G x d l v = signed (d v) (group G x l v).val := rfl
  -- The paired part of a single cut contributes zero: only its skip counts.
  have loose (v l) (hl : l < K) : divAt G x d l v = signed (d v) ((skip l v).toList : Multiset V) := by
    rw [div_eq, ← (hP l v hl).2.2, map_add, signed_pairs_zero _ _ (paired l v hl), zero_add]
  refine ⟨d,hrev,?_,?_,?_⟩
  · intro l hl v
    exact ⟨P l v, (hP l v hl).1, (hP l v hl).2.1, paired l v hl⟩
  · intro v j hj
    obtain ⟨hL,hR⟩ := hrole v (d v) (hopp v) j hj
    constructor
    · convert hL using 2
      apply sum_congr rfl
      intro l hl
      rw [loose v l (lt_of_lt_of_le (mem_range.mp hl) hj)]
    · convert hR using 2
      apply sum_congr rfl
      intro l hl
      rw [loose v l (lt_of_lt_of_le (mem_range.mp hl) hj)]
  · intro v
    simp only [div_eq, ← map_sum, sum_groups G K x hx hbound v, ← hQ v]
    exact signed_pairs_zero (d v) (Q v) (hopp v)

end EG184
