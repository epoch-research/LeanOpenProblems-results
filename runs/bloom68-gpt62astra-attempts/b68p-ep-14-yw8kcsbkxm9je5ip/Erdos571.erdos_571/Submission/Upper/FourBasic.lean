import Submission.Upper.PoolGroups
import Submission.Upper.PoolLifts
import Mathlib.Combinatorics.Hall.Finite

/-! # Basic tools for the all-four argument

We read a three-path in the order `y,b,w,x`: pruning by `initial` is thus
pruning by the suffix in the direction starting at the pivot `x`. -/

namespace Erdos571.Local.Four
open Finset SimpleGraph Batch Bounce Pool

variable {V I J : Type} {G : SimpleGraph V}

/-- Reserve underlying names, not entire neighborhoods. -/
lemma fresh_lists [Fintype I] (T : Finset V) (S : I → Finset V)
    (size : ∀ i, Fintype.card I + T.card ≤ (S i).card) :
    ∃ f : I ↪ V, (∀ i, f i ∈ S i) ∧ ∀ i, f i ∉ T := by
  classical
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' (fun i ↦ S i \ T)).mp (by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    · have h := card_le_card_sdiff_add_card (s := S i) (t := T)
      exact (card_le_univ A).trans <| (show Fintype.card I ≤ (S i \ T).card by have := size i; omega).trans
        (card_le_card (subset_biUnion_of_mem (fun i ↦ S i \ T) hi)))
  exact ⟨⟨f,inj⟩,fun i ↦ (mem_sdiff.mp (hf i)).1,fun i ↦ (mem_sdiff.mp (hf i)).2⟩

abbrev Path (G : SimpleGraph V) := Segment G 3
abbrev leaf (p : Path G) := p.get 0
abbrev ray (p : Path G) := p.get 1
abbrev center (p : Path G) := p.get 2
abbrev pivot (p : Path G) := p.get 3

lemma path_ext {p q : Path G} (hy : leaf p = leaf q) (hb : ray p = ray q)
    (hw : center p = center q) (hx : pivot p = pivot q) : p = q := by
  apply segment_ext; intro b h; interval_cases b <;> assumption

lemma leaf_adj (p : Path G) : G.Adj (leaf p) (ray p) := p.adj (a := 0) (by decide)
lemma ray_adj (p : Path G) : G.Adj (ray p) (center p) := p.adj (a := 1) (by decide)
lemma center_adj (p : Path G) : G.Adj (center p) (pivot p) := p.adj (a := 2) (by decide)

lemma middle_bound {cut : ℕ → ℕ} {L : ℕ} (bd : Counts cut 2 L) (F : Finset (Path G))
    {y x v : V} {j : ℕ} (hj : 0 < j) (hj' : j < 3)
    (hy : ∀ p ∈ F, leaf p = y) (hx : ∀ p ∈ F, pivot p = x)
    (hv : ∀ p ∈ F, p.get j = v) (light : ∀ p ∈ F, LightTo cut 2 p) : F.card ≤ L*L := by
  classical
  have cnt := hit_le (j := 3) bd F (fun p hp ↦ Prod.ext (hy p hp) (hx p hp)) light hj hj' v
  rwa [filter_eq_self.mpr hv] at cnt

/-- Lifting via a pool of last neighbors, rich to every member of the given list. -/
lemma lift_last {Q s : ℕ} {x z : V} (Y : Finset V) (big : 4*Q < Y.card) (room : 4*Q+1 < s)
    (adj : ∀ y ∈ Y, G.Adj y z) (rich : ∀ y ∈ Y, RichEnds G 3 s x y) (ne : x ≠ z) : RichEnds G 4 Q x z := by
  classical
  apply pack_draw
  intro T hT
  obtain ⟨y,hy,fresh⟩ := exists_mem_notMem_of_card_lt_card (hT.trans_lt big)
  have fee := card_insert_le z T
  exact draw_snoc (rich_draw (rich y hy) (insert z T) (by omega)) ne fresh (adj y hy)

lemma bin_eq [DecidableEq J] (F : Finset I) (f : I → J) (j : J) : binAt F f j = F.filter (fun i ↦ f i = j) := by
  ext; simp only [binAt,mem_filter]

lemma mem_bin {F : Finset I} {f : I → J} {j : J} {i : I} : i ∈ binAt F f j ↔ i ∈ F ∧ f i = j := by
  classical exact mem_filter

/-- A finset bounded by the sum of uniform fiber budgets (with an explicit key space). -/
lemma card_le_fibers (F : Finset I) (K : Finset J) (key : I → J) (maps : ∀ p ∈ F, key p ∈ K)
    (cap : J → ℕ) (fee : ∀ k ∈ K, (binAt F key k).card ≤ cap k) : F.card ≤ ∑ k ∈ K, cap k := by
  classical
  have eq := sum_card_fiberwise_eq_card_filter (s := F) (t := K) (g := key)
  rw [filter_eq_self.mpr maps] at eq
  exact eq.ge.trans (sum_le_sum fee)

end Erdos571.Local.Four
