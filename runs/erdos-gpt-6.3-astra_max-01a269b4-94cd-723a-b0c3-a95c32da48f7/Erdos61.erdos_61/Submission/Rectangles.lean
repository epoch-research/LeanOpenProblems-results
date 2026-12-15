import Submission.Sampling

/-!
# Complete pairs and rectangular constraints

In the absence of a large complete pair, prescribing a nonedge between two
previously unconstrained positions loses at most a controlled factor in the
assignment count, apart from an error from small fibers.
-/

namespace Erdos61

open SimpleGraph Finset Function

variable {I V : Type*}

/-- A complete bipartite subgraph. No condition is imposed within the two sides.
The sides must be disjoint since the graph has no loops. -/
def HasCompletePair (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ a b : Finset V, s ≤ #a ∧ s ≤ #b ∧ ∀ x ∈ a, ∀ y ∈ b, G.Adj x y

variable [Fintype V]

/-- A lower bound on the number of ordered nonadjacent pairs in a rectangle,
counting repetitions as nonadjacent. -/
lemma count_nonedges (G : SimpleGraph V) {s : ℕ} (hs : 0 < s)
    (hG : ¬ HasCompletePair G s) (A B : Finset V) [DecidableRel G.Adj] :
    #A * #B ≤ s * (∑ x ∈ A, #{y ∈ B | ¬G.Adj x y}) + 2 * s * Fintype.card V := by
  classical
  let n := Fintype.card V
  let F (x : V) := {y ∈ B | ¬G.Adj x y}
  let D := {x ∈ A | s * #(F x) + s ≤ #B}
  have hD : #D ≤ s := by
    by_contra! h
    obtain ⟨U,hU,hc⟩ := exists_subset_card_eq h.le
    obtain ⟨x,hx,hmax⟩ := U.exists_max_image (fun x => #(F x)) (card_pos.mp (hc ▸ hs : 0 < #U))
    let W := U.biUnion F
    have hW : #W ≤ s * #(F x) := calc
      #W ≤ ∑ x ∈ U, #(F x) := card_biUnion_le
      _ ≤ ∑ _ ∈ U, #(F x) := sum_le_sum hmax
      _ = _ := by simp [hc]
    have hb : s ≤ #(B \ W) := by
      have hx' : s * #(F x) + s ≤ #B := (mem_filter.mp (hU hx)).2
      have hbw := card_sdiff_add_card_inter B W
      have hle : #(B ∩ W) ≤ #W := card_le_card inter_subset_right
      omega
    apply hG
    refine ⟨U,B \ W,hc.ge,hb,?_⟩
    intro u hu v hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    by_contra he
    exact hn (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hv,he⟩⟩)
  have hdsub : D ⊆ A := filter_subset _ _
  have he : ∑ x ∈ A, (if x ∈ D then n else 0) = #D * n := by
    rw [← Finset.sum_filter]
    have : {x ∈ A | x ∈ D} = D := by ext x; simp; exact fun h => hdsub h
    rw [this]
    simp
  change #A * #B ≤ s * (∑ x ∈ A, #(F x)) + 2 * s * n
  calc
    _ = ∑ _ ∈ A, #B := by simp
    _ ≤ ∑ x ∈ A, (s * #(F x) + s + if x ∈ D then n else 0) := by
      apply sum_le_sum
      intro x hx
      by_cases hd : x ∈ D
      · rw [if_pos hd]
        exact (card_le_univ B).trans (Nat.le_add_left _ _)
      · rw [if_neg hd, add_zero]
        by_contra! h
        exact hd (mem_filter.mpr ⟨hx,h.le⟩)
    _ = s * (∑ x ∈ A, #(F x)) + #A * s + #D * n := by
      rw [sum_add_distrib, he, sum_add_distrib, ← mul_sum]
      simp
    _ ≤ _ := by
      have h₁ := Nat.mul_le_mul_right n hD
      have h₂ := Nat.mul_le_mul_left s (show #A ≤ n from card_le_univ A)
      rw [mul_comm (#A)]
      linarith

/-- Estimate for a two-variable test having rectangular support. -/
lemma tally_rectangle (G : SimpleGraph V) {s : ℕ} (hs : 0 < s)
    (hG : ¬ HasCompletePair G s) (p : V × V → Prop)
    (hp : ∀ u v : V × V, p u → p v → p (u.1,v.2)) :
    tally p ≤ s * tally (fun w => p w ∧ ¬G.Adj w.1 w.2) + 2 * s * Fintype.card V := by
  classical
  let U := univ.filter p
  let A := U.image Prod.fst
  let B := U.image Prod.snd
  have he : U = A ×ˢ B := by
    ext w
    rw [mem_product]
    constructor
    · intro hw
      exact ⟨mem_image_of_mem _ hw,mem_image_of_mem _ hw⟩
    · rintro ⟨hw,hw'⟩
      obtain ⟨u,hu,hu'⟩ := mem_image.mp hw
      obtain ⟨v,hv,hv'⟩ := mem_image.mp hw'
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simpa [hu',hv'] using hp u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have he' : tally p = #A * #B := by rw [tally_card, ← card_product]; exact congrArg Finset.card he
  have hf : tally (fun w => p w ∧ ¬G.Adj w.1 w.2) = ∑ x ∈ A, #{y ∈ B | ¬G.Adj x y} := by
    rw [tally_card, ← filter_filter]
    change #{w ∈ U | ¬G.Adj w.1 w.2} = _
    rw [he, card_eq_sum_ones, sum_filter, sum_product]
    simp only [sum_boole, Nat.cast_id]
  rw [he',hf]
  exact count_nonedges G hs hG A B

variable [Fintype I] [DecidableEq I]

/-- A pair of presently unconstrained slots in an assignment predicate. -/
def Rectangular (p : (I → V) → Prop) (i j : I) : Prop :=
  ∀ f, ∀ a b c d : V,
    p (update (update f i a) j b) → p (update (update f i c) j d) →
    p (update (update f i a) j d)

/-- Transfer the rectangle estimate to assignment counts. -/
lemma tally_add_nonedge (G : SimpleGraph V) {s : ℕ} (hs : 0 < s)
    (hG : ¬ HasCompletePair G s) (hn : 0 < Fintype.card V) {i j : I} (hij : i ≠ j)
    {p : (I → V) → Prop} (hp : Rectangular p i j) :
    Fintype.card V * tally p ≤
      s * (Fintype.card V * tally (fun f => p f ∧ ¬ G.Adj (f i) (f j))) +
      2 * s * Fintype.card V ^ Fintype.card I := by
  let q := fun f => p f ∧ ¬G.Adj (f i) (f j)
  have h (f : I → V) : tally (fun w : V × V => p (update (update f i w.1) j w.2)) ≤
      s * tally (fun w : V × V => q (update (update f i w.1) j w.2)) +
      2 * s * Fintype.card V := by
    unfold q
    simp only [update_of_ne hij, update_self]
    exact tally_rectangle G hs hG _ (fun u v => hp f u.1 u.2 v.1 v.2)
  have h' := Finset.sum_le_sum (s := univ) (fun f _ => h f)
  rw [tally_resample_pair hij, sum_add_distrib, ← mul_sum, tally_resample_pair hij,
      sum_const, card_univ, Fintype.card_fun, smul_eq_mul] at h'
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [mul_add, mul_left_comm _ s, show Fintype.card V * (2 * s * Fintype.card V ^ Fintype.card I) =
    Fintype.card V ^ Fintype.card I * (2 * s * Fintype.card V) by ring]
  exact h'

end Erdos61
