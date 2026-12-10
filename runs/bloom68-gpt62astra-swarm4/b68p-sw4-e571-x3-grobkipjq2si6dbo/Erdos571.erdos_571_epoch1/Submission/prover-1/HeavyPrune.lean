import FormalConjecturesUtil

/-!
# Pruning a weighted bipartite graph

Maximize the total induced weight minus `M` times the total vertex cost. Among
maximizers use as few vertices as possible, so deletion strictly decreases the
surplus even in the presence of zero-cost vertices.
-/

namespace Erdos571.Heavy

open Finset

variable {A B : Type*}

/-- The integer surplus of an induced rectangle. -/
private def surplus (W : A → B → ℕ) (α : A → ℕ) (β : B → ℕ) (M : ℕ)
    (P : Finset A) (Y : Finset B) : ℤ :=
  ((∑ a ∈ P, ∑ b ∈ Y, W a b : ℕ) : ℤ) - ↑(M * ((∑ a ∈ P, α a) + ∑ b ∈ Y, β b))

/-- An inclusion-box maximizer, tie-broken by the smallest total cardinality. -/
private theorem best_rectangle (P₀ : Finset A) (Y₀ : Finset B) (s : Finset A → Finset B → ℤ) :
    ∃ P ⊆ P₀, ∃ Y ⊆ Y₀, s P₀ Y₀ ≤ s P Y ∧
      ∀ R ⊆ P₀, ∀ T ⊆ Y₀, R.card + T.card < P.card + Y.card → s R T < s P Y := by
  classical
  let choices := P₀.powerset ×ˢ Y₀.powerset
  have mem_choices {R : Finset A} {T : Finset B} : (R, T) ∈ choices ↔ R ⊆ P₀ ∧ T ⊆ Y₀ := by
    simp [choices]
  let obj (z : Finset A × Finset B) : ℤ ×ₗ ℕᵒᵈ :=
    toLex (s z.1 z.2, OrderDual.toDual (z.1.card + z.2.card))
  obtain ⟨⟨P, Y⟩, hmem, hmax⟩ := choices.exists_max_image obj
    ⟨(P₀, Y₀), mem_choices.mpr ⟨Subset.rfl, Subset.rfl⟩⟩
  obtain ⟨hP, hY⟩ := mem_choices.mp hmem
  have cmp (R : Finset A) (hR : R ⊆ P₀) (T : Finset B) (hT : T ⊆ Y₀) :
      s R T < s P Y ∨ s R T = s P Y ∧ P.card + Y.card ≤ R.card + T.card :=
    Prod.Lex.toLex_le_toLex.mp (hmax (R, T) (mem_choices.mpr ⟨hR, hT⟩))
  refine ⟨P, hP, Y, hY, ?_, ?_⟩
  · exact (cmp P₀ Subset.rfl Y₀ Subset.rfl).elim LT.lt.le fun h ↦ h.1.le
  · intro R hR T hT hlt
    exact (cmp R hR T hT).resolve_right fun h ↦ hlt.not_ge h.2

private theorem surplus_swap (W : A → B → ℕ) (α : A → ℕ) (β : B → ℕ) (M : ℕ)
    (P : Finset A) (Y : Finset B) :
    surplus (fun b a ↦ W a b) β α M Y P = surplus W α β M P Y := by
  unfold surplus
  rw [sum_comm, add_comm (∑ b ∈ Y, β b)]

/-- Deleting a row loses its edge weight but saves `M` times its cost. -/
private theorem row_heavy_of_erase [DecidableEq A] (W : A → B → ℕ)
    (α : A → ℕ) (β : B → ℕ) (M : ℕ) {P : Finset A} {a : A} (ha : a ∈ P) (Y : Finset B)
    (hs : surplus W α β M (P.erase a) Y < surplus W α β M P Y) :
    M * α a < ∑ b ∈ Y, W a b := by
  unfold surplus at hs
  rw [← P.sum_erase_add (fun x ↦ ∑ b ∈ Y, W x b) ha, ← P.sum_erase_add α ha] at hs
  simp only [Nat.cast_add, Nat.cast_mul] at hs
  apply (Nat.cast_lt (α := ℤ)).mp
  rw [Nat.cast_mul]
  linarith only [hs]

/-- Only positive entries contribute, and each contributes at most `c`. -/
private theorem degree_of_heavy {S : Finset B} {f : B → ℕ} {M c : ℕ}
    (hbound : ∀ b ∈ S, f b ≤ c) (hweight : M * c < ∑ b ∈ S, f b) :
    M < (S.filter fun b ↦ 0 < f b).card := by
  let T := S.filter fun b ↦ 0 < f b
  have hsum : ∑ b ∈ T, f b = ∑ b ∈ S, f b := by
    simpa only [T, Nat.pos_iff_ne_zero] using S.sum_filter_ne_zero (f := f)
  have hcap : ∑ b ∈ T, f b ≤ T.card * c :=
    T.sum_le_card_nsmul f c fun b hb ↦ hbound b (mem_filter.mp hb).1
  exact lt_of_not_ge fun h ↦ hweight.not_ge ((hsum ▸ hcap).trans (Nat.mul_le_mul_right c h))

/-- In a sufficiently heavy rectangle there is a nonempty subrectangle in which
every vertex has more than `M` *distinct positive-weight neighbors*. The ambient
types need not be finite; the weight bounds are required only on the input rectangle. -/
theorem weighted_prune_strict_on (P₀ : Finset A) (Y₀ : Finset B) (W : A → B → ℕ)
    (α : A → ℕ) (β : B → ℕ) (M : ℕ)
    (hW : ∀ a ∈ P₀, ∀ b ∈ Y₀, W a b ≤ α a ∧ W a b ≤ β b)
    (hdense : M * ((∑ a ∈ P₀, α a) + ∑ b ∈ Y₀, β b) < ∑ a ∈ P₀, ∑ b ∈ Y₀, W a b) :
    ∃ P ⊆ P₀, ∃ Y ⊆ Y₀, P.Nonempty ∧ Y.Nonempty ∧
      (∀ a ∈ P, M < (Y.filter fun b ↦ 0 < W a b).card) ∧
      (∀ b ∈ Y, M < (P.filter fun a ↦ 0 < W a b).card) := by
  classical
  obtain ⟨P, hP, Y, hY, hstart, hdel⟩ := best_rectangle P₀ Y₀ (surplus W α β M)
  have hpos : 0 < surplus W α β M P Y := lt_of_lt_of_le (sub_pos.mpr (Nat.cast_lt.mpr hdense)) hstart
  have hw : M * ((∑ a ∈ P, α a) + ∑ b ∈ Y, β b) < ∑ a ∈ P, ∑ b ∈ Y, W a b :=
    (Nat.cast_lt (α := ℤ)).mp (sub_pos.mp hpos)
  refine ⟨P, hP, Y, hY, ?_, ?_, ?_, ?_⟩
  · by_contra hempty
    simp [not_nonempty_iff_eq_empty.mp hempty] at hw
  · by_contra hempty
    simp [not_nonempty_iff_eq_empty.mp hempty] at hw
  · intro a ha
    have hs := hdel (P.erase a) ((erase_subset _ _).trans hP) Y hY
      (Nat.add_lt_add_right (card_erase_lt_of_mem ha) Y.card)
    exact degree_of_heavy (fun b hb ↦ (hW a (hP ha) b (hY hb)).1)
      (row_heavy_of_erase W α β M ha Y hs)
  · intro b hb
    have hs := hdel P hP (Y.erase b) ((erase_subset _ _).trans hY)
      (Nat.add_lt_add_left (card_erase_lt_of_mem hb) P.card)
    rw [← surplus_swap W α β M P (Y.erase b), ← surplus_swap W α β M P Y] at hs
    exact degree_of_heavy (fun a ha ↦ (hW a (hP ha) b (hY hb)).2)
      (row_heavy_of_erase (fun b a ↦ W a b) β α M hb P hs)

/-- Restricted min-degree extraction, with no positivity assumption on `M` or vertex costs. -/
theorem weighted_prune_on (P₀ : Finset A) (Y₀ : Finset B) (W : A → B → ℕ)
    (α : A → ℕ) (β : B → ℕ) (M : ℕ)
    (hW : ∀ a ∈ P₀, ∀ b ∈ Y₀, W a b ≤ α a ∧ W a b ≤ β b)
    (hdense : M * ((∑ a ∈ P₀, α a) + ∑ b ∈ Y₀, β b) < ∑ a ∈ P₀, ∑ b ∈ Y₀, W a b) :
    ∃ P ⊆ P₀, ∃ Y ⊆ Y₀, P.Nonempty ∧ Y.Nonempty ∧
      (∀ a ∈ P, M ≤ (Y.filter fun b ↦ 0 < W a b).card) ∧
      (∀ b ∈ Y, M ≤ (P.filter fun a ↦ 0 < W a b).card) := by
  obtain ⟨P, hP, Y, hY, hPne, hYne, dP, dY⟩ := weighted_prune_strict_on P₀ Y₀ W α β M hW hdense
  exact ⟨P, hP, Y, hY, hPne, hYne, fun a ha ↦ (dP a ha).le, fun b hb ↦ (dY b hb).le⟩

/-- For positive `M` one can insist that *both* inclusions are proper:
remove one vertex on each side of the strict-degree core. For `M = 0` the
input can have singleton sides, so proper containment need not be possible. -/
theorem weighted_prune_ssubset_on (P₀ : Finset A) (Y₀ : Finset B) (W : A → B → ℕ)
    (α : A → ℕ) (β : B → ℕ) (M : ℕ) (hM : 0 < M)
    (hW : ∀ a ∈ P₀, ∀ b ∈ Y₀, W a b ≤ α a ∧ W a b ≤ β b)
    (hdense : M * ((∑ a ∈ P₀, α a) + ∑ b ∈ Y₀, β b) < ∑ a ∈ P₀, ∑ b ∈ Y₀, W a b) :
    ∃ P ⊂ P₀, ∃ Y ⊂ Y₀, P.Nonempty ∧ Y.Nonempty ∧
      (∀ a ∈ P, M ≤ (Y.filter fun b ↦ 0 < W a b).card) ∧
      (∀ b ∈ Y, M ≤ (P.filter fun a ↦ 0 < W a b).card) := by
  classical
  obtain ⟨P, hP, Y, hY, ⟨a, ha⟩, ⟨b, hb⟩, dP, dY⟩ := weighted_prune_strict_on P₀ Y₀ W α β M hW hdense
  refine ⟨P.erase a, Finset.ssubset_of_ssubset_of_subset (erase_ssubset ha) hP,
    Y.erase b, Finset.ssubset_of_ssubset_of_subset (erase_ssubset hb) hY, ?_, ?_, ?_, ?_⟩
  · have hc := (dY b hb).trans_le (card_filter_le _ _)
    apply card_pos.mp
    rw [card_erase_of_mem ha]
    omega
  · have hc := (dP a ha).trans_le (card_filter_le _ _)
    apply card_pos.mp
    rw [card_erase_of_mem hb]
    omega
  · intro x hx
    rw [filter_erase]
    exact (Nat.le_sub_one_of_lt (dP x (mem_of_mem_erase hx))).trans pred_card_le_card_erase
  · intro y hy
    rw [filter_erase]
    exact (Nat.le_sub_one_of_lt (dY y (mem_of_mem_erase hy))).trans pred_card_le_card_erase

/-- Finite-type form of `weighted_prune_on`, starting with all vertices. -/
theorem weighted_prune [Fintype A] [Fintype B] (W : A → B → ℕ)
    (α : A → ℕ) (β : B → ℕ) (M : ℕ)
    (hW : ∀ a b, W a b ≤ α a ∧ W a b ≤ β b)
    (hdense : M * ((∑ a, α a) + ∑ b, β b) < ∑ a, ∑ b, W a b) :
    ∃ (P : Finset A) (Y : Finset B), P.Nonempty ∧ Y.Nonempty ∧
      (∀ a ∈ P, M ≤ (Y.filter fun b ↦ 0 < W a b).card) ∧
      (∀ b ∈ Y, M ≤ (P.filter fun a ↦ 0 < W a b).card) := by
  obtain ⟨P, _, Y, _, h⟩ :=
    weighted_prune_on univ univ W α β M (fun a _ b _ ↦ hW a b) hdense
  exact ⟨P, Y, h⟩

section Fibers

variable {γ : Type*} [DecidableEq A] [DecidableEq B]

/-- Count the paths whose pair of coordinates lies in the specified rectangle,
once each, regardless of how many paths share the same coordinates. -/
theorem sum_pair_fiber_card_eq_card_filter (S : Finset γ) (P₀ : Finset A) (Y₀ : Finset B)
    (firstA : γ → A) (lastB : γ → B) :
    (∑ a ∈ P₀, ∑ b ∈ Y₀, (S.filter fun p ↦ firstA p = a ∧ lastB p = b).card) =
      (S.filter fun p ↦ firstA p ∈ P₀ ∧ lastB p ∈ Y₀).card := by
  simpa only [sum_product, Prod.mk.injEq, mem_product] using
    sum_card_fiberwise_eq_card_filter S (P₀ ×ˢ Y₀) (fun p ↦ (firstA p, lastB p))

/-- If every path has its coordinates in the given rectangle, the total fiber weight is `S.card`. -/
theorem sum_pair_fiber_card_on (S : Finset γ) (P₀ : Finset A) (Y₀ : Finset B)
    (firstA : γ → A) (lastB : γ → B) (h : ∀ p ∈ S, firstA p ∈ P₀ ∧ lastB p ∈ Y₀) :
    (∑ a ∈ P₀, ∑ b ∈ Y₀, (S.filter fun p ↦ firstA p = a ∧ lastB p = b).card) = S.card := by
  rw [sum_pair_fiber_card_eq_card_filter, filter_true_of_mem h]

/-- Summing all joint fiber sizes gives the size of the original path family. -/
theorem sum_pair_fiber_card [Fintype A] [Fintype B] (S : Finset γ)
    (firstA : γ → A) (lastB : γ → B) :
    (∑ a, ∑ b, (S.filter fun p ↦ firstA p = a ∧ lastB p = b).card) = S.card :=
  sum_pair_fiber_card_on S univ univ firstA lastB fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩

end Fibers

end Erdos571.Heavy
