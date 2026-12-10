import Submission.StarWindowColorInterface
import Submission.StarWindowReturnHistory

/-!
# Uniform whole-path greedy coloring, constructed on a finite history tree

Palettes of different blocks are disjoint. A block is one source-private host
or the shared list. Conflicts use the ENTIRE literal path support, including
old ports. The number of blocked colors is bounded by actual vertex
occurrences, uniformly at every earlier-color history. Positive support of
the constructed law is proved properly colored; specified-color probabilities
are at most `2 / palette.card`. No independent color indicators are assumed.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowColor
open StarWindowFiniteKernel StarWindowReturn
variable {V C B : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [DecidableEq B]
variable {G : SimpleGraph V} {n : ℕ}
variable (paths : Fin n → PhysicalPath G) (block : Fin n → B) (palettes : B → Finset C)

/-- Complete-list occurrences WITHIN the palette block. Other private hosts
are never charged to this block's physical conflict budget. -/
def blockOccurrence (b : B) (v : V) : ℕ :=
  (Finset.univ.filter fun i : Fin n => block i = b ∧ v ∈ (paths i).support).card

def conflictIndices (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j =>
  block j = block i ∧ ¬Disjoint (paths i).support (paths j).support

def earlierConflicts (i : Fin n) : Finset (Fin i.val) := Finset.univ.filter fun j =>
  block ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ = block i ∧
    ¬Disjoint (paths i).support (paths ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).support

def blockedColors (i : Fin n) (h : History C i.val) : Finset C := (earlierConflicts paths block i).image h

def availableColors (i : Fin n) (h : History C i.val) : Finset C :=
  palettes (block i) \ blockedColors paths block i h

lemma conflict_count (i : Fin n) :
    (conflictIndices paths block i).card ≤ ∑ v ∈ (paths i).support, blockOccurrence paths block (block i) v := by
  let occ (v : V) := Finset.univ.filter fun j : Fin n => block j = block i ∧ v ∈ (paths j).support
  have hsub : conflictIndices paths block i ⊆ (paths i).support.biUnion occ := by
    intro j hj
    obtain ⟨_, hb, hd⟩ := Finset.mem_filter.mp hj
    have hv : ∃ v, v ∈ (paths i).support ∧ v ∈ (paths j).support := by
      by_contra hn
      apply hd
      apply Finset.disjoint_left.mpr
      intro v hvi hvj
      exact hn ⟨v, hvi, hvj⟩
    obtain ⟨v, hvi, hvj⟩ := hv
    exact Finset.mem_biUnion.mpr ⟨v, hvi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hvj⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

lemma blocked_le_conflicts (i : Fin n) (h : History C i.val) :
    (blockedColors paths block i h).card ≤ (conflictIndices paths block i).card := by
  apply Finset.card_image_le.trans
  apply Finset.card_le_card_of_injOn (fun j : Fin i.val => (⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ : Fin n))
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j _ k _ hjk
    exact Fin.ext (congrArg (fun z : Fin n => z.val) hjk)

/-- Finite whole-vertex occurrence bounds imply the actual conflict bound. -/
lemma blocked_bound (L : B → ℕ) (M : B → ℝ) (hM : ∀ b, 0 ≤ M b)
    (hlen : ∀ i, (paths i).support.card ≤ L (block i))
    (hocc : ∀ b v, (blockOccurrence paths block b v : ℝ) ≤ M b)
    (i : Fin n) (h : History C i.val) :
    ((blockedColors paths block i h).card : ℝ) ≤ (L (block i) : ℝ) * M (block i) := by
  have hc : ((blockedColors paths block i h).card : ℝ) ≤
      ∑ v ∈ (paths i).support, (blockOccurrence paths block (block i) v : ℝ) := by
    exact_mod_cast (blocked_le_conflicts paths block i h).trans (conflict_count paths block i)
  calc
    _ ≤ ∑ v ∈ (paths i).support, (blockOccurrence paths block (block i) v : ℝ) := hc
    _ ≤ ∑ _v ∈ (paths i).support, M (block i) := Finset.sum_le_sum fun v _ => hocc _ v
    _ = ((paths i).support.card : ℝ) * M (block i) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen i) (hM _)

lemma available_more_than_half (L : B → ℕ) (M : B → ℝ) (hM : ∀ b, 0 ≤ M b)
    (hlen : ∀ i, (paths i).support.card ≤ L (block i))
    (hocc : ∀ b v, (blockOccurrence paths block b v : ℝ) ≤ M b)
    (hroom : ∀ i, (L (block i) : ℝ) * M (block i) < (palettes (block i)).card / 2)
    (i : Fin n) (h : History C i.val) :
    ((palettes (block i)).card : ℝ) / 2 < (availableColors paths block palettes i h).card := by
  have hb := blocked_bound paths block L M hM hlen hocc i h
  have hs := Finset.card_sdiff_add_card_inter (palettes (block i)) (blockedColors paths block i h)
  have hi := Finset.card_le_card (Finset.inter_subset_right
    (s₁ := palettes (block i)) (s₂ := blockedColors paths block i h))
  have hn : (palettes (block i)).card ≤ (availableColors paths block palettes i h).card +
      (blockedColors paths block i h).card := by change _ ≤ (palettes (block i) \ _).card + _; omega
  have hr : ((palettes (block i)).card : ℝ) ≤ (availableColors paths block palettes i h).card +
      (blockedColors paths block i h).card := by exact_mod_cast hn
  linarith [hroom i]

/-- The total actual greedy-color kernel, with an explicit off-run fallback. -/
def kernel (fallback : C) : (t : ℕ) → History C t → FiniteLaw.Distribution C := fun t h =>
  if ht : t < n then uniformOr (availableColors paths block palettes ⟨t, ht⟩ h) fallback
  else FiniteLaw.Distribution.pointMass fallback

lemma palette_pos (L : B → ℕ) (M : B → ℝ) (hM : ∀ b, 0 ≤ M b)
    (hroom : ∀ i, (L (block i) : ℝ) * M (block i) < (palettes (block i)).card / 2) (i : Fin n) :
    (0 : ℝ) < (palettes (block i)).card := by
  have hp := mul_nonneg (Nat.cast_nonneg (L (block i))) (hM (block i))
  linarith [hroom i]

/-- A specified color has probability at most `2 / its OWN palette`. -/
theorem kernel_color_bound (fallback : C) (L : B → ℕ) (M : B → ℝ) (hM : ∀ b, 0 ≤ M b)
    (hlen : ∀ i, (paths i).support.card ≤ L (block i))
    (hocc : ∀ b v, (blockOccurrence paths block b v : ℝ) ≤ M b)
    (hroom : ∀ i, (L (block i) : ℝ) * M (block i) < (palettes (block i)).card / 2)
    (i : Fin n) (h : History C i.val) (c : C) :
    (kernel paths block palettes fallback i.val h).weight c ≤ 2 / (palettes (block i)).card := by
  have hp := palette_pos block palettes L M hM hroom i
  have ha := available_more_than_half paths block palettes L M hM hlen hocc hroom i h
  have hb := uniformOr_weight_le (availableColors paths block palettes i h) fallback
    (div_pos hp (by norm_num : (0 : ℝ) < 2)) ha.le c
  simp only [one_div, inv_div] at hb
  rw [kernel, dif_pos i.isLt]
  convert hb using 1 <;> congr!

lemma kernel_supported (fallback : C) (L : B → ℕ) (M : B → ℝ) (hM : ∀ b, 0 ≤ M b)
    (hlen : ∀ i, (paths i).support.card ≤ L (block i))
    (hocc : ∀ b v, (blockOccurrence paths block b v : ℝ) ≤ M b)
    (hroom : ∀ i, (L (block i) : ℝ) * M (block i) < (palettes (block i)).card / 2)
    (i : Fin n) (h : History C i.val) (c : C)
    (hc : 0 < (kernel paths block palettes fallback i.val h).weight c) :
    c ∈ availableColors paths block palettes i h := by
  have hp := palette_pos block palettes L M hM hroom i
  have ha := available_more_than_half paths block palettes L M hM hlen hocc hroom i h
  have hn : (availableColors paths block palettes i h).Nonempty := by
    apply Finset.card_pos.mp
    have hh : (0 : ℝ) < (availableColors paths block palettes i h).card := (div_pos hp (by norm_num)).trans ha
    exact_mod_cast hh
  apply uniformOr_supported _ fallback hn c
  rw [kernel, dif_pos i.isLt] at hc
  convert hc using 1 <;> congr!

/-- Positive complete histories use the prescribed private/shared palettes. -/
lemma history_color_available (fallback : C) (L : B → ℕ) (M : B → ℝ) (hM : ∀ b, 0 ≤ M b)
    (hlen : ∀ i, (paths i).support.card ≤ L (block i))
    (hocc : ∀ b v, (blockOccurrence paths block b v : ℝ) ≤ M b)
    (hroom : ∀ i, (L (block i) : ℝ) * M (block i) < (palettes (block i)).card / 2)
    (h : History C n) (hh : 0 < (historyLaw (kernel paths block palettes fallback) n).weight h) (i : Fin n) :
    h i ∈ availableColors paths block palettes i (historyPrefix h i.val i.isLt.le) :=
  kernel_supported paths block palettes fallback L M hM hlen hocc hroom i _ (h i)
    (history_choice_positive _ n h hh i)

/-- The supported coloring is proper on WHOLE literal paths, old ports included. -/
theorem history_proper (fallback : C) (L : B → ℕ) (M : B → ℝ) (hM : ∀ b, 0 ≤ M b)
    (hlen : ∀ i, (paths i).support.card ≤ L (block i))
    (hocc : ∀ b v, (blockOccurrence paths block b v : ℝ) ≤ M b)
    (hroom : ∀ i, (L (block i) : ℝ) * M (block i) < (palettes (block i)).card / 2)
    (hdis : Pairwise fun b b' => Disjoint (palettes b) (palettes b'))
    (h : History C n) (hh : 0 < (historyLaw (kernel paths block palettes fallback) n).weight h) : Proper paths h := by
  have hav := history_color_available paths block palettes fallback L M hM hlen hocc hroom h hh
  have hc (i : Fin n) := Finset.mem_sdiff.mp (hav i)
  intro i j hij heq
  have hblock : block i = block j := by
    by_contra hn
    exact Finset.disjoint_left.mp (hdis hn) (hc i).1 (heq.symm ▸ (hc j).1)
  have aux (i j : Fin n) (hij : i.val < j.val) (hb : block i = block j) (he : h i = h j) :
      Disjoint (paths i).support (paths j).support := by
    by_contra hd
    apply (hc j).2
    apply Finset.mem_image.mpr
    refine ⟨⟨i.val, hij⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, fun h => hd h.symm⟩
    · change h i = h j
      exact he
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · exact aux i j hlt hblock heq
  · exact (hij (Fin.ext he)).elim
  · exact (aux j i hgt hblock.symm heq.symm).symm

/-- Deterministic existence is a corollary of the constructed normalized law,
not a field assumed by a random-color interface. -/
theorem exists_proper_coloring (fallback : C) (L : B → ℕ) (M : B → ℝ) (hM : ∀ b, 0 ≤ M b)
    (hlen : ∀ i, (paths i).support.card ≤ L (block i))
    (hocc : ∀ b v, (blockOccurrence paths block b v : ℝ) ≤ M b)
    (hroom : ∀ i, (L (block i) : ℝ) * M (block i) < (palettes (block i)).card / 2)
    (hdis : Pairwise fun b b' => Disjoint (palettes b) (palettes b')) :
    ∃ color : Fin n → C, Proper paths color ∧ ∀ i, color i ∈ palettes (block i) := by
  let μ := historyLaw (kernel paths block palettes fallback) n
  have hp : ∃ h, 0 < μ.weight h := by
    have hs := μ.total
    have hn := μ.nonneg
    by_contra hh
    push_neg at hh
    have hz : ∑ h, μ.weight h = 0 := Finset.sum_eq_zero fun h _ => le_antisymm (hh h) (hn h)
    linarith
  obtain ⟨h, hh⟩ := hp
  exact ⟨h, history_proper paths block palettes fallback L M hM hlen hocc hroom hdis h hh,
    fun i => (Finset.mem_sdiff.mp (history_color_available paths block palettes fallback L M hM hlen hocc hroom h hh i)).1⟩

end StarWindowColor
