import Submission.NearAxisEntropy

/-!
# Finite near-axis gap geometry

The line names in the two slots of a color live in the **same** alphabet.
Disjointness below is of the unions of the two slot images, not just
slot-by-slot disjointness. The coordinates need not be in general position.
-/

namespace Erdos101.NearAxisGap

noncomputable section
open Finset
open scoped Classical

/-- Endpoints are occupied; the open interval between them is empty. -/
structure EmptyGap (s : Finset ℝ) (lo hi : ℝ) : Prop where
  left_mem : lo ∈ s
  right_mem : hi ∈ s
  lt : lo < hi
  outside : ∀ z ∈ s, z ≤ lo ∨ hi ≤ z

private theorem span_le_of_gap_le (s : Finset ℝ) (hs : s.Nonempty) (w : ℝ)
    (hw : ∀ a b, EmptyGap s a b → b - a ≤ w) :
    s.max' hs - s.min' hs ≤ ((s.card : ℝ) - 1) * w := by
  induction s using Finset.induction_on_max with
  | empty => simp at hs
  | insert z s hz ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp
    have hm := hz _ (s.max'_mem h)
    have hn := hz _ (s.min'_mem h)
    have hz' : z ∉ s := fun hh => (hz z hh).false
    have last : EmptyGap (insert z s) (s.max' h) z := by
      refine ⟨mem_insert_of_mem (s.max'_mem h), mem_insert_self .., hm, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact Or.inr le_rfl
      · exact Or.inl (s.le_max' _ hx)
    have prev := ih h (fun a b g => hw a b ⟨mem_insert_of_mem g.left_mem,
      mem_insert_of_mem g.right_mem, g.lt, fun x hx => (mem_insert.mp hx).elim
        (fun he => he ▸ Or.inr (hz _ g.right_mem).le) (g.outside x)⟩)
    rw [max'_insert z s h, min'_insert z s h, max_eq_left hm.le, min_eq_right hn.le,
      card_insert_of_notMem hz', Nat.cast_add, Nat.cast_one]
    linarith only [prev, hw _ _ last]

/-- A largest consecutive gap exists and is at least the diameter divided by
`card - 1` (stated without division). The maximum is over *empty* gaps. -/
theorem largest_empty_gap (s : Finset ℝ) (hs : s.Nonempty) (h : s.min' hs < s.max' hs) :
    ∃ lo hi, EmptyGap s lo hi ∧
      (∀ a b, EmptyGap s a b → b - a ≤ hi - lo) ∧
      s.max' hs - s.min' hs ≤ ((s.card : ℝ) - 1) * (hi - lo) := by
  let u := s.min' hs
  let t := s.erase u
  have ht : t.Nonempty := ⟨s.max' hs, mem_erase.mpr ⟨h.ne', s.max'_mem hs⟩⟩
  have hnext := s.min'_lt_of_mem_erase_min' hs (t.min'_mem ht)
  have g : EmptyGap s u (t.min' ht) := by
    refine ⟨s.min'_mem hs, mem_of_mem_erase (t.min'_mem ht), hnext, ?_⟩
    intro z hz
    by_cases hzu : z = u
    · exact Or.inl hzu.le
    · exact Or.inr (t.min'_le z (mem_erase.mpr ⟨hzu, hz⟩))
  let gaps := (s ×ˢ s).filter (fun p => EmptyGap s p.1 p.2)
  have mem {a b : ℝ} : (a,b) ∈ gaps ↔ EmptyGap s a b :=
    ⟨fun hg => (mem_filter.mp hg).2,
     fun hg => mem_filter.mpr ⟨mem_product.mpr ⟨hg.left_mem,hg.right_mem⟩,hg⟩⟩
  obtain ⟨⟨a,b⟩, hab, hbest⟩ := gaps.exists_max_image (fun p => p.2 - p.1) ⟨_, mem.mpr g⟩
  have hb (c d) (g' : EmptyGap s c d) : d-c ≤ b-a := hbest _ (mem.mpr g')
  exact ⟨a, b, mem.mp hab, hb, span_le_of_gap_le s hs _ hb⟩

variable {α L A B : Type*} {ε : ℝ}

/-- Diameter of one coordinate of a nonempty finite event set. -/
def span (s : Finset α) (v : α → ℝ) (hs : s.Nonempty) : ℝ :=
  (s.image v).max' (hs.image v) - (s.image v).min' (hs.image v)

theorem abs_sub_le_span {s : Finset α} (v : α → ℝ) {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    |v a - v b| ≤ span s v ⟨a,ha⟩ := by
  have H (e) (he : e ∈ s) := (s.image v).le_max' (v e) (mem_image_of_mem v he)
  have h (e) (he : e ∈ s) := (s.image v).min'_le (v e) (mem_image_of_mem v he)
  unfold span
  exact abs_le.mpr ⟨by linarith only [h a ha, H b hb], by linarith only [H a ha, h b hb]⟩

/-- The named, slope-ordered incident pair for one color. Each line is written
`v = slope * u + intercept`. Only designated lines need the slope bound. -/
structure AffinePair (α L : Type*) (ε : ℝ) (u v : α → ℝ) where
  first : α → L
  second : α → L
  slope : L → ℝ
  intercept : L → ℝ
  onFirst : ∀ e, v e = slope (first e) * u e + intercept (first e)
  onSecond : ∀ e, v e = slope (second e) * u e + intercept (second e)
  ordered : ∀ e, slope (first e) < slope (second e)
  smallFirst : ∀ e, |slope (first e)| ≤ ε
  smallSecond : ∀ e, |slope (second e)| ≤ ε

namespace AffinePair
variable {u v : α → ℝ} (p : AffinePair α L ε u v)

/-- All designated names of this color, with the two slots in one copy. -/
def roster (s : Finset α) : Finset L := s.image p.first ∪ s.image p.second

theorem mem_roster {s : Finset α} {l : L} : l ∈ p.roster s ↔
    ∃ e ∈ s, p.first e = l ∨ p.second e = l := by
  simp only [roster, mem_union, mem_image]
  constructor
  · rintro (⟨e,he,h⟩ | ⟨e,he,h⟩)
    · exact ⟨e,he,Or.inl h⟩
    · exact ⟨e,he,Or.inr h⟩
  · rintro ⟨e,he,h | h⟩
    · exact Or.inl ⟨e,he,h⟩
    · exact Or.inr ⟨e,he,h⟩

theorem roster_mono {s t : Finset α} (h : s ⊆ t) : p.roster s ⊆ p.roster t :=
  union_subset_union (image_subset_image h) (image_subset_image h)

theorem pair_injective (hinj : Function.Injective (fun e => (u e, v e))) :
    Function.Injective (fun e => (p.first e, p.second e)) := by
  intro a b he
  have h₁ : p.first a = p.first b := congrArg Prod.fst he
  have h₂ : p.second a = p.second b := congrArg Prod.snd he
  have hm := (p.onFirst a).symm.trans (p.onSecond a)
  rw [h₁, h₂] at hm
  have hf := EntropySplit.Law.affine_cut_eval_sub (u b) hm
  rw [← p.onSecond b, ← p.onFirst b, sub_self] at hf
  have hu := (mul_eq_zero.mp hf.symm).resolve_left (sub_ne_zero.mpr (p.ordered b).ne')
  have heq := (sub_eq_zero.mp hu).symm
  apply hinj
  exact Prod.ext heq (by change v a = v b; rw [p.onFirst a, p.onFirst b, h₁, heq])

/-- Above and below a threshold, evaluating the two designated lines at it
compares them in opposite orders. No statement about other score ties. -/
theorem eval_sub (e : α) (t : ℝ) :
    (p.slope (p.second e)*t + p.intercept (p.second e)) -
      (p.slope (p.first e)*t + p.intercept (p.first e)) =
    (p.slope (p.second e) - p.slope (p.first e)) * (t - u e) :=
  EntropySplit.Law.affine_cut_eval_sub t ((p.onFirst e).symm.trans (p.onSecond e))

/-- Two events using any common name (in either slot) cannot be far apart in
`v` compared with the full `u` diameter of their parent set. -/
theorem close_of_share {s : Finset α} {a b : α} (ha : a ∈ s) (hb : b ∈ s) {l : L}
    (h₁ : p.first a = l ∨ p.second a = l) (h₂ : p.first b = l ∨ p.second b = l) :
    |v a - v b| ≤ ε * span s u ⟨a,ha⟩ := by
  have on (e : α) (hl : p.first e = l ∨ p.second e = l) :
      v e = p.slope l * u e + p.intercept l :=
    hl.elim (fun h => h ▸ p.onFirst e) (fun h => h ▸ p.onSecond e)
  have small : |p.slope l| ≤ ε :=
    h₁.elim (fun h => h ▸ p.smallFirst a) (fun h => h ▸ p.smallSecond a)
  rw [on a h₁, on b h₂, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
  exact mul_le_mul small (abs_sub_le_span u ha hb) (abs_nonneg _) ((abs_nonneg _).trans small)

/-- A cut through an empty gap of the `v` coordinate. -/
def below (v : α → ℝ) (t : ℝ) (e : α) : Bool := decide (v e < t)

/-- If `v` is a largest coordinate diameter and positive, the midpoint of its
largest empty gap gives a nontrivial split separating the entire color `p`.
The bit is true on the lower child. -/
theorem exists_cut [Fintype α] (s : Finset α) (hs : s.Nonempty)
    (hv : 0 < span s v hs) (huv : span s u hs ≤ span s v hs)
    (hsmall : ε * (Fintype.card α : ℝ) ≤ 1) :
    ∃ t : ℝ, (∀ e ∈ s, v e ≠ t) ∧
      (s.filter (fun e => below v t e = true)).Nonempty ∧
      (s.filter (fun e => below v t e = false)).Nonempty ∧
      Disjoint (p.roster (s.filter fun e => below v t e = true))
        (p.roster (s.filter fun e => below v t e = false)) := by
  obtain ⟨lo,hi,g,_,hgap⟩ := largest_empty_gap (s.image v) (hs.image v) (sub_pos.mp hv)
  obtain ⟨a,ha,ea⟩ := mem_image.mp g.left_mem
  obtain ⟨b,hb,eb⟩ := mem_image.mp g.right_mem
  have heps := (abs_nonneg _).trans (p.smallFirst a)
  have hcard : ((s.image v).card : ℝ) ≤ Fintype.card α := by
    exact_mod_cast (Finset.card_image_le.trans (Finset.card_le_univ s))
  have heps' : 0 < ε := by
    rcases heps.eq_or_lt with hz | h
    · linarith only [(abs_le.mp (p.smallFirst a)).1, (abs_le.mp (p.smallSecond a)).2, hz, p.ordered a]
    · exact h
  have hstrict : ε * (((s.image v).card : ℝ) - 1) < 1 :=
    (mul_lt_mul_of_pos_left (by linarith only [hcard]) heps').trans_le hsmall
  have hwidth : ε * span s u hs < hi - lo := calc
    ε * span s u hs ≤ ε * span s v hs := mul_le_mul_of_nonneg_left huv heps
    _ ≤ ε * ((((s.image v).card : ℝ) - 1) * (hi - lo)) := mul_le_mul_of_nonneg_left hgap heps
    _ = (ε * (((s.image v).card : ℝ) - 1)) * (hi-lo) := (mul_assoc ..).symm
    _ < hi-lo := mul_lt_of_lt_one_left (sub_pos.mpr g.lt) hstrict
  let t := (lo + hi) / 2
  have hl : lo < t := by dsimp [t]; linarith only [g.lt]
  have hr : t < hi := by dsimp [t]; linarith only [g.lt]
  have sides (e : α) (he : e ∈ s) := g.outside (v e) (mem_image_of_mem v he)
  refine ⟨t, fun e he => (sides e he).elim (fun h => (h.trans_lt hl).ne)
    (fun h => (hr.trans_le h).ne'), ⟨a, mem_filter.mpr ⟨ha, ?_⟩⟩,
    ⟨b, mem_filter.mpr ⟨hb, ?_⟩⟩, disjoint_left.mpr ?_⟩
  · exact decide_eq_true (ea ▸ hl)
  · exact decide_eq_false (not_lt.mpr (eb ▸ hr.le))
  · intro l hlow hhigh
    obtain ⟨i,hi',hil⟩ := p.mem_roster.mp hlow
    obtain ⟨j,hj',hjl⟩ := p.mem_roster.mp hhigh
    obtain ⟨his, hbit⟩ := mem_filter.mp hi'
    obtain ⟨hjs, hbit'⟩ := mem_filter.mp hj'
    have hilow := of_decide_eq_true hbit
    have hjup := le_of_not_gt (of_decide_eq_false hbit')
    have hiLo := (sides i his).resolve_right (not_le_of_gt (hilow.trans hr))
    have hiHi := (sides j hjs).resolve_left (not_le_of_gt (hl.trans_le hjup))
    have hdist := p.close_of_share hjs his hjl hil
    linarith only [hiLo, hiHi, le_abs_self (v j - v i), hdist, hwidth]

end AffinePair

/-- Full finite near-axis geometry: distinct positions and the two reciprocal
coordinate descriptions. Finiteness instances are needed only in theorems
that actually use them. -/
structure Config (α A B : Type*) (ε : ℝ) where
  x : α → ℝ
  y : α → ℝ
  injective : Function.Injective (fun e => (x e, y e))
  horiz : AffinePair α A ε x y
  vert : AffinePair α B ε y x

namespace Config
variable (G : Config α A B ε)

/-- Exchange coordinates and colors. -/
def swap : Config α B A ε where
  x := G.y
  y := G.x
  injective := fun _ _ h => G.injective (congrArg Prod.swap h)
  horiz := G.vert
  vert := G.horiz

abbrev rosterA := G.horiz.roster
abbrev rosterB := G.vert.roster

theorem injA : Function.Injective (fun e => (G.horiz.first e, G.horiz.second e)) :=
  G.horiz.pair_injective G.injective

theorem injB : Function.Injective (fun e => (G.vert.first e, G.vert.second e)) :=
  G.vert.pair_injective G.swap.injective

theorem max_span_pos (s : Finset α) (hs : 2 ≤ s.card) :
    0 < max (span s G.x (card_pos.mp (by omega))) (span s G.y (card_pos.mp (by omega))) := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hs
  have h (v : α → ℝ) (hne : v a ≠ v b) : 0 < span s v ⟨a,ha⟩ :=
    (abs_pos.mpr (sub_ne_zero.mpr hne)).trans_le (abs_sub_le_span v ha hb)
  by_cases hx : G.x a = G.x b
  · exact (h G.y (fun hy => hab (G.injective (Prod.ext hx hy)))).trans_le (le_max_right ..)
  · exact (h G.x hx).trans_le (le_max_left ..)

end Config
end
end Erdos101.NearAxisGap
