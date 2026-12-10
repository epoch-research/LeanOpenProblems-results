import Submission.NearAxisGeometry
import Submission.NearAxisUniform

/-!
# Finite near-axis geometry and entropy split certificate

`Config.exists_split` supplies both disjoint rosters and the weighted entropy
inequalities for *the same two children*, uniformly in the threshold budget.
Event positions are injectively indexed by a fixed finite type. In particular
use `Config.ofPositions` for raw affine coefficient pairs designated on a
`Finset (ℝ × ℝ)`. See `NearAxisGap.md` for the recursion-facing API.
-/

namespace Erdos101.NearAxisGap

noncomputable section
open Finset EntropySplit.Law
open scoped Classical

variable {α L A B : Type*} {ε : ℝ}

namespace AffinePair
variable {u v : α → ℝ} (p : AffinePair α L ε u v)

theorem first_mem {s : Finset α} {a : α} (ha : a ∈ s) : p.first a ∈ p.roster s :=
  p.mem_roster.mpr ⟨a,ha,Or.inl rfl⟩

theorem second_mem {s : Finset α} {a : α} (ha : a ∈ s) : p.second a ∈ p.roster s :=
  p.mem_roster.mpr ⟨a,ha,Or.inr rfl⟩

/-- Local pair capacity, in terms of just the roster actually used at a node. -/
theorem card_le_roster_sq (s : Finset α) (h : Function.Injective (fun e => (p.first e, p.second e))) :
    s.card ≤ (p.roster s).card ^ 2 := calc
  s.card = (s.image (fun e => (p.first e, p.second e))).card := (card_image_of_injective s h).symm
  _ ≤ (p.roster s ×ˢ p.roster s).card := card_le_card <| image_subset_iff.mpr fun _ he =>
    mem_product.mpr ⟨p.first_mem he, p.second_mem he⟩
  _ = _ := by rw [card_product, sq]

end AffinePair

namespace Config
variable (G : Config α A B ε)

theorem card_le_rosterA_sq (s : Finset α) : s.card ≤ (G.rosterA s).card ^ 2 :=
  G.horiz.card_le_roster_sq s G.injA

theorem card_le_rosterB_sq (s : Finset α) : s.card ≤ (G.rosterB s).card ^ 2 :=
  G.vert.card_le_roster_sq s G.injB

variable [Fintype α] [Fintype A] [Fintype B]

/-- Half the four-label entropy sum minus event entropy. It is evaluated on
`uniformOn s hs`, a law on *all* of `α`, when `s` is nonempty. -/
def potential : Finset α → ℝ := uniformF G.horiz.first G.horiz.second G.vert.first G.vert.second

theorem potential_eq {s : Finset α} (hs : s.Nonempty) : G.potential s =
    (uniformOn s hs).F G.horiz.first G.horiz.second G.vert.first G.vert.second := uniformF_eq _ _ _ _ hs

theorem potential_swap : G.swap.potential = G.potential :=
  uniformF_swap_pairs G.vert.first G.vert.second G.horiz.first G.horiz.second

theorem potential_nonneg (s : Finset α) : 0 ≤ G.potential s := by
  by_cases hs : s.Nonempty
  · rw [G.potential_eq hs]; exact (uniformOn s hs).F_nonneg_of_pairs G.injA G.injB
  · simp [potential, uniformF, hs]

/-- Upper bound using the two *used* rosters. No alphabet-surjectivity needed. -/
theorem potential_le_rosters (s : Finset α) (hs : s.Nonempty) : G.potential s ≤
    Real.log ((G.rosterA s).card : ℝ) + Real.log ((G.rosterB s).card : ℝ) - Real.log (s.card : ℝ) := by
  rw [G.potential_eq hs, F, uniformOn_entropy]
  linarith only [uniformOn_H_le_log_finset s hs _ (fun _ ha => G.horiz.first_mem ha),
    uniformOn_H_le_log_finset s hs _ (fun _ ha => G.horiz.second_mem ha),
    uniformOn_H_le_log_finset s hs _ (fun _ ha => G.vert.first_mem ha),
    uniformOn_H_le_log_finset s hs _ (fun _ ha => G.vert.second_mem ha)]

/-- In particular take `s = univ` for the root deficit bound. -/
theorem potential_le (s : Finset α) (hs : s.Nonempty) {M : ℕ}
    (ha : (G.rosterA s).card ≤ M) (hb : (G.rosterB s).card ≤ M) :
    G.potential s ≤ 2 * Real.log (M : ℝ) - Real.log (s.card : ℝ) := by
  obtain ⟨e,he⟩ := hs
  have h₁ : (G.rosterA s).Nonempty := ⟨_, G.horiz.first_mem he⟩
  have h₂ : (G.rosterB s).Nonempty := ⟨_, G.vert.first_mem he⟩
  have hA := Real.log_le_log (Nat.cast_pos.mpr h₁.card_pos : 0 < ((G.rosterA s).card : ℝ))
    (Nat.cast_le.mpr ha)
  have hB := Real.log_le_log (Nat.cast_pos.mpr h₂.card_pos : 0 < ((G.rosterB s).card : ℝ))
    (Nat.cast_le.mpr hb)
  linarith only [G.potential_le_rosters s ⟨e,he⟩, hA, hB]

theorem potential_full_le [Nonempty α] {M : ℕ} (ha : Fintype.card A ≤ M) (hb : Fintype.card B ≤ M) :
    G.potential univ ≤ 2 * Real.log (M : ℝ) - Real.log (Fintype.card α : ℝ) := by
  simpa using G.potential_le univ univ_nonempty ((card_le_univ _).trans ha) ((card_le_univ _).trans hb)

omit [Fintype α] in
private theorem reads_of_disjoint {J : α → Bool} {s : Finset α} {r : Bool → Finset L}
    (hd : Disjoint (r true) (r false)) (X : α → L) (hm : ∀ e ∈ s, X e ∈ r (J e)) :
    ∀ a ∈ s, ∀ b ∈ s, X a = X b → J a = J b := by
  intro a ha b hb h
  have H := hm a ha; have H' := hm b hb; rw [h] at H
  cases ea : J a <;> cases eb : J b <;> try rfl
  · rw [ea] at H; rw [eb] at H'; exact False.elim (disjoint_left.mp hd H' H)
  · rw [ea] at H; rw [eb] at H'; exact False.elim (disjoint_left.mp hd H H')

private theorem exists_split_y [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (hy : 0 < span s G.y hs) (hxy : span s G.x hs ≤ span s G.y hs)
    (hsmall : ε * (Fintype.card α : ℝ) ≤ 1) :
    ∃ c : Finset α, c ⊆ s ∧ c.Nonempty ∧ (s \ c).Nonempty ∧
      Disjoint (G.rosterA c) (G.rosterA (s \ c)) ∧ SplitBounds G.potential s c (s \ c) := by
  obtain ⟨t,hmiss,ht,hf,hd⟩ := G.horiz.exists_cut s hs hy hxy hsmall
  let J := AffinePair.below G.y t
  let c (j : Bool) := s.filter (fun e => J e = j)
  have hm (e : α) (he : e ∈ s) : e ∈ c (J e) := mem_filter.mpr ⟨he,rfl⟩
  have read₁ := reads_of_disjoint (J := J) (r := fun j => G.rosterA (c j)) hd G.horiz.first
    (fun e he => G.horiz.first_mem (hm e he))
  have read₂ := reads_of_disjoint (J := J) (r := fun j => G.rosterA (c j)) hd G.horiz.second
    (fun e he => G.horiz.second_mem (hm e he))
  let score (l : B) := G.vert.slope l * t + G.vert.intercept l
  have on (e : α) (_ : e ∈ s) (hj : J e = true) : score (G.vert.first e) < score (G.vert.second e) := by
    apply sub_pos.mp
    rw [show score (G.vert.second e) - score (G.vert.first e) = _ from G.vert.eval_sub e t]
    exact mul_pos (sub_pos.mpr (G.vert.ordered e)) (sub_pos.mpr (of_decide_eq_true hj))
  have off (e : α) (he : e ∈ s) (hj : J e = false) : score (G.vert.second e) < score (G.vert.first e) := by
    apply sub_neg.mp
    rw [show score (G.vert.second e) - score (G.vert.first e) = _ from G.vert.eval_sub e t]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (G.vert.ordered e))
      (sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false hj)) (hmiss e he).symm))
  have charge : SplitBounds G.swap.potential s (c true) (c false) :=
    uniform_splitBounds hs J score score ht hf G.injB G.injA read₁ read₂ on off
  have comp : s \ c true = c false := by
    ext e; simp only [c, mem_sdiff, mem_filter]; cases J e <;> simp
  rw [G.potential_swap] at charge
  exact ⟨c true, filter_subset _ _, ht, comp.symm ▸ hf, comp.symm ▸ hd, comp.symm ▸ charge⟩

/-- Main recursion-facing split certificate. Only the global small-slope
condition and a node of size at least two are needed. The two children have
separated **same-copy unions of both slots** in at least one color, and the
same children give both inequalities of `SplitBounds`. -/
theorem exists_split_of_le [DecidableEq α] (hsmall : ε * (Fintype.card α : ℝ) ≤ 1)
    (s : Finset α) (hs : 2 ≤ s.card) :
    ∃ c : Finset α, c ⊆ s ∧ c.Nonempty ∧ (s \ c).Nonempty ∧
      (Disjoint (G.rosterA c) (G.rosterA (s \ c)) ∨ Disjoint (G.rosterB c) (G.rosterB (s \ c))) ∧
      SplitBounds G.potential s c (s \ c) := by
  have hn : s.Nonempty := card_pos.mp (by omega)
  have hpos := G.max_span_pos s hs
  rcases le_total (span s G.x hn) (span s G.y hn) with hxy | hyx
  · rw [max_eq_right hxy] at hpos
    obtain ⟨c,hc,hl,hr,hd,h⟩ := G.exists_split_y s hn hpos hxy hsmall
    exact ⟨c,hc,hl,hr,Or.inl hd,h⟩
  · rw [max_eq_left hyx] at hpos
    obtain ⟨c,hc,hl,hr,hd,h⟩ := G.swap.exists_split_y s hn hpos hyx hsmall
    rw [G.potential_swap] at h
    exact ⟨c,hc,hl,hr,Or.inr hd,h⟩

/-- Strict smallness version of `exists_split_of_le`. -/
theorem exists_split [DecidableEq α] (hsmall : ε * (Fintype.card α : ℝ) < 1)
    (s : Finset α) (hs : 2 ≤ s.card) :
    ∃ c : Finset α, c ⊆ s ∧ c.Nonempty ∧ (s \ c).Nonempty ∧
      (Disjoint (G.rosterA c) (G.rosterA (s \ c)) ∨ Disjoint (G.rosterB c) (G.rosterB (s \ c))) ∧
      SplitBounds G.potential s c (s \ c) :=
  G.exists_split_of_le hsmall.le s hs

end Config

/-- Raw coefficient-pair version of one color. Conditions are imposed only
on the designated events `e ∈ P`, not the ambient (possibly infinite) type. -/
structure CoeffPair {E : Type*} (P : Finset E) (ε : ℝ) (u v : E → ℝ) where
  first : E → ℝ × ℝ
  second : E → ℝ × ℝ
  onFirst : ∀ e ∈ P, v e = (first e).1 * u e + (first e).2
  onSecond : ∀ e ∈ P, v e = (second e).1 * u e + (second e).2
  ordered : ∀ e ∈ P, (first e).1 < (second e).1
  smallFirst : ∀ e ∈ P, |(first e).1| ≤ ε
  smallSecond : ∀ e ∈ P, |(second e).1| ≤ ε

namespace CoeffPair
variable {E : Type*} {P : Finset E} {u v : E → ℝ} (p : CoeffPair P ε u v)

/-- One global finite roster for the two named slots. Equal coefficient pairs
are literally the same label wherever they occur. -/
def names : Finset (ℝ × ℝ) := P.image p.first ∪ P.image p.second

def asAffinePair : AffinePair P p.names ε (fun e => u e.val) (fun e => v e.val) where
  first e := ⟨p.first e, mem_union_left _ (mem_image_of_mem _ e.property)⟩
  second e := ⟨p.second e, mem_union_right _ (mem_image_of_mem _ e.property)⟩
  slope l := l.val.1
  intercept l := l.val.2
  onFirst e := p.onFirst _ e.property
  onSecond e := p.onSecond _ e.property
  ordered e := p.ordered _ e.property
  smallFirst e := p.smallFirst _ e.property
  smallSecond e := p.smallSecond _ e.property

end CoeffPair

/-- Construct the system for a finite set of real positions from the four
raw slot maps `ℝ × ℝ → ℝ × ℝ`. The horizontal equations use `y = a*x+b`,
the vertical ones `x = c*y+d`. Its event space is the full subtype `↥P`. -/
def Config.ofPositions (P : Finset (ℝ × ℝ)) (H : CoeffPair P ε Prod.fst Prod.snd)
    (V : CoeffPair P ε Prod.snd Prod.fst) : Config P H.names V.names ε where
  x e := e.val.1
  y e := e.val.2
  injective := fun _ _ h => Subtype.ext h
  horiz := H.asAffinePair
  vert := V.asAffinePair

end
end Erdos101.NearAxisGap
