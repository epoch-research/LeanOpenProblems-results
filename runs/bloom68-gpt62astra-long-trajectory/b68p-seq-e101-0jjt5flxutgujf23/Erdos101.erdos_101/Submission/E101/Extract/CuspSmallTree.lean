import Mathlib
import Submission.E101.Extract.CuspSmallCut

/-! # Ordered trees and their candidate rectangles

The same tree is used for both diagonal information budgets. Both roles of
one bank can use its full physical candidate list. Thus the four cross-role
rectangles can even be represented by the *same* rectangle: a sending list
is partitioned, and a receiving list is copied verbatim into both children.
-/
namespace E101.CuspSmall

noncomputable section
open Finset E101.CuspInfo
open scoped Classical

variable {ρ K : Type*} {N : ℕ}

abbrev Roles (ρ : Type*) (N : ℕ) := Sender → Names ρ N

def other : Sender → Sender | .fst => .snd | .snd => .fst

/-- A certificate on the existing row-test tree (not a second tree on label pairs). -/
def Certified (K : Type*) [LT K] (F : Roles ρ N) : CuspInfo.Tree ρ → Finset ρ → Prop
  | .leaf, s => s.card ≤ 1
  | .cut d T lo hi, s => Ordered K s (F (other d)) (F d) T ∧
      Certified K F lo (fiber s T false) ∧ Certified K F hi (fiber s T true)

/-- Build the tree from a local oracle. Its two nonempty fibers are proper
subtables, so the recursion always reaches singleton rows. -/
theorem tree_of_splits [LT K] {F : Roles ρ N} {R : Finset ρ}
    (split : ∀ s ⊆ R, 1 < s.card → ∃ d T, Ordered K s (F (other d)) (F d) T) :
    ∃ t, Certified K F t R := by
  suffices aux : ∀ s ⊆ R, ∃ t, Certified K F t s from aux R Subset.rfl
  intro s; induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    by_cases hm : s.card ≤ 1
    · exact ⟨.leaf, hm⟩
    obtain ⟨d,T,h⟩ := split s hs (lt_of_not_ge hm)
    have sub (b) : fiber s T b ⊂ s := by
      apply (ssubset_iff_of_subset (fiber_subset ..)).mpr
      obtain ⟨r,hr⟩ := h.nonempty (!b)
      obtain ⟨hr,ht⟩ := mem_fiber.mp hr
      exact ⟨r,hr,by simp [ht]⟩
    obtain ⟨l,hl⟩ := ih _ (sub false) ((fiber_subset ..).trans hs)
    obtain ⟨r,hr⟩ := ih _ (sub true) ((fiber_subset ..).trans hs)
    exact ⟨.cut d T l r,h,hl,hr⟩

def Board.roles [Field K] [LinearOrder K] [IsStrictOrderedRing K] (D : Board ρ K N) : Roles ρ N
  | .fst => D.H.name
  | .snd => D.V.name

theorem Board.tree [Field K] [LinearOrder K] [IsStrictOrderedRing K] (D : Board ρ K N)
    (small : (N:K)^2*D.u*D.v < 1) : ∃ t, Certified K D.roles t D.rows := by
  apply tree_of_splits; intro s hs hm
  rcases D.ordered_split small hs hm with ⟨θ,_,h⟩ | ⟨θ,_,h⟩
  · exact ⟨.snd,_,h⟩
  · exact ⟨.fst,_,h⟩

theorem Certified.resolves [LT K] {F : Roles ρ N} {t : CuspInfo.Tree ρ} {s : Finset ρ}
    (h : Certified K F t s) : t.Resolves s := by
  induction t generalizing s with
  | leaf => exact h
  | cut d T lo hi il ir => exact ⟨il h.2.1, ir h.2.2⟩

theorem Certified.readable [LT K] {F : Roles ρ N} {t : CuspInfo.Tree ρ} {s : Finset ρ}
    (h : Certified K F t s) (i : Bool) : t.Readable s (F .fst i) (F .snd i) := by
  induction t generalizing s with
  | leaf => trivial
  | cut d T lo hi il ir =>
    obtain ⟨cut,hl,hr⟩ := h
    obtain ⟨bit,hb⟩ := cut.partition
    refine ⟨?_, il hl, ir hr⟩
    cases d <;> exact reads_of_function bit (hb i)

/-- Candidate rectangle with shared physical lists in each bank. -/
abbrev Frame (N : ℕ) := Sender → Finset (Fin N)

def Frame.Covers (C : Frame N) (s : Finset ρ) (F : Roles ρ N) : Prop :=
  ∀ d i r, r ∈ s → F d i r ∈ C d

def Frame.area (C : Frame N) : ℝ := (C .fst).card * ((C .snd).card : ℝ)

def Frame.child (C : Frame N) (d : Sender) (bit : Fin N → Bool) (b : Bool) : Frame N :=
  fun j => if j = d then fiber (C d) bit b else C j

@[simp] lemma Frame.child_send (C : Frame N) (d : Sender) (bit : Fin N → Bool) (b : Bool) :
    C.child d bit b d = fiber (C d) bit b := by simp [Frame.child]

@[simp] lemma Frame.child_recv (C : Frame N) (d : Sender) (bit : Fin N → Bool) (b : Bool) :
    C.child d bit b (other d) = C (other d) := by cases d <;> simp [Frame.child, other]

lemma Frame.area_as (C : Frame N) (d : Sender) :
    C.area = ((C d).card:ℝ)*(C (other d)).card := by cases d <;> simp [Frame.area, other, mul_comm]

/-- Area conservation, including unused pairs. Applied recursively this is
exactly the disjoint-rectangle bound for a stopping antichain. -/
theorem Frame.area_children (C : Frame N) (d : Sender) (bit : Fin N → Bool) :
    (C.child d bit false).area + (C.child d bit true).area = C.area := by
  rw [(C.child d bit false).area_as d, (C.child d bit true).area_as d, C.area_as d]
  simp only [Frame.child_send, Frame.child_recv, ← add_mul, ← Nat.cast_add, card_branches]

lemma Frame.Covers.child {C : Frame N} {s : Finset ρ} {F : Roles ρ N} (h : C.Covers s F)
    {d : Sender} {T : ρ → Bool} {bit : Fin N → Bool} (hb : ∀ i r, r ∈ s → T r = bit (F d i r))
    (b : Bool) : (C.child d bit b).Covers (fiber s T b) F := by
  intro j i r hr; obtain ⟨hr,ht⟩ := mem_fiber.mp hr
  by_cases he : j = d
  · subst j; rw [Frame.child_send]; exact mem_fiber.mpr ⟨h d i r hr, (hb i r hr).symm.trans ht⟩
  · simpa [Frame.child, he] using h j i r hr

/-- Within-bank pair capacity at a node, not a disjointness assertion between nodes. -/
lemma Frame.Covers.capacity {C : Frame N} {s : Finset ρ} {F : Roles ρ N} (h : C.Covers s F)
    (d : Sender) (inj : Set.InjOn (joint (F d false) (F d true)) s) :
    (s.card:ℝ) ≤ ((C d).card:ℝ)^2 := by
  have hh := card_le_card_of_injOn _ (t := C d ×ˢ C d)
    (fun _ hr => mem_product.mpr ⟨h d false _ hr, h d true _ hr⟩) inj
  rw [card_product, ← sq] at hh; exact_mod_cast hh

def Frame.Good (C : Frame N) (a : ℝ) (s : Finset ρ) : Prop := a*C.area ≤ s.card

/-- At a good node either bank has enough rows per squared list size. -/
theorem Frame.good_square {C : Frame N} {s : Finset ρ} {F : Roles ρ N} (h : C.Covers s F)
    (hn : s.Nonempty) (inj : ∀ d, Set.InjOn (joint (F d false) (F d true)) s)
    {a : ℝ} (ha : 0 ≤ a) (good : C.Good a s) (d : Sender) : a^2*((C d).card:ℝ)^2 ≤ s.card := by
  obtain ⟨r,hr⟩ := hn
  have hp : (0:ℝ) < (C (other d)).card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,h _ false r hr⟩)
  have hg : a*(C d).card*(C (other d)).card ≤ (s.card:ℝ) := by
    simpa only [Frame.Good, C.area_as d, mul_assoc] using good
  have hk := hg.trans (h.capacity _ (inj (other d)))
  rw [sq] at hk
  have hh := le_of_mul_le_mul_right hk hp
  nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg ha (Nat.cast_nonneg (C d).card)), hg]

/-- A good child cannot be arbitrarily small: **the receiver list was not pruned**. -/
theorem Frame.child_jump {C : Frame N} {s : Finset ρ} {F : Roles ρ N} (h : C.Covers s F)
    (inj : ∀ d, Set.InjOn (joint (F d false) (F d true)) s) {d : Sender} {T : ρ → Bool}
    {bit : Fin N → Bool} (hb : ∀ i r, r ∈ s → T r = bit (F d i r)) (b : Bool)
    (hn : (fiber s T b).Nonempty) {a : ℝ} (ha : 0 ≤ a) (good : (C.child d bit b).Good a (fiber s T b)) :
    a^2*s.card ≤ (fiber s T b).card := by
  have hh := Frame.good_square (h.child hb b) hn (fun j => (inj j).mono (fiber_subset ..)) ha good (other d)
  rw [Frame.child_recv] at hh
  exact (mul_le_mul_of_nonneg_left (h.capacity _ (inj (other d))) (sq_nonneg a)).trans hh

end
end E101.CuspSmall
