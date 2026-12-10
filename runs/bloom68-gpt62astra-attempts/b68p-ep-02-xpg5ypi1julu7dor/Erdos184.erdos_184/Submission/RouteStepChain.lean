import Submission.Core

/-! Oriented chains for routing a single slot.  `more` exposes the *first* rod;
`snoc` extends a chain at its last exit. -/
namespace EG.Route
open Finset
open scoped Classical

structure Piece where
  rod : Rod
  rev : Bool

namespace Piece

def entry (r : Piece) := if r.rev then r.rod.c else r.rod.a
def exit (r : Piece) := if r.rev then r.rod.a else r.rod.c

theorem tips_eq (r : Piece) : r.rod.tips = {r.entry, r.exit} := by
  rcases r with ⟨p, _ | _⟩ <;> ext <;> simp [Rod.tips, entry, exit, or_comm]

theorem verts_eq (r : Piece) : r.rod.verts = {r.entry, r.rod.b, r.exit} := by
  rcases r with ⟨p, _ | _⟩ <;> ext <;> simp [Rod.verts, entry, exit, or_comm, or_left_comm]

theorem edges_eq (r : Piece) : r.rod.edges = {s(r.entry,r.rod.b), s(r.rod.b,r.exit)} := by
  rcases r with ⟨p, _ | _⟩ <;> ext <;> simp [Rod.edges, entry, exit, Sym2.eq_swap, or_comm]

theorem entry_tip (r : Piece) : r.entry ∈ r.rod.tips := by simp [tips_eq]
theorem exit_tip (r : Piece) : r.exit ∈ r.rod.tips := by simp [tips_eq]

theorem of_tip {p : Rod} {x : ℕ} (h : x ∈ p.tips) : ∃ r : Piece, r.rod = p ∧ r.entry = x := by
  simp only [Rod.tips, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · exact ⟨⟨p,false⟩, rfl, rfl⟩
  · exact ⟨⟨p,true⟩, rfl, rfl⟩

theorem distinct {r : Piece} (h : r.rod.a ≠ r.rod.b ∧ r.rod.b ≠ r.rod.c ∧ r.rod.a ≠ r.rod.c) :
    r.entry ≠ r.rod.b ∧ r.rod.b ≠ r.exit ∧ r.entry ≠ r.exit := by
  rcases r with ⟨p, _ | _⟩
  · exact h
  · exact ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

end Piece

structure Geometry (P : Finset Rod) (opts : ℕ → Finset ℕ) : Prop where
  shape : ∀ p ∈ P, p.a ≠ p.b ∧ p.b ≠ p.c ∧ p.a ≠ p.c
  sep : (P : Set Rod).PairwiseDisjoint Rod.verts
  blue : ∀ p ∈ P, ∀ x ∈ p.tips, ∀ q ∈ P, Disjoint (opts x) q.verts

inductive Chain where
  | one (r : Piece)
  | more (r : Piece) (b : ℕ) (t : Chain)

namespace Chain

def first : Chain → Piece | one r | more r _ _ => r
def last : Chain → Piece | one r => r | more _ _ t => t.last
def rods : Chain → Finset Rod | one r => {r.rod} | more r _ t => insert r.rod t.rods
def blues : Chain → Finset ℕ | one _ => ∅ | more _ b t => insert b t.blues

def Valid (P : Finset Rod) (opts : ℕ → Finset ℕ) : Chain → Prop
  | one r => r.rod ∈ P
  | more r b t => t.Valid P opts ∧ r.rod ∈ P ∧ r.rod ∉ t.rods ∧ b ∈ opts r.exit ∧
                    b ∈ opts t.first.entry ∧ b ∉ t.blues

variable {P : Finset Rod} {opts : ℕ → Finset ℕ} {c : Chain}

theorem first_mem (c : Chain) : c.first.rod ∈ c.rods := by cases c <;> simp [first, rods]
theorem last_mem (c : Chain) : c.last.rod ∈ c.rods := by induction c <;> simp_all [last, rods]
theorem sub (h : c.Valid P opts) : c.rods ⊆ P := by
  induction c with
  | one r => exact singleton_subset_iff.mpr h
  | more r b t ih => exact insert_subset h.2.1 (ih h.1)

theorem card_eq (h : c.Valid P opts) : c.rods.card = c.blues.card + 1 := by
  induction c with
  | one r => simp [rods, blues]
  | more r b t ih => simp [rods, blues, card_insert_of_notMem h.2.2.1,
        card_insert_of_notMem h.2.2.2.2.2, ih h.1]

/-- Put a new rod after the last rod (in contrast with `more`, which prepends one). -/
def snoc : Chain → ℕ → Piece → Chain
  | one r, b, p => more r b (one p)
  | more r a t, b, p => more r a (t.snoc b p)

@[simp] theorem first_snoc (c : Chain) (b : ℕ) (p : Piece) : (c.snoc b p).first = c.first := by
  cases c <;> rfl
@[simp] theorem rods_snoc (c : Chain) (b : ℕ) (p : Piece) :
    (c.snoc b p).rods = insert p.rod c.rods := by
  induction c with
  | one r => ext; simp [snoc, rods, or_comm]
  | more r a t ih => simp [snoc, rods, ih, insert_comm]
@[simp] theorem blues_snoc (c : Chain) (b : ℕ) (p : Piece) :
    (c.snoc b p).blues = insert b c.blues := by
  induction c <;> simp [snoc, blues, *, insert_comm]

theorem valid_snoc (h : c.Valid P opts) {p : Piece} (hp : p.rod ∈ P) (hn : p.rod ∉ c.rods)
    {b : ℕ} (hf : b ∉ c.blues) (hx : b ∈ opts c.last.exit) (hy : b ∈ opts p.entry) :
    (c.snoc b p).Valid P opts := by
  induction c with
  | one r =>
    exact ⟨hp, h, by simpa [rods, ne_comm] using hn, hx, hy, by simp [blues]⟩
  | more r a t ih =>
    obtain ⟨ht, hr, hrn, ha, hat, han⟩ := h
    simp only [rods, mem_insert, not_or] at hn
    simp only [blues, mem_insert, not_or] at hf
    exact ⟨ih ht hn.2 hf.2 hx, hr, by simp [Ne.symm hn.1, hrn], ha, by simpa using hat,
      by simp [Ne.symm hf.1, han]⟩

/-- The set of attainable sizes has a maximum. Fresh choices of the last exit there
cannot be available at any tip of a rod outside the chain. -/
theorem exists_stalled (hn : P.Nonempty) (opts : ℕ → Finset ℕ) :
    ∃ c : Chain, c.Valid P opts ∧ ∀ p ∈ P \ c.rods, ∀ z ∈ p.tips,
      Disjoint (opts c.last.exit \ c.blues) (opts z) := by
  classical
  let sizes := (range (P.card + 1)).filter fun n => ∃ c : Chain, c.Valid P opts ∧ c.rods.card = n
  have mem {c : Chain} (h : c.Valid P opts) : c.rods.card ∈ sizes :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card (sub h))), c, h, rfl⟩
  obtain ⟨p₀, hp₀⟩ := hn
  have oneValid : (one ⟨p₀,false⟩).Valid P opts := hp₀
  obtain ⟨n, hn, hmax⟩ := exists_max_image sizes id ⟨_, mem oneValid⟩
  obtain ⟨c, h, rfl⟩ : ∃ c : Chain, c.Valid P opts ∧ c.rods.card = n := (mem_filter.mp hn).2
  refine ⟨c, h, ?_⟩
  intro p hp z hz
  apply disjoint_left.mpr
  intro b hb hz'
  obtain ⟨r, rfl, he⟩ := Piece.of_tip hz
  obtain ⟨hp, hnew⟩ := mem_sdiff.mp hp
  obtain ⟨hx, hf⟩ := mem_sdiff.mp hb
  have hh := valid_snoc h hp hnew hf hx (he ▸ hz')
  have bad := hmax _ (mem hh)
  simp [card_insert_of_notMem hnew] at bad

end Chain
end EG.Route
