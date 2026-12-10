import Submission.StarWindowParityColorTerminals
import Submission.StarWindowColorPalettes

/-!
# Actual whole-color parity repair

Only shared colors omit atoms. Private colors are loops at their original
host. The finite table below is constructed from the fixed endpoint-host
multigraph; neither retained parity nor an omission budget is an assumption.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowExecution
open StarWindowParityColor StarWindowColor
variable {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
variable (m : H → ℕ) (q : ℕ) (color : I → Label m q)
variable (left right : I → H) (tau : I → ℕ)

def colorAtoms (c : Label m q) : Finset I := Finset.univ.filter fun i => color i = c

/-- The original atom IDs, not individual half-edges, are selected by parity. -/
structure ParityRepair where
  shared : Fin q → Finset I
  subset : ∀ c, shared c ⊆ colorAtoms m q color (.inr c)
  count : ∀ c, (shared c).card ≤ Fintype.card H - 1
  even : ∀ c v, Even (degree left right (colorAtoms m q color (.inr c) \ shared c) v)
  debt : (∑ c, ∑ i ∈ shared c, tau i) ≤ 2 * q * Fintype.card H

/-- Fixed endpoint-host parity is discharged by the existing whole-atom
forest theorem, independently of every later connector choice. -/
theorem exists_parityRepair (htau : ∀ i, tau i ≤ 2) :
    Nonempty (ParityRepair m q color left right tau) := by
  obtain ⟨O, hO, hb⟩ := exists_shared_omissions left right
    (fun c => colorAtoms m q color (.inr c)) tau (fun _ i _ => htau i)
  exact ⟨⟨O, fun c => (hO c).1, fun c => (hO c).2.1,
    fun c => (hO c).2.2, hb⟩⟩

namespace ParityRepair
variable {m q color left right tau} (A : ParityRepair m q color left right tau)

/-- Every omission is from a shared color, in its original palette. -/
def omitted : Finset I := Finset.univ.biUnion A.shared

def kept : Finset I := Finset.univ \ A.omitted

def retained (c : Label m q) : Finset I := A.kept.filter fun i => color i = c

lemma mem_omitted (i : I) : i ∈ A.omitted ↔ ∃ c, i ∈ A.shared c := by
  simp [omitted]

lemma omitted_color {i : I} {c : Fin q} (hi : i ∈ A.shared c) : color i = .inr c :=
  (Finset.mem_filter.mp (A.subset c hi)).2

lemma shared_disjoint : Pairwise fun c d => Disjoint (A.shared c) (A.shared d) := by
  intro c d hcd
  apply Finset.disjoint_left.mpr
  intro i hi hd
  exact hcd (Sum.inr.inj ((A.omitted_color hi).symm.trans (A.omitted_color hd)))

lemma shared_mem_iff (i : I) (c : Fin q) (hc : color i = .inr c) :
    i ∈ A.omitted ↔ i ∈ A.shared c := by
  rw [A.mem_omitted]
  constructor
  · rintro ⟨d, hd⟩
    have he : d = c := Sum.inr.inj ((A.omitted_color hd).symm.trans hc)
    exact he ▸ hd
  · exact fun hi => ⟨c, hi⟩

lemma private_not_omitted (i : I) (h : H) (c : Fin (16 * m h))
    (hc : color i = .inl ⟨h,c⟩) : i ∉ A.omitted := by
  rw [A.mem_omitted]
  rintro ⟨d, hd⟩
  have he := (A.omitted_color hd).symm.trans hc
  cases he

lemma retained_shared (c : Fin q) :
    A.retained (.inr c) = colorAtoms m q color (.inr c) \ A.shared c := by
  ext i
  simp only [retained, kept, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and, colorAtoms]
  constructor
  · rintro ⟨hn,hc⟩
    exact ⟨hc, fun hi => hn ((A.shared_mem_iff i c hc).mpr hi)⟩
  · rintro ⟨hc,hn⟩
    exact ⟨fun hi => hn ((A.shared_mem_iff i c hc).mp hi),hc⟩

lemma retained_private (h : H) (c : Fin (16 * m h)) :
    A.retained (.inl ⟨h,c⟩) = colorAtoms m q color (.inl ⟨h,c⟩) := by
  ext i
  simp only [retained, kept, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and, colorAtoms]
  exact ⟨And.right, fun hc => ⟨A.private_not_omitted i h c hc,hc⟩⟩

/-- Every actual retained host/color incidence is even. Loops are counted
TWICE, rather than erased as an irrelevant simple-graph diagonal. -/
theorem retained_even
    (hprivate : ∀ i h c, color i = .inl ⟨h,c⟩ → left i = h ∧ right i = h)
    (c : Label m q) (v : H) : Even (degree left right (A.retained c) v) := by
  cases c with
  | inr c => rw [A.retained_shared]; exact A.even c v
  | inl c =>
    rcases c with ⟨h,c⟩
    rw [A.retained_private]
    unfold degree
    apply Finset.even_sum
    intro i hi
    have he := hprivate i h c (Finset.mem_filter.mp hi).2
    rw [incidence, he.1, he.2]
    exact ⟨_, rfl⟩

lemma omission_debt_exact : (∑ i ∈ A.omitted, tau i) = ∑ c, ∑ i ∈ A.shared c, tau i := by
  apply Finset.sum_biUnion
  intro c _ d _ hcd
  exact A.shared_disjoint hcd

/-- Exact whole-ID union billing; no duplicate atom receives two charges. -/
theorem omission_debt : (∑ i ∈ A.omitted, tau i) ≤ 2 * q * Fintype.card H := by
  rw [A.omission_debt_exact]
  exact A.debt

lemma omission_count : A.omitted.card ≤ q * (Fintype.card H - 1) := by
  calc
    A.omitted.card = ∑ c : Fin q, (A.shared c).card := by
      apply Finset.card_biUnion
      intro c _ d _ hcd
      exact A.shared_disjoint hcd
    _ ≤ ∑ _c : Fin q, (Fintype.card H - 1) := Finset.sum_le_sum fun c _ => A.count c
    _ = _ := by simp
end ParityRepair
end StarWindowExecution
