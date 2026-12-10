import Submission.LowerGeometry

/-!
# Exact high-join coordinates

Choose the horizontal displacement first. At that fixed displacement each
mixed determinant imposes just one lower bound on the vertical displacement.
A finite sum of absolute values plus one strictly dominates each entry, even
without nonemptiness hypotheses. There are no genericity or limiting steps.
-/

open EuclideanGeometry

namespace Erdos107.Lower

noncomputable section

def shift (v : ℝ²) (s : Finset ℝ²) : Finset ℝ² := s.map (addRightEmbedding v)

lemma mem_shift_iff {p v : ℝ²} {s : Finset ℝ²} : p ∈ shift v s ↔ ∃ a ∈ s, a + v = p :=
  Finset.mem_map

lemma mem_shift {p : ℝ²} {s : Finset ℝ²} (v : ℝ²) (h : p ∈ s) : p + v ∈ shift v s :=
  mem_shift_iff.mpr ⟨p, h, rfl⟩

@[simp] lemma card_shift (v : ℝ²) (s : Finset ℝ²) : (shift v s).card = s.card :=
  Finset.card_map _

@[simp] lemma turn_translate (a b c v : ℝ²) : turn (a + v) (b + v) (c + v) = turn a b c := by
  simp [turn]

lemma onTriples_shift {s : Finset ℝ²} {v : ℝ²} {f : ℝ → Prop} :
    OnTriples (shift v s) f ↔ OnTriples s f := by
  constructor
  · intro h a ha b hb c hc hab hbc
    simpa only [turn_translate] using h (mem_shift v ha) (mem_shift v hb) (mem_shift v hc)
      (by simpa using hab) (by simpa using hbc)
  · intro h a ha b hb c hc hab hbc
    obtain ⟨a, ha₀, rfl⟩ := mem_shift_iff.mp ha
    obtain ⟨b, hb₀, rfl⟩ := mem_shift_iff.mp hb
    obtain ⟨c, hc₀, rfl⟩ := mem_shift_iff.mp hc
    rw [turn_translate]
    exact h ha₀ hb₀ hc₀ (by simpa using hab) (by simpa using hbc)

lemma TriangleFree.unshift {s : Finset ℝ²} {v : ℝ²} (h : TriangleFree (shift v s)) :
    TriangleFree s := by
  intro a ha b hb c hc p hp hab hbc hca
  exact h (mem_shift v ha) (mem_shift v hb) (mem_shift v hc) (mem_shift v hp)
    (by simpa using hab) (by simpa using hbc) (by simpa using hca)

lemma Regular.shift {s : Finset ℝ²} (h : Regular s) (v : ℝ²) : Regular (shift v s) := by
  refine ⟨?_, onTriples_shift.mpr h.nonflat⟩
  intro a ha b hb hab
  obtain ⟨a, ha₀, rfl⟩ := mem_shift_iff.mp ha
  obtain ⟨b, hb₀, rfl⟩ := mem_shift_iff.mp hb
  have eq : a 0 = b 0 := by simpa using hab
  rw [h.xInj ha₀ hb₀ eq]

/-- A strict upper bound on a finite table of real numbers. -/
def roof {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ := (∑ i, |f i|) + 1

lemma lt_roof {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : f i < roof f := by
  have h : |f i| ≤ ∑ j, |f j| :=
    Finset.single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)
  unfold roof
  linarith [le_abs_self (f i)]

/-- Greater than every `left.x - right.x`. -/
def dx (l r : Finset ℝ²) : ℝ := roof (fun z : l × r => z.1.1 0 - z.2.1 0)

/-- Threshold on `dy` for putting a right point strictly above an oriented left secant. -/
def leftHeight (l r : Finset ℝ²) (z : l × l × r) : ℝ :=
  let a := z.1.1
  let b := z.2.1.1
  let c := z.2.2.1
  a 1 - c 1 + (b 1 - a 1) * (c 0 + dx l r - a 0) / (b 0 - a 0)

/-- Threshold on `dy` for putting a left point strictly below a translated right secant. -/
def rightHeight (l r : Finset ℝ²) (z : l × r × r) : ℝ :=
  let a := z.1.1
  let b := z.2.1.1
  let c := z.2.2.1
  a 1 - b 1 + (c 1 - b 1) * (b 0 + dx l r - a 0) / (c 0 - b 0)

def dy (l r : Finset ℝ²) : ℝ := max (roof (leftHeight l r)) (roof (rightHeight l r))

def displacement (l r : Finset ℝ²) : ℝ² := !₂[dx l r, dy l r]

/-- Explicit realization of all order and mixed-triple requirements of a high join. -/
theorem high_shift (l r : Finset ℝ²) : High l (shift (displacement l r) r) := by
  constructor
  · intro a ha b hb
    obtain ⟨b, hb₀, rfl⟩ := mem_shift_iff.mp hb
    have hh := lt_roof (fun z : l × r => z.1.1 0 - z.2.1 0) (⟨a, ha⟩, ⟨b, hb₀⟩)
    change a 0 - b 0 < dx l r at hh
    change a 0 < b 0 + dx l r
    linarith
  · intro a ha b hb c hc hab
    obtain ⟨c, hc₀, rfl⟩ := mem_shift_iff.mp hc
    have hh := (lt_roof (leftHeight l r) (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc₀⟩)).trans_le
      (le_max_left _ (roof (rightHeight l r)))
    change a 1 - c 1 + (b 1 - a 1) * (c 0 + dx l r - a 0) / (b 0 - a 0) < dy l r at hh
    have hdiv : (b 1 - a 1) * (c 0 + dx l r - a 0) / (b 0 - a 0) < c 1 + dy l r - a 1 := by
      linarith only [hh]
    have hmul := (div_lt_iff₀ (sub_pos.mpr hab)).mp hdiv
    change 0 < (b 0 - a 0) * (c 1 + dy l r - a 1) - (b 1 - a 1) * (c 0 + dx l r - a 0)
    linarith only [hmul]
  · intro a ha b hb c hc hbc
    obtain ⟨b, hb₀, rfl⟩ := mem_shift_iff.mp hb
    obtain ⟨c, hc₀, rfl⟩ := mem_shift_iff.mp hc
    have hbc' : b 0 < c 0 := by simpa only [PiLp.add_apply, add_lt_add_iff_right] using hbc
    have hh := (lt_roof (rightHeight l r) (⟨a, ha⟩, ⟨b, hb₀⟩, ⟨c, hc₀⟩)).trans_le
      (le_max_right (roof (leftHeight l r)) _)
    change a 1 - b 1 + (c 1 - b 1) * (b 0 + dx l r - a 0) / (c 0 - b 0) < dy l r at hh
    have hdiv : (c 1 - b 1) * (b 0 + dx l r - a 0) / (c 0 - b 0) < b 1 + dy l r - a 1 := by
      linarith only [hh]
    have hmul := (div_lt_iff₀ (sub_pos.mpr hbc')).mp hdiv
    change (b 0 + dx l r - a 0) * (c 1 + dy l r - a 1) -
      (b 1 + dy l r - a 1) * (c 0 + dx l r - a 0) < 0
    linarith only [hmul]

/-- Binary operation on actual planar finsets, without any existentially chosen coordinates. -/
def highJoin (l r : Finset ℝ²) : Finset ℝ² := l ∪ shift (displacement l r) r

end
end Erdos107.Lower
