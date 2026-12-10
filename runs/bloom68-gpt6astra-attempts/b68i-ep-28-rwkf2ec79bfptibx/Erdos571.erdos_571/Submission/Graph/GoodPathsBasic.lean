import Submission.Graph.UpperInterface

/-!
# Recursive good paths

Admissibility requires *every* proper positive contiguous subpath to be good.
Goodness adds a bound on the entire admissible ordered-endpoint fiber.
-/

namespace Erdos571Proof.GoodPaths

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
/-- The recursion is on the length, including all proper contiguous subpaths. -/
noncomputable def Good (f : ℕ → ℕ) (j : ℕ) (p : Path G j) : Prop :=
  let A := fun q : Path G j => ∀ len, 1 ≤ len → len < j →
    ∀ offset (h : offset + len ≤ j), Good f len (q.subpath offset len h)
  A p ∧ ((univ.filter fun q : Path G j =>
    A q ∧ q.start = p.start ∧ q.finish = p.finish).card ≤ f j)
termination_by j

/-- All proper positive contiguous subpaths are good. -/
def Admissible (f : ℕ → ℕ) {j : ℕ} (p : Path G j) : Prop :=
  ∀ len, 1 ≤ len → len < j → ∀ offset (h : offset + len ≤ j),
    Good f len (p.subpath offset len h)

noncomputable def admissibleFiber (f : ℕ → ℕ) (j : ℕ) (x y : V) :
    Finset (Path G j) := by
  classical
  exact univ.filter (fun p => Admissible f p ∧ p.start = x ∧ p.finish = y)

noncomputable def goodFiber (f : ℕ → ℕ) (j : ℕ) (x y : V) :
    Finset (Path G j) := by
  classical
  exact univ.filter (fun p => Good f j p ∧ p.start = x ∧ p.finish = y)

/-- A bad admissible path, as opposed to an arbitrary nongood path. -/
def Bad (f : ℕ → ℕ) {j : ℕ} (p : Path G j) : Prop :=
  Admissible f p ∧ ¬ Good f j p

theorem good_iff (f : ℕ → ℕ) {j : ℕ} (p : Path G j) :
    Good f j p ↔ Admissible f p ∧
      (admissibleFiber (G := G) f j p.start p.finish).card ≤ f j := by
  rw [Good]
  rfl

theorem Good.admissible {f : ℕ → ℕ} {j : ℕ} {p : Path G j}
    (hp : Good f j p) : Admissible f p := (good_iff f p).mp hp |>.1

theorem Good.fiber_le {f : ℕ → ℕ} {j : ℕ} {p : Path G j}
    (hp : Good f j p) : (admissibleFiber (G := G) f j p.start p.finish).card ≤ f j :=
  (good_iff f p).mp hp |>.2

@[simp] theorem mem_admissibleFiber {f : ℕ → ℕ} {j : ℕ} {x y : V} {p : Path G j} :
    p ∈ admissibleFiber f j x y ↔ Admissible f p ∧ p.start = x ∧ p.finish = y := by
  classical
  simp [admissibleFiber]

@[simp] theorem mem_goodFiber {f : ℕ → ℕ} {j : ℕ} {x y : V} {p : Path G j} :
    p ∈ goodFiber f j x y ↔ Good f j p ∧ p.start = x ∧ p.finish = y := by
  classical
  simp [goodFiber]

/-- A fiber of good paths is bounded even if it is empty. -/
theorem card_goodFiber_le (f : ℕ → ℕ) (j : ℕ) (x y : V) :
    (goodFiber (G := G) f j x y).card ≤ f j := by
  classical
  by_cases h : (goodFiber (G := G) f j x y).Nonempty
  · obtain ⟨p, hp⟩ := h
    obtain ⟨hg, hs, ht⟩ := mem_goodFiber.mp hp
    have hb := hg.fiber_le
    rw [hs, ht] at hb
    apply le_trans (card_le_card ?_) hb
    intro q hq
    obtain ⟨hq, hqs, hqt⟩ := mem_goodFiber.mp hq
    exact mem_admissibleFiber.mpr ⟨hq.admissible, hqs, hqt⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem bad_iff (f : ℕ → ℕ) {j : ℕ} (p : Path G j) :
    Bad f p ↔ Admissible f p ∧ f j < (admissibleFiber (G := G) f j p.start p.finish).card := by
  simp only [Bad, good_iff, not_and, not_le]
  tauto

/-- A length-one path is determined by its ordered endpoints. -/
theorem edge_ext {p q : Path G 1} (hs : p.start = q.start)
    (ht : p.finish = q.finish) : p = q := by
  ext i
  fin_cases i <;> assumption

theorem good_one (f : ℕ → ℕ) (hf : 1 ≤ f 1) (p : Path G 1) : Good f 1 p := by
  classical
  rw [good_iff]
  refine ⟨fun len hl ht => by omega, le_trans ?_ hf⟩
  apply card_le_one.mpr
  intro q hq r hr
  obtain ⟨_, hqs, hqt⟩ := mem_admissibleFiber.mp hq
  obtain ⟨_, hrs, hrt⟩ := mem_admissibleFiber.mp hr
  exact edge_ext (hqs.trans hrs.symm) (hqt.trans hrt.symm)

/-- Composing two contiguous restrictions is again a contiguous restriction. -/
theorem subpath_subpath {r : ℕ} (p : Path G r) (a b : ℕ) (hab : a + b ≤ r)
    (c e : ℕ) (hce : c + e ≤ b) :
    (p.subpath a b hab).subpath c e hce =
      p.subpath (a + c) e (by omega) := by
  ext i
  simp only [Path.subpath_apply]
  congr 1
  apply Fin.ext
  simp [Nat.add_assoc]

/-- Prefix/suffix reconstruction, with the cut given directly. -/
theorem ext_split {j a : ℕ} (ha : a ≤ j) {p q : Path G j}
    (hl : p.subpath 0 a (by omega) = q.subpath 0 a (by omega))
    (hr : p.subpath a (j - a) (by omega) = q.subpath a (j - a) (by omega)) : p = q := by
  ext i
  by_cases hi : i.val ≤ a
  · have h := congrArg (fun t : Path G a => t ⟨i.val, by omega⟩) hl
    simpa only [Path.subpath_apply, Nat.zero_add, Fin.eta] using h
  · have h := congrArg (fun t : Path G (j - a) => t ⟨i.val - a, by omega⟩) hr
    simpa only [Path.subpath_apply, Nat.add_sub_of_le (by omega : a ≤ i.val)] using h

theorem start_ne_finish {j : ℕ} (p : Path G j) (hj : 1 ≤ j) : p.start ≠ p.finish := by
  intro h
  have hi := congrArg Fin.val (p.injective h)
  simp only [Fin.val_zero, Fin.val_last] at hi
  omega

theorem card_interior {j : ℕ} (p : Path G j) (hj : 1 ≤ j) :
    p.interior.card = j - 1 := by
  classical
  have hs : {p.start, p.finish} ⊆ p.support := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact p.start_mem_support
    · exact p.finish_mem_support
  rw [Path.interior, card_sdiff_of_subset hs, Path.card_support,
    card_pair (start_ne_finish p hj)]
  omega

theorem mem_interior_iff {j : ℕ} (p : Path G j) (w : V) :
    w ∈ p.interior ↔ ∃ i : Fin (j + 1), p i = w ∧ 1 ≤ i.val ∧ i.val < j := by
  classical
  simp only [Path.interior, mem_sdiff, Path.mem_support, Path.Contains,
    mem_insert, mem_singleton, not_or]
  constructor
  · rintro ⟨⟨i, rfl⟩, hs, ht⟩
    refine ⟨i, rfl, ?_, ?_⟩
    · by_contra h
      have hi : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact hs (congrArg p hi)
    · by_contra h
      have hi : i = Fin.last j := Fin.ext (by simp; omega)
      exact ht (congrArg p hi)
  · rintro ⟨i, rfl, hi, hj⟩
    refine ⟨⟨i, rfl⟩, ?_, ?_⟩
    · intro h
      have := congrArg Fin.val (p.injective h)
      simp only [Fin.val_zero] at this
      omega
    · intro h
      have := congrArg Fin.val (p.injective h)
      simp only [Fin.val_last] at this
      omega

/-- Fixing an interior vertex and its position leaves only a pair of good
proper segments. The common vertex is included in both segments. -/
theorem card_admissible_position_le (f : ℕ → ℕ) {j a : ℕ}
    (ha : 1 ≤ a) (haj : a < j) (x y w : V) :
    ((admissibleFiber (G := G) f j x y).filter
      (fun p => p ⟨a, by omega⟩ = w)).card ≤ f a * f (j - a) := by
  classical
  let L (p : Path G j) := p.subpath 0 a (by omega)
  let R (p : Path G j) := p.subpath a (j - a) (by omega)
  have hb : ((admissibleFiber (G := G) f j x y).filter
      (fun p => p ⟨a, by omega⟩ = w)).card ≤
      ((goodFiber (G := G) f a x w) ×ˢ (goodFiber (G := G) f (j - a) w y)).card := by
    apply card_le_card_of_injOn (fun p => (L p, R p))
    · intro p hp
      obtain ⟨hp, hw⟩ := mem_filter.mp hp
      obtain ⟨hp, hs, ht⟩ := mem_admissibleFiber.mp hp
      change (L p, R p) ∈ (goodFiber f a x w) ×ˢ (goodFiber f (j - a) w y)
      rw [mem_product, mem_goodFiber, mem_goodFiber]
      refine ⟨⟨hp a ha haj 0 (by omega), ?_, ?_⟩,
        ⟨hp (j - a) (by omega) (by omega) a (by omega), ?_, ?_⟩⟩
      · simpa [L, Path.start] using hs
      · simpa [L] using hw
      · exact hw
      · simpa [R, Path.finish, Fin.last, Nat.add_sub_of_le (by omega : a ≤ j)] using ht
    · intro p hp q hq he
      exact ext_split (by omega : a ≤ j) (congrArg Prod.fst he) (congrArg Prod.snd he)
  exact hb.trans (by
    rw [card_product]
    exact Nat.mul_le_mul (card_goodFiber_le f a x w) (card_goodFiber_le f (j - a) w y))

/-- The union over all possible interior positions. -/
theorem card_admissible_interior_le (f : ℕ → ℕ) {j b : ℕ}
    (hf : ∀ a, 1 ≤ a → a < j → f a ≤ b) (x y w : V) :
    ((admissibleFiber (G := G) f j x y).filter (fun p => w ∈ p.interior)).card ≤
      (j - 1) * b ^ 2 := by
  classical
  let F (a : ℕ) : Finset (Path G j) :=
    if h : 1 ≤ a ∧ a < j then
      (admissibleFiber f j x y).filter (fun p => p ⟨a, by omega⟩ = w)
    else ∅
  have hs : (admissibleFiber (G := G) f j x y).filter (fun p => w ∈ p.interior) ⊆
      (Icc 1 (j - 1)).biUnion F := by
    intro p hp
    obtain ⟨hp, hw⟩ := mem_filter.mp hp
    obtain ⟨i, hi, hpos, hlt⟩ := (mem_interior_iff p w).mp hw
    apply mem_biUnion.mpr
    refine ⟨i.val, mem_Icc.mpr ⟨hpos, by omega⟩, ?_⟩
    simp only [F, dif_pos (show 1 ≤ i.val ∧ i.val < j from ⟨hpos, hlt⟩)]
    exact mem_filter.mpr ⟨hp, hi⟩
  calc
    _ ≤ ((Icc 1 (j - 1)).biUnion F).card := card_le_card hs
    _ ≤ ∑ a ∈ Icc 1 (j - 1), (F a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ Icc 1 (j - 1), b ^ 2 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ha, haj⟩ := mem_Icc.mp ha
      by_cases hj : a < j
      · simp only [F, dif_pos (show 1 ≤ a ∧ a < j from ⟨ha, hj⟩)]
        exact (card_admissible_position_le f ha hj x y w).trans (by
          rw [pow_two]
          exact Nat.mul_le_mul (hf a ha hj) (hf (j - a) (by omega) (by omega)))
      · simp [F, hj]
    _ = (j - 1) * b ^ 2 := by simp [Nat.card_Icc]

end Erdos571Proof.GoodPaths
