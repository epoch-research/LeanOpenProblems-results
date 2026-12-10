import Submission.PathCountingPaths

/-! Collision bounds and finite forbidden-set avoidance for light proper subpaths. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset
attribute [local instance] Classical.propDecidable

namespace OrderedPath

variable {V : Type*} {G : SimpleGraph V} {j : ℕ}

/-- The internal positions of a length-`j` path. -/
def interior (p : OrderedPath G j) (i : Fin (j - 1)) : V :=
  p ⟨i.val + 1, by omega⟩

theorem interior_ne_first (p : OrderedPath G j) (i : Fin (j - 1)) :
    p.interior i ≠ p.first := by
  intro hh
  have h := congrArg Fin.val (p.injective hh)
  simp [interior, first] at h

theorem interior_ne_last (p : OrderedPath G j) (i : Fin (j - 1)) :
    p.interior i ≠ p.last := by
  intro hh
  have h := congrArg Fin.val (p.injective hh)
  dsimp [interior, last] at h
  omega

/-- Prefix and suffix at a cut determine the entire path. -/
theorem cut_injective (a : ℕ) (ha : a ≤ j) :
    Function.Injective (fun p : OrderedPath G j =>
      (p.segment 0 a (by omega), p.segment a (j - a) (by omega))) := by
  intro p q hh
  apply ext
  intro i
  by_cases hi : i.val ≤ a
  · have h := congrArg (fun r : OrderedPath G a => r ⟨i.val, by omega⟩)
      (congrArg Prod.fst hh)
    simpa [segment] using h
  · have h := congrArg (fun r : OrderedPath G (j - a) => r ⟨i.val - a, by omega⟩)
      (congrArg Prod.snd hh)
    have he : a + (i.val - a) = i.val := by omega
    simpa [segment, he] using h

end OrderedPath

/-- All proper positive-length segment endpoint fibres of a family are bounded.
For admissible paths this follows from lightness of every proper subpath. -/
def ProperSegmentBound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {j : ℕ} (P : Finset (OrderedPath G j)) (D : ℕ) : Prop :=
  ∀ a m (h : a + m ≤ j), 0 < m → m < j → ∀ x y,
    ((P.image (fun p => p.segment a m h)).filter
      (fun q => q.first = x ∧ q.last = y)).card ≤ D

/-- The bound is inherited by every subfamily. -/
theorem ProperSegmentBound.mono {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {j D : ℕ} {P Q : Finset (OrderedPath G j)} (hP : ProperSegmentBound G P D)
    (hQP : Q ⊆ P) : ProperSegmentBound G Q D := by
  intro a m h hm hj x y
  apply le_trans (Finset.card_le_card ?_) (hP a m h hm hj x y)
  exact Finset.filter_subset_filter _ (Finset.image_subset_image hQP)

/-- Fixed endpoints and one specified internal position cost at most `D²` paths. -/
theorem internal_position_fibre_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {j D : ℕ} (P : Finset (OrderedPath G j)) (hP : ProperSegmentBound G P D)
    (x y z : V) (i : Fin (j - 1)) :
    (P.filter (fun p => p.first = x ∧ p.last = y ∧ p.interior i = z)).card ≤ D ^ 2 := by
  let a := i.val + 1
  have ha₀ : 0 < a := by dsimp [a]; omega
  have ha : a < j := by dsimp [a]; omega
  let L := (P.image (fun p => p.segment 0 a (by omega))).filter
    (fun q => q.first = x ∧ q.last = z)
  let R := (P.image (fun p => p.segment a (j - a) (by omega))).filter
    (fun q => q.first = z ∧ q.last = y)
  have hL : L.card ≤ D := hP 0 a (by omega) ha₀ ha x z
  have hR : R.card ≤ D := hP a (j - a) (by omega) (by omega) (by omega) z y
  have hc : (P.filter (fun p => p.first = x ∧ p.last = y ∧ p.interior i = z)).card ≤
      (L ×ˢ R).card := by
    apply Finset.card_le_card_of_injOn
      (fun p => (p.segment 0 a (by omega), p.segment a (j - a) (by omega)))
    · intro p hp
      rcases mem_filter.mp hp with ⟨hp, hx, hy, hz⟩
      apply mem_product.mpr
      constructor
      · apply mem_filter.mpr
        refine ⟨mem_image_of_mem _ hp, ?_, ?_⟩
        · simpa [OrderedPath.segment, OrderedPath.first] using hx
        · simpa [OrderedPath.segment, OrderedPath.last, OrderedPath.interior, a] using hz
      · apply mem_filter.mpr
        refine ⟨mem_image_of_mem _ hp, ?_, ?_⟩
        · simpa [OrderedPath.segment, OrderedPath.first, OrderedPath.interior, a] using hz
        · have hh : a + (j - a) = j := by omega
          simpa [OrderedPath.segment, OrderedPath.last, Fin.last, hh] using hy
    · exact (OrderedPath.cut_injective a (by omega)).injOn
  calc
    (P.filter (fun p => p.first = x ∧ p.last = y ∧ p.interior i = z)).card ≤ L.card * R.card :=
      hc.trans_eq (Finset.card_product L R)
    _ ≤ D * D := Nat.mul_le_mul hL hR
    _ = D ^ 2 := by ring

/-- A finite union bound written directly for filters. -/
theorem card_filter_exists_le {A I : Type*} [DecidableEq A] [DecidableEq I]
    (P : Finset A) (T : Finset I) (r : A → I → Prop) [∀ a i, Decidable (r a i)] :
    (P.filter (fun p => ∃ i ∈ T, r p i)).card ≤
      ∑ i ∈ T, (P.filter (fun p => r p i)).card := by
  have hh : P.filter (fun p => ∃ i ∈ T, r p i) =
      T.biUnion (fun i => P.filter (fun p => r p i)) := by
    ext p
    simp only [mem_filter, mem_biUnion]
    aesop
  rw [hh]
  exact Finset.card_biUnion_le

/-- Equation (1) of the audited proof, with a finite forbidden set already
summed in: at most `|F| (j-1) D²` paths have an internal vertex in `F`. -/
theorem forbidden_interior_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j D : ℕ} (P : Finset (OrderedPath G j))
    (hP : ProperSegmentBound G P D) (x y : V) (F : Finset V) :
    (P.filter (fun p => p.first = x ∧ p.last = y ∧
      ∃ z ∈ F, ∃ i : Fin (j - 1), p.interior i = z)).card ≤ F.card * (j - 1) * D ^ 2 := by
  let Pxy := P.filter (fun p => p.first = x ∧ p.last = y)
  have hb (z : V) : (Pxy.filter (fun p => ∃ i : Fin (j - 1), p.interior i = z)).card ≤
      (j - 1) * D ^ 2 := by
    have h := card_filter_exists_le Pxy (univ : Finset (Fin (j - 1)))
      (fun p i => p.interior i = z)
    simp only [mem_univ, true_and, Finset.filter_congr_decidable] at h
    apply le_trans h
    calc
      (∑ i : Fin (j - 1), (Pxy.filter (fun p => p.interior i = z)).card) ≤
          ∑ _i : Fin (j - 1), D ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa [Pxy, filter_filter, and_assoc, Finset.filter_congr_decidable] using internal_position_fibre_bound P hP x y z i
      _ = (j - 1) * D ^ 2 := by simp
  have h := card_filter_exists_le Pxy F
    (fun p z => ∃ i : Fin (j - 1), p.interior i = z)
  have hh : (∑ z ∈ F, (Pxy.filter (fun p => ∃ i : Fin (j - 1), p.interior i = z)).card) ≤
      F.card * ((j - 1) * D ^ 2) := by
    calc
      _ ≤ ∑ _z ∈ F, (j - 1) * D ^ 2 := Finset.sum_le_sum (fun z _ => hb z)
      _ = _ := by simp
  simpa [Pxy, filter_filter, and_assoc, mul_assoc] using h.trans hh

/-- A genuinely simple path with a fresh interior can be chosen in a heavy
endpoint fibre. The forbidden set may even contain either endpoint. -/
theorem exists_path_avoiding {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j D : ℕ} (P : Finset (OrderedPath G j))
    (hP : ProperSegmentBound G P D) (x y : V) (F : Finset V)
    (hmass : F.card * (j - 1) * D ^ 2 <
      (P.filter (fun p => p.first = x ∧ p.last = y)).card) :
    ∃ p ∈ P, p.first = x ∧ p.last = y ∧
      ∀ i : Fin (j - 1), p.interior i ∉ F := by
  by_contra hn
  have heq : P.filter (fun p => p.first = x ∧ p.last = y ∧
      ∃ z ∈ F, ∃ i : Fin (j - 1), p.interior i = z) =
      P.filter (fun p => p.first = x ∧ p.last = y) := by
    ext p
    simp only [mem_filter]
    constructor
    · exact fun ⟨hp, hx, hy, _⟩ => ⟨hp, hx, hy⟩
    · rintro ⟨hp, hx, hy⟩
      have hi : ∃ i : Fin (j - 1), p.interior i ∈ F := by
        by_contra h
        push Not at h
        exact hn ⟨p, hp, hx, hy, h⟩
      obtain ⟨i, hi⟩ := hi
      exact ⟨hp, hx, hy, p.interior i, hi, i, rfl⟩
  have hb := forbidden_interior_bound P hP x y F
  rw [heq] at hb
  exact (not_lt_of_ge hb) hmass

end Turan.PathCounting
