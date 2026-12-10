import Submission.WordCounts
import Submission.PathWords

/-! # Selecting prefixes of paths with a common endpoint

Take a large fiber of the operation that forgets one or two initial vertices.
In such a fiber distinct words have distinct prefixes. All selected vertices
are taken from the words, so they inherit the avoidance of `B`.
-/

namespace Erdos571.Routing

open Finset

variable {V : Type*}

private theorem tail_valid {G : SimpleGraph V} {k : ℕ} {p : Word V (k + 1)}
    (hp : Word.Valid G p) : Word.Valid G (Fin.tail p : Word V k) :=
  ⟨hp.1.comp (Fin.succ_injective _), fun i ↦ hp.2 i.succ⟩

private theorem eq_of_head_tail {k : ℕ} {p r : Word V (k + 1)}
    (h₀ : p 0 = r 0) (ht : Fin.tail p = Fin.tail r) : p = r :=
  funext (Fin.cases h₀ (congrFun ht))

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

open scoped Classical in
/-- Pigeonhole among suffixes of length `k` ending at `y0`. -/
private theorem exists_large_suffix {α : Type*} {D k t : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (P : Finset α) (f : α → Word V k) (y0 : V)
    (hf : ∀ p ∈ P, Word.Valid G (f p) ∧ f p (Fin.last k) = y0)
    (h : t * D ^ k < #P) : ∃ q ∈ P.image f, t < #(P.filter fun p ↦ f p = q) := by
  classical
  have hc : #(P.image f) ≤ D ^ k := by
    apply Word.card_le_of_last G hdeg _ y0
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact (hf p hp).1
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact (hf p hp).2
  apply exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun p hp ↦ mem_image_of_mem f hp)
  rw [mul_comm]
  exact (Nat.mul_le_mul_left t hc).trans_lt h

/-- A large one-tail fiber gives `s` distinct starts in `X` adjacent to its first vertex. -/
theorem select_even (D j s : ℕ) (hj : 2 ≤ j) (hdeg : ∀ v, G.degree v ≤ D)
    (P : Finset (Word V j)) (X B : Finset V) (y0 : V)
    (hp : ∀ p ∈ P, Word.Valid G p ∧ p 0 ∈ X ∧ p (Fin.last j) = y0 ∧
      ∀ i : Fin (j + 1), p i ∉ B)
    (h : s * D ^ (j - 1) < #P) :
    ∃ w, w ∉ B ∧ ∃ Z ⊆ X, #Z = s ∧ ∀ z ∈ Z, z ∉ B ∧ G.Adj w z := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  let f (p : Word V (k + 1)) : Word V k := Fin.tail p
  obtain ⟨q, hq, hlarge⟩ := exists_large_suffix G hdeg P f y0
    (fun p hm ↦ ⟨tail_valid (hp p hm).1, (hp p hm).2.2.1⟩) (t := s) (by simpa using h)
  let A := P.filter fun p ↦ f p = q
  let U := A.image fun p ↦ p 0
  have hU : #U = #A := by
    apply card_image_of_injOn
    intro p hm r hn he
    exact eq_of_head_tail he ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)
  obtain ⟨Z, hZU, hZ⟩ := exists_subset_card_eq (show s ≤ #U by rw [hU]; exact hlarge.le)
  have hall (z : V) (hz : z ∈ U) : z ∈ X ∧ z ∉ B ∧ G.Adj (q 0) z := by
    obtain ⟨p, hm, rfl⟩ := mem_image.mp hz
    obtain ⟨hmP, he⟩ := mem_filter.mp hm
    rw [← he]
    exact ⟨(hp p hmP).2.1, (hp p hmP).2.2.2 0, ((hp p hmP).1.2 0).symm⟩
  obtain ⟨p, hm, rfl⟩ := mem_image.mp hq
  exact ⟨f p 0, (hp p hm).2.2.2 _, Z, fun z hz ↦ (hall z (hZU hz)).1, hZ,
    fun z hz ↦ (hall z (hZU hz)).2⟩

/-- A large two-tail fiber gives `s` distinct second vertices adjacent to a common `w`,
each with at least `Q` neighbors in `X`. For `j = 2` the common suffix is just `y0`. -/
theorem select_odd (D j s Q : ℕ) (hj : 2 ≤ j) (hdeg : ∀ v, G.degree v ≤ D)
    (P : Finset (Word V j)) (X B : Finset V) (y0 : V)
    (hp : ∀ p ∈ P, Word.Valid G p ∧ p 0 ∈ X ∧ p (Fin.last j) = y0 ∧
      ∀ i : Fin (j + 1), p i ∉ B)
    (h : (s + Q) * D ^ (j - 1) < #P) :
    ∃ w, w ∉ B ∧ ∃ Z : Finset V, #Z = s ∧
      ∀ z ∈ Z, z ∉ B ∧ G.Adj w z ∧ Q ≤ #(X.filter (G.Adj z)) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  let f (p : Word V (k + 2)) : Word V k := Fin.tail (Fin.tail p)
  let mid (p : Word V (k + 2)) : V := Fin.tail p 0
  have h' : (s + Q) * D * D ^ k < #P := calc
    _ = (s + Q) * D ^ (k + 1) := by rw [pow_succ]; ac_rfl
    _ < _ := by simpa using h
  obtain ⟨q, hq, hlarge⟩ := exists_large_suffix G hdeg P f y0
    (fun p hm ↦ ⟨tail_valid (tail_valid (hp p hm).1), (hp p hm).2.2.1⟩) h'
  let A := P.filter fun p ↦ f p = q
  let U := A.image mid
  let n (z : V) := #(X.filter (G.Adj z))
  let R := U.filter fun z ↦ Q ≤ n z
  have hw : q 0 ∉ B := by
    obtain ⟨p, hm, rfl⟩ := mem_image.mp hq
    exact (hp p hm).2.2.2 _
  have hU (z : V) (hz : z ∈ U) : z ∉ B ∧ G.Adj (q 0) z := by
    obtain ⟨p, hm, rfl⟩ := mem_image.mp hz
    obtain ⟨hmP, he⟩ := mem_filter.mp hm
    rw [← he]
    exact ⟨(hp p hmP).2.2.2 _, ((tail_valid (hp p hmP).1).2 0).symm⟩
  have hUD : #U ≤ D := by
    refine le_trans ?_ (hdeg (q 0))
    exact card_le_card fun z hz ↦ (G.mem_neighborFinset _ _).mpr (hU z hz).2
  have hnD (z : V) : n z ≤ D := by
    refine le_trans ?_ (hdeg z)
    exact card_le_card fun a ha ↦ (G.mem_neighborFinset z a).mpr (mem_filter.mp ha).2
  -- In the fixed suffix fiber, a word with second vertex `z` is determined by
  -- its first vertex, which must belong to `X.filter (G.Adj z)`.
  have hstart (z : V) : #(A.filter fun p ↦ mid p = z) ≤ n z := by
    apply card_le_card_of_injOn (fun p : Word V (k + 2) ↦ p 0)
    · intro p hm
      obtain ⟨hmA, he⟩ := mem_filter.mp hm
      have hv := hp p (mem_filter.mp hmA).1
      exact mem_filter.mpr ⟨hv.2.1, by rw [← he]; exact (hv.1.2 0).symm⟩
    · intro p hm r hr he
      obtain ⟨hpA, hpz⟩ := mem_filter.mp hm
      obtain ⟨hrA, hrz⟩ := mem_filter.mp hr
      apply eq_of_head_tail he
      exact eq_of_head_tail (hpz.trans hrz.symm) ((mem_filter.mp hpA).2.trans (mem_filter.mp hrA).2.symm)
  -- Charge at most `Q` starts per second vertex, plus `D` for each rich one.
  have hcount : #A ≤ #U * Q + #R * D := calc
    #A = ∑ z ∈ U, #(A.filter fun p ↦ mid p = z) := card_eq_sum_card_image mid A
    _ ≤ ∑ z ∈ U, (Q + if Q ≤ n z then D else 0) := by
      refine sum_le_sum fun z _ ↦ ?_
      have hz := hstart z
      split_ifs with hrich
      · exact (hz.trans (hnD z)).trans (Nat.le_add_left _ _)
      · exact hz.trans (by omega)
    _ = #U * Q + #R * D := by simp [R, sum_add_distrib, sum_ite]
  have hR : s < #R := by
    by_contra! hr
    exact hlarge.not_ge <| calc
      #A ≤ #U * Q + #R * D := hcount
      _ ≤ D * Q + s * D := Nat.add_le_add (Nat.mul_le_mul_right _ hUD) (Nat.mul_le_mul_right _ hr)
      _ = (s + Q) * D := by ring
  obtain ⟨Z, hZR, hZ⟩ := exists_subset_card_eq hR.le
  refine ⟨q 0, hw, Z, hZ, ?_⟩
  intro z hz
  obtain ⟨hu, he⟩ := mem_filter.mp (hZR hz)
  exact ⟨(hU z hu).1, (hU z hu).2, he⟩

end Erdos571.Routing
