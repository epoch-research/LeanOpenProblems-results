import Submission.Graph.GoodPathsCounting

/-!
# Shortest-bad-subpath deletion and clean reservoirs

The strong induction in `good_of_no_bad_subpaths` is the shortest-bad-subpath
argument: a minimal nongood positive subpath is admissible, and is not an edge.
-/

namespace Erdos571Proof.GoodPaths

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Reconstruction from a prefix, the prescribed middle, and a suffix. -/
theorem ext_three_subpaths {r offset len : ℕ} (h : offset + len ≤ r)
    {p q : Path G r}
    (hl : (p.subpath 0 offset (by omega)).reverse =
      (q.subpath 0 offset (by omega)).reverse)
    (hm : p.subpath offset len h = q.subpath offset len h)
    (hr : p.subpath (offset + len) (r - (offset + len)) (by omega) =
      q.subpath (offset + len) (r - (offset + len)) (by omega)) : p = q := by
  have hpref := congrArg Path.reverse hl
  simp only [Path.reverse_reverse] at hpref
  ext i
  by_cases hi : i.val ≤ offset
  · have he := congrArg (fun t : Path G offset => t ⟨i.val, by omega⟩) hpref
    simpa only [Path.subpath_apply, Nat.zero_add, Fin.eta] using he
  · by_cases hi' : i.val ≤ offset + len
    · have he := congrArg (fun t : Path G len => t ⟨i.val - offset, by omega⟩) hm
      simpa only [Path.subpath_apply, Nat.add_sub_of_le (by omega : offset ≤ i.val)] using he
    · have he := congrArg (fun t : Path G (r - (offset + len)) =>
        t ⟨i.val - (offset + len), by omega⟩) hr
      simpa only [Path.subpath_apply,
        Nat.add_sub_of_le (by omega : offset + len ≤ i.val)] using he

/-- All extensions of a specified family at a specified offset. -/
noncomputable def extensions {len : ℕ} (S : Finset (Path G len))
    (r offset : ℕ) (h : offset + len ≤ r) : Finset (Path G r) :=
  univ.filter (fun p => p.subpath offset len h ∈ S)

@[simp] theorem mem_extensions {len r offset : ℕ} {S : Finset (Path G len)}
    {h : offset + len ≤ r} {p : Path G r} :
    p ∈ extensions S r offset h ↔ p.subpath offset len h ∈ S := by
  simp [extensions]

/-- Every prescribed middle path has at most `Δ^(r-len)` extensions.
This includes extensions on both ends, and uses no goodness hypothesis. -/
theorem card_extensions_le [DecidableRel G.Adj] {Δ len r offset : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) (S : Finset (Path G len)) (h : offset + len ≤ r) :
    (extensions S r offset h).card ≤ S.card * Δ ^ (r - len) := by
  classical
  let E := extensions S r offset h
  let L (p : Path G r) := (p.subpath 0 offset (by omega)).reverse
  let R (p : Path G r) := p.subpath (offset + len) (r - (offset + len)) (by omega)
  have hm : ∀ p ∈ E, p.subpath offset len h ∈ S := fun p hp => mem_extensions.mp hp
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _q ∈ S, Δ ^ (r - len) := by
      apply sum_le_sum
      intro q hq
      have hc : (E.filter (fun p => p.subpath offset len h = q)).card ≤
          ((pathsFrom G offset q.start) ×ˢ (pathsFrom G (r - (offset + len)) q.finish)).card := by
        apply card_le_card_of_injOn (fun p => (L p, R p))
        · intro p hp
          have he := (mem_filter.mp hp).2
          change (L p, R p) ∈ (pathsFrom G offset q.start) ×ˢ _
          rw [mem_product, mem_pathsFrom, mem_pathsFrom]
          constructor
          · simpa only [L, Path.reverse_start, Path.subpath_finish, Nat.zero_add,
              Path.subpath_start] using congrArg Path.start he
          · simpa only [R, Path.subpath_start, Path.subpath_finish] using congrArg Path.finish he
        · intro p hp p' hp' he
          apply ext_three_subpaths h (congrArg Prod.fst he)
            ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) (congrArg Prod.snd he)
      calc
        _ ≤ (pathsFrom G offset q.start).card *
            (pathsFrom G (r - (offset + len)) q.finish).card := by simpa only [card_product] using hc
        _ ≤ Δ ^ offset * Δ ^ (r - (offset + len)) :=
          Nat.mul_le_mul (card_pathsFrom_le G hdeg _ _) (card_pathsFrom_le G hdeg _ _)
        _ = Δ ^ (r - len) := by rw [← pow_add]; congr 1; omega
    _ = S.card * Δ ^ (r - len) := by simp

/-- Exclude all possible bad admissible subpaths; strong induction then
excludes arbitrary nongood subpaths as well. -/
theorem good_of_no_bad_subpaths (f : ℕ → ℕ) (hf : 1 ≤ f 1) {j : ℕ}
    (p : Path G j) (hj : 1 ≤ j)
    (hbad : ∀ len, 2 ≤ len → len ≤ j → ∀ offset (h : offset + len ≤ j),
      ¬ Bad f (p.subpath offset len h)) : Good f j p := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj1 : j = 1
    · subst j
      exact good_one f hf p
    have hj2 : 2 ≤ j := by omega
    have ha : Admissible f p := by
      intro len hlen hlt offset h
      apply ih len hlt (p.subpath offset len h) hlen
      intro t ht htl a hat
      have hh := hbad t ht (by omega) (offset + a) (by omega)
      simpa only [subpath_subpath] using hh
    have hself : p.subpath 0 j (by omega) = p := by
      ext i
      simp
    have hn := hbad j hj2 le_rfl 0 (by omega)
    rw [hself] at hn
    by_contra hg
    exact hn ⟨ha, hg⟩

/-- Invalid offsets and lengths contribute the empty family. -/
noncomputable def badExtensions (f : ℕ → ℕ) (r len offset : ℕ) : Finset (Path G r) :=
  if h : 2 ≤ len ∧ offset + len ≤ r then
    extensions (badPaths f len) r offset h.2
  else ∅

/-- The union of all short bad-admissible extension families. -/
noncomputable def discarded (f : ℕ → ℕ) (k : ℕ) : Finset (Path G (k + 2)) :=
  (range (k + 1)).biUnion (fun len =>
    (range (k + 3)).biUnion (fun offset => badExtensions f (k + 2) len offset))

noncomputable def reservoir (f : ℕ → ℕ) (k : ℕ) : Finset (Path G (k + 2)) :=
  univ \ discarded f k

/-- Every short subpath in the surviving family is good. -/
theorem reservoir_subpath_good {f : ℕ → ℕ} (hf : 1 ≤ f 1) {k : ℕ}
    {p : Path G (k + 2)} (hp : p ∈ reservoir f k)
    (len : ℕ) (hlen : 1 ≤ len) (hlk : len ≤ k) (offset : ℕ) (h : offset + len ≤ k + 2) :
    Good f len (p.subpath offset len h) := by
  have hnot : p ∉ discarded f k := (mem_sdiff.mp hp).2
  apply good_of_no_bad_subpaths f hf _ hlen
  intro t ht htl a hat hb
  have htK : t ∈ range (k + 1) := mem_range.mpr (by omega)
  have haK : offset + a ∈ range (k + 3) := mem_range.mpr (by omega)
  have hvalid : 2 ≤ t ∧ (offset + a) + t ≤ k + 2 := ⟨ht, by omega⟩
  apply hnot
  apply mem_biUnion.mpr
  refine ⟨t, htK, mem_biUnion.mpr ⟨offset + a, haK, ?_⟩⟩
  rw [badExtensions, dif_pos hvalid, mem_extensions, mem_badPaths]
  simpa only [subpath_subpath] using hb

/-- Good fibers give precisely the reservoir-restricted `ShortBounded`
contract; no assertion is made about arbitrary paths of the host graph. -/
theorem reservoir_shortBounded {f : ℕ → ℕ} (hf : 1 ≤ f 1)
    (hmono : Monotone f) (k : ℕ) : ShortBounded (reservoir (G := G) f k) (f k) := by
  intro len hlen hlk offset h x y
  have hs : ((reservoir (G := G) f k).image (fun p => p.subpath offset len h)).filter
      (fun p => p.start = x ∧ p.finish = y) ⊆ goodFiber f len x y := by
    intro q hq
    obtain ⟨hq, hs, ht⟩ := mem_filter.mp hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_goodFiber.mpr ⟨reservoir_subpath_good hf hp len hlen hlk offset h, hs, ht⟩
  exact (card_le_card hs).trans ((card_goodFiber_le f len x y).trans (hmono hlk))

/-- Extending a bad admissible subpath preserves the scaled upper count. -/
theorem card_badExtensions_scaled_le [DecidableRel G.Adj] {f : ℕ → ℕ} {k Δ L : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (hbad : ∀ j, 2 ≤ j → j ≤ k → L * (badPaths (G := G) f j).card ≤
      2 * Fintype.card V * Δ ^ j)
    {len : ℕ} (hlk : len ≤ k) (offset : ℕ) :
    L * (badExtensions (G := G) f (k + 2) len offset).card ≤
      2 * Fintype.card V * Δ ^ (k + 2) := by
  classical
  by_cases h : 2 ≤ len ∧ offset + len ≤ k + 2
  · rw [badExtensions, dif_pos h]
    calc
      _ ≤ L * ((badPaths (G := G) f len).card * Δ ^ (k + 2 - len)) :=
        Nat.mul_le_mul_left L (card_extensions_le hdeg _ h.2)
      _ = (L * (badPaths (G := G) f len).card) * Δ ^ (k + 2 - len) := by ring
      _ ≤ (2 * Fintype.card V * Δ ^ len) * Δ ^ (k + 2 - len) :=
        Nat.mul_le_mul_right _ (hbad len h.1 hlk)
      _ = 2 * Fintype.card V * Δ ^ (k + 2) := by
        rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : len ≤ k + 2)]
  · simp [badExtensions, h]

/-- A coarse union bound suffices: `(k+1)(k+3)` possible lengths and offsets. -/
theorem card_discarded_scaled_le [DecidableRel G.Adj] {f : ℕ → ℕ} {k Δ L : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (hbad : ∀ j, 2 ≤ j → j ≤ k → L * (badPaths (G := G) f j).card ≤
      2 * Fintype.card V * Δ ^ j) :
    L * (discarded (G := G) f k).card ≤
      (k + 1) * (k + 3) * (2 * Fintype.card V * Δ ^ (k + 2)) := by
  classical
  have hcover : (discarded (G := G) f k).card ≤
      ∑ len ∈ range (k + 1), ∑ offset ∈ range (k + 3),
        (badExtensions (G := G) f (k + 2) len offset).card := by
    apply le_trans card_biUnion_le
    exact sum_le_sum (fun len _ => card_biUnion_le)
  calc
    _ ≤ L * (∑ len ∈ range (k + 1), ∑ offset ∈ range (k + 3),
        (badExtensions (G := G) f (k + 2) len offset).card) := Nat.mul_le_mul_left _ hcover
    _ = ∑ len ∈ range (k + 1), ∑ offset ∈ range (k + 3),
        L * (badExtensions (G := G) f (k + 2) len offset).card := by simp only [mul_sum]
    _ ≤ ∑ _len ∈ range (k + 1), ∑ _offset ∈ range (k + 3),
        2 * Fintype.card V * Δ ^ (k + 2) := by
      apply sum_le_sum
      intro len hlen
      apply sum_le_sum
      intro offset hoffset
      exact card_badExtensions_scaled_le hdeg hbad (by have := mem_range.mp hlen; omega) offset
    _ = (k + 1) * (k + 3) * (2 * Fintype.card V * Δ ^ (k + 2)) := by
      simp [Nat.mul_assoc]

end Erdos571Proof.GoodPaths
