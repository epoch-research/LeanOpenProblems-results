import Submission.PathState

/-! # Removing the temporary singleton paths from a path bundle -/
namespace E184

private theorem pedges_eq_empty_of_short (p : List ℕ) (h : ¬ 2 ≤ p.length) :
    pedges p = ∅ := by
  match p with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp at h

private theorem union_filter_long_paths (ps : List (List ℕ)) :
    Union ((ps.filter (fun p => decide (2 ≤ p.length))).map pedges) = Union (ps.map pedges) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : 2 ≤ p.length
    · simp [hp, ih]
    · simp [hp, pedges_eq_empty_of_short p hp, ih]

/-- Filtering a bundle preserves the tiling and bounds the two endpoint loads separately. -/
theorem paths_of_bundle_separate {v : Nodes} {e : Edges} (h : PathBundle v e) :
    ∃ ps : List (List ℕ), Tiles (ps.map pedges) e ∧
      (∀ p ∈ ps, PathIn e p ∧ ∀ a ∈ p, a ∈ v) ∧ ps.length ≤ 2 * v.card ∧
      ∀ a : ℕ, hload ps a ≤ 3 ∧ tload ps a ≤ 2 := by
  obtain ⟨raw, hf, hlen, hh, ht, _⟩ := h
  let ps := raw.filter (fun p => decide (2 ≤ p.length))
  have hs : ps.Sublist raw := List.filter_sublist
  have htiles : Tiles (ps.map pedges) e :=
    ⟨hf.1.1.sublist (hs.map pedges), (union_filter_long_paths raw).trans hf.1.2⟩
  have hpaths : ∀ p ∈ ps, PathIn e p ∧ ∀ a ∈ p, a ∈ v := by
    intro p hp
    obtain ⟨hmem, hlong⟩ : p ∈ raw ∧ 2 ≤ p.length := by simpa [ps] using hp
    obtain ⟨hnd, _, hverts⟩ := hf.2 p hmem
    refine ⟨⟨hnd, hlong, ?_⟩, hverts⟩
    intro q hq
    rw [← htiles.2, mem_union_iff]
    exact ⟨pedges p, List.mem_map_of_mem hp, hq⟩
  refine ⟨ps, htiles, hpaths, hs.length_le.trans_eq hlen, ?_⟩
  intro a
  by_cases ha : a ∈ v
  · exact ⟨((hs.map List.head?).count_le (some a)).trans (hh a ha).2,
      ((hs.map List.getLast?).count_le (some a)).trans_eq (ht a ha)⟩
  · have zero (f : List ℕ → Option ℕ) (hfmem : ∀ {p}, f p = some a → a ∈ p) :
        (ps.map f).count (some a) = 0 := by
      apply List.count_eq_zero_of_not_mem
      intro hm
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
      exact ha ((hpaths p hp).2 a (hfmem heq))
    simp [hload, tload, zero List.head? List.mem_of_head?, zero List.getLast? List.mem_of_getLast?]

/-- A path bundle yields at most twice as many nontrivial paths as vertices, with total
endpoint load at most five at every vertex. -/
theorem paths_of_bundle {v : Nodes} {e : Edges} (h : PathBundle v e) :
    ∃ ps : List (List ℕ), Tiles (ps.map pedges) e ∧
      (∀ p ∈ ps, PathIn e p ∧ ∀ a ∈ p, a ∈ v) ∧ ps.length ≤ 2 * v.card ∧
      ∀ a : ℕ, hload ps a + tload ps a ≤ 5 := by
  obtain ⟨ps, htiles, hpaths, hlen, hloads⟩ := paths_of_bundle_separate h
  exact ⟨ps, htiles, hpaths, hlen, fun a => Nat.add_le_add (hloads a).1 (hloads a).2⟩

end E184
