import Submission.Existence.Shear
import Submission.Existence.Lib.List.Chain3

/-!
# Increasing cup chains

For points with strictly increasing first coordinates, positive orientations on
consecutive triples imply positive orientations on every increasing triple.
The key step is that deleting a vertex preserves the consecutive-triple condition.
-/

open scoped EuclideanGeometry List

namespace Erdos107.Existence

/-- Two consecutive positive orientations in an x-increasing quadruple imply
positivity for the other two increasing triples. -/
theorem orient_pos_trans {a b c d : ℝ²}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (habc : 0 < orient a b c) (hbcd : 0 < orient b c d) :
    0 < orient a b d ∧ 0 < orient a c d := by
  have h₁ : (c 0 - b 0) * orient a b d =
      (d 0 - b 0) * orient a b c + (b 0 - a 0) * orient b c d := by
    dsimp [orient]
    ring
  have h₂ : (c 0 - b 0) * orient a c d =
      (d 0 - c 0) * orient a b c + (c 0 - a 0) * orient b c d := by
    dsimp [orient]
    ring
  constructor
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [h₁]
    exact add_pos (mul_pos (sub_pos.mpr (lt_trans hbc hcd)) habc)
      (mul_pos (sub_pos.mpr hab) hbcd)
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [h₂]
    exact add_pos (mul_pos (sub_pos.mpr hcd) habc)
      (mul_pos (sub_pos.mpr (lt_trans hab hbc)) hbcd)

/-- Deleting one vertex, including an internal vertex, preserves an x-increasing cup chain. -/
theorem cupChain_delete {l₁ l₂ : List ℝ²} {a : ℝ²}
    (hx : (l₁ ++ a :: l₂).IsChain (fun a b => a 0 < b 0))
    (hc : (l₁ ++ a :: l₂).Chain3' (fun a b c => 0 < orient a b c)) :
    (l₁ ++ l₂).Chain3' (fun a b c => 0 < orient a b c) := by
  induction l₁ with
  | nil => exact hc.tail
  | cons x l₁ ih =>
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => exact List.chain3'_singleton x
      | cons y l₂ =>
        cases l₂ with
        | nil => exact List.chain3'_pair x y
        | cons z l₂ =>
          have h := orient_pos_trans hx.rel hx.tail.rel hx.tail.tail.rel
            (List.chain3'_cons.mp hc).1 (List.chain3'_cons.mp hc.tail).1
          exact List.chain3'_cons.mpr ⟨h.2, hc.tail.tail⟩
    | cons y l₁ =>
      have ht := ih hx.tail hc.tail
      cases l₁ with
      | nil =>
        cases l₂ with
        | nil => exact List.chain3'_pair x y
        | cons z l₂ =>
          have h := orient_pos_trans hx.rel hx.tail.rel hx.tail.tail.rel
            (List.chain3'_cons.mp hc).1 (List.chain3'_cons.mp hc.tail).1
          exact List.chain3'_cons.mpr ⟨h.1, ht⟩
      | cons z l₁ =>
        exact List.chain3'_cons.mpr ⟨(List.chain3'_cons.mp hc).1, ht⟩

private theorem cupChain_sublist_append {p q : List ℝ²} (hsub : q <+ p)
    (pre : List ℝ²)
    (hx : (pre ++ p).IsChain (fun a b => a 0 < b 0))
    (hc : (pre ++ p).Chain3' (fun a b c => 0 < orient a b c)) :
    (pre ++ q).Chain3' (fun a b c => 0 < orient a b c) := by
  induction hsub generalizing pre with
  | slnil => exact hc
  | cons a _ ih =>
    exact ih pre (hx.sublist ((List.sublist_cons_self a _).append_left pre))
      (cupChain_delete hx hc)
  | cons_cons a _ ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (pre ++ [a])
        (by simpa only [List.append_assoc, List.singleton_append] using hx)
        (by simpa only [List.append_assoc, List.singleton_append] using hc)

/-- Every sublist of an x-increasing cup chain is again a cup chain. -/
theorem cupChain_sublist {p q : List ℝ²}
    (hx : p.IsChain (fun a b => a 0 < b 0))
    (hc : p.Chain3' (fun a b c => 0 < orient a b c)) (hsub : q <+ p) :
    q.Chain3' (fun a b c => 0 < orient a b c) := by
  simpa only [List.nil_append] using cupChain_sublist_append hsub [] hx hc

/-- Every three-element sublist of an x-increasing cup chain has positive orientation. -/
theorem orient_pos_of_cupChain_sublist {p : List ℝ²} {a b c : ℝ²}
    (hx : p.IsChain (fun a b => a 0 < b 0))
    (hc : p.Chain3' (fun a b c => 0 < orient a b c)) (hsub : [a, b, c] <+ p) :
    0 < orient a b c := by
  simpa only [List.chain3'_cons, List.chain3'_pair, and_true] using
    cupChain_sublist hx hc hsub

/-- Every increasing-index triple of an x-increasing cup chain has positive orientation. -/
theorem orient_pos_of_cupChain_get {p : List ℝ²}
    (hx : p.IsChain (fun a b => a 0 < b 0))
    (hc : p.Chain3' (fun a b c => 0 < orient a b c))
    {i j k : Fin p.length} (hij : i < j) (hjk : j < k) :
    0 < orient (p.get i) (p.get j) (p.get k) := by
  have hi : [i, j, k].Pairwise (· < ·) := by
    simp [hij, hjk, lt_trans hij hjk]
  apply orient_pos_of_cupChain_sublist hx hc
  simpa only [List.map_cons, List.map_nil, Fin.getElem_fin, List.get_eq_getElem] using
    List.map_getElem_sublist hi

end Erdos107.Existence
