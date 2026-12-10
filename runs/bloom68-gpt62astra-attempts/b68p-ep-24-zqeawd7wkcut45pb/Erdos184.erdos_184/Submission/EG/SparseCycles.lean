import Submission.EG.Defs
import Mathlib

/-! # Cycle words for the sparse reduction

The stack is written with the current vertex first.  A chord from this vertex
past the most recent `q` ancestors closes a long *simple* cycle.
-/

namespace EG

/-- Every simple cyclic word supported on `E` has length at most `q`. -/
def ShortCycles (E : Edges) (q : ℕ) : Prop :=
  ∀ l : List ℕ, l.Nodup → 3 ≤ l.length → (ring l).toFinset ⊆ E → l.length ≤ q

theorem ShortCycles.mono {F E : Edges} {q : ℕ} (h : ShortCycles E q) (hF : F ⊆ E) :
    ShortCycles F q := fun l hn h₃ he => h l hn h₃ (he.trans hF)

namespace Sparse

private theorem mem_vertices_of_line {e : Edge} {v : ℕ} (hv : v ∈ e) :
    ∀ {l : List ℕ}, e ∈ line l → v ∈ l
  | [], h => by simp [line] at h
  | [_], h => by simp [line] at h
  | x :: y :: ys, h => by
    change e ∈ s(x,y) :: line (y :: ys) at h
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.mem_cons]
      exact (Sym2.mem_iff.mp hv).imp_right Or.inl
    · exact List.mem_cons_of_mem _ (mem_vertices_of_line hv h)

private theorem nodup_line : ∀ {l : List ℕ}, l.Nodup → (line l).Nodup
  | [], _ => by simp [line]
  | [_], _ => by simp [line]
  | x :: y :: ys, h => by
    change (s(x,y) :: line (y :: ys)).Nodup
    exact List.nodup_cons.mpr ⟨fun he => (List.nodup_cons.mp h).1
      (mem_vertices_of_line (by simp : x ∈ s(x,y)) he), nodup_line (List.nodup_cons.mp h).2⟩

private theorem length_line (x : ℕ) : ∀ l : List ℕ, (line (x :: l)).length = l.length
  | [] => rfl
  | y :: ys => by simp only [line, List.length_cons, length_line y ys]

/-- A simple cycle of length at least three has one **distinct** edge per vertex. -/
theorem card_ring {l : List ℕ} (hn : l.Nodup) (h₃ : 3 ≤ l.length) :
    (ring l).toFinset.card = l.length := by
  match l with
  | [] | [_] | [_, _] => simp at h₃
  | x :: y :: z :: xs =>
    have hx := (List.nodup_cons.mp hn).1
    have hy := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    have ht : ((y :: z :: xs) ++ [x]).Nodup := by
      rw [List.nodup_append_comm]; simpa using hn
    have hf : s(x,y) ∉ line ((y :: z :: xs) ++ [x]) := by
      change s(x,y) ∉ s(y,z) :: line ((z :: xs) ++ [x])
      intro he
      rcases List.mem_cons.mp he with he | he
      · simp at he; simp_all
      · have := mem_vertices_of_line (by simp : y ∈ s(x,y)) he
        simp_all [eq_comm]
    have hd : (ring (x :: y :: z :: xs)).Nodup :=
      List.nodup_cons.mpr ⟨hf, nodup_line ht⟩
    rw [List.toFinset_card_of_nodup hd]
    change (line (x :: ((y :: z :: xs) ++ [x]))).length = _
    simp [length_line]

/-- Successive vertices are joined by an input edge. -/
abbrev Linked (E : Edges) (l : List ℕ) : Prop := l.IsChain (fun x y => s(x,y) ∈ E)

private theorem line_subset {E : Edges} : ∀ {l : List ℕ}, Linked E l → (line l).toFinset ⊆ E
  | [], _ => by simp [line]
  | [_], _ => by simp [line]
  | x :: y :: ys, h => by
    simp only [line, List.toFinset_cons, Finset.insert_subset_iff]
    exact ⟨(List.isChain_cons_cons.mp h).1, line_subset (List.isChain_cons_cons.mp h).2⟩

/-- An edge from the tip of a simple stack path to another stack vertex can
only go to one of the `q` most recent ancestors. -/
theorem stack_chord {E : Edges} {q x y : ℕ} {A : List ℕ} (hc : ShortCycles E q)
    (hq : 2 ≤ q) (hn : (x :: A).Nodup) (hl : Linked E (x :: A))
    (hy : y ∈ A) (he : s(x,y) ∈ E) : y ∈ A.take q := by
  obtain ⟨p, t, rfl⟩ := List.append_of_mem hy
  by_cases hp : p.length < q
  · have h : q - p.length = (q - p.length - 1) + 1 := by omega
    rw [List.take_append, h, List.take_succ_cons]
    simp
  have hn' : (x :: (p ++ [y])).Nodup := by
    have h : ((x :: (p ++ [y])) ++ t).Nodup := by simpa using hn
    exact (List.nodup_append.mp h).1
  have h₃ : 3 ≤ (x :: (p ++ [y])).length := by simp; omega
  have hclosed : Linked E (x :: (p ++ y :: [x])) :=
    List.isChain_cons_split.mpr ⟨(List.isChain_cons_split.mp hl).1,
      List.isChain_pair.mpr (Sym2.eq_swap (a := x) (b := y) ▸ he)⟩
  have hedge : (ring (x :: (p ++ [y]))).toFinset ⊆ E := by
    simpa [ring] using line_subset hclosed
  have h := hc _ hn' h₃ hedge
  simp at h; omega

end Sparse
end EG
