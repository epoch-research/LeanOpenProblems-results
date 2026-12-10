import Submission.EG.Traces

/-! Cutting a cyclic word at two occurrences of the same vertex. -/

namespace EG.WordSplit

private theorem zipWith_shift {α : Type*} (f : ℕ → ℕ → α) (l : List ℕ) (n k : ℕ) :
    List.zipWith f (l.rotate n) ((l.rotate n).rotate k) =
      (List.zipWith f l (l.rotate k)).rotate n := by
  rw [List.zipWith_rotate_distrib f l (l.rotate k) n (by simp), List.rotate_rotate,
    List.rotate_rotate, Nat.add_comm n k]

theorem edges_rotate (l : List ℕ) (n : ℕ) : cEdges (l.rotate n) = (cEdges l).rotate n :=
  zipWith_shift edge l n 1

theorem pairs_rotate (l : List ℕ) (n : ℕ) :
    (l.rotate n).zip ((l.rotate n).rotate 2) = (l.zip (l.rotate 2)).rotate n := by
  simpa only [List.zip_eq_zipWith] using zipWith_shift Prod.mk l n 2

private theorem desc_rotate (l : List ℕ) (n : ℕ) : cDesc (l.rotate n) = cDesc l := by
  unfold cDesc
  rw [pairs_rotate]
  exact (List.rotate_perm _ n).countP_eq _

private theorem rotate_one (a : ℕ) (u : List ℕ) : (a :: u).rotate 1 = u ++ [a] := by
  simp

private theorem rotate_two (a b : ℕ) (u : List ℕ) : (a :: b :: u).rotate 2 = u ++ [a,b] := by
  simp [List.append_assoc]

private theorem edges_cut (a : ℕ) (u v : List ℕ) :
    cEdges ((a :: u) ++ (a :: v)) = cEdges (a :: u) ++ cEdges (a :: v) := by
  have h : ((a :: u) ++ (a :: v)).rotate 1 = (u ++ [a]) ++ (v ++ [a]) := by
    simp [List.append_assoc]
  simp only [cEdges, h, rotate_one, List.zipWith_append (show (a :: u).length = (u ++ [a]).length by simp)]

/-- Linear (not cyclic) comparison count; the target list can now be varied at its end. -/
private def comparisons (s t : List ℕ) : ℕ :=
  (s.zip t).countP fun q => decide (q.2 < q.1)

private theorem comparisons_append (s s' t t' : List ℕ) (h : s.length = t.length) :
    comparisons (s ++ s') (t ++ t') = comparisons s t + comparisons s' t' := by
  simp only [comparisons, List.zip_append h, List.countP_append]

private theorem comparisons_end (s r : List ℕ) (y : ℕ) (hn : s ≠ [])
    (h : s.dropLast.length = r.length) :
    comparisons s (r ++ [y]) = comparisons s.dropLast r + if y < s.getLast hn then 1 else 0 := by
  calc
    comparisons s (r ++ [y]) = comparisons (s.dropLast ++ [s.getLast hn]) (r ++ [y]) := by
      rw [List.dropLast_concat_getLast hn]
    _ = _ := by rw [comparisons_append _ _ _ _ h]; simp [comparisons]

private theorem comparisons_block (a b y : ℕ) (u : List ℕ) :
    comparisons (a :: b :: u) (u ++ [a,y]) =
      comparisons (a :: b :: u).dropLast (u ++ [a]) +
        if y < (a :: b :: u).getLast (by simp) then 1 else 0 := by
  simpa only [List.append_assoc, List.singleton_append] using
    comparisons_end (a :: b :: u) (u ++ [a]) y (by simp) (by simp)

/-- Swapping the targets in two comparisons increases the number of descents by at most one. -/
private theorem swap_bound (x y b c : ℕ) :
    (if b < x then 1 else 0) + (if c < y then 1 else 0) ≤
      (if c < x then 1 else 0) + (if b < y then 1 else 0) + 1 := by
  split_ifs <;> omega

private theorem desc_cut (a b c : ℕ) (u v : List ℕ) :
    cDesc (a :: b :: u) + cDesc (a :: c :: v) ≤ cDesc ((a :: b :: u) ++ (a :: c :: v)) + 1 := by
  have h : ((a :: b :: u) ++ (a :: c :: v)).rotate 2 = (u ++ [a,c]) ++ (v ++ [a,b]) := by
    simp [List.append_assoc]
  change comparisons _ ((a :: b :: u).rotate 2) + comparisons _ ((a :: c :: v).rotate 2) ≤
    comparisons _ (((a :: b :: u) ++ (a :: c :: v)).rotate 2) + 1
  rw [h, comparisons_append _ _ _ _ (by simp), rotate_two, rotate_two]
  simp only [comparisons_block]
  have hs := swap_bound ((a :: b :: u).getLast (by simp)) ((a :: c :: v).getLast (by simp)) b c
  omega

private theorem repeat_form {l : List ℕ} (hn : ¬ l.Nodup) :
    ∃ p a u v, l = p ++ ((a :: u) ++ (a :: v)) := by
  induction l with
  | nil => simp at hn
  | cons x l ih =>
    by_cases hx : x ∈ l
    · obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
      exact ⟨[], x, u, v, rfl⟩
    · obtain ⟨p, a, u, v, h⟩ := ih fun hd => hn (List.nodup_cons.mpr ⟨hx, hd⟩)
      exact ⟨x :: p, a, u, v, congrArg (x :: ·) h⟩

/-- A repeated vertex yields two strictly shorter closed words.  Their edge lists
concatenate to a permutation of the original edge list. -/
theorem cut {l : List ℕ} (hn : ¬ l.Nodup) (hs : ∀ e ∈ cEdges l, e.1 < e.2) :
    ∃ s t : List ℕ, s ≠ [] ∧ t ≠ [] ∧ s.length < l.length ∧ t.length < l.length ∧
      (cEdges s ++ cEdges t).Perm (cEdges l) ∧ cDesc s + cDesc t ≤ cDesc l + 1 := by
  obtain ⟨p, a, u, w, hf⟩ := repeat_form hn
  let v := w ++ p
  have hr : l.rotate p.length = (a :: u) ++ (a :: v) := by
    rw [hf, List.rotate_append_length_eq]
    simp [v, List.append_assoc]
  have hp : (cEdges (a :: u) ++ cEdges (a :: v)).Perm (cEdges l) := by
    rw [← edges_cut, ← hr, edges_rotate]
    exact List.rotate_perm _ _
  have hloop : edge a a ∉ cEdges l := fun he => by simpa [edge] using hs _ he
  have hu : u ≠ [] := fun h => hloop <| hp.mem_iff.mp (List.mem_append_left _ (by simp [h, cEdges]))
  have hv : v ≠ [] := fun h => hloop <| hp.mem_iff.mp (List.mem_append_right _ (by simp [h, cEdges]))
  have hlen := congrArg List.length hr
  simp only [List.length_rotate, List.length_append, List.length_cons] at hlen
  refine ⟨a :: u, a :: v, by simp, by simp, ?_, ?_, hp, ?_⟩
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega
  · obtain ⟨b, u', hu'⟩ := List.exists_cons_of_ne_nil hu
    obtain ⟨c, v', hv'⟩ := List.exists_cons_of_ne_nil hv
    rw [← desc_rotate l p.length, hr, hu', hv']
    exact desc_cut a b c u' v'

end EG.WordSplit
