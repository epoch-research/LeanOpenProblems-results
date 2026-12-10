import Submission.Replica17.Shell.SquareCases9
import Submission.Replica17.Shell.ShellParam9
import Submission.Replica17.Shell.Matching13
import Submission.Replica17.Shell.Rim13

/-!
# No genuine-dyad square at a non-full-rank center

A four-cycle of true-dyad edges leaves only its diagonals as potential
outsider-free stable rim pairs. We consider the actual two diagonal masks,
without identifying hulls of those masks with the masks themselves.
-/

open Set Filter Topology
open SquareCases9
namespace Shell20.Cover

variable (C : Shell20.Cover (Fin 5))

private theorem regK9 (i : Fin 5) : C.K i = closure (interior (C.K i)) := by
  refine Subset.antisymm (closure_mono ?_) (closure_minimal interior_subset isClosed_closure)
  exact (C.opn i).subset_interior_iff.mpr subset_closure

private theorem safeK9 (i : Fin 5) : Rays32.NoEdge (C.K i) :=
  fun _ hx _ hy => C.interiorAvoid i hx hy

private theorem sweepK9 (i : Fin 5) : Square13.Sweep (C.K i) :=
  Square13.sweep_closure (fun _ hx _ hy => C.Oavoid i hx hy)

private theorem mask_chart9 {p : ℂ} {a c : Fin 5} {t : ℝ}
    (ht : t ∈ mask (SquareCases9.T C p) (Lr C p) {a,c}) :
    p + Square13.wheel t ∈ (C.K a ∩ C.K c) ∩ interior (C.K a ∪ C.K c) := by
  have h : Lr C p t = {a,c} := ht.2
  have hi (i : Fin 5) : p + Square13.wheel t ∈ C.K i ↔ i ∈ ({a,c} : Finset (Fin 5)) := by
    rw [← h]; exact (Lr_mem_iff C p).symm
  refine ⟨⟨(hi _).mpr (by simp), (hi _).mpr (by simp)⟩,?_⟩
  apply chart_of_pair C.K (fun _ => isClosed_closure) C.cov
  intro j hj; simpa using (hi j).mp hj

/-- In a five-set cover, if a hue absent near `p` hits every stable list
except for two prescribed complementary pairs of the four other labels,
there is a geometric contradiction. `e` need only be absent *at* `p`,
since closedness then removes it on a neighborhood. -/
theorem no_diagonal_matching (p : ℂ) {a b c d e : Fin 5}
    (en : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e)
    (he : e ∉ C.I p)
    (hclass : ∀ t ∈ SquareCases9.T C p, e ∈ Lr C p t ∨ Lr C p t = {a,c} ∨ Lr C p t = {b,d}) : False := by
  let S := SquareCases9.T C p
  let L := Lr C p
  let A := mask S L {a,c}
  let B := mask S L {b,d}
  have hsingle (j k l m : Fin 5) (en' : ∀ i, i = j ∨ i = k ∨ i = l ∨ i = m ∨ i = e)
      (hh : ∀ t ∈ S, e ∈ L t ∨ L t = {j,l}) : False := by
    apply Rim13.not_sphere_subset_open_closures (C.opn k) (C.opn m) (C.ind k) (C.ind m) p
    exact single_pair_circle C.K en' C.cov (fun _ => isClosed_closure) (T_open C p)
      (T_dense C p) hh (Lr_adj_disjoint C p) (Lr_adj_tip C p)
  by_cases ha : A.Nonempty
  swap
  · apply hsingle b a d c (fun i => by have := en i; tauto)
    intro t ht
    rcases hclass t ht with h|h|h
    · exact Or.inl h
    · exact (ha ⟨t,ht,h⟩).elim
    · exact Or.inr h
  by_cases hb : B.Nonempty
  swap
  · apply hsingle a b c d en
    intro t ht
    rcases hclass t ht with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hb ⟨t,ht,h⟩).elim
  have oa : IsOpen A := mask_open (T_open C p) (Lr_eventually_eq C p)
  have ob : IsOpen B := mask_open (T_open C p) (Lr_eventually_eq C p)
  refine Square13.not_matching (regK9 C a) (regK9 C c) (Kc:=C.K b) (Kd:=C.K d)
    isClosed_closure isClosed_closure (safeK9 C a) (safeK9 C c)
    (sweepK9 C a) (sweepK9 C c) (sweepK9 C b) (sweepK9 C d)
    oa ha ob hb (fun t ht => mask_chart9 C ht) (fun t ht => (mask_chart9 C ht).1)
    ?_ isClosed_closure (sweepK9 C e) ?_ (mask_hit (T_open C p) (T_dense C p) hclass (Lr_adj_disjoint C p))
  · rw [mem_interior_iff_mem_nhds]
    filter_upwards [C.upper p] with x hx
    obtain ⟨i,hi⟩ := C.cov x
    have hin := hx (C.mem_I.mpr hi)
    rcases en i with rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (Or.inl hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (Or.inr hi)
    · exact (he hin).elim
  · intro t ht s hs hx hn
    have hx' : turn s ≠ turn t := fun h => hx (congrArg (fun z : Circle => (z : ℂ)) h.symm)
    have hn' : turn s ≠ -turn t := by
      intro h; apply hn
      change (turn t : ℂ) = -(turn s : ℂ)
      rw [h, Circle.coe_neg, neg_neg]
    have htip := Lr_mixed_tip C p t ht.1 s hs.1 hx' hn'
    obtain ⟨i, hi⟩ := C.cov (p + Square13.wheel t + Square13.wheel s)
    have hl : Lr C p t = {a,c} := ht.2
    have hl' : Lr C p s = {b,d} := hs.2
    rcases en i with rfl|rfl|rfl|rfl|rfl
    · exact (htip _ (by simp [hl,hl']) hi).elim
    · exact (htip _ (by simp [hl,hl']) hi).elim
    · exact (htip _ (by simp [hl,hl']) hi).elim
    · exact (htip _ (by simp [hl,hl']) hi).elim
    · exact hi

/-- A four-cycle of genuine dyad edges is impossible at a center of rank < 5.
The four listed edges and the two opposite-pair inequalities are exactly the
input fields of the finite-graph square predicate. -/
theorem no_square {G : SimpleGraph (Fin 5)} {p : ℂ}
    (hT : IsTotallyDisconnected C.T) (hTT : C.TTnonedges p G)
    (hEnd : ∀ {i j}, G.Adj i j → i ∈ C.I p) (hI : C.I p ≠ Finset.univ)
    {a b c d : Fin 5} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  obtain ⟨e,he,hEq,en⟩ := names_of_square G _ hEnd hI hab hbc hcd hda hac hbd
  apply no_diagonal_matching C p en he
  intro t ht
  have hout : ∀ j, j ∉ C.I p → j=e := by
    intro j hj
    rw [hEq] at hj
    have := en j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    tauto
  exact classify G en hab hbc hcd hda _ (Lr_nonempty C p t) (Lr_card_le_two C p hT _ ht)
    (Lr_singleton_outsider C p hout t) (Lr_pair_nonedge C p hTT _ ht)

end Shell20.Cover

