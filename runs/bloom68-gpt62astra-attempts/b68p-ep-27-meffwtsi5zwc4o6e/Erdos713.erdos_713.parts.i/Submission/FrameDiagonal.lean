import Submission.FrameRoles

/-! For an ordinary split-free graph the directions of every clean frame
lie on one line. Independence of the seven point labels is what allows the
forbidden ordinary copy to be used in the adjacency double. -/
namespace E713.Frame
open Finset SimpleGraph
noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X] (G : SimpleGraph X)

def d0 : Fin 2 → Dir := ![0,1]
def d1 : Fin 2 → Dir := ![1,2]
theorem dd : ∀ k, d0 k ≠ d1 k := by decide

def diagonal (t : Quad X) (k : Fin 2) := join G (tip G t (d0 k)) (tip G t (d1 k))
variable {G} {t : Quad X}
theorem Clean.diag_inc (h : Clean G t) {i k} (hi : i = d0 k ∨ i = d1 k) :
    G.Adj (tip G t i) (diagonal G t k) := by
  rcases hi with rfl|rfl
  · exact (join_adj G (h.pair (dd k))).1
  · exact (join_adj G (h.pair (dd k))).2

theorem Clean.fresh (h : Clean G t) (l k) : side G t l ≠ diagonal G t k := by
  intro eq
  have hb {i} (hi : i = d0 k ∨ i = d1 k) := h.1.only (eq ▸ h.diag_inc hi : G.Adj (tip G t i) (side G t l))
  exact no_shared_side _ _ _ (dd k) (hb (Or.inl rfl)) (hb (Or.inr rfl))

private theorem onRow : ∀ (c : Corner) (l : Side), l.castAdd 2 ∈ row (c.castAdd 3) → On l c := by decide
private theorem noRow : ∀ (c : Corner) (k : Fin 2), k.natAdd 6 ∉ row (c.castAdd 3) := by decide
private theorem tipRow : ∀ (i : Dir) (l : Side), l.castAdd 2 ∈ row (i.natAdd 4) → l = leftS i ∨ l = rightS i := by decide
private theorem diagRow : ∀ (i : Dir) (k : Fin 2), k.natAdd 6 ∈ row (i.natAdd 4) → i = d0 k ∨ i = d1 k := by decide
private theorem usedRow : ∀ j, ∃ i, j ∈ row i := by decide

/-- Failure to close the diagonal gives an injective split, not just one in
the double. -/
theorem Clean.split (h : Clean G t) (hopen : diagonal G t 0 ≠ diagonal G t 1) : Split G := by
  let p := Fin.append t (tip G t)
  let l := Fin.append (side G t) (diagonal G t)
  have hp : Function.Injective p := Fin.append_injective_iff.mpr
    ⟨fun _ _ he => by_contra fun hn => (h.1.1.1.pair hn).1 he,
     fun _ _ he => by_contra fun hn => (h.pair hn).1 he, fun c i => (h.1.pair c i).1⟩
  have hl : Function.Injective l := by
    apply Fin.append_injective_iff.mpr
    refine ⟨fun _ _ e => by_contra fun hn => (h.1.1.pair hn).1 e, ?_, h.fresh⟩
    intro i j eq; fin_cases i <;> fin_cases j <;> first | rfl | exact (hopen eq).elim | exact (hopen eq.symm).elim
  have inc : ∀ i j, j ∈ row i → G.Adj (p i) (l j) := by
    refine (Fin.forall_fin_add (m := 4) (n := 3) _).2 ?_
    constructor <;> intro i <;> refine (Fin.forall_fin_add (m := 6) (n := 2) _).2 ?_ <;>
      constructor <;> intro j hj <;> simp only [p,l,Fin.append_left,Fin.append_right]
    · exact h.1.1.1.inc (onRow _ _ hj)
    · exact False.elim (noRow _ _ hj)
    · exact h.1.1.inc (tipRow _ _ hj)
    · exact h.diag_inc (diagRow _ _ hj)
  have ind : ∀ i j, ¬ G.Adj (p i) (p j) := by
    refine (Fin.forall_fin_add (m := 4) (n := 3) _).2 ?_
    constructor <;> intro i <;> refine (Fin.forall_fin_add (m := 4) (n := 3) _).2 ?_ <;>
      constructor <;> intro j <;> simp only [p,Fin.append_left,Fin.append_right]
    · by_cases e : i = j
      · subst j; exact G.irrefl
      · exact (h.1.1.1.pair e).2.2
    · exact (h.1.pair _ _).2.2
    · exact fun ha => (h.1.pair _ _).2.2 ha.symm
    · by_cases e : i = j
      · subst j; exact G.irrefl
      · exact (h.pair e).2.2
  refine ⟨⟨p,hp⟩,⟨l,hl⟩,?_,inc⟩
  intro i j he; obtain ⟨i',hi⟩ := usedRow j
  change p i = l j at he; exact ind i' i (he ▸ inc i' j hi)

theorem Clean.closed (h : Clean G t) (hs : ¬ Split G) (i : Dir) : G.Adj (diagonal G t 0) (tip G t i) := by
  have he : diagonal G t 0 = diagonal G t 1 := by_contra fun hn => hs (h.split hn)
  fin_cases i
  · exact (h.diag_inc (k := 0) (Or.inl rfl)).symm
  · exact (h.diag_inc (k := 0) (Or.inr rfl)).symm
  · rw [he]; exact (h.diag_inc (k := 1) (Or.inr rfl)).symm

end
end E713.Frame
