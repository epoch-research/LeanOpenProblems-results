import Submission.PairedRank104

/-! # Polynomial relations and rank under reflection -/

namespace Erdos104.PairedRank

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- The point whose coordinatewise sum with `p` is `s`. -/
def rflPt (s p : Pt E) : Pt E := (s.1 - p.1, s.2 - p.2)

/-- Every polynomial over `k` that vanishes at `p` also vanishes at `q`. -/
def Flags (k : Type*) [Field k] [Algebra k E] (p q : Pt E) : Prop :=
  ∀ P : MvPolynomial (Fin 2) k,
    MvPolynomial.aeval (coords p) P = 0 → MvPolynomial.aeval (coords q) P = 0

/-- Algebraic dependence is preserved when all vanishing relations are preserved. -/
theorem Flags.dependent {p q : Pt E} (h : Flags k p q) (hd : ¬ Dominant k p) :
    ¬ Dominant k q := by
  intro hq
  exact hd (algebraicIndependent_iff.mpr fun P hP ↦ hq.eq_zero_of_aeval_eq_zero P (h P hP))

/-- Over `A`, adding back the coordinates of `p` recovers `s` from `rflPt s p`.
Linear disjointness ensures that a `k`-dominant `s` would remain dominant over `A`. -/
theorem not_dom_of_sub {A M : IntermediateField k E} {p s : Pt E}
    (ma : M.LinearDisjoint A) (ha : Based A p) (hs : Based M s)
    (h : ¬ Dominant k (rflPt s p)) : ¬ Dominant k s := by
  intro hdom
  let F := ptField A (rflPt s p)
  have hp : AlgPoint F p := (based_alg ha).overField
  have hr : AlgPoint F (rflPt s p) := alg_over_self A _
  apply h (dominant_of_alg (dominant_over ma hs hdom) ?_)
  change AlgPoint F s
  exact ⟨by simpa [rflPt] using hr.1.add hp.1, by simpa [rflPt] using hr.2.add hp.2⟩

open MvPolynomial in
/-- Transfer the affine line equation with its original slope and intercept. -/
theorem Flags.line {p q : Pt E} {l t : k} (hF : Flags k p q)
    (h : p.2 = algebraMap k E l * p.1 + algebraMap k E t) :
    q.2 = algebraMap k E l * q.1 + algebraMap k E t := by
  let P : MvPolynomial (Fin 2) k := X 1 - (C l * X 0 + C t)
  have on_line (u : Pt E) : aeval (coords u) P = 0 ↔
      u.2 = algebraMap k E l * u.1 + algebraMap k E t := by
    simp only [P, map_sub, map_add, map_mul, aeval_X, aeval_C, sub_eq_zero]
    rfl
  exact (on_line q).mp (hF P ((on_line p).mpr h))

end Erdos104.PairedRank
