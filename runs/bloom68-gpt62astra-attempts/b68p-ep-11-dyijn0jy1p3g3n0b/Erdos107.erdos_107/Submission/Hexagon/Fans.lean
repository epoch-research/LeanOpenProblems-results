import Submission.Hexagon.Indexed

/-! Fan reachability and its first impossible length for hexagons. -/
set_option autoImplicit true

open EuclideanGeometry Erdos107.Small
namespace Hexshort

abbrev Left {n : ℕ} (v : Fin n → ℝ²) (a b c : Fin n) := 0 < turn (v a) (v b) (v c)

/-- Length `d+2` at anchor `i`, ending `j,k`. Used only with `i<j,k`. -/
def Reach {n : ℕ} (v : Fin n → ℝ²) (i : Fin n) : Nat → Fin n → Fin n → Prop
  | 0, j,k => Left v i j k
  | d+1,j,k => ∃ p, i < p ∧ Reach v i d p j ∧ Left v i j k ∧ Left v p j k

/-- Specialization of the overflow rule. No empty-interior requirement. -/
theorem overflow {n : ℕ} {P : Set ℝ²} {v : Fin n → ℝ²} (hm : ∀ a, v a ∈ P) (s : Normal v)
    {i j k : Fin n} (hj : i < j) (hk : i < k) (h : Reach v i 3 j k) : HasConvexNGon 6 P := by
  obtain ⟨p,hp,⟨b,hb,⟨a,ha,ab,bp,abp⟩,pj,bpj⟩,jk,pjk⟩ := h
  have ap := s.tr i a b p ha hb hp ab bp
  have aj := s.tr i a p j ha hp hj ap pj
  have ak := s.tr i a j k ha hj hk aj jk
  have bj := s.tr i b p j hb hp hj bp pj
  have bk := s.tr i b j k hb hj hk bj jk
  have pk := s.tr i p j k hp hj hk pj jk
  let q : Fin 5 → Fin n := ![a,b,p,j,k]
  apply fan_ngon (m:=3) (v i) (fun t => v (q t)) (hm i) (fun t => hm _)
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> first | exact ab | exact bp | exact pj | exact jk
                                          | exact ap | exact aj | exact ak | exact bj | exact bk | exact pk | exact absurd hxy (by decide)
  · intro t; fin_cases t <;> first | exact abp | exact bpj | exact pjk

end Hexshort
