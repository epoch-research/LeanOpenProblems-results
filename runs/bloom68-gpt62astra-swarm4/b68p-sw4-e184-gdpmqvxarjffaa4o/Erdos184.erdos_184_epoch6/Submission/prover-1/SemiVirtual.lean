import Submission.SemiPath

/-! Realizing a virtual route by two ambient edges per virtual edge. -/

namespace Erdos184.Semi
open Finset SimpleGraph

open Classical in
/-- Connect two ports of a local atlas using fresh reservoir vertices and unused edges.
The ports themselves can lie in the forbidden set. -/
theorem inside_via {V : Type*} [Fintype V] {G F : SimpleGraph V} {s R : Finset V} {K h d : ℕ}
    (A : LocalAtlas F s R K h) (H : ForkReservoir G F R h) (Z : Finset V) (U : SimpleGraph V)
    (hcap : Z.card + 2 * d < h) (hdeg : ∀ x ∉ Z, U.degree x ≤ d) {u v : V}
    (hu : u ∈ s) (hv : v ∈ s) (hdu : U.degree u ≤ d) (hdv : U.degree v ≤ d) :
    Via (G \ U) (R \ Z) u v (4 * K + 8) := by
  classical
  -- Keep the original ports fixed, including when lifting a suffix of the virtual walk.
  let good (x : V) : Prop := x = u ∨ x = v ∨ x ∈ R \ Z
  have low (x : V) (hx : good x) : U.degree x ≤ d := by
    rcases hx with rfl | rfl | hx
    · exact hdu
    · exact hdv
    · exact hdeg x (mem_sdiff.mp hx).2
  have lift {a b : V} (p : F.Walk a b) (hs : ∀ x ∈ p.support, good x) :
      ∃ q : (G \ U).Walk a b, q.length = 2 * p.length ∧
        (∀ x ∈ q.support, good x) ∧ ∀ e ∈ q.edges, ∃ x ∈ R \ Z, x ∈ e := by
    induction p with
    | nil => exact ⟨.nil, by simp, hs, by simp⟩
    | @cons a b c hab p ih =>
      rw [Walk.support_cons, List.forall_mem_cons] at hs
      have ha := low a hs.1
      have hb := low b (hs.2 b p.start_mem_support)
      obtain ⟨x, hx, hax, hxb⟩ := H.step U Z hab (by omega)
      obtain ⟨q, hq, hqs, hqe⟩ := ih hs.2
      refine ⟨.cons hax (.cons hxb q), ?_, ?_, ?_⟩
      · simp only [Walk.length_cons]; omega
      · simp only [Walk.support_cons, List.forall_mem_cons]
        exact ⟨hs.1, Or.inr (Or.inr hx), hqs⟩
      · simp only [Walk.edges_cons, List.forall_mem_cons]
        exact ⟨⟨x, hx, Sym2.mem_mk_right _ _⟩, ⟨x, hx, Sym2.mem_mk_left _ _⟩, hqe⟩
  obtain ⟨p, hlen, hp⟩ := A.virtual_path Z (by omega) hu hv
  obtain ⟨q, hlen', hqs, hqe⟩ := lift p hp
  exact ⟨q, by omega, hqs, hqe⟩

end Erdos184.Semi
