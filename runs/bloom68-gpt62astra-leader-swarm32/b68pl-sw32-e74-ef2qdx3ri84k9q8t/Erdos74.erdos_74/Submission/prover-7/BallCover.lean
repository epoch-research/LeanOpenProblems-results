import Submission.BallRoots

/-! A set covered by finitely many small balls in an ambient graph of high odd girth is bipartite. -/
namespace Erdos74
open SimpleGraph

theorem bipartite_of_short_roots {α : Type*} (H : SimpleGraph α) (S : Set α)
    (root : S → α) (R L : ℕ)
    (stable : ∀ x y : S, H.Adj x y → root x = root y)
    (short : ∀ x : S, ∃ p : H.Walk (root x) x, p.length ≤ R)
    (hodd : ∀ u (p : H.Walk u u), p.length ≤ L → ¬ Odd p.length)
    (hL : 2 * R + 1 ≤ L) : (H.induce S).IsBipartite := by
  classical
  choose P hP using short
  refine ⟨Coloring.mk (fun x ↦ ⟨(P x).length % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro x y h hcol
  have hxy : H.Adj x y := h
  have hroot := stable x y hxy
  let q := ((P x).concat hxy).append (((P y).reverse).copy rfl hroot.symm)
  have hq : q.length = (P x).length + 1 + (P y).length := by simp [q]
  have hpar : (P x).length % 2 = (P y).length % 2 := congrArg Fin.val hcol
  apply hodd (root x) q
  · have := hP x
    have := hP y
    omega
  · rw [hq, Nat.odd_iff]
    omega

theorem bipartite_of_ballCover {α : Type*} (H : SimpleGraph α) (S : Set α) (C : Finset α)
    (r L : ℕ) (near : ∀ v ∈ S, ∃ c ∈ C, ∃ p : H.Walk c v, p.length ≤ r)
    (hodd : ∀ v (p : H.Walk v v), p.length ≤ L → ¬ Odd p.length)
    (hL : 2 * ((2 * r + 1) * C.card + r) + 1 ≤ L) : (H.induce S).IsBipartite := by
  obtain ⟨root, stable, short⟩ := ballCover_roots H S C r near
  exact bipartite_of_short_roots H S root _ L stable short hodd hL

end Erdos74
