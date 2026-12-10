import Submission.HeavyCounting
import Submission.HeavyCore

/-! Apply weighted peeling to the final edges of surviving paths. -/

namespace E571.Heavy
noncomputable section
open Finset SimpleGraph
open scoped Classical

variable {W : Type} [Fintype W]

/-- The terminal and penultimate vertex are taken in separate copies of the
vertex set. A terminal's row budget per incident edge is `|X| F`. At `z`,
the column budget per edge is the number of possible prefixes ending at `z`. -/
theorem last_edge_core (G : SimpleGraph W) {M F n Δ : ℕ} (hΔ : ∀ x, G.degree x ≤ Δ)
    (X A : Finset W) (Q : Finset (Seq W (n+2)))
    (hp : ∀ p ∈ Q, Path G p) (hx : ∀ p ∈ Q, p 0 ∈ X) (hy : ∀ p ∈ Q, p (Fin.last (n+2)) ∈ A)
    (hf : ∀ x y z, (fiber₃ Q x y z (Fin.last (n+1)).castSucc).card ≤ F)
    (hm : M * (A.card * (X.card*F) + X.card * Δ^(n+1)) < Q.card) :
    ∃ D : Core G M, D.A ⊆ A := by
  classical
  let ini (p : Seq W (n+2)) : Seq W (n+1) := fun i => p i.castSucc
  let fin (p : Seq W (n+2)) := p (Fin.last (n+2))
  let pen (p : Seq W (n+2)) := p (Fin.last (n+1)).castSucc
  let Qy (y : W) := Q.filter (fun p => fin p = y)
  let Qyz (y z : W) := (Qy y).filter (fun p => pen p = z)
  let v (y z : W) := (Qyz y z).card
  let pre := routes G X (n+1)
  let col (z : W) := (pre.filter fun q => q (Fin.last (n+1)) = z).card
  have memQ {y z : W} {p : Seq W (n+2)} : p ∈ Qyz y z ↔ (p ∈ Q ∧ fin p = y) ∧ pen p = z := by
    simp only [Qyz,Qy,mem_filter]
  have hsum : Q.card = ∑ y ∈ A, ∑ z : W, v y z := calc
    _ = ∑ y ∈ A, (Qy y).card := card_eq_sum_card_fiberwise hy
    _ = _ := by
      apply sum_congr rfl; intro y _
      exact card_eq_sum_card_fiberwise (fun p (_ : p ∈ Qy y) => mem_univ (pen p))
  have hz : ∀ y z, ¬ G.Adj y z → v y z = 0 := by
    intro y z hn
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro p h
    obtain ⟨⟨hq,rfl⟩,rfl⟩ := memQ.mp h
    exact hn ((hp p hq).2 (Fin.last (n+1))).symm
  have hr : ∀ y z, v y z ≤ X.card * F := by
    intro y z
    apply card_le_fibers (Qyz y z) X (fun p => p 0) F (fun p h => hx p (memQ.mp h).1.1)
    intro x _
    refine (card_le_card ?_).trans (hf x y z)
    intro p h
    obtain ⟨h,hx'⟩ := mem_filter.mp h
    obtain ⟨⟨h',hy'⟩,hz'⟩ := memQ.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h',hx',hy'⟩,hz'⟩
  have hc : ∀ y z, v y z ≤ col z := by
    intro y z
    apply card_le_card_of_injOn ini
    · intro p h
      obtain ⟨⟨h',_⟩,hz'⟩ := memQ.mp h
      exact mem_filter.mpr ⟨route_prefix (mem_routes.mpr ⟨hx p h',(hp p h').2⟩),hz'⟩
    · intro p h q h' he
      exact eq_of_init_last he ((memQ.mp h).1.2.trans (memQ.mp h').1.2.symm)
  have hcol : ∑ z : W, col z = pre.card :=
    (card_eq_sum_card_fiberwise (s := pre) (fun q _ => mem_univ (q (Fin.last (n+1))))).symm
  obtain ⟨D,ha,-⟩ := core_of_mass G M v (fun _ => X.card*F) col hz hr hc A univ (by
    rw [← hsum,hcol]; simp only [sum_const,nsmul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_left (card_routes hΔ X _) _)) hm)
  exact ⟨D,ha⟩

end
end E571.Heavy
