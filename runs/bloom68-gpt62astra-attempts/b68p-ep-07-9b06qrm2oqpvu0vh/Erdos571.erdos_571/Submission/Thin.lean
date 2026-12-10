import Submission.PathCount
import Submission.Routes
import Submission.ThinColor
import Submission.ThinPacking
import Submission.ThinPaths
namespace Apex571
open Finset SimpleGraph
open scoped Classical

theorem thin (m F : ℕ) (hF : 1 ≤ F) : ∃ A : ℕ, 1 ≤ A ∧
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (L : ℕ → ℕ) (s t : W),
    (∀ j, 1 ≤ j → j ≤ m+1 → ∀ x y : W,
      ((goodPaths G j (m+1) L).filter (fun p => p 0 = x ∧ p (Fin.last j) = y)).card ≤ F) →
    ∃ R : Routing m G s t, ((goodPaths G (m+3) (m+1) L).filter
      (fun p => p 0 = s ∧ p (Fin.last (m+3)) = t)).card ≤ A * R.P.card := by
  classical
  let K := F + (m*m)*(F*F)
  refine ⟨3^(m+2) * K, ?_, ?_⟩
  · have h : 0 < F := hF
    change 0 < 3^(m+2) * (F + (m*m)*(F*F))
    positivity
  intro W _ G L s t bound
  let P := PathCount.endFiber G (m+3) (m+1) L s t
  have hinj : ∀ p ∈ P, Function.Injective (connection p) := by
    intro p hp
    exact (PathCount.isPath_seg (PathCount.mem_goodPaths.mp (PathCount.mem_endFiber.mp hp).1).1
      1 (m+1) (by omega)).1
  obtain ⟨c, hc⟩ := Thinning.color_code P connection hinj (Thinning.role m)
  let T := P.filter (fun p => ∀ i, c (connection p i) = Thinning.role m i)
  have hT : T ⊆ P := filter_subset ..
  obtain ⟨Q, hQT, hpw, hcard⟩ := Thinning.pack T Thinning.Clash Thinning.clash_self
    (fun {_ _} h => Thinning.clash_symm h) K (fun q _ => Thinning.clash_count hT bound q)
  obtain ⟨R, hR⟩ := Thinning.routing_of_packed (hQT.trans hT) c
    (fun _ hp => (mem_filter.mp (hQT hp)).2) hpw
  refine ⟨R, ?_⟩
  calc
    P.card ≤ 3^(m+2) * T.card := by
      simp only [Fintype.card_fin] at hc
      refine hc.trans_eq (congrArg (fun S : Finset (Chain W (m+3)) => 3^(m+2) * S.card) ?_)
      ext p
      simp only [T, mem_filter]
    _ ≤ 3^(m+2) * (K * Q.card) := Nat.mul_le_mul_left _ hcard
    _ = (3^(m+2) * K) * R.P.card := by rw [hR, Nat.mul_assoc]
end Apex571
