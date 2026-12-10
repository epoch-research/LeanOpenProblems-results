import Submission.PathCapFamily

/-! # Recovering the work-degree bound by choosing the tuple threshold larger -/
namespace E571.PathCap
open Finset SimpleGraph
variable {n j A M D : ℕ} {H : Host n} {F : Finset (Path H j)}

open scoped Classical in
/-- Pinning the first interior vertex: a heavy tuple needs more than `M/A`
actual neighbours even if the lower degree parameter is not supplied large. -/
lemma heavy_lt_degree_mul_pin (degree : ∀ x, H.G.degree x ≤ D) (hj : 2 ≤ j) (pin : OnePin F A)
    (heavy : Heavy F M) (p : Path H j) (hp : p ∈ F) : M < D*A := by
  classical
  let T := fiber F Path.ends p.ends
  have h := card_le_fibers T (·.pt 1) (H.G.neighborFinset (p.pt 0)) (c := A) (by
    intro q hq; obtain ⟨_,he⟩ := mem_fiber.mp hq
    have h₀ : q.pt 0 = p.pt 0 := congrArg Prod.fst he
    apply (H.G.mem_neighborFinset ..).mpr; rw [← h₀]; exact q.next 0 (by omega))
    (fun x _ => pin p hp 1 (by omega) (by omega) x)
  rw [card_neighborFinset_eq_degree] at h
  exact (heavy p hp).trans_le (h.trans (Nat.mul_le_mul_right _ (degree _)))

lemma nonempty_of_dense {T : Type*} {F : Finset T} {d L : ℕ} (hn : 0 < n) (hd : 0 < d)
    (dense : n*d^j ≤ L*#F) : F.Nonempty := by
  rw [← card_pos]; by_contra! h
  rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at dense
  exact (show 0 < n*d^j by positivity).not_ge dense

end E571.PathCap
