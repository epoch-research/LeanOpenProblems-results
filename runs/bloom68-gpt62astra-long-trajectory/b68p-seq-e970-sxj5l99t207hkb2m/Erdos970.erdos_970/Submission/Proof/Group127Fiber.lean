import Submission.Proof.Group127Keys

/-! # Exact target-dependent cut of the installed column family

In `Y=X/q` coordinates the dilation is `κ=q/Q ∈ [1,2)`. The actual
Supply126 annulus is `(Yκ/t,YκW/t]`, not the annulus obtained by
silently replacing a dyadic base by its target. Public (joint) masks
are permitted under finite reindexing, without any tensor-product claim. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127
open scoped Classical
noncomputable section
variable (F : Family)

theorem mask_annulus {H : ℕ} {g : Key F.r} {q : ℕ} {u : Fin F.r → ℕ} (ok : mask F H g q u) :
    let Y := F.X/q; let κ := (q:ℝ)/g.Q; let v := g.f*∏ i,u i
    1 ≤ κ ∧ κ < 2 ∧ Y*κ/g.t < (v:ℝ) ∧ (v:ℝ) ≤ Y*κ/g.t*F.W ∧
      Squarefree v ∧ Free F.T v ∧ Free F.D v ∧ F.r ≤ (marks F.S v).card := by
  obtain ⟨_,ha,_,_,_,_,_,qb,_⟩ := (mask_iff F H g q u).mp ok
  obtain ⟨hq,_,hv⟩ := mem_names.mp ha
  have pr := F.banks.targetPrime _ (F.banks.targets hq)
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have bp : 0<(g.Q:ℝ) := Nat.cast_pos.mpr (qb ▸ base_pos q)
  have ⟨l,r⟩ := in_prime_dyad pr.ne_zero
  change base q ≤ q at l; change q < 2*base q at r; rw [qb] at l r
  refine ⟨(one_le_div bp).mpr (by exact_mod_cast l),(div_lt_iff₀ bp).mpr (by exact_mod_cast r),?_⟩
  have eqn : F.X/q*((q:ℝ)/g.Q) = F.X/g.Q := by field_simp
  rw [eqn,← qb]
  apply (mem_annulus (show 0 ≤ F.X/(base q:ℝ)/g.t by have := F.X_nonneg; positivity)).mp hv

end
end Erdos970.Research.Group127
