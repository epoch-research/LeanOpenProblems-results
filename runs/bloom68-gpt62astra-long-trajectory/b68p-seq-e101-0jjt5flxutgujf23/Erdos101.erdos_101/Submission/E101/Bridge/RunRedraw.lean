import Submission.E101.Bridge.RunLabGeometry
import Submission.E101.Bridge.RunBanks

/-! # A simultaneous redraw of the actual calibrated name relation

Use an open neighborhood of this one finite table. First pull it back to
the velocity/intercept readings, *then* select the precision of the one
patch lift. The projective cap is invoked only at that lift. -/
namespace E101.Bridge.Run.Banks
open Process Terminal.Packet Finset Filter
open scoped Classical Topology
noncomputable section
variable {x : Code} {U : Finset Cell} {gap : ℝ}

/-- `Realizes` and the cap hold simultaneously arbitrarily near the
physical source. Nothing states that a lift satisfies the two calibrated
vector laws, or that the exclusion radius is uniform as the crop grows. -/
theorem redraw (valid : Valid gap x) (live : ∀ p ∈ U, x.live p = true) (lift : PatchLiftable x)
    (w : Word ℝˣ) (s : Flag → ℝˣ) {k n : ℕ} (T : Named (fun _ => N x U) (ratio w : ℝ) k n)
    (read : ∀ r, source T r = label w s r)
    (covered : ∀ ab ∈ T.pairs, ∃ p : U, ab = pair x p ∧ T.sumKey ab = slot x p 2 ∧ T.mixKey ab = slot x p 3) :
    ∃ᶠ Y in 𝓝 (source T), Realizes T Y ∧ ∀ b, BankCap (Y (role b)) := by
  let old (i : N x U) := (x.vel i,x.off i)
  let draw (params : N x U → ℝ × ℝ) : Drawing (fun _ => N x U) := fun r i =>
    Lab.vec (factor w s r i) (params i).1 (params i).2
  have ct : Continuous draw := by
    apply continuous_pi; intro r; apply continuous_pi; intro i; dsimp [draw,Lab.vec]; fun_prop
  have eqn : draw old = source T := by funext r; exact (read r).symm
  intro absent
  rw [← eqn] at absent
  obtain ⟨η,hη,ban⟩ := Metric.eventually_nhds_iff.mp ((ct.tendsto old).eventually absent)
  obtain ⟨D⟩ := lift U live η hη
  let params (i : N x U) := (D.D.vel (wire D i),D.D.off (wire D i))
  have close : dist params old < η := by
    apply (dist_pi_lt_iff hη).mpr; intro i; rw [Prod.dist_eq]
    obtain ⟨hv,hh⟩ := data valid live i
    dsimp only [params,old,wire]; rw [← hv,← hh]; exact max_lt (D.vel_lt ..) (D.off_lt ..)
  apply ban close; constructor
  · intro ab hab b; obtain ⟨p,rfl,c,d⟩ := covered ab hab
    have atKer (r : Terminal.Pivot.Role) (j : Role) : draw params r (slot x p j) ∈ (Lab.test (D.D.pos p)).ker := by
      apply Lab.mem_ker.mpr; dsimp only [params]; rw [wire_slot valid live]; exact D.D.on_wire p j
    cases b with
    | false =>
      change OnLine (draw params .A (slot x p 0)) (draw params .B (slot x p 1)) (draw params .C (T.sumKey (pair x p)))
      rw [c]; exact Lab.onLine (atKer _ _) (atKer _ _) (atKer _ _)
    | true =>
      change OnLine (draw params .A (slot x p 0)) (draw params .B (slot x p 1)) (draw params .D (T.mixKey (pair x p)))
      rw [d]; exact Lab.onLine (atKer _ _) (atKer _ _) (atKer _ _)
  · intro b; exact Lab.bank_cap D.D (wire D) (wire_inj valid live D) (factor w s (role b))

end
end E101.Bridge.Run.Banks
