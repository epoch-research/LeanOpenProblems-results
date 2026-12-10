import Submission.E101.Bridge.DirectionAssigned
import Submission.E101.Additive.Packet

/-! # Finite impossibility on the actual permuted rows

Use the calibrated terminal's representative form `Packet.terminal_bound`.
It supplies the uniform side threshold first. Only after seeing this crop
do we pull its exclusion neighborhood back to physical wire coordinates
and choose the precision of a *single* joint `ApproxPatchLift`.
-/
namespace E101.Bridge.Direction
open Process Terminal.Packet Run Finset Filter Function
open scoped Classical Topology
noncomputable section

/-- Uniform bound for genuine finite codes with both calibrated laws.
Every ordered physical port may play every role. No four-cap is imposed on
the code itself and no calibrated vector equality is imposed on its redraw. -/
theorem calibrated_bound {t : ℝ} (ht : t ≠ 0) (h1 : t ≠ 1) {K : ℕ} (hK : 0 < K) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {gap : ℝ} (x : Code) (S : Finset Cell) (σ : Equiv.Perm Role),
      0 < gap → Valid gap x → PatchLiftable x → (∀ p ∈ S, x.live p = true) →
      (Run.names x S).card ≤ n → n*n ≤ K*S.card → Calibrated x S σ t → False := by
  obtain ⟨M,exclude⟩ := terminal_bound ht h1 hK
  refine ⟨max 1 M,?_⟩; intro n large gap x S σ hg valid lift live width mass cal
  have pos : 0 < n := (le_max_left 1 M).trans large
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos pos pos).trans_le mass))
  obtain ⟨s,T,read,covered⟩ := Assigned.named valid hg live σ lift ⟨p,hp⟩ width mass cal
  have inj (r) : Injective (source T r) := read ▸ Assigned.labels_inj valid hg live s r
  have deny := exclude n ((le_max_right 1 M).trans large) _ T inj
  let old (i : Assigned.N x S) := (x.vel i,x.off i)
  let draw (params : Assigned.N x S → ℝ × ℝ) : Drawing (fun _ => Assigned.N x S) := fun r i =>
    Lab.vec (s (Assigned.index r) i) (params i).1 (params i).2
  have ct : Continuous draw := by apply continuous_pi; intro r; apply continuous_pi; intro i; dsimp [draw,Lab.vec]; fun_prop
  have orig : draw old = source T := read.symm
  rw [←orig] at deny
  obtain ⟨η,hη,ban⟩ := Metric.eventually_nhds_iff.mp ((ct.tendsto old).eventually deny)
  obtain ⟨D⟩ := lift S live η hη
  let params (i : Assigned.N x S) := (D.D.vel (Banks.wire D i),D.D.off (Banks.wire D i))
  have close : dist params old < η := by
    apply (dist_pi_lt_iff hη).mpr; intro i; rw [Prod.dist_eq]
    obtain ⟨hv,hh⟩ := Banks.data valid live i
    dsimp only [params,old,Banks.wire]; rw [←hv,←hh]; exact max_lt (D.vel_lt ..) (D.off_lt ..)
  apply ban close
  · intro ab hab b; obtain ⟨q,rfl,c,d⟩ := covered ab hab
    have atKer (r : Terminal.Pivot.Role) (j : Role) : draw params r (Assigned.name x σ q j) ∈ (Lab.test (D.D.pos q)).ker := by
      apply Lab.mem_ker.mpr; dsimp only [params,Assigned.name]; rw [Banks.wire_slot valid live]; exact D.D.on_wire q (σ j)
    cases b with
    | false =>
      change OnLine (draw params .A (Assigned.name x σ q 0)) (draw params .B (Assigned.name x σ q 1)) (draw params .C (T.sumKey (Assigned.pair x σ q)))
      rw [c]; exact Lab.onLine (atKer _ _) (atKer _ _) (atKer _ _)
    | true =>
      change OnLine (draw params .A (Assigned.name x σ q 0)) (draw params .B (Assigned.name x σ q 1)) (draw params .D (T.mixKey (Assigned.pair x σ q)))
      rw [d]; exact Lab.onLine (atKer _ _) (atKer _ _) (atKer _ _)
  · intro b; exact Lab.bank_cap D.D (Banks.wire D) (Banks.wire_inj valid live D) (fun i => s (Assigned.index (role b)) i)

end
end E101.Bridge.Direction
