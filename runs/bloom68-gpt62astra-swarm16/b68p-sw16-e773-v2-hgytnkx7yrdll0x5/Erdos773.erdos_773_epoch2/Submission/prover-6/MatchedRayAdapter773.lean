import Submission.MatchedHalfAdapter773
import Submission.RowRays773

/-! # Actual row and affine-tube clients of the signed half-host selector -/
namespace Erdos773.MatchedHalf
noncomputable section
open Finset MiddleInput
open scoped Pointwise

/-- f279 puts `SmallHost` in `RowRays`, with the f190 vertical fiber. -/
theorem Slot.smallHost {s N D f τ Y} (h : Slot s N D f τ Y) :
    RowRays.SmallHost (HalfPeak.push s Y) D := by
  have hD := Nat.pos_of_mul_pos_right ((h.nonempty.add h.nonempty).card_pos.trans_le h.doubling)
  exact ⟨h.doubling,fun k => (h.fiberOne k).trans hD⟩

/-- Enlarge the independently small host budget to also cover a subsequent row-density loss. -/
theorem Slot.smallHost_le {s N D f τ Y} (h : Slot s N D f τ Y) {J : ℕ} (hj : D ≤ J) :
    RowRays.SmallHost (HalfPeak.push s Y) J :=
  ⟨h.doubling.trans (Nat.mul_le_mul_right _ hj),fun k => (h.smallHost.fiber k).trans hj⟩

/-- Plus then minus, as in `RowRays.fixed_rows`. -/
theorem Selected.smallHosts {R S N K g h τ t Ym Yp} (hs : Selected R S N K g h τ t Ym Yp) :
    RowRays.SmallHost (HalfPeak.push true Yp) (MatchedHosts.dbl K) ∧
    RowRays.SmallHost (HalfPeak.push false Ym) (MatchedHosts.dbl K) :=
  ⟨hs.plus.smallHost,hs.minus.smallHost⟩

/-- One assignment works on every subsequent choice of successful columns, bases and
pairs of rows. The old real parameter, not a phase chosen from either host, determines
`theta` exactly. The base `b` is an INTEGER, not a natural cast. -/
theorem Selected.rows {R S N K g h τ t Ym Yp} (hs : Selected R S N K g h τ t Ym Yp) :
    ∃ p : ℕ → ℤ → RowRays.Row,
      (∀ i b j, (p i b).theta j = ((t (natLabel (i,j,b))/2:ℝ):UnitAddCircle)) ∧
      ∀ i b (T : Finset ℕ), (∀ j ∈ T, natLabel (i,j,b) ∈ S) →
        RowRays.Aligned (HalfPeak.push true Yp) (HalfPeak.push false Ym)
          (RowRays.sqZ i) b T (width N) (p i b) := by
  classical
  have hw (i : ℕ) (b : ℤ) (j : ℕ) (hj : natLabel (i,j,b) ∈ S) := hs.hits _ hj
  choose! ym hm em using fun i b j hj => (hw i b j hj).1
  choose! yp hp ep using fun i b j hj => (hw i b j hj).2
  refine ⟨fun i b => ⟨fun j => ((t (natLabel (i,j,b))/2:ℝ):UnitAddCircle),yp i b,ym i b⟩,
    fun _ _ _ => rfl,fun i b T hT => ?_⟩
  exact ⟨fun j hj => hp i b j (hT _ hj),fun j hj => hm i b j (hT _ hj),
    fun j hj => ep i b j (hT _ hj),fun j hj => em i b j (hT _ hj)⟩

/-- The two finite set implementations use their own filters. Their membership
predicates agree, without relying on a choice of decidability instance. -/
theorem tube_eq (Y : Points) (v b : UnitAddCircle) (w : ℝ) :
    HalfPeak.tubeLags Y v b w = RayHost.tubeLags Y v b w :=
  Finset.ext fun _ => HalfPeak.mem_tubeLags.trans RayHost.mem_tubeLags.symm

/-- Exact old-lag tube. Pushing gives the *entire* image by `k ↦ 2k`, not just a
cardinality bound. In particular the original slopes/intercepts are `2v,b` for
minus and `-2v,-b` for plus. No widening and no division in the circle. -/
theorem tube_image (s : Bool) (Y : Points) (v b w : ℝ) :
    RayHost.tubeLags (HalfPeak.push s Y) (v:UnitAddCircle) b w =
      (RayHost.tubeLags Y ((HalfPeak.sign s (2*v):ℝ):UnitAddCircle) (HalfPeak.sign s b : ℝ) w).image (2*·) := by
  have hd : ((2*v:ℝ):UnitAddCircle) = (2:ℤ) • (v:UnitAddCircle) := HalfPeak.turn_zsmul 2 v
  have he := HalfPeak.tube_push s Y (v:UnitAddCircle) (b:UnitAddCircle) w
  cases s <;> simpa only [tube_eq,HalfPeak.sign_false,HalfPeak.sign_true,AddCircle.coe_neg,hd] using he

/-- The actual affine witnesses also belong to the original host and the physical lag
box. This stronger version specifies the original lag FINSET, not just its size. -/
theorem Slot.lift_tube {s N D f τ Y} (h : Slot s N D f τ Y) (v b w : ℝ) :
    let A := RayHost.tubeLags Y ((HalfPeak.sign s (2*v):ℝ):UnitAddCircle) (HalfPeak.sign s b : ℝ) w
    let B := RayHost.tubeLags (HalfPeak.push s Y) (v:UnitAddCircle) b w
    B = A.image (2*·) ∧ A.card = B.card ∧ ∃ ω : ℤ → ℝ, ∀ k ∈ A,
      k ∈ Bias.box (2*N) ∧ (k,(ω k:UnitAddCircle)) ∈ Y ∧
      ‖((ω k - (HalfPeak.sign s (2*v)*k + HalfPeak.sign s b) : ℝ) : UnitAddCircle)‖ ≤ w ∧
      τ ≤ Bias.derivPeak N f k (2*Real.pi*ω k) := by
  classical
  dsimp only
  refine ⟨tube_image ..,?_,?_⟩
  · rw [tube_image,card_image_of_injective _ (by intro a b he; dsimp at he; omega)]
  · let A := RayHost.tubeLags Y ((HalfPeak.sign s (2*v):ℝ):UnitAddCircle) (HalfPeak.sign s b : ℝ) w
    choose! ω hm hw using fun k (hk : k ∈ A) => RayHost.mem_tubeLags_iff_near.mp hk
    refine ⟨ω,fun k hk => ⟨h.original.bounded _ (hm k hk),hm k hk,?_,h.original.freq k _ (hm k hk)⟩⟩
    simpa only [mul_comm (k:ℝ) (HalfPeak.sign s (2*v))] using (RayHost.near_iff_norm_coe _ _).mp (hw k hk)

/-- End of the adapter on a harvested tube: the standard f169 test on the original word.
This is conditional on tube richness; no such lower bound is postulated here. -/
theorem Slot.quadPeak {s N D f τ Y} (h : Slot s N D f τ Y) (hN : 0 < N)
    (hf : ∀ x ∉ Bias.box N, f x = 0) (bf : ∀ x, ‖f x‖ ≤ 1) (v b : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    ∃ c : ℝ, ((RayHost.tubeLags (HalfPeak.push s Y) (v:UnitAddCircle) b (κ/N)).card:ℝ)/N * τ^2 ≤
      12*(1+24*Real.pi*κ/τ) * (Bias.quadPeak N f (Real.pi*(HalfPeak.sign s (2*v))) (2*Real.pi*c))^2 := by
  obtain ⟨A,ω,hc,hw,hp⟩ := h.pullback v b (κ/N)
  simpa only [hc,tube_eq] using Bias.exists_quadPeak_of_tube_mod_one hN hf bf A ω
    (HalfPeak.sign s (2*v)) (HalfPeak.sign s b) hκ hτ hw hp

end
end Erdos773.MatchedHalf
