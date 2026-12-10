import Submission.MidColor
import Submission.ChipCloud
import Submission.ChipLabels
import Submission.ChipStates
import Submission.ChipTelescope

/-! A finite orientation graph realized in strict convex position with
at least four unit neighbors at each distinct point. -/
open EuclideanGeometry Finset E97Mid ChipStates
open ChipLabels (C X H cap)
namespace Erdos97Construction
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

private abbrev left (e : E) : L := e.1
private def S₀ : Finset E := univ.filter fun e => vote e = true
private theorem degL (a : L) : (incoming left dst S₀ (.inl a)).card = 3 := by
  have hf : incoming left dst S₀ (.inl a) = univ.filter (fun e : E => e.1 = a ∧ vote e = false) := by
    ext e; cases he : vote e <;> simp [head, S₀, he, left]
  rw [hf, left_count]
private theorem degR (a : R) : (incoming left dst S₀ (.inr a)).card = 4 := by
  have hf : incoming left dst S₀ (.inr a) = univ.filter (fun e : E => dst e = a ∧ vote e = true) := by
    ext e; cases he : vote e <;> simp [head, S₀, he]
  rw [hf, right_count]

/-- The actual counterexample. Orient the middle-layer incidence graph so each
orientation has one surplus vote. A flip of any edge at the surplus vertex
moves it to the opposite layer, giving a distinct neighbor of unit distance. -/
theorem counterexample : ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
    ∀ p ∈ A, (A.filter (fun q ↦ dist p q = 1)).card ≥ 4 := by
  classical
  let o : C := .inr (Classical.choice (inferInstance : Nonempty R))
  have h4 : 4 ≤ (incoming left dst S₀ o).card := (degR _).ge
  let b := baseline left dst S₀ o
  have hb : ∀ v, 3 ≤ b v := baseline_ge_three left dst S₀ o h4 (by
    rintro (a | q); exact (degL a).ge; exact (by rw [degR]; decide))
  let : Nonempty (State left dst b) := ⟨initial left dst S₀ o (by omega)⟩
  let : Fintype (State left dst b) := Fintype.ofFinite _
  let τ (e : E) := (10 : ℝ)^(idx e).val
  have hτ (e : E) : X (.inl (left e)) - X (.inr (dst e)) = τ e :=
    ChipLabels.edgeX (idx_mem e) (dst_val e)
  apply E97Cloud.make (ι := State left dst b) (E := E)
    State.votes (fun p => cap p.active) (fun p => H p.active) (fun p => X p.active)
    (fun e => H (.inl (left e))) (fun e => H (.inr (dst e))) τ
  · exact fun e => ChipLabels.edgeSq (idx_mem e) (dst_val e)
  · intro e; dsimp [τ]; positivity
  · intro p q
    simpa only [hτ] using ChipTelescope.diff (fun e => Sum.inl (left e))
      (fun e => Sum.inr (dst e)) b X p.votes q.votes p.active q.active p.property q.property
  · exact fun p q => ChipLabels.margin p.active q.active
  · intro p
    obtain ⟨W,hc,hinj,step⟩ := witnesses left dst b ends_inj hb p
    refine ⟨W,hc,?_,?_⟩
    · intro i hi j hj hh
      exact hinj hi hj (ChipLabels.H_injective hh)
    · intro q hq
      obtain ⟨e,he,ht⟩ := step q hq
      rcases he with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · rw [hi,hj]
        exact ⟨by simp [cap], e, Or.inl ⟨rfl,rfl⟩, ht⟩
      · rw [hi,hj]
        exact ⟨by simp [cap], e, Or.inr ⟨rfl,rfl⟩, ht⟩
end
end Erdos97Construction
