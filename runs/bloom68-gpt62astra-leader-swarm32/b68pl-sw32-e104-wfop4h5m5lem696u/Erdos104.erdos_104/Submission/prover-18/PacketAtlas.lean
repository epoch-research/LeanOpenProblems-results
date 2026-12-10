import Submission.ShellPacketLocal
import Submission.SafeSheetFamily

/-! # Assemble the ordinary sheet atlas from a common split exceptional polynomial

This package selects the nearest exceptional anchor and builds all analytic
`SideCharts` needed in the local Newton packet estimate, assigning one framed
sheet to each normalized label at each time. -/

namespace Erdos104.PacketAtlas
open ShellFaces ShellPacketLocal Polynomial Finset Filter Metric Set
open scoped Topology
noncomputable section

/-- The only needed marked point data from a sheet bank. -/
def TraceAt (S : Finset (ℂ → ℂ)) (D : Set ℂ) (α β θ w u z : ℂ) : Prop :=
  ∀ x ∈ D, α+θ*x=w → (∃ g∈S, β+θ*g x=u) ∧ ∀ g∈S, β+θ*g x=u → deriv g x=z

variable {a b : ℕ} (G : Fin a → Fin b → ℂ → ℂ)

/-- The framed cover theorem and exact traces imply a coherent finite-label
sheet fiber in the sense of `ShellPacketLocal`, without coherence in time. -/
theorem fiber_of_banks {I : Type*} [Fintype I] {P : ℂ → ℂ[X][X]}
    {f u z : I → ℂ → ℂ} {α β l : ℂ → ℂ} {m : I → ℤ} {c ξ : ℂ} {s : ℤ} {B : ℕ}
    {R : ℝ} (hR : 0<R) {K : ℕ}
    (hg : ∀ᶠ t in 𝓝[≠] (0:ℂ), ShellFaces.box (fun i j => G i j t) = P t)
    (hx : ∀ i, Tendsto (fun t : ℂ => (f i t-α t)/t^s) (𝓝[≠] 0) (𝓝 ξ))
    (hu : ∀ i, ∀ᶠ t in 𝓝[≠] (0:ℂ), u i t=l t*t*deriv (f i) t)
    (hz : ∀ i, Tendsto (z i) (𝓝[≠] 0) (𝓝 (c*m i)))
    (banks : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ S : Finset (ℂ → ℂ), S.card ≤ B ∧
      SafeSheetFamily.FramedSheets (P t) S (ball ξ R) (α t) (β t) (t^s) (t:=t) K ∧
      ∀ i, TraceAt S (ball ξ R) (α t) (β t) (t^s) (f i t) (u i t) (z i t)) :
    Nonempty (SheetFiber G f α β l m c ξ s B) := by
  classical
  let x := fun i (t : ℂ) => (f i t-α t)/t^s
  have hxm : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i, x i t ∈ ball ξ R :=
    eventually_all.mpr fun i => (hx i).eventually (ball_mem_nhds ξ hR)
  have htne : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  let Good := fun t : ℂ => ∃ H : I → ℂ → ℂ, (Finset.univ.image H).card ≤ B ∧
    ∀ i, DifferentiableOn ℂ (H i) (ball ξ R) ∧ (∀ w∈ball ξ R,
      (ShellFaces.box (fun i j => G i j t)).evalEval (α t + t^s*w) (β t + t^s*H i w) = 0 ∧
      ‖t‖^K ≤ ‖deriv (H i) w‖ ∧ ‖deriv (H i) w‖ ≤ ‖t⁻¹‖^K) ∧
      β t+t^s*H i (x i t) = l t*t*deriv (f i) t ∧ deriv (H i) (x i t) = z i t
  have hxg : ∀ᶠ t in 𝓝[≠] (0:ℂ), Good t := by
    filter_upwards [hg,banks,hxm,htne,eventually_all.mpr hu] with t hG ⟨S,hcard,hS,tr⟩ hx ht hEuler
    have he (i : I) : α t+t^s*x i t = f i t := by dsimp [x]; rw [mul_div_cancel₀ _ (zpow_ne_zero _ ht),add_sub_cancel]
    choose H hHS hv using fun i => (tr i _ (hx i) (he i)).1
    refine ⟨H,(card_le_card (t:=S) ?_).trans hcard,fun i => ⟨(hS.1 _ (hHS i)).1,?_,(hv i).trans (hEuler i),?_⟩⟩
    · exact image_subset_iff.mpr fun i _ => hHS i
    · simpa only [hG] using (hS.1 _ (hHS i)).2
    · exact (tr i _ (hx i) (he i)).2 _ (hHS i) (hv i)
  let H := fun t : ℂ => if h : Good t then Classical.choose h else (fun (_:I) (_:ℂ) => 0)
  have hlh {t} (h : Good t) : H t = Classical.choose h := dif_pos h
  refine ⟨⟨R,hR,K,by positivity,H,?_,?_,?_,?_,?_,?_⟩⟩
  · filter_upwards [hxg] with t h; rw [hlh h]; exact h.choose_spec.1
  · intro i; filter_upwards [hxg] with t h; rw [hlh h]; exact (h.choose_spec.2 i).1
  · intro i; filter_upwards [hxg] with t h w hw; rw [hlh h]
    simpa only [zpow_natCast,zpow_neg,inv_pow,norm_inv] using ((h.choose_spec.2 i).2.1 w hw).2
  · intro i; filter_upwards [hxg] with t h w hw; rw [hlh h]; exact ((h.choose_spec.2 i).2.1 w hw).1
  · intro i; filter_upwards [hxg] with t h; rw [hlh h]; exact (h.choose_spec.2 i).2.2.1
  · intro i; apply (hz i).congr'; filter_upwards [hxg] with t h; rw [hlh h]; exact (h.choose_spec.2 i).2.2.2.symm

end
end Erdos104.PacketAtlas
