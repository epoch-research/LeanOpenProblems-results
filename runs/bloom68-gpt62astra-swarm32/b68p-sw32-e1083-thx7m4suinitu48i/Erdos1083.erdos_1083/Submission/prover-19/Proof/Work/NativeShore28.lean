import Submission.Proof.Work.NativeTransport28
import Submission.Proof.Work.SplitEndpoint32

/-! # The native transport for the actual split endpoint chart





-/

noncomputable section
namespace Erdos1083.NativeShore28

open Set Submodule Module MvPolynomial PolarClaims5 SplitShore32 SplitEndpoint32 NativeTransport28

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {d t N : ℕ} {B : LinearMap.BilinForm ℝ E} {X Opp : Finset (Space E)}
  (L : E ≃ₗ[ℝ] (Fin N → ℝ)) (s : Shore B X Opp t) (hd : finrank ℝ E = 2*d+2)

@[simp] theorem F_point (b : X) : (chart s hd).F (point s hd b.val) = s.x b := by
  rw [point_val, F_coord]





















































theorem null_on_root {Y : Set (Pt (width d t))} (hY : Y ⊆ root s hd 0) :
    ∀ z ∈ Y, B ((chart s hd).F z) ((chart s hd).F z) = 0 := fun z hz ↦
  (mem_root s hd z).mp (hY hz) rfl








theorem line_endpoint_of_span (hs : B.IsSymm) {Y : Set (Pt (width d t))} (hY : Y ⊆ root s hd 0)
    (b : X) (hb : ℝ ∙ s.x b = b.val) (hp : point s hd b.val ∈ Y) :
    b.val ≤ B.orthogonal (sourceK B (chart s hd) Y) ∧ QuadricCore.TotallyNull B b.val := by
  have hx : s.x b ∈ (chart s hd).F '' Y := ⟨point s hd b.val, hp, F_point s hd b⟩
  exact ⟨line_le_orthogonal_sourceK B (chart s hd) hs hb hx,
    line_null_of_rep B hb (by simpa only [F_point] using null_on_root s hd hY _ hp)⟩










omit [FiniteDimensional ℝ E] in


theorem bare_span_rep (blue : Shore B X Opp 0) (b : X) : ℝ ∙ blue.x b = b.val := by
  have hk : blue.g.ker = ⊤ := top_unique (fun _ _ ↦ Subsingleton.elim _ _)
  simpa only [hk, inf_top_eq] using blue.span_x b









theorem bare_line_endpoint (blue : Shore B X Opp 0) (hd : finrank ℝ E = 2*d+2) (hs : B.IsSymm)
    {Y : Set (Pt (width d 0))} (hY : Y ⊆ root blue hd 0) (b : X) (hp : point blue hd b.val ∈ Y) :
    b.val ≤ B.orthogonal (sourceK B (chart blue hd) Y) ∧ QuadricCore.TotallyNull B b.val :=
  line_endpoint_of_span blue hd hs hY b (bare_span_rep blue b) hp


theorem span_bounds_of_root {e : ℕ} (ha : 2 ≤ d-e) (hs : B.IsSymm) (hn : B.Nondegenerate)
    {Y : Set (Pt (width d t))} (hY : Y ⊆ root s hd 0)
    (hh : (d-e)+d-1 ≤ RealRank.dim (nativeImage L (chart s hd) Y)) :
    B.restrict (span ℝ ((chart s hd).F '' Y)) ≠ 0 ∧
      RealRank.dim (nativeImage L (chart s hd) Y) + 2 ≤ finrank ℝ (span ℝ ((chart s hd).F '' Y)) ∧
      finrank ℝ (sourceK B (chart s hd) Y) ≤ e+1 :=
  native_span_bounds L B (chart s hd) hd ha hs hn Y (null_on_root s hd hY) hh

end Erdos1083.NativeShore28
