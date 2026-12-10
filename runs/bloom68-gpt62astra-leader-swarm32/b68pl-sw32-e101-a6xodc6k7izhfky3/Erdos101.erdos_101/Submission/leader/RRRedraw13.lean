import Submission.SmallChart13
import Submission.RRCover16

namespace Erdos101.FourLift.Web.Core
open TauCeti
variable {F k₀ κ ρ V : Type*} [Field F] [Field k₀] [Algebra k₀ F] [Algebra k₀ ℂ]
  [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ] [AddCommGroup V] [Module F V]
  {W:Web F κ ρ} {k:ℕ} (C:W.Core k)


theorem stable_rr_redraw (hF:IsFunctionField k₀ F) (exactConst:IsIntegrallyClosedIn k₀ F) (O:Place k₀ F)
    {p:κ→V} (geom:Actual (W:=W) p) {δ:ℝ} (hδ:0<δ) (K:ℕ) (hK:0<K) (hk:2≤k)
    (hn:Fintype.card κ ≤ K*k) (prior:C.loss≤tolerance δ)
    (stable:∀ P:Finset ρ, (P.card:ℝ) ≤ δ*(k:ℝ)^2 → ∃ B:C.Cut K P, B.Rigid)
    (sc:C.V→Fˣ) (s:ℕ) (P:Finset ρ) (small:lossRate K δ * P.card ≤ C.V.card^2)
    (good:C.Gains P sc (RRBlocks16.height hF) s) :
    ∃ A:C.H.Space≃ₗ[F](Fin C.dim→F), ∀ x:C.V, ∃ u:Fˣ, ∀ i,
      RRBlocks16.height hF (A ((u:F) • C.H.site x) i) ≤
        (11520*4^(1920*K^4))*(s+genus k₀ F+O.degree) := by
  have hr : KernelRedraw.HeightRules (fun a => (RRBlocks16.height hF a:ℝ)) := by
    constructor
    · intro a b
      have hh : RRBlocks16.height hF (a-b) ≤ RRBlocks16.height hF a + RRBlocks16.height hF b :=
        by simpa [sub_eq_add_neg] using RRBlocks16.height_add hF a (-b)
      exact_mod_cast hh
    · intro a b; exact_mod_cast RRBlocks16.height_mul hF a b
    · intro a; simp
  exact C.stable_redraw geom hδ K hk hn prior stable (RRBlocks16.height hF) hr
    (RRBlocks16.height_zero hF) (RRBlocks16.height_one hF) _ _
    (fun G q L => RRCover16.height_cover G q hF exactConst O K L hK) sc s P small good

end Erdos101.FourLift.Web.Core



