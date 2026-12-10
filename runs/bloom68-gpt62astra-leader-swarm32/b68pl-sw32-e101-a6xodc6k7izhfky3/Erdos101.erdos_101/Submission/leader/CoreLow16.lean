import Submission.RRRedraw13
import Submission.CoreQuads16


namespace Erdos101.FourLift.Web.Core
open Finset Arrows9 FFEnd9 TauCeti
open scoped Classical
variable {F k κ ρ V : Type*} [Field F] [Field k] [Algebra k F] [Algebra k ℂ]
  [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ] [AddCommGroup V] [Module F V]
  {W : Web F κ ρ} {t : ℕ} (C : W.Core t)

def chartRate (K : ℕ) := 11520*4^(1920*K^4)


theorem low (hF : IsFunctionField k F) (exactC : IsIntegrallyClosedIn k F) (O : Place k F)
    {p : κ → V} (geom : Actual (W:=W) p) {δ : ℝ} (hδ : 0 < δ) (K : ℕ) (hK : 0 < K) (ht : 2 ≤ t)
    (hn : Fintype.card κ ≤ K*t) (prior : C.loss ≤ tolerance δ)
    (stable : ∀ P : Finset ρ, (P.card : ℝ) ≤ δ*(t : ℝ)^2 → ∃ B : C.Cut K P, B.Rigid)
    (u : C.V → Fˣ) (s : ℕ) (P : Finset C.E) (small : lossRate K δ*P.card ≤ FFEnd9.cap C.V)
    (good : (C.quads geom).Good hF u s P) :
    ∃ U : C.H.Space ≃ₗ[F] (Fin C.dim → F), ∀ a, ∃ v : Fˣ, ∀ i,
      RRBlocks16.height hF ((v : F) * U (C.H.site a) i) ≤ chartRate K*(s+(genus k F+O.degree)) := by
  have hs : lossRate K δ*(P.map ⟨Subtype.val,Subtype.val_injective⟩).card ≤ C.V.card^2 := by
    simpa only [card_map,FFEnd9.cap,Fintype.card_coe] using small
  obtain ⟨U,hU⟩ := C.stable_rr_redraw hF exactC O geom hδ K hK ht hn prior stable u s _ hs
    (C.gains_of_quads hF geom u s P good)
  refine ⟨U,?_⟩
  intro a
  obtain ⟨v,hv⟩ := hU a
  exact ⟨v, fun i => by simpa only [map_smul,Pi.smul_apply,smul_eq_mul,
    chartRate,Nat.add_assoc] using hv i⟩


theorem min_redraw [Nonempty (Fin C.dim)] [Nonempty C.V]
    (hF : IsFunctionField k F) (exactC : IsIntegrallyClosedIn k F) (O : Place k F)
    {p : κ → V} (geom : Actual (W:=W) p) {δ : ℝ} (hδ : 0 < δ) (K : ℕ) (hK : 0 < K) (ht : 2 ≤ t)
    (hn : Fintype.card κ ≤ K*t) (prior : C.loss ≤ tolerance δ)
    (stable : ∀ P : Finset ρ, (P.card : ℝ) ≤ δ*(t : ℝ)^2 → ∃ B : C.Cut K P, B.Rigid)
    (U₀ U : C.H.Space ≃ₗ[F] (Fin C.dim → F)) :
    Redraw hF ((C.quads geom).arrows U) (Minimum9.minHeight hF C.H.site U₀)
      (C.dim*chartRate K) (genus k F+O.degree) (lossRate K δ) :=
  (C.quads geom).redraw hF U₀ U (chartRate K) (genus k F+O.degree) (lossRate K δ)
    (C.low hF exactC O geom hδ K hK ht hn prior stable)

end Erdos101.FourLift.Web.Core
