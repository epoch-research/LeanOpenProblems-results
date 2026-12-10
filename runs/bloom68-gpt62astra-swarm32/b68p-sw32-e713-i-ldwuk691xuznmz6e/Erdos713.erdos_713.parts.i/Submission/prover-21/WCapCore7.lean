import Submission.BundleCap
import Submission.ParcelLift9
import Submission.WPeak

/-! # The codegree cap for the compiled forbidden graph: assembly -/

open Filter Finset SimpleGraph
open scoped Classical

namespace Erdos713.WCap7

abbrev labels (m : ℕ) := Fintype.card (PortGraph.Vert (WPattern.Point m) (WPattern.Line m) m)

abbrev DegBound {n : ℕ} (K : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a, (G.degree a : ℝ) ≤ K * Real.sqrt n

abbrev CoarseRule {m : ℕ} (hm : 3 ≤ m) (K : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (WPeak.F m hm).Free G → DegBound K G →
      (QuotTail.tailMass G.Adj (labels m) : ℝ) ≤ δ * (n:ℝ)^2

abbrev ResidualRule {m : ℕ} (hm : 3 ≤ m) (K : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (WPeak.F m hm).Free G → DegBound K G →
      ∃ T : Fin n → Finset (Fin n), (∀ a, a ∈ T a) ∧ (∀ a z, z ∈ T a → a ∈ T z) ∧
        (∀ a, #(T a) ≤ b) ∧ (#(BundleCap.residualWedges G T 4) : ℝ) ≤ δ * (n:ℝ)^2

abbrev RoughRule (m h : ℕ) (K : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ᶠ n : ℕ in atTop, ∀ Z : Fin n → Fin n → Prop,
      δ * n * Real.sqrt n ≤ (QuotTail.edgeMass Z univ univ : ℝ) →
      (∀ v, (#(univ.filter (Z v)) : ℝ) ≤ K * Real.sqrt n) →
      (∀ v, (#(univ.filter (fun x ↦ Z x v)) : ℝ) ≤ K * Real.sqrt n) →
      (QuotTail.tailMass Z h : ℝ) ≤ ρ * (n:ℝ)^2 →
      (QuotTail.tailMass (Function.swap Z) h : ℝ) ≤ ρ * (n:ℝ)^2 →
      Nonempty (WClosed.Pack (@WPattern.Inc m) Z)

/-- A positive codegree tail would give dense, disjoint `4m`-parcels. Their open/closed
    two-swap packing lifts to the forbidden port graph, since a `4m`-parcel has room
    for two separate `2m`-bands even on a closed terminal. -/
theorem of_rules {m : ℕ} (hm : 3 ≤ m) {K : ℝ} (hK : 0 < K)
    (coarse : CoarseRule hm K) (res : ResidualRule hm K) (rough : RoughRule m (labels m) K)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (WPeak.F m hm).Free G → DegBound K G → (QuotTail.tailMass G.Adj (4*m+4) : ℝ) ≤ ε * (n:ℝ)^2 := by
  let A (n : ℕ) (G : SimpleGraph (Fin n)) := (WPeak.F m hm).Free G ∧ DegBound K G
  let Pack (n : ℕ) (Z : Fin n → Fin n → Prop) := Nonempty (WClosed.Pack (@WPattern.Inc m) Z)
  have deg : ∀ᶠ n : ℕ in atTop, ∀ G, A n G → ∀ a, (G.degree a : ℝ) ≤ K * Real.sqrt n :=
    Eventually.of_forall fun _ _ h ↦ h.2
  have coarse' (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ G, A n G →
      (QuotTail.tailMass G.Adj (labels m) : ℝ) ≤ δ * (n:ℝ)^2 :=
    (coarse δ hδ).mono fun _ h G hG ↦ h G hG.1 hG.2
  have noPack : ∀ n G, A n G → ∀ (T : Fin n → Finset (Fin n)) (P : Bundles.Packing T (4*m)) R D,
      BundleCap.Clean G P (labels m) R D → ¬Pack n (fun i x ↦ (i,x) ∈ D) := by
    rintro n G hG T P R D hD ⟨E⟩
    exact hG.1 <| ParcelLift.from_clean G P R D hm (by omega) hD E
  have clean := BundleCap.clean_sparse_of_rough A Pack deg coarse' rough noPack
  have res' (δ : ℝ) (hδ : 0 < δ) : ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G, A n G →
      ∃ T : Fin n → Finset (Fin n), (∀ a, a ∈ T a) ∧ (∀ a z, z ∈ T a → a ∈ T z) ∧
        (∀ a, #(T a) ≤ b) ∧ (#(BundleCap.residualWedges G T 4) : ℝ) ≤ δ * (n:ℝ)^2 := by
    obtain ⟨b,hb⟩ := res δ hδ
    exact ⟨b, hb.mono fun _ h G hG ↦ h G hG.1 hG.2⟩
  exact (BundleCap.eventual_tail_cap A (by omega) hK.le deg res' clean ε he).mono
    fun _ h G hf hd ↦ h G ⟨hf,hd⟩

end Erdos713.WCap7
