import Submission.GaugeSnapshot
import Submission.HeightCut

/-! # Ordinary finite interface for the all-pairs high-gain obstruction -/
namespace Erdos104
universe u v w

def TriLaw (d K R m N : ℕ) : Prop :=
  ∀ {F : Type u} {I : Type v} {E : Type w} [Field F] [CharZero F] [Fintype I] [Fintype E]
    (D : GaugeLayer.Diagram F I E) (J : Finset E) (γ : I → Fˣ) (h : F → ℤ) (H : ℤ),
    HeightCut.Rules h → D.PairCap K → D.Snapshot → Fintype.card I^2 ≤ d*J.card →
    (∀ e∈J, ∃ a b : Fin 3, a≠b ∧ H < (R:ℤ)*h (D.chord (D.site e a) (D.site e b))) →
    (∀ e∈J, ∀ a b : Fin 3, a≠b → (m:ℤ)*h ((D.u e a / D.u e b) /
      ((γ (D.site e a) : F)/(γ (D.site e b) : F))) ≤ H) → Fintype.card I < N

end Erdos104
