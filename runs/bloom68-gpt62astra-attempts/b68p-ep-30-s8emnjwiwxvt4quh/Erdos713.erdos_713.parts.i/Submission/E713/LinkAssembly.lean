import Submission.E713.LinkRows
import Submission.E713.LinkRectangle
import Submission.E713.LinkSchedule

/-! # Assembly from a dispersed bottom relation and a top supply

A single starting scale suffices for all finite hosts and both supplied
relations. Neither a prior choice of right certificates nor a bound on the
size of their shields is required.
-/
namespace E713.Pack
open SimpleGraph Link

/-- Loaded bottom pins joined to a conditionally loaded supply of top pins
force an actual copy of the saturated-witness gadget in the host. -/
theorem linkAssembly (K : ℕ) : ∃ R0 : ℕ, ∀ R ≥ R0, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Window G R K → ∀ (E : Bottom G) (T : TopSupply G),
      E.Loaded G R K → T.Loaded G E R K → H ⊑ G := by
  let D := 2*K^6 + 1
  refine ⟨1 + 20052*K^7 + rectangleScale D, ?_⟩
  intro R hR V _ G win E T bottom top
  have mass := links_dense win bottom top (by omega) (by omega)
  have dense : R^4 ≤ D*(links G).card := mass.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨pivot,all⟩ := pivot_rectangle (by omega : rectangleScale D ≤ R) (Nat.succ_pos _) win.card_le dense
  exact copy_of_rectangle pivot all

end E713.Pack
