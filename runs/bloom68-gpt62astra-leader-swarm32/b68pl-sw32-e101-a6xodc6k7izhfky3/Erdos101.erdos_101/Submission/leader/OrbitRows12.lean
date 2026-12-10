import Submission.Board12
import Submission.OrbitBase21

/-! The fixed-world `OrbitBase` is the same recovered diagram used for the
primary-field geometry. In particular, its increments are the measured
pointers at the reanchored state and its labels are the decoded rows. -/
namespace Erdos101.Board12
open RankRows12 ShearedWeb12 MeasureTheory Seed.Ordinal
variable {A D K : Type*} [MeasurableSpace (World A D K)]
variable {μ : Measure (World A D K)} (P₀ : Pointer (World A D K) (Fin 4) μ)
variable (ax : Fin 4→Fin 2→K) (dir : Fin 4→Bool→D) (ω : World A D K)
local notation "c" => rowCode ax (dir · true) (dir · false) ω

/-- Specialized to forward/backward coverage; other directions, if any,
need not be live. -/
theorem read_covered
    (hbit : ∀ z i b, (ω z).1.2.1=1 → ((ω z).1.2.2 (dir i b)).2.2 (P₀.read i b (P₀.shift z ω))=1) :
    Codes.Covered c := by
  intro i x hx
  have hx' : (ω x).1.2.1=1 := by simpa [Codes.hot,rowCode] using hx
  exact ⟨⟨x+P₀.read i true (P₀.shift x ω),by simpa [Codes.hit,rowCode] using hbit x i true hx'⟩,
    ⟨x+P₀.read i false (P₀.shift x ω),by simpa [Codes.hit,rowCode] using hbit x i false hx'⟩⟩

noncomputable def orbit_base
    (hhot : ∀ z,P₀.shift z ω∈P₀.hot ↔ (ω z).1.2.1=1)
    (hbit : ∀ z i b, (ω z).1.2.1=1 → ((ω z).1.2.2 (dir i b)).2.2 (P₀.read i b (P₀.shift z ω))=1)
    (legal : Codes.Legal Web.time c ShearedWeb12.P ShearedWeb12.P) (cov : Codes.Covered c) :
    OrbitBase P₀ ω {z // Codes.hot c z} (Codes.coherent_decode legal cov).Row := by
  let H := Codes.coherent_decode legal cov
  let E := {z // Codes.hot c z}
  have hot (e : E) : (ω e.val).1.2.1 = 1 := by simpa [Codes.hot,rowCode] using e.property
  have step (i : Fin 4) (e : E) := decoded_go ax (dir · true) (dir · false) ω legal cov i e
    _ _ (hbit e i true (hot e)) (hbit e i false (hot e))
  exact {
    site := Subtype.val, inj := Subtype.val_injective
    hot := fun e=> (hhot e).2 (hot e)
    covers := fun z hz => ⟨⟨z,by simpa [Codes.hot,rowCode] using (hhot z).1 hz⟩,rfl⟩
    perm := H.perm, row := H.row
    surj := fun i l=> Quotient.exists_rep l
    same := fun i e f=> (H.row_eq_iff i e f).trans (H.seen_iff_chain i e f)
    cross := H.pair_labels
    ordered := H.next_time
    next := fun i e=> (step i e).1
    prev := fun i e=> (step i e).2 }

end Erdos101.Board12
