import Submission.E713.TransportSupply

/-! # Transport through one layer

Transport a loaded relation of certified bottom pins through pairs of host
spokes. The new relation retains order `R⁶` joined incidences and supports
private `PlusAt` certificates after any small erasure off its shields.
-/
namespace E713.Pack
open SimpleGraph Transport

/-- A single uniform choice of output load and starting scale works for all
finite hosts in the window and all admissible bottom relations on them. -/
theorem transport (K : ℕ) : ∃ L R0 : ℕ, ∀ R ≥ R0, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Window G R K → H.Free G → ∀ E : Bottom G, E.Loaded G R K →
      ∃ T : TopSupply G, T.Loaded G E R L := by
  let b := 2*cubeDen K
  let A := 2*b
  let L := A*K^4 + (60000*A*K^6 + 1)
  obtain ⟨R₁,hm⟩ := good_mass K
  refine ⟨L,R₁+1,?_⟩
  intro R hR V _ G win hf E load
  have pos : 0 < R := by omega
  have mass := hm R (by omega) V G win hf E load
  let T := supply G E R A pos
  have hj : A*K^4 ≤ L := Nat.le_add_right ..
  have hc : 60000*A*K^6+1 ≤ L := Nat.le_add_left ..
  refine ⟨T,?_,?_,?_⟩
  · exact (kept_joined win pos mass).trans (Nat.mul_le_mul_right _ hj)
  · intro d z hz
    exact (shield_load win load pos A false d z hz).trans (Nat.mul_le_mul_right _ hc)
  · intro d z hz
    exact (shield_load win load pos A true d z hz).trans (Nat.mul_le_mul_right _ hc)

end E713.Pack
