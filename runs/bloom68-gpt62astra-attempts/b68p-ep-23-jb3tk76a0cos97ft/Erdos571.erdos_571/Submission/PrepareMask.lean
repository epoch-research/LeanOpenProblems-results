import Submission.Erdos571SatelliteMask

/-! # Keeping a dense list of ordered witness edges -/

namespace E571.Prepare
open Finset

/-- `T` consists of the bad sources, with neighbour sets `Y` and forbidden
lists `X`. First discard the individually forbidden destinations, then mask
at both ends and avoid the forbidden list of each surviving source. -/
theorem mask_rows {n d L budget loss : ℕ} (T : Finset (Fin n))
    (Y X : Fin n → Finset (Fin n)) (hbad : n ≤ loss*T.card)
    (hroom : 2*(L*budget) ≤ d)
    (hY : ∀ v ∈ T, d ≤ L*(Y v).card) (hb : ∀ v ∈ T, (X v).card ≤ budget)
    (hs : ∀ v ∈ T, v ∉ X v) :
    ∃ S : Finset (Fin n), ∃ D : Finset (Fin n × Fin n),
      n*d ≤ (loss*(2*L)*2^(budget+2))*D.card ∧
      ∀ e ∈ D, e.1 ∈ T ∧ e.2 ∈ Y e.1 ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ Disjoint S (X e.1) := by
  classical
  let row v := Y v \ X v
  let E := T.biUnion (fun v => {v} ×ˢ row v)
  have memE (e : Fin n × Fin n) : e ∈ E ↔ e.1 ∈ T ∧ e.2 ∈ row e.1 := by
    rcases e with ⟨v,z⟩; simp [E]
  have sizeE : #E = ∑ v ∈ T, #(row v) := by
    unfold E
    rw [card_biUnion]; · simp
    intro x _ y _ hxy
    exact disjoint_product.mpr (Or.inl (by simpa using hxy))
  have hrow (v : Fin n) (hv : v ∈ T) : d ≤ (2*L)*#(row v) := by
    have h := le_card_sdiff (X v) (Y v)
    have hle : #(Y v) ≤ #(row v) + budget := by dsimp only [row]; have := hb v hv; omega
    have hh := (hY v hv).trans (Nat.mul_le_mul_left L hle)
    rw [mul_add] at hh; rw [mul_assoc]; omega
  have hsum : #T * d ≤ (2*L)*#E := by
    rw [sizeE,mul_sum]; simpa using (sum_le_sum hrow)
  -- Values of a witness family off `T` need not satisfy any bounds.
  let forbidden (v : Fin n) := if v ∈ T then X v else ∅
  obtain ⟨S,D,hDE,hcount,hmask⟩ := Erdos571Satellite.witness_mask E forbidden budget (by
    intro e he; obtain ⟨hv,hw⟩ := (memE e).mp he
    simpa only [forbidden, if_pos hv] using And.intro (hs _ hv) (mem_sdiff.mp hw).2) (by
    intro v; by_cases hv : v ∈ T <;> simp [forbidden, hv, hb])
  refine ⟨S,D,?_,?_⟩
  · calc
      n*d ≤ (loss*#T)*d := Nat.mul_le_mul_right d hbad
      _ = loss*(#T*d) := mul_assoc ..
      _ ≤ loss*((2*L)*#E) := Nat.mul_le_mul_left _ hsum
      _ ≤ loss*((2*L)*(2^(budget+2)*#D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
      _ = _ := by ring
  · intro e he
    obtain ⟨hv,hw⟩ := (memE e).mp (hDE he)
    refine ⟨hv,(mem_sdiff.mp hw).1,?_⟩
    simpa only [forbidden, if_pos hv] using hmask e he

end E571.Prepare
