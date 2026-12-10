import Submission.Heavy.PHWeights

namespace PP.PH
open Finset
noncomputable section
open Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- A stationary version of the neighbourhood refinements: every contributing
    centre in A has large U-degree, while every endpoint has large capped row sum. -/
structure Core (H D B N : ℕ) where
  z : V
  U : Finset V
  A : Finset V
  start : ∀ x ∈ U, G.Adj x z
  size : U.card ≤ D
  alive : U.Nonempty
  rows : ∀ x ∈ U, B*D ≤ 2*H * row G B U A x
  centers : ∀ c ∈ A, 0 < degIn G U c → N ≤ degIn G U c

private lemma optimal (W : Finset V) (gain cost : Finset V → Finset V → ℕ) :
    ∃ U ⊆ W, ∃ A : Finset V, ∀ Z ⊆ W, ∀ C : Finset V,
      gain Z C + cost U A ≤ gain U A + cost Z C := by
  let score (q : Finset V × Finset V) : ℤ := (gain q.1 q.2 : ℤ) - cost q.1 q.2
  let S := W.powerset ×ˢ (univ : Finset (Finset V))
  have h (Z C : Finset V) (hz : Z ⊆ W) : (Z,C) ∈ S := mem_product.mpr ⟨mem_powerset.mpr hz,mem_univ _⟩
  obtain ⟨⟨U,A⟩,hUA,hm⟩ := exists_max_image S score ⟨(W,∅),h _ _ Subset.rfl⟩
  refine ⟨U,mem_powerset.mp (mem_product.mp hUA).1,A,fun Z hz C => ?_⟩
  have := hm _ (h Z C hz); dsimp [score] at this; omega

/-- Maximize capped incidences less two deletion charges.  The endpoint charge
    peels low weighted rows.  Removing a centre of degree j loses at most j²
    incidences but saves N*j; hence no positive degree below N can remain. -/
theorem coreOf {H D B N : ℕ} (hH : 0 < H) (hb : H*N ≤ B) (hd : ∀ v, G.degree v ≤ D)
    (z : V) (hdens : 2*B*D^2 < H * mass G B (G.neighborFinset z) univ) :
    Nonempty (Core G H D B N) := by
  let W := G.neighborFinset z
  have hw : W.card ≤ D := by simpa [W] using hd z
  let cost (U A : Finset V) := B*D*U.card + H*N*incid G U A
  obtain ⟨U,hU,A,hm⟩ := optimal W (fun Z C => H*mass G B Z C) cost
  have hinit : cost W univ ≤ 2*B*D^2 := by
    have h1 := Nat.mul_le_mul_left (B*D) hw
    have h2 := calc incid G W univ ≤ W.card*D := incid_le G hd ..
                    _ ≤ D^2 := by simpa [pow_two] using Nat.mul_le_mul_right D hw
    have h3 := Nat.mul_le_mul hb h2
    dsimp [cost]; nlinarith only [h1,h3]
  have alive : U.Nonempty := by
    by_contra! hn
    have hi := hm W Subset.rfl univ
    simp [hn,mass] at hi
    change 2*B*D^2 < H * mass G B W univ at hdens
    unfold mass at hdens
    omega
  refine ⟨⟨z,U,A,fun x hx => (G.mem_neighborFinset z x).mp (hU hx) |>.symm,(card_le_card hU).trans hw,alive,?_,?_⟩⟩
  · intro x hx
    have ho := hm (U.erase x) ((erase_subset ..).trans hU) A
    dsimp [cost] at ho
    have he : (U.erase x).card+1 = U.card := card_erase_add_one hx
    rw [← he] at ho
    have hm' := Nat.mul_le_mul_left H (mass_drop_vertex G B U A hx)
    have hi := Nat.mul_le_mul_left (H*N) (incid_mono G (erase_subset x U) A)
    nlinarith only [ho,hm',hi]
  · intro c hc hcpos
    have ho := hm U hU (A.erase c)
    dsimp [cost] at ho
    have he : incid G U (A.erase c) + degIn G U c = incid G U A := sum_erase_add A _ hc
    rw [← he] at ho
    have hm' := Nat.mul_le_mul_left H (mass_drop_center G B U A hc)
    have hn : H*(N*degIn G U c) ≤ H*(degIn G U c * degIn G U c) := by nlinarith only [ho,hm']
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left hn hH) hcpos

end
end PP.PH
