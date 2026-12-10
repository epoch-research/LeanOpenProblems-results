import FormalConjecturesUtil

/-! Catalog of full radix labels and a finite interval-AP parameter space. -/
namespace Erdos138.LF

open Finset

/-- The contribution at one digit: affine offset and slope in `ZMod M`,
and the current and next floor words. Both words are integer-valued. -/
noncomputable def radixCoordWords (k M b : ℕ) [NeZero M]
    (P : Finset (Fin k → ℤ)) : Finset (Fin k → ZMod M) := by
  classical
  exact ((univ : Finset (ZMod M × ZMod M)) ×ˢ (P ×ˢ P)).image
    (fun v t => v.1.1 + (t.val : ZMod M) * v.1.2 + (v.2.1 t : ZMod M) -
      (b : ZMod M) * (v.2.2 t : ZMod M))

theorem card_radixCoordWords (k M b : ℕ) [NeZero M] (P : Finset (Fin k → ℤ)) :
    (radixCoordWords k M b P).card ≤ M^2 * P.card^2 := by
  classical
  apply le_trans card_image_le
  simp [sq]

theorem mem_radixCoordWords {k M b : ℕ} [NeZero M] (P : Finset (Fin k → ℤ))
    (A B : ZMod M) {C D : Fin k → ℤ} (hC : C ∈ P) (hD : D ∈ P) :
    (fun t : Fin k => A + (t.val : ZMod M) * B + (C t : ZMod M) -
      (b : ZMod M) * (D t : ZMod M)) ∈ radixCoordWords k M b P := by
  classical
  exact mem_image.mpr ⟨((A,B),(C,D)), mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨hC,hD⟩⟩, rfl⟩

/-- All possible full sequences, obtained by independent overcounts at each digit. -/
noncomputable def radixWordCatalog (k h M b : ℕ) [NeZero M]
    (P : Finset (Fin k → ℤ)) : Finset (Fin k → Fin h → ZMod M) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin h => radixCoordWords k M b P)).image
    (fun z t i => z i t)

theorem card_radixWordCatalog (k h M b : ℕ) [NeZero M] (P : Finset (Fin k → ℤ)) :
    (radixWordCatalog k h M b P).card ≤ (M^2 * P.card^2)^h := by
  classical
  apply le_trans card_image_le
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left (card_radixCoordWords k M b P) h

theorem mem_radixWordCatalog {k h M b : ℕ} [NeZero M] (P : Finset (Fin k → ℤ))
    (z : Fin k → Fin h → ZMod M) (A B : Fin h → ZMod M) (C : ℕ → Fin k → ℤ)
    (hC : ∀ i ≤ h, C i ∈ P)
    (hz : ∀ t i, z t i = A i + (t.val : ZMod M) * B i + (C i t : ZMod M) -
      (b : ZMod M) * (C (i.val+1) t : ZMod M)) : z ∈ radixWordCatalog k h M b P := by
  classical
  refine mem_image.mpr ⟨(fun i t => z t i), ?_, rfl⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  simpa only [hz] using mem_radixCoordWords (b:=b) P (A i) (B i) (hC _ i.isLt.le) (hC _ i.isLt)

/-- Parameter set for the ordinary positive-stride length-`k` APs in `[0,N)`. -/
noncomputable def ordinaryAPs (k N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range N) ×ˢ (range N)).filter (fun x => 0 < x.2 ∧ ∀ t : Fin k, x.1+t.val*x.2 < N)

theorem card_ordinaryAPs (k N : ℕ) : (ordinaryAPs k N).card ≤ N^2 := by
  classical
  apply le_trans (card_filter_le ..)
  simp [sq]

theorem mem_ordinaryAPs {k N a d : ℕ} (hk : 2 ≤ k) :
    (a,d) ∈ ordinaryAPs k N ↔ (0 < d ∧ ∀ t : Fin k, a+t.val*d < N) := by
  classical
  simp only [ordinaryAPs, mem_filter, mem_product, mem_range]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have h0 := h.2 ⟨0, by omega⟩; have h1 := h.2 ⟨1, by omega⟩
  simp at h0 h1
  omega

end Erdos138.LF
