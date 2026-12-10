import Submission.Basic

/-! Turning an even finite-index lattice with faithful short charge into the fixed block interface. -/

open scoped BigOperators

namespace Erdos1Disproof.Local

/-- A coordinate equivalence, as an additive equivalence of integer coordinate spaces. -/
def coordEquiv {I : Type*} {d : ℕ} (e : I ≃ Fin d) :
    (Fin d → ℤ) ≃+ (I → ℤ) where
  toFun z i := z (e i)
  invFun z j := z (e.symm j)
  left_inv z := by funext j; simp
  right_inv z := by funext i; simp
  map_add' x y := rfl

/-- Integral half-charge on the whole lattice. -/
def halfCharge {I : Type*} [Fintype I] (P : AddSubgroup (I → ℤ))
    (heven : ∀ z ∈ P, (2 : ℤ) ∣ ∑ i, z i) : P →+ ℤ where
  toFun z := (∑ i, (z : I → ℤ) i) / 2
  map_zero' := by simp
  map_add' x y := by
    change (∑ i, ((x : I → ℤ) i + (y : I → ℤ) i)) / 2 = _
    rw [Finset.sum_add_distrib, Int.add_ediv_of_dvd_left (heven x x.property)]

theorem halfCharge_eq {I : Type*} [Fintype I] (P : AddSubgroup (I → ℤ))
    (heven : ∀ z ∈ P, (2 : ℤ) ∣ ∑ i, z i) (z : P) :
    (∑ i, (z : I → ℤ) i) = 2 * halfCharge P heven z := by
  exact (Int.ediv_mul_cancel (heven z z.property)).symm.trans (mul_comm _ _)

/-- A general interface adapter; all substantive properties concern the entire lattice. -/
noncomputable def blockOfData {I : Type*} [Fintype I] {d : ℕ} (e : I ≃ Fin d)
    (P : AddSubgroup (I → ℤ)) (hfinite : P.FiniteIndex)
    (heven : ∀ z ∈ P, (2 : ℤ) ∣ ∑ i, z i)
    (hshort : ∀ z ∈ P, Ternary z →
      |∑ i, z i| ≤ 2 ∧ ((∑ i, z i) = 0 → z = 0))
    (w : I → ℤ) (hw : w ∈ P) (hwcharge : (∑ i, w i) = 2) : ParityBlock d := by
  let E := coordEquiv e
  let L := P.comap E.toAddMonoidHom
  have hsum (z : Fin d → ℤ) : (∑ i, E z i) = ∑ j, z j := e.sum_comp z
  have heven' (z) (hz : z ∈ L) : (2 : ℤ) ∣ ∑ j, z j := by
    rw [← hsum]
    exact heven (E z) hz
  let h := halfCharge L heven'
  have hcharge (z : L) : (∑ j, (z : Fin d → ℤ) j) = 2 * h z :=
    halfCharge_eq L heven' z
  have hfin : L.FiniteIndex := by
    refine ⟨?_⟩
    rw [AddSubgroup.index_comap_of_surjective P E.surjective]
    exact hfinite.index_ne_zero
  have hsurj : Function.Surjective h := by
    let w' : L := ⟨E.symm w, by change E (E.symm w) ∈ P; simpa using hw⟩
    have hw' : h w' = 1 := by
      have hh := hcharge w'
      have hh' : (∑ j, (w' : Fin d → ℤ) j) = 2 := by
        rw [← hsum]
        change (∑ i, E (E.symm w) i) = 2
        simpa using hwcharge
      omega
    intro y
    refine ⟨y • w', ?_⟩
    simp [map_zsmul, hw']
  refine ⟨L, hfin, h, hsurj, hcharge, ?_⟩
  intro z hz
  have ht : Ternary (E (z : Fin d → ℤ)) := fun i => hz (e i)
  have hs := hshort (E (z : Fin d → ℤ)) z.property ht
  rw [hsum] at hs
  constructor
  · have hb := abs_le.mp hs.1
    have hh := hcharge z
    rw [abs_le]
    omega
  · intro hh
    have hzsum : (∑ j, (z : Fin d → ℤ) j) = 0 := by rw [hcharge, hh]; ring
    have hEz := hs.2 hzsum
    exact E.injective (hEz.trans E.map_zero.symm)

theorem blockOfData_index {I : Type*} [Fintype I] {d : ℕ} (e : I ≃ Fin d)
    (P : AddSubgroup (I → ℤ)) (hfinite : P.FiniteIndex)
    (heven : ∀ z ∈ P, (2 : ℤ) ∣ ∑ i, z i)
    (hshort : ∀ z ∈ P, Ternary z →
      |∑ i, z i| ≤ 2 ∧ ((∑ i, z i) = 0 → z = 0))
    (w : I → ℤ) (hw : w ∈ P) (hwcharge : (∑ i, w i) = 2) :
    (blockOfData e P hfinite heven hshort w hw hwcharge).lattice.index = P.index := by
  exact P.index_comap_of_surjective (coordEquiv e).surjective

end Erdos1Disproof.Local
