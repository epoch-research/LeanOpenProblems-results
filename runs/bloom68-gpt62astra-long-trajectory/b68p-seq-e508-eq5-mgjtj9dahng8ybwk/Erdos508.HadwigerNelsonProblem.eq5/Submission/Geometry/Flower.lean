import Submission.Geometry.Targets
import Submission.Geometry.FlowerPairs
import Submission.Geometry.FlowerSync
import Submission.Geometry.FlowerBar

/-! # One step of the switch flower

A switched triple gives six new switched triples with the prescribed Moser
turn. The argument uses incidence in the closures, not a coloring or density
on any of the seven circles.
-/

namespace Erdos508.Geometry
open Flower

/-- At each of the six feet of a switched triple the exterior pair switches
in the new direction `moser * u`. -/
theorem Cover.flower_step (C : Cover) (hs : C.Shadows) (hb : C.BinaryLaw) (ht : C.TripleRims)
    (hcap : ∀ y, (C.L y).card ≤ 3) {x : ℂ} {u : Circle} (h : C.FlipsAt x u) :
    ∀ i : Fin 6, C.FlipsAt (x + (u : ℂ) * (hex i : ℂ)) (moser * u) := by
  obtain ⟨e,d,he,h02⟩ := child_pairs hs hb ht hcap h
  have hp (i : Fin 6) := ht (he i).1 (he i).2
  have side (i : Fin 6) (v : Circle) := exchange hs hb (foot_next x u i)
    (he i).1 (he (i+1)).1 (hp i) (hp (i+1)) v
  let t := offset u
  -- Two adjacent exchanges preserve both bits, and a two-sixth turn on rim 2
  -- preserves each of them again. These are closed incidences at the actual bar.
  have same_e (h0 : Hit C (foot x u 0) t e) : Hit C (foot x u 2) (t * hex 2) e :=
    (period hb (he 2).1 (hp 2) t).mp ((side 1 t).2.mp ((side 0 t).1.mp h0))
  have same_d (h0 : Hit C (foot x u 0) t (d 0)) : Hit C (foot x u 2) (t * hex 2) (d 0) := by
    rw [h02]
    exact (period hb (he 2).1.symm (hp 2).symm t).mp ((side 1 t).1.mp ((side 0 t).2.mp h0))
  obtain ⟨hn, htr, hend⟩ := moser_bar x u
  have first := switch_of_matching_bar hs (hp 0) same_e same_d hn htr hend
  have hall (i : Fin 6) : Hit C (foot x u i) t e ∧ Hit C (foot x u i) t (d i) := by
    induction i using Fin.induction with
    | zero => exact first
    | succ j ih =>
      rw [← Fin.coeSucc_eq_succ]
      exact ⟨(side j.castSucc t).2.mp ih.2, (side j.castSucc t).1.mp ih.1⟩
  have back : dir t 3 = moser * u := by
    apply Circle.ext
    simp only [dir, t, offset, Circle.coe_mul, Circle.coe_neg, hex_three]; ring
  intro i
  change C.FlipsAt (foot x u i) (moser * u)
  have hm := both_hex hb (he i).1 (hp i) (hall i) 3
  rw [back] at hm
  constructor
  · have htwo := Finset.card_eq_two.mpr ⟨e, d i, (he i).1, (he i).2⟩
    rw [Finset.card_compl, Fintype.card_fin] at htwo
    omega
  · rw [(he i).2]
    exact Finset.insert_subset hm.1 (Finset.singleton_subset_iff.mpr hm.2)

end Erdos508.Geometry
