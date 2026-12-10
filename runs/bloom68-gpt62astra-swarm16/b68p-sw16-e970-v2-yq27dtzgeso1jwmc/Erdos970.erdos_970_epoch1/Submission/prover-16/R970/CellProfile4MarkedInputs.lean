import Submission.R970.MarkedBoxes12

/-! Standalone producer-side extraction check for `CellProfile4.Profile.ofHulls`.
No p4 files needed; compile on f326. -/

namespace MarkedBox12.Shape
open Forced12 Flow6 Real

theorem profileHulls4 {s : ℕ} {η lo hi : ℝ} {a j c : List ℕ} (sh : Shape s η lo hi a j c)
    (hη : 0 < η) : ∃ Y, lo ≤ Y ∧ Y ≤ hi ∧ 0 < Y ∧ (∀ i (hi : i < j.length), Good η j[i]) ∧
      (∀ (i : Fin s), let k := j[i.val]'(by rw [sh.size]; omega)
        39/100 * Y ≤ left η k ∧ left η k + η ≤ 45/100 * Y) ∧
      (let k := j[s]'(by rw [sh.size]; omega); 47/100 * Y ≤ left η k ∧ left η k + η ≤ 51/100 * Y) := by
  obtain ⟨Y,l,u,hY,all⟩ := sh.full_axes hη
  have hull (i : ℕ) (hi : i < j.length) : bot s i * Y ≤ left η j[i] ∧ left η j[i] + η ≤ top s i * Y := by
    have hg := (all i hi).1
    have hc : 0 < (cell η j[i]).card := by exact_mod_cast (exp_pos _).trans_le hg
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
    have ha := (all i hi).2 hp
    have eq := ((mem_cell hη).mp hp).2
    simpa only [eq] using ((mem_pool hη).mp ha).2.2
  refine ⟨Y,l,u,hY,fun i hi ↦ (all i hi).1,?_,?_⟩
  · intro i
    have H := hull i.val (by rw [sh.size]; omega)
    obtain ⟨b,t⟩ := (slot_spans s i.val).1 i.isLt
    exact ⟨(mul_le_mul_of_nonneg_right b.le hY.le).trans H.1, H.2.trans (mul_le_mul_of_nonneg_right t.le hY.le)⟩
  · have H := hull s (by rw [sh.size]; omega)
    obtain ⟨b,t⟩ := (slot_spans s s).2.1 rfl
    exact ⟨(mul_le_mul_of_nonneg_right ((by norm_num : (47:ℝ)/100 ≤ 48/100).trans b.le) hY.le).trans H.1,
      H.2.trans (mul_le_mul_of_nonneg_right (t.le.trans (by norm_num)) hY.le)⟩

end MarkedBox12.Shape
