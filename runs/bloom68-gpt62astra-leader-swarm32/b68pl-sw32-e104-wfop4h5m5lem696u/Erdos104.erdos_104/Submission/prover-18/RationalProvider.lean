import Submission.FieldRoster
import Submission.FiniteAnnuli

/-! The finite planar annulus theorem supplies the geometry for rational-score tiles.
It bounds overlap for closed guards, so the same bound applies to the open guards
used in `AnnularTiles.Provides`. -/

namespace Erdos104.AnnularTiles

open AnnularPhase Finset

/-- A single positive catalogue bound works at every grain and for every finite
control set, once the rational-score degree bound is fixed. -/
theorem provides (d : ℕ) : ∃ s : ℕ, 0 < s ∧ Provides d s := by
  classical
  let L := expand (2 * d)
  have hm : 1 ≤ margin (2 * d) :=
    one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 100)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hL : 1 ≤ L := by
    dsimp only [L, expand, slot]
    exact one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (one_le_pow₀ hm))
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨s, hs, windows⟩ := FiniteAnnuli.exists_windows L hL
  refine ⟨s, hs, ?_⟩
  intro K hK C hC
  obtain ⟨j, w, labels, count, good, cover, ply⟩ := windows K hK C hC
  let v (i : Fin j) : Window :=
    ⟨(w i).o, (w i).r, (w i).R, (good i).2.2.1, (good i).2.2.2.1⟩
  refine ⟨j, v, labels, count, ?_, cover, ?_⟩
  · intro i
    refine ⟨(good i).1, (good i).2.1, ?_⟩
    intro z hz
    simpa only [v, Window.contains, FiniteAnnuli.Lens.contains, dist_eq_norm] using
      (good i).2.2.2.2 z hz
  · intro z
    refine (card_le_card ?_).trans (ply z)
    intro i hi
    obtain ⟨hi, hg⟩ := mem_filter.mp hi
    change (w i).r / L < ‖z - (w i).o‖ ∧ ‖z - (w i).o‖ < (w i).R * L at hg
    refine mem_filter.mpr ⟨hi, ?_⟩
    simpa only [dist_eq_norm, mul_comm] using
      And.intro ((div_lt_iff₀ hLpos).mp hg.1).le hg.2.le

/-- The provider constant used by `FieldRoster.field_tiles` can depend on `d` alone. -/
noncomputable def supply (d : ℕ) : ℕ := (provides d).choose

/-- Pass `(supply_spec d).2` as the geometry argument to `FieldRoster.field_tiles`. -/
theorem supply_spec (d : ℕ) : 0 < supply d ∧ Provides d (supply d) :=
  (provides d).choose_spec

end Erdos104.AnnularTiles
