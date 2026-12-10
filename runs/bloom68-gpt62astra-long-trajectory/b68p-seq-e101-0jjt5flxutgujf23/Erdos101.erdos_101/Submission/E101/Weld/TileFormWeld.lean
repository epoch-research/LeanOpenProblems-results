import Submission.E101.Weld.TileSubfield
import Submission.E101.Weld.TileAtlas

/-! # Welding the field form on the same physical seed set

A foreign good tile pays the trace on at most `m` hyperplanes; the number of
foreign forms plays no role. This step does not yet reduce modulo a prime.
-/
namespace E101.Weld
open Finset Matrix Local SubfieldTest Function
open scoped Classical
noncomputable section
variable {K L I τ W P : Type*} [Field K] [Field L] {m : ℕ} {φ : K →+* L}
variable {D : Patch W P} {A η : ℝ} {s r N e b d R : ℕ} {G : Tile → Bool} {C : Catalogue τ I K m}
variable (J : Atlas D A s G C φ)

abbrev Atlas.Native (w u : Tile) := Descends φ (J.changeTo w u : Mat m L)

theorem Atlas.at_self (w : Tile) : J.Native w w := by
  rw [Atlas.Native,J.refl]; exact ⟨1,one_ne_zero,1,by simp⟩

theorem Atlas.trace {w u : Tile} (hw : G w = true) (hu : G u = true) {i : W} (hi : i ∈ D.wires A s u) :
    Rational φ (J.read w i) ↔ Rational φ ((J.changeTo w u : Mat m L).mulVec (φ ∘ J.x u i)) := by
  obtain ⟨c,hc,h⟩ := J.placed w hw u hu i hi; rw [h]; exact rational_smul φ hc

theorem Atlas.inside {w u : Tile} (hw : G w = true) (hu : G u = true) (h : J.Native w u)
    {i : W} (hi : i ∈ D.wires A s u) : Rational φ (J.read w i) := by
  apply (J.trace hw hu hi).mpr; obtain ⟨c,hc,U,e⟩ := h
  rw [e,smul_mulVec]; apply (rational_smul φ hc).mpr
  exact rational_map φ ⟨1,one_ne_zero,_,(one_smul ..).symm⟩

variable [NeZero m]

theorem Atlas.foreign (broad : C.Broad b) {w u : Tile} (hw : G w = true) (hu : G u = true)
    (foreign : ¬ J.Native w u) : ((D.wires A s u).filter fun i => Rational φ (J.read w i)).card ≤ m*b := by
  obtain ⟨f,hf,cover⟩ := (all_or_cover φ (J.changeTo w u)).resolve_left foreign
  let F (j : Fin m) := (D.wires A s u).filter fun i => f j (J.x u i) = 0
  have incl : ((D.wires A s u).filter fun i => Rational φ (J.read w i)) ⊆ univ.biUnion F := by
    intro i hi; obtain ⟨hl,hr⟩ := mem_filter.mp hi
    obtain ⟨j,hj⟩ := cover _ ((J.trace hw hu hl).mp hr)
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hl,hj⟩⟩
  calc _ ≤ ∑ j, (F j).card := (card_le_card incl).trans card_biUnion_le
       _ ≤ ∑ _j : Fin m, b := sum_le_sum fun j _ =>
         J.pull_cap hu _ (broad _ (J.member u hu)) (f j) (hf j)
       _ = _ := by simp

/-- Explicit subform weld. `Native w z` says that the relative
projectivity actually descends to `K` (one scalar times a `K`-unit matrix),
not just that some finite slots coincided. -/
theorem Atlas.seed_native (H : D.Run A s G r N e d R η) (broad : C.Broad b) (cost : m*b ≤ e)
    {o w z : Tile} (hw : w ∈ D.kept s G o R d η) (hz : z ∈ D.kept s G o R d η) : J.Native w z := by
  let T : D.Test A s G e := {
    E := fun i => decide (Rational φ (J.read w i))
    sign := fun u => decide (J.Native w u)
    few := by
      intro u hu; by_cases h : J.Native w u
      · have empty : ((D.wires A s u).filter fun i => decide (Rational φ (J.read w i)) ≠ decide (J.Native w u)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr; intro i hi; obtain ⟨hl,hbad⟩ := mem_filter.mp hi
          simp [J.inside (H.good hw) hu h hl,h] at hbad
        rw [empty]; exact Nat.zero_le _
      · simpa [h] using (J.foreign broad (H.good hw) hu h).trans cost }
  have eqn : decide (J.Native w z) = decide (J.Native w w) := H.same_sign T hz hw
  simpa [J.at_self] using eqn

end
end E101.Weld
