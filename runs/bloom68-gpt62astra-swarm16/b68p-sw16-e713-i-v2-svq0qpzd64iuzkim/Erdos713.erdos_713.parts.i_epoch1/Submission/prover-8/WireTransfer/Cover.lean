import Submission.WireTransfer.CoverBuild
import Submission.WireTransfer.CoverDirty
import Submission.WireTransfer.CoverMiss

/-! # Coverage of free inputs by clean singular four-track macros

The missing counts are for ordered **distinct** pairs. Equal-pair lookup
failures are handled in the degeneracy budget, not assumed away. The three
input marks may repeat, and equality across point and line roles is equality
of the original labels, not just same-shore equality. No symmetry, positive
lower degree bound, or projective-plane completion is needed.
-/

namespace Erdos713.WGeo

variable {P : Type*} [Finite P] {R : P → P → Prop} {q : ℕ}

/-- The seven initial joins and five subsequent meets each cost at most `q^7`
per missing ordered pair; internal degeneracies and ordinary cross-role
collisions together cost at most `68*q^10`. -/
theorem card_not_range_macro_input_le (sf : SquareFree R) (irr : ∀ a, ¬ R a a)
    (hn : Nat.card P ≤ q^2) (hp : DegreeBound R q) (hl : DegreeBound (dual R) q) :
    Nat.card {x : Input R // x ∉ Set.range Macro.input} ≤
      (7 * missingCount R + 5 * missingCount (dual R)) * q^7 + 68*q^10 := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · by_cases ne : Nonempty P
    · have pos := Nat.card_pos_iff.mpr ⟨ne, inferInstance⟩
      simp at hn
      omega
    · let : IsEmpty P := not_nonempty_iff.mp ne
      let : IsEmpty {x : Input R // x ∉ Set.range Macro.input} := ⟨fun x => isEmptyElim x.val.g⟩
      exact (Nat.card_of_isEmpty : Nat.card {x : Input R // x ∉ Set.range Macro.input} = 0).le.trans (Nat.zero_le _)
  · let h : Cover.Caps R q := ⟨hn,hp,hl⟩
    apply Cover.Budget.mono (t := fun x => Cover.Undefined x ∨ Cover.Dirty x) _
      ((Cover.undefined_le h).or (Cover.dirty_le h hq sf))
    intro x hx
    by_contra! he
    exact hx (Cover.mem_range sf irr x he.2 he.1)

/-- Density normalization of the integer estimate: `δ` bounds the *sum* of
missing-join and missing-meet counts divided by `|P|²`. -/
theorem card_not_range_macro_input_le_rate (sf : SquareFree R) (irr : ∀ a, ¬ R a a)
    (hn : Nat.card P ≤ q^2) (hp : DegreeBound R q) (hl : DegreeBound (dual R) q)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : (missingCount R : ℝ) + missingCount (dual R) ≤ δ*(Nat.card P : ℝ)^2) :
    (Nat.card {x : Input R // x ∉ Set.range Macro.input} : ℝ) ≤
      7*δ*(q : ℝ)^11 + 68*(q : ℝ)^10 := by
  have raw := card_not_range_macro_input_le sf irr hn hp hl
  have raw' : (Nat.card {x : Input R // x ∉ Set.range Macro.input} : ℝ) ≤
      (7*(missingCount R : ℝ) + 5*(missingCount (dual R) : ℝ))*(q : ℝ)^7 + 68*(q : ℝ)^10 := by
    exact_mod_cast raw
  have hn' : (Nat.card P : ℝ) ≤ (q : ℝ)^2 := by exact_mod_cast hn
  have hm' : (missingCount R : ℝ) + missingCount (dual R) ≤ δ*((q : ℝ)^2)^2 := by
    apply hm.trans
    gcongr
  calc
    _ ≤ _ := raw'
    _ ≤ (7*(δ*((q : ℝ)^2)^2))*(q : ℝ)^7 + 68*(q : ℝ)^10 := by
      gcongr
      linarith [show (0 : ℝ) ≤ missingCount (dual R) by positivity]
    _ = _ := by ring

end Erdos713.WGeo
