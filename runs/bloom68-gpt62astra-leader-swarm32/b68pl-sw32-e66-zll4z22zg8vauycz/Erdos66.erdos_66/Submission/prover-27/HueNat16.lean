import Submission.LocalField16
import Submission.Factor3
/-! A finite-field palette on indexed parabola charts gives a total natural hue and the
proper natural bad-label count. -/

namespace Erdos66.Roll.NatHue
open Finset

local instance (M : Model) (c : ℕ) : Fact (M.p c).Prime := ⟨M.prime_p c⟩

/-- Representation by the two inverse-slope charts chosen at left and right labels. -/
def quad {k p : ℕ} [Fact p.Prime] (u : Fin k → ZMod p) (i j : Fin k) (X Y x : ZMod p) : Prop :=
  x^2 / u i + (X-x)^2 / u j = Y

/-- First slope indices at a fixed *integer* layer and field target with two equal-hue roots. -/
noncomputable def fieldBad {k p : ℕ} [Fact p.Prime] {α : Type*} (u : Fin k → ZMod p)
    (H : Fin k → ZMod p → α) (h : ℕ) (X Y : ZMod p) : Finset (Fin k) := by
  classical
  exact univ.filter fun i => ∃ j : Fin k, (i : ℕ) + (j : ℕ) = h ∧
      ∃ x x' : ZMod p, quad u i j X Y x ∧ quad u i j X Y x' ∧ x ≠ x' ∧ H i x = H i x'

/-- First slope indices at a natural target computed by the concrete chart's collision predicate. -/
noncomputable def natBad (M : Model) (c k h X Y : ℕ) : Finset ℕ := by
  classical
  exact (range k).filter fun i => i ≤ h ∧ h-i < k ∧ M.collision c i (h-i) X Y

/-- Any finite hue can be represented by a natural number. No bound or prime fact is needed. -/
def extendHue {k p C : ℕ} (H : Fin k → ZMod p → Fin C) (i x : ℕ) : ℕ :=
  if hi : i < k then (H ⟨i,hi⟩ x).val else 0

theorem extendHue_lt {k p C : ℕ} (hk : 0 < k) (H : Fin k → ZMod p → Fin C) (i x : ℕ) :
    extendHue H i x < C := by
  unfold extendHue
  split
  · exact Fin.isLt _
  · exact Nat.zero_lt_of_lt (H ⟨0,hk⟩ x).isLt

theorem extendHue_fin {k p C : ℕ} (H : Fin k → ZMod p → Fin C) (i : Fin k) (x : ℕ) :
    extendHue H i.val x = (H i x).val := by simp [extendHue, i.isLt]

/-- If the finite plane hue agrees with the model's natural hue at a chart, every first
slope index is counted exactly once on both sides. -/
theorem card_natBad_eq {M : Model} {c k C : ℕ} (H : Fin k → ZMod (M.p c) → Fin C)
    (hH : ∀ i : Fin k, ∀ x < M.p c, M.hue c i x = (H i x).val) (h X Y : ℕ) (hY : Y < M.p c) :
    (natBad M c k h X Y).card =
      (fieldBad (fun i : Fin k => (M.slope c i : ZMod (M.p c))) H h X Y).card := by
  classical
  have hcollision (i j : Fin k) : M.collision c i j X Y ↔
      ∃ z z' : ZMod (M.p c), quad (fun l : Fin k => (M.slope c l : ZMod (M.p c))) i j X Y z ∧
        quad (fun l : Fin k => (M.slope c l : ZMod (M.p c))) i j X Y z' ∧
        z ≠ z' ∧ H i z = H i z' := by
    rw [M.collision_iff_field c i j X Y hY]
    have hH' (z : ZMod (M.p c)) : M.hue c i z.val = (H i z).val := by
      simpa only [ZMod.natCast_zmod_val] using hH i _ (ZMod.val_lt z)
    constructor
    · rintro ⟨z,z',hz,hz',hneq,he⟩
      exact ⟨z,z',hz,hz',hneq,Fin.ext (by rwa [hH',hH'] at he)⟩
    · rintro ⟨z,z',hz,hz',hneq,he⟩
      exact ⟨z,z',hz,hz',hneq,by rw [hH',hH',he]⟩
  symm
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [fieldBad,mem_filter_univ] at hi
    obtain ⟨j,hij,hz⟩ := hi
    have hj : h - i.val = j.val := by omega
    simp only [natBad,mem_filter,mem_range]
    exact ⟨i.isLt,by omega,hj ▸ j.isLt,hj ▸ (hcollision i j).2 hz⟩
  · exact fun i _ i' _ he => Fin.ext he
  · intro x hx
    simp only [natBad,mem_filter,mem_range] at hx
    let i : Fin k := ⟨x,hx.1⟩
    let j : Fin k := ⟨h-x,hx.2.2.1⟩
    refine ⟨i,?_,rfl⟩
    simp only [fieldBad,mem_filter_univ]
    exact ⟨j,by dsimp [i,j]; omega,(hcollision i j).1 hx.2.2.2⟩

/-- It suffices to bound any nonempty family of first indices with chosen right labels,
ordered roots, and same-root hues. The family is not required to have a distinguished reference
until a caller actually chooses one. -/
theorem card_fieldBad_le_of_families {k p : ℕ} [Fact p.Prime] {α : Type*} {B h : ℕ}
    {u : Fin k → ZMod p} {H : Fin k → ZMod p → α} {X Y : ZMod p}
    (bound : ∀ (S : Finset (Fin k)), S.Nonempty → ∀ (j : S → Fin k) (x y : S → ZMod p),
      (∀ z : S, (z.1 : ℕ) + (j z : ℕ) = h) →
      (∀ z : S, quad u z.1 (j z) X Y (x z)) → (∀ z : S, quad u z.1 (j z) X Y (y z)) →
      (∀ z : S, x z ≠ y z) → (∀ z : S, H z.1 (x z) = H z.1 (y z)) → S.card ≤ B) :
    (fieldBad u H h X Y).card ≤ B := by
  classical
  let S := fieldBad u H h X Y
  by_cases hS : S.Nonempty
  · have hJ (z : S) : ∃ j : Fin k, (z.1 : ℕ) + (j : ℕ) = h ∧ ∃ x x' : ZMod p,
        quad u z.1 j X Y x ∧ quad u z.1 j X Y x' ∧ x ≠ x' ∧ H z.1 x = H z.1 x' := by
      simpa only [S,fieldBad,mem_filter_univ] using z.2
    choose j hj x y hx hy hxy hH using hJ
    exact bound S hS j x y hj hx hy hxy hH
  · simpa only [show fieldBad u H h X Y = ∅ from not_nonempty_iff_eq_empty.1 hS,card_empty] using
      Nat.zero_le B

/-- Cast arbitrary field hues into a finite ordinal and apply a caller's proved bad-label bound
at arbitrary layers to the natural prime menu. -/
theorem hueOK_of_field {k p m C : ℕ} [Fact p.Prime] (hk : 0 < k) (slope : ℕ → ℕ)
    {α : Type*} [Fintype α] (H : Fin k → ZMod p → α)
    (hpow : (Fintype.card α)^m ≤ p^C)
    (hbad : ∀ (h : ℕ) (X Y : ZMod p),
      (fieldBad (fun i : Fin k => (slope i : ZMod p)) H h X Y).card ≤ 4*m.sqrt+3) :
    Factor3.hueOK p k m C slope := by
  classical
  let C' := Fintype.card α
  let H' : Fin k → ZMod p → Fin C' := fun i x => Fintype.equivFin α (H i x)
  let M : Model := {
    seed := 1
    seed_pos := Nat.zero_lt_one
    p := fun _ => p
    b := fun _ => 1
    prime_p := fun _ => Fact.out
    b_pos := fun _ => Nat.zero_lt_one
    left := id
    left_le := fun _ => le_rfl
    k := fun _ => k
    k_pos := fun _ => hk
    slope := fun _ => slope
    hue := fun _ => extendHue H'
    palette := fun _ => C'
    hue_lt := fun _ i x => extendHue_lt hk H' i x }
  apply Factor3.hueOK_iff.2
  refine ⟨extendHue H',C',extendHue_lt hk H',hpow,?_⟩
  intro X _ Y hY h
  calc
    _ = (natBad M 0 k h X Y).card := rfl
    _ = (fieldBad (fun i : Fin k => (slope i : ZMod p)) H' h X Y).card :=
      card_natBad_eq (M := M) (c := 0) H' (fun i x _ => extendHue_fin H' i x) h X Y hY
    _ = (fieldBad (fun i : Fin k => (slope i : ZMod p)) H h X Y).card := by simp [H',fieldBad]
    _ ≤ _ := hbad h X Y

/-- Finite-ordinal palette form, where the supplied `palette` already meets the exponent budget. -/
theorem hueOK_of_field_fin {k p m C palette : ℕ} [Fact p.Prime] (hk : 0 < k) (slope : ℕ → ℕ)
    (H : Fin k → ZMod p → Fin palette) (hpow : palette^m ≤ p^C)
    (hbad : ∀ (h : ℕ) (X Y : ZMod p),
      (fieldBad (fun i : Fin k => (slope i : ZMod p)) H h X Y).card ≤ 4*m.sqrt+3) :
    Factor3.hueOK p k m C slope :=
  hueOK_of_field hk slope H (by simpa only [Fintype.card_fin] using hpow) hbad

end Erdos66.Roll.NatHue
