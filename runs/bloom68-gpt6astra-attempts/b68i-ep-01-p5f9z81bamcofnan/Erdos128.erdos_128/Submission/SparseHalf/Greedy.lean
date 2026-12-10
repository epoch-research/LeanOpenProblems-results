import Submission.SparseHalf.WeightedTools

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace SparseHalf
open Finset SparseHalfLocal
variable {V : Type*} [Fintype V]

lemma mass_unit (v : V) : mass (unit v) = 1 := by
  classical
  simp [mass, unit]
lemma bilin_unit_right (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    bilin G x (unit v) = degree G x v := by
  classical
  rw [bilin_symm, bilin_degree]
  simp [unit, ite_mul]
lemma energy_add_unit (G : SimpleGraph V) (x : V → ℝ) (v : V) (c : ℝ) :
    energy G (fun u ↦ x u + c * unit v u) = energy G x + c * degree G x v := by
  rw [energy_add, energy_smul, energy_unit, bilin_smul_right, bilin_unit_right]
  ring
omit [Fintype V] in
lemma restrict_insert [DecidableEq V] (w : V → ℝ) (B : Finset V) (v : V) (hv : v ∉ B) :
    restrict w (insert v B) = fun u ↦ restrict w B u + w v * unit v u := by
  classical
  ext u
  by_cases huv : u = v
  · subst u; simp [restrict, unit, hv]
  · simp [restrict, unit, huv]
lemma mass_restrict_mono {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {A B : Finset V} (hAB : A ⊆ B) : mass (restrict w A) ≤ mass (restrict w B) := by
  classical
  apply mass_mono
  intro v
  by_cases hA : v ∈ A
  · simp [restrict, hA, hAB hA]
  · simp only [restrict, hA, ↓reduceIte]
    split_ifs <;> simp [hw v]

/-- Finite greedy growth.  The only possibly partial addition is the final one,
which immediately produces a half; thus no graph cloning is needed. -/
theorem greedy (G : SimpleGraph V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (A : Finset V) (hA : G.IsIndepSet (A : Set V))
    (ha : mass (restrict w A) ≤ 1 / 2) :
    (∃ x, Half w x ∧ energy G x ≤ (1 / 2 - mass (restrict w A)) ^ 2) ∨
    ∃ B : Finset V, A ⊆ B ∧
      mass (restrict w A) ≤ mass (restrict w B) ∧ mass (restrict w B) < 1 / 2 ∧
      energy G (restrict w B) ≤
        (1 / 2 - mass (restrict w A)) * (mass (restrict w B) - mass (restrict w A)) ∧
      ∀ v, v ∉ B → 1 / 2 - mass (restrict w A) < degree G (restrict w B) v := by
  classical
  let a := mass (restrict w A)
  let h : ℝ := 1 / 2 - a
  let good : Finset V → Prop := fun B ↦ A ⊆ B ∧ mass (restrict w B) ≤ 1 / 2 ∧
    energy G (restrict w B) ≤ h * (mass (restrict w B) - a)
  have hA0 : energy G (restrict w A) = 0 := by
    apply energy_independent G (A : Set V) _ hA
    intro v hv
    by_contra hn
    exact hv (by simp [restrict, show v ∉ A from hn])
  have hgood : good A := by
    refine ⟨Subset.rfl, ha, ?_⟩
    simp [a, hA0]
  let s := (univ : Finset V).powerset.filter good
  obtain ⟨B, hBs, hmax⟩ := Finset.exists_max_image s Finset.card
    (show s.Nonempty from ⟨A, by simp [s, hgood]⟩)
  have hB := (mem_filter.mp hBs).2
  rcases hB with ⟨hAB, hbhalf, heB⟩
  let b := mass (restrict w B)
  have hab : a ≤ b := mass_restrict_mono hw hAB
  have hhn : 0 ≤ h := by dsimp [h, a]; linarith
  by_cases hb : b = 1 / 2
  · left
    refine ⟨restrict w B, ⟨fun v ↦ ⟨restrict_nonneg hw B v, restrict_le hw B v⟩, hb⟩, ?_⟩
    change energy G (restrict w B) ≤ h ^ 2
    change energy G (restrict w B) ≤ h * (b - a) at heB
    dsimp [h] at *
    nlinarith
  have hblt : b < 1 / 2 := lt_of_le_of_ne hbhalf hb
  by_cases hstop : ∀ v, v ∉ B → h < degree G (restrict w B) v
  · exact Or.inr ⟨B, hAB, hab, hblt, heB, hstop⟩
  push Not at hstop
  obtain ⟨v, hvB, hvdeg⟩ := hstop
  by_cases hfit : b + w v ≤ 1 / 2
  · have hm : mass (restrict w (insert v B)) = b + w v := by
      rw [restrict_insert w B v hvB, mass_add, mass_smul, mass_unit]
      simp [b]
    have he : energy G (restrict w (insert v B)) =
        energy G (restrict w B) + w v * degree G (restrict w B) v := by
      rw [restrict_insert w B v hvB, energy_add_unit]
    have hgood' : good (insert v B) := by
      refine ⟨hAB.trans (subset_insert v B), by rwa [hm], ?_⟩
      rw [he, hm]
      have hp := mul_le_mul_of_nonneg_left hvdeg (hw v)
      change energy G (restrict w B) ≤ h * (b - a) at heB
      nlinarith
    have hcard := hmax (insert v B) (by simp [s, hgood'])
    rw [card_insert_of_notMem hvB] at hcard
    omega
  · left
    let t : ℝ := 1 / 2 - b
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have htw : t ≤ w v := by dsimp [t]; linarith
    let x := fun u ↦ restrict w B u + t * unit v u
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro u
      by_cases huv : u = v
      · subst u
        simpa [x, restrict, unit, hvB] using And.intro ht htw
      · simpa [x, unit, huv] using And.intro (restrict_nonneg hw B u) (restrict_le hw B u)
    · change mass x = 1 / 2
      dsimp [x]
      rw [mass_add, mass_smul, mass_unit]
      dsimp [t, b]
      ring
    · change energy G (fun u ↦ restrict w B u + t * unit v u) ≤ h ^ 2
      rw [energy_add_unit]
      have hp := mul_le_mul_of_nonneg_left hvdeg ht
      change energy G (restrict w B) ≤ h * (b - a) at heB
      dsimp [t, h] at *
      nlinarith

end SparseHalf
