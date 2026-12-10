import Submission.OrdinaryRosterAPI29
import Submission.WindowGeom25
import Submission.Scratch.RulerSeed12

/-! # Literal geometry and ruler-seed adapters (no stochastic clock hypotheses are derived) -/
namespace Erdos101.Ordinary29
open Set Filter Function MeasureTheory Asymptotics
noncomputable section
variable {Ω Γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω] {v : Γ →+ Plane} {P : Measure Ω}
  [IsProbabilityMeasure P] (D : OrdinaryModel v P) (x : Ω)

def OrdinaryModel.geometry : WindowGeom25.Geometry (D.layout.line x) (D.layout.event x) where
  slot i := D.layout.slot x i
  lab := (D.layout.sample x).edge
  m i := D.layout.m x i
  b i := D.layout.b x i
  time e := (D.layout.pos x e).1
  y e := (D.layout.pos x e).2
  slot_lab e k := D.types x e.val e.property k
  meet e k := by simpa only [Layout.sample, OnLine, add_comm] using D.meet x e e.property k

theorem OrdinaryModel.gap_spread : (D.geometry x).Gap D.Δ ∧ (D.geometry x).Spread (2*D.M) :=
  ⟨fun {i j} h => D.gap x i.val i.property j.val j.property h,
   WindowGeom25.spread_of_abs_le (D.geometry x) (fun i => D.bound x i i.property)⟩

/-- The actual named row hypergraph is linear at nonparallel parents. Five-fold physical
cap, global distinct slopes, and any local uniform density hypothesis are all unnecessary. -/
theorem OrdinaryModel.ruler_linear : RulerSeed.linear (fun e => range ((D.geometry x).lab e)) (D.geometry x).m := by
  let G := D.geometry x
  intro i j e f hij hie hje hif hjf
  have H (i : D.layout.line x) (e : D.layout.event x) (hi : i ∈ range (G.lab e)) :
      G.m i * G.time e + G.b i = G.y e := by
    obtain ⟨k,rfl⟩ := hi
    simpa [add_comm] using G.meet e k
  have h₁ := H i e hie; have h₂ := H i f hif
  have h₃ := H j e hje; have h₄ := H j f hjf
  have prod : (G.m i-G.m j)*(G.time e-G.time f) = 0 := by linear_combination h₁ - h₂ - h₃ + h₄
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hij))
  apply Subtype.ext; apply D.distinct_sites x e.property f.property
  exact Prod.ext ht (by change G.y e = G.y f; rw [←h₁,←h₂,ht])

/-- Conditional call to the *actual* f500 theorem. hnew refers to the newly entered shell;
heach, a distinct hypothesis, eventually repairs any fixed exceptions. -/
theorem OrdinaryModel.seed_of_clocks (S B : ℕ → Finset (D.layout.line x)) {q c : ℝ}
    (hq : 1 < q) (hc : 0 < c)
    (hbad : (fun j => ((B j).card : ℝ)) =o[atTop] fun j => q^j)
    (hnew : ∀ j, ∀ i ∈ S (j+1), i ∉ S j → i ∉ B j → RulerSeed.TwoClocks
      (fun e => range ((D.geometry x).lab e)) (D.geometry x).m (D.geometry x).time (S j) ⌊c*q^j⌋₊ i)
    (heach : ∀ i, ∃ᶠ j in atTop, RulerSeed.TwoClocks
      (fun e => range ((D.geometry x).lab e)) (D.geometry x).m (D.geometry x).time (S j) ⌊c*q^j⌋₊ i) :
    ∃ n, (∀ i, RulerSeed.Reached (S n) (RulerSeed.fourParents
      (fun e => range ((D.geometry x).lab e)) (D.geometry x).m (D.geometry x).time) i) ∧
      ∃ r, RulerSeed.RulerRanks (S n) (RulerSeed.fourParents
        (fun e => range ((D.geometry x).lab e)) (D.geometry x).m (D.geometry x).time) r :=
  RulerSeed.ruler_seed_of_clocks _ _ _ (D.ruler_linear x) S B hq hc hbad hnew heach
end
end Erdos101.Ordinary29
