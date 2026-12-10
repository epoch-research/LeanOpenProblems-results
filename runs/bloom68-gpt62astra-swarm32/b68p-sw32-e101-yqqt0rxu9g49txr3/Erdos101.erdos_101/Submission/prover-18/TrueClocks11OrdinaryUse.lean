import Submission.OrdinaryRosterAPI29
import Submission.TrueClocks11

/-! # The actual f558 layout as a clock roster, including strict covariance

The center does not choose a sign during classification. The last lemma can
inject the finite witnesses into the physical time coordinate on one fixed line.
-/
namespace Erdos101.TrueClocks11OrdinaryUse
open TrueClocks11 Ordinary29 MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section

variable {Ω Γ : Type*} [MeasurableSpace Ω]

def roster (D : Layout Ω) : MarkedArray Ω ℕ ℕ := MarkedArray.ofSlots D.line D.event D.edge
  (fun x e ↦ (D.pos x e).1) D.hline D.hevent D.hedge (fun e ↦ (D.hpos e).fst)

/-- Natural cardinal, definitionally `(D.hits x i l u).ncard` of f597 when that module
is present: neither sum over the four slot tests nor count dummies. -/
def nHits (D : Layout Ω) (x : Ω) (i : ℕ) (l u : ℝ) :=
  {e | e ∈ D.event x ∧ (D.pos x e).1 ∈ Ico l u ∧ ∃ k, i = D.edge x e k}.ncard

theorem intervalMass_eq_nHits (D : Layout Ω) (x : Ω) (i : ℕ) (l u : ℝ) :
    (intervalMass ((roster D).time x) (oneWeight ((roster D).hit x i)) l u).toReal = (nHits D x i l u : ℝ) := by
  rw [intervalMass_toReal_oneWeight]
  congr 2
  ext e
  change ((e ∈ D.event x ∧ ∃ k, D.edge x e k = i) ∧ _) ↔ e ∈ D.event x ∧ _ ∧ ∃ k, i = D.edge x e k
  constructor
  · rintro ⟨⟨h, k, hk⟩, ht⟩; exact ⟨h, ht, k, hk.symm⟩
  · rintro ⟨h, ht, k, hk⟩; exact ⟨⟨h, k, hk.symm⟩, ht⟩

theorem bilateral_of_nHits {D : Layout Ω} {x : Ω} {i : ℕ} {L : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (nHits D x i 0 n : ℝ) / n) atTop (𝓝 L))
    (hn : Tendsto (fun n : ℕ ↦ (nHits D x i (1-n) 1 : ℝ) / n) atTop (𝓝 L)) :
    Bilateral ((roster D).time x) (oneWeight ((roster D).hit x i)) L := by
  simpa only [Bilateral, intervalMass_eq_nHits] using And.intro hp hn

/-- For the primal names, consume exactly the two limit clauses of the ordinary
`Layout.HighRate` producer (f597). Its finite-cell clause is not needed here. -/
theorem ae_badTail_of_coreRates (P : Measure Ω) (D : Layout Ω) {a c K : ℝ} {R : ℕ → ℝ}
    (hrate : ∀ᵐ x ∂P, ∀ i ∈ D.line x, ∃ L : ℝ, c ≤ L ∧
      Tendsto (fun n : ℕ ↦ (nHits D x i 0 n : ℝ) / n) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ ↦ (nHits D x i (1-n) 1 : ℝ) / n) atTop (𝓝 L))
    (hc : 0 < c) (ha : 0 < a) (hK : K < c*a) (B : ℝ) (hR : Tendsto R atTop atTop) :
    ∀ᵐ x ∂P, ∀ i, ∀ᶠ M in atTop, ¬ (roster D).badTail a R (fun n ↦ K*R n + B) M x i := by
  filter_upwards [hrate] with x hx
  intro i
  apply (roster D).eventually_not_badTail (hc := hc) (ha := ha) (hK := hK) (D := B) (hR := hR)
  intro hi
  obtain ⟨L,hcL,hp,hn⟩ := hx i hi
  exact ⟨L,hcL,bilateral_of_nHits hp hn⟩

variable [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace Ω] [AddAction Γ Ω]
    {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel v P)

theorem vertical (g : Γ) (hg : (v g).1 = 0) (x : Ω) :
    (roster O.layout).Vertical x (g +ᵥ x) (O.lineMove.perm g x) (O.eventMove.perm g x) where
  live_iff := O.lineMove.live g x
  active_iff := O.eventMove.live g x
  incident_iff i e he := by
    change (∃ k, O.layout.edge (g +ᵥ x) (O.eventMove.perm g x e) k = O.lineMove.perm g x i) ↔ _
    simp only [O.edge_cov g x e he, Equiv.apply_eq_iff_eq]; rfl
  time_eq e he := by
    change (O.layout.pos (g +ᵥ x) (O.eventMove.perm g x e)).1 = _
    rw [O.pos_cov g x e he, Prod.fst_sub, hg, sub_zero]; rfl

theorem badTail_cov (g : Γ) (hg : (v g).1 = 0) (x : Ω) (a : ℝ) (R B : ℕ → ℝ) (M i : ℕ) :
    (roster O.layout).badTail a R B M (g +ᵥ x) (O.lineMove.perm g x i) ↔
      (roster O.layout).badTail a R B M x i := (vertical O g hg x).badTail_iff a R B M i

/-- Along a fixed actual line, distinct true event names even have distinct horizontal times. -/
theorem injOn_time (x : Ω) (i : ℕ) : InjOn ((roster O.layout).time x) {e | (roster O.layout).hit x i e} := by
  rintro e ⟨he,k,hk⟩ f ⟨hf,l,hl⟩ h
  apply O.distinct_sites x he hf
  refine Prod.ext h ?_
  have h₁ := O.meet x e he k
  have h₂ := O.meet x f hf l
  change O.layout.edge x e k = i at hk
  change O.layout.edge x f l = i at hl
  change (O.layout.pos x e).1 = (O.layout.pos x f).1 at h
  simp only [OnLine, hk, hl, h] at h₁ h₂
  exact h₁.symm.trans h₂

/-- The witnesses may be actual distinct *real times* of incident marked events. -/
theorem good_times {x : Ω} {i : ℕ} {a R B : ℝ}
    (H : Good ((roster O.layout).hit x i) ((roster O.layout).time x) a R B) :
    Good (fun t : ℝ ↦ ∃ e ∈ O.layout.event x, (∃ k, O.layout.edge x e k = i) ∧
          (O.layout.pos x e).1 = t) id a R B := by
  let f : Subtype ((roster O.layout).hit x i) ↪ ℝ :=
    ⟨fun e ↦ (O.layout.pos x e).1, fun e j hh ↦ Subtype.ext (injOn_time O x i e.2 j.2 hh)⟩
  apply H.mapHits f
  exact fun e ↦ ⟨⟨e,e.2.1,e.2.2,rfl⟩,rfl⟩

end
end Erdos101.TrueClocks11OrdinaryUse
