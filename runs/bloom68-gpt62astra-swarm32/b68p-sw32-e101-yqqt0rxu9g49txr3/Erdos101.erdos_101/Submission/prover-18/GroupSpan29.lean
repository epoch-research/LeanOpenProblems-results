import Submission.BoundedFrame3

/-! # Two live slots jointly detect the coefficient of a physical frame

Detection uses all the true names in a typical participating sample. It does not use
independence of two endpoints of a marked quartet (nor even ergodicity). -/
namespace Erdos101.GroupSpan29
open Erdos101.Ordinary29 MeasureTheory Filter Set

variable {Ω Γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddGroup Γ]
  [MeasurableSpace Γ] [AddAction Γ Ω] {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℕ} (O : OrdinaryModel v P) (F : BoundedFrame3.Frame O.layout P k)

/-- Each genuine event sees the linear combination as a single affine function of the slope. -/
theorem affine_on (x : Ω) (hx : BoundedFrame3.Good O.layout x (F.rows x) (fun w => F.read (x,w)))
    {e : ℕ} (he : e ∈ O.layout.event x) (c : Fin k → ℝ) :
    ∃ a b : ℝ, ∀ s, ∑ i, F.rows x (O.layout.edge x e s) i * c i = a + b * O.layout.m x (O.layout.edge x e s) := by
  choose p q h using fun i => (hx.columns i).2 e he
  refine ⟨∑ i, p i * c i, ∑ i, q i * c i, fun s => ?_⟩
  simp_rw [fun i => h i s,add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- At a single sample, vanishing on two distinct slots forces the coefficient to vanish.
A dummy line or an unobserved nominal concurrence is never used. The algebra does not need
a positive lower bound for a determinant, and allows `k = 0`. -/
theorem coeff_eq_zero (x : Ω) (hx : BoundedFrame3.Good O.layout x (F.rows x) (fun w => F.read (x,w)))
    (hp : ∀ i ∈ O.layout.line x, ∃ e ∈ O.layout.event x, ∃ j, O.layout.edge x e j = i)
    {j₁ j₂ : Fin 4} (hlt : j₁ < j₂) (c : Fin k → ℝ)
    (hz₁ : ∀ i ∈ O.layout.line x, O.layout.slot x i = j₁ → ∑ n, F.rows x i n * c n = 0)
    (hz₂ : ∀ i ∈ O.layout.line x, O.layout.slot x i = j₂ → ∑ n, F.rows x i n * c n = 0) : c = 0 := by
  apply hx.unique (fun _ => 0) (d := 0) _ (by intro i _; simp)
  intro i hi
  obtain ⟨e,he,j,rfl⟩ := hp i hi
  obtain ⟨a,b,h⟩ := affine_on O F x hx he c
  let i₁ := O.layout.edge x e j₁
  let i₂ := O.layout.edge x e j₂
  have hz (r : Fin 4) (z : ∀ i ∈ O.layout.line x, O.layout.slot x i = r → ∑ n, F.rows x i n * c n = 0) :
      a+b*O.layout.m x (O.layout.edge x e r) = 0 := (h r).symm.trans
    (z _ (O.layout.live x _ he _) (O.types x _ he _))
  have ha₁ := hz j₁ hz₁
  have ha₂ := hz j₂ hz₂
  have hgap := O.gap x i₁ (O.layout.live x _ he _) i₂ (O.layout.live x _ he _) (by simpa [i₁,i₂,O.types x _ he] using hlt)
  have hdiff : O.layout.m x i₁ ≠ O.layout.m x i₂ := ne_of_lt <| sub_pos.mp (O.gap_pos.trans_le hgap)
  have hmul : b * (O.layout.m x i₁ - O.layout.m x i₂) = 0 := by dsimp [i₁,i₂]; linear_combination ha₁-ha₂
  have hb : b = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hdiff)
  simp only [hb, zero_mul, add_zero] at ha₁ h
  exact ((h j).trans ha₁).symm

/-- Actual two-lane spectrum in the common payload. `groupLaw` of `LaneBoxes16` has
exactly this shape. The observations `read j` only have to match the frame on their own slot. -/
theorem group_detects {T : Type*} [MeasurableSpace T] {A : Fin 4 → Type*}
    [∀ j, MeasurableSpace (A j)] (ν : ∀ j, Measure (A j)) (forget : ∀ j, A j → T) (hforget : ∀ j, Measurable (forget j))
    (row : T → Fin k → ℝ) (hrow : Measurable row) (read : ∀ j, Ω → ℕ → A j)
    (hfull : ∀ j (p : A j → Prop), MeasurableSet {a | p a} → (∀ᵐ a ∂ν j, p a) →
      ∀ᵐ x ∂P, ∀ i ∈ O.layout.line x, O.layout.slot x i = j → p (read j x i))
    (hread : ∀ᵐ x ∂P, ∀ i ∈ O.layout.line x, row (forget _ (read (O.layout.slot x i) x i)) = F.rows x i)
    (hp : ∀ᵐ x ∂P, ∀ i ∈ O.layout.line x, ∃ e ∈ O.layout.event x, ∃ j, O.layout.edge x e j = i)
    (put : Fin 2 → Fin 4) (hlt : put 0 < put 1) :
    ∀ c : Fin k → ℝ, (∀ᵐ t ∂Measure.sum (fun r : Fin 2 => (ν (put r)).map (forget (put r))), ∑ i, row t i * c i = 0) → c = 0 := by
  intro c hz
  have hit (r : Fin 2) : ∀ᵐ x ∂P, ∀ i ∈ O.layout.line x, O.layout.slot x i = put r →
      ∑ n, row (forget (put r) (read (put r) x i)) n * c n = 0 := by
    apply hfull (put r) (fun a => ∑ n, row (forget (put r) a) n * c n = 0)
    · apply measurableSet_eq_fun _ measurable_const
      exact Finset.measurable_sum _ fun i _ => (((measurable_pi_apply i).comp hrow).comp (hforget _)).mul measurable_const
    · exact ae_of_ae_map (hforget _).aemeasurable (Measure.ae_sum_iff.mp hz r)
  obtain ⟨x,hx,hpart,hr,h₁,h₂⟩ := (F.good.and (hp.and (hread.and ((hit 0).and (hit 1))))).exists
  apply coeff_eq_zero O F x hx hpart hlt c
  · intro i hi hs
    have he := hr i hi
    rw [hs] at he
    exact he ▸ h₁ i hi hs
  · intro i hi hs
    have he := hr i hi
    rw [hs] at he
    exact he ▸ h₂ i hi hs

end Erdos101.GroupSpan29
