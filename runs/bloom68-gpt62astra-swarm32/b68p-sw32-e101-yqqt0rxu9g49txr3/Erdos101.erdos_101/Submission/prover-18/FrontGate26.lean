import Submission.NumericalCut1
import Submission.OrdinaryGate25

/-! The front of the finite gate: augment the bounded frame by the physical intercept. -/
noncomputable section
namespace Erdos101.FrontGate26
open MeasureTheory Ordinary29 OrdinaryRows25 WindowClip25 OrdinaryGate25 E101RigidityTarget1

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel (AddMonoidHom.id Plane) P) {k : ℕ}

abbrev raw (g : Ω → ℕ → Fin k → ℝ) (x : Ω) (i : ℕ) : Fin (k+1) → ℝ :=
  Fin.snoc (g x i) (O.layout.b x i)

theorem ae_affineLift (F : BoundedFrame3.Frame O.layout P k) :
    ∀ᵐ x ∂P, AffineLift (geometry O x) (raw O F.rows x ∘ Subtype.val) := by
  refine F.good.mono fun x hx e => ?_
  choose a b hab using fun s => (hx.columns s).2 e e.property
  refine ⟨Fin.snoc a (O.layout.pos x e).2, Fin.snoc b (-(O.layout.pos x e).1), ?_⟩
  intro j
  change raw O F.rows x (O.layout.edge x e j) = _ + O.layout.m x (O.layout.edge x e j) • _
  ext s; refine Fin.lastCases ?_ (fun l => ?_) s
  · simp only [raw, Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h := O.meet x e e.property j
    dsimp [OnLine] at h
    linarith
  · simp only [raw, Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (hab l j).trans (mul_comm (b l) _ |> congrArg (a l + ·))

private theorem numerical_of_complete (q : Ω → ℕ → Fin (k+1) → ℝ) (x : Ω)
    (ha : AffineLift (geometry O x) (q x ∘ Subtype.val)) (hc : Complete O q x) :
    numerical (O.layout.sample x) := by
  intro u d hv
  have hf : Flex (geometry O x) (fun i => (u i, d i)) := by
    intro e; obtain ⟨a,b,he⟩ := hv e
    exact ⟨a,b,fun j => (add_comm _ _).trans (he _ ⟨j,rfl⟩)⟩
  obtain ⟨p,hp⟩ := hc _ hf
  have hs (L : Module.Dual ℝ (Fin (k+1) → ℝ)) :
      scalar (O.layout.sample x) (fun i => L (q x i)) := by
    intro e; obtain ⟨a,b,he⟩ := ha e
    refine ⟨L a,L b,?_⟩; rintro _ ⟨j,rfl⟩
    let i := (geometry O x).lab e j
    change L ((q x ∘ Subtype.val) i) = L a + L b * (geometry O x).m i
    rw [he j, map_add, map_smul, smul_eq_mul, mul_comm ((geometry O x).m i)]
  refine ⟨_,hs p.1,_,hs p.2.2,fun i => ?_⟩
  have h := congrArg Prod.fst (congrFun hp i)
  change p.1 (q x i) + O.layout.m x i * p.2.2 (q x i) = u i at h
  exact h.symm.trans (congrArg (p.1 (q x i) + ·) (mul_comm _ _))

theorem often_not_complete (F : BoundedFrame3.Frame O.layout P k) (hn : ¬ AENumerical O) :
    ∃ᵐ x ∂P, ¬ Complete O (raw O F.rows) x :=
  ((Filter.not_eventually.mp hn).and_eventually (ae_affineLift O F)).mono fun x hx hc =>
    hx.1 (numerical_of_complete O _ x hx.2 hc)

end Erdos101.FrontGate26
