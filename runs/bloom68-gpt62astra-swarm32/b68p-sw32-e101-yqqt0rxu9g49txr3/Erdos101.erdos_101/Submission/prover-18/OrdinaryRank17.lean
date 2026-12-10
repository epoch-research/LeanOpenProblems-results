import Submission.OrdinaryBasis17

/-! # A deterministic positive rank on the stationary ergodic ordinary model
-/

namespace Erdos101.OrdinaryBasis

open Set Filter MeasureTheory Module Ordinary29
noncomputable section

variable {Ω Γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω] {v : Γ →+ Plane}
  {P : Measure Ω} [IsProbabilityMeasure P] (M : OrdinaryModel v P)

theorem two_le_of_event (x : Ω) (e : M.layout.event x)
    (hfinite : FiniteDimensional ℝ (actualSpace M.layout x)) :
    2 ≤ finrank ℝ (actualSpace M.layout x) := by
  let oneF : actualSpace M.layout x := ⟨fun _ => 1, fun _ => ⟨1,0,fun _ _ => by simp⟩⟩
  let mF : actualSpace M.layout x := ⟨fun i => M.layout.m x i, fun _ => ⟨0,1,fun _ _ => by simp; rfl⟩⟩
  let l (k : Fin 4) := (M.layout.sample x).edge e k
  let F : Fin 2 → actualSpace M.layout x := ![mF,oneF]
  have h₁ : oneF ≠ 0 := fun h => one_ne_zero (congrArg (fun z : actualSpace M.layout x =>
    (z : M.layout.line x → ℝ) (l 0)) h)
  have hI : LinearIndependent ℝ F := by
    refine linearIndependent_fin2.mpr ⟨h₁, ?_⟩
    intro a h
    have heq (k : Fin 4) : a = M.layout.m x (M.layout.edge x e k) := by
      simpa only [F,Matrix.cons_val_one,Matrix.cons_val_zero,oneF,mF,l,Layout.sample,Submodule.coe_smul,
        Pi.smul_apply,smul_eq_mul,mul_one] using
        congrArg (fun z : actualSpace M.layout x => (z : M.layout.line x → ℝ) (l k)) h
    exact (slope_one_ne_zero M x e e.property) ((heq 1).symm.trans (heq 0))
  simpa using hI.fintype_card_le_finrank

theorem frequently_nonempty_cell : ∃ᵐ x ∂P, (M.layout.cell x).Nonempty := by
  intro hn
  have hzero : (fun x => ((M.layout.cell x).card : ℝ)) =ᵐ[P] 0 := hn.mono fun x hx => by
    change ((M.layout.cell x).card : ℝ) = 0
    rw [Finset.not_nonempty_iff_eq_empty.mp hx]; simp
  exact M.positive_cell.ne' (integral_eq_zero_of_ae hzero)

theorem exists_actualRank [ErgodicVAdd Γ Ω P]
    (hfinite : ∀ᵐ x ∂P, FiniteDimensional ℝ (actualSpace M.layout x)) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ᵐ x ∂P, x ∈ actualRank M.layout d := by
  have ex : ∃ d, ∃ᵐ x ∂P, x ∈ actualRank M.layout d := by
    by_contra hn
    push Not at hn
    have h := ae_all_iff.mpr hn
    obtain ⟨x,ha,hf⟩ := (h.and hfinite).exists
    exact ha _ ⟨hf,rfl⟩
  obtain ⟨d,hd⟩ := ex
  have hconst : EventuallyConst (actualRank M.layout d) (ae P) :=
    ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G:=Γ) (measurableSet_actualRank M.layout d)
      (fun g => .of_forall (fun x => propext (actualRank_move_iff M d g x)))
  have hc := (eventuallyConst_set.mp hconst).resolve_right hd
  obtain ⟨x, ⟨e, he⟩, hx⟩ := ((frequently_nonempty_cell M).and_eventually hc).exists
  have he' : e ∈ M.layout.event x := (M.layout.mem_cell.mp he).1
  exact ⟨d,hx.2 ▸ two_le_of_event M x ⟨e,he'⟩ hx.1,hc⟩

theorem exists_ae_covariant_full_basis [ErgodicVAdd Γ Ω P]
    (hfinite : ∀ᵐ x ∂P, FiniteDimensional ℝ (actualSpace M.layout x)) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ Q : Ω → Fin d → ℕ → ℝ, Measurable Q ∧
      (∀ᵐ x ∂P, BasisAt M.layout x (Q x)) ∧
      (∀ x j i, i ∉ M.layout.line x → Q x j i = 0) ∧
      ∀ g x, ∃ A : Matrix.GeneralLinearGroup (Fin d) ℝ,
        (Matrix.of (Q (g +ᵥ x))).submatrix id (M.lineMove.perm g x) = A.val * Matrix.of (Q x) := by
  obtain ⟨d,hd,hD⟩ := exists_actualRank M hfinite
  obtain ⟨Q,hQ,hB,hInactive,-,hmove⟩ := exists_measurable_covariant_basisRows M d
  exact ⟨d,hd,Q,hQ,hD.mono hB,hInactive,hmove⟩

end
end Erdos101.OrdinaryBasis
