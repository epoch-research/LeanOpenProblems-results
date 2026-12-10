import Submission.ParamsCore

/-! Cardinalities of configurations and of the minimal configurations. -/

namespace TreeDSS

noncomputable instance nonminConfigFintype (k : ℕ) :
    Fintype {x : Config k // ¬ IsMin k x} := Fintype.ofFinite _

theorem config_card (k : ℕ) : Fintype.card (Config k) = N k := by
  induction k with
  | zero =>
      change Fintype.card Bool = 2
      exact Fintype.card_bool
  | succ k ih =>
      change Fintype.card (Config k × Bool × Config k) = N (k + 1)
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ih, N_succ]
      ring

/-- Partition by whether the left child is minimal.  The root is forced to be false. -/
noncomputable def minConfigSuccEquiv (k : ℕ) :
    MinConfig (k + 1) ≃
      (MinConfig k × Config k) ⊕ ({x : Config k // ¬ IsMin k x} × MinConfig k) := by
  classical
  refine
    { toFun := fun x =>
        if h : IsMin k x.val.1 then
          Sum.inl (⟨x.val.1, h⟩, x.val.2.2)
        else
          Sum.inr (⟨x.val.1, h⟩, ⟨x.val.2.2, x.property.2.resolve_left h⟩)
      invFun := fun x => match x with
        | Sum.inl (l, r) => ⟨(l.val, false, r), rfl, Or.inl l.property⟩
        | Sum.inr (l, r) => ⟨(l.val, false, r.val), rfl, Or.inr r.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨l, b, r⟩, hb, hm⟩
    apply Subtype.ext
    by_cases hl : IsMin k l <;> simp [hl, hb] <;> rfl
  · rintro (⟨l, r⟩ | ⟨l, r⟩) <;> simp [l.property]

theorem minConfig_card (k : ℕ) : Fintype.card (MinConfig k) = p k := by
  classical
  induction k with
  | zero =>
      exact @Fintype.card_subtype_eq Bool false (minConfigFintype 0)
  | succ k ih =>
      rw [Fintype.card_congr (minConfigSuccEquiv k)]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_subtype_compl,
        config_card, ih]
      rw [p_succ]
      simp only [N, Nat.add_sub_cancel_left]
      ring

theorem nonminConfig_card (k : ℕ) :
    Fintype.card {x : Config k // ¬ IsMin k x} = q k := by
  classical
  rw [Fintype.card_subtype_compl, config_card, minConfig_card]
  simp [N]

end TreeDSS
