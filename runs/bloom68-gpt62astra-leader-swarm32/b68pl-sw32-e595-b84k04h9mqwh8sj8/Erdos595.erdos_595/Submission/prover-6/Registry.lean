import Mathlib

/-! A registry stabilization theorem for color patterns on bundles of branches. -/
noncomputable section

namespace E595Registry
universe u

private def Tests (B K Q : Type u) {I : Type u} [LinearOrder I] [WellFoundedLT I] : I → Type u :=
  WellFounded.fix (C := fun _ => Type u) wellFounded_lt
    (fun i rec => Q × ((j : I) → (hj : j < i) → rec j hj → B → K))

private def testData (B K Q : Type u) {I : Type u} [LinearOrder I] [WellFoundedLT I] (i : I) :
    Tests B K Q i ≃ Q × ((j : I) → j < i → Tests B K Q j → B → K) :=
  Equiv.cast <| by
    conv => lhs; unfold Tests; rw [WellFounded.fix_eq]
    rfl

private structure Stage (E : Type u) where
  val : Set E

private theorem wfSigma {I : Type u} {F : I → Type u} [LinearOrder I] [WellFoundedLT I]
    [∀ i, LinearOrder (F i)] [∀ i, WellFoundedLT (F i)] : WellFoundedLT (Σₗ i, F i) := by
  constructor
  apply WellFounded.intro
  rintro ⟨i,t⟩
  induction i using WellFounded.induction (wellFounded_lt : WellFounded (· < · : I → I → Prop)) with
  | h i ih =>
    induction t using WellFounded.induction (wellFounded_lt : WellFounded (· < · : F i → F i → Prop)) with
    | h t iht =>
      constructor
      rintro ⟨j,s⟩ hs
      obtain hj | ⟨hj, hs⟩ := Sigma.Lex.lt_def.mp hs
      · exact ih j hj s
      · change j = i at hj
        subst j
        exact iht s hs

private theorem stable {E : Type u} {I : Type u} [LinearOrder I] (hinj : ¬Nonempty (I ↪ E))
    (tests : I → Set E) :
    ∃ i, ∀ z ∈ tests i, ∃ j < i, z ∈ tests j := by
  classical
  by_contra! h
  choose z hz hnot using h
  apply hinj
  refine ⟨⟨z, fun i j eq => ?_⟩⟩
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((hnot j i h) (eq ▸ hz i))
  · exact h
  · exact False.elim ((hnot i j h) (eq.symm ▸ hz j))

/-- A calendar of bundle tests independent of the sampled type and color-profile evaluation.
`pick x q` is one row vertex of a trial bundle; `trace w b d` is the trace of sampled vertex
`w` to the row vertex with label `d` of master bundle `b`. -/
theorem exists_registry (A B K Q : Type u) (point : A) (alt : Q → A) :
    ∃ J : Type u, ∃ _ : LinearOrder J, WellFoundedLT J ∧
      ∀ (W : Type u) (trace : W → (J → A) → B → K) (pick : (J → A) → Q → W),
        ∃ (b : J → A) (M : Set W), ∀ q : Q, ∃ (t : J) (x : J → A),
          (∀ s < t, x s = b s) ∧ x t = alt q ∧ b t = point ∧
          (∀ w ∈ M, trace w x = trace w b) ∧
          ∀ d l k, trace (pick x q) b d = k → trace (pick x q) b l = k →
            ∃ w ∈ M, trace w b d = k ∧ trace w b l = k := by
  classical
  let E := B × B × K
  let I := Stage E
  obtain ⟨oi, wi⟩ := exists_wellFoundedLT I
  letI : LinearOrder I := oi
  letI : WellFoundedLT I := wi
  let F : I → Type u := Tests B K Q
  choose ofib wfib using fun i => exists_wellFoundedLT (F i)
  letI : ∀ i, LinearOrder (F i) := ofib
  letI : ∀ i, WellFoundedLT (F i) := wfib
  let data (i : I) : F i ≃ Q × ((j : I) → j < i → F j → B → K) := testData B K Q i
  let J := Σₗ i, F i
  letI : WellFoundedLT J := wfSigma
  refine ⟨J, inferInstance, inferInstance, ?_⟩
  intro W trace pick
  let State := A × (J → A)
  let ask (t : J) := (data t.1 t.2).1
  let pattern (t : J) := (data t.1 t.2).2
  let recPred (t : J) (rec : (s : J) → s < t → State) (x : J → A) :=
    (∀ s (h : s < t), x s = (rec s h).1) ∧ x t = alt (ask t) ∧
      ∀ (j : I) (h : j < t.1) (s : F j),
        trace (pick (rec ⟨j,s⟩ (Sigma.Lex.lt_def.mpr (.inl h))).2 (ask ⟨j,s⟩)) x =
          pattern t j h s
  let step (t : J) (rec : (s : J) → s < t → State) : State :=
    if h : ∃ x, recPred t rec x then (point, h.choose) else (alt (ask t), fun _ => point)
  let play : J → State := WellFounded.fix wellFounded_lt step
  have play_eq (t : J) : play t = step t (fun s _ => play s) :=
    WellFounded.fix_eq wellFounded_lt step t
  let b (t : J) : A := (play t).1
  let x (t : J) : J → A := (play t).2
  let w (t : J) := pick (x t) (ask t)
  let features (i : I) : Set E := {e | ∃ s : F i,
    trace (w ⟨i,s⟩) b e.1 = e.2.2 ∧ trace (w ⟨i,s⟩) b e.2.1 = e.2.2}
  have small : ¬Nonempty (I ↪ E) := fun ⟨f⟩ =>
    Function.cantor_injective (fun s => f ⟨s⟩) (fun _ _ he => congrArg Stage.val (f.injective he))
  obtain ⟨i, hi⟩ := stable small features
  let M : Set W := {v | ∃ (j : I), j < i ∧ ∃ s : F j, w ⟨j,s⟩ = v}
  refine ⟨b, M, ?_⟩
  intro q
  let trueTrace (j : I) (_ : j < i) (s : F j) := trace (w ⟨j,s⟩) b
  let s : F i := (data i).symm (q, trueTrace)
  let t : J := ⟨i,s⟩
  have ht1 : ask t = q := congrArg Prod.fst ((data i).apply_symm_apply _)
  have ht2 : pattern t = trueTrace := congrArg Prod.snd ((data i).apply_symm_apply _)
  have hex : ∃ y, recPred t (fun s _ => play s) y := by
    by_contra h
    have hd : b t = alt (ask t) := by
      change (play t).1 = _
      rw [play_eq]
      dsimp only [step]
      rw [dif_neg h]
    exact h ⟨b, fun _ _ => rfl, hd, fun j h' ss => by rw [ht2]⟩
  have hc : play t = (point,hex.choose) := by
    rw [play_eq]
    dsimp only [step]
    rw [dif_pos hex]
  have hx : x t = hex.choose := congrArg Prod.snd hc
  have hpred : recPred t (fun s _ => play s) (x t) := hx ▸ hex.choose_spec
  refine ⟨t, x t, hpred.1, ht1 ▸ hpred.2.1, congrArg Prod.fst hc, ?_, ?_⟩
  · rintro v ⟨j,hji,ss,rfl⟩
    exact (hpred.2.2 j hji ss).trans (by rw [ht2])
  · intro d l k h1 h2
    have hw : (d,l,k) ∈ features i := by
      refine ⟨s, ?_⟩
      change trace (pick (x t) (ask t)) b d = k ∧ trace (pick (x t) (ask t)) b l = k
      rw [ht1]
      exact ⟨h1,h2⟩
    obtain ⟨j, hji, ss, a, b'⟩ := hi (d,l,k) hw
    exact ⟨_, ⟨j,hji,ss,rfl⟩, a,b'⟩

#print axioms exists_registry
end E595Registry
