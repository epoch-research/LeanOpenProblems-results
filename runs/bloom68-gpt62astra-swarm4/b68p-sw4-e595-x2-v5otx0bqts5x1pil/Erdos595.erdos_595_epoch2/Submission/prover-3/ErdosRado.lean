import FormalConjecturesUtil

namespace Erdos595.Partition
open Function Cardinal Set Order
universe u

private inductive Terms (I C : Type u) (k : ℕ) : Type u where
  | base
  | node (f : I → Terms I C k) (q : (Fin k → I) → C)

private noncomputable def SourceCard (I C : Type u) (k : ℕ) : Cardinal.{u} :=
  Order.succ (max ℵ₀ #(Terms I C k))

private abbrev Source (I C : Type u) (k : ℕ) :=
  (SourceCard I C k).ord.ToType

private theorem bounded {I C : Type u} {k : ℕ} (e : Terms I C k → Source I C k) :
    ∃ p, ∀ a, e a < p := by
  have hc : ¬ IsCofinal (range e) := by
    intro h
    have hh := (Order.cof_le h).trans (Cardinal.mk_range_le : #(range e) ≤ #(Terms I C k))
    rw [Ordinal.cof_toType, SourceCard, (Cardinal.isRegular_succ (le_max_left ℵ₀ #(Terms I C k))).cof_ord] at hh
    exact ((lt_succ _).not_ge (hh.trans (le_max_right _ _)))
  obtain ⟨p, hp⟩ := not_isCofinal_iff.mp hc
  exact ⟨p, fun a ↦ hp _ (mem_range_self a)⟩

private noncomputable def defaultSource {I C : Type u} {k : ℕ} : Source I C k := by
  apply Classical.choice
  apply not_isEmpty_iff.mp
  rw [Ordinal.isEmpty_toType_iff]
  apply ne_of_gt
  exact Cardinal.ord_pos.mpr ((lt_succ _).trans_le' zero_le)

private noncomputable def chooseNext {I C X : Type u} [LT X] {k : ℕ}
    (z : X) (color : (Fin (k+1) → X) → C) (f : I → X) (q : (Fin k → I) → C) : X := by
  classical
  exact if h : ∃ x, (∀ i, f i < x) ∧ ∀ j, color (Fin.snoc (f ∘ j) x) = q j then
    Classical.choose h else z

private theorem chooseNext_spec {I C X : Type u} [LT X] {k : ℕ}
    (z : X) (color : (Fin (k+1) → X) → C) (f : I → X) (q : (Fin k → I) → C)
    (h : ∃ x, (∀ i, f i < x) ∧ ∀ j, color (Fin.snoc (f ∘ j) x) = q j) :
    (∀ i, f i < chooseNext z color f q) ∧
     ∀ j, color (Fin.snoc (f ∘ j) (chooseNext z color f q)) = q j := by
  simpa only [chooseNext, dif_pos h] using Classical.choose_spec h

private noncomputable def evalTerm {I C X : Type u} [LT X] {k : ℕ} (z : X)
    (color : (Fin (k+1) → X) → C) : Terms I C k → X :=
  Terms.rec z fun _ q ef ↦ chooseNext z color ef q

private noncomputable def buildTerm {I C X : Type u} [LinearOrder I] [WellFoundedLT I] {k : ℕ}
    (e : Terms I C k → X) (p : X) (color : (Fin (k+1) → X) → C) : I → Terms I C k :=
  wellFounded_lt.fix fun i prev ↦
    let f := fun b ↦ if h : b < i then prev b h else Terms.base
    Terms.node f (fun d ↦ color (Fin.snoc (e ∘ f ∘ d) p))

private theorem buildTerm_eq {I C X : Type u} [LinearOrder I] [WellFoundedLT I] {k : ℕ}
    (e : Terms I C k → X) (p : X) (color : (Fin (k+1) → X) → C) (i : I) :
    buildTerm e p color i =
      let f := fun b ↦ if b < i then buildTerm e p color b else Terms.base
      Terms.node f (fun d ↦ color (Fin.snoc (e ∘ f ∘ d) p)) := by
  rw [buildTerm, WellFounded.fix_eq]; congr

private theorem endHomogeneous (I C : Type u) [LinearOrder I] [WellFoundedLT I] (k : ℕ)
    (color : (Fin (k+1) → Source I C k) → C) :
    ∃ g : I ↪o Source I C k, ∃ q : (Fin k → I) → C,
       ∀ s : Fin (k+1) → I, StrictMono s → color (g ∘ s) = q (Fin.init s) := by
  let z : Source I C k := defaultSource
  let e : Terms I C k → Source I C k := evalTerm z color
  choose p hp using bounded e
  let t := buildTerm e p color
  let x := e ∘ t
  let f := fun (i b : I) ↦ if b < i then t b else Terms.base
  have hx (i : I) :
      (∀ b, e (f i b) < x i) ∧ (∀ d : Fin k → I,
         color (Fin.snoc ((e ∘ f i) ∘ d) (x i)) = color (Fin.snoc ((e ∘ f i) ∘ d) p)) := by
    have heq (i : I) : x i = chooseNext z color (e ∘ f i)
        (fun d ↦ color (Fin.snoc (((e ∘ f i) ∘ d)) p)) := by
      change e (buildTerm e p color i) = _
      rw [buildTerm_eq]; rfl
    rw [heq]
    apply chooseNext_spec
    exact ⟨p, fun b ↦ hp _, fun _ ↦ rfl⟩
  have hmono : StrictMono x := by
    intro a b h
    simpa only [f, if_pos h, x, Function.comp_apply] using (hx b).1 a
  refine ⟨OrderEmbedding.ofStrictMono x hmono, fun d ↦ color (Fin.snoc (x ∘ d) p), ?_⟩
  intro s hs
  let i := s (Fin.last k)
  have hpre : (e ∘ f i) ∘ Fin.init s = x ∘ Fin.init s := by
    funext a
    have h : Fin.init s a < i := hs (Fin.castSucc_lt_last a)
    simp only [Function.comp_apply, f, if_pos h, x]
  have he := (hx i).2 (Fin.init s)
  rw [hpre] at he
  convert he using 2
  ext a
  refine Fin.lastCases ?_ (fun j ↦ ?_) a
  · simp [i]
  · simp [Fin.init]

/-- Erdős--Rado with no prescribed upper bound. -/
theorem erdosRado (k : ℕ) (I C : Type u) [LinearOrder I] [WellFoundedLT I] :
    ∃ (X : Type u) (_ : LinearOrder X) (_ : WellFoundedLT X),
     ∀ c : (Fin k → X) → C, ∃ g : I ↪o X, ∃ b : C,
       ∀ s : Fin k → I, StrictMono s → c (g ∘ s) = b := by
  induction k with
  | zero =>
    refine ⟨I, inferInstance, inferInstance, fun c ↦ ⟨OrderEmbedding.ofStrictMono id strictMono_id, c Fin.elim0, ?_⟩⟩
    intro s hs; exact congrArg c (Subsingleton.elim _ _)
  | succ k ih =>
    obtain ⟨Y, lo, wf, hY⟩ := ih
    refine ⟨Source Y C k, inferInstance, inferInstance, ?_⟩
    intro c
    obtain ⟨g, q, hg⟩ := endHomogeneous Y C k c
    obtain ⟨d, b, hd⟩ := hY q
    refine ⟨d.trans g, b, ?_⟩
    intro s hs
    change c (g ∘ (d ∘ s)) = b
    rw [hg _ (d.strictMono.comp hs)]
    apply hd (Fin.init s)
    exact hs.comp Fin.strictMono_castSucc

end Erdos595.Partition
