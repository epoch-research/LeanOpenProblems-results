import FormalConjecturesUtil
/-! Finite-arity partition relations via well-founded histories. -/
namespace Erdos595.Partition
open Function Set
universe u
private inductive Term (A C : Type u) [Preorder A] (n : ℕ) : Type u where
  | node (a : A) (p : (Fin n → Iio a) → C) (s : Iio a → Term A C n)
noncomputable section
open Classical in
private def witness {A C X : Type u} [Preorder A] [LinearOrder X] [WellFoundedLT X] [Inhabited X]
    {n : ℕ} (c : (Fin n → X) → X → C)
    (a : A) (p : (Fin n → Iio a) → C) (s : Iio a → X) : X :=
  let W := {x : X | (∀ i, s i < x) ∧ ∀ v, c (s ∘ v) x = p v}
  if h : W.Nonempty then wellFounded_lt.min W h else default
private theorem witness_spec {A C X : Type u} [Preorder A] [LinearOrder X] [WellFoundedLT X]
    [Inhabited X] {n : ℕ} (c : (Fin n → X) → X → C)
    (a : A) (s : Iio a → X) (y : X) (h : ∀ i, s i < y) :
    let t := witness c a (fun v ↦ c (s ∘ v) y) s
    t ≤ y ∧ (∀ i, s i < t) ∧ ∀ v, c (s ∘ v) t = c (s ∘ v) y := by
  classical
  let W := {x : X | (∀ i, s i < x) ∧ ∀ v, c (s ∘ v) x = c (s ∘ v) y}
  have hy : y ∈ W := ⟨h, fun v ↦ rfl⟩
  have hn : W.Nonempty := ⟨y, hy⟩
  have he : witness c a (fun v ↦ c (s ∘ v) y) s = wellFounded_lt.min W hn := by
    change (if h : W.Nonempty then wellFounded_lt.min W h else _) = _
    rw [dif_pos hn]
  dsimp only
  rw [he]
  exact ⟨wellFounded_lt.min_le hy, wellFounded_lt.min_mem W hn⟩
private def eval {A C X : Type u} [Preorder A] [LinearOrder X] [WellFoundedLT X] [Inhabited X]
    {n : ℕ} (c : (Fin n → X) → X → C) : Term A C n → X
  | .node a p s => witness c a p (fun i ↦ eval c (s i))
private structure Box (T : Type u) where
  un : Set T
  deriving Inhabited

theorem focus (A C : Type u) [LinearOrder A] [WellFoundedLT A] (n : ℕ) :
    ∃ (X : Type u) (_ : LinearOrder X) (_ : WellFoundedLT X),
      ∀ c : (Fin n → X) → X → C, ∃ (f : A ↪o X) (d : (Fin n → A) → C),
        ∀ a : A, ∀ v : Fin n → A, (∀ j, v j < a) → c (f ∘ v) (f a) = d v := by
  classical
  let X := Box (Term A C n)
  letI : LinearOrder X := linearOrderOfSTO WellOrderingRel
  letI : WellFoundedLT X := ⟨WellOrderingRel.isWellOrder.wf⟩
  refine ⟨X, inferInstance, inferInstance, ?_⟩
  intro c
  let E : Term A C n → X := eval c
  have hy := cantor_surjective (Box.un ∘ E)
  simp only [Surjective, not_forall, not_exists] at hy
  obtain ⟨z, hz⟩ := hy
  let y : X := ⟨z⟩
  have hy (t : Term A C n) : E t ≠ y := fun h ↦ hz t (congrArg Box.un h)
  let Step (a : A) (s : ∀ j : A, j < a → Term A C n) : Term A C n :=
    Term.node a (fun v ↦ c (fun i ↦ E (s (v i).1 (v i).2)) y) (fun i ↦ s i i.2)
  let seq : A → Term A C n := wellFounded_lt.fix Step
  have seq_eq (a : A) : seq a = Step a (fun j _ ↦ seq j) := wellFounded_lt.fix_eq _ _
  let f : A → X := E ∘ seq
  have heq (a : A) : f a = witness c a (fun v ↦ c (fun j ↦ f (v j)) y) (fun i ↦ f i) := by
    change eval c (seq a) = _
    rw [seq_eq a]
    rfl
  have weak (a : A) : f a < y := by
    induction a using WellFoundedLT.induction with
    | ind a IH =>
      apply lt_of_le_of_ne _ (hy (seq a))
      change f a ≤ y
      rw [heq a]
      exact (witness_spec c a (fun i ↦ f i) y (fun i ↦ IH i i.2)).1
  have hstep (a : A) : (∀ i : Iio a, f i < f a) ∧
      ∀ v : Fin n → Iio a, c (fun j ↦ f (v j)) (f a) = c (fun j ↦ f (v j)) y := by
    rw [heq a]
    exact (witness_spec c a (fun i ↦ f i) y (fun i ↦ weak i)).2
  let e : A ↪o X := OrderEmbedding.ofStrictMono f (fun i j hij ↦ (hstep j).1 ⟨i, hij⟩)
  refine ⟨e, (fun v ↦ c (f ∘ v) y), ?_⟩
  intro a v hv
  exact (hstep a).2 (fun j ↦ ⟨v j, hv j⟩)
theorem erdosRado (B C : Type u) [LinearOrder B] [WellFoundedLT B] (k : ℕ) :
    ∃ (X : Type u) (_ : LinearOrder X) (_ : WellFoundedLT X),
      ∀ c : (Fin k → X) → C, ∃ (e : B ↪o X) (d : C),
        ∀ v : Fin k → B, StrictMono v → c (e ∘ v) = d := by
  induction k with
  | zero =>
    refine ⟨B, inferInstance, inferInstance, fun c ↦ ⟨(OrderIso.refl B).toOrderEmbedding, c Fin.elim0, ?_⟩⟩
    intro v hv
    congr 1
    exact Subsingleton.elim _ _
  | succ n IH =>
    obtain ⟨A, lo, wf, hA⟩ := IH
    letI := lo
    letI := wf
    obtain ⟨X, loX, wfX, hX⟩ := focus A C n
    letI := loX
    letI := wfX
    refine ⟨X, loX, wfX, ?_⟩
    intro c
    let cs : (Fin n → X) → X → C := fun v x ↦ c (Fin.snoc v x)
    obtain ⟨f, d, hd⟩ := hX cs
    obtain ⟨g, b, hb⟩ := hA d
    refine ⟨g.trans f, b, ?_⟩
    intro v hv
    let u : Fin n → B := Fin.init v
    let a := v (Fin.last n)
    have hun : StrictMono u := fun i j hij ↦ hv (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have huv : ∀ i, g (u i) < g a := fun i ↦ g.strictMono (hv (Fin.castSucc_lt_last i))
    have hs := hd (g a) (g ∘ u) huv
    change c _ = _ at hs
    rw [hb u hun] at hs
    convert! hs using 2
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [a]
    · simp [u, Fin.init]
end
end Erdos595.Partition
