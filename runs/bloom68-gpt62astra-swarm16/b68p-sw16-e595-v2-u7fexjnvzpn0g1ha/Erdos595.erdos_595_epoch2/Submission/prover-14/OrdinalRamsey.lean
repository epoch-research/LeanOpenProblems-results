import FormalConjecturesUtil

/-! Large ordinal Ramsey witnesses, by Skolem closure and end-homogeneous sequences. -/
namespace Erdos595
namespace ER
noncomputable section
open Set Function Cardinal
open scoped Cardinal
universe u

private inductive Tree (I C : Type u) (n : ℕ) : Type u where
  | leaf
  | node (lab : (Fin n → I) → C) (br : I → Tree I C n)

private def chooseAfter {I C X : Type u} [LinearOrder X] [Inhabited X] {n : ℕ}
    (d : (Fin n → X) → X → C) (lab : (Fin n → I) → C) (a : I → X) : X :=
  open Classical in
  if h : ∃ y, (∀ j, a j < y) ∧ (∀ p : Fin n → I, d (a ∘ p) y = lab p)
  then h.choose else default

private theorem chooseAfter_spec {I C X : Type u} [LinearOrder X] [Inhabited X] {n : ℕ}
    (d : (Fin n → X) → X → C) (lab : (Fin n → I) → C) (a : I → X)
    (h : ∃ y, (∀ j, a j < y) ∧ (∀ p : Fin n → I, d (a ∘ p) y = lab p)) :
    (∀ j, a j < chooseAfter d lab a) ∧
        (∀ p : Fin n → I, d (a ∘ p) (chooseAfter d lab a) = lab p) := by
  classical
  simp only [chooseAfter, dif_pos h]
  exact h.choose_spec

private def val {I C X : Type u} [LinearOrder X] [Inhabited X] {n : ℕ}
    (d : (Fin n → X) → X → C) : Tree I C n → X :=
  Tree.rec default (fun lab _ ih => chooseAfter d lab ih)

/-- One step of infinitary Erdős--Rado: thin an arbitrary coloring of `(n+1)`-tuples to a
well-ordered subset on which the last argument can always be replaced by a fixed upper bound. -/
theorem endHomogeneous (I C : Type u) [LinearOrder I] [WellFoundedLT I] (n : ℕ) :
    ∃ o : Ordinal.{u}, ∀ d : (Fin n → o.ToType) → o.ToType → C,
      ∃ (g : I ↪o o.ToType) (x : o.ToType), (∀ i, g i < x) ∧
        ∀ (i : I) (p : Fin n → I), (∀ k, p k < i) → d (g ∘ p) (g i) = d (g ∘ p) x := by
  classical
  let T := Tree I C n
  let b : Cardinal.{u} := max ℵ₀ (#T)
  let o := ((2 : Cardinal.{u}) ^ b).ord
  have hg : #T < Order.cof o.ToType := by
    rw [Ordinal.cof_toType]
    exact (le_max_right _ _).trans_lt (Cardinal.lt_cof_ord_power (le_max_left _ _) (by norm_num : (1:Cardinal.{u}) < 2))
  have hN : Nonempty o.ToType := Order.cof_ne_zero_iff.mp (lt_of_le_of_lt (zero_le : 0 ≤ #T) hg).ne'
  letI : Inhabited o.ToType := Classical.inhabited_of_nonempty hN
  refine ⟨o, fun d => ?_⟩
  let v : T → o.ToType := val d
  have hnc : ¬ IsCofinal (range v) := fun h => hg.not_ge ((Order.cof_le h).trans Cardinal.mk_range_le)
  obtain ⟨x, hx'⟩ := not_isCofinal_iff.mp hnc
  have hx (t : T) : v t < x := hx' _ (mem_range_self t)
  let branches (i : I) (s : (j : I) → j < i → T) (j : I) : T :=
    if h : j < i then s j h else Tree.leaf
  let step (i : I) (s : (j : I) → j < i → T) : T :=
    let a := v ∘ branches i s
    .node (fun p => d (a ∘ p) x) (branches i s)
  let t : I → T := wellFounded_lt.fix step
  let f := v ∘ t
  have hstep (i : I) : t i = step i (fun j _ => t j) := WellFounded.fix_eq ..
  let a (i : I) := v ∘ branches i (fun j _ => t j)
  have hf (i : I) : f i = chooseAfter d (fun p => d (a i ∘ p) x) (a i) := by
    dsimp only [f, comp_apply]
    rw [hstep]
    rfl
  have ha {i j : I} (hji : j < i) : a i j = f j := by
    simp [a, branches, hji, f]
  have happ (i : I) : (∀ j, a i j < f i) ∧
      (∀ p : Fin n → I, d (a i ∘ p) (f i) = d (a i ∘ p) x) := by
    rw [hf]
    apply chooseAfter_spec
    exact ⟨x, fun j => hx _, fun p => rfl⟩
  have hmono : StrictMono f := fun j i hij => (ha hij).symm ▸ (happ i).1 j
  refine ⟨OrderEmbedding.ofStrictMono f hmono, x, fun i => hx _, fun i p hp => ?_⟩
  change d (f ∘ p) (f i) = d (f ∘ p) x
  have hap : a i ∘ p = f ∘ p := funext fun k => ha (hp k)
  simpa only [hap] using (happ i).2 p

/-- For every fixed finite dimension, palette, and desired ordinal order type, there is a
Ramsey ordinal for increasing tuples. The palette and desired order type may be infinite. -/
theorem homogeneous (y : Ordinal.{u}) (C : Type u) (n : ℕ) :
    ∃ o : Ordinal.{u}, ∀ d : (Fin n → o.ToType) → C,
      ∃ (g : y.ToType ↪o o.ToType) (color : C),
        ∀ p : Fin n → y.ToType, StrictMono p → d (g ∘ p) = color := by
  induction n with
  | zero =>
    refine ⟨y, fun d => ⟨OrderEmbedding.ofStrictMono id strictMono_id, d Fin.elim0, fun p _ => ?_⟩⟩
    apply congrArg d
    ext i
    exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨o, ho⟩ := endHomogeneous a.ToType C n
    refine ⟨o, fun d => ?_⟩
    obtain ⟨g, x, _, he⟩ := ho fun p z => d (Fin.snoc p z)
    obtain ⟨f, color, hf⟩ := ha fun p => d (Fin.snoc (g ∘ p) x)
    refine ⟨f.trans g, color, fun p hp => ?_⟩
    let q := Fin.init p
    let z := p (Fin.last n)
    have hq : StrictMono q := hp.comp Fin.strictMono_castSucc
    have hz (k : Fin n) : f (q k) < f z := f.strictMono (hp (Fin.castSucc_lt_last k))
    have h1 := he (f z) (f ∘ q) hz
    have h2 := hf q hq
    change d ((g ∘ f) ∘ p) = color
    have hpq : Fin.snoc q z = p := Fin.snoc_init_self p
    rw [← hpq, Fin.comp_snoc]
    exact h1.trans h2
end
end ER
end Erdos595
