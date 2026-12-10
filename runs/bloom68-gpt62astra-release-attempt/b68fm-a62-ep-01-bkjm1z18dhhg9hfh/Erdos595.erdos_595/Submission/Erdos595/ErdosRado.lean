import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Qualitative finite-arity Erdős–Rado

`finite_arity` gives a homogeneous ordered copy of any prescribed well-order.
We use the pair case to find many equally colored neighbors at a shift level.

For the successor step, play against each point `b` of the source. At every
position choose the least strict extension matching the colors of `b` over
all earlier tuples (use a fixed fallback if none exists). The global color
profile determines the play by well-founded induction. If every `b` occurred
in its play, its profile and one occurrence position would encode `b`. Make
the source larger than the set of such pairs and take a `b` missed by its
play. Its earlier points stay strictly below it: `b` itself is an eligible
extension, so the least eligible extension is at most `b`, and cannot equal it.
This gives end-homogeneity without a regularity assumption on the target.
-/

namespace ErdosRado

open Set Cardinal

universe u

noncomputable section

variable {X I C : Type u} {n : ℕ}

section Play

variable [LinearOrder X] [WellFoundedLT X] [LinearOrder I] [WellFoundedLT I] [Nonempty I]

/-- `pick` is total so that plays are defined even after a branch gets stuck. -/
private def pick (s : Set I) : I := by
  classical
  exact if h : s.Nonempty then wellFounded_lt.min s h else Classical.choice inferInstance

private theorem pick_spec {s : Set I} {b : I} (hb : b ∈ s) :
    pick s ∈ s ∧ pick s ≤ b := by
  classical
  rw [pick, dif_pos (Set.nonempty_of_mem hb)]
  exact ⟨wellFounded_lt.min_mem _ _, wellFounded_lt.min_le hb⟩

variable (col : (Fin n → I) → I → C)

/-- Candidates extend the play strictly and realize the specified colors. -/
private def candidates {P : Type u} (p : P → I) (d : (Fin n → P) → C) : Set I :=
  {b | (∀ j, p j < b) ∧ ∀ a, col (p ∘ a) b = d a}

/-- Play against the point `b`, copying its colors at each stage. -/
private def play (b : I) : X → I :=
  wellFounded_lt.fix fun i prev =>
    let p : Set.Iio i → I := fun j => prev j.val j.property
    pick (candidates col p (fun a => col (p ∘ a) b))

/-- One global profile records the colors of `b` over its whole play. -/
private def profile (b : I) (a : Fin n → X) : C :=
  col (fun k => play col b (a k)) b

private theorem play_eq (b : I) (i : X) :
    play col b i = pick (candidates col (fun j : Set.Iio i => play col b j.val)
      (fun a => profile col b (fun k => (a k).val))) :=
  WellFounded.fix_eq ..

/-- The profile determines the play, including what happens at limit positions. -/
private theorem play_congr {b b' : I} (h : profile (X := X) col b = profile col b') (i : X) :
    play col b i = play col b' i := by
  induction i using (wellFounded_lt (α := X)).induction with
  | h i ih =>
    have hp : (fun j : Set.Iio i => play col b j.val) = (fun j => play col b' j.val) :=
      funext fun j => ih j.val j.property
    rw [play_eq col b i, play_eq col b' i, hp, h]

private theorem exists_missed (hsize : #(((Fin n → X) → C) × X) < #I) :
    ∃ b : I, ∀ i : X, play col b i ≠ b := by
  classical
  by_contra! hit
  choose j hj using hit
  have inj : Function.Injective (fun b : I => (profile (X := X) col b, j b)) := by
    intro b b' he
    have hc : profile (X := X) col b = profile col b' := congrArg Prod.fst he
    have hi : j b = j b' := congrArg Prod.snd he
    exact (hj b).symm.trans ((play_congr col hc (j b)).trans (hi ▸ hj b'))
  exact hsize.not_ge (Cardinal.mk_le_of_injective inj)

end Play

/-- **End-homogeneous sequence lemma.** On an ordered copy of `X`, the color of
an earlier tuple extended by one point depends only on the earlier tuple. -/
theorem endHomogeneous [LinearOrder X] [WellFoundedLT X] [LinearOrder I] [WellFoundedLT I]
    (hsize : #(((Fin n → X) → C) × X) < #I) (col : (Fin n → I) → I → C) :
    ∃ (e : X ↪o I) (d : (Fin n → X) → C),
      ∀ (a : Fin n → X) (i : X), (∀ k, a k < i) → col (fun k => e (a k)) (e i) = d a := by
  classical
  have : Nonempty I := Cardinal.mk_ne_zero_iff.mp (lt_of_le_of_lt zero_le hsize).ne'
  obtain ⟨b, hb⟩ := exists_missed col hsize
  let f : X → I := play col b
  let d : (Fin n → X) → C := profile col b
  let S (i : X) := candidates col (fun j : Set.Iio i => f j.val)
    (fun a => d (fun k => (a k).val))
  have hf (i : X) : f i = pick (S i) := play_eq col b i
  have good (i : X) : f i < b ∧ f i ∈ S i := by
    induction i using (wellFounded_lt (α := X)).induction with
    | h i ih =>
      have hmem : b ∈ S i := ⟨fun j => (ih j.val j.property).1, fun _ => rfl⟩
      obtain ⟨hmem', hle⟩ := pick_spec hmem
      rw [← hf i] at hmem' hle
      exact ⟨lt_of_le_of_ne hle (hb i), hmem'⟩
  have hm : StrictMono f := fun i j hij => (good j).2.1 ⟨i, hij⟩
  refine ⟨OrderEmbedding.ofStrictMono f hm, d, fun a i ha => ?_⟩
  exact (good i).2.2 (fun k => ⟨a k, ha k⟩)

/-- Auxiliary version in which colors are supplied on all tuples but tested
only on increasing ones. This lets the one-step lemma append any last point. -/
private theorem allTuples (C X : Type u) [LinearOrder X] [WellFoundedLT X] (n : ℕ) :
    ∃ o : Ordinal.{u}, ∀ col : (Fin n → o.ToType) → C,
      ∃ (e : X ↪o o.ToType) (b : C), ∀ a : Fin n ↪o X, col (fun k => e (a k)) = b := by
  induction n with
  | zero =>
    let o := Ordinal.type (α := X) (· < ·)
    obtain ⟨g⟩ : Nonempty (X ≤i o.ToType) := Ordinal.type_le_iff.mp (by
      rw [Ordinal.type_toType])
    refine ⟨o, fun col => ⟨g.toOrderEmbedding, col Fin.elim0, fun _ => ?_⟩⟩
    exact congrArg col (funext fun k => k.elim0)
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    let T := ((Fin n → q.ToType) → C) × q.ToType
    let o := (Order.succ (#T)).ord
    refine ⟨o, fun col => ?_⟩
    have hsize : #T < #o.ToType := by
      simpa only [o, Cardinal.mk_ord_toType] using Order.lt_succ (#T)
    obtain ⟨g, d, hd⟩ := endHomogeneous (X := q.ToType) (I := o.ToType) (n := n) (C := C)
      hsize (fun a i => col (Fin.snoc a i))
    obtain ⟨f, b, hb⟩ := hq d
    refine ⟨f.trans g, b, fun a => ?_⟩
    let t : Fin n ↪o X := Fin.castSuccOrderEmb.trans a
    have hlt (k : Fin n) : f (t k) < f (a (Fin.last n)) :=
      f.strictMono (a.strictMono k.castSucc_lt_last)
    have step := hd (fun k => f (t k)) (f (a (Fin.last n))) hlt
    have hsnoc : Fin.snoc (fun k => g (f (t k))) (g (f (a (Fin.last n)))) =
        (fun k => (f.trans g) (a k)) := Fin.snoc_init_self (fun k => g (f (a k)))
    exact ((congrArg col hsnoc).symm.trans step).trans (hb t)

/-- **Qualitative finite-arity Erdős–Rado.** For every type of colors `C` and
target well-order `X`, a sufficiently large ordinal has a homogeneous ordered
copy of `X` for every `C`-coloring of its increasing `n`-tuples. -/
theorem finite_arity (C X : Type u) [Nonempty C] [LinearOrder X] [WellFoundedLT X] (n : ℕ) :
    ∃ I : Ordinal.{u}, ∀ col : (Fin n ↪o I.ToType) → C,
      ∃ (e : X ↪o I.ToType) (b : C), ∀ a : Fin n ↪o X, col (a.trans e) = b := by
  classical
  obtain ⟨I, hI⟩ := allTuples C X n
  refine ⟨I, fun col => ?_⟩
  let col' (f : Fin n → I.ToType) : C :=
    if h : StrictMono f then col (.ofStrictMono f h) else Classical.choice inferInstance
  obtain ⟨e, b, he⟩ := hI col'
  refine ⟨e, b, fun a => ?_⟩
  have hm : StrictMono (fun k => e (a k)) := e.strictMono.comp a.strictMono
  have hae : OrderEmbedding.ofStrictMono (fun k => e (a k)) hm = a.trans e := by ext; rfl
  simpa only [col', dif_pos hm, hae] using he a

end

end ErdosRado
