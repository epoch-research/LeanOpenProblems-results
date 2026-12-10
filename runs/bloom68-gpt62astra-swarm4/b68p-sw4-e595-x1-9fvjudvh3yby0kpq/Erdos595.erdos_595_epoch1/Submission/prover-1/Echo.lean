import Submission.EchoDefs

/-! # Reflection of histories on a comb

At each first divergence we retain a pool of lifts, one for every possible
response to all earlier retained lifts. The indexing types of these pools
are defined by recursion on levels *before* the branch alphabet is chosen.
The alphabet is a well-founded tree type, allowing one new symbol to dominate
all choices made at a given stage.
-/

namespace E595
namespace Echo

open Set

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

abbrev Pred (i : I) := { j : I // j < i }

/-- A code for the membership and colors seen by each of the earlier pools. -/
noncomputable def Sig : I → Type :=
  wellFounded_lt.fix (C := fun _ : I => Type) fun i rec =>
    (j : Pred i) → Prop × (rec j j.2 → ℕ)

theorem sig_eq (i : I) : Sig i = ((j : Pred i) → Prop × (Sig j.val → ℕ)) :=
  wellFounded_lt.fix_eq _ _

noncomputable def pack (i : I) : ((j : Pred i) → Prop × (Sig j.val → ℕ)) ≃ Sig i :=
  Equiv.cast (sig_eq i).symm

abbrev H (i : I) := (j : Pred i) → Set (Sig j.val)

def cut {j i : I} (h : j < i) (g : H i) : H j :=
  fun k => g ⟨k, k.2.trans h⟩

/-- Well-founded symbols with branching wide enough for the prescribed
history and profile codes. No cardinal regularity assumption is needed. -/
inductive Letter (I : Type) [LinearOrder I] [WellFoundedLT I] where
  | base
  | cap : (I → Letter I) → Letter I
  | bound (i : I) : (H i → Set (Sig i) → Letter I) → Letter I

inductive Child : Letter I → Letter I → Prop where
  | cap (s : I → Letter I) (j : I) : Child (s j) (.cap s)
  | bound (i : I) (s : H i → Set (Sig i) → Letter I) (h : H i) (v : Set (Sig i)) :
    Child (s h v) (.bound i s)

theorem wfChild : WellFounded (Child (I := I)) := by
  constructor
  intro a
  induction a with
  | base => exact Acc.intro _ fun _ h => by cases h
  | cap f ih => exact Acc.intro _ fun _ h => by cases h with | cap _ j => exact ih j
  | bound i f ih => exact Acc.intro _ fun _ h => by cases h with | bound _ _ g v => exact ih g v

abbrev Branch (I : Type) [LinearOrder I] [WellFoundedLT I] := I → Letter I
abbrev Below (x y : Branch I) : Prop := Relation.TransGen Child (.cap x) (.cap y)
abbrev Vertex (I : Type) [LinearOrder I] [WellFoundedLT I] := Σ x : Branch I, Hist Below x
abbrev Pool (i : I) := Σ x : Branch I, Sig i → Hist Below x
abbrev Coloring (I : Type) [LinearOrder I] [WellFoundedLT I] := Vertex I → Vertex I → ℕ

private noncomputable def prof (c : Coloring I) {i : I} (ps : (j : Pred i) → Pool j.val)
    (v : Vertex I) : Sig i :=
  pack i fun j => ((ps j).1 ∈ v.2.val, fun t => c ⟨(ps j).1, (ps j).2 t⟩ v)

private def kinds (c : Coloring I) {i : I} (ps : (j : Pred i) → Pool j.val)
    (x : Branch I) : Set (Sig i) :=
  {t | ∃ A : Hist Below x, prof c ps ⟨x,A⟩ = t}

private noncomputable def store (c : Coloring I) {i : I} (ps : (j : Pred i) → Pool j.val)
    (x : Branch I) (t : Sig i) : Hist Below x := by
  classical
  exact if h : t ∈ kinds c ps x then h.choose else ⟨∅, by simp⟩

private theorem store_eq (c : Coloring I) {i : I} (ps : (j : Pred i) → Pool j.val)
    (x : Branch I) {t : Sig i} (h : t ∈ kinds c ps x) :
    prof c ps ⟨x, store c ps x t⟩ = t := by
  classical
  simpa only [store, dif_pos h] using h.choose_spec

private abbrev State (i : I) := Letter I × (H i → Set (Sig i) → Pool i)
private abbrev Prev (i : I) := ∀ j < i, State j

private def past {i : I} (p : Prev i) (g : H i) (j : Pred i) : Pool j.val :=
  (p j j.2).2 (cut j.2 g) (g j)

private def Fits (c : Coloring I) (i : I) (p : Prev i) (g : H i) (v : Set (Sig i))
    (x : Branch I) : Prop :=
  (∀ j (h : j < i), x j = (p j h).1) ∧ kinds c (past p g) x = v

private noncomputable def pick (c : Coloring I) (i : I) (p : Prev i) (g : H i)
    (v : Set (Sig i)) : Branch I := by
  classical
  exact if h : ∃ x, Fits c i p g v x then h.choose else fun _ => .base

private theorem pick_fits (c : Coloring I) (i : I) (p : Prev i) (g : H i) (v : Set (Sig i))
    (h : ∃ x, Fits c i p g v x) : Fits c i p g v (pick c i p g v) := by
  classical
  simpa only [pick, dif_pos h] using h.choose_spec

private noncomputable def step (c : Coloring I) (i : I) (p : Prev i) : State i :=
  ⟨.bound i (fun g v => .cap (pick c i p g v)),
    fun g v => ⟨pick c i p g v, store c (past p g) (pick c i p g v)⟩⟩

private noncomputable def strat (c : Coloring I) : (i : I) → State i :=
  wellFounded_lt.fix (step c)

private theorem strat_eq (c : Coloring I) (i : I) : strat c i = step c i (fun j _ => strat c j) :=
  wellFounded_lt.fix_eq _ _

private noncomputable def spine (c : Coloring I) (i : I) : Letter I := (strat c i).1

private noncomputable def target (c : Coloring I) : (i : I) → Set (Sig i) :=
  wellFounded_lt.fix fun i prev =>
    kinds c (past (fun j _ => strat c j) (fun j : Pred i => prev j j.2)) (spine c)

private theorem target_eq (c : Coloring I) (i : I) : target c i =
    kinds c (past (fun j _ => strat c j) (fun j : Pred i => target c j)) (spine c) :=
  wellFounded_lt.fix_eq _ _

private noncomputable def pool (c : Coloring I) (i : I) : Pool i :=
  (strat c i).2 (fun j => target c j) (target c i)

private theorem pool_fits (c : Coloring I) (i : I) :
    Fits c i (fun j _ => strat c j) (fun j => target c j) (target c i) (pool c i).1 := by
  have hh : ∃ x, Fits c i (fun j _ => strat c j) (fun j => target c j) (target c i) x :=
    ⟨spine c, fun _ _ => rfl, (target_eq c i).symm⟩
  unfold pool
  rw [strat_eq c i]
  exact pick_fits c i _ _ _ hh

private theorem pool_prof (c : Coloring I) (i : I) {t : Sig i} (h : t ∈ target c i) :
    prof c (fun j : Pred i => pool c j) ⟨(pool c i).1,(pool c i).2 t⟩ = t := by
  have hh : t ∈ kinds c (fun j : Pred i => pool c j) (pool c i).1 := (pool_fits c i).2.symm ▸ h
  unfold pool at hh ⊢
  rw [strat_eq c i] at hh ⊢
  exact store_eq c _ _ hh

private theorem cap_child_spine (c : Coloring I) (i : I) :
    Child (.cap (pool c i).1) (spine c i) := by
  unfold pool spine
  rw [strat_eq c i]
  exact Child.bound i (fun g v => Letter.cap (pick c i (fun j _ => strat c j) g v)) (fun j => target c j) (target c i)

/-- First differing level, with an arbitrary diagonal value. -/
private noncomputable def delta [Nonempty I] (x y : Branch I) : I := by
  classical
  exact if h : {j | x j ≠ y j}.Nonempty then wellFounded_lt.min _ h
    else Classical.choice inferInstance

private theorem delta_eq [Nonempty I] {x y : Branch I} {i : I}
    (hp : ∀ j < i, x j = y j) (hi : x i ≠ y i) : delta x y = i := by
  classical
  have h : {j | x j ≠ y j}.Nonempty := ⟨i, hi⟩
  rw [delta, dif_pos h]
  exact wellFounded_lt.min_eq_of_forall_not_lt hi (fun j hj hji => hj (hp j hji))

private theorem reflect [Nonempty I] (c : Coloring I) :
    ∃ (z : Branch I) (e : I → Branch I) (hz : ∀ i, Below (e i) z),
      (∀ i j, i < j → Below (e i) (e j)) ∧ (∀ i, delta (e i) z = i) ∧
      (∀ i j, i < j → delta (e i) (e j) = i) ∧
      ∃ A : (i : I) → Set I → Hist Below (e i),
        (∀ i M k, k < i → (e k ∈ (A i M).val ↔ k ∈ M)) ∧
        (∀ k i, k < i → ∀ N M : Set I,
          c ⟨e k,A k N⟩ ⟨e i,A i M⟩ = c ⟨e k,A k N⟩
            ⟨z, ⟨e '' M, fun _ ⟨j,_,h⟩ => h ▸ hz j⟩⟩) := by
  classical
  let z := spine c
  let e (i : I) := (pool c i).1
  have hp (i j : I) (hj : j < i) : e i j = z j := (pool_fits c i).1 j hj
  have hc (i : I) : Child (.cap (e i)) (z i) := cap_child_spine c i
  have hn (i : I) : e i i ≠ z i := by
    have hs : Relation.TransGen Child (e i i) (z i) :=
      (Relation.TransGen.single (Child.cap (e i) i)).tail (hc i)
    intro hh
    rw [hh] at hs
    exact wfChild.transGen.irrefl.irrefl _ hs
  have hz (i : I) : Below (e i) z := (Relation.TransGen.single (hc i)).tail (.cap z i)
  have he (i j : I) (hij : i < j) : Below (e i) (e j) := by
    apply (Relation.TransGen.single (hc i)).tail
    rw [← hp j i hij]
    exact .cap (e j) i
  have hinj : Function.Injective e := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hji
    · have hh := he i j hij
      rw [h] at hh
      exact (wfChild.transGen.irrefl.irrefl _ hh).elim
    · exact hij
    · have hh := he j i hji
      rw [h] at hh
      exact (wfChild.transGen.irrefl.irrefl _ hh).elim
  refine ⟨z,e,hz,he,fun i => delta_eq (hp i) (hn i), ?_, ?_⟩
  · intro i j hij
    apply delta_eq (fun k hk => (hp i k hk).trans (hp j k (hk.trans hij)).symm)
    simpa only [hp j i hij] using hn i
  let Z (M : Set I) : Vertex I := ⟨z, ⟨e '' M, fun _ ⟨j,_,h⟩ => h ▸ hz j⟩⟩
  let R (i : I) (M : Set I) : Sig i := prof c (fun j : Pred i => pool c j) (Z M)
  let A (i : I) (M : Set I) : Hist Below (e i) := (pool c i).2 (R i M)
  have pr (i : I) (M : Set I) : prof c (fun j : Pred i => pool c j) ⟨e i,A i M⟩ = R i M := by
    apply pool_prof
    rw [target_eq c i]
    exact ⟨(Z M).2,rfl⟩
  refine ⟨A, ?_, ?_⟩
  · intro i M k hki
    have H := congrArg Prod.fst (congrFun ((pack i).injective (pr i M)) ⟨k,hki⟩)
    change (e k ∈ (A i M).val) = (e k ∈ e '' M) at H
    rw [H]
    exact hinj.mem_set_image
  · intro k i hki N M
    exact congrFun (congrArg Prod.snd (congrFun ((pack i).injective (pr i M)) ⟨k,hki⟩)) (R k N)

end Echo

/-- Branches with history pools reflecting all designated master responses. -/
theorem existsEchoComb (I : Type) [LinearOrder I] [WellFoundedLT I] [Nonempty I] :
    Nonempty (EchoComb I) := by
  refine ⟨⟨Echo.Branch I, Echo.Below, fun _ _ _ => Relation.TransGen.trans,
    fun _ => Echo.wfChild.transGen.irrefl.irrefl _, Echo.delta, Echo.reflect⟩⟩

end E595
