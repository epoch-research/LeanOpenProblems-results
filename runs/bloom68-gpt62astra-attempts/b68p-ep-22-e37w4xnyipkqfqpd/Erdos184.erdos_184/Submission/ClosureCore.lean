import Submission.LiftCycle
import Submission.PartOps

/-! # List paths, closing cycles, and the path-partition interface for parent closure -/

namespace EG.Closure
open Finset

noncomputable section
variable {V : Type*}

open Classical in
/-- The edges of `E` with both endpoints in `Q`. No finiteness of `V` is needed. -/
def within (E : Edges V) (Q : Finset V) : Edges V := E.filter (Lift.Internal Q)

@[simp] theorem mem_within {E : Edges V} {Q : Finset V} {x y : V} :
    s(x,y) ∈ within E Q ↔ s(x,y) ∈ E ∧ x ∈ Q ∧ y ∈ Q := by
  simp [within]

theorem within_sub (E : Edges V) (Q : Finset V) : within E Q ⊆ E := by classical exact filter_subset ..

theorem within_mono {E F : Edges V} {Q T : Finset V} (he : E ⊆ F) (hv : Q ⊆ T) :
    within E Q ⊆ within F T := by
  classical
  intro e h; obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨he h₁,h₂.mono hv⟩

theorem within_disjoint {E F : Edges V} {Q T : Finset V} (h : Disjoint Q T) :
    Disjoint (within E Q) (within F T) := by
  apply disjoint_left.mpr
  intro e; induction e using Sym2.ind with | _ x y =>
    exact fun he hf => disjoint_left.mp h (mem_within.mp he).2.1 (mem_within.mp hf).2.1

variable [DecidableEq V]

theorem path_sub_within {E : Edges V} {T : Finset V} {a b : V} {l : List V}
    (p : PathIn E T a b l) : pedges l ⊆ within E T := by
  classical
  exact fun _ he => mem_filter.mpr ⟨p.2.2.2.2 he,
    fun x hx => p.2.2.2.1 (List.mem_toFinset.mpr (Lift.pedges_ends he x hx))⟩

theorem path_terminals {E : Edges V} {T : Finset V} {a b : V} {l : List V}
    (p : PathIn E T a b l) : a ∈ T ∧ b ∈ T :=
  ⟨p.2.2.2.1 (List.mem_toFinset.mpr (List.mem_of_mem_head? (by simp [p.1]))),
   p.2.2.2.1 (List.mem_toFinset.mpr (List.mem_of_getLast? p.2.1))⟩

/-- Close a nontrivial base path `a ... b` using the two spokes `a-u`, `b-v`
and a simple path `v ... u` in a vertex-disjoint reservoir. This includes `u = v`:
the one-vertex router list already closes a simple cycle. -/
theorem good_close {G H : Edges V} {T Q : Finset V} {a b u v : V} {l r : List V}
    (hTQ : Disjoint T Q) (p : PathIn G T a b l) (hne : a ≠ b) (q : PathIn H Q v u r) :
    Good ((pedges l ∪ {s(a,u),s(b,v)}) ∪ pedges r) := by
  have hn : (l ++ r).Nodup := List.nodup_append.mpr ⟨p.2.2.1,q.2.2.1,by
    rintro x hx _ hy rfl
    exact disjoint_left.mp hTQ (p.2.2.2.1 (List.mem_toFinset.mpr hx))
      (q.2.2.2.1 (List.mem_toFinset.mpr hy))⟩
  have hl : 2 ≤ l.length := by
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp p.1
    cases t with
    | nil => exact (hne (by simpa using p.2.1)).elim
    | cons y t => simp
  have hr : 1 ≤ r.length := by obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp q.1; simp
  have h := Lift.good_ring hn (by rw [List.length_append]; omega)
  rw [Lift.ring_join p.1 p.2.1 q.1 q.2.1, Sym2.eq_swap (a := u) (b := a)] at h
  convert h using 1
  ext e; simp only [mem_union,mem_insert,mem_singleton]; tauto

/-- Decompose into nontrivial, pairwise edge-disjoint paths, with already-finished
cycles or single edges allowed on the *exact complement*. The budget pays for both. -/
structure PathPack (G : Edges V) (T : Finset V) (c C : ℕ) where
  I : Finset ℕ
  a : ℕ → V
  b : ℕ → V
  path : ℕ → List V
  valid : ∀ i ∈ I, PathIn G T (a i) (b i) (path i) ∧ a i ≠ b i
  sep : (I : Set ℕ).PairwiseDisjoint (fun i => pedges (path i))
  ends : ∀ x ∈ T, (I.filter fun i => a i = x).card + (I.filter fun i => b i = x).card ≤ c
  extra : ℕ
  doneParts : Parts (G \ I.biUnion (fun i => pedges (path i))) (extra : ℝ)
  count : I.card + extra ≤ C * T.card

/-- The only path-decomposition input used by deterministic closure. -/
def BoundedEnds (V : Type*) [DecidableEq V] (c C : ℕ) : Prop :=
  ∀ (G : Edges V) (T : Finset V), On G T → Nonempty (PathPack G T c C)

end
end EG.Closure
