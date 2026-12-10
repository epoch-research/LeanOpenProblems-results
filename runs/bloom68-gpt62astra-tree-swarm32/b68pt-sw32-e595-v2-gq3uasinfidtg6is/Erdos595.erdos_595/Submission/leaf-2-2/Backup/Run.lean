import Submission.Backup.Engine

/-! Fuse the marker choices across the whole well-order and read off a
monochromatic triangle. -/
namespace Erdos595.Backup

open Staged
universe u

section WF
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {X : Type u}

abbrev Partial (a : A) := {b : A // b < a} → X

def Partial.cut {a : A} (p : Partial (X:=X) a) (b : Before a) : Partial (X:=X) b.1 :=
  fun i => p ⟨i.1, i.2.trans b.2⟩

/-- A predicative full well-founded construction with an invariant verified
by the generator only on coherent prefixes. -/
theorem realize (P : ∀ a : A, Partial a → X → Prop)
    (step : ∀ (a : A) (p : Partial a),
      (∀ b : Before a, P b (Partial.cut p b) (p b)) → ∃ s, P a p s) :
    ∃ f : A → X, ∀ a, P a (fun b => f b.1) (f a) := by
  classical
  by_cases hn : Nonempty A
  · obtain ⟨a₀⟩ := hn
    let b := wellFounded_lt.min Set.univ ⟨a₀,Set.mem_univ _⟩
    have hmin (i : Before b) : False := wellFounded_lt.not_lt_min Set.univ (Set.mem_univ i.1) i.2
    let _ : Nonempty X := ⟨(step b (fun i => (hmin i).elim) (fun i => (hmin i).elim)).choose⟩
    let F (a : A) (k : (b : A) → b < a → X) : X :=
      Classical.epsilon (P a (fun b => k b.1 b.2))
    let f := wellFounded_lt.fix F
    refine ⟨f, fun a => ?_⟩
    induction a using (wellFounded_lt (α:=A)).induction with
    | h a ih =>
      have h := step a (fun b => f b.1) (fun b => ih b b.2)
      change P a _ (wellFounded_lt.fix F a)
      rw [WellFounded.fix_eq]
      exact Classical.epsilon_spec h
  · let _ : IsEmpty A := not_nonempty_iff.mp hn
    exact ⟨fun a => isEmptyElim a,fun a => isEmptyElim a⟩
end WF

variable {A I K U : Type u} [LinearOrder A] [WellFoundedLT A] [LinearOrder I]

def NoMon (c : Label A I K U) := ∀ x y z : Carrier A I K U, graph.Adj x y →
  graph.Adj x z → graph.Adj y z → c x y = c x z → c x z = c y z → False

theorem run (hT : ∀ d : Tag I → A → A → ℕ, ∃ t l : Tag I, t.dst = l.src ∧ d t = d l)
    (hR : ∀ d : A → A → ℕ, ∃ b₀ b₁ b₂, b₀ < b₁ ∧ b₁ < b₂ ∧
      d b₀ b₁ = d b₀ b₂ ∧ d b₀ b₂ = d b₁ b₂)
    (hK : CanAlign I A K) (hU : CanTwin I A K U) (c : Label A I K U) : ¬NoMon c := by
  classical
  intro hn
  obtain ⟨s, hs⟩ := realize (A:=A) (X:=Snap A I K U) (Good c)
    (fun a p h => next_exists c a p h hK hU)
  let Mstar : M A I K := fun a => (s a).choice
  let prev (a : A) : Past a I K U := fun b => s b.1
  have hM (a : A) : (prev a).Active Mstar := fun _ => rfl
  let d (t : Tag I) (a b : A) := (s a).row Mstar t b
  obtain ⟨t,l,htl,hdl⟩ := hT d
  obtain ⟨q,b,a,hqb,hba,h1,h2⟩ := hR (fun i j => d t j i)
  have hqa := hqb.trans hba
  have htl1 : d t a b = d l a b := congrFun (congrFun hdl a) b
  have htl2 : d t a q = d l a q := congrFun (congrFun hdl a) q
  have htl3 : d t b q = d l b q := congrFun (congrFun hdl b) q
  obtain ⟨n,hnA,hnk,hrn,hrb⟩ := (hs a).align Mstar (hM a) rfl l.src t.src
  have hnk' : Mstar a t.src = n a l.src := hnk.symm
  let x := (s a).ref (Mstar a t.src)
  let y := (s b).mark t Mstar
  let z := (s q).mark l n
  have hxy := (hs a).refSpec ⟨b,hba⟩ t Mstar (hM a)
  have hxz := (hs a).refSpec ⟨q,hqa⟩ l n hnA
  rw [← hnk] at hxy
  have hnPast : (prev b).Active n := fun j => hnA ⟨j, j.2.trans hba⟩
  have hnB := hnA ⟨b,hba⟩
  have hyz := (hs b).projected ⟨q,hqb⟩ t l Mstar n (hM b) hnPast rfl hnB
  have hcol := (hs b).colored ⟨q,hqb⟩ t l Mstar n (hM b) hnPast rfl hnB htl
  refine hn ((s a).ref (n a l.src)) y z hxy.1 hxz.1 (hyz.mpr htl) ?_ ?_
  · rw [hxy.2,hxz.2,hrn]
    exact h2.symm.trans htl2
  · rw [hxz.2,hcol,hrn,hrb ⟨b,hba⟩]
    exact htl2.symm.trans (h1.symm.trans htl3)

end Erdos595.Backup
