import Submission.ConflictThetaPathSelection
import Submission.VertexEdgeConflict

/-!
# Simultaneously clean theta graphs from path pairs

A family of equal-endpoint walks whose distinct pairs are jointly clean
produces a non-induced theta with both vertex and edge conflicts excluded.
The conditions concern all ordered pairs of used vertices and distinct
physical edges; no global bound on conflicts is assumed here.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictJointPaths

open E571EdgeConflict E571VertexEdgeConflict E571ThetaFamily
open E571ConflictThetaPaths

/-- Gluing jointly clean, internally disjoint paths gives the actual
simultaneously conflict-free theta copy. -/
theorem joint_theta_of_disjoint_paths {V : Type*} (G : SimpleGraph V)
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (f : Fin p → Fin (k+1) → V)
    (hadj : ∀ i u v, (pathGraph (k+1)).Adj u v → G.Adj (f i u) (f i v))
    (hends : ∀ i j u, (u.val = 0 ∨ u.val = k) → f i u = f j u)
    (hcollision : ∀ i j u v, f i u = f j v →
      u = v ∧ ((u.val = 0 ∨ u.val = k) ∨ i = j))
    (hvertex : ∀ i j u v, f i u ≠ f j v → ¬ RV (f i u) (f j v))
    (hedge : ∀ i j u v s t, (pathGraph (k+1)).Adj u v →
      (pathGraph (k+1)).Adj s t → s(f i u,f i v) ≠ s(f j s,f j t) →
      ¬ RE s(f i u,f i v) s(f j s,f j t)) :
    JointCleanCopy G RV RE (theta k hk p) := by
  classical
  let witness (x : ThetaVertex k p) : ∃ i u, thread k hk p i u = x :=
    theta_vertices_covered k hk p hp x
  let idx (x : ThetaVertex k p) : Fin p := Classical.choose (witness x)
  let pos (x : ThetaVertex k p) : Fin (k+1) := Classical.choose (Classical.choose_spec (witness x))
  have hchosen (x : ThetaVertex k p) : thread k hk p (idx x) (pos x) = x :=
    Classical.choose_spec (Classical.choose_spec (witness x))
  let F : ThetaVertex k p → V := fun x => f (idx x) (pos x)
  have hF (i : Fin p) (u : Fin (k+1)) : F (thread k hk p i u) = f i u := by
    dsimp only [F]
    have h := (thread_eq_iff k hk p _ _ _ _).mp (hchosen (thread k hk p i u))
    obtain ⟨hpos, hcase⟩ := h
    rw [hpos]
    rcases hcase with hend | hi
    · exact hends _ _ _ (by simpa only [hpos] using hend)
    · rw [hi]
  have hfinj : Function.Injective F := by
    intro x y hxy
    have hxy' : f (idx x) (pos x) = f (idx y) (pos y) := hxy
    have h := (thread_eq_iff k hk p _ _ _ _).mpr (hcollision _ _ _ _ hxy')
    exact (hchosen x).symm.trans (h.trans (hchosen y))
  have hFadj : ∀ ⦃x y⦄, (theta k hk p).Adj x y → G.Adj (F x) (F y) := by
    intro x y hxy
    obtain ⟨i, u, v, huv, rfl, rfl⟩ := (theta_adj_iff k hk p x y).mp hxy
    rw [hF, hF]
    exact hadj i u v huv
  let copy : SimpleGraph.Copy (theta k hk p) G := ⟨⟨F, fun {x y} h => hFadj h⟩, hfinj⟩
  refine ⟨copy, ?_, ?_⟩
  · intro x y hxy
    change ¬ RV (F x) (F y)
    exact hvertex (idx x) (idx y) (pos x) (pos y) (hfinj.ne hxy)
  · intro x y z w hxy hzw hne
    change s(F x,F y) ≠ s(F z,F w) at hne
    change ¬ RE s(F x,F y) s(F z,F w)
    obtain ⟨i, u, v, huv, rfl, rfl⟩ := (theta_adj_iff k hk p x y).mp hxy
    obtain ⟨j, a, b, hab, rfl, rfl⟩ := (theta_adj_iff k hk p z w).mp hzw
    simp only [hF] at hne ⊢
    exact hedge i j u v a b huv hab hne

/-- A single path is simple and has no vertex or edge conflict. -/
def JointSimple {V : Type*} (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (P : Fin (k+1) → V) : Prop :=
  Function.Injective P ∧
  (∀ u v, u ≠ v → ¬ RV (P u) (P v)) ∧
  (∀ u v s t, (pathGraph (k+1)).Adj u v → (pathGraph (k+1)).Adj s t →
    s(P u,P v) ≠ s(P s,P t) → ¬ RE s(P u,P v) s(P s,P t))

/-- Two paths are compatible if they meet only at corresponding endpoints,
and all their distinct cross-path vertices and physical edges are clean. -/
def JointCompatible {V : Type*} (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (P Q : Fin (k+1) → V) : Prop :=
  Compatible RE k P Q ∧ (∀ u v, P u ≠ Q v → ¬ RV (P u) (Q v))

/-- Joint compatibility is symmetric when both conflict relations are. -/
theorem jointCompatible_symm {V : Type*} (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (k : ℕ) (P Q : Fin (k+1) → V)
    (h : JointCompatible RV RE k P Q) : JointCompatible RV RE k Q P := by
  refine ⟨compatible_symm RE hsymE k P Q h.1, ?_⟩
  intro u v hne hrel
  exact h.2 v u hne.symm (hsymV.symm _ _ hrel)

/-- Identical candidates, individually bad walks, and incompatible walks
are bad.  This relation is reflexive by construction. -/
def JointBad {A V : Type*} (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (P : A → Fin (k+1) → V) (a b : A) : Prop :=
  a = b ∨ ¬ (JointSimple RV RE k (P a) ∧ JointSimple RV RE k (P b) ∧
    JointCompatible RV RE k (P a) (P b))

theorem jointBad_symm {A V : Type*} (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (k : ℕ) (P : A → Fin (k+1) → V) :
    Std.Symm (JointBad RV RE k P) := by
  constructor
  intro a b hab
  rcases hab with heq | hbad
  · exact Or.inl heq.symm
  · right
    intro h
    exact hbad ⟨h.2.1, h.1, jointCompatible_symm RV RE hsymV hsymE k _ _ h.2.2⟩

/-- Individually simple and pairwise jointly compatible walks, with common
endpoints, yield a jointly clean theta. -/
theorem joint_theta_of_compatible_paths {V : Type*} (G : SimpleGraph V)
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (f : Fin p → Fin (k+1) → V)
    (hadj : ∀ i u v, (pathGraph (k+1)).Adj u v → G.Adj (f i u) (f i v))
    (hends : ∀ i j u, (u.val = 0 ∨ u.val = k) → f i u = f j u)
    (hsimple : ∀ i, JointSimple RV RE k (f i))
    (hcompat : ∀ i j, i ≠ j → JointCompatible RV RE k (f i) (f j)) :
    JointCleanCopy G RV RE (theta k hk p) := by
  apply joint_theta_of_disjoint_paths G RV RE k hk p hp f hadj hends
  · intro i j u v huv
    by_cases hij : i = j
    · subst j
      exact ⟨(hsimple i).1 huv, Or.inr rfl⟩
    · obtain ⟨huv', hpos⟩ := (hcompat i j hij).1.1 u v huv
      exact ⟨huv', Or.inl hpos⟩
  · intro i j u v hne
    by_cases hij : i = j
    · subst j
      have huv : u ≠ v := fun heq => hne (congrArg (f i) heq)
      exact (hsimple i).2.1 u v huv
    · exact (hcompat i j hij).2 u v hne
  · intro i j u v s t huv hst hne
    by_cases hij : i = j
    · subst j
      exact (hsimple i).2.2 u v s t huv hst hne
    · exact (hcompat i j hij).1.2 u v s t huv hst hne

end E571ConflictJointPaths
