import Submission.EdgeConflict
import Submission.ThetaFamilyEmbedding
import Submission.ConflictSelectionAverage

/-!
# A clean theta from a globally dispersed path family

This module applies the few-bad-pairs selector to ordinary paths of every
length.  It supplies the combinatorial selection and actual injective
copy, but does **not** assert the analytic bad-pair bound needed to prove
the all-length conflict-robust extremal theorem.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictThetaPaths

open E571EdgeConflict E571ThetaFamily E571ConflictSelectionAverage

/-- A disjoint path family with pairwise conflict-free used edges produces
an actual non-induced, edge-conflict-free theta copy, for every length. -/
theorem clean_theta_of_disjoint_paths {V : Type*} (G : SimpleGraph V)
    (R : Sym2 V → Sym2 V → Prop) (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (f : Fin p → Fin (k+1) → V)
    (hadj : ∀ i u v, (pathGraph (k+1)).Adj u v → G.Adj (f i u) (f i v))
    (hends : ∀ i j u, (u.val = 0 ∨ u.val = k) → f i u = f j u)
    (hcollision : ∀ i j u v, f i u = f j v →
      u = v ∧ ((u.val = 0 ∨ u.val = k) ∨ i = j))
    (hclean : ∀ i j u v s t, (pathGraph (k+1)).Adj u v →
      (pathGraph (k+1)).Adj s t → s(f i u, f i v) ≠ s(f j s, f j t) →
      ¬ R s(f i u, f i v) s(f j s, f j t)) :
    CleanCopy (theta k hk p) G R := by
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
  refine ⟨copy, ?_⟩
  intro x y z w hxy hzw hne
  change s(F x, F y) ≠ s(F z, F w) at hne
  change ¬ R s(F x, F y) s(F z, F w)
  obtain ⟨i, u, v, huv, rfl, rfl⟩ := (theta_adj_iff k hk p x y).mp hxy
  obtain ⟨j, a, b, hab, rfl, rfl⟩ := (theta_adj_iff k hk p z w).mp hzw
  simp only [hF] at hne ⊢
  exact hclean i j u v a b huv hab hne

/-- Compatibility of two distinct path candidates: they meet only at
corresponding endpoints, and their distinct physical edges do not conflict. -/
def Compatible {V : Type*} (R : Sym2 V → Sym2 V → Prop) (k : ℕ)
    (P Q : Fin (k+1) → V) : Prop :=
  (∀ u v, P u = Q v → u = v ∧ (u.val = 0 ∨ u.val = k)) ∧
  (∀ u v s t, (pathGraph (k+1)).Adj u v → (pathGraph (k+1)).Adj s t →
    s(P u, P v) ≠ s(Q s, Q t) → ¬ R s(P u, P v) s(Q s, Q t))

/-- Compatibility is symmetric when the physical edge relation is. -/
theorem compatible_symm {V : Type*} (R : Sym2 V → Sym2 V → Prop)
    (hsym : Std.Symm R) (k : ℕ) (P Q : Fin (k+1) → V)
    (h : Compatible R k P Q) : Compatible R k Q P := by
  constructor
  · intro u v huv
    obtain ⟨hvu, hend⟩ := h.1 v u huv.symm
    exact ⟨hvu.symm, by simpa only [hvu] using hend⟩
  · intro u v s t huv hst hne hbad
    exact h.2 s t u v hst huv hne.symm (hsym.symm _ _ hbad)

/-- Declare identical candidates and incompatible pairs bad. -/
def pathBad {A V : Type*} (R : Sym2 V → Sym2 V → Prop) (k : ℕ)
    (P : A → Fin (k+1) → V) (a b : A) : Prop :=
  a = b ∨ ¬ Compatible R k (P a) (P b)

theorem pathBad_symm {A V : Type*} (R : Sym2 V → Sym2 V → Prop)
    (hsym : Std.Symm R) (k : ℕ) (P : A → Fin (k+1) → V) :
    Std.Symm (pathBad R k P) := by
  constructor
  intro a b hab
  rcases hab with heq | hbad
  · exact Or.inl heq.symm
  · right
    intro h
    exact hbad (compatible_symm R hsym k _ _ h)

/-- An all-length theta-packing criterion.  It accepts an arbitrary finite
family of individually simple, clean paths with common endpoints.  If the
number of globally bad ordered pairs is small, there is a clean theta.
This is a finite selection theorem, not an assertion that dense hosts
satisfy its numerical hypothesis. -/
theorem clean_theta_of_few_bad_path_pairs {A V : Type*} [Fintype A] [DecidableEq A]
    (G : SimpleGraph V) (R : Sym2 V → Sym2 V → Prop) (hsym : Std.Symm R)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (P : A → Fin (k+1) → V)
    (hadj : ∀ a u v, (pathGraph (k+1)).Adj u v → G.Adj (P a u) (P a v))
    (hends : ∀ a b u, (u.val = 0 ∨ u.val = k) → P a u = P b u)
    (hinj : ∀ a, Function.Injective (P a))
    (hclean : ∀ a u v s t, (pathGraph (k+1)).Adj u v →
      (pathGraph (k+1)).Adj s t → s(P a u, P a v) ≠ s(P a s, P a t) →
      ¬ R s(P a u, P a v) s(P a s, P a t))
    (hfew : (p-1)*(badPairs (pathBad R k P)).card < (Fintype.card A)^2) :
    CleanCopy (theta k hk p) G R := by
  classical
  let B := pathBad R k P
  have hBsym : Std.Symm B := pathBad_symm R hsym k P
  have hdiag : ∀ a, B a a := fun a => Or.inl rfl
  obtain ⟨select, hselect, hgood⟩ :=
    exists_pairwise_good_of_few_bad B hBsym hdiag p hp hfew
  have hcompat (i j : Fin p) (hij : i ≠ j) : Compatible R k (P (select i)) (P (select j)) := by
    by_contra h
    exact hgood i j hij (Or.inr h)
  let f : Fin p → Fin (k+1) → V := fun i => P (select i)
  apply clean_theta_of_disjoint_paths G R k hk p (by omega) f
  · intro i u v huv
    exact hadj (select i) u v huv
  · intro i j u hu
    exact hends (select i) (select j) u hu
  · intro i j u v huv
    by_cases hij : i = j
    · subst j
      exact ⟨hinj (select i) huv, Or.inr rfl⟩
    · obtain ⟨huv', hpos⟩ := (hcompat i j hij).1 u v huv
      exact ⟨huv', Or.inl hpos⟩
  · intro i j u v s t huv hst hne
    by_cases hij : i = j
    · subst j
      exact hclean (select i) u v s t huv hst hne
    · exact (hcompat i j hij).2 u v s t huv hst hne

end E571ConflictThetaPaths
