import Submission.SpiderUpperSeedPruning

/-!
# A small literal model for the `(1,2,...,2)` test family

The two different ordinary P2 sources are the long leg and the crossing
short-root--centre--middle path. This family is used to close the P2-only
case of the upper argument without asserting any unproved P3/P4 estimate.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Erdos571.SpiderUpper.UnitTwo
open SimpleGraph Finset RootedGraph StationaryTree TreeCut CommonNeighbor

abbrev Root (B : ℕ) := Option (Fin B)
abbrev Interior (B : ℕ) := Option (Fin B)
abbrev Vertex (B : ℕ) := Root B ⊕ Interior B

def graph (B : ℕ) : SimpleGraph (Vertex B) :=
  CoronaFrontier.withLeaves (starGraph none) id

theorem rootsIndependent (B : ℕ) : RootsIndependent (graph B) := fun _ _ => not_false

theorem isTree (B : ℕ) : (graph B).IsTree :=
  CoronaFrontier.withLeaves_isTree (isTree_starGraph none) id

@[simp] theorem edge_count (B : ℕ) : (graph B).edgeFinset.card = 2*B+1 := by
  have h := (isTree B).card_edgeFinset
  simp only [Vertex,Fintype.card_sum,root_count] at h
  omega

/-- Exact core relabelling: no vertex exists on the short internal arm. -/
def coreEquiv (B : ℕ) : Interior B ≃ CoreVertex (profile B 1 2) where
  toFun
    | none => none
    | some i => some ⟨some i,⟨0,by norm_num [profile]⟩⟩
  invFun
    | none => none
    | some ⟨none,j⟩ => Fin.elim0 j
    | some ⟨some i,_⟩ => some i
  left_inv := by rintro (_ | i) <;> rfl
  right_inv := by
    rintro (_ | ⟨_ | i,j⟩)
    · rfl
    · exact j.elim0
    · have hj : j = ⟨0,by norm_num [profile]⟩ := by
        apply Fin.ext
        have hh := j.isLt
        change j.val < 2-1 at hh
        change j.val = 0
        omega
      subst j
      rfl

theorem core_parent (B : ℕ) (r : Root B) : coreEquiv B r = rootParent (profile B 1 2) r := by
  cases r <;> rfl

theorem core_adj (B : ℕ) (u v : Interior B) :
    (arms (profile B 1 2)).Adj (coreEquiv B u) (coreEquiv B v) ↔ (starGraph none).Adj u v := by
  cases u <;> cases v <;> simp [coreEquiv,arms,starGraph_adj]

theorem adj_iff (B : ℕ) (x y : Vertex B) :
    (target B 1 2).Adj (Sum.map (Equiv.refl _) (coreEquiv B) x)
      (Sum.map (Equiv.refl _) (coreEquiv B) y) ↔ (graph B).Adj x y := by
  cases x with
  | inl r =>
    cases y with
    | inl s => rfl
    | inr u =>
      change coreEquiv B u = rootParent (profile B 1 2) r ↔ u = r
      rw [← core_parent]
      exact (coreEquiv B).injective.eq_iff
  | inr u =>
    cases y with
    | inl r =>
      change coreEquiv B u = rootParent (profile B 1 2) r ↔ u = r
      rw [← core_parent]
      exact (coreEquiv B).injective.eq_iff
    | inr v => exact core_adj B u v

def targetIso (B : ℕ) : graph B ≃g target B 1 2 :=
  CoronaUpper.rootedIso (Equiv.refl _) (coreEquiv B) (adj_iff B)

def targetPowerIso (B t : ℕ) : power (graph B) (Fin t) ≃g targetPower B 1 2 t :=
  CoronaUpper.rootedPowerIso (Equiv.refl _) (coreEquiv B) (adj_iff B) (Fin t)

/-- Source 0 is the LONG leg. Source 1 goes from the SHORT root through the
centre to the middle of the specified long leg. All three coordinates remain. -/
def pathMap (B : ℕ) (j : Fin B × Bool) : Option Bool → Vertex B :=
  if j.2 then
    Option.elim' (.inr none) (fun b => if b then .inr (some j.1) else .inl none)
  else
    Option.elim' (.inr (some j.1)) (fun b => if b then .inl (some j.1) else .inr none)

theorem pathMap_injective (B : ℕ) (j : Fin B × Bool) : Function.Injective (pathMap B j) := by
  rcases j with ⟨i,c⟩
  rintro (_ | a) (_ | b) h
  all_goals cases c <;> (try cases a) <;> (try cases b) <;> simp_all [pathMap]

def pathCopy (B : ℕ) (j : Fin B × Bool) : Copy P2 (graph B) where
  toHom := {
    toFun := pathMap B j
    map_rel' := by
      have h : IsHom (graph B) P2 (pathMap B j) := by
        apply (P2_isHom_iff (graph B) (pathMap B j)).mpr
        rcases j with ⟨i,c⟩
        cases c <;> simp [pathMap,graph,CoronaFrontier.withLeaves,starGraph_adj]
      exact fun {_ _} he => h he }
  injective' := pathMap_injective B j

@[simp] theorem pathCopy_apply (B : ℕ) (j : Fin B × Bool) (v : Option Bool) :
    pathCopy B j v = pathMap B j v := rfl

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The selected family keeps exactly the two path tests on each long leg. -/
def Good (B L : ℕ) (φ : Vertex B → V) : Prop :=
  ∀ i : Fin B,
    codegree G (φ (.inr none)) (φ (.inl (some i))) < L ∧
    codegree G (φ (.inl none)) (φ (.inr (some i))) < L

theorem good_iff (B L : ℕ) (φ : Vertex B → V) :
    Good G B L φ ↔ ∀ j : Fin B × Bool,
      ¬ L ≤ codegree G ((φ ∘ pathCopy B j) (some false)) ((φ ∘ pathCopy B j) (some true)) := by
  simp only [Good,Prod.forall,Bool.forall_bool,Function.comp_apply,pathCopy_apply,pathMap,
    Bool.false_eq_true,if_false,Option.elim'_some,if_true,not_le]

/-- Both-color fixed P2 cutoffs for precisely this power. -/
theorem P2_cutoffs (B : ℕ) (hB : 1 ≤ B) (t : ℕ) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ L D : ℕ, ∀ (V : Type*) [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool), ProperColor G side →
      ∀ d : ℝ, (D : ℝ) ≤ d →
        (∀ v, d ≤ (G.degree v : ℝ)) → (∀ v, (G.degree v : ℝ) ≤ K*d) →
        (power (graph B) (Fin t)).Free G → ∀ c : Bool, P2Tail G side c L < ε := by
  obtain ⟨L,D,h⟩ := unit_P2_cutoffs B 2 hB (by omega) (by omega) t hK hε
  refine ⟨L,D,?_⟩
  intro V _ _ G _ side hs d hd hmin hmax hf c
  apply h V G side hs d hd hmin hmax ?_ c
  rintro ⟨e⟩
  exact hf ⟨e.comp (targetPowerIso B t).toCopy⟩

end Erdos571.SpiderUpper.UnitTwo
