import Submission.SpiderUpperLegs
import Submission.CoronaUpperTrees

/-!
# Spider powers and their literal subdivision interpretation

The independent roots are the original leg ends.  All centres AND all internal
arm positions are private to a petal. `subdivisionIso` identifies this power
with a separately defined subdivision of the complete bipartite incidence
between the root labels and the petal labels. No quotient of host vertices,
contraction, or density-equivalent replacement is involved.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Erdos571.SpiderUpper
open SimpleGraph RootedGraph
variable {I P : Type*} [Fintype I]

/-- Root labels, petal centres, and petal-private internal positions. -/
abbrev SubdivisionVertex (a : I → ℕ) (P : Type*) := I ⊕ (P ⊕ (P × Arm a))

/-- A nonuniform subdivision of complete bipartite root--centre incidence.
The path from centre `p` to root `i` has `a i+1` edges. -/
def subdivision (a : I → ℕ) (P : Type*) : SimpleGraph (SubdivisionVertex a P) where
  Adj
    | .inl _, .inl _ => False
    | .inl i, .inr (.inl _) => a i = 0
    | .inr (.inl _), .inl i => a i = 0
    | .inl i, .inr (.inr (_,x)) => x.1 = i ∧ x.2.val + 1 = a i
    | .inr (.inr (_,x)), .inl i => x.1 = i ∧ x.2.val + 1 = a i
    | .inr (.inl _), .inr (.inl _) => False
    | .inr (.inl p), .inr (.inr (q,x)) => p = q ∧ x.2.val = 0
    | .inr (.inr (p,x)), .inr (.inl q) => p = q ∧ x.2.val = 0
    | .inr (.inr (p,x)), .inr (.inr (q,y)) => p = q ∧ x.1 = y.1 ∧
        (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)
  symm.symm := by
    rintro (i | p | ⟨p,x⟩) (j | q | ⟨q,y⟩) h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2⟩
    · exact h
    · exact ⟨h.1.symm,h.2⟩
    · exact ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
  loopless.irrefl := by
    rintro (i | p | ⟨p,x⟩) h
    · exact h
    · exact h
    · rcases h.2.2 with h | h <;> omega

/-- The isomorphism keeps every root, centre, and internal role visible. -/
def subdivisionEquiv (a : I → ℕ) (P : Type*) :
    (I ⊕ (P × CoreVertex a)) ≃ SubdivisionVertex a P where
  toFun
    | .inl i => .inl i
    | .inr (p,none) => .inr (.inl p)
    | .inr (p,some x) => .inr (.inr (p,x))
  invFun
    | .inl i => .inl i
    | .inr (.inl p) => .inr (p,none)
    | .inr (.inr (p,x)) => .inr (p,some x)
  left_inv := by rintro (i | ⟨p, _ | x⟩) <;> rfl
  right_inv := by rintro (i | p | ⟨p,x⟩) <;> rfl

@[simp] theorem rootParent_eq_none (a : I → ℕ) (i : I) :
    rootParent a i = none ↔ a i = 0 := by
  by_cases h : a i = 0 <;> simp [rootParent, armPoint, h]

@[simp] theorem some_eq_rootParent (a : I → ℕ) (i : I) (x : Arm a) :
    some x = rootParent a i ↔ x.1 = i ∧ x.2.val + 1 = a i := by
  rcases x with ⟨j,k⟩
  by_cases ha : a i = 0
  · simp [rootParent, armPoint, ha]
  · simp only [rootParent, armPoint, dif_neg ha, Option.some.injEq]
    constructor
    · intro h
      have hj : j = i := congrArg Sigma.fst h
      subst j
      have hk := Sigma.mk.inj_iff.mp h
      have hk' : k.val = a i - 1 := by
        exact congrArg Fin.val (eq_of_heq hk.2)
      exact ⟨rfl,by omega⟩
    · rintro ⟨rfl,hk⟩
      congr 1
      apply Fin.ext
      simp only [Fin.val_mk]
      omega

/-- Literal graph isomorphism to Jiang--Qiu's nonuniform subdivision model. -/
def subdivisionIso (a : I → ℕ) (P : Type*) : power (spider a) P ≃g subdivision a P where
  toEquiv := subdivisionEquiv a P
  map_rel_iff' := by
    rintro (i | ⟨p, _ | x⟩) (j | ⟨q, _ | y⟩)
    all_goals simp only [subdivisionEquiv, Equiv.coe_fn_mk, subdivision, power,
      spider, CoronaFrontier.withLeaves, arms]
    all_goals first
      | exact (some_eq_rootParent _ _ _).symm
      | exact (eq_comm.trans (rootParent_eq_none _ _)).symm
      | simp

/-- The root endpoint of each subdivided incidence edge is genuinely shared. -/
@[simp] theorem subdivisionIso_root (a : I → ℕ) (p : P) (i : I) :
    subdivisionIso a P (petalVertex p (.inl i)) = .inl i := rfl

/-- Its centre belongs to the petal, not to the shared root block. -/
@[simp] theorem subdivisionIso_center (a : I → ℕ) (p : P) :
    subdivisionIso a P (petalVertex p (.inr none)) = .inr (.inl p) := rfl

/-- Each source path is retained in each petal. -/
def powerLegEmbedding (a : I → ℕ) (p : P) (i : I) :
    pathGraph (a i+2) ↪g power (spider a) P :=
  (petalEmbedding (spider a) (spider_rootsIndependent a) p).comp (legEmbedding a i)

theorem power_isBipartite (a : I → ℕ) (P : Type*) : (power (spider a) P).IsBipartite :=
  isBipartite_power _ (spider_isBipartite a)

theorem power_edge_count (a : I → ℕ) (P : Type*) [Fintype P] :
    (power (spider a) P).edgeFinset.card = Fintype.card P * ∑ i, (a i+1) := by
  rw [card_edgeFinset_power _ (spider_rootsIndependent a), spider_edge_count]

theorem power_vertex_count (a : I → ℕ) (P : Type*) [Fintype P] :
    Fintype.card (I ⊕ (P × CoreVertex a)) = Fintype.card I + Fintype.card P * (1+∑ i, a i) := by
  simp only [Fintype.card_sum,Fintype.card_prod,card_core]

theorem power_connected (a : I → ℕ) (P : Type*) [Nonempty I] [Nonempty P] :
    (power (spider a) P).Connected :=
  CoronaUpper.power_connected (spider_isTree a).connected (spider_rootsIndependent a)

/-- The canonical finite-labelled forbidden graph, with exactly the correct order. -/
abbrev finPower (a : I → ℕ) (t : ℕ) := powerOverFin (spider a) (Fin t)

theorem finPower_isBipartite (a : I → ℕ) (t : ℕ) : (finPower a t).IsBipartite :=
  isBipartite_powerOverFin _ _ (spider_isBipartite a)

@[simp] theorem finPower_extremal (a : I → ℕ) (t n : ℕ) :
    extremalNumber n (finPower a t) = extremalNumber n (power (spider a) (Fin t)) :=
  (extremalNumber_congr_right (powerOverFinIso _ _)).symm

/-- The power with one petal is the actual original tree, not just a copy of it. -/
def onePowerIso (a : I → ℕ) : power (spider a) (Fin 1) ≃g spider a :=
  CoronaUpper.singlePowerIso (spider_rootsIndependent a)

/-- Unconditional tree endpoint, with no upper or pruning assumption. -/
theorem one_power_upper (a : I → ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (extremalNumber n (power (spider a) (Fin 1)) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  simpa only [extremalNumber_congr_right (onePowerIso a)] using
    CoronaUpper.tree_extremal_isBigO (spider_isTree a)

end Erdos571.SpiderUpper
