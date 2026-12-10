import Submission.SpiderUpperPruning

/-!
# Discharged P2 prerequisites for both requested seed families

The public cutoffs are chosen before the host, its order and its density
coefficient. Their only graph-freeness hypothesis is the actual seed power.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Erdos571.SpiderUpper
open SimpleGraph Finset RootedGraph TreeCut CommonNeighbor
variable {I : Type*} [Fintype I]

@[simp] theorem depth_rootParent (a : I → ℕ) (i : I) : depth a (rootParent a i) = a i :=
  depth_armPoint _ _ _ _

/-- Positive arms have different LAST vertices, even when their lengths differ. -/
theorem rootParent_injective (a : I → ℕ) (ha : ∀ i, 0 < a i) : Function.Injective (rootParent a) := by
  intro i j h
  simp only [rootParent,armPoint,dif_neg (ne_of_gt (ha i)),dif_neg (ne_of_gt (ha j)),
    Option.some.injEq] at h
  exact congrArg Sigma.fst h

instance evenCore_nonempty (a : I → ℕ) : Nonempty (EvenCore a) :=
  ⟨⟨none,by simp [depth]⟩⟩

/-- The short root is the single minority root; all long roots retain labels. -/
def unitRootEquiv (B : ℕ) : Fin B ⊕ Fin 1 ≃ Option (Fin B) where
  toFun := Sum.elim some (fun _ => none)
  invFun := Option.elim' (.inr 0) Sum.inl
  left_inv := by
    rintro (i | j)
    · rfl
    · have : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  right_inv := by rintro (_ | i) <;> rfl

/-- No minority roots: the empty summand introduces no target vertex. -/
def allRootEquiv (B : ℕ) : Option (Fin B) ⊕ Fin 0 ≃ Option (Fin B) where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv := by rintro (i | j); rfl; exact j.elim0
  right_inv _ := rfl

theorem unit_major_parity (B k : ℕ) (hk : 2 ≤ k) (he : k % 2 = 0) (x : Fin B) :
    depth (profile B 1 k) (rootParent (profile B 1 k) (unitRootEquiv B (.inl x))) % 2 = 1 := by
  rw [depth_rootParent]
  change (k-1)%2 = 1
  omega

theorem unit_minor_parity (B k : ℕ) (x : Fin 1) :
    ¬ depth (profile B 1 k) (rootParent (profile B 1 k) (unitRootEquiv B (.inr x))) % 2 = 1 := by
  rw [depth_rootParent]
  norm_num [unitRootEquiv,profile]

theorem unit_major_injective (B k : ℕ) (hk : 2 ≤ k) :
    Function.Injective (fun x : Fin B => rootParent (profile B 1 k) (unitRootEquiv B (.inl x))) := by
  intro x y h
  change rootParent (profile B 1 k) (some x) = rootParent (profile B 1 k) (some y) at h
  have hpos : k-1 ≠ 0 := by omega
  simp [rootParent,armPoint,profile,hpos] at h
  exact Option.some.inj (congrArg Sigma.fst (Option.some.inj h))

/-- Applies in particular at k=4, and also provides the k=2 test case. -/
def unitLeafCore (B k : ℕ) (hk : 2 ≤ k) (he : k%2 = 0) :
    LeafCore (OddCore (profile B 1 k)) (EvenCore (profile B 1 k)) (Fin B) 1 :=
  asLeafCore _ (unitRootEquiv B) (unit_major_parity B k hk he)
    (unit_minor_parity B k) (unit_major_injective B k hk) (by omega)

def unitLeafCorePowerIso (B k t : ℕ) (hk : 2 ≤ k) (he : k%2 = 0) :
    power (unitLeafCore B k hk he).target (Fin t) ≃g targetPower B 1 k t :=
  asLeafCorePowerIso _ (unitRootEquiv B) (unit_major_parity B k hk he)
    (unit_minor_parity B k) (unit_major_injective B k hk) (by omega) t

theorem unit_oddCore_nonempty (B k : ℕ) (hB : 1 ≤ B) (hk : 2 ≤ k) :
    Nonempty (OddCore (profile B 1 k)) := by
  let i : Fin B := ⟨0,hB⟩
  let j : Fin (profile B 1 k (some i)) := ⟨0,by change 0 < k-1; omega⟩
  exact ⟨⟨some ⟨some i,j⟩,by simp [depth,j]⟩⟩

/-- A single physical root map for the `(2,4,...,4)` target. -/
theorem two_major_parity (B : ℕ) (x : Option (Fin B)) :
    depth (profile B 2 4) (rootParent (profile B 2 4) (allRootEquiv B (.inl x))) % 2 = 1 := by
  rw [depth_rootParent]
  change profile B 2 4 x % 2 = 1
  cases x <;> norm_num [profile]

theorem two_minor_parity (B : ℕ) (x : Fin 0) :
    ¬ depth (profile B 2 4) (rootParent (profile B 2 4) (allRootEquiv B (.inr x))) % 2 = 1 := x.elim0

theorem two_major_injective (B : ℕ) :
    Function.Injective (fun x : Option (Fin B) => rootParent (profile B 2 4) (allRootEquiv B (.inl x))) := by
  apply rootParent_injective
  rintro (_ | i) <;> norm_num [profile]

def twoLeafCore (B : ℕ) :
    LeafCore (OddCore (profile B 2 4)) (EvenCore (profile B 2 4)) (Option (Fin B)) 0 :=
  asLeafCore _ (allRootEquiv B) (two_major_parity B) (two_minor_parity B)
    (two_major_injective B) (by omega)

def twoLeafCorePowerIso (B t : ℕ) :
    power (twoLeafCore B).target (Fin t) ≃g targetPower B 2 4 t :=
  asLeafCorePowerIso _ (allRootEquiv B) (two_major_parity B) (two_minor_parity B)
    (two_major_injective B) (by omega) t

instance two_oddCore_nonempty (B : ℕ) : Nonempty (OddCore (profile B 2 4)) :=
  ⟨⟨some ⟨none,⟨0,by norm_num [profile]⟩⟩,by norm_num [depth]⟩⟩

/-- Target-only pruning for a unit short leg and positive even long legs. -/
theorem unit_P2_cutoffs (B k : ℕ) (hB : 1 ≤ B) (hk : 2 ≤ k) (he : k%2 = 0)
    (t : ℕ) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ L D : ℕ, ∀ (V : Type*) [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool), ProperColor G side →
      ∀ d : ℝ, (D : ℝ) ≤ d →
        (∀ v, d ≤ (G.degree v : ℝ)) → (∀ v, (G.degree v : ℝ) ≤ K*d) →
        (targetPower B 1 k t).Free G → ∀ c : Bool, P2Tail G side c L < ε := by
  letI := unit_oddCore_nonempty B k hB hk
  exact actual_P2_pruning _ (unitRootEquiv B) (unit_major_parity B k hk he)
    (unit_minor_parity B k) (unit_major_injective B k hk) (by omega) t hK hε

/-- The first requested seed. No seed upper theorem is an input here. -/
theorem seedOne_P2_cutoffs (B : ℕ) (hB : 1 ≤ B) (t : ℕ) {K ε : ℝ}
    (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ L D : ℕ, ∀ (V : Type*) [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool), ProperColor G side →
      ∀ d : ℝ, (D : ℝ) ≤ d →
        (∀ v, d ≤ (G.degree v : ℝ)) → (∀ v, (G.degree v : ℝ) ≤ K*d) →
        (targetPower B 1 4 t).Free G → ∀ c : Bool, P2Tail G side c L < ε :=
  unit_P2_cutoffs B 4 hB (by omega) (by omega) t hK hε

/-- The second requested seed, including B=0 as a valid pruning target. -/
theorem seedTwo_P2_cutoffs (B t : ℕ) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ L D : ℕ, ∀ (V : Type*) [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool), ProperColor G side →
      ∀ d : ℝ, (D : ℝ) ≤ d →
        (∀ v, d ≤ (G.degree v : ℝ)) → (∀ v, (G.degree v : ℝ) ≤ K*d) →
        (targetPower B 2 4 t).Free G → ∀ c : Bool, P2Tail G side c L < ε :=
  actual_P2_pruning _ (allRootEquiv B) (two_major_parity B) (two_minor_parity B)
    (two_major_injective B) (by omega) t hK hε

end Erdos571.SpiderUpper
