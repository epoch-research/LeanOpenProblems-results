import Submission.SpiderUpperGeometry
import Submission.SpiderUpperParameters
import Submission.CommonNeighbor

/-!
# Target-only P2 pruning for the literal length-four seeds

The whole target and root map are identified with `CommonNeighbor.LeafCore`.
For `(1,4,...,4)` there is ONE minority root, the short root.  For
`(2,4,...,4)` there are NONE. In particular no private roots are inserted at
missing arm positions. All freeness assumptions below concern the actual
spider power, not an auxiliary graph.

This proves the fixed-cutoff P2 input, not P3/P4 negligibility or the final
upper theorem. It is valid separately for each P2 orientation; it makes no
claim about forcing a prescribed orientation of the target power.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

namespace Erdos571.SpiderUpper
open SimpleGraph Finset RootedGraph TreeCut CommonNeighbor

variable {I R V : Type*} [Fintype I]

abbrev OddCore (a : I → ℕ) := {u : CoreVertex a // depth a u % 2 = 1}
abbrev EvenCore (a : I → ℕ) := {u : CoreVertex a // ¬ depth a u % 2 = 1}

def corePartition (a : I → ℕ) : OddCore a ⊕ EvenCore a ≃ CoreVertex a :=
  Equiv.sumCompl (fun u => depth a u % 2 = 1)

@[simp] theorem corePartition_left (a : I → ℕ) (u : OddCore a) :
    corePartition a (.inl u) = u.val := rfl
@[simp] theorem corePartition_right (a : I → ℕ) (u : EvenCore a) :
    corePartition a (.inr u) = u.val := rfl

/-- A canonical actual core partition; no vertex is discarded. -/
def partitionGraph (a : I → ℕ) : SimpleGraph (OddCore a ⊕ EvenCore a) :=
  (arms a).comap (corePartition a)

def partitionIso (a : I → ℕ) : partitionGraph a ≃g arms a := Iso.comap (corePartition a) _

theorem partition_noAA (a : I → ℕ) (u w : OddCore a) :
    ¬ (partitionGraph a).Adj (.inl u) (.inl w) := by
  intro h
  have hh : (spider a).Adj (.inr u.val) (.inr w.val) := h
  have hd := spider_depth_adj a hh
  have hu := u.property
  have hw := w.property
  change depth a u.val+1 = depth a w.val ∨ depth a w.val+1 = depth a u.val at hd
  omega

theorem partition_noBB (a : I → ℕ) (u w : EvenCore a) :
    ¬ (partitionGraph a).Adj (.inr u) (.inr w) := by
  intro h
  have hh : (spider a).Adj (.inr u.val) (.inr w.val) := h
  have hd := spider_depth_adj a hh
  have hu := u.property
  have hw := w.property
  change depth a u.val+1 = depth a w.val ∨ depth a w.val+1 = depth a u.val at hd
  omega

/-- Transport a specified partition of the ORIGINAL roots, without creating
any new ones. The hypotheses are solely finite graph geometry. -/
def asLeafCore (a : I → ℕ) {m : ℕ} (r : R ⊕ Fin m ≃ I)
    (hmajor : ∀ x : R, depth a (rootParent a (r (.inl x))) % 2 = 1)
    (hminor : ∀ x : Fin m, ¬ depth a (rootParent a (r (.inr x))) % 2 = 1)
    (hinj : Function.Injective (fun x : R => rootParent a (r (.inl x))))
    (hm : m ≤ 2) : LeafCore (OddCore a) (EvenCore a) R m where
  core := partitionGraph a
  tree := (partitionIso a).isTree_iff.mpr (arms_isTree a)
  noAA := partition_noAA a
  noBB := partition_noBB a
  privateParent := ⟨fun x => ⟨rootParent a (r (.inl x)),hmajor x⟩,
    fun x y h => hinj (congrArg Subtype.val h)⟩
  minority := fun x => ⟨rootParent a (r (.inr x)),hminor x⟩
  atMostTwo := hm

variable (a : I → ℕ) {m : ℕ} (r : R ⊕ Fin m ≃ I)
  (hmajor : ∀ x : R, depth a (rootParent a (r (.inl x))) % 2 = 1)
  (hminor : ∀ x : Fin m, ¬ depth a (rootParent a (r (.inr x))) % 2 = 1)
  (hinj : Function.Injective (fun x : R => rootParent a (r (.inl x)))) (hm : m ≤ 2)

@[simp] theorem asLeafCore_parent (x : R ⊕ Fin m) :
    corePartition a ((asLeafCore a r hmajor hminor hinj hm).parent x) = rootParent a (r x) := by
  cases x <;> rfl

theorem asLeafCore_adj (x y : (R ⊕ Fin m) ⊕ (OddCore a ⊕ EvenCore a)) :
    (spider a).Adj (Sum.map r (corePartition a) x) (Sum.map r (corePartition a) y) ↔
      (asLeafCore a r hmajor hminor hinj hm).target.Adj x y := by
  have hp := asLeafCore_parent a r hmajor hminor hinj hm
  cases x with
  | inl x =>
    cases y with
    | inl y => rfl
    | inr y =>
      change corePartition a y = rootParent a (r x) ↔
        y = (asLeafCore a r hmajor hminor hinj hm).parent x
      rw [← hp x]
      exact (corePartition a).injective.eq_iff
  | inr x =>
    cases y with
    | inl y =>
      change corePartition a x = rootParent a (r y) ↔
        x = (asLeafCore a r hmajor hminor hinj hm).parent y
      rw [← hp y]
      exact (corePartition a).injective.eq_iff
    | inr y => rfl

/-- Literal root/nonroot-preserving target isomorphism. -/
def asLeafCoreIso : (asLeafCore a r hmajor hminor hinj hm).target ≃g spider a :=
  CoronaUpper.rootedIso r (corePartition a) (asLeafCore_adj a r hmajor hminor hinj hm)

/-- Consequently the WHOLE powers agree, with exactly the same root map. -/
def asLeafCorePowerIso (t : ℕ) :
    power (asLeafCore a r hmajor hminor hinj hm).target (Fin t) ≃g power (spider a) (Fin t) :=
  CoronaUpper.rootedPowerIso r (corePartition a) (asLeafCore_adj a r hmajor hminor hinj hm) (Fin t)

@[simp] theorem asLeafCorePowerIso_root (t : ℕ) (x : R ⊕ Fin m) :
    asLeafCorePowerIso a r hmajor hminor hinj hm t (.inl x) = .inl (r x) := rfl

include r hmajor hminor hinj hm in
/-- The generic cutoff transfer uses actual power freeness and NOTHING on
upper bounds, residual tails, density or a preferred target orientation. -/
theorem actual_P2_pruning [Nonempty (OddCore a)] [Nonempty (EvenCore a)]
    (t : ℕ) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ L D : ℕ, ∀ (V : Type*) [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool), ProperColor G side →
      ∀ d : ℝ, (D : ℝ) ≤ d →
        (∀ v, d ≤ (G.degree v : ℝ)) → (∀ v, (G.degree v : ℝ) ≤ K*d) →
        (power (spider a) (Fin t)).Free G → ∀ c : Bool, P2Tail G side c L < ε := by
  let P := asLeafCore a r hmajor hminor hinj hm
  obtain ⟨L,D,_,_,h⟩ := P.eventual_P2_pruning t hK hε
  refine ⟨L,D,?_⟩
  intro V _ _ G _ side hside d hd hmin hmax hfree c
  apply h V G side hside d hd hmin hmax ?_ c
  rintro ⟨e⟩
  exact hfree ⟨e.comp (asLeafCorePowerIso a r hmajor hminor hinj hm t).symm.toCopy⟩

end Erdos571.SpiderUpper
