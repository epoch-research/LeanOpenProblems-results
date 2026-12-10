import Submission.SpiderUpperTwoCounting
import Submission.BlockEntropySourcePath

/-!
# Full path tests for the unit-short-leg spider

This is the literal path-only library used in the Conlon--Janzer--Lee proof
of the b=1 case (and hence available in Jiang--Qiu). It consists of every
long leg, and the path from the original short root through the centre to
each INTERNAL position on a long leg. For k=4 there are exactly B P2 tests,
B P3 tests and 2B P4 tests. All coordinates and the original short root are
kept; these are not endpoint kernels or density-equivalent patterns.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SpiderUpper
open SimpleGraph Finset RootedGraph StationaryTree
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Actual injective labelled paths with BOTH endpoints prescribed. -/
def pathFibre (ℓ : ℕ) (x y : V) : Finset (Copy (pathGraph (ℓ+1)) G) :=
  univ.filter (fun f => f 0 = x ∧ f (Fin.last ℓ) = y)

@[simp] theorem mem_pathFibre (ℓ : ℕ) (x y : V) (f : Copy (pathGraph (ℓ+1)) G) :
    f ∈ pathFibre G ℓ x y ↔ f 0 = x ∧ f (Fin.last ℓ) = y := by simp [pathFibre]

def PathLight (ℓ p : ℕ) (x y : V) : Prop := (pathFibre G ℓ x y).card ≤ p

/-- Raw-fibre heavy paths in their ordinary stationary SOURCE law. No
normalization on injectivity, endpoint uniformization, or pruning is hidden. -/
def pathTail (ℓ p : ℕ) : ℝ :=
  injectiveEvent G (pathGraph (ℓ+1))
    (fun φ => p < (pathFibre G ℓ (φ 0) (φ (Fin.last ℓ))).card)

theorem pathTail_nonneg (ℓ p : ℕ) : 0 ≤ pathTail G ℓ p := injectiveEvent_nonneg G _ _

namespace UnitPaths

/-- Internal arm count `l`; the actual long legs have `l+1` edges. -/
def lengths (B l : ℕ) : Option (Fin B) → ℕ
  | none => 0
  | some _ => l

abbrev Vertex (B l : ℕ) := Option (Fin B) ⊕ CoreVertex (lengths B l)
abbrev graph (B l : ℕ) := spider (lengths B l)

theorem lengths_eq_profile (B l : ℕ) : lengths B l = profile B 1 (l+1) := by
  funext i
  cases i <;> simp [lengths,profile]

theorem graph_eq_target (B l : ℕ) : graph B l = target B 1 (l+1) := by
  rfl

@[simp] theorem core_count (B l : ℕ) : Fintype.card (CoreVertex (lengths B l)) = B*l+1 := by
  simp [CoreVertex,Arm,lengths,Fintype.sum_option]

@[simp] theorem edges (B l : ℕ) : (graph B l).edgeFinset.card = B*(l+1)+1 := by
  rw [spider_edge_count]
  simp [lengths,Fintype.sum_option,Nat.add_comm]

/-- Every long leg in its entirety. -/
def longCopy (B l : ℕ) (i : Fin B) : Copy (pathGraph (l+2)) (graph B l) :=
  (legEmbedding (lengths B l) (some i)).toCopy

@[simp] theorem longCopy_zero (B l : ℕ) (i : Fin B) : longCopy B l i 0 = .inr none :=
  legVertex_zero _ _
@[simp] theorem longCopy_last (B l : ℕ) (i : Fin B) :
    longCopy B l i (Fin.last (l+1)) = .inl (some i) := legVertex_last (lengths B l) (some i)
@[simp] theorem longCopy_internal (B l : ℕ) (i : Fin B) (j : Fin l) :
    longCopy B l i ⟨j.val+1,by have := j.isLt; omega⟩ = .inr (some ⟨some i,j⟩) :=
  legVertex_internal (lengths B l) (some i) j

/-- Prefix source starts at the ORIGINAL short root, not at a newly output
root or a folded copy of an internal vertex. -/
def prefixMap (B l : ℕ) (i : Fin B) (j : Fin l) (x : Fin (j.val+3)) : Vertex B l :=
  if h : x.val = 0 then .inl none
  else legVertex (lengths B l) (some i) ⟨x.val-1,by have := x.isLt; have := j.isLt; dsimp [lengths]; omega⟩

@[simp] theorem prefixMap_zero (B l : ℕ) (i : Fin B) (j : Fin l) :
    prefixMap B l i j 0 = .inl none := by simp [prefixMap]

@[simp] theorem prefixMap_one (B l : ℕ) (i : Fin B) (j : Fin l) :
    prefixMap B l i j ⟨1,by omega⟩ = .inr none := by
  simp only [prefixMap,show ¬(1 : ℕ) = 0 by omega,dif_neg,Nat.sub_self]
  exact legVertex_zero _ _

@[simp] theorem prefixMap_last (B l : ℕ) (i : Fin B) (j : Fin l) :
    prefixMap B l i j (Fin.last (j.val+2)) = .inr (some ⟨some i,j⟩) := by
  simp only [prefixMap,Fin.val_last,show j.val+2 ≠ 0 by omega,dif_neg]
  have hidx : j.val+2-1 = j.val+1 := by omega
  simp only [hidx]
  exact legVertex_internal (lengths B l) (some i) j

lemma long_ne_short (B l : ℕ) (i : Fin B) (x : Fin (l+2)) :
    legVertex (lengths B l) (some i) x ≠ .inl none := by
  unfold legVertex
  split_ifs <;> simp

theorem prefixMap_injective (B l : ℕ) (i : Fin B) (j : Fin l) :
    Function.Injective (prefixMap B l i j) := by
  intro x y h
  by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
  · exact Fin.ext (hx.trans hy.symm)
  · simp only [prefixMap,dif_pos hx,dif_neg hy] at h
    exact (long_ne_short B l i _ h.symm).elim
  · simp only [prefixMap,dif_neg hx,dif_pos hy] at h
    exact (long_ne_short B l i _ h).elim
  · simp only [prefixMap,dif_neg hx,dif_neg hy] at h
    have hh := congrArg Fin.val (legVertex_injective (lengths B l) (some i) h)
    apply Fin.ext
    change x.val-1 = y.val-1 at hh
    omega

def prefixCopy (B l : ℕ) (i : Fin B) (j : Fin l) : Copy (pathGraph (j.val+3)) (graph B l) where
  toHom := {
    toFun := prefixMap B l i j
    map_rel' := by
      intro x y h
      rw [pathGraph_adj] at h
      by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
      · omega
      · have hy' : y = ⟨1,by omega⟩ := Fin.ext (by change y.val = 1; omega)
        have hx' : x = 0 := Fin.ext hx
        rw [hx',hy',prefixMap_zero,prefixMap_one]
        rfl
      · have hx' : x = ⟨1,by omega⟩ := Fin.ext (by change x.val = 1; omega)
        have hy' : y = 0 := Fin.ext hy
        rw [hx',hy',prefixMap_one,prefixMap_zero]
        rfl
      · simp only [prefixMap,dif_neg hx,dif_neg hy]
        rw [legVertex_adj_iff]
        change x.val-1+1 = y.val-1 ∨ y.val-1+1 = x.val-1
        omega }
  injective' := prefixMap_injective B l i j

@[simp] theorem prefixCopy_apply (B l : ℕ) (i : Fin B) (j : Fin l) (x : Fin (j.val+3)) :
    prefixCopy B l i j x = prefixMap B l i j x := rfl

/-- All and only the paths actually used by the fibre cover. -/
abbrev Test (B l : ℕ) := Fin B ⊕ (Fin B × Fin l)

def testLength (B l : ℕ) : Test B l → ℕ
  | .inl _ => l+1
  | .inr (_,j) => j.val+2

def testCopy (B l : ℕ) : (x : Test B l) → Copy (pathGraph (testLength B l x+1)) (graph B l)
  | .inl i => longCopy B l i
  | .inr (i,j) => prefixCopy B l i j

theorem testLength_le (B l : ℕ) (x : Test B l) : testLength B l x ≤ l+1 := by
  cases x with
  | inl _ => exact le_rfl
  | inr z => have := z.2.isLt; change z.2.val+2 ≤ l+1; omega

/-- The fibre conditions concern actual root pairs in the original host. -/
def Selected (B l p : ℕ) (φ : Vertex B l → V) : Prop :=
  (∀ i : Fin B, PathLight G (l+1) p (φ (.inr none)) (φ (.inl (some i)))) ∧
  ∀ (i : Fin B) (j : Fin l),
    PathLight G (j.val+2) p (φ (.inl none)) (φ (.inr (some ⟨some i,j⟩)))

theorem selected_iff (B l p : ℕ) (φ : Vertex B l → V) :
    Selected G B l p φ ↔ ∀ x : Test B l,
      ¬ p < (pathFibre G (testLength B l x) ((φ ∘ testCopy B l x) 0)
        ((φ ∘ testCopy B l x) (Fin.last (testLength B l x)))).card := by
  simp only [Selected,Sum.forall,Prod.forall,testCopy,testLength,Function.comp_apply,
    longCopy_zero,longCopy_last,prefixCopy_apply,prefixMap_zero,prefixMap_last,not_lt,PathLight]

theorem test_tail_sum_four (B p : ℕ) :
    (∑ x : Test B 3, pathTail G (testLength B 3 x) p) =
      (B : ℝ)*pathTail G 2 p + (B : ℝ)*pathTail G 3 p + 2*B*pathTail G 4 p := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [testLength]
  simp only [Fin.sum_univ_three,Fin.val_zero,Fin.val_one]
  norm_num only [show (2 : Fin 3).val = 2 from rfl]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end UnitPaths
end Erdos571.SpiderUpper
