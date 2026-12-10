import Submission.SpiderUpperUnitPaths
import Submission.UnitFrontier

/-!
# Endpoint-rooted paths, with literal path and root maps

`EndpointPath.graph a` has `a` internal vertices and length `a+1`.
The two roots are exactly positions `0` and `a+1` of `pathGraph (a+2)`.
No internal position is used as a root by an identification in this file.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

namespace Erdos571.SpiderUpper
open SimpleGraph Finset RootedGraph RootedPacking StationaryTree TreeCut

namespace EndpointPath

abbrev Vertex (a : ℕ) := Option Unit ⊕ Fin a

def index (a : ℕ) : Vertex a ≃ Fin (a+2) where
  toFun
    | .inl none => 0
    | .inl (some _) => Fin.last (a+1)
    | .inr i => ⟨i.val+1,by have := i.isLt; omega⟩
  invFun j :=
    if h0 : j.val = 0 then .inl none
    else if h1 : j.val = a+1 then .inl (some ())
    else .inr ⟨j.val-1,by have := j.isLt; omega⟩
  left_inv := by
    rintro ((_ | ⟨⟩) | i)
    · simp
    · simp
    · simp [ne_of_lt i.isLt]
  right_inv := by
    intro j
    dsimp only
    split_ifs with h0 h1
    · apply Fin.ext; simpa using h0.symm
    · apply Fin.ext; simpa using h1.symm
    · apply Fin.ext
      change j.val-1+1 = j.val
      omega

@[simp] theorem index_first (a : ℕ) : index a (.inl none) = 0 := rfl
@[simp] theorem index_last (a : ℕ) (u : Unit) : index a (.inl (some u)) = Fin.last (a+1) := rfl
@[simp] theorem index_internal (a : ℕ) (i : Fin a) :
    index a (.inr i) = ⟨i.val+1,by have := i.isLt; omega⟩ := rfl

/-- The whole path, pulled back through the explicit endpoint equivalence. -/
def graph (a : ℕ) : SimpleGraph (Vertex a) := (pathGraph (a+2)).comap (index a)

def iso (a : ℕ) : graph a ≃g pathGraph (a+2) := Iso.comap (index a) _

theorem isTree (a : ℕ) : (graph a).IsTree :=
  (iso a).isTree_iff.mpr (BlockEntropy.Source.path_isTree (a+1))

theorem rootsIndependent (a : ℕ) (ha : 1 ≤ a) : RootsIndependent (graph a) := by
  rintro (_ | ⟨⟩) (_ | ⟨⟩)
  all_goals simp only [graph,SimpleGraph.comap_adj,index_first,index_last,pathGraph_adj,Fin.val_zero,Fin.val_last]
  all_goals omega

theorem edge_count (a : ℕ) : (graph a).edgeFinset.card = a+1 := by
  have h := (isTree a).card_edgeFinset
  have hc : Fintype.card (Vertex a) = a+2 := by simp [Vertex]; omega
  omega

/-- Endpoint evaluation, in the ordinary path source. -/
def output (a : ℕ) : Option Unit → Fin (a+2)
  | none => 0
  | some _ => Fin.last (a+1)

theorem output_injective (a : ℕ) : Function.Injective (output a) := by
  rintro (_ | ⟨⟩) (_ | ⟨⟩) h
  · rfl
  · have := congrArg Fin.val h
    simp only [output,Fin.val_zero,Fin.val_last] at this
    omega
  · have := congrArg Fin.val h
    simp only [output,Fin.val_zero,Fin.val_last] at this
    omega
  · rfl

@[simp] theorem iso_root (a : ℕ) (r : Option Unit) : iso a (.inl r) = output a r := by
  cases r <;> rfl

/-- The actual endpoint-root map; injectivity follows from positive ampleness. -/
def roots {V : Type*} (x y : V) : Option Unit → V := Option.elim' x (fun _ => y)

@[simp] theorem roots_first {V : Type*} (x y : V) : roots x y none = x := rfl
@[simp] theorem roots_last {V : Type*} (x y : V) : roots x y (some ()) = y := rfl

variable {V : Type*} (G : SimpleGraph V)

def Rich (a q : ℕ) (x y : V) : Prop := Ample (graph a) G (roots x y) q

theorem Rich.ne {a q : ℕ} {x y : V} (h : Rich G a q x y) (hq : 0 < q) : x ≠ y := by
  intro he
  have hh := h.root_injective hq (show roots x y none = roots x y (some ()) from he)
  cases hh

variable [Fintype V] [DecidableRel G.Adj]

/-- An ordinary, unrenormalized, injective source event. -/
def richTail (a q : ℕ) : ℝ := injectiveEvent G (pathGraph (a+2))
  (fun φ => Rich G a q (φ 0) (φ (Fin.last (a+1))))

theorem richTail_nonneg (a q : ℕ) : 0 ≤ richTail G a q := injectiveEvent_nonneg _ _ _

theorem richTail_antitone (a : ℕ) {q q' : ℕ} (h : q ≤ q') :
    richTail G a q' ≤ richTail G a q := by
  apply prob_mono
  intro φ hφ
  exact ⟨hφ.1,hφ.2.mono h⟩

/-- Literal endpoint-rooted copies and the corresponding ordinary path copies. -/
def copyEquiv (a : ℕ) : Copy (graph a) G ≃ Copy (pathGraph (a+2)) G where
  toFun f := f.comp (iso a).symm.toCopy
  invFun f := f.comp (iso a).toCopy
  left_inv f := by ext v; simp [Copy.comp_apply]
  right_inv f := by ext v; simp [Copy.comp_apply]

@[simp] theorem copyEquiv_first (a : ℕ) (f : Copy (graph a) G) :
    copyEquiv G a f 0 = f (.inl none) := by
  change f ((index a).symm (index a (.inl none))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem copyEquiv_last (a : ℕ) (f : Copy (graph a) G) :
    copyEquiv G a f (Fin.last (a+1)) = f (.inl (some ())) := by
  change f ((index a).symm (index a (.inl (some ())))) = _
  rw [Equiv.symm_apply_apply]

end EndpointPath
end Erdos571.SpiderUpper
