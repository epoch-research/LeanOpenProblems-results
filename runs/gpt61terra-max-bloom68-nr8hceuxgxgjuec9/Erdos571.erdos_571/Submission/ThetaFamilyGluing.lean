import Submission.ThetaFamilyEmbedding
import Submission.ThetaFamilySpider

/-!
# Gluing two rooted branch systems into a theta graph

The two rooted branch systems may have different lengths, including zero.
Connecting corresponding tips by edges yields a theta graph provided the
systems are vertex-disjoint.  This is a non-induced embedding criterion and
is useful in tree-layer arguments for theta extremal bounds.
-/

open SimpleGraph
open scoped Classical

namespace E571ThetaFamily

/-- A system of `p` paths of length `t` with a common root and no other
intersections.  This definition also handles zero-length branches. -/
def BranchData {V : Type*} (G : SimpleGraph V) (t p : ℕ)
    (f : Fin p → Fin (t+1) → V) : Prop :=
  (∀ i u v, (pathGraph (t+1)).Adj u v → G.Adj (f i u) (f i v)) ∧
  (∀ i j u v, f i u = f j v → u = v ∧ (u.val = 0 ∨ i = j)) ∧
  (∀ i j, f i ⟨0, by omega⟩ = f j ⟨0, by omega⟩)

/-- Travel along the left branch, then cross the joining edge, then travel
backward along the right branch. -/
def joinBranches {V : Type*} (t s p : ℕ)
    (L : Fin p → Fin (t+1) → V) (R : Fin p → Fin (s+1) → V)
    (i : Fin p) (u : Fin (t+1+s+1)) : V :=
  if hu : u.val ≤ t then L i ⟨u.val, by omega⟩
  else R i ⟨t+1+s-u.val, by have := u.isLt; omega⟩

theorem joinBranches_left {V : Type*} (t s p : ℕ)
    (L : Fin p → Fin (t+1) → V) (R : Fin p → Fin (s+1) → V)
    (i : Fin p) (u : Fin (t+1+s+1)) (hu : u.val ≤ t) :
    joinBranches t s p L R i u = L i ⟨u.val, by omega⟩ := by
  simp only [joinBranches, dif_pos hu]

theorem joinBranches_right {V : Type*} (t s p : ℕ)
    (L : Fin p → Fin (t+1) → V) (R : Fin p → Fin (s+1) → V)
    (i : Fin p) (u : Fin (t+1+s+1)) (hu : t < u.val) :
    joinBranches t s p L R i u = R i ⟨t+1+s-u.val, by have := u.isLt; omega⟩ := by
  simp only [joinBranches, dif_neg (show ¬u.val ≤ t by omega)]

set_option maxHeartbeats 1000000 in
/-- Two disjoint rooted branch systems, joined tip by tip, give `p`
length-`t+1+s` paths with precisely common endpoints. -/
theorem disjointPaths_of_joined_branches {V : Type*} (G : SimpleGraph V)
    (t s p : ℕ) (L : Fin p → Fin (t+1) → V) (R : Fin p → Fin (s+1) → V)
    (hL : BranchData G t p L) (hR : BranchData G s p R)
    (hdisjoint : ∀ i j u v, L i u ≠ R j v)
    (hjoin : ∀ i, G.Adj (L i ⟨t, by omega⟩) (R i ⟨s, by omega⟩)) :
    DisjointPathFamily G (t+1+s) p := by
  let f := joinBranches t s p L R
  have hforward (i : Fin p) (u v : Fin (t+1+s+1)) (huv : u.val+1 = v.val) :
      G.Adj (f i u) (f i v) := by
    by_cases hu : u.val ≤ t
    · by_cases hv : v.val ≤ t
      · change G.Adj (joinBranches t s p L R i u) (joinBranches t s p L R i v)
        rw [joinBranches_left t s p L R i u hu, joinBranches_left t s p L R i v hv]
        apply hL.1
        rw [pathGraph_adj]
        exact Or.inl huv
      · have hule : u.val = t := by omega
        have hvle : v.val = t+1 := by omega
        have hv' : t < v.val := by omega
        change G.Adj (joinBranches t s p L R i u) (joinBranches t s p L R i v)
        rw [joinBranches_left t s p L R i u hu, joinBranches_right t s p L R i v hv']
        have huidx : (⟨u.val, by omega⟩ : Fin (t+1)) = ⟨t, by omega⟩ := Fin.ext hule
        have hvidx : (⟨t+1+s-v.val, by have := v.isLt; omega⟩ : Fin (s+1)) =
            ⟨s, by omega⟩ := by
          apply Fin.ext
          change t+1+s-v.val = s
          omega
        rw [huidx, hvidx]
        exact hjoin i
    · have hu' : t < u.val := by omega
      have hv' : t < v.val := by omega
      change G.Adj (joinBranches t s p L R i u) (joinBranches t s p L R i v)
      rw [joinBranches_right t s p L R i u hu', joinBranches_right t s p L R i v hv']
      apply hR.1
      rw [pathGraph_adj]
      right
      change (t+1+s-v.val)+1 = t+1+s-u.val
      have := u.isLt
      have := v.isLt
      omega
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i u v huv
    rcases (pathGraph_adj.mp huv) with h | h
    · exact hforward i u v h
    · exact (hforward i v u h).symm
  · intro i j u hend
    rcases hend with hzero | hlast
    · have hu : u.val ≤ t := by omega
      change joinBranches t s p L R i u = joinBranches t s p L R j u
      rw [joinBranches_left t s p L R i u hu, joinBranches_left t s p L R j u hu]
      have hidx : (⟨u.val, by omega⟩ : Fin (t+1)) = ⟨0, by omega⟩ := Fin.ext hzero
      rw [hidx]
      exact hL.2.2 i j
    · have hu : t < u.val := by omega
      change joinBranches t s p L R i u = joinBranches t s p L R j u
      rw [joinBranches_right t s p L R i u hu, joinBranches_right t s p L R j u hu]
      have hidx : (⟨t+1+s-u.val, by have := u.isLt; omega⟩ : Fin (s+1)) =
          ⟨0, by omega⟩ := by
        apply Fin.ext
        change t+1+s-u.val = 0
        omega
      rw [hidx]
      exact hR.2.2 i j
  · intro i j u v huv
    change joinBranches t s p L R i u = joinBranches t s p L R j v at huv
    by_cases hu : u.val ≤ t
    · by_cases hv : v.val ≤ t
      · rw [joinBranches_left t s p L R i u hu, joinBranches_left t s p L R j v hv] at huv
        obtain ⟨heq, hor⟩ := hL.2.1 i j _ _ huv
        have hval : (⟨u.val, by omega⟩ : Fin (t+1)).val =
            (⟨v.val, by omega⟩ : Fin (t+1)).val := congrArg Fin.val heq
        refine ⟨Fin.ext hval, ?_⟩
        rcases hor with hz | hij
        · exact Or.inl (Or.inl hz)
        · exact Or.inr hij
      · have hv' : t < v.val := by omega
        rw [joinBranches_left t s p L R i u hu, joinBranches_right t s p L R j v hv'] at huv
        exact False.elim (hdisjoint i j _ _ huv)
    · have hu' : t < u.val := by omega
      by_cases hv : v.val ≤ t
      · rw [joinBranches_right t s p L R i u hu', joinBranches_left t s p L R j v hv] at huv
        exact False.elim (hdisjoint j i _ _ huv.symm)
      · have hv' : t < v.val := by omega
        rw [joinBranches_right t s p L R i u hu', joinBranches_right t s p L R j v hv'] at huv
        obtain ⟨heq, hor⟩ := hR.2.1 i j _ _ huv
        have hval : t+1+s-u.val = t+1+s-v.val := congrArg Fin.val heq
        have := u.isLt
        have := v.isLt
        have huv' : u = v := Fin.ext (by omega)
        refine ⟨huv', ?_⟩
        rcases hor with hz | hij
        · change t+1+s-u.val = 0 at hz
          exact Or.inl (Or.inr (by omega))
        · exact Or.inr hij

/-- The joined branch systems contain the actual single theta graph. -/
theorem theta_contained_of_joined_branches {V : Type*} (G : SimpleGraph V)
    (t s p : ℕ) (hk : 2 ≤ t+1+s) (hp : 0 < p)
    (L : Fin p → Fin (t+1) → V) (R : Fin p → Fin (s+1) → V)
    (hL : BranchData G t p L) (hR : BranchData G s p R)
    (hdisjoint : ∀ i j u v, L i u ≠ R j v)
    (hjoin : ∀ i, G.Adj (L i ⟨t, by omega⟩) (R i ⟨s, by omega⟩)) :
    (theta (t+1+s) hk p).IsContained G :=
  theta_contained_of_disjointPaths G _ hk p hp
    (disjointPaths_of_joined_branches G t s p L R hL hR hdisjoint hjoin)

/-- The previously constructed spider branches satisfy the abstract branch
interface, including exact disjointness. -/
theorem spider_branchData (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    BranchData (spider k hk p hp) (k-1) p
      (fun i u => spiderThread k hk p hp i ⟨u.val, by have := u.isLt; omega⟩) := by
  constructor
  · intro i u v huv
    apply spiderThread_adj k hk p hp
    simpa only [pathGraph_adj] using huv
  constructor
  · intro i j u v heq
    obtain ⟨huv, hcase⟩ := (spiderThread_eq_iff k hk p hp i j _ _).mp heq
    have hval : (⟨u.val, by have := u.isLt; omega⟩ : Fin k).val =
        (⟨v.val, by have := v.isLt; omega⟩ : Fin k).val := congrArg Fin.val huv
    exact ⟨Fin.ext hval, hcase⟩
  · intro i j
    change spiderThread k hk p hp i ⟨0, by omega⟩ =
      spiderThread k hk p hp j ⟨0, by omega⟩
    rw [spiderThread_first, spiderThread_first]

/-- Every prescribed root in a finite graph of minimum degree at least
`p*t` is the common root of `p` vertex-disjoint length-`t` branches.  The
zero-length case is included. -/
theorem exists_rooted_branchData {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (t p : ℕ) (hp : 0 < p)
    (hmin : ∀ w, p*t ≤ G.degree w) :
    ∃ f : Fin p → Fin (t+1) → V, BranchData G t p f ∧
      ∀ i, f i ⟨0, by omega⟩ = z := by
  by_cases ht : t = 0
  · subst t
    refine ⟨fun _ _ => z, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i u v huv
      have heq : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
      subst v
      exact False.elim ((pathGraph 1).irrefl huv)
    · intro i j u v huv
      refine ⟨Fin.ext (by have := u.isLt; have := v.isLt; omega), Or.inl ?_⟩
      have := u.isLt
      omega
    · intro i j
      rfl
    · intro i
      rfl
  · have hk : 2 ≤ t+1 := by omega
    have hmin' : ∀ w, p*((t+1)-1) ≤ G.degree w := by
      simpa using hmin
    obtain ⟨f, hroot, hadj, hcollision⟩ :=
      exists_rooted_disjoint_branches G z (t+1) hk p hp hmin'
    refine ⟨f, ⟨hadj, ?_, ?_⟩, hroot⟩
    · intro i j u v h
      exact (hcollision i j u v).mp h
    · intro i j
      exact (hroot i).trans (hroot j).symm

end E571ThetaFamily
