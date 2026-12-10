import Submission.TuranLower.Power
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The endpoint-rooted path of length `m+2`, in the edge-list presentation of
`ordinary_power_lower`. Its power is the ordinary theta graph. -/
namespace TuranTheta
open TuranLower SimpleGraph
open scoped Sym2

/-- Number vertices consecutively from left to right. -/
def pos (m : ℕ) : BaseVert 2 (m+1) → ℕ
  | .inl r => if r = 0 then 0 else m+2
  | .inr i => i.val+1

def label (m i : ℕ) : BaseVert 2 (m+1) :=
  if i = 0 then .inl 0 else if h : i < m+2 then .inr ⟨i-1, by omega⟩ else .inl 1

lemma pos_label (m i : ℕ) (hi : i ≤ m+2) : pos m (label m i) = i := by
  unfold label; split <;> rename_i h
  · simp [pos, h]
  split <;> simp [pos] <;> omega

def rootedPath (m : ℕ) : Pattern 2 (m+1) (m+2) where
  src e := label m e
  dst e := label m (e+1 : ℕ)
  loopFree e h := by
    have := congrArg (pos m) h
    simp only [pos_label m _ (by omega : (e:ℕ) ≤ m+2),
      pos_label m _ (by omega : (e:ℕ)+1 ≤ m+2)] at this
    omega
  simple := by
    intro e f h
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      have h₃ := congrArg (pos m) h₁ <;> have h₄ := congrArg (pos m) h₂ <;>
      simp only [pos_label m _ (by omega : (e:ℕ) ≤ m+2),
        pos_label m _ (by omega : (f:ℕ) ≤ m+2), pos_label m _ (by omega : (e:ℕ)+1 ≤ m+2),
        pos_label m _ (by omega : (f:ℕ)+1 ≤ m+2)] at h₃ h₄ <;> exact Fin.ext (by omega)
  touchesFree e := by
    by_cases h : e.val = 0
    · exact ⟨0, Or.inr (by simp [h, label])⟩
    · exact ⟨⟨e.val-1, by omega⟩, Or.inl (by simp [label, h, e.isLt])⟩

abbrev theta (m t : ℕ) := (rootedPath m).power t

lemma theta_adj_elim {m t : ℕ} {a b : PowerVert 2 (m+1) t} (h : (theta m t).Adj a b) :
    ∃ j : Fin t, ∃ e : Fin (m+2),
      (a = place j (label m e) ∧ b = place j (label m (e+1 : ℕ))) ∨
      (b = place j (label m e) ∧ a = place j (label m (e+1 : ℕ))) := by
  obtain ⟨⟨⟨j,e⟩, he⟩,_⟩ := (fromEdgeSet_adj _).mp h
  rcases Sym2.eq_iff.mp he.symm with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨j,e,Or.inl ⟨h₁,h₂⟩⟩
  · exact ⟨j,e,Or.inr ⟨h₂,h₁⟩⟩

def layer {m t : ℕ} : PowerVert 2 (m+1) t → ℕ := fun v ↦ pos m (v.map id Prod.snd)

@[simp] lemma layer_place {m t : ℕ} (j : Fin t) (a : BaseVert 2 (m+1)) :
    layer (place j a) = pos m a := by cases a <;> rfl

theorem theta_bipartite (m t : ℕ) : (theta m t).IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ (⟨layer v % 2, by omega⟩ : Fin 2)) ?_⟩
  intro a b hab heq
  have hv := congrArg Fin.val heq
  obtain ⟨j,e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := theta_adj_elim hab <;>
    simp only [layer_place, pos_label m _ (by omega : (e:ℕ) ≤ m+2),
      pos_label m _ (by omega : (e:ℕ)+1 ≤ m+2)] at hv <;> omega

end TuranTheta
