import Submission.ClustersDefs

/-! An oriented partial linkage of the edges, before following the chains. -/
namespace EG.PF
open Finset

abbrev width {E : ES} (e : E) : ℕ := e.val.2 - e.val.1

def Inside (a b c : ℕ) := a < c ∧ c < b ∨ b < c ∧ c < a

noncomputable def sources {I : Type*} [Fintype I] (R : I → I → Prop) : Finset I := by
  classical exact univ.filter (fun i => ∀ j, ¬R j i)

noncomputable def sinks {I : Type*} [Fintype I] (R : I → I → Prop) : Finset I := by
  classical exact univ.filter (fun i => ∀ j, ¬R i j)

@[simp] theorem mem_sources {I : Type*} [Fintype I] {R : I → I → Prop} {i : I} :
    i ∈ sources R ↔ ∀ j, ¬R j i := by classical simp [sources]

@[simp] theorem mem_sinks {I : Type*} [Fintype I] {R : I → I → Prop} {i : I} :
    i ∈ sinks R ↔ ∀ j, ¬R i j := by classical simp [sinks]

structure Routing (E : ES) (S : VS) where
  src : E → ℕ
  dst : E → ℕ
  src_mem : ∀ i, src i ∈ S
  dst_mem : ∀ i, dst i ∈ S
  diff : ∀ i, src i ≠ dst i
  edge_eq : ∀ i, ed (src i) (dst i) = i.val
  turn : E → E → Prop
  next_uniq : ∀ {i j k}, turn i j → turn i k → j = k
  prev_uniq : ∀ {i j k}, turn i k → turn j k → i = j
  fit : ∀ {i j}, turn i j → dst i = src j
  inside : ∀ {i j}, turn i j → Inside (src i) (dst i) (dst j)
  shrink : ∀ {i j}, turn i j → width j < width i
  start_bound : ∀ x, ((sources turn).filter (fun i => src i = x)).card ≤ 4
  end_bound : ∀ x, ((sinks turn).filter (fun i => dst i = x)).card ≤ 4

end EG.PF
