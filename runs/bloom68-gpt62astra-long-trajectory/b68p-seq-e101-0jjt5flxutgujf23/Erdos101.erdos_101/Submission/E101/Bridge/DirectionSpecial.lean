import Submission.E101.Bridge.DirectionNames
import Submission.E101.Bridge.DirectionFibers

/-! # One privately calibrated fourth vector per actual fourth name -/
namespace E101.Bridge.Direction
open Camera Camera.Breadth Process Finset Function Submodule Terminal.Sampler
open scoped Classical Pointwise
noncomputable section
local instance (priority := high) (m : ℕ) : DecidableEq (Fin m → ℝ) := fun u v => Classical.propDecidable (u=v)

variable {k : Subfield ℝ} {m r n : ℕ} {σ : Equiv.Perm Role} {α : k}
variable {gap : ℝ} {x : Code} {q : Flag → V k m} {P : Finset Cell}
variable (T : Special gap x q σ α r n P)

/-- Apply the finite projection lemma in name space. `N` is the linear
name budget, not necessarily the physical side `n`. Distinct chosen rows
remain actual original rows, with their original fourth-name key. -/
theorem special_exit (ha : α ≠ 0) (hb : 1-α ≠ 0) {K N : ℕ} (hK : 0 < K)
    (budget : (Core.names (Core.table n x) P).card ≤ N) (mass : N*N ≤ K*P.card) :
    ∃ Q ⊆ P, N*N ≤ restrictionCost K*Q.card ∧
      (Q.image (fun p => outside T p 1) - Q.image (fun p => outside T p 0)).card ≤ projectionCost (restrictionCost K)*N ∧
      ∃ S ⊆ Q, ∃ length : Flag → Fin m → ℝ, N*N ≤ lengthCost K*S.card ∧ ∀ p ∈ S,
        outside T p 1-outside T p 0 = length (key x σ p 3) ∧
        ∃ u : ℝˣ, length (key x σ p 3) = (u:ℝ) • extendVec ℝ (q (key x σ p 3)) := by
  let a p := outside T p 0; let b p := outside T p 1; let c p := outside T p 2
  have width (j : Role) : (P.image (fun p => outside T p j)).card ≤ N :=
    (name_width T (fun i => extendVec ℝ (aff T.covector (q i))) j).trans budget
  have sumEq : (P.image fun p => (α:ℝ) • a p + (1-(α:ℝ)) • b p) = P.image c := image_congr fun p hp => (first_sum T hp).symm
  have hn : (1-(α:ℝ)) ≠ 0 := by exact_mod_cast hb
  obtain ⟨Q,sub,den,full,S,ss,L,rich,selected⟩ := direction_exit P a b (axis x q σ) (bearings T)
    (α := (α:ℝ)) (by exact_mod_cast ha) hn hK mass (width 0) (width 1)
    ((name_width T (fun i => extendVec ℝ (q i)) 3).trans budget) (by rw [sumEq]; exact width 2) (banks_inj T)
  refine ⟨Q,sub,den,full,S,ss,fun i => L (extendVec ℝ (q i)),rich,fun p hp => ⟨selected p hp,?_⟩⟩
  have h := sub (ss hp)
  change ∃ u : ℝˣ, L (axis x q σ p) = _
  rw [←selected p hp]
  change ∃ u : ℝˣ, outside T p 1-outside T p 0 = _
  rw [outside_eq T h,outside_eq T h,←map_sub]
  exact real_unit (ray_trans (T.normalized h).2 (at_key T h 3))

/-- Two selected actual difference vectors are equal precisely when their
fourth keys agree. This is an injectivity assertion on **used** keys only. -/
theorem selected_iff {S : Finset Cell} (sub : S ⊆ P) {L : Flag → Fin m → ℝ}
    (sel : ∀ p ∈ S, outside T p 1-outside T p 0 = L (key x σ p 3))
    {p t : Cell} (hp : p ∈ S) (ht : t ∈ S) :
    L (key x σ p 3) = L (key x σ t 3) ↔ key x σ p 3 = key x σ t 3 := by
  refine ⟨fun h => ?_,congrArg L⟩
  have eqn := (bearings T).key_of_diff (sub hp) (sub ht) ((sel p hp).trans (h.trans (sel t ht).symm))
  have same : q (key x σ p 3) = q (key x σ t 3) := extend_inj eqn
  have rp := T.valid.nameLaw.isRep_repOf (i := (p,σ 3)) (row_live T (sub hp))
  have rt := T.valid.nameLaw.isRep_repOf (i := (t,σ 3)) (row_live T (sub ht))
  exact T.valid.nameLaw.eq_of_isRep_same rp rt ((T.named _ _ rp.1 rt.1).mp ⟨1,by simp [same]⟩)

end
end E101.Bridge.Direction
