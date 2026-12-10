import Submission.E101.Bridge.DirectionLab
import Submission.E101.Bridge.DirectionSpecial

/-! # Transfer the two laws through one common, original real camera -/
namespace E101.Bridge.Direction
open Camera Camera.Breadth Process Periods Terminal.Sampler Matrix
open scoped Classical
noncomputable section
variable {k : Subfield ℝ} {m r n : ℕ} {σ : Equiv.Perm Role} {α : k}
variable {gap : ℝ} {x : Code} {q : Flag → V k m} {P S : Finset Cell}
variable (T : Special gap x q σ α r n P)

/-- Outside covector normalization is by name. The fourth private multiplier
can be either sign and is not obtained by dividing one of its coordinates. -/
theorem calibrated_of_selected (ha : α ≠ 0) (hb : 1-α ≠ 0) (F : (Fin m → ℝ) →ₗ[ℝ] Col) (reads : Reads x q F)
    (sub : S ⊆ P) (length : Flag → Fin m → ℝ) (selected : ∀ p ∈ S,
      outside T p 1-outside T p 0 = length (key x σ p 3) ∧ ∃ u : ℝˣ, length (key x σ p 3) = (u:ℝ) • extendVec ℝ (q (key x σ p 3))) :
    Calibrated x S σ (lambda (α:ℝ)) := by
  let o i := extendVec ℝ (aff T.covector (q i))
  let R (i : Flag) : Role → Fin m → ℝ := ![(α:ℝ) • o i,(1-(α:ℝ)) • o i,o i,(-(α:ℝ)) • length i]
  have na : (α:ℝ) ≠ 0 := by exact_mod_cast ha
  have nb : 1-(α:ℝ) ≠ 0 := by exact_mod_cast hb
  have outsider (p) (hp : p ∈ S) (j : Role) (hj : j ≠ 3) : ∃ u : ℝˣ, o (key x σ p j) = (u:ℝ) • extendVec ℝ (q (key x σ p j)) := by
    change ∃ u : ℝˣ, outside T p j = _; rw [outside_eq T (sub hp)]
    exact real_unit (ray_trans (aff_ray (mt (T.zero _ (sub hp) j).mp hj)) (at_key T (sub hp) j))
  have times {v w : Fin m → ℝ} {a : ℝ} (nz : a ≠ 0) (h : ∃ u : ℝˣ, v = (u:ℝ) • w) : ∃ u : ℝˣ, a • v = (u:ℝ) • w := by
    obtain ⟨u,rfl⟩ := h; exact ⟨Units.mk0 a nz*u,(mul_smul ..).symm⟩
  have align (p) (hp : p ∈ S) (j : Role) : ∃ u : ℝˣ, R (key x σ p j) j = (u:ℝ) • extendVec ℝ (q (key x σ p j)) := by
    fin_cases j
    · exact times na (outsider p hp 0 (by decide))
    · exact times nb (outsider p hp 1 (by decide))
    · exact outsider p hp 2 (by decide)
    · exact times (neg_ne_zero.mpr na) (selected p hp).2
  let seen (j : Role) (i : Flag) (t : ℝˣ) := F (R i j) = (t:ℝ) • labCol x.vel x.off i
  let s (j : Role) (i : Flag) := if h : ∃ t, seen j i t then h.choose else 1
  have evaluate (p) (hp : p ∈ S) (j : Role) : lab x s σ p j = F (R (key x σ p j) j) := by
    let i := key x σ p j
    obtain ⟨u,eu⟩ := align p hp j
    obtain ⟨v,ev⟩ := reads i (T.valid.nameLaw.isRep_repOf (i := (p,σ j)) (row_live T (sub hp))).1
    have ex : ∃ t, seen j i t := ⟨u*v,by change F (R (key x σ p j) j) = _; rw [eu,map_smul,ev,smul_smul]; rfl⟩
    change ((s j i):ℝ) • _ = _; simp only [s,dif_pos ex]; exact ex.choose_spec.symm
  refine ⟨s,?_⟩; intro p hp
  simp only [evaluate p hp,← map_add,← map_smul]
  constructor
  · exact congrArg F (first_sum T (sub hp))
  · apply congrArg F
    change (-(α:ℝ)) • length (key x σ p 3) = (α:ℝ) • outside T p 0 + lambda (α:ℝ) • ((1-(α:ℝ)) • outside T p 1)
    rw [←(selected p hp).1,smul_sub,smul_smul,lambda,div_mul_cancel₀ _ nb]
    simp only [neg_smul]; abel

include T

/-- A calibrated actual crop, uniformly in the physical camera, dimension,
role order and side. It is in the original (possibly masked) code. -/
theorem calibrated_crop (ha : α ≠ 0) (hb : 1-α ≠ 0) {F : (Fin m → ℝ) →ₗ[ℝ] Col} (reads : Reads x q F)
    {K N : ℕ} (hK : 0 < K) (budget : (Core.names (Core.table n x) P).card ≤ N) (mass : N*N ≤ K*P.card) :
    ∃ S ⊆ P, N*N ≤ lengthCost K*S.card ∧ Calibrated x S σ (lambda (α:ℝ)) := by
  obtain ⟨Q,sub,_,_,S,ss,L,rich,sel⟩ := special_exit T ha hb hK budget mass
  exact ⟨S,ss.trans sub,rich,calibrated_of_selected T ha hb F reads (ss.trans sub) L sel⟩

end
end E101.Bridge.Direction
