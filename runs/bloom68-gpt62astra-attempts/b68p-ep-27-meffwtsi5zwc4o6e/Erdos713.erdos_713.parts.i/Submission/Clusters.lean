import Submission.ClusterPacking
import Submission.PrepareScales

/-!
# Local models and packing for the capacity gate

`E713.clusters` extracts disjoint clusters of ordinary vertices from a prepared host.
The accuracy is chosen before the gate. Only the type bound and the order threshold
depend on the positive macro radius; the target accuracy does not.
-/
namespace E713
open Finset SimpleGraph Gate Filter
noncomputable section

/-- The cluster inputs for the dense-block quotient on the original labelled host. -/
theorem clusters (η : ℝ) (hη : 0 < η) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ k : ℕ in atTop, ∀ τ : ℝ, 0 < τ → τ ≤ 1/4 →
      ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), Prepared G k τ β →
        ∃ (N : ℕ) (C : Fin N → Finset (Fin n)), Quotient.Input (k := k) G C η := by
  let a := min η 1 / 100
  let β := (a^2)^2 / 100
  have ha : 0 < a := div_pos (lt_min hη zero_lt_one) (by norm_num)
  have small : a ≤ 1/100 := by dsimp [a]; linarith [min_le_right η 1]
  have acc : 60*a ≤ η := by
    have h : 100*a ≤ η := by dsimp [a]; linarith [min_le_left η 1]
    linarith only [h,ha]
  have hβ : 0 < β := by dsimp only [β]; positivity
  have tiny : 8*β ≤ (a^2)^2 := by dsimp only [β]; linarith [sq_nonneg (a^2)]
  have beta : β ≤ a^2 := by
    have l : a^2 ≤ 1 := by nlinarith only [mul_nonneg ha.le (show 0 ≤ 1-a by linarith),small]
    nlinarith only [tiny,hβ,mul_nonneg (sq_nonneg a) (sub_nonneg.mpr l)]
  refine ⟨β,hβ,?_⟩
  filter_upwards [Prepare.eventually_gate_bounds (sq_pos_of_pos ha)] with k hk
  obtain ⟨_,hr,_,capHi,_⟩ := hk
  have sHi : (s k : ℝ) ≤ (1+a^2)*r k :=
    (Nat.cast_le.mpr (Nat.le_add_right (s k) (extra k))).trans capHi
  let K := (1+β)*Real.sqrt (r k)
  have scale_eq (n : ℕ) : Quotient.d0 k n = Real.sqrt (r k)*Real.sqrt n :=
    Real.sqrt_mul (Nat.cast_nonneg _) _
  have root_le (n : ℕ) : Real.sqrt n ≤ Quotient.d0 k n := by
    rw [scale_eq]; simpa using mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr hr) (Real.sqrt_nonneg (n : ℝ))
  intro τ hτ radius
  obtain ⟨M,hM⟩ := Cluster.bounded_macro k (K := K) hτ
  have grow : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have large := (grow.const_mul_atTop (sq_pos_of_pos ha)).eventually_ge_atTop (((M+1)*(2^M*h k) : ℕ) : ℝ)
  filter_upwards [hM,large,eventually_ge_atTop 1] with n macroSize finiteCost hn G P
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hD := (Real.sqrt_pos.mpr npos).trans_le (root_le n)
  have deg (x) : ((nb G x).card : ℝ) ≤ K*Real.sqrt n :=
    (P.degree x).trans_eq (by rw [scale_eq]; dsimp only [K]; ring)
  apply Cluster.pack P (M := M) (a := a) _ hβ.le tiny acc
  refine ⟨P.free,ha,small,beta,hD,hr,sHi,P.degree,?_,macroSize G P.free deg,
    finiteCost.trans (mul_le_mul_of_nonneg_left (root_le n) (sq_nonneg a))⟩
  nlinarith only [mul_le_mul_of_nonneg_right radius (Real.sqrt_nonneg (n : ℝ)),root_le n,Real.sqrt_nonneg (n : ℝ)]

end
end E713
