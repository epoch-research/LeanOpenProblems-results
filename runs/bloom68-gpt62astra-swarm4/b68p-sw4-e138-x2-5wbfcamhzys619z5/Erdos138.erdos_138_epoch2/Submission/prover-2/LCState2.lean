import Submission.LCCoarse
import Submission.LCProb
import Submission.LCShell

/-! # Coarse state words and baseline/tag dictionaries -/

namespace LogCut

abbrev TState (D : ℕ) := (Fin D → ℤ) × (Fin D → ℤ) × (Fin D → ℤ)

noncomputable def tstate {D : ℕ} (m : ℕ) (x z : Fin D → ℝ) : TState D :=
  (fun j => bin m (x j), fun j => bin m (z j), fun j => radbin m (z j))

open Finset

/-- Both offsets and both slopes are independent. In positive length `stateDictionary`
uses two ordinary dictionaries and a radial dictionary, costing `(14+14+37)*D`. -/
theorem tstateDictionary (m l D : ℕ) (hm : 0 < m) :
    ∃ S : Finset (Fin l → TState D), S.card ≤ (128*(m+1)*(l+1))^(65*D) ∧
      ∀ x u z v : Fin D → ℝ,
        (fun t : Fin l => tstate m (fun j => x j + (t.val : ℝ)*u j)
          (fun j => z j + (t.val : ℝ)*v j)) ∈ S := by
  cases l with
  | zero =>
    refine ⟨{(Fin.elim0 : Fin 0 → TState D)}, ?_, ?_⟩
    · rw [card_singleton]; exact Nat.one_le_pow _ _ (by positivity)
    · intro x u z v
      exact mem_singleton.mpr (funext fun t => t.elim0)
  | succ l => exact stateDictionary m (l+1) D hm (Nat.succ_pos _)

/-- A single table gives each bit at least a quarter of the sites on every
injective affine state word of length `L`. -/
theorem tstate_coarse (D m L : ℕ) (hm : 0 < m)
    (hbudget : (((128*(m+1)*(L+1))^(65*D) : ℕ) : ℚ) * 2 * (99/100 : ℚ)^L < 1) :
    ∃ e : TState D → Bool, ∀ x u z v : Fin D → ℝ,
      let w := fun t : Fin L => tstate m (fun j => x j + (t.val : ℝ)*u j)
        (fun j => z j + (t.val : ℝ)*v j)
      Function.Injective w → ∀ c : Bool, L ≤ 4 * (bitSites (fun t => e (w t)) c).card := by
  classical
  obtain ⟨S,hS,hmem⟩ := tstateDictionary m L D hm
  have hsmall : (S.card : ℚ) * 2 * (99/100 : ℚ)^L < 1 := by
    apply lt_of_le_of_lt _ hbudget
    gcongr
  obtain ⟨e,he⟩ := exists_coarse_balance S hsmall
  exact ⟨e, fun x u z v hinj c => he _ (hmem x u z v) hinj c⟩

/-- The baseline/tag word of every affine pair whose second path stays in a
single chart. The constants are chosen before `k,R`; the dependence on `R`
is only `R^6`, regardless of the dimension or the choice of baseline table. -/
theorem tstate_tagDictionary (D m : ℕ) (hm : 0 < m) (e : TState D → Bool) :
    ∃ H J : ℕ, ∀ k R : ℕ, 0 < k → 0 < R →
      ∃ W : Finset (Fin k → Bool × ((Fin D → ℤ) × ℤ)),
        W.card ≤ H*(k+1)^J*R^6 ∧
        ∀ x u z v : Fin D → ℝ,
          ShellChart (fun t : Fin k => fun j => z j + (t.val : ℝ)*v j) →
          (fun t : Fin k => (e (tstate m (fun j => x j + (t.val : ℝ)*u j)
            (fun j => z j + (t.val : ℝ)*v j)),
            shellRealTag k R (fun j => z j + (t.val : ℝ)*v j))) ∈ W := by
  classical
  let A := (128*(m+1))^(65*D)
  let B := 512^(14*D)*4*(2*D+2)^3
  refine ⟨A*B, 65*D + (28*D+3), ?_⟩
  intro k R _ hR
  obtain ⟨S,hS,hs⟩ := tstateDictionary m k D hm
  obtain ⟨T,hT,ht⟩ := shellRealDictionary k D R
  let baseline (w : Fin k → TState D) (t : Fin k) := e (w t)
  obtain ⟨W,hW,hw⟩ := shellPairDictionary (S.image baseline) T
  refine ⟨W, ?_, ?_⟩
  · calc
      W.card ≤ S.card * T.card := hW.trans (Nat.mul_le_mul_right _ card_image_le)
      _ ≤ (128*(m+1)*(k+1))^(65*D) * (B*(k+1)^(28*D+3)*R^6) :=
        Nat.mul_le_mul hS (hT.trans (shellRealDictionary_bound k D R hR))
      _ = A*B*(k+1)^(65*D + (28*D+3))*R^6 := by
        rw [mul_pow (128*(m+1)) (k+1), pow_add (k+1) (65*D) (28*D+3)]
        dsimp only [A]; ac_rfl
  · intro x u z v hchart
    exact hw _ (mem_image_of_mem baseline (hs x u z v)) _ (ht _ hchart)

end LogCut
