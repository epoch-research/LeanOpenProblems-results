import Submission.ConstructionBounds
import Submission.ConstructionResidues
import Submission.ConstructionSuccessor
import Submission.ConstructionCycle

/-! Distinctness of the subset sums of the constructed positive integer row. -/

namespace Erdos1Construction

/-- The tag and the cardinality-adjusted auxiliary sum are constant on each
auxiliary residue fiber modulo the translation parameter. -/
theorem residue_labels (k : ℕ) (u v : Cube k)
    (hres : auxT k ∣ X k u - X k v) :
    Y k u = Y k v ∧ X k u - X k v = auxT k * (H k u - H k v) := by
  have hN : ((auxN k).toNat : ℤ) = auxN k :=
    Int.toNat_of_nonneg (auxN_pos k).le
  have hT : ((auxT k).toNat : ℤ) = auxT k :=
    Int.toNat_of_nonneg (auxT_pos k).le
  have hnpos := auxN_pos k
  have htpos := auxT_pos k
  let F : Cube k → ℤ × ℤ := fun w => (Y k w, X k w - auxT k * H k w)
  have heq := two_jump_labels (auxN k).toNat (auxT k).toNat (X k) F
    (by omega) (by omega)
    (by rw [hT, hN]; exact (auxN_coprime_auxT k).symm)
    (by simpa only [hN] using X_mod_injective k)
    (by
      intro w
      obtain ⟨w', hjump, hlabel⟩ := successor_exists k w
      refine ⟨w', by simpa only [hT, hN] using hjump, ?_⟩
      intro hf
      rw [hT] at hf
      obtain ⟨hh, hy⟩ := hlabel hf
      apply Prod.ext
      · exact hy
      · dsimp [F]
        rw [hf, hh]
        ring)
    u v (by simpa only [hT] using hres)
  have hy : Y k u = Y k v := congrArg Prod.fst heq
  have hx : X k u - auxT k * H k u = X k v - auxT k * H k v :=
    congrArg Prod.snd heq
  exact ⟨hy, by linear_combination hx⟩

/-- Every level of the construction has distinct subset sums. -/
theorem Z_injective (k : ℕ) : Function.Injective (Z k) := by
  have hi := target_injective (X k) (Y k) (H k) (auxN k) (auxT k) (2*auxP k)
    (ne_of_gt (auxT_pos k)) (twoP_coprime_T k).symm (X_injective k)
    (sums_congruence k) (residue_labels k)
  intro u v h
  apply hi
  simpa only [Z_eq] using h

end Erdos1Construction
