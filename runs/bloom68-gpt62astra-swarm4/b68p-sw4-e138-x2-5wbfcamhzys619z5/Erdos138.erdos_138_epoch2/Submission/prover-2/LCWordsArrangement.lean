import FormalConjecturesUtil

/-! # Dictionaries of threshold and floor traces of finite-dimensional linear models -/

namespace LogCut

open Finset

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

/-- Threshold sets attainable by varying a linear functional, with arbitrary offsets. -/
noncomputable def thresholdFamily (v : ι → E) (b : ι → ℝ) : Finset (Finset ι) := by
  classical exact univ.filter (fun s => ∃ f : E →ₗ[ℝ] ℝ, ∀ i, i ∈ s ↔ b i ≤ f (v i))

private lemma shattered_realize (v : ι → E) (b : ι → ℝ) [DecidableEq ι] (s : Finset ι)
    (hs : (thresholdFamily v b).Shatters s) (P : s → Prop) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ i : s, P i ↔ b i ≤ f (v i) := by
  classical
  let t := s.filter fun i => ∃ h : i ∈ s, P ⟨i,h⟩
  obtain ⟨u,hu,hut⟩ := hs (filter_subset (s := s) (p := fun i => ∃ h : i ∈ s, P ⟨i,h⟩))
  obtain ⟨f,hf⟩ := (mem_filter.mp hu).2
  refine ⟨f, fun i => ?_⟩
  have h := Finset.ext_iff.mp hut (i : ι)
  simpa [i.property, hf] using h.symm

/-- A shattered subfamily has linearly independent normals. Complementary threshold
patterns remove both the offsets and the ambiguity at a closed halfspace boundary. -/
theorem thresholdFamily_shatters_linearIndependent (v : ι → E) (b : ι → ℝ)
    [DecidableEq ι] (s : Finset ι) (hs : (thresholdFamily v b).Shatters s) :
    LinearIndependent ℝ (fun i : s => v i) := by
  classical
  by_contra hn
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  obtain ⟨f,hf⟩ := shattered_realize v b s hs (fun i => 0 ≤ c i)
  obtain ⟨g,hg⟩ := shattered_realize v b s hs (fun i => c i < 0)
  let F := f - g
  have hpos (i : s) (hi : c i ≠ 0) : 0 < c i * F (v i) := by
    rcases lt_or_gt_of_ne hi with h | h
    · have h1 := (hg i).mp h
      have h2 := lt_of_not_ge (fun h' => h.not_ge ((hf i).mpr h'))
      exact mul_pos_of_neg_of_neg h (sub_neg.mpr (lt_of_lt_of_le h2 h1))
    · have h1 := (hf i).mp h.le
      have h2 := lt_of_not_ge (fun h' => h.not_gt ((hg i).mpr h'))
      exact mul_pos h (sub_pos.mpr (lt_of_lt_of_le h2 h1))
  have hsum : 0 < ∑ i, c i * F (v i) := Finset.sum_pos'
    (fun i _ => by
      by_cases hi : c i = 0
      · simp [hi]
      · exact (hpos i hi).le)
    ⟨j, mem_univ _, hpos j hj⟩
  have hzero := congrArg F hc
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hzero
  exact hsum.ne' hzero

theorem thresholdFamily_card [Module.Finite ℝ E] (v : ι → E) (b : ι → ℝ) :
    (thresholdFamily v b).card ≤ (Module.finrank ℝ E + 1) *
      (Fintype.card ι + 1) ^ Module.finrank ℝ E := by
  classical
  let A := thresholdFamily v b
  let d := Module.finrank ℝ E
  let n := Fintype.card ι
  have hd : A.vcDim ≤ d := Finset.sup_le fun s hs => by
    simpa using (thresholdFamily_shatters_linearIndependent v b s (mem_shatterer.mp hs)).fintype_card_le_finrank
  calc A.card ≤ A.shatterer.card := card_le_card_shatterer A
    _ ≤ ∑ k ∈ Iic A.vcDim, n.choose k := card_shatterer_le_sum_vcDim
    _ ≤ (Iic A.vcDim).card • (n + 1)^d := sum_le_card_nsmul _ _ _ (fun k hk =>
      (n.choose_le_pow k).trans ((Nat.pow_le_pow_left (by omega) k).trans
        (pow_le_pow_right₀ (by omega) ((mem_Iic.mp hk).trans hd))))
    _ ≤ (d + 1) * (n + 1)^d := by simpa using (Nat.mul_le_mul_right ((n+1)^d) (Nat.succ_le_succ hd))

/-- Bounded integer floors are recovered by threshold cuts at integers. -/
theorem linearFloorDictionary [Module.Finite ℝ E] (v : ι → E) (B : ℕ) :
    ∃ T : Finset (ι → ℤ),
      T.card ≤ (Module.finrank ℝ E + 1) * (Fintype.card ι * (2*B+1) + 1)^Module.finrank ℝ E ∧
      ∀ f : E →ₗ[ℝ] ℝ, (∀ i, |⌊f (v i)⌋| ≤ (B : ℤ)) → (fun i => ⌊f (v i)⌋) ∈ T := by
  classical
  let J := ι × Fin (2 * B + 1)
  let V : J → E := fun p => v p.1
  let b : J → ℝ := fun p => (p.2.val : ℝ) - (B : ℝ)
  let A := thresholdFamily V b
  let valid (s : Finset J) (f : E →ₗ[ℝ] ℝ) : Prop :=
    (∀ i, |⌊f (v i)⌋| ≤ (B : ℤ)) ∧ ∀ p, p ∈ s ↔ b p ≤ f (V p)
  let repr (s : Finset J) : E →ₗ[ℝ] ℝ := if h : ∃ f, valid s f then h.choose else 0
  let dec (s : Finset J) : ι → ℤ := fun i => ⌊repr s (v i)⌋
  refine ⟨A.image dec, ?_, ?_⟩
  · exact card_image_le.trans (by simpa [A,J] using thresholdFamily_card V b)
  intro f hB
  let s := univ.filter fun p => b p ≤ f (V p)
  have hs : valid s f := ⟨hB, fun _ => by simp [s]⟩
  have hsA : s ∈ A := mem_filter.mpr ⟨mem_univ _, f, hs.2⟩
  have hr : valid s (repr s) := by simp only [repr, dif_pos (show ∃ g, valid s g from ⟨f,hs⟩)]; exact Classical.choose_spec _
  refine mem_image.mpr ⟨s, hsA, funext fun i => ?_⟩
  have compare (z : ℤ) (hz : |z| ≤ (B : ℤ)) : z ≤ ⌊repr s (v i)⌋ ↔ z ≤ ⌊f (v i)⌋ := by
    let j : Fin (2 * B + 1) := ⟨(z + B).toNat, by have := abs_le.mp hz; omega⟩
    have hz' : (j.val : ℤ) = z + B := Int.toNat_of_nonneg (by have := abs_le.mp hz; omega)
    have hbj : b (i,j) = z := by dsimp [b]; exact_mod_cast (show (j.val : ℤ) - B = z by omega)
    rw [Int.le_floor, Int.le_floor, ← hbj]
    exact (hr.2 (i,j)).symm.trans (hs.2 (i,j))
  exact le_antisymm ((compare _ (hr.1 i)).mp le_rfl) ((compare _ (hB i)).mpr le_rfl)

/-- Floor words of two-parameter arithmetic progressions. -/
theorem affineFloorDictionary (l B : ℕ) :
    ∃ T : Finset (Fin l → ℤ), T.card ≤ 3 * (l * (2*B+1) + 1)^2 ∧
      ∀ a b : ℝ, (∀ i : Fin l, |⌊a + (i.val : ℝ)*b⌋| ≤ (B : ℤ)) →
        (fun i : Fin l => ⌊a + (i.val : ℝ)*b⌋) ∈ T := by
  let v : Fin l → Fin 2 → ℝ := fun i => ![1, (i.val : ℝ)]
  obtain ⟨T,hT,h⟩ := linearFloorDictionary v B
  refine ⟨T, by simpa using hT, ?_⟩
  intro a b hB
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := a • LinearMap.proj 0 + b • LinearMap.proj 1
  have hf (i : Fin l) : f (v i) = a + (i.val : ℝ)*b := by simp [f,v,mul_comm]
  simpa only [hf] using h f (by simpa only [hf] using hB)

/-- Radius-score floors along an uninterrupted chart: exponent three, independent of
ambient dimension. There are no conditions on the signs or sizes of the coefficients. -/
theorem quadraticFloorDictionary (l B : ℕ) :
    ∃ T : Finset (Fin l → ℤ), T.card ≤ 4 * (l * (2*B+1) + 1)^3 ∧
      ∀ a b c : ℝ, (∀ i : Fin l, |⌊a + (i.val : ℝ)*b + (i.val : ℝ)^2*c⌋| ≤ (B : ℤ)) →
        (fun i : Fin l => ⌊a + (i.val : ℝ)*b + (i.val : ℝ)^2*c⌋) ∈ T := by
  let v : Fin l → Fin 3 → ℝ := fun i => ![1, (i.val : ℝ), (i.val : ℝ)^2]
  obtain ⟨T,hT,h⟩ := linearFloorDictionary v B
  refine ⟨T, by simpa using hT, ?_⟩
  intro a b c hB
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := a • LinearMap.proj 0 + b • LinearMap.proj 1 + c • LinearMap.proj 2
  have hf (i : Fin l) : f (v i) = a + (i.val : ℝ)*b + (i.val : ℝ)^2*c := by simp [f,v,mul_comm]
  simpa only [hf] using h f (by simpa only [hf] using hB)

end LogCut
