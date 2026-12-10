import Submission.Tag

/-!
# Covers of ordered tag and repair traces

Take products of scalar trace covers before assembling the outputs in progression
order. A product can include combinations that no single progression realizes.
-/

namespace E138

private theorem grid_traces (H l : ℕ) :
    ∃ T : Finset (Fin l → Finset ℝ), T.card ≤ scalarBound H l ∧
      ∀ x z : ℝ, (fun i : Fin l => cutTag (uniformGrid H) (x + (i.val : ℝ) * z)) ∈ T := by
  obtain ⟨T, hT, hmem⟩ := exists_cutTag_traces (uniformGrid H) l
  refine ⟨T, hT.trans ?_, hmem⟩
  unfold scalarBound
  gcongr
  exact uniformGrid_card_le H

/-- One bounded family covers all ordered joint tag traces of length `l`. -/
theorem joint_traces (M D G H l : ℕ) (P : Fin G → ℕ) (C : Finset ℝ) :
    ∃ A : Finset (Fin l → JointTag G D), A.card ≤ tagBound G D H C.card l ∧
      ∀ a d : ℕ, (fun i : Fin l => jointTag M D G H P C (a + i.val * d)) ∈ A := by
  classical
  obtain ⟨U, hU, hUm⟩ := grid_traces H l
  obtain ⟨V, hV, hVm⟩ := exists_cutTag_traces C l
  let X := Fintype.piFinset fun _ : Fin G × Fin D => U
  let Y := Fintype.piFinset fun _ : Fin D => V
  refine ⟨(X ×ˢ Y).image (fun q (i : Fin l) => (fun p => q.1 p i, fun j => q.2 j i)),
    Finset.card_image_le.trans ?_, ?_⟩
  · simpa [X, Y, tagBound, scalarBound] using
      Nat.mul_le_mul (Nat.pow_le_pow_left hU (G * D)) (Nat.pow_le_pow_left hV D)
  · intro a d
    let t (i : Fin l) := jointTag M D G H P C (a + i.val * d)
    refine Finset.mem_image.mpr ⟨(fun p i => (t i).1 p, fun j i => (t i).2 j),
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_, Fintype.mem_piFinset.mpr ?_⟩, rfl⟩
    · intro p
      simpa only [t, jointTag, phase_ap, add_div, mul_div_assoc] using
        hUm (phase M p.2 a / (P p.1 : ℝ)) (phase M p.2 d / (P p.1 : ℝ))
    · intro j
      simpa only [t, jointTag, phase_ap] using hVm (phase M j a) (phase M j d)

/-- A cover for ordered bit-and-key traces on progressions admitting an affine lift
of the final coordinates. Only the shell component needs this lift. -/
theorem repair_traces (M D G H k : ℕ) (P : Fin G → ℕ) (C : Finset ℝ)
    (b : JointTag G D → Bool) (hk : 0 < k) :
    ∃ S : Finset (Fin k → Bool × ((Fin D → ℤ) × ℤ)), S.card ≤ repairBound M D G H C.card k ∧
      ∀ a d : ℕ, (∃ u v : Fin D → ℝ, (∀ j, 0 ≤ u j ∧ u j < 1) ∧ (∀ j, |v j| ≤ 1) ∧
        ∀ (j : Fin D) (i : Fin k), y M j (a + i.val * d) = u j + (i.val : ℝ) * v j) →
        (fun i : Fin k => (b (jointTag M D G H P C (a + i.val * d)),
          fineKey M D k (a + i.val * d))) ∈ S := by
  classical
  obtain ⟨T, hT, hTm⟩ := joint_traces M D G H k P C
  obtain ⟨U, hU, hUm⟩ := grid_traces (4 * k) k
  obtain ⟨Q, hQ, hQm⟩ := exists_quadraticFloor_traces (8 * D * M ^ 2) k
  let cell (w : Fin k → Finset ℝ) (i : Fin k) : ℤ := ((w i).card : ℤ) - 1
  let X := Fintype.piFinset fun _ : Fin D => U.image cell
  refine ⟨((T ×ˢ X) ×ˢ Q).image (fun p (i : Fin k) =>
    (b (p.1.1 i), (fun j => p.1.2 j i, p.2 i))), Finset.card_image_le.trans ?_, ?_⟩
  · have hc : (U.image cell).card ≤ scalarBound (4 * k) k := Finset.card_image_le.trans hU
    simpa [X, repairBound] using Nat.mul_le_mul (Nat.mul_le_mul hT (Nat.pow_le_pow_left hc D)) hQ
  · rintro a d ⟨u, v, hu, hv, hline⟩
    let t (i : Fin k) := jointTag M D G H P C (a + i.val * d)
    let key (i : Fin k) := fineKey M D k (a + i.val * d)
    refine Finset.mem_image.mpr ⟨((t, fun j i => (key i).1 j), fun i => (key i).2),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hTm a d, Fintype.mem_piFinset.mpr ?_⟩,
        ?_⟩, rfl⟩
    · intro j
      refine Finset.mem_image.mpr ⟨_, hUm (phase M j a) (phase M j d), ?_⟩
      exact (fineKey_coord_grid_trace (M := M) (a := a) (d := d) hk j).symm
    · obtain ⟨A, B, E, hA, hB, hE, he⟩ :=
        fineKey_norm_quadratic u v hu hv (fun i j => hline j i)
      change (fun i : Fin k => (fineKey M D k (a + i.val * d)).2) ∈ Q
      rw [he]
      exact hQm A B E hA hB hE

end E138
