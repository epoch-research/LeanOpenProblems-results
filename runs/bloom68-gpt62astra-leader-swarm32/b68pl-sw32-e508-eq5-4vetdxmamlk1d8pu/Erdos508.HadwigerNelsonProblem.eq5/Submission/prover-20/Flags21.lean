import Mathlib

/-! # Simultaneous orthogonal projections and a finite multiplicity bound -/

namespace HN
open scoped BigOperators
open LinearMap Submodule

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Splitting a vector successively into its two orthogonal components yields a simultaneous
zero/one eigenvector which still satisfies a splitting-stable predicate. No finite-dimensional
hypothesis is needed. -/
private theorem exists_split_flags (W : ι → Submodule 𝕜 E) [∀i, (W i).HasOrthogonalProjection]
    (hcomm : ∀ i j x, (W i).starProjection ((W j).starProjection x) =
                       (W j).starProjection ((W i).starProjection x))
    (s : Finset ι) (Q : E → Prop)
    (hsplit : ∀ i ∈ s, ∀ x, Q x → Q ((W i).starProjection x) ∨ Q (x - (W i).starProjection x))
    (x : E) (hx : Q x) : ∃ y, Q y ∧ ∀ i ∈ s,
                   (W i).starProjection y = y ∨ (W i).starProjection y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨y,hy,hyflag⟩ := ih (fun i hi => hsplit i (Finset.mem_insert_of_mem hi))
    rcases hsplit a (Finset.mem_insert_self ..) y hy with H|H
    · refine ⟨_, H, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · left; exact Submodule.starProjection_eq_self_iff.mpr (by simp)
      rcases hyflag i hi with h|h
      · exact Or.inl ((hcomm i a y).trans (by rw [h]))
      · exact Or.inr ((hcomm i a y).trans (by rw [h, map_zero]))
    · refine ⟨_, H, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · right
        simp [map_sub, Submodule.starProjection_eq_self_iff.mpr (show (W i).starProjection y ∈ W i by simp)]
      rcases hyflag i hi with h|h
      · left; rw [map_sub,hcomm i a y,h]
      · right; rw [map_sub,hcomm i a y,h,map_zero,sub_self]

/-- Finite commuting projection bound on a stable subspace. If no nonzero vector of C is fixed
by more than k of the projections, the sum of the projected squared norms is bounded by k times
the original squared norm. -/
theorem flag_projection_bound (W : ι → Submodule 𝕜 E) [∀i, (W i).HasOrthogonalProjection]
    (hcomm : ∀ i j x, (W i).starProjection ((W j).starProjection x) =
                       (W j).starProjection ((W i).starProjection x))
    (s : Finset ι) (k : ℕ) (C : Submodule 𝕜 E)
    (hstable : ∀ i ∈ s, ∀ x ∈ C, (W i).starProjection x ∈ C)
    (hzero : ∀ t ⊆ s, k < t.card → ∀ y ∈ C, (∀ i ∈ t, y ∈ W i) → y = 0)
    (x : E) (hx : x ∈ C) : ∑ i ∈ s, ‖(W i).starProjection x‖ ^ 2 ≤ (k : ℝ) * ‖x‖ ^ 2 := by
  classical
  by_contra hno
  let S (z : E) : ℝ := ∑ i ∈ s, ‖(W i).starProjection z‖ ^ 2
  let Q (z : E) := z ∈ C ∧ (k:ℝ) * ‖z‖ ^ 2 < S z
  have hxq : Q x := ⟨hx, lt_of_not_ge hno⟩
  have hpyth (i : ι) (z : E) : ‖z‖^2 = ‖(W i).starProjection z‖^2 +
                                          ‖z - (W i).starProjection z‖^2 := by
    simpa using (W i).norm_sq_eq_add_norm_sq_starProjection z
  have split (i : ι) (hi : i∈s) (z : E) (hz : Q z) :
                 Q ((W i).starProjection z) ∨ Q (z-(W i).starProjection z) := by
    have H : S z = S ((W i).starProjection z) + S (z-(W i).starProjection z) := by
      dsimp only [S]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub, hcomm j i]
      exact hpyth i _
    by_cases h : (k:ℝ)*‖(W i).starProjection z‖^2 < S ((W i).starProjection z)
    · exact Or.inl ⟨hstable i hi z hz.1,h⟩
    · right
      refine ⟨C.sub_mem hz.1 (hstable i hi z hz.1), ?_⟩
      have ht := hz.2
      rw [hpyth i z, mul_add,H] at ht
      linarith
  obtain ⟨y, hy, he⟩ := exists_split_flags W hcomm s Q split x hxq
  have hyne : y ≠ 0 := by rintro rfl; simpa [S] using hy.2
  let t := s.filter fun i => y∈W i
  have hk : t.card ≤ k := by
    by_contra! h
    apply hyne
    exact hzero t (Finset.filter_subset ..) h y hy.1 (fun _ hi => (Finset.mem_filter.mp hi).2)
  have HS : S y = (t.card:ℝ) * ‖y‖^2 := by
    dsimp only [S]
    calc _ = ∑ i ∈ s, (if y∈W i then ‖y‖^2 else 0) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              split_ifs with hm
              · rw [Submodule.starProjection_eq_self_iff.mpr hm]
              · obtain HH|HH := he i hi
                · exact (hm (Submodule.starProjection_eq_self_iff.mp HH)).elim
                · simp [HH]
         _ = _ := by simp [← Finset.sum_filter, t, nsmul_eq_mul]
  have H := hy.2
  rw [HS] at H
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg _))) H

private theorem project_twice_of_le {W K : Submodule 𝕜 E}
    [W.HasOrthogonalProjection] [K.HasOrthogonalProjection] (h : K ≤ W) (x : E) :
    K.starProjection (W.starProjection x) = K.starProjection x :=
  congrArg (fun L : E →L[𝕜] E => L x) (Submodule.starProjection_comp_starProjection_of_le h)

private theorem project_norm_sq_sub {W K : Submodule 𝕜 E}
    [W.HasOrthogonalProjection] [K.HasOrthogonalProjection] (h : K ≤ W) (x : E) :
    ‖W.starProjection x‖^2 = ‖K.starProjection x‖^2 + ‖W.starProjection (x - K.starProjection x)‖^2 := by
  have hm : W.starProjection (K.starProjection x) = K.starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (h (by simp))
  simpa [map_sub, project_twice_of_le h, hm] using K.norm_sq_eq_add_norm_sq_starProjection (W.starProjection x)

/-- Localized flag estimate: any `k+1` of the commuting subspaces intersect in `K`. -/
theorem flag_projection_excess_bound
    (W : ι → Submodule 𝕜 E) [∀ i, (W i).HasOrthogonalProjection]
    (hcomm : ∀ i j x, (W i).starProjection ((W j).starProjection x) =
                       (W j).starProjection ((W i).starProjection x))
    (s : Finset ι) (k : ℕ) (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    (hle : ∀ i ∈ s, K ≤ W i)
    (hist : ∀ t ⊆ s, k < t.card → ∀ y : E, (∀ i ∈ t, y ∈ W i) → y ∈ K)
    (x : E) : (∑ i ∈ s, ‖(W i).starProjection x‖^2) - s.card * ‖K.starProjection x‖^2 ≤
                              k * ‖x - K.starProjection x‖^2 := by
  classical
  have hB := flag_projection_bound W hcomm s k Kᗮ
  have hstable (i) (hi : i∈s) (z : E) (hz : z ∈ Kᗮ) : (W i).starProjection z ∈ Kᗮ := by
    rw [← K.starProjection_apply_eq_zero_iff] at hz ⊢
    rwa [project_twice_of_le (hle i hi) _]
  have hzero (t) (ht : t ⊆ s) (hk : k < t.card) (z : E) (hz : z ∈ Kᗮ)
      (hz2 : ∀ i∈t, z∈W i) : z = 0 := by
    have h1 := (Submodule.starProjection_eq_self_iff.mpr (hist t ht hk z hz2))
    exact h1.symm.trans (K.starProjection_apply_eq_zero_iff.mpr hz)
  have hh := hB hstable hzero (x-K.starProjection x) (Submodule.sub_starProjection_mem_orthogonal x)
  calc _ = ∑ i ∈ s, (‖(W i).starProjection x‖^2 - ‖K.starProjection x‖^2) := by
              simp [Finset.sum_sub_distrib, nsmul_eq_mul]
       _ = ∑ i ∈ s, ‖(W i).starProjection (x-K.starProjection x)‖^2 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [project_norm_sq_sub (hle i hi) x]; ring
       _ ≤ _ := hh

/-- If for arbitrarily large families in general position the rotated projections of `x` have
identical norm, their common squared norm equals the squared norm of the projection on `K`. -/
theorem projection_eq_of_many_flags (W : ι → Submodule 𝕜 E) [∀i, (W i).HasOrthogonalProjection]
    (hcomm : ∀ i j x, (W i).starProjection ((W j).starProjection x) =
                       (W j).starProjection ((W i).starProjection x))
    (k : ℕ) (K B : Submodule 𝕜 E) [K.HasOrthogonalProjection] [B.HasOrthogonalProjection]
    (hKB : K ≤ B) (x : E)
    (hmany : ∀ N : ℕ, ∃ s : Finset ι, N ≤ s.card ∧ (∀i∈s, K ≤ W i) ∧
      (∀ i∈s, ‖(W i).starProjection x‖ = ‖B.starProjection x‖) ∧
      (∀ t ⊆ s, k < t.card → ∀ y : E, (∀ i ∈ t, y ∈ W i) → y ∈ K)) :
    B.starProjection x = K.starProjection x := by
  classical
  have ht := project_norm_sq_sub hKB x
  suffices hc : ‖B.starProjection (x-K.starProjection x)‖^2 ≤ 0 by
    have hzero := (sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _)))
    have hproj := norm_eq_zero.mp hzero
    rwa [map_sub, Submodule.starProjection_eq_self_iff.mpr (hKB (show K.starProjection x ∈ K by simp)), sub_eq_zero] at hproj
  by_contra! hpos
  obtain ⟨N, hN⟩ := exists_nat_gt ((k:ℝ)*‖x-K.starProjection x‖^2 / ‖B.starProjection (x-K.starProjection x)‖^2)
  obtain ⟨s,hs,hle,heq,hist⟩ := hmany N
  have H := flag_projection_excess_bound W hcomm s k K hle hist x
  have hsum : (∑ i ∈ s, ‖(W i).starProjection x‖^2) = s.card * ‖B.starProjection x‖^2 := by
    calc _ = ∑ i ∈ s, ‖B.starProjection x‖^2 := Finset.sum_congr rfl (fun i hi => congrArg (·^2) (heq i hi))
         _ = _ := by simp [nsmul_eq_mul]
  rw [hsum, ← mul_sub, ht, add_sub_cancel_left] at H
  exact not_le_of_gt ((div_lt_iff₀ hpos).mp hN) ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hpos.le).trans H)

end HN
#print axioms HN.projection_eq_of_many_flags
