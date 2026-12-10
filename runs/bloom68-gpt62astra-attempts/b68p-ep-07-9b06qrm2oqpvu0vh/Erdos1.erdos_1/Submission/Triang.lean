import Mathlib

/-!
# Triangularization of an integer column lattice

Intersect the lattice with each initial coordinate subspace. Projecting this intersection
onto its last coordinate gives an ideal of `ℤ`; lift its nonnegative generator to obtain
the corresponding column. Subtracting multiples of these columns, from last to first,
expresses every vector of the original lattice in the new columns.
-/

namespace E1

open Matrix

variable {d : ℕ}

/-- A lift of the nonnegative generator of the `j`th coordinate ideal. -/
private theorem flagColumn (L : Submodule ℤ (Fin d → ℤ)) (j : Fin d) :
    ∃ c : Fin d → ℤ, c ∈ L ∧ (∀ i, j < i → c i = 0) ∧ 0 ≤ c j ∧
      ∀ v ∈ L, (∀ i, j < i → v i = 0) → c j ∣ v j := by
  let F : Submodule ℤ (Fin d → ℤ) := L ⊓ Submodule.pi (Set.Ioi j) (fun _ => ⊥)
  have hF (v : Fin d → ℤ) : v ∈ F ↔ v ∈ L ∧ ∀ i, j < i → v i = 0 := by
    simp only [F, Submodule.mem_inf, Submodule.mem_pi, Set.mem_Ioi, Submodule.mem_bot]
  let I : Ideal ℤ := F.map (LinearMap.proj j)
  obtain ⟨c, hc, he⟩ := Submodule.mem_map.mp (I.absNorm_mem)
  change c j = (I.absNorm : ℤ) at he
  obtain ⟨hcL, hcz⟩ := (hF c).mp hc
  refine ⟨c, hcL, hcz, he ▸ Int.natCast_nonneg _, ?_⟩
  intro v hv hz
  have hm : v j ∈ I := ⟨v, (hF v).mpr ⟨hv, hz⟩, rfl⟩
  rw [← Int.ideal_span_absNorm_eq_self I, Ideal.mem_span_singleton] at hm
  rwa [he]

/-- The lifted columns form a triangular generating matrix, even for a non-full lattice. -/
private theorem triangularLattice (L : Submodule ℤ (Fin d → ℤ)) :
    ∃ H : Matrix (Fin d) (Fin d) ℤ, H.IsUpperTriangular ∧
      (∀ i, 0 ≤ H i i) ∧ LinearMap.range H.mulVecLin = L := by
  classical
  choose c hc htri hnonneg hdvd using flagColumn L
  let H : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => c j i
  refine ⟨H, fun i j hij => htri j i hij, hnonneg, le_antisymm ?_ ?_⟩
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hc j
  · let S := LinearMap.range H.mulVecLin
    have hcol (j : Fin d) : c j ∈ S := ⟨Pi.single j 1, H.mulVec_single_one j⟩
    -- If all coordinates from `k` onwards vanish, only the first `k` columns are needed.
    have reduce (k : ℕ) (hk : k ≤ d) (v : Fin d → ℤ) (hv : v ∈ L)
        (hz : ∀ i : Fin d, k ≤ i.val → v i = 0) : v ∈ S := by
      induction k generalizing v with
      | zero =>
        have he : v = 0 := funext fun i => hz i (Nat.zero_le _)
        rw [he]
        exact S.zero_mem
      | succ k ih =>
        let j : Fin d := ⟨k, hk⟩
        have hz' : ∀ i, j < i → v i = 0 := fun i hi => hz i hi
        obtain ⟨a, ha⟩ := hdvd j v hv hz'
        have hdiff : v - a • c j ∈ S := by
          apply ih (Nat.le_of_succ_le hk) _ (L.sub_mem hv (L.smul_mem a (hc j)))
          intro i hi
          rcases eq_or_lt_of_le (show j ≤ i from hi) with rfl | hlt
          · simp [ha, mul_comm]
          · simp [hz' i hlt, htri j i hlt]
        simpa using S.add_mem hdiff (S.smul_mem a (hcol j))
    intro v hv
    exact reduce d le_rfl v hv fun i hi => (Nat.not_le.mpr i.isLt hi).elim

/-- An inclusion of column lattices gives an integer right factor and hence determinant
    divisibility in the reverse direction. -/
private theorem det_dvd_of_range_le {A B : Matrix (Fin d) (Fin d) ℤ}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    B.det.natAbs ∣ A.det.natAbs := by
  have hcol (j : Fin d) : ∃ w : Fin d → ℤ, B *ᵥ w = A.col j :=
    h (show A.col j ∈ LinearMap.range A.mulVecLin from ⟨_, A.mulVec_single_one j⟩)
  choose c hc using hcol
  let C : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => c j i
  have he : A = B * C := by
    ext i j
    exact (congrFun (hc j) i).symm
  rw [he, det_mul, Int.natAbs_mul]
  exact ⟨_, rfl⟩

/-- Triangularize a nonsingular integer column lattice in its given coordinate system. -/
theorem triang (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det ≠ 0) :
    ∃ H : Matrix (Fin d) (Fin d) ℤ, (∀ i j, j < i → H i j = 0) ∧
      H.det.natAbs = B.det.natAbs ∧ (∀ i, 0 < H i i) ∧
      (∀ z : Fin d → ℤ, ∃ w : Fin d → ℤ, H.mulVec z = B.mulVec w) ∧ H.det ≠ 0 := by
  obtain ⟨H, ht, hn, hr⟩ := triangularLattice (LinearMap.range B.mulVecLin)
  have he : H.det.natAbs = B.det.natAbs :=
    Nat.dvd_antisymm (det_dvd_of_range_le hr.ge) (det_dvd_of_range_le hr.le)
  have hH : H.det ≠ 0 := fun h => hB (Int.natAbs_eq_zero.mp (he ▸ Int.natAbs_eq_zero.mpr h))
  have hp : (∏ i, H i i) ≠ 0 := (det_of_isUpperTriangular ht) ▸ hH
  refine ⟨H, ht, he, fun i => lt_of_le_of_ne (hn i)
    (Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)).symm, ?_, hH⟩
  intro z
  obtain ⟨w, hw⟩ := hr.le (LinearMap.mem_range_self H.mulVecLin z)
  exact ⟨w, hw.symm⟩

end E1
