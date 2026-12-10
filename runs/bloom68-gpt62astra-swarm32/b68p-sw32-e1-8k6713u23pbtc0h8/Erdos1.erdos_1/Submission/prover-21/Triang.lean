import FormalConjecturesUtil

/-! Integral row triangularization by Euclidean row reduction. -/

namespace ErdosOne

open Matrix

private def Cleared {m n : ℕ} (k : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ i j, j.val < k → j.val < i.val → B i j = 0

/-- Unimodular row operations clear all entries below the diagonal of an integer matrix. -/
theorem exists_upper_row_echelon {m n : ℕ} (hnm : n ≤ m) (M : Matrix (Fin m) (Fin n) ℤ) :
    ∃ U : Matrix (Fin m) (Fin m) ℤ, IsUnit U.det ∧ ∀ i j, j.val < i.val → (U * M) i j = 0 := by
  classical
  let Good (k : ℕ) (V : Matrix (Fin m) (Fin m) ℤ) := IsUnit V.det ∧ Cleared k (V*M)
  have aux (k : ℕ) : k ≤ n → ∃ U, Good k U := by
    induction k with
    | zero => exact fun _ => ⟨1, by simp [Good, Cleared]⟩
    | succ k ih =>
      intro hk
      obtain ⟨V, hV⟩ := ih (by omega)
      let c : Fin n := ⟨k, by omega⟩
      let p : Fin m := ⟨k, by omega⟩
      let cost (W : Matrix (Fin m) (Fin m) ℤ) := ∑ i, ((W*M) i c).natAbs
      let P (r : ℕ) := ∃ W, Good k W ∧ cost W = r
      let hP : ∃ r, P r := ⟨_, V, hV, rfl⟩
      obtain ⟨U, hU, hUc⟩ := Nat.find_spec hP
      have hmin (W) (hW : Good k W) : cost U ≤ cost W := by
        rw [hUc]; exact Nat.find_min' hP ⟨W, hW, rfl⟩
      let A := U * M
      have hA : Cleared k A := hU.2
      have not_two (i j : Fin m) (hi : k ≤ i.val) (hj : k ≤ j.val) (hne : i ≠ j)
          (hj0 : A j c ≠ 0) (hle : (A j c).natAbs ≤ (A i c).natAbs) : False := by
        let t := -(A i c / A j c)
        let T := transvection i j t
        have hs (b) : (T*A) i b = A i b + t * A j b := transvection_mul_apply_same ..
        have ho (a : Fin m) (b : Fin n) (h : a ≠ i) : (T*A) a b = A a b :=
          transvection_mul_apply_of_ne i j a b h t A
        have hgood : Good k (T*U) := by
          refine ⟨?_, ?_⟩
          · rw [det_mul, show T.det = 1 from det_transvection_of_ne _ _ hne t, one_mul]
            exact hU.1
          · intro a b hb hba
            rw [Matrix.mul_assoc]
            change (T*A) a b = 0
            by_cases h : a = i
            · subst a
              rw [hs, hA i b hb hba, hA j b hb (by omega)]; simp
            · rw [ho a b h, hA a b hb hba]
        have hl : ((T*A) i c).natAbs < (A i c).natAbs := by
          rw [hs, show A i c + t * A j c = A i c % A j c by
            dsimp [t]; nlinarith [Int.mul_ediv_add_emod (A i c) (A j c)]]
          exact lt_of_lt_of_le (EuclideanDomain.remainder_lt _ hj0) hle
        have hlt : cost (T*U) < cost U := by
          dsimp only [cost]; rw [Matrix.mul_assoc]
          change (∑ a, ((T*A) a c).natAbs) < ∑ a, (A a c).natAbs
          refine Finset.sum_lt_sum (fun a _ => ?_) ⟨i, Finset.mem_univ _, hl⟩
          by_cases h : a = i
          · exact h ▸ hl.le
          · rw [ho a c h]
        exact (not_lt_of_ge (hmin _ hgood)) hlt
      have unique (i j : Fin m) (hi : k ≤ i.val) (hj : k ≤ j.val)
          (hiz : A i c ≠ 0) (hjz : A j c ≠ 0) : i = j := by
        by_contra hij
        rcases le_total (A j c).natAbs (A i c).natAbs with h | h
        · exact not_two i j hi hj hij hjz h
        · exact not_two j i hj hi (Ne.symm hij) hiz h
      by_cases hrow : ∃ i : Fin m, k ≤ i.val ∧ A i c ≠ 0
      · obtain ⟨r, hkr, hr0⟩ := hrow
        let S := Matrix.swap ℤ p r
        refine ⟨S*U, ?_, ?_⟩
        · rw [det_mul]; apply IsUnit.mul _ hU.1
          change IsUnit ((Matrix.swap ℤ p r).det)
          rw [Matrix.swap, Matrix.det_permutation]
          exact Units.isUnit _
        · intro i j hj hij
          rw [Matrix.mul_assoc]
          change (S*A) i j = 0
          by_cases h : i = p
          · subst i; change j.val < k at hij
            rw [show (S*A) p j = A r j from Matrix.swap_mul_apply_left ..]
            exact hA r j hij (by omega)
          · have hp : i.val ≠ k := by simpa [p, Fin.ext_iff] using h
            by_cases h' : i = r
            · subst i
              rw [show (S*A) r j = A p j from Matrix.swap_mul_apply_right ..]
              by_cases hjc : j.val = k
              · have : j = c := Fin.ext hjc; subst j
                by_contra hpz
                exact h (unique r p hkr (by rfl) hr0 hpz)
              · exact hA p j (by omega) (by change j.val < k; omega)
            · rw [show (S*A) i j = A i j from Matrix.swap_mul_of_ne h h' A]
              by_cases hjc : j.val = k
              · have : j = c := Fin.ext hjc; subst j
                by_contra hiz
                exact h' (unique i r (by simpa [c] using hij.le) hkr hiz hr0)
              · exact hA i j (by omega) hij
      · refine ⟨U, hU.1, ?_⟩
        intro i j hj hij
        by_cases hjc : j.val = k
        · have : j = c := Fin.ext hjc; subst j
          by_contra hi0
          exact hrow ⟨i, by simpa [c] using hij.le, hi0⟩
        · exact hA i j (by omega) hij
  obtain ⟨U, hU, h⟩ := aux n (le_refl n)
  exact ⟨U, hU, fun i j => h i j j.isLt⟩

/-- Square version in Mathlib's triangular-matrix terminology. -/
theorem exists_upper_triangular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ (U * M).IsUpperTriangular := by
  obtain ⟨U,hU,h⟩ := exists_upper_row_echelon (le_refl n) M
  exact ⟨U, hU, fun {i j} hij => h i j hij⟩

end ErdosOne
