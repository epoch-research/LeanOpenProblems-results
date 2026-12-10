import Submission.FiniteGeneric
import Submission.SampleRelation

/-! # Choosing coefficients to avoid large fibers -/

namespace Erdos571.Lower
open Erdos571.PolyHost MvPolynomial Fintype Function

private theorem exists_new_word {F : Type} {b T i : ℕ} (v : Fin T ↪ (Fin b → F))
    (u : Fin i ↪ Fin T) (bad : Finset F) (h : bad.card ^ b + i < T) :
    ∃ j : Fin T, j ∉ Set.range u ∧ ∃ l : Fin b, v j l ∉ bad := by
  classical
  by_contra! hn
  let allBad := piFinset (fun _ : Fin b => bad)
  let used := Finset.univ.image (fun j => v (u j))
  have hs : Finset.univ.image v ⊆ allBad ∪ used := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    by_cases hj : j ∈ Set.range u
    · obtain ⟨z, rfl⟩ := hj
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))
    · exact Finset.mem_union_left _ (mem_piFinset.mpr (hn j hj))
  have hle := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hused : used.card ≤ i := by simpa [used] using
    (Finset.card_image_le (s := Finset.univ) (f := fun j => v (u j)))
  have hbad : allBad.card = bad.card ^ b := by simp [allBad]
  rw [hbad, Finset.card_image_of_injective _ v.injective, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Take `k` distinct words and one coordinate from each preserving genericity of a parameter tuple. -/
theorem Generic.exists_generic_selection {K F : Type} [Field K] [Finite K] [Field F]
    [Algebra K F] {b k T m D : ℕ} {x : Fin m → F} (hx : Generic K D x)
    (v : Fin T ↪ (Fin b → F)) (hT : genericTupleBound K (k + m) D ^ b + k < T) :
    ∃ emb : Fin k ↪ Fin T, ∃ ji : Fin k → Fin b,
      Generic K D (Fin.append (fun i => v (emb i) (ji i)) x) := by
  classical
  suffices ∀ i ≤ k, ∃ emb : Fin i ↪ Fin T, ∃ ji : Fin i → Fin b,
    Generic K D (Fin.append (fun j => v (emb j) (ji j)) x) from this k le_rfl
  intro i hi
  induction i with
  | zero =>
    refine ⟨⟨Fin.elim0, fun i => i.elim0⟩, Fin.elim0, ?_⟩
    rw [Fin.append_left_nil _ _ rfl]
    exact hx.comp_of_injective (Fin.cast_injective _)
  | succ i ih =>
    obtain ⟨u, ji, hu⟩ := ih (by omega)
    obtain ⟨bad, hbad, hext⟩ := hu.exists_bad_cons_upto (m := k + m) (by omega)
    have hT' : bad.card ^ b + i < T := lt_of_le_of_lt
      (Nat.add_le_add (Nat.pow_le_pow_left hbad _) (by omega)) hT
    obtain ⟨j, hj, l, hl⟩ := exists_new_word v u bad hT'
    refine ⟨Fin.Embedding.cons u hj, Fin.cons l ji, ?_⟩
    have heq : (fun j' => v (Fin.Embedding.cons u hj j') ((Fin.cons l ji : Fin (i+1) → Fin b) j')) =
        Fin.cons (v j l) (fun j' => v (u j') (ji j')) := by
      ext q
      refine Fin.cases ?_ (fun i => ?_) q <;> rfl
    rw [heq, Fin.append_cons]
    exact (hext _ hl).comp_of_injective (Fin.cast_injective _)

theorem exists_coefficients_avoid {J : Type} [Fintype J] {k E D a b : ℕ}
    (hJ : card J < a * E + k) {K : Type} [Fintype K] [Field K]
    (hK : E * E * D < card K) :
    ∃ N T : ℕ, ∀ (F : Type) [Field F] [Algebra K F] [Fintype F], N < card F →
      ∃ c : Fin a → K → Fin E → F, ∀ v : Fin T ↪ (Fin b → F),
      ∃ emb : Fin k ↪ Fin T, ∃ ji : Fin k → Fin b, ∀ (z : J → F)
      (ui : Fin E → Fin D → J) (wi : Fin a → Fin E → J) (zi : Fin k → J),
      Injective (fun e j => z (ui e j)) →
      (∀ i e, sample (algebraMap K F) c (fun j => z (ui e j)) i = z (wi i e)) →
      (∀ i, z (zi i) = v (emb i) (ji i)) → False := by
  classical
  let A := Fin a × K × Fin E
  let m := card A
  obtain ⟨P, hP, hrel⟩ := exists_sample_relation hJ hK
  let d := P.totalDegree
  obtain ⟨N, hN⟩ := exists_generic_of_large_card K m d
  let T := genericTupleBound K (k + m) d ^ b + k + 1
  refine ⟨N, T, ?_⟩
  intro F _ _ _ hF
  obtain ⟨x, hx⟩ := hN F hF
  let eqA := Fintype.equivFin A
  let c (i : Fin a) (t : K) (e : Fin E) := x (eqA (i, t, e))
  refine ⟨c, ?_⟩
  intro v
  obtain ⟨u, j, hu⟩ := hx.exists_generic_selection (k := k) v (Nat.lt_succ_self _)
  refine ⟨u, j, ?_⟩
  intro z ui wi zi hz hc heq
  have H := hrel F c z ui wi zi hz hc
  let e : A ⊕ Fin k ≃ Fin (k + m) :=
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) eqA)).trans finSumFinEquiv
  have htuple : (Fin.append (fun i => v (u i) (j i)) x ∘ e) =
      Sum.elim (fun idx : A => c idx.1 idx.2.1 idx.2.2) (z ∘ zi) := by
    funext idx
    rcases idx with l | y
    · simp [e, finSumFinEquiv, c]
    · simp [e, finSumFinEquiv, heq, m]
  have hG := hu.comp_of_injective e.injective
  rw [htuple] at hG
  exact hG P hP le_rfl H

end Erdos571.Lower
