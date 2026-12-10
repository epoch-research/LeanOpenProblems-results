import Submission.PolySpec
import Submission.DensePolyEval
import Submission.DensePolyCount

/-! # Dense polynomial tables outside a hypersurface

Pairwise independent evaluations put at least one eighth of the tables above
half the expected edge count. On a field of size greater than `8 * P.totalDegree`,
Schwartz–Zippel puts strictly fewer than one eighth of the tables on `P = 0`.
-/

namespace E571.Poly

open Fintype Finset MvPolynomial Function

namespace DenseProof

open scoped Classical in
/-- Schwartz–Zippel for a full table of an arbitrary finite shape, with the
polynomial defined over the base field. Both denominators are cleared. -/
theorem zero_count_mul_card {I L : Type} [Fintype I] [Field L] [Algebra (ZMod 2) L]
    [Fintype L] [DecidableEq I] [DecidableEq L] (P : MvPolynomial I (ZMod 2)) (hP : P ≠ 0) :
    #{c : I → L | eval₂ (algebraMap (ZMod 2) L) c P = 0} * card L ≤
      P.totalDegree * card (I → L) := by
  let f := algebraMap (ZMod 2) L
  let e := Fintype.equivFin I
  let Q := (renameEquiv (ZMod 2) e) P
  let p := MvPolynomial.map f Q
  have hQ : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hP
  have hp : p ≠ 0 := fun h => hQ <| map_injective f f.injective (h.trans (map_zero _).symm)
  have hdeg : p.totalDegree ≤ P.totalDegree := calc
    _ ≤ Q.totalDegree := Finset.sup_mono (support_map_subset f Q)
    _ = _ := totalDegree_renameEquiv e P
  have hc : #{c : I → L | eval₂ f c P = 0} = #{g : Fin (card I) → L | eval g p = 0} := by
    apply Finset.card_equiv (e.arrowCongr (Equiv.refl L))
    intro c
    have he : ((e.arrowCongr (Equiv.refl L)) c) ∘ e = c := by ext i; simp [Function.comp_def]
    simp only [mem_filter_univ, p, eval_map, Q, renameEquiv_apply, eval₂_rename, he]
  have hsz := schwartz_zippel_totalDegree hp (univ : Finset L)
  rw [Fintype.piFinset_univ, card_univ] at hsz
  have hpos : (0 : ℚ≥0) < card L := by exact_mod_cast (Fintype.card_pos (α := L))
  have hnat : #{g : Fin (card I) → L | eval g p = 0} * card L ≤
      p.totalDegree * (card L ^ card I) := by
    exact_mod_cast (div_le_div_iff₀ (pow_pos hpos _) hpos).mp hsz
  rw [hc, Fintype.card_fun]
  exact hnat.trans (Nat.mul_le_mul_right _ hdeg)

end DenseProof

open DenseProof

/-- There is a table outside any specified proper polynomial hypersurface
which realizes at least half the expected number of edges in the host. -/
theorem dense : Dense := by
  classical
  intro A B Z _ _ _ _hb ha hz P hP
  refine ⟨8 * P.totalDegree + 1, ?_⟩
  intro L _ _ _ hq
  let I := (B → L) × (B → L)
  let T := CF A (B ⊕ B) Z → L
  let q := card L
  let v := q ^ card A
  let point (i : I) := Sum.elim i.1 i.2
  let R (c : T) (i : I) := ∀ a, test c a (point i) = 0
  let dr : DecidableRel R := fun c i =>
    inferInstanceAs (Decidable (∀ a, test c a (point i) = 0))
  have hinj : Injective point := (Equiv.sumArrowEquivProdArrow B B L).symm.injective
  have hn : card I = q ^ (2 * card B) := by simp [I, q, two_mul, pow_add]
  have hv : 0 < v := pow_pos Fintype.card_pos _
  have hvn : v ≤ card I := by
    rw [hn]; exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  have hedge (c : T) : (host c).edgeFinset.card = #{i : I | R c i} := by
    convert card_edgeFinset_ofRel (fun (u w : B → L) => ∀ a, test c a (Sum.elim u w) = 0) using 1
    · rfl
    · apply congrArg Finset.card
      ext i; simp [R, point]
  let S := univ.filter fun c : T => card I ≤ 2 * #{i : I | R c i} * v
  have hS : card T ≤ 8 * S.card := dense_fraction R v hv hvn
    (fun i => test_count (A := A) (Z := Z) (point i))
    (fun i j hij => test_pair_count (A := A) (x := point i) (y := point j) hz (hinj.ne hij))
  let E := univ.filter fun c : T => eval₂ (algebraMap (ZMod 2) L) c P = 0
  have hE : 8 * E.card < card T := by
    apply Nat.lt_of_mul_lt_mul_right (a := q)
    calc
      8 * E.card * q = 8 * (E.card * q) := Nat.mul_assoc ..
      _ ≤ 8 * (P.totalDegree * card T) := Nat.mul_le_mul_left _ (zero_count_mul_card (L := L) P hP)
      _ = card T * (8 * P.totalDegree) := by ring
      _ < card T * q := Nat.mul_lt_mul_of_pos_left hq Fintype.card_pos
  have hnsub : ¬ S ⊆ E := fun h => hE.not_ge (hS.trans (Nat.mul_le_mul_left _ (card_le_card h)))
  obtain ⟨c, hc, he⟩ := Finset.not_subset.mp hnsub
  refine ⟨c, ?_, ?_⟩
  · simpa [E] using he
  · change q ^ (2 * card B) ≤ 2 * (host c).edgeFinset.card * v
    rw [← hn, hedge]
    exact (mem_filter.mp hc).2

end E571.Poly
