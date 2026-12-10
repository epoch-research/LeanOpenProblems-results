import Mathlib

namespace Erdos571.Flower
open Finset Function Polynomial

/-- Polynomial evaluation in a coefficient vector. Written without `ofFn` to make
specializing the coefficients along ring homomorphisms transparent. -/
def linEval {A : Type} [CommSemiring A] {n : ℕ} (v : Fin n → A) (t : A) :=
  ∑ i, v i * t ^ (i : ℕ)

lemma eval_ofFn {K : Type} [Field K] [DecidableEq K] {n : ℕ} (v : Fin n → K) (t : K) :
    (ofFn n v).eval t = linEval v t := by
  rw [ofFn_eq_sum_monomial, eval_finsetSum]
  simp [linEval]

lemma exists_separating {K E S : Type} [Field K] [Fintype E] [Fintype S] {d : ℕ} (hd : 0 < d)
    (s : S → K) (hs : Injective s) (v : E → Fin d → K) (hv : Injective v)
    (hc : Fintype.card E * Fintype.card E * d < Fintype.card S) :
    ∃ z : S, Injective (fun e ↦ linEval (v e) (s z)) := by
  classical
  let diff (p : E × E) := ofFn d (v p.1 - v p.2)
  let bad (p : E × E) := (diff p).roots.toFinset
  have hb (p) : (bad p).card ≤ d := ((diff p).roots.toFinset_card_le).trans <|
    (card_roots' _).trans (ofFn_natDegree_lt hd _).le
  have hsize : (univ.biUnion bad).card < Fintype.card S := by
    apply lt_of_le_of_lt (Finset.card_biUnion_le) (lt_of_le_of_lt _ hc)
    simpa using Finset.sum_le_sum (s := univ) (fun i _ ↦ hb i)
  have hex : ∃ z, s z ∉ univ.biUnion bad := by
    by_contra! hall
    have h := Finset.card_le_card (show univ.image s ⊆ univ.biUnion bad by
      rintro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact hall _)
    rw [card_image_of_injective _ hs, card_univ] at h
    omega
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, fun x y he ↦ by
    by_contra hne
    apply hz
    apply mem_biUnion.mpr ⟨(x,y), mem_univ _, ?_⟩
    change s z ∈ (diff (x,y)).roots.toFinset
    rw [Multiset.mem_toFinset, mem_roots]
    · change (ofFn d (v x - v y)).IsRoot (s z)
      simpa only [map_sub, IsRoot.def, eval_sub, sub_eq_zero, eval_ofFn] using he
    · change ofFn d (v x - v y) ≠ 0
      exact fun h ↦ hne (hv (sub_eq_zero.mp <| (injective_ofFn d) <| h.trans (ofFn_zero d).symm))⟩

lemma coeff_mem_of_eval_mem {K R E : Type} [Field K] [Field R] [Algebra R K] {m : ℕ}
    [Fintype E] (hc : Fintype.card E = m) (B : IntermediateField R K)
    (z : E → K) (hz : Injective z) (hB : ∀ i, z i ∈ B) (v : Fin m → K)
    (hval : ∀ e, linEval v (z e) ∈ B) (j : Fin m) : v j ∈ B := by
  classical
  let zb (i : E) : B := ⟨z i, hB i⟩
  let vb (i : E) : B := ⟨linEval v (z i), hval i⟩
  let P := Lagrange.interpolate univ zb vb
  have hzi : Injective zb := fun _ _ h ↦ hz (congrArg Subtype.val h)
  have hP : P.map (algebraMap B K) = ofFn m v := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hz.injOn
    · exact Polynomial.degree_map_le.trans_lt (Lagrange.degree_interpolate_lt _ hzi.injOn)
    · simpa [hc] using (ofFn_degree_lt v)
    · intro i hi
      rw [eval_ofFn]
      change (P.map (algebraMap B K)).eval ((algebraMap B K) (zb i)) = _
      rw [eval_map_apply]
      exact congrArg Subtype.val (Lagrange.eval_interpolate_at_node vb hzi.injOn hi)
  have hce := congrArg (fun f : K[X] ↦ f.coeff (j : ℕ)) hP
  simp only [coeff_map, ofFn_coeff_eq_val_of_lt v j.isLt] at hce
  rw [← hce]
  exact (P.coeff ↑j).property

variable {K R : Type} [Field K] [Field R] [Algebra R K]

lemma linEval_mem {d : ℕ} (B : IntermediateField R K) (v : Fin d → K) (t : K)
    (hv : ∀ j, v j ∈ B) (ht : t ∈ B) : linEval v t ∈ B := by
  exact B.sum_mem fun j _ ↦ B.mul_mem (hv j) (B.toSubfield.pow_mem ht (j : ℕ))

/-- A polynomial map whose evaluation constraints at any `m` distinct point-vectors have
full rank on the coefficients. In particular one of the blocks indexed by the evaluation
parameters can be reconstructed by interpolation. -/
def polyColor {A : Type} [CommSemiring A] {S : Type} [Fintype S] {W : Type} {m d : ℕ}
    (s : S → A) (c : W → S → Fin m → A) (v : Fin d → A) (w : W) :=
  ∑ i, linEval (c w i) (linEval v (s i))

lemma coeff_mem_of_color {S W E : Type} [Fintype E] [Fintype S] {m d : ℕ}
    (B : IntermediateField R K) (hc : Fintype.card E = m)
    (s : S → K) (c : W → S → Fin m → K) (v : E → Fin d → K) (z : S)
    (hs : ∀ i, s i ∈ B) (hc' : ∀ w i, i ≠ z → ∀ j, c w i j ∈ B)
    (hv : ∀ e i, v e i ∈ B) (hz : Injective (fun e ↦ linEval (v e) (s z)))
    (he : ∀ w e, polyColor s c (v e) w ∈ B) (w : W) (i : S) (j : Fin m) : c w i j ∈ B := by
  classical
  obtain rfl | hne := eq_or_ne i z
  · apply coeff_mem_of_eval_mem hc B _ hz (fun e ↦ linEval_mem B _ _ (hv e) (hs _))
    intro e
    have hh := he w e
    rw [polyColor, ← Finset.add_sum_erase univ _ (mem_univ i)] at hh
    have hh' : ∑ i' ∈ univ.erase i, linEval (c w i') (linEval (v e) (s i')) ∈ B :=
      B.sum_mem fun i' hi ↦ linEval_mem B _ _ (hc' w i' (ne_of_mem_erase hi))
        (linEval_mem B _ _ (hv e) (hs i'))
    simpa using B.sub_mem hh hh'
  · exact hc' w _ hne _

end Erdos571.Flower
