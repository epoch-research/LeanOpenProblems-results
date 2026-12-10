import Submission.LowerDefs

namespace E571.Compression
open Finset Polynomial

/-- A polynomial of degree less than the number of nodes is defined over `L`
if the distinct nodes and all evaluations belong to `L`. -/
theorem coefficients_mem {K ι : Type} [Field K] [CharZero K] [Fintype ι] {s : ℕ}
    (L : IntermediateField ℚ K) (hc : Fintype.card ι = s)
    (a : Fin s → K) (v : ι → K) (hv : Function.Injective v) (hvL : ∀ e, v e ∈ L)
    (heval : ∀ e, (∑ j, a j * v e ^ j.val) ∈ L) : ∀ j, a j ∈ L := by
  classical
  let w : ι → L := fun e => ⟨v e, hvL e⟩
  let b : ι → L := fun e => ⟨_, heval e⟩
  have hw : Function.Injective w := fun _ _ h => hv (congrArg Subtype.val h)
  let q : L[X] := Lagrange.interpolate univ w b
  let inc : L →+* K := L.subtype
  have heq : ofFn s a = q.map inc := by
    apply eq_of_degrees_lt_of_eval_index_eq univ hv.injOn
    · simpa [hc] using ofFn_degree_lt a
    · exact degree_map_le.trans_lt (Lagrange.degree_interpolate_lt b hw.injOn)
    · intro e _
      change (ofFn s a).eval (v e) = (q.map inc).eval (inc (w e))
      rw [eval_map_apply, show q.eval (w e) = b e from
        Lagrange.eval_interpolate_at_node b hw.injOn (mem_univ e)]
      change (ofFn s a).eval (v e) = ∑ j, a j * v e ^ j.val
      simp [ofFn_eq_sum_monomial, eval_finsetSum]
  intro j
  have hj := congrArg (fun p : K[X] => p.coeff j.val) heq
  rw [ofFn_coeff_eq_val_of_lt a j.isLt, coeff_map] at hj
  rw [hj]
  exact (q.coeff j.val).property

private theorem proj_mem {K : Type} [Field K] [CharZero K] {z u : ℕ}
    (L : IntermediateField ℚ K) (t : ℕ) {x y : Pt z u K}
    (hx : ∀ d, x d ∈ L) (hy : ∀ d, y d ∈ L) : proj t x y ∈ L := by
  have term {w : K} (hw : w ∈ L) (n : ℕ) : w * (t : K) ^ n ∈ L :=
    mul_mem hw (pow_mem (natCast_mem L t) n)
  exact L.add_mem (L.add_mem (L.sum_mem fun i _ => term (hx (.inl i)) _)
    (L.sum_mem fun i _ => term (hx (.inr i)) _)) (L.sum_mem fun i _ => term (hy (.inl i)) _)

/-- Subtract the contributions from all other projections before interpolating
at the selected projection. -/
theorem recover_slice {K ι : Type} [Field K] [CharZero K] [Fintype ι] {z u h s : ℕ}
    (L : IntermediateField ℚ K) {t : Fin h} {c : CIdx u h s → K} {x y : ι → Pt z u K}
    (hcard : Fintype.card ι = s) (hr : ∀ e, PolyRel c (x e) (y e))
    (ht : Function.Injective (fun e => proj t.val (x e) (y e)))
    (hx : ∀ e d, x e d ∈ L) (hy : ∀ e d, y e d ∈ L)
    (hc : ∀ i t' j, t' ≠ t → c (i,t',j) ∈ L) (i : Fin u) : ∀ j, c (i,t,j) ∈ L := by
  classical
  have hp (t' : Fin h) (e : ι) : proj t'.val (x e) (y e) ∈ L :=
    proj_mem L _ (hx e) (hy e)
  apply coefficients_mem L hcard (fun j => c (i,t,j)) _ ht (hp t)
  intro e
  let valAt (t' : Fin h) := ∑ j : Fin s, c (i,t',j) * proj t'.val (x e) (y e) ^ j.val
  change valAt t ∈ L
  have heq : valAt t + ∑ t' ∈ univ.erase t, valAt t' = y e (.inr i) :=
    (add_sum_erase _ valAt (mem_univ t)).trans (hr e i).symm
  rw [eq_sub_of_add_eq heq]
  exact L.sub_mem (hy _ _) (L.sum_mem fun t' hm => L.sum_mem fun j _ =>
    L.mul_mem (hc i t' j (mem_erase.mp hm).1) (pow_mem (hp t' e) j.val))

end E571.Compression
