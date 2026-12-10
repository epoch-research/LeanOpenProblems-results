import FormalConjecturesUtil
/-! Factorization and normalized evaluation. -/
open scoped BigOperators
open Polynomial
namespace ErdPoly

theorem factor {n : ℕ} {P : ℂ[X]} (hm : P.Monic) (hd : P.natDegree = n)
    (z : Fin n → ℂ) (hz : Function.Injective z) (hr : ∀ j, P.eval (z j) = 0) :
    P = ∏ j, (X - C (z j)) := by
  classical
  let e : Fin n ↪ ℂ := ⟨z, hz⟩
  have h : P.roots = (Finset.univ.map e).val :=
    roots_eq_of_natDegree_le_card_of_ne_zero (by
      intro u hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hu
      exact hr j) (by simp [hd]) hm.ne_zero
  calc
    P = _ := (IsAlgClosed.splits P).eq_prod_roots_of_monic hm
    _ = ∏ j, (X - C (z j)) := by rw [h, Finset.map_val, Multiset.map_map]; rfl

theorem prod_one_sub_div {n : ℕ} {P : ℂ[X]} (z : Fin n → ℂ)
    (hf : P = ∏ j, (X - C (z j))) (hn : ∀ j, z j ≠ 0)
    {a : ℂ} (ha : P.eval a = P.eval 0) : ∏ j, (1 - a / z j) = 1 := by
  classical
  rw [hf] at ha
  simp only [eval_prod, eval_sub, eval_X, eval_C, zero_sub] at ha
  calc
    ∏ j, (1 - a / z j) = ∏ j, ((a - z j) / (-z j)) := by
      apply Finset.prod_congr rfl
      intro j _
      field_simp [hn j]
      <;> ring
    _ = 1 := by rw [Finset.prod_div_distrib, ha, div_self]; exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ neg_ne_zero.mpr (hn j))

end ErdPoly
