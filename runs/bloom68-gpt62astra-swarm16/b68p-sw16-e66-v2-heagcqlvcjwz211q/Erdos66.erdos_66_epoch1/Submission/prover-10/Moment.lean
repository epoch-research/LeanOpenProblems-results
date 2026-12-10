import FormalConjecturesUtil

/-! # Polynomial colors with few symmetric coincidences on lines -/

noncomputable section
namespace Erdos66.Moment

open Polynomial Finset

structure Form (K E : Type*) [Field K] [AddCommGroup E] [Module K E] (d : ℕ) where
  val : E → K
  line : E → E → K[X]
  eval_line : ∀ m v a, (line m v).eval a = val (m + a • v)
  degree_line : ∀ m v, (line m v).natDegree ≤ d
  coeff_line : ∀ m v, (line m v).coeff d = val v
  neg_val : ∀ v, val (-v) = (-1 : K)^d * val v
  aniso : ∀ v, val v = 0 → v = 0

variable {K : Type*} [Field K] [CharZero K]

def palette {m : ℕ} {E : Fin m → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {d : Fin m → ℕ} (F : ∀ i, Form K (E i) (d i)) (z : ∀ i, E i) : K :=
  ∑ i, (F i).val (z i)

theorem exists_mirror_polynomial {m D : ℕ} {E : Fin m → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {d : Fin m → ℕ} (F : ∀ i, Form K (E i) (d i))
    (hodd : ∀ i, Odd (d i)) (hstrict : StrictMono d) (hbound : ∀ i, d i ≤ D)
    (z v : ∀ i, E i) (hv : v ≠ 0) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ D ∧
      ∀ a, P.eval a = palette F (z + a • v) - palette F (z - a • v) := by
  classical
  let g (i : Fin m) := (F i).line (z i) (v i) - (F i).line (z i) (-v i)
  have hdeg (i : Fin m) : (g i).natDegree ≤ d i :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le ((F i).degree_line ..) ((F i).degree_line ..))
  let I := Finset.univ.filter fun i => v i ≠ 0
  have hI : I.Nonempty := by
    by_contra! h
    apply hv
    funext i
    have hnot : i ∉ I := by simp [h]
    simpa [I] using hnot
  let j := I.max' hI
  have hjm : j ∈ I := Finset.max'_mem _ _
  have hj : v j ≠ 0 := (Finset.mem_filter.mp hjm).2
  refine ⟨∑ i, g i, ?_, ?_, ?_⟩
  · have hjc : (g j).coeff (d j) ≠ 0 := by
      dsimp only [g]
      rw [coeff_sub, (F j).coeff_line, (F j).coeff_line, (F j).neg_val,
        (hodd j).neg_one_pow]
      intro h
      have : (F j).val (v j) = 0 := by linear_combination h / 2
      exact hj ((F j).aniso _ this)
    apply fun h => hjc ?_
    have hz : (∑ i, g i).coeff (d j) = 0 := by rw [h]; simp
    rw [finsetSum_coeff, Finset.sum_eq_single j] at hz
    · exact hz
    · intro i _ hij
      by_cases hvi : v i = 0
      · simp [g, hvi]
      · have hmem : i ∈ I := by simp [I, hvi]
        have hij' : i < j := lt_of_le_of_ne (Finset.le_max' _ _ hmem) hij
        exact coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_lt (hstrict hij'))
    · simp
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ => (hdeg i).trans (hbound i)
  · intro a
    simp [palette, g, eval_finsetSum, Finset.sum_add_distrib, Finset.sum_neg_distrib, Form.eval_line, sub_eq_add_neg]

theorem card_mirror_le {m D : ℕ} {E : Fin m → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module K (E i)] {d : Fin m → ℕ} (F : ∀ i, Form K (E i) (d i))
    (hodd : ∀ i, Odd (d i)) (hstrict : StrictMono d) (hbound : ∀ i, d i ≤ D)
    (z v : ∀ i, E i) (hv : v ≠ 0) (S : Finset K)
    (hS : ∀ a ∈ S, palette F (z + a • v) = palette F (z - a • v)) : S.card ≤ D := by
  classical
  obtain ⟨P,hP,hD,h⟩ := exists_mirror_polynomial F hodd hstrict hbound z v hv
  exact (Finset.card_le_card (t := P.roots.toFinset) (by
    intro a ha
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    rw [h, hS a ha, sub_self])).trans (P.roots.toFinset_card_le.trans (P.card_roots' |>.trans hD))

end Erdos66.Moment