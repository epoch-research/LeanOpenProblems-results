import FormalConjecturesUtil

/-! # A coloring with few monochromatic symmetric pairs on each line

For odd prime `p`, a vector space of dimension `m ≤ d²` over `ZMod p` can be colored using
`p` colors so that on any affine line at most `2*d-1` parameters give two symmetric points
of the same color. The color is a sum of field norms on blocks of dimensions `1, 3, ..., 2*d-1`.
-/

namespace Erdos66.BlockNorm

open Finset Polynomial
open scoped Polynomial

noncomputable section

private def normLine {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (c e : E) : F[X] :=
  C (Algebra.norm F e) * (Algebra.lmul F E (-c/e)).charpoly

private lemma normLine_eval {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (c e : E) (he : e ≠ 0) (t : F) :
    (normLine (F := F) c e).eval t = Algebra.norm F (c + t • e) := by
  have heq : c + t • e = e * (algebraMap F E t - (-c/e)) := by
    rw [Algebra.smul_def]
    field_simp
    ring
  rw [heq, map_mul, normLine, eval_mul, eval_C, LinearMap.eval_charpoly]
  congr 1
  rw [Algebra.norm_apply, map_sub (Algebra.lmul F E), AlgHom.commutes]

private lemma normLine_natDegree {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (c e : E) (he : e ≠ 0) :
    (normLine (F := F) c e).natDegree = Module.finrank F E := by
  rw [normLine, Polynomial.natDegree_C_mul (Algebra.norm_ne_zero_iff.mpr he),
    LinearMap.charpoly_natDegree]

private lemma normLine_coeff {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (c e : E) :
    (normLine (F := F) c e).coeff (Module.finrank F E) = Algebra.norm F e := by
  rw [normLine, coeff_C_mul, ← LinearMap.charpoly_natDegree (Algebra.lmul F E (-c/e)),
    (LinearMap.charpoly_monic _).coeff_natDegree, mul_one]

private lemma normDiff_witness {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (hF : (2 : F) ≠ 0) (hodd : Odd (Module.finrank F E))
    (c e : E) : ∃ P : F[X], (∀ t : F, P.eval t = Algebra.norm F (c + t • e) -
        Algebra.norm F (c - t • e)) ∧ (e = 0 → P = 0) ∧
        (e ≠ 0 → P.natDegree = Module.finrank F E ∧ P ≠ 0) := by
  by_cases he : e = 0
  · subst e
    exact ⟨0, by simp, by simp, by simp⟩
  refine ⟨normLine c e - normLine c (-e), ?_, fun h => (he h).elim, fun _ => ?_⟩
  · intro t
    simp [normLine_eval (F := F) c e he, normLine_eval (F := F) c (-e) (neg_ne_zero.mpr he),
      sub_eq_add_neg]
  · have hd : (normLine (F := F) c e - normLine c (-e)).natDegree ≤ Module.finrank F E := by
      apply (natDegree_sub_le ..).trans
      rw [normLine_natDegree c e he, normLine_natDegree c (-e) (neg_ne_zero.mpr he), max_self]
    have hc : (normLine (F := F) c e - normLine c (-e)).coeff (Module.finrank F E) ≠ 0 := by
      have hneg : Algebra.norm F (-e) = -Algebra.norm F e := by
        have hscalar : (-1 : E) = algebraMap F E (-1 : F) := by simp
        calc
          Algebra.norm F (-e) = Algebra.norm F ((-1 : E) * e) := by rw [neg_one_mul]
          _ = _ := by rw [map_mul, hscalar, Algebra.norm_algebraMap, hodd.neg_one_pow, neg_one_mul]
      rw [coeff_sub, normLine_coeff, normLine_coeff, hneg, sub_neg_eq_add, ← two_mul]
      exact mul_ne_zero hF (Algebra.norm_ne_zero_iff.mpr he)
    exact ⟨natDegree_eq_of_le_of_coeff_ne_zero hd hc, fun h => hc (by simp [h])⟩

private lemma sum_odds_fin (d : ℕ) : ∑ i : Fin d, (2 * i.val + 1) = d^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2*i+1)]
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, ih]; ring

open scoped Classical in
/-- A `p`-coloring in up to `d²` dimensions, with at most `2*d-1` bad symmetric pairs
(counted with orientation and including parameter zero) on any centered nonconstant line. -/
theorem exists_lineColor_field (K : Type*) [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) (d m : ℕ) (hm : m ≤ d^2) :
    ∃ H : (Fin m → K) → K, ∀ c e : Fin m → K, e ≠ 0 →
      (univ.filter (fun t : K => H (c + t • e) = H (c - t • e))).card ≤ 2*d-1 := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let E (i : Fin d) := FiniteField.Extension K p (2*i.val+1)
  let V := ∀ i : Fin d, E i
  have hfr (i : Fin d) : Module.finrank K (E i) = 2*i.val+1 :=
    FiniteField.finrank_extension K p _
  have hV : Module.finrank K V = d^2 := by
    dsimp only [V]
    rw [Module.finrank_pi_fintype]
    simp_rw [hfr]
    exact sum_odds_fin d
  let ⟨f, hf⟩ := finrank_le_iff_exists_linearMap (R := K) (M := Fin m → K) (M' := V) |>.mp
    (by simpa only [hV, Module.finrank_fin_fun] using hm)
  let H (x : Fin m → K) : K := ∑ i : Fin d, Algebra.norm K (f x i)
  refine ⟨H, fun c e he => ?_⟩
  choose P heval hz hdeg using fun i : Fin d => normDiff_witness h2
    (show Odd (Module.finrank K (E i)) by rw [hfr]; exact ⟨i.val, rfl⟩) (f c i) (f e i)
  let s := univ.filter (fun i : Fin d => f e i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply he
    apply hf
    ext i
    simp only [s, not_nonempty_iff_eq_empty, filter_eq_empty_iff, mem_univ, not_not, true_implies] at h
    rw [map_zero]
    change f e i = 0
    exact @h i
  let k := s.max' hs
  have hk : k ∈ s := max'_mem ..
  have hdk := hdeg k ((mem_filter.mp hk).2)
  rw [hfr] at hdk
  let Q := ∑ i : Fin d, P i
  have hQ : Q ≠ 0 := by
    have hcoeff : Q.coeff (2*k.val+1) = (P k).leadingCoeff := by
      dsimp only [Q]
      rw [finsetSum_coeff, sum_eq_single k, ← hdk.1, coeff_natDegree]
      · intro i _ hik
        by_cases h : f e i = 0
        · simp [hz i h]
        · have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _, h⟩
          have hlt : i < k := lt_of_le_of_ne (le_max' s i hi) hik
          apply coeff_eq_zero_of_natDegree_lt
          rw [(hdeg i h).1, hfr]
          change i.val < k.val at hlt
          omega
      · simp
    exact fun h => (leadingCoeff_ne_zero.mpr hdk.2) (by simpa [h] using hcoeff.symm)
  have Qbound : Q.natDegree ≤ 2*d-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    by_cases h : f e i = 0
    · simp [hz i h]
    · rw [(hdeg i h).1, hfr]
      omega
  refine (card_le_card (t := Q.roots.toFinset) ?_).trans (Multiset.toFinset_card_le _ |>.trans
    (Q.card_roots'.trans Qbound))
  intro t ht
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots hQ).mpr
  change Q.eval t = 0
  rw [show Q.eval t = H (c + t • e) - H (c - t • e) by
    simp only [Q, eval_finsetSum, heval, H, map_add, map_smul, map_sub, sum_sub_distrib]
    rfl]
  exact sub_eq_zero.mpr (mem_filter.mp ht).2

open scoped Classical in
/-- Prime-field specialization of `exists_lineColor_field`. -/
theorem exists_lineColor (p : ℕ) [Fact p.Prime] (hodd : 2 < p) (d m : ℕ) (hm : m ≤ d^2) :
    ∃ H : (Fin m → ZMod p) → ZMod p, ∀ c e : Fin m → ZMod p, e ≠ 0 →
      (univ.filter (fun t : ZMod p => H (c + t • e) = H (c - t • e))).card ≤ 2*d-1 := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by norm_num) hodd) ((ZMod.natCast_eq_zero_iff ..).mp h)
  obtain ⟨H, hH⟩ := exists_lineColor_field (ZMod p) h2 d m hm
  refine ⟨H, fun c e he => ?_⟩
  convert hH c e he using 1
  congr 1
  ext t
  simp

end

end Erdos66.BlockNorm
