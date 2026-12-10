import FormalConjecturesUtil

/-!
# A signed congruence energy

At each prime-power modulus the coincidences between residues are at least as numerous
as the coincidences between a residue and a negative residue. Summing this estimate,
retaining only a bounded number of levels above the valuation of each element, gives
an average lower bound for the valuation of a difference minus that of a sum.
-/

open Finset
namespace E126Core

noncomputable section

def K (p x y : ℕ) : ℝ := ((Nat.dist x y).factorization p : ℝ) - ((x+y).factorization p : ℝ)

private def res (m x y : ℕ) : ℝ :=
  (if (x : ZMod m) = (y : ZMod m) then 1 else 0) -
  (if (x : ZMod m) = -(y : ZMod m) then 1 else 0)

private lemma res_nonneg (B : Finset ℕ) (m : ℕ) [NeZero m] :
    0 ≤ ∑ x ∈ B, ∑ y ∈ B, res m x y := by
  classical
  let r (z : ZMod m) : ℝ := ∑ y ∈ B, if (y : ZMod m) = z then 1 else 0
  have expand (f : ZMod m → ℝ) : (∑ x ∈ B, f (x : ZMod m)) = ∑ z, r z * f z := by
    simp only [r, sum_mul]
    rw [sum_comm]
    congr 1; ext x
    simp [ite_mul]
  have inner (x : ℕ) : ∑ y ∈ B, res m x y = r x - r (-(x : ZMod m)) := by
    unfold res r
    rw [sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun y _ ↦ by simp only [@eq_comm _ (x : ZMod m) y]
    · apply sum_congr rfl; intro y _
      simp only [eq_neg_iff_add_eq_zero, add_comm (x : ZMod m) (y : ZMod m)]
  simp_rw [inner]
  rw [expand (fun z ↦ r z - r (-z))]
  have inv : ∑ z, r (-z) * r (-z) = ∑ z, r z * r z :=
    Equiv.sum_comp (Equiv.neg _) (fun z ↦ r z * r z)
  have aux : (2 : ℝ) * ∑ z, r z * r (-z) ≤ ∑ z, r z * r z + ∑ z, r (-z) * r (-z) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun z _ ↦ by nlinarith [sq_nonneg (r z - r (-z))]
  simp_rw [mul_sub, sum_sub_distrib]
  linarith

private lemma cast_eq_iff_dvd_dist {m x y : ℕ} :
    (x : ZMod m) = (y : ZMod m) ↔ m ∣ Nat.dist x y := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

private lemma cast_neg_iff_dvd_add {m x y : ℕ} :
    (x : ZMod m) = -(y : ZMod m) ↔ m ∣ (x+y) := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private lemma indsum (u N : ℕ) (hu : u ≤ N) :
    (∑ k ∈ Icc 1 N, if k ≤ u then (1 : ℝ) else 0) = (u : ℝ) := by
  rw [sum_boole]
  have : (Icc 1 N).filter (· ≤ u) = Icc 1 u := by
    ext k; simp; omega
  simp [this]

/-- Off-diagonal lower bound for the signed valuation kernel on a positive set,
when the excess valuation of both `x+y` and `dist x y` is at most `L`. -/
theorem energy_ge (B : Finset ℕ) (p L : ℕ) (hp : Nat.Prime p)
    (hb : ∀ x ∈ B, x ≠ 0)
    (hcut : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      (Nat.dist x y).factorization p ≤ min (x.factorization p) (y.factorization p) + L ∧
      (x+y).factorization p ≤ min (x.factorization p) (y.factorization p) + L) :
    -(B.card : ℝ) * L ≤ ∑ ij ∈ B.offDiag, K p ij.1 ij.2 := by
  classical
  let v (x : ℕ) := x.factorization p
  let N := B.sup v + L
  let active (k x : ℕ) : Prop := v x < k ∧ k ≤ v x + L
  let Ck (k x y : ℕ) : ℝ := if active k x then (if active k y then res (p^k) x y else 0) else 0
  let C (x y : ℕ) : ℝ := ∑ k ∈ Icc 1 N, Ck k x y
  have hk (k : ℕ) : 0 ≤ ∑ x ∈ B, ∑ y ∈ B, Ck k x y := by
    have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    simpa only [sum_filter, sum_ite_irrel, sum_const_zero, Ck] using
      res_nonneg (B.filter (active k)) (p^k)
  have htotal : 0 ≤ ∑ x ∈ B, ∑ y ∈ B, C x y := by
    simp only [C]; simp_rw [sum_comm (s := B) (t := Icc 1 N)]
    exact sum_nonneg fun k _ ↦ hk k
  have hc (x : ℕ) (hx : x ∈ B) (y : ℕ) (hy : y ∈ B) (hxy : x ≠ y) : C x y = K p x y := by
    have hd : Nat.dist x y ≠ 0 := mt Nat.eq_of_dist_eq_zero hxy
    have hs : x+y ≠ 0 := by have := hb x hx; omega
    obtain ⟨hf, hg⟩ := hcut x hx y hy hxy
    have h1 : v (Nat.dist x y) ≤ N := le_trans hf <|
      Nat.add_le_add_right (le_trans (min_le_left _ _) (le_sup (f := v) hx)) L
    have h2 : v (x+y) ≤ N := le_trans hg <|
      Nat.add_le_add_right (le_trans (min_le_left _ _) (le_sup (f := v) hx)) L
    have eqn (k : ℕ) : Ck k x y = res (p^k) x y := by
      by_cases ha : active k x ∧ active k y
      · simp [Ck, ha.1, ha.2]
      have off : Ck k x y = 0 := by
        by_cases hx' : active k x
        · have hy' : ¬ active k y := fun h ↦ ha ⟨hx', h⟩; simp [Ck, hx', hy']
        · simp [Ck, hx']
      rw [off]
      by_cases hlow : k ≤ v x ∨ k ≤ v y
      · rcases hlow with h | h
        · have hz : (x : ZMod (p^k)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).2 ((hp.pow_dvd_iff_le_factorization (hb x hx)).2 h)
          simp [res, hz, @eq_comm _ (0 : ZMod (p^k)) y]
        · have hz : (y : ZMod (p^k)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).2 ((hp.pow_dvd_iff_le_factorization (hb y hy)).2 h)
          simp [res, hz]
      · have H : min (v x) (v y) + L < k := by dsimp [active] at ha; omega
        dsimp [v] at H
        have hnotd : ¬ p^k ∣ Nat.dist x y := mt (hp.pow_dvd_iff_le_factorization hd).1 (by omega)
        have hnots : ¬ p^k ∣ x+y := mt (hp.pow_dvd_iff_le_factorization hs).1 (by omega)
        simp [res, cast_eq_iff_dvd_dist, cast_neg_iff_dvd_add, hnotd, hnots]
    dsimp [v] at h1 h2
    simp only [C, eqn, res, cast_eq_iff_dvd_dist, cast_neg_iff_dvd_add,
      hp.pow_dvd_iff_le_factorization hd, hp.pow_dvd_iff_le_factorization hs, sum_sub_distrib,
      indsum _ _ h1, indsum _ _ h2, K]
  have hdiag (x : ℕ) : C x x ≤ L := by
    calc
      C x x ≤ ∑ k ∈ Icc 1 N, if active k x then (1 : ℝ) else 0 := by
        apply sum_le_sum; intro k _; by_cases h : active k x
        · simp only [Ck, h, if_true, res]; split_ifs <;> norm_num
        · simp [Ck, h]
      _ ≤ L := by
        rw [sum_boole]; norm_cast
        have hsub : (Icc 1 N).filter (fun k ↦ active k x) ⊆ Ioc (v x) (v x+L) :=
          fun _ h ↦ mem_Ioc.mpr (mem_filter.mp h).2
        simpa using card_le_card hsub
  have hdtotal : (∑ ij ∈ B.diag, C ij.1 ij.2) ≤ (B.card : ℝ) * L := by
    rw [sum_diag]; exact (sum_le_sum fun x _ ↦ hdiag x).trans_eq (by simp)
  have heq : (∑ ij ∈ B.offDiag, C ij.1 ij.2) = ∑ ij ∈ B.offDiag, K p ij.1 ij.2 :=
    sum_congr rfl fun ⟨x,y⟩ h ↦ by
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h; exact hc x hx y hy hxy
  rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), heq] at htotal
  linarith

end
end E126Core
