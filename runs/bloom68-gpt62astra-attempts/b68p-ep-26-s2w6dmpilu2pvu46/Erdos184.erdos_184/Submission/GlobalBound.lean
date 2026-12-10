import Submission.PeelingDefs
import Submission.Rotation
import Submission.GlobalBoundPotential
import Submission.GlobalBoundPocket

/-! A linear cover bound conditional on dense peeling. Vertex retirements are paid
for at a fixed rate per vertex. In a large pocket without enough high-degree
vertices, the rotation cycle instead pays for itself by decreasing the potential. -/

namespace EG
namespace GlobalBoundAux

private def rate : ℕ := 9 * cutoff + 1600

private lemma dense_rate : 1600 ≤ rate := Nat.le_add_left ..
private lemma small_rate : 9 * cutoff ≤ rate := Nat.le_add_right ..

private noncomputable def budget (E : ES) (S : VS) : ℝ :=
  ((rate * S.card : ℕ) : ℝ) + potential E S

/-- A step records its cover, its strictly smaller remainder, and the amortized cost. -/
private def Peels (E : ES) (S : VS) : Prop :=
  ∃ (H : ES) (U : VS) (j : ℕ), H ⊆ E ∧ Cov H j ∧ On (E \ H) U ∧
    U.card + (E \ H).card < S.card + E.card ∧ (j : ℝ) + budget (E \ H) U ≤ budget E S

private lemma retire {E H : ES} {S A : VS} {j : ℕ} (hAS : A ⊆ S) (hA : A.Nonempty)
    (hHE : H ⊆ E) (hcov : Cov H j) (hon : On (E \ H) (S \ A))
    (hj : j ≤ rate * A.card) : Peels E S := by
  have hsize := Finset.card_sdiff_add_card_eq_card hAS
  have hcost : j + rate * (S \ A).card ≤ rate * S.card := calc
    _ ≤ rate * A.card + rate * (S \ A).card := Nat.add_le_add_right hj _
    _ = rate * S.card := by rw [Nat.add_comm, ← Nat.mul_add, hsize]
  have hreal : (j : ℝ) + ((rate * (S \ A).card : ℕ) : ℝ) ≤ ((rate * S.card : ℕ) : ℝ) := by
    exact_mod_cast hcost
  refine ⟨H, S \ A, j, hHE, hcov, hon, ?_, ?_⟩
  · have := hA.card_pos
    have := Finset.card_le_card (Finset.sdiff_subset : E \ H ⊆ E)
    omega
  · have hmono := potential_mono (Finset.sdiff_subset : E \ H ⊆ E) (Finset.sdiff_subset : S \ A ⊆ S)
    unfold budget
    linarith only [hreal, hmono]

private lemma small_step {E : ES} {S X T : VS} (h : On E S) (hne : X.Nonempty)
    (hXT : X ⊆ T) (hTS : T ⊆ S) (ht : T.card ≤ 3 * X.card)
    (hn : ∀ x ∈ X, nb E S x ⊆ T) (hs : X.card ≤ cutoff) : Peels E S := by
  apply retire (hXT.trans hTS) hne (Finset.filter_subset _ _) (Cov.singles (ind E T))
    (retire_pocket h hXT hn)
  calc
    (ind E T).card ≤ T.card * T.card := card_ind_le E T
    _ ≤ (3 * X.card) * (3 * X.card) := Nat.mul_le_mul ht ht
    _ = (9 * X.card) * X.card := by ring
    _ ≤ rate * X.card := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 9 hs).trans small_rate)

/-- On the sparse side of the dichotomy, at least `q^99` vertices lose a
neighbor at degree less than `q^98`. No vertices need to be retired. -/
private lemma sparse_step {E : ES} {S X : VS} {w : List ℕ} {q : ℕ} (h : On E S)
    (hXS : X ⊆ S) (hw : Cycle w) (hwE : pe w ⊆ E) (hXw : X ⊆ w.toFinset)
    (hq : 2 ≤ q) (hs : q ^ 100 ≤ X.card)
    (hfew : ¬ X.card ≤ 2 * (X.filter fun x => q ^ 98 ≤ (nb E S x).card).card) : Peels E S := by
  let B := X.filter fun x => q ^ 98 ≤ (nb E S x).card
  let L := X \ B
  have hsum : L.card + B.card = X.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change ¬ X.card ≤ 2 * B.card at hfew
  have hpow : 2 * q ^ 99 ≤ q ^ 100 := calc
    _ ≤ q * q ^ 99 := Nat.mul_le_mul_right _ hq
    _ = q ^ 100 := by rw [pow_succ q 99, Nat.mul_comm]
  have hcount : q ^ 99 ≤ L.card := by omega
  have hdrop : 1 + potential (E \ pe w) S ≤ potential E S := by
    apply potential_drop Finset.sdiff_subset ((Finset.sdiff_subset : L ⊆ X).trans hXS)
      (by omega : 0 < q) hcount
    intro x hx
    obtain ⟨hxX, hxB⟩ := Finset.mem_sdiff.mp hx
    exact ⟨degree_lt_after_cycle h hw hwE (hXw hxX), le_of_lt (lt_of_not_ge
      (fun hhi => hxB (Finset.mem_filter.mpr ⟨hxX, hhi⟩)))⟩
  have hlt : E \ pe w ⊂ E := ssubset_of_subset_of_ne Finset.sdiff_subset (by
    intro heq
    rw [heq] at hdrop
    linarith only [hdrop])
  refine ⟨pe w, S, 1, hwE, Cov.one (Or.inr ⟨w, hw, rfl⟩), h.mono Finset.sdiff_subset (Finset.Subset.refl S),
    Nat.add_lt_add_left (Finset.card_lt_card hlt) _, ?_⟩
  unfold budget
  simp only [Nat.cast_one]
  linarith only [hdrop]

private lemma peeling_step (dense : DensePeeling) {E : ES} {S : VS} (h : On E S)
    (hne : S.Nonempty) : Peels E S := by
  by_cases hmin : ∀ x ∈ S, 2 ≤ (nb E S x).card
  · obtain ⟨X, T, w, hX, hXT, hTS, ht, hn, hw, hwE, hXw⟩ := rotationPocket h hne hmin
    by_cases hbig : cutoff ≤ X.card
    · obtain ⟨q, hq, hlo, hhi⟩ := exists_scale hbig
      by_cases hhigh : X.card ≤ 2 * (X.filter fun x => q ^ 98 ≤ (nb E S x).card).card
      · obtain ⟨A, hAX, hsize, H, hHE, hcov, hon⟩ := dense h hXT hTS ht hn hq hlo hhi hhigh
        have hA : A.Nonempty := Finset.card_pos.mp (by have := hX.card_pos; omega)
        apply retire ((hAX.trans hXT).trans hTS) hA hHE hcov hon
        calc
          20 * X.card ≤ 20 * (80 * A.card) := Nat.mul_le_mul_left 20 hsize
          _ = 1600 * A.card := by rw [← Nat.mul_assoc]
          _ ≤ rate * A.card := Nat.mul_le_mul_right _ dense_rate
      · exact sparse_step h (hXT.trans hTS) hw hwE hXw ((by decide : 2 ≤ 2 ^ 120).trans hq) hlo hhigh
    · exact small_step h hX hXT hTS ht hn (le_of_not_ge hbig)
  · push Not at hmin
    obtain ⟨x, hx, hd⟩ := hmin
    obtain ⟨H, hHE, hcard, hon⟩ := retire_vertex h x
    apply retire (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x) hHE (Cov.singles H) hon
    simp only [Finset.card_singleton, Nat.mul_one]
    exact (show H.card ≤ 1600 by omega).trans dense_rate

private theorem budget_cover (dense : DensePeeling) (E : ES) (S : VS) (h : On E S) :
    ∃ k : ℕ, Cov E k ∧ (k : ℝ) ≤ budget E S := by
  by_cases hs : S.Nonempty
  · obtain ⟨H, U, j, hHE, hcov, hon, hlt, hpay⟩ := peeling_step dense h hs
    obtain ⟨k, hk, hbound⟩ := budget_cover dense (E \ H) U hon
    refine ⟨j + k, ?_, ?_⟩
    · simpa only [Finset.union_sdiff_of_subset hHE] using hcov.union hk Finset.sdiff_disjoint.symm
    · rw [Nat.cast_add]
      linarith only [hpay, hbound]
  · have hE : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => hs ⟨e.1, (h e he).2.1⟩
    have hS := Finset.not_nonempty_iff_eq_empty.mp hs
    subst E S
    exact ⟨0, Cov.empty, by simp [budget, potential]⟩
termination_by S.card + E.card
decreasing_by exact hlt

end GlobalBoundAux

open GlobalBoundAux in
/-- The amortized cover budget is linear in the vertex count, uniformly over all
labelled edge sets, assuming just the specified dense peeling step. -/
theorem globalBound (dense : DensePeeling) :
    ∃ C : ℕ, ∀ (E : ES) (S : VS), On E S → Cov E (C * S.card) := by
  let C := ⌈(rate : ℝ) + seriesMass⌉₊
  have hC : (rate : ℝ) + seriesMass ≤ (C : ℝ) := Nat.le_ceil _
  refine ⟨C, fun E S h => ?_⟩
  obtain ⟨k, hk, hbound⟩ := budget_cover dense E S h
  apply hk.mono
  have hlin : budget E S ≤ ((rate : ℝ) + seriesMass) * S.card := by
    rw [budget, Nat.cast_mul, add_mul]
    exact add_le_add le_rfl (potential_le E S)
  exact_mod_cast (hbound.trans hlin).trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg S.card))

end EG
