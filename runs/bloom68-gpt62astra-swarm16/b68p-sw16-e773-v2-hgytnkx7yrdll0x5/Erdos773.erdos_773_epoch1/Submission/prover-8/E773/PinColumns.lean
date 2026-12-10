import Submission.E773.PinBasic

/-!
# A shared, separated pair of columns

Instead of counting pairs in contiguous blocks and discarding short gaps, average over
translates of a progression of `12 * K` positions with step `L / (12 * K)`. Somewhere
the mean row occupancy is at least two. Counting pairs in that progression gives a
shared pair on at least a `1 / (12 * K)^2` fraction of the rows. Distinct positions are
already separated by at least the step size.
-/

namespace E773.Pin
open Finset

/-- Some translate of the grid has at least two hits per row on average. -/
private theorem exists_rich_grid (S : Finset ℤ) (C : ℤ → Finset ℤ) {N K d : ℕ}
    (hN : 0 < N) (hspan : (12 * K) * d ≤ N)
    (hbox : ∀ x ∈ S, C x ⊆ Icc (-(2 * N : ℤ)) (2 * N))
    (hsize : ∀ x ∈ S, N ≤ (C x).card * K) :
    ∃ t : ℤ, 2 * S.card ≤ ∑ x ∈ S,
      ((range (12 * K)).filter fun i ↦ t + (i * d : ℕ) ∈ C x).card := by
  classical
  let T : Finset ℤ := Icc (-(3 * N : ℤ)) (2 * N)
  let I := range (12 * K)
  let F (x t : ℤ) := I.filter fun i ↦ t + (i * d : ℕ) ∈ C x
  have hT : T.card ≤ 6 * N := by
    rw [show T = Icc (-(3 * N : ℤ)) (2 * N) from rfl, Int.card_Icc, Int.toNat_le]
    omega
  have hrow (x : ℤ) (hx : x ∈ S) : 12 * N ≤ ∑ t ∈ T, (F x t).card := by
    let R (i : ℕ) (t : ℤ) := t + (i * d : ℕ) ∈ C x
    calc
      12 * N ≤ ∑ _i ∈ I, (C x).card := by
        simpa [I, mul_assoc, mul_comm, mul_left_comm] using
          Nat.mul_le_mul_left 12 (hsize x hx)
      _ ≤ ∑ i ∈ I, (T.filter (R i)).card := by
        refine sum_le_sum fun i hi ↦ ?_
        have hiN : i * d ≤ N := (Nat.mul_le_mul_right d (mem_range.mp hi).le).trans hspan
        have hshift : ((i * d : ℕ) : ℤ) ≤ N := by exact_mod_cast hiN
        apply card_le_card_of_injOn (fun h : ℤ ↦ h - (i * d : ℕ))
        · intro h hh
          change h ∈ C x at hh
          obtain ⟨hl, hr⟩ := mem_Icc.mp (hbox x hx hh)
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
          · dsimp only; omega
          · dsimp only; omega
          · simpa only [R, sub_add_cancel] using hh
        · intro a _ b _ hab
          exact sub_left_inj.mp hab
      _ = ∑ t ∈ T, (F x t).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have hav : (∑ _t ∈ T, 2 * S.card) ≤ ∑ t ∈ T, ∑ x ∈ S, (F x t).card := calc
    _ = T.card * (2 * S.card) := by simp
    _ ≤ (6 * N) * (2 * S.card) := Nat.mul_le_mul_right _ hT
    _ = ∑ _x ∈ S, 12 * N := by simp; ring
    _ ≤ ∑ x ∈ S, ∑ t ∈ T, (F x t).card := sum_le_sum hrow
    _ = _ := sum_comm
  have hne : T.Nonempty := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨t, _, ht⟩ := exists_le_of_sum_le hne hav
  exact ⟨t, ht⟩

private def increasingPairs (s : Finset ℕ) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter fun q ↦ q.1 < q.2

private lemma card_le_one_add_pairs (s : Finset ℕ) : s.card ≤ 1 + (increasingPairs s).card := by
  rw [increasingPairs, card_product_filter_lt]
  cases s.card with
  | zero => simp
  | succ n => rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega

/-- If the total number of hits is at least twice the row count, the total number of
pairs of hits is at least the row count. Pigeonhole among at most `m^2` pairs. -/
private theorem popular_positions (S : Finset ℤ) {m : ℕ} (hm : 2 ≤ m) (F : ℤ → Finset ℕ)
    (hF : ∀ x ∈ S, F x ⊆ range m) (hhit : 2 * S.card ≤ ∑ x ∈ S, (F x).card) :
    ∃ i j : ℕ, i < j ∧ j < m ∧ ∃ S' : Finset ℤ, S' ⊆ S ∧ S.card ≤ m^2 * S'.card ∧
      ∀ x ∈ S', i ∈ F x ∧ j ∈ F x := by
  classical
  let P := increasingPairs (range m)
  let rows (q : ℕ × ℕ) := S.filter fun x ↦ q ∈ increasingPairs (F x)
  have hsub (x : ℤ) (hx : x ∈ S) : increasingPairs (F x) ⊆ P := by
    intro q hq
    obtain ⟨hprod, hlt⟩ := mem_filter.mp hq
    obtain ⟨hi, hj⟩ := mem_product.mp hprod
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hF x hx hi, hF x hx hj⟩, hlt⟩
  have hcount : S.card ≤ ∑ q ∈ P, (rows q).card := by
    have h₁ := calc
      2 * S.card ≤ ∑ x ∈ S, (F x).card := hhit
      _ ≤ ∑ x ∈ S, (1 + (increasingPairs (F x)).card) :=
        sum_le_sum fun x _ ↦ card_le_one_add_pairs (F x)
      _ = S.card + ∑ x ∈ S, (increasingPairs (F x)).card := by simp [sum_add_distrib]
    have h₂ : (∑ x ∈ S, (increasingPairs (F x)).card) = ∑ q ∈ P, (rows q).card := calc
      _ = ∑ x ∈ S, (P.filter fun q ↦ q ∈ increasingPairs (F x)).card := by
        refine sum_congr rfl fun x hx ↦ ?_
        rw [filter_mem_eq_inter, inter_eq_right.mpr (hsub x hx)]
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun x q ↦ q ∈ increasingPairs (F x))
    omega
  have hne : P.Nonempty :=
    ⟨(0, 1), mem_filter.mpr ⟨mk_mem_product (mem_range.mpr (by omega))
      (mem_range.mpr (by omega)), by decide⟩⟩
  obtain ⟨⟨i, j⟩, hq, hmax⟩ := P.exists_max_image (fun q ↦ (rows q).card) hne
  obtain ⟨hprod, hlt⟩ := mem_filter.mp hq
  refine ⟨i, j, hlt, mem_range.mp (mem_product.mp hprod).2, rows (i, j), filter_subset .., ?_, ?_⟩
  · have hP : P.card ≤ m^2 := by
      simpa [P, increasingPairs, sq] using card_filter_le (range m ×ˢ range m) (fun q ↦ q.1 < q.2)
    calc
      S.card ≤ ∑ q ∈ P, (rows q).card := hcount
      _ ≤ P.card * (rows (i, j)).card := sum_le_card_nsmul _ _ _ hmax
      _ ≤ m^2 * (rows (i, j)).card := Nat.mul_le_mul_right _ hP
  · intro x hx
    exact mem_product.mp (mem_filter.mp (mem_filter.mp hx).2).1

/-- Dense columns in the integer box supply a shared gap at *every* admissible scale.
The phase attached to the gap is the difference of the two original column frequencies.
No sign assumption on `u` is needed. -/
theorem gapSupply_of_dense_columns {E : Finset ℤ} {C : ℤ → Finset ℤ} {ξ θ : ℤ → ℝ}
    {N K : ℕ} {u : ℝ} (hK : 2 ≤ K)
    (hbox : ∀ x ∈ E, C x ⊆ Icc (-(2 * N : ℤ)) (2 * N))
    (hsize : ∀ x ∈ E, N ≤ (C x).card * K)
    (hedge : ∀ x ∈ E, ∀ h ∈ C x, Near ((x : ℝ) * ξ h - h * θ x) u) :
    GapSupply E θ N ((12 * K)^2) u := by
  classical
  intro S hSE _ L hBL hLN
  let m := 12 * K
  let d := L / m
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmB : 2 * m ≤ m^2 := by simpa [sq] using Nat.mul_le_mul_right m hm
  have hmL : m ≤ L := by change m^2 ≤ L at hBL; omega
  have hd : 0 < d := Nat.div_pos hmL (by omega)
  have hmd : m * d ≤ L := Nat.mul_div_le L m
  obtain ⟨t, ht⟩ := exists_rich_grid S C (by omega : 0 < N) (hmd.trans hLN)
    (fun x hx ↦ hbox x (hSE hx)) (fun x hx ↦ hsize x (hSE hx))
  let col (i : ℕ) : ℤ := t + (i * d : ℕ)
  let F (x : ℤ) := (range m).filter fun i ↦ col i ∈ C x
  obtain ⟨i, j, hij, hj, S', hsub, hcard, hboth⟩ := popular_positions S hm F
    (fun _ _ ↦ filter_subset ..) ht
  let p := (j - i) * d
  have hdp : d ≤ p := Nat.le_mul_of_pos_left d (by omega)
  have hpL : p ≤ L := (Nat.mul_le_mul_right d (by omega : j - i ≤ m)).trans hmd
  have hLp : L ≤ m^2 * p := calc
    L ≤ m * (d + 1) := (Nat.lt_mul_div_succ L (by omega : 0 < m)).le
    _ ≤ m * (2 * d) := Nat.mul_le_mul_left _ (by omega)
    _ = (2 * m) * d := by ring
    _ ≤ m^2 * d := Nat.mul_le_mul_right d hmB
    _ ≤ m^2 * p := Nat.mul_le_mul_left _ hdp
  refine ⟨p, ξ (col j) - ξ (col i), S', hd.trans_le hdp, hpL, hLp, hsub, hcard, ?_⟩
  intro x hx
  obtain ⟨hiC, hjC⟩ := hboth x hx
  have hxE := hSE (hsub hx)
  have h := (hedge x hxE _ (mem_filter.mp hiC).2).sub (hedge x hxE _ (mem_filter.mp hjC).2)
  convert h using 1
  · dsimp [col, p]
    push_cast [Nat.cast_sub hij.le]
    ring
  · ring

end E773.Pin
