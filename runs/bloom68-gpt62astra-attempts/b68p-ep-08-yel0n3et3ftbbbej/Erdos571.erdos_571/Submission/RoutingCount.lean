import Submission.PathCounts

/-! Count the good long paths by charging a failure to a shortest missing
piece. All estimates below are scaled integer inequalities, so the division
by the heavy-fraction denominator introduces no rounding loss. -/

noncomputable section
open scoped Classical
open Finset
namespace Erdos571.Routing
open Paths

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : ℕ → Finset (List V)}

/-- A shortest missing short subpath has all its proper pieces selected. -/
private theorem omitted_subpath {n r : ℕ} {p : List V} (hp : p ∈ paths G n)
    (hn : ¬ ∀ i, 1 ≤ i → i ≤ r → ∀ z, z+i ≤ n → (p.drop z).take (i+1) ∈ S i) :
    ∃ j z, 1 ≤ j ∧ j ≤ r ∧ z+j ≤ n ∧ (p.drop z).take (j+1) ∈ adm G S j \ S j := by
  let bad (i : ℕ) := 1 ≤ i ∧ i ≤ r ∧ ∃ z, z+i ≤ n ∧ (p.drop z).take (i+1) ∉ S i
  have hex : ∃ i, bad i := by
    by_contra h
    apply hn
    intro i hi hir z hz
    by_contra hm
    exact h ⟨i, hi, hir, z, hz, hm⟩
  let j := Nat.find hex
  obtain ⟨hj, hjr, z, hz, hm⟩ : bad j := Nat.find_spec hex
  refine ⟨j, z, hj, hjr, hz, mem_sdiff.mpr ⟨mem_filter.mpr ⟨subpath_mem hp hz, ?_⟩, hm⟩⟩
  intro i hi hij t ht
  rw [List.drop_take, List.take_take, Nat.min_eq_left (show i+1 ≤ j+1-t by omega), List.drop_drop]
  by_contra h
  exact Nat.find_min hex hij ⟨hi, hij.le.trans hjr, z+t, by omega, h⟩

/-- Scaled loss at one length and one position. The `d` powers recombine
exactly, while the `K` power is bounded uniformly in the cut length. -/
private theorem extension_mass {d K A n j z : ℕ} (hG : BetweenDegrees G d (K*d)) (hK : 0 < K)
    (T : Finset (List V)) (hf : A * T.card ≤ Fintype.card V * d^j) (hz : z+j ≤ n) :
    A * ((paths G n).filter (fun p => (p.drop z).take (j+1) ∈ T)).card ≤
      K^n * (Fintype.card V * d^n) := calc
  _ ≤ A * (T.card * (K*d)^(n-j)) := Nat.mul_le_mul_left _ (card_extensions hG T hz)
  _ = (A*T.card) * (K*d)^(n-j) := (mul_assoc ..).symm
  _ ≤ (Fintype.card V * d^j) * (K*d)^(n-j) := Nat.mul_le_mul_right _ hf
  _ = K^(n-j) * (Fintype.card V * (d^j * d^(n-j))) := by rw [mul_pow]; ac_rfl
  _ = K^(n-j) * (Fintype.card V * d^n) := by rw [← pow_add, show j+(n-j) = n by omega]
  _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK (Nat.sub_le ..))

/-- With few omitted admissible paths at every length at most `r`, enough of
the `n`-paths have *every* short piece selected. -/
theorem many_good {d K A n r : ℕ} (hG : BetweenDegrees G d (K*d)) (hK : 0 < K) (hd : 2*n ≤ d)
    (hA : ((n+1)^2 * K^n) * 2^(n+1) ≤ A)
    (hfew : ∀ j, 1 ≤ j → j ≤ r → A * (adm G S j \ S j).card < Fintype.card V * d^j) :
    let Good := (paths G n).filter (fun p => ∀ i, 1 ≤ i → i ≤ r → ∀ z, z+i ≤ n →
      (p.drop z).take (i+1) ∈ S i)
    Fintype.card V * d^n ≤ 2^(n+1) * Good.card := by
  intro Good
  let P := paths G n
  let Bad := P \ Good
  let I := ((range (n+1)) ×ˢ (range (n+1))).filter (fun u =>
    1 ≤ u.1 ∧ u.1 ≤ r ∧ u.2+u.1 ≤ n)
  let cut (u : ℕ × ℕ) := P.filter (fun p => (p.drop u.2).take (u.1+1) ∈ adm G S u.1 \ S u.1)
  have cover : Bad ⊆ I.biUnion cut := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    simp only [Good, mem_filter] at hn
    obtain ⟨j, z, hj, hjr, hz, hm⟩ := omitted_subpath (S := S) (r := r) hp (fun hg => hn ⟨hp, hg⟩)
    exact mem_biUnion.mpr ⟨(j,z), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hj, hjr, hz⟩,
      mem_filter.mpr ⟨hp, hm⟩⟩
  have loss (u : ℕ × ℕ) (hu : u ∈ I) : A * (cut u).card ≤ K^n * (Fintype.card V * d^n) := by
    obtain ⟨_, hj, hjr, hz⟩ := mem_filter.mp hu
    exact extension_mass hG hK _ (hfew u.1 hj hjr).le hz
  have sizeI : I.card ≤ (n+1)^2 := calc
    _ ≤ ((range (n+1)) ×ˢ (range (n+1))).card := card_le_card (filter_subset ..)
    _ = _ := by rw [card_product, card_range, pow_two]
  let Q := (n+1)^2 * K^n
  have bad_mass : 2^(n+1) * Bad.card ≤ Fintype.card V * d^n := by
    apply Nat.le_of_mul_le_mul_left (hc := show 0 < Q by dsimp [Q]; positivity)
    calc
      Q * (2^(n+1) * Bad.card) = (Q * 2^(n+1)) * Bad.card := (mul_assoc ..).symm
      _ ≤ A * Bad.card := Nat.mul_le_mul_right _ hA
      _ ≤ A * ∑ u ∈ I, (cut u).card := Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
      _ = ∑ u ∈ I, A * (cut u).card := mul_sum ..
      _ ≤ ∑ _u ∈ I, K^n * (Fintype.card V * d^n) := sum_le_sum loss
      _ = I.card * (K^n * (Fintype.card V * d^n)) := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ (n+1)^2 * (K^n * (Fintype.card V * d^n)) := Nat.mul_le_mul_right _ sizeI
      _ = Q * (Fintype.card V * d^n) := (mul_assoc ..).symm
  have total_mass : Fintype.card V * d^n ≤ 2^n * P.card := calc
    _ ≤ Fintype.card V * (2*(d-n))^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^n * (Fintype.card V * (d-n)^n) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (card_paths_lower hG)
  have parts : Bad.card + Good.card = P.card := card_sdiff_add_card_eq_card (by
    intro p hp
    simp only [Good, mem_filter] at hp
    exact hp.1)
  rw [← parts, mul_add] at total_mass
  rw [pow_succ, mul_comm (2^n) 2, mul_assoc] at bad_mass ⊢
  omega

end Erdos571.Routing
