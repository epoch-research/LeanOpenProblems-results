import Submission.Targets

/-! Greedy signing of the row incidence vectors. We only need a weighted L¹ error:
quadratic potential gives that error for a linear row cost and polynomial type cost. -/
namespace EG.IncTools
open Finset
variable {W A : Type*} [DecidableEq W] [DecidableEq A]

/-- Number of lists in `T` requesting key `i`. -/
def occ (T : Finset W) (L : W → Finset A) (i : A) : ℕ := (T.filter (fun w => i ∈ L w)).card

omit [DecidableEq W] in
@[simp] theorem occ_empty (L : W → Finset A) (i : A) : occ ∅ L i = 0 := by simp [occ]

theorem occ_insert {w : W} {T : Finset W} (hw : w ∉ T) (L : W → Finset A) (i : A) :
    occ (insert w T) L i = occ T L i + (if i ∈ L w then 1 else 0) := by
  by_cases h : i ∈ L w <;> simp [occ,filter_insert,hw,h]

/-- Signing one row either way gives an average increase of the squared norm equal to
that row's number of keys. -/
private theorem square_balance (S : Finset W) (Q : Finset A) (L : W → Finset A) (K : ℕ)
    (hb : ∀ w ∈ S, (L w).card ≤ K) :
    ∃ U ⊆ S, ∑ i ∈ Q, ((occ (S \ U) L i : ℤ) - occ U L i)^2 ≤ (K : ℤ)*S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,by simp⟩
  | @insert w S hw ih =>
    obtain ⟨U,hU,hbnd⟩ := ih (fun w hw' => hb w (mem_insert_of_mem hw'))
    have hwU : w ∉ U := fun h => hw (hU h)
    let a := fun i => (occ (S \ U) L i : ℤ) - occ U L i
    let b := fun i => if i ∈ L w then (1 : ℤ) else 0
    have hbsq : ∑ i ∈ Q, (b i)^2 ≤ K := by
      have he : ∑ i ∈ Q, (b i)^2 = ((Q.filter (· ∈ L w)).card : ℤ) := by
        simp [b,Finset.card_filter,apply_ite (fun (x : ℤ) => x^2)]
      rw [he]; exact_mod_cast (card_le_card (show Q.filter (· ∈ L w) ⊆ L w from fun _ h => (mem_filter.mp h).2)).trans (hb _ (mem_insert_self ..))
    have havg : (∑ i ∈ Q, (a i + b i)^2) + (∑ i ∈ Q, (a i - b i)^2) =
        2*(∑ i ∈ Q, (a i)^2) + 2*(∑ i ∈ Q, (b i)^2) := by
      simp only [mul_sum,← sum_add_distrib]; apply sum_congr rfl; intros; ring
    have hle : (∑ i ∈ Q, (a i+b i)^2) ≤ (K:ℤ)*(S.card+1) ∨
        (∑ i ∈ Q, (a i-b i)^2) ≤ (K:ℤ)*(S.card+1) := by
      change ∑ i ∈ Q, (a i)^2 ≤ _ at hbnd
      rw [mul_add,mul_one]; omega
    rcases hle with h | h
    · have heq : insert w S \ U = insert w (S \ U) := by ext; simp; grind
      refine ⟨U,hU.trans (subset_insert ..),?_⟩
      rw [heq,card_insert_of_notMem hw,Nat.cast_add,Nat.cast_one]
      convert h using 1
      apply sum_congr rfl; intro i _
      rw [occ_insert (by simp [hw])]; by_cases hi : i ∈ L w <;> simp [a,b,hi]; ring
    · have heq : insert w S \ insert w U = S \ U := by ext; simp; grind
      refine ⟨insert w U,insert_subset_insert _ hU,?_⟩
      rw [heq,card_insert_of_notMem hw,Nat.cast_add,Nat.cast_one]
      convert h using 1
      apply sum_congr rfl; intro i _
      rw [occ_insert hwU]; by_cases hi : i ∈ L w <;> simp [a,b,hi]; ring

/-- The weight `K` absorbs the penalty for discarding a whole short list at a scarce key. -/
theorem choose_templates (S : Finset W) (Q : Finset A) (L : W → Finset A) (K : ℕ)
    (hK : 0 < K) (hb : ∀ w ∈ S, (L w).card ≤ K) :
    ∃ U ⊆ S, K*(∑ i ∈ Q, ((occ (S \ U) L i : ℤ) - occ U L i).natAbs) ≤ S.card + K^3*Q.card := by
  obtain ⟨U,hU,hbnd⟩ := square_balance S Q L K hb
  let a := fun i => (occ (S \ U) L i : ℤ) - occ U L i
  have hsq : ∑ i ∈ Q, (a i).natAbs^2 ≤ K*S.card := by
    exact_mod_cast (show ∑ i ∈ Q, ((a i).natAbs : ℤ)^2 ≤ (K : ℤ)*S.card by simpa [Int.natCast_natAbs,sq_abs,a] using hbnd)
  have hi (i : A) : K*(K*(a i).natAbs) ≤ (a i).natAbs^2 + K*K^3 := by
    let n := (a i).natAbs
    change K*(K*n) ≤ n^2+K*K^3
    by_cases hn : n ≤ K^2
    · have := Nat.mul_le_mul_left (K^2) hn; nlinarith
    · have := Nat.mul_le_mul_right n (le_of_not_ge hn); nlinarith
  refine ⟨U,hU,Nat.le_of_mul_le_mul_left ?_ hK⟩
  change K * (K*∑ i ∈ Q, (a i).natAbs) ≤ _
  calc
    _ = ∑ i ∈ Q, K*(K*(a i).natAbs) := by simp_rw [mul_sum]
    _ ≤ ∑ i ∈ Q, ((a i).natAbs^2+K*K^3) := sum_le_sum (fun i _ => hi i)
    _ ≤ K*(S.card+K^3*Q.card) := by rw [sum_add_distrib]; simp; nlinarith

end EG.IncTools
