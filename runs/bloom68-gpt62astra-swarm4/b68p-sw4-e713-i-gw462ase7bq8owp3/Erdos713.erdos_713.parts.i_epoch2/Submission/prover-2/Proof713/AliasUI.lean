import Submission.Proof713.Seq713
import Submission.Proof713.AliasUICount

/-! # Second moment and uniform integrability for the ordinary alias gadget

All pairs in the tail are ordered and distinct, as in `Erdos713.Seq.tail`.
The hub estimate counts ordinary wedges in the *original graph*: the 87-neighbor
greedy proof in `AliasUICore` enforces global disjointness without passing to a cut.

* `tail_master` is a finite inequality at an arbitrary integer accuracy parameter.
* `sqdeg_bound` gives an absolute finite second-moment bound, including at `n = 0`.
* `uniform_integrability` gives cutoffs and orders uniform over all free graphs. -/

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Erdos713.AliasUI
open Alias Erdos713.Seq
variable {V : Type*} [Fintype V]

/-- Mass of ordered flags (the sum of the degrees). -/
def degreeMass (G : SimpleGraph V) : ℕ := ∑ x, (nbr G x).card

private lemma reverse_flags (G : SimpleGraph V) (f : V → V → ℕ) :
    (∑ x, ∑ y ∈ nbr G x, f x y) = ∑ y, ∑ x ∈ nbr G y, f x y := by
  apply sum_comm'; intro x y
  simp only [mem_univ, true_and, and_true, mem_nbr]; exact G.adj_comm x y

/-- Double count a wedge by its two ordered endpoints or by its hub. -/
private lemma wedges (G : SimpleGraph V) (R : V → V → Prop) [∀ x, DecidablePred (R x)] :
    (∑ x, ∑ y, if R x y then cd G x y else 0) =
      ∑ l, ∑ x ∈ nbr G l, ((nbr G l).filter (R x)).card := by
  classical
  have single (x y : V) : (if R x y then cd G x y else 0) =
      ∑ l ∈ nbr G x, if y ∈ nbr G l ∧ R x y then 1 else 0 := by
    by_cases h : R x y
    · simp only [h, if_true, and_true, sum_boole, Nat.cast_id, cd]
      apply congrArg card; ext l
      simp only [mem_common, mem_filter, mem_nbr]; rw [G.adj_comm (v := y)]
    · simp [h]
  simp_rw [single]
  calc
    _ = ∑ x, ∑ l ∈ nbr G x, ∑ y : V, if y ∈ nbr G l ∧ R x y then 1 else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ l, ∑ x ∈ nbr G l, ∑ y : V, if y ∈ nbr G l ∧ R x y then 1 else 0 := reverse_flags G _
    _ = _ := by
      apply sum_congr rfl; intro l _; apply sum_congr rfl; intro x _
      rw [sum_boole, Nat.cast_id]; congr 1; ext y; simp

/-- The finite master inequality; `q` is a freely chosen reciprocal error scale. -/
theorem tail_master (G : SimpleGraph V) (hf : H.Free G) (q : ℕ) (hq : 0 < q) :
    q * tail G (cutoff q) ≤ 3 * sqdeg G + (14*q^2) * degreeMass G := by
  classical
  have rev : (∑ l : V, ∑ a ∈ nbr G l, (nbr G a).card) = sqdeg G := by
    rw [reverse_flags]; simp [sqdeg, sq]
  calc
    q * tail G (cutoff q) = ∑ l : V, q * ∑ x ∈ nbr G l,
        ((nbr G l).filter fun y => x ≠ y ∧ cutoff q < cd G x y).card := by
      unfold tail; rw [wedges G (fun x y => x ≠ y ∧ cutoff q < cd G x y), mul_sum]
    _ ≤ ∑ l : V, (2*(nbr G l).card^2 + (14*q^2)*(nbr G l).card + ∑ a ∈ nbr G l, (nbr G a).card) :=
      sum_le_sum fun l _ => hub_bound G hf _ q hq
    _ = _ := by simp only [sum_add_distrib, ←mul_sum, rev, sqdeg, degreeMass]; ring

private lemma sqdeg_split (G : SimpleGraph V) (K : ℕ) :
    sqdeg G ≤ tail G K + degreeMass G + K * (Fintype.card V)^2 := by
  classical
  have total : (∑ x : V, ∑ y : V, cd G x y) = sqdeg G := by
    simpa [sqdeg, sq] using wedges G (fun _ _ => True)
  have p (x y : V) : cd G x y ≤
      (if x ≠ y ∧ K < cd G x y then cd G x y else 0) +
      (if y = x then (nbr G x).card else 0) + K := by
    by_cases he : y = x
    · subst y; simp [cd, common]
    · by_cases hk : K < cd G x y <;> simp [he, Ne.symm he, hk]
      omega
  calc sqdeg G = ∑ x : V, ∑ y : V, cd G x y := total.symm
       _ ≤ _ := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => p x y
       _ = _ := by simp [sum_add_distrib, tail, degreeMass, sq]; ring

private lemma mass_le_sq (G : SimpleGraph V) : degreeMass G ≤ (Fintype.card V)^2 := by
  simpa only [degreeMass, card_univ, smul_eq_mul, sq] using
    sum_le_card_nsmul univ (fun x => (nbr G x).card) _ (fun x _ => card_le_univ _)

/-- A single numerical constant, independent of the order and the graph. -/
def momentConstant : ℕ := 4 * cutoff 4 + 228

/-- Second moment bound for all finite vertex types. -/
theorem sqdeg_le (G : SimpleGraph V) (hf : H.Free G) :
    sqdeg G ≤ momentConstant * (Fintype.card V)^2 := by
  have hs := sqdeg_split G (cutoff 4)
  have ht := tail_master G hf 4 (by decide)
  have hm := mass_le_sq G
  unfold momentConstant; rw [add_mul, mul_assoc]; omega

/-- In particular the finite second moment has an absolute uniform constant on `Fin n`. -/
theorem sqdeg_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hf : H.Free G) :
    sqdeg G ≤ momentConstant * n^2 := by simpa using sqdeg_le G hf

private lemma scaled_mass (G : SimpleGraph V) (u : ℕ) :
    u * degreeMass G ≤ sqdeg G + u^2 * Fintype.card V := by
  have p (x : V) : u * (nbr G x).card ≤ (nbr G x).card^2 + u^2 := by
    by_cases h : (nbr G x).card ≤ u
    · nlinarith only [Nat.mul_le_mul_left u h, Nat.zero_le ((nbr G x).card^2)]
    · nlinarith only [Nat.mul_le_mul_right (nbr G x).card (le_of_not_ge h), Nat.zero_le (u^2)]
  calc _ = ∑ x, u * (nbr G x).card := mul_sum ..
       _ ≤ _ := sum_le_sum (s := univ) fun x _ => p x
       _ = _ := by simp [sqdeg, sum_add_distrib, mul_comm]

/-- A convenient entirely integral tail estimate, for all sufficiently large orders. -/
theorem tail_bound {q n : ℕ} (hq : 0 < q) (hn : (14*q^2)^2 ≤ n)
    (G : SimpleGraph (Fin n)) (hf : H.Free G) :
    q * tail G (cutoff q) ≤ (4*momentConstant + 1)*n^2 := by
  have ht := tail_master G hf q hq
  have hm := scaled_mass G (14*q^2)
  rw [Fintype.card_fin] at hm
  have hn' : (14*q^2)^2*n ≤ n^2 := (Nat.mul_le_mul_right n hn).trans_eq (sq n).symm
  have hs := sqdeg_bound G hf
  rw [add_mul, mul_assoc, one_mul]; omega

/-- Uniform integrability of the ordered off-diagonal codegree first moments. -/
theorem uniform_integrability (ε : ℝ) (hε : 0 < ε) :
    ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), H.Free G →
      (tail G K : ℝ) ≤ ε * (n : ℝ)^2 := by
  let C := 4*momentConstant + 1
  obtain ⟨q,hq⟩ := exists_nat_gt ((C : ℝ) / ε)
  have hqr : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  have hC := ((div_lt_iff₀ hε).mp hq).le
  refine ⟨cutoff q,(14*q^2)^2,fun n hn G hf => ?_⟩
  have hm : (q : ℝ) * (tail G (cutoff q) : ℝ) ≤ (C : ℝ) * (n : ℝ)^2 := by
    exact_mod_cast tail_bound (q := q) (by exact_mod_cast hqr) hn G hf
  apply le_of_mul_le_mul_left (a := (q : ℝ)) _ hqr
  calc _ ≤ (C : ℝ) * (n : ℝ)^2 := hm
       _ ≤ ((q : ℝ)*ε) * (n : ℝ)^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
       _ = _ := by ring

end Erdos713.AliasUI
