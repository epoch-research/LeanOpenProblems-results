import Submission.Erdos672ClassRank
import Submission.Erdos672ZeroSum

/-!
# Nine indices force cubic valuation rank at least two

A finite kernel-checked ternary coloring lemma says that every 9-term
sequence in `ZMod 3` has a 3-term index AP whose three values sum to zero.
A zero sum among the small-prime columns of a hypothetical full cube-product
AP would make those three terms a cube product, contradicting the independent
three-term cubic descent.  This is a necessary rank bound, not a global proof.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
namespace Erdos672CubicRankNine

/-- The 16 possible three-term index APs inside 0,...,8. -/
def zeroAP9 (a b c d e f g h i : ZMod 3) : Prop :=
  (a + b + c = 0) ∨
  (b + c + d = 0) ∨
  (c + d + e = 0) ∨
  (d + e + f = 0) ∨
  (e + f + g = 0) ∨
  (f + g + h = 0) ∨
  (g + h + i = 0) ∨
  (a + c + e = 0) ∨
  (b + d + f = 0) ∨
  (c + e + g = 0) ∨
  (d + f + h = 0) ∨
  (e + g + i = 0) ∨
  (a + d + g = 0) ∨
  (b + e + h = 0) ∨
  (c + f + i = 0) ∨
  (a + e + i = 0)

/-- Exact finite calculation, proved by kernel reduction, not `native_decide`. -/
theorem zeroAP9_exhaustive : ∀ a b c d e f g h i : ZMod 3,
    zeroAP9 a b c d e f g h i := by
  unfold zeroAP9
  decide

/-- Every ternary coloring of nine positions has a zero-sum 3-term AP. -/
theorem ternary_zero_sum_AP9 (v : Fin 9 → ZMod 3) :
    ∃ (a h : ℕ) (ha : a+2*h < 9), 0 < h ∧
      v ⟨a,by omega⟩ + v ⟨a+h,by omega⟩ + v ⟨a+2*h,ha⟩ = 0 := by
  have hc := zeroAP9_exhaustive (v 0) (v 1) (v 2) (v 3) (v 4)
    (v 5) (v 6) (v 7) (v 8)
  unfold zeroAP9 at hc
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · exact ⟨0,1,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨1,1,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨2,1,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨3,1,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨4,1,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨5,1,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨6,1,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨0,2,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨1,2,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨2,2,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨3,2,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨4,2,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨0,3,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨1,3,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨2,3,by norm_num,by norm_num,by simpa using hc⟩
  · exact ⟨0,4,by norm_num,by norm_num,by simpa using hc⟩

/-- Sharpness for this finite lemma: these eight values contain no
zero-sum three-term index progression. -/
theorem eight_colorings_can_avoid_zero_sum :
    ∃ v : Fin 8 → ZMod 3, ∀ (a h : ℕ) (ha : a+2*h < 8), 0 < h →
      v ⟨a,by omega⟩ + v ⟨a+h,by omega⟩ + v ⟨a+2*h,ha⟩ ≠ 0 := by
  refine ⟨![0,0,2,2,0,0,2,2], ?_⟩
  intro a h ha hh
  have hab : a ≤ 7 := by omega
  have hhb : h ≤ 3 := by omega
  interval_cases a <;> interval_cases h <;> norm_num at * <;> (first | omega | decide)

/-- Every three-term index progression has a nonzero small-prime valuation
sum in a hypothetical primitive cubic product. -/
theorem three_index_AP_small_rows_nonzero {k n d q a h : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hh : 0 < h) (ha : a+2*h < k)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d))=q^3) :
    ¬ (∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+a*d) : ZMod 3) +
      (padicValNat r (n+(a+h)*d) : ZMod 3) +
      (padicValNat r (n+(a+2*h)*d) : ZMod 3) = 0) := by
  intro hsum
  let I : Finset ℕ := (Finset.range 3).image (fun j => a+j*h)
  have hinj : Function.Injective (fun j : ℕ => a+j*h) := by
    intro x y heq
    exact Nat.mul_right_cancel hh (Nat.add_left_cancel heq)
  have hsub : I ⊆ Finset.range k := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j,hj,rfl⟩
    have hj3 : j < 3 := Finset.mem_range.mp hj
    apply Finset.mem_range.mpr
    nlinarith
  have hrows : ∀ r ∈ Nat.primesBelow k,
      ∑ i ∈ I, (padicValNat r (n+i*d) : ZMod 3) = 0 := by
    intro r hr
    dsimp [I]
    rw [Finset.sum_image hinj.injOn]
    simpa [Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,
      add_comm, add_left_comm, add_assoc] using hsum r hr
  obtain ⟨z,hz⟩ := Erdos672ZeroSum.subproduct_power_of_small_row_sums
    hn (by omega : 0 < k) hcop hprod I hsub hrows
  have hfactor : (∏ i ∈ I, (n+i*d)) =
      (n+a*d)*((n+a*d)+h*d)*((n+a*d)+2*(h*d)) := by
    dsimp [I]
    rw [Finset.prod_image hinj.injOn]
    simp [Finset.prod_range_succ] <;> ring
  have hf := Erdos672CubicApplications.positive_three_term_nat_product_not_multiple_three
    (n+a*d) (h*d) z 3 (by positivity) (by positivity) (by decide)
  exact hf (hfactor.symm.trans hz)

/-- A hypothetical cubic product witness of length at least nine has
small-prime valuation rank at least two. -/
theorem hypothetical_cubic_rank_at_least_two {k n d q : ℕ}
    (hk : 9 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d))=q^3) :
    2 ≤ Erdos672RankZeroSum.apValueRank k n d 3 := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_contra! hrank
  let v : ℕ → Nat.primesBelow k → ZMod 3 :=
    fun i r => (padicValNat r.val (n+i*d) : ZMod 3)
  let V := Submodule.span (ZMod 3) (v '' (Finset.range k : Set ℕ))
  have hrank' : Module.finrank (ZMod 3) V ≤ 1 := by
    simpa [Erdos672RankZeroSum.apValueRank, Erdos672RankZeroSum.valueRank, V, v] using
      (show Erdos672RankZeroSum.apValueRank k n d 3 ≤ 1 by omega)
  have hdim : Module.finrank (ZMod 3) V ≤ Module.finrank (ZMod 3) (ZMod 3) := by
    simpa using hrank'
  obtain ⟨f,hf⟩ := (finrank_le_iff_exists_linearMap (R := ZMod 3)
    (M := V) (M' := ZMod 3)).mp hdim
  let lift (i : Fin 9) : V := ⟨v i.val, Submodule.subset_span
    ⟨i.val,Finset.mem_range.mpr (by have := i.isLt; omega),rfl⟩⟩
  obtain ⟨a,h,ha,hh,hsum⟩ := ternary_zero_sum_AP9 (fun i => f (lift i))
  let i0 : Fin 9 := ⟨a,by omega⟩
  let i1 : Fin 9 := ⟨a+h,by omega⟩
  let i2 : Fin 9 := ⟨a+2*h,ha⟩
  have hsumV : lift i0+lift i1+lift i2=0 := by
    apply hf
    simpa only [map_add, map_zero, i0, i1, i2] using hsum
  have hrows : ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+a*d) : ZMod 3) +
      (padicValNat r (n+(a+h)*d) : ZMod 3) +
      (padicValNat r (n+(a+2*h)*d) : ZMod 3) = 0 := by
    intro r hr
    have hh' := congrArg (fun x : V => (x : Nat.primesBelow k → ZMod 3) ⟨r,hr⟩) hsumV
    simpa [lift,v,i0,i1,i2,Submodule.coe_add] using hh'
  exact three_index_AP_small_rows_nonzero hn hd hcop hh (by omega) hprod hrows

#print axioms zeroAP9_exhaustive
#print axioms ternary_zero_sum_AP9
#print axioms eight_colorings_can_avoid_zero_sum
#print axioms three_index_AP_small_rows_nonzero
#print axioms hypothetical_cubic_rank_at_least_two

end Erdos672CubicRankNine
