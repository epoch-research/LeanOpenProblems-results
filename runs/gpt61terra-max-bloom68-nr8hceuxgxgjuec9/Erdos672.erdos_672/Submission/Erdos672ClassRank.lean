import Submission.Erdos672RankZeroSum
import Submission.Erdos672CubicApplications
import Submission.ConcordantDescent
import Mathlib

/-!
# Valuation-class rank and progression-free colorings

For a hypothetical primitive perfect-power AP, equality of the small-prime
valuation vectors gives an actual rational power ratio.  Consequently each
class is 3-AP-free for cubes, 4-AP-free for squares, and 3-AP-free for an
exponent satisfying the explicitly supplied no-three-powers hypothesis.
The finite rank inequalities do not prove a universal nonexistence theorem.
In particular, three squares in AP are possible; only four are ruled out.
No admitted theorem from `Spec.lean` is used.
-/

set_option maxHeartbeats 0
open scoped BigOperators
open Finset
namespace Erdos672Classes

/-- Equality of all valuation residues gives an actual rational power ratio. -/
theorem rational_ratio_power_of_equal_valuations {p A B : ℕ}
    (hp : 0 < p) (hA : A ≠ 0) (hB : B ≠ 0)
    (hclasses : ∀ r, r.Prime → (padicValNat r A : ZMod p) = padicValNat r B) :
    ∃ x : ℚ, (A : ℚ) = (B : ℚ) * x^p := by
  have hBpow : B^(p-1) ≠ 0 := pow_ne_zero _ hB
  have hAB : A*B^(p-1) ≠ 0 := mul_ne_zero hA hBpow
  obtain ⟨z,hz⟩ := Erdos672ZeroSum.power_of_valuation_congruences (l := p) hAB (by
    intro r hr
    letI : Fact r.Prime := ⟨hr⟩
    rw [padicValNat.mul hA hBpow, padicValNat.pow, Nat.cast_add, Nat.cast_mul,
      hclasses r hr]
    have hc : ((p-1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      simp
    rw [hc]
    ring)
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hzq : (A : ℚ) * (B : ℚ)^(p-1) = (z : ℚ)^p := by exact_mod_cast hz
  have hpow : (B : ℚ)^p = (B : ℚ)^(p-1) * (B : ℚ) := by
    rw [← pow_succ]
    congr 1
    omega
  refine ⟨(z : ℚ)/(B : ℚ), ?_⟩
  rw [div_pow, hpow]
  field_simp
  nlinarith [hzq]

/-- In a primitive full-product power, equality of the small-prime vectors
makes the ratio of two terms an actual rational pth power. -/
theorem ap_equal_small_class_implies_ratio_power
    {p k n d q i j : ℕ} (hp : p.Prime) (hn : 0 < n) (hk : 0 < k)
    (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = q^p)
    (hi : i < k) (hj : j < k)
    (hclass : ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+i*d) : ZMod p) = padicValNat r (n+j*d)) :
    ∃ x : ℚ, ((n+i*d : ℕ) : ℚ) = ((n+j*d : ℕ) : ℚ) * x^p := by
  apply rational_ratio_power_of_equal_valuations hp.pos (by omega) (by omega)
  intro r hr
  by_cases hrk : r < k
  · exact hclass r (Nat.mem_primesBelow.mpr ⟨hrk,hr⟩)
  · have hv1 := Erdos672PrimeRows.large_prime_row_eq_zero_of_power hn hk hcop hr
      (by omega) hprod i hi
    have hv2 := Erdos672PrimeRows.large_prime_row_eq_zero_of_power hn hk hcop hr
      (by omega) hprod j hj
    exact hv1.trans hv2.symm


/-- The standard no-three-positive-rational-powers property, kept as an
explicit hypothesis for exponents other than 3. -/
def NoThreeRationalPowers (p : ℕ) : Prop :=
  ∀ a b c : ℚ, 0 < a^p → a^p < b^p → a^p+c^p=2*b^p → False

/-- Conditional three-AP obstruction for a general prime exponent; for odd
p this can be discharged by Darmon--Merel, and p=3 is unconditional below. -/
theorem class_no_three_of_no_three {p k n d q a h : ℕ}
    (hp : p.Prime) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = q^p)
    (hno : NoThreeRationalPowers p) (hh : 0 < h) (ha : a+2*h < k)
    (h1 : ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+(a+h)*d) : ZMod p) = padicValNat r (n+a*d))
    (h2 : ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+(a+2*h)*d) : ZMod p) = padicValNat r (n+a*d)) : False := by
  have hk : 0 < k := by omega
  obtain ⟨x1,hx1⟩ := ap_equal_small_class_implies_ratio_power hp hn hk hcop
    hprod (i:=a+h) (j:=a) (by omega) (by omega) h1
  obtain ⟨x2,hx2⟩ := ap_equal_small_class_implies_ratio_power hp hn hk hcop
    hprod (i:=a+2*h) (j:=a) (by omega) (by omega) h2
  let G0 : ℚ := (n+a*d : ℕ)
  let G1 : ℚ := (n+(a+h)*d : ℕ)
  let G2 : ℚ := (n+(a+2*h)*d : ℕ)
  have hG0 : 0 < G0 := by dsimp [G0]; exact_mod_cast (show 0 < n+a*d by omega)
  have hstep : G0 < G1 := by
    dsimp [G0,G1]
    exact_mod_cast (show n+a*d < n+(a+h)*d by nlinarith [Nat.mul_pos hh hd])
  have hap : G0+G2=2*G1 := by dsimp [G0,G1,G2]; push_cast; ring
  change G1=G0*x1^p at hx1
  change G2=G0*x2^p at hx2
  have hsq : G0*((1:ℚ)^p+x2^p)=G0*(2*x1^p) := by
    simp only [one_pow]
    calc
      G0*(1+x2^p) = G0+G2 := by rw [hx2]; ring
      _ = 2*G1 := hap
      _ = G0*(2*x1^p) := by rw [hx1]; ring
  have heq : (1:ℚ)^p+x2^p=2*x1^p := mul_left_cancel₀ hG0.ne' hsq
  have hlt : (1:ℚ)^p < x1^p := by
    have hm : G0*(1:ℚ)^p < G0*x1^p := by simpa [hx1] using hstep
    exact lt_of_mul_lt_mul_left hm hG0.le
  exact hno 1 x1 x2 (by simp) hlt heq

/-- The unconditional rational-cubes descent supplies the no-three property. -/
theorem noThreeRationalCubes : NoThreeRationalPowers 3 := by
  intro a b c ha hab heq
  exact Erdos672CubicApplications.no_nonconstant_positive_cubes a b c
    (lt_trans ha hab) (ne_of_lt hab) heq

/-- In a hypothetical primitive cube-product AP, a common valuation class
cannot occupy the indices of a nonconstant three-term AP. -/
theorem cubic_class_no_three {k n d q a h : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = q^3)
    (hh : 0 < h) (ha : a+2*h < k)
    (h1 : ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+(a+h)*d) : ZMod 3) = padicValNat r (n+a*d))
    (h2 : ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+(a+2*h)*d) : ZMod 3) = padicValNat r (n+a*d)) : False := by
  exact class_no_three_of_no_three Nat.prime_three hn hd hcop hprod
    noThreeRationalCubes hh ha h1 h2

/-- A square-product witness cannot have one valuation class at four
indices in a nonconstant progression.  Three squares are NOT forbidden. -/
theorem square_class_no_four {k n d q a h : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = q^2)
    (hh : 0 < h) (ha : a+3*h < k)
    (h1 : ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+(a+h)*d) : ZMod 2) = padicValNat r (n+a*d))
    (h2 : ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+(a+2*h)*d) : ZMod 2) = padicValNat r (n+a*d))
    (h3 : ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+(a+3*h)*d) : ZMod 2) = padicValNat r (n+a*d)) : False := by
  have hk : 0 < k := by omega
  obtain ⟨x1,hx1⟩ := ap_equal_small_class_implies_ratio_power Nat.prime_two hn hk hcop
    hprod (i:=a+h) (j:=a) (by omega) (by omega) h1
  obtain ⟨x2,hx2⟩ := ap_equal_small_class_implies_ratio_power Nat.prime_two hn hk hcop
    hprod (i:=a+2*h) (j:=a) (by omega) (by omega) h2
  obtain ⟨x3,hx3⟩ := ap_equal_small_class_implies_ratio_power Nat.prime_two hn hk hcop
    hprod (i:=a+3*h) (j:=a) (by omega) (by omega) h3
  let G0 : ℚ := (n+a*d : ℕ)
  let G1 : ℚ := (n+(a+h)*d : ℕ)
  let G2 : ℚ := (n+(a+2*h)*d : ℕ)
  let G3 : ℚ := (n+(a+3*h)*d : ℕ)
  have hG0 : G0 ≠ 0 := by dsimp [G0]; exact_mod_cast (show n+a*d ≠ 0 by omega)
  have hstep : G0 < G1 := by
    dsimp [G0,G1]
    exact_mod_cast (show n+a*d < n+(a+h)*d by nlinarith [Nat.mul_pos hh hd])
  have hap1 : G0+G2=2*G1 := by dsimp [G0,G1,G2]; push_cast; ring
  have hap2 : G1+G3=2*G2 := by dsimp [G1,G2,G3]; push_cast; ring
  change G1=G0*x1^2 at hx1
  change G2=G0*x2^2 at hx2
  change G3=G0*x3^2 at hx3
  have hsq1 : G0*((1:ℚ)^2+x2^2)=G0*(2*x1^2) := by nlinarith [hap1,hx1,hx2]
  have hsq2 : G0*(x1^2+x3^2)=G0*(2*x2^2) := by nlinarith [hap2,hx1,hx2,hx3]
  have heq1 := mul_left_cancel₀ hG0 hsq1
  have heq2 := mul_left_cancel₀ hG0 hsq2
  have hf : (1:ℚ)^2=x1^2 := ConcordantDescent.fermat_four_squares_rat 1 x1 x2 x3 heq1 heq2
  have hG1eq : G1=G0 := by rw [hx1, ←hf]; ring
  linarith

/-- `apFreeMax k m` is the largest subset of `0,...,k-1` containing no
nonconstant m-term index progression. -/
noncomputable def apFreeMax (k m : ℕ) : ℕ := by
  classical
  exact ((Finset.range k).powerset.filter (fun s =>
    ∀ a h, 0 < h → ¬ (∀ j < m, a+j*h ∈ s))).sup Finset.card

/-- Any index-AP-free subset is at most the defined extremal quantity. -/
theorem card_le_apFreeMax {k m : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.range k)
    (hfree : ∀ a h, 0 < h → ¬ (∀ j < m, a+j*h ∈ s)) :
    s.card ≤ apFreeMax k m := by
  classical
  unfold apFreeMax
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hfree⟩


/-- If the ambient interval contains an m-term progression, its maximum
m-AP-free subset is strictly smaller than the interval. -/
theorem apFreeMax_lt_length {k m : ℕ} (hm : 2 ≤ m) (hkm : m ≤ k) :
    apFreeMax k m < k := by
  classical
  have hk : 0 < k := by omega
  unfold apFreeMax
  apply (Finset.sup_lt_iff (by simpa using hk)).mpr
  intro s hs
  obtain ⟨hsrange,hfree⟩ := Finset.mem_filter.mp hs
  have hsub := Finset.mem_powerset.mp hsrange
  have hne : s ≠ Finset.range k := by
    intro heq
    have hall : ∀ j < m, 0+j*1 ∈ s := by
      intro j hj
      rw [heq]
      simp only [zero_add, mul_one, Finset.mem_range]
      omega
    exact hfree 0 1 (by omega) hall
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
  simpa using hlt

/-- If every valuation class has at most M indices, the number of indices is
at most M times the size of the actual column span. -/
theorem cardinal_bound_of_fibers {ι τ : Type*} [DecidableEq ι] [Fintype τ]
    (p : ℕ) [Fact p.Prime] (s : Finset ι) (v : ι → τ → ZMod p) (M : ℕ)
    (hM : ∀ x : τ → ZMod p, (s.filter (fun i => v i = x)).card ≤ M) :
    s.card ≤ p ^ Erdos672RankZeroSum.valueRank p s v * M := by
  classical
  let V := Submodule.span (ZMod p) (v '' (s : Set ι))
  letI : Fintype V := Fintype.ofFinite V
  let pieces : V → Finset ι := fun x => s.filter (fun i => v i = x.val)
  have hUnion : (Finset.univ : Finset V).biUnion pieces = s := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, pieces, Finset.mem_filter]
    constructor
    · rintro ⟨x,hi,h⟩
      exact hi
    · intro hi
      refine ⟨⟨v i, ?_⟩, hi, rfl⟩
      exact Submodule.subset_span ⟨i,hi,rfl⟩
  have hcard : s.card ≤ Fintype.card V * M := by
    rw [←hUnion]
    simpa using Finset.card_biUnion_le_card_mul (Finset.univ : Finset V) pieces M (by
      intro x hx
      exact hM x.val)
  have hV : Fintype.card V = p ^ Erdos672RankZeroSum.valueRank p s v := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := V)]
    simp [Erdos672RankZeroSum.valueRank, V]
  rwa [hV] at hcard


/-- Conditional on no nonconstant three-term AP of positive pth powers, a
hypothetical witness has rank large enough to color the index interval by
3-AP-free classes.  Darmon--Merel supplies the condition for odd p. -/
theorem hypothetical_rank_lower_of_no_three {p k n d q : ℕ} [Fact p.Prime]
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = q^p)
    (hno : NoThreeRationalPowers p) :
    k ≤ p ^ Erdos672RankZeroSum.apValueRank k n d p * apFreeMax k 3 := by
  classical
  let v : ℕ → Nat.primesBelow k → ZMod p :=
    fun i r => (padicValNat r.val (n+i*d) : ZMod p)
  have hM : ∀ x : Nat.primesBelow k → ZMod p,
      ((Finset.range k).filter (fun i => v i = x)).card ≤ apFreeMax k 3 := by
    intro x
    let S := (Finset.range k).filter (fun i => v i = x)
    apply card_le_apFreeMax S (Finset.filter_subset _ _)
    intro a h hh hall
    have h0 : a ∈ S := by simpa using hall 0 (by omega)
    have h1 : a+h ∈ S := by simpa using hall 1 (by omega)
    have h2 : a+2*h ∈ S := by simpa using hall 2 (by omega)
    have hclass1 : v (a+h) = v a :=
      (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h0).2.symm
    have hclass2 : v (a+2*h) = v a :=
      (Finset.mem_filter.mp h2).2.trans (Finset.mem_filter.mp h0).2.symm
    have hi2 : a+2*h < k := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
    have hr1 : ∀ r ∈ Nat.primesBelow k,
        (padicValNat r (n+(a+h)*d) : ZMod p) = padicValNat r (n+a*d) := by
      intro r hr
      simpa [v] using congrFun hclass1 ⟨r,hr⟩
    have hr2 : ∀ r ∈ Nat.primesBelow k,
        (padicValNat r (n+(a+2*h)*d) : ZMod p) = padicValNat r (n+a*d) := by
      intro r hr
      simpa [v] using congrFun hclass2 ⟨r,hr⟩
    exact class_no_three_of_no_three (Fact.out : p.Prime) hn hd hcop hprod hno hh hi2 hr1 hr2
  have hb := cardinal_bound_of_fibers p (Finset.range k) v (apFreeMax k 3) hM
  simpa [Erdos672RankZeroSum.apValueRank,v] using hb

/-- A hypothetical cubic witness has rank large enough to color its index
interval by 3-AP-free classes.  The elementary extremal quantity is defined
above; applying Roth's theorem to it is an external asymptotic corollary. -/
theorem hypothetical_cubic_rank_lower {k n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = q^3) :
    k ≤ 3 ^ Erdos672RankZeroSum.apValueRank k n d 3 * apFreeMax k 3 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact hypothetical_rank_lower_of_no_three hn hd hcop hprod noThreeRationalCubes

/-- Any hypothetical square witness must color its indices by 4-AP-free
classes.  This uses Fermat's four-squares theorem, not a false three-squares
claim. -/
theorem hypothetical_square_rank_lower {k n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = q^2) :
    k ≤ 2 ^ Erdos672RankZeroSum.apValueRank k n d 2 * apFreeMax k 4 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let v : ℕ → Nat.primesBelow k → ZMod 2 :=
    fun i r => (padicValNat r.val (n+i*d) : ZMod 2)
  have hM : ∀ x : Nat.primesBelow k → ZMod 2,
      ((Finset.range k).filter (fun i => v i = x)).card ≤ apFreeMax k 4 := by
    intro x
    let S := (Finset.range k).filter (fun i => v i = x)
    apply card_le_apFreeMax S (Finset.filter_subset _ _)
    intro a h hh hall
    have h0 : a ∈ S := by simpa using hall 0 (by omega)
    have h1 : a+h ∈ S := by simpa using hall 1 (by omega)
    have h2 : a+2*h ∈ S := by simpa using hall 2 (by omega)
    have h3 : a+3*h ∈ S := by simpa using hall 3 (by omega)
    have hclass1 : v (a+h) = v a :=
      (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h0).2.symm
    have hclass2 : v (a+2*h) = v a :=
      (Finset.mem_filter.mp h2).2.trans (Finset.mem_filter.mp h0).2.symm
    have hclass3 : v (a+3*h) = v a :=
      (Finset.mem_filter.mp h3).2.trans (Finset.mem_filter.mp h0).2.symm
    have hi3 : a+3*h < k := Finset.mem_range.mp (Finset.mem_filter.mp h3).1
    have hr1 : ∀ r ∈ Nat.primesBelow k,
        (padicValNat r (n+(a+h)*d) : ZMod 2) = padicValNat r (n+a*d) := by
      intro r hr
      simpa [v] using congrFun hclass1 ⟨r,hr⟩
    have hr2 : ∀ r ∈ Nat.primesBelow k,
        (padicValNat r (n+(a+2*h)*d) : ZMod 2) = padicValNat r (n+a*d) := by
      intro r hr
      simpa [v] using congrFun hclass2 ⟨r,hr⟩
    have hr3 : ∀ r ∈ Nat.primesBelow k,
        (padicValNat r (n+(a+3*h)*d) : ZMod 2) = padicValNat r (n+a*d) := by
      intro r hr
      simpa [v] using congrFun hclass3 ⟨r,hr⟩
    exact square_class_no_four hn hd hcop hprod hh hi3 hr1 hr2 hr3
  have hb := cardinal_bound_of_fibers 2 (Finset.range k) v (apFreeMax k 4) hM
  simpa [Erdos672RankZeroSum.apValueRank,v] using hb


/-- Under the no-three-powers input, a witness with at least three terms
has nonzero small-prime valuation rank. -/
theorem hypothetical_rank_positive_of_no_three {p k n d q : ℕ} [Fact p.Prime]
    (hk : 3 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = q^p)
    (hno : NoThreeRationalPowers p) :
    0 < Erdos672RankZeroSum.apValueRank k n d p := by
  have hb := hypothetical_rank_lower_of_no_three hn hd hcop hprod hno
  have hm := apFreeMax_lt_length (m:=3) (by omega) hk
  by_contra! hzero
  have heq : Erdos672RankZeroSum.apValueRank k n d p = 0 := by omega
  simp [heq] at hb
  omega

/-- In particular a hypothetical cube witness with at least three terms has
nonzero small-prime valuation rank. -/
theorem hypothetical_cubic_rank_positive {k n d q : ℕ}
    (hk : 3 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = q^3) :
    0 < Erdos672RankZeroSum.apValueRank k n d 3 := by
  have hb := hypothetical_cubic_rank_lower hn hd hcop hprod
  have hm := apFreeMax_lt_length (m:=3) (by omega) hk
  by_contra! hzero
  have heq : Erdos672RankZeroSum.apValueRank k n d 3 = 0 := by omega
  simp [heq] at hb
  omega

/-- A hypothetical square witness with at least four terms also has nonzero
small-prime valuation rank. -/
theorem hypothetical_square_rank_positive {k n d q : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = q^2) :
    0 < Erdos672RankZeroSum.apValueRank k n d 2 := by
  have hb := hypothetical_square_rank_lower hn hd hcop hprod
  have hm := apFreeMax_lt_length (m:=4) (by omega) hk
  by_contra! hzero
  have heq : Erdos672RankZeroSum.apValueRank k n d 2 = 0 := by omega
  simp [heq] at hb
  omega

#print axioms rational_ratio_power_of_equal_valuations
#print axioms ap_equal_small_class_implies_ratio_power
#print axioms class_no_three_of_no_three
#print axioms noThreeRationalCubes
#print axioms cubic_class_no_three
#print axioms square_class_no_four
#print axioms card_le_apFreeMax
#print axioms apFreeMax_lt_length
#print axioms cardinal_bound_of_fibers
#print axioms hypothetical_rank_lower_of_no_three
#print axioms hypothetical_cubic_rank_lower
#print axioms hypothetical_square_rank_lower
#print axioms hypothetical_rank_positive_of_no_three
#print axioms hypothetical_cubic_rank_positive
#print axioms hypothetical_square_rank_positive
end Erdos672Classes
