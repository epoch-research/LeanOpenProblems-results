import Submission.R970.GraphAnnularF18515
import Submission.R970.GraphConsumer10

/-! # Large-conductor mean for the natural-index graph rows

`eventually_large_mean` applies the proved annular prime mean to the actual
`GraphBridge.markedIndices`, with a single cast of a sum over the supplied
prime population. The exponent and gain are chosen before its density.
-/

namespace Erdos970.LargeGraphRows10
open Annulus Finset Filter Real
open scoped GraphSlope
noncomputable section

/-- The physical conductor of the reduced rational at this terminal scale. -/
abbrev height (R : ℝ) (A : ℚ) : ℝ := (A.den : ℝ) + |(A.num : ℝ)| / R

/-- The full terminal population, with **both** real endpoints included. -/
def closedPrimes (R : ℝ) : Finset ℕ :=
  (⌊9 * R / 5⌋₊.primesLE).filter fun P => 11 * R / 10 ≤ (P : ℝ)

@[simp] theorem mem_closedPrimes {R : ℝ} {P : ℕ} :
    P ∈ closedPrimes R ↔ P.Prime ∧ 11 * R / 10 ≤ (P : ℝ) ∧ (P : ℝ) ≤ 9 * R / 5 := by
  simp only [closedPrimes, mem_filter, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨hu,hP⟩,hl⟩ => ⟨hP,hl,(Nat.le_floor_iff' hP.ne_zero).mp hu⟩,
    fun ⟨hP,hl,hu⟩ => ⟨⟨Nat.le_floor hu,hP⟩,hl⟩⟩

/-- p15's Bezout representative equals the natural `ZMod.val` representative
as an integer, not merely after reduction modulo the terminal. -/
theorem graphX_eq_x (a : ℤ) {b P : ℕ} (hP : P.Prime) (hbP : IsCoprime (b : ℤ) (P : ℤ)) :
    GraphSlope.graphX a b P = (GraphBridge.x a b P : ℤ) := by
  let : Fact P.Prime := ⟨hP⟩
  have hn := (Nat.prime_iff_prime_int.mp hP).irreducible.coprime_iff_not_dvd.mp hbP.symm
  let v := GraphSlope.graphX a b P
  have hv : 0 ≤ v ∧ v < P := GraphSlope.baseP_mem (by exact_mod_cast hP.pos)
  have hc : (v : ZMod P) = (a : ZMod P) * (b : ZMod P)⁻¹ := by
    simpa only [Int.cast_natCast, div_eq_mul_inv, v] using (GraphSlope.graphX_cast (a := a) hn)
  calc
    v = ((v : ZMod P).val : ℤ) := ((ZMod.val_intCast v).trans (Int.emod_eq_of_lt hv.1 hv.2)).symm
    _ = _ := congrArg (fun z : ZMod P => (z.val : ℤ)) hc

/-- Arbitrary natural bin labels, even at a tested prime dividing the graph
denominator. Coprimality is required at the *terminal* `P` only. -/
theorem hit_iff_modEq (a : ℤ) {b P p : ℕ} (hP : P.Prime) (hbP : IsCoprime (b : ℤ) (P : ℤ))
    (hp : p.Prime) (cLabel : ℕ → ℕ) (j : ℕ) :
    GraphAnnular.Hits (GraphAnnular.natLabels cLabel) (GraphAnnular.site a b P j) p ↔
      GraphBridge.site a b P j ≡ cLabel p [MOD p] := by
  have he : GraphAnnular.site a b P j = (GraphBridge.site a b P j : ℤ) := by
    simp only [GraphAnnular.site, GraphBridge.site, graphX_eq_x a hP hbP, Nat.cast_add, Nat.cast_mul]
  rw [he]
  exact GraphAnnular.hits_natLabels hp cLabel _

/-- The labels used by `GraphConsumer.AllPrimeMean` are the very same local
labels on p15's graph (lower digit `t`, lower modulus `T`). -/
theorem natLabels_localBin (T t : ℕ) (label : ℕ → ℕ) :
    GraphAnnular.natLabels (GraphBridge.localBin T t label) =
      GraphAnnular.localLabels t T (GraphAnnular.natLabels label) := by
  funext p
  simp only [GraphAnnular.natLabels, GraphAnnular.localLabels, GraphBridge.localBin,
    Int.cast_natCast, ZMod.natCast_zmod_val, div_eq_mul_inv]

/-- Even the canonical *index bin* of p15's true `primeWord` is the translated
natural bin. This identity needs no `p ∤ b` (and no `p ∤ P`). -/
theorem indexLabel_eq_localBin (a : ℤ) {b P p : ℕ} (hP : P.Prime) (hbP : IsCoprime (b : ℤ) (P : ℤ))
    (T : Finset ℕ) (hm : p ∈ T) (hp : p.Prime) (cLabel : ℕ → ℕ) :
    GraphAnnular.indexLabel T a b P (GraphAnnular.natLabels cLabel) p =
      GraphBridge.localBin P (GraphBridge.x a b P) cLabel p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [GraphAnnular.indexLabel, dif_pos ⟨hp,hm⟩]
  change (((cLabel p : ZMod p) - (GraphSlope.graphX a b P : ZMod p)) / P).val = _
  simp only [graphX_eq_x a hP hbP, Int.cast_natCast, div_eq_mul_inv, GraphBridge.localBin]

/-- Equality of the actual finite sets, counting each index once even if
several mark primes hit it. No change to the first or last index. -/
theorem markedIndices_eq (a : ℤ) {b P : ℕ} (hP : P.Prime) (hbP : IsCoprime (b : ℤ) (P : ℤ))
    (Q : ℝ) (cLabel : ℕ → ℕ) (F E : Finset ℕ) (hFE : ∀ p ∈ F ∪ E, p.Prime) :
    GraphAnnular.markedIndices (GraphAnnular.lengthQ Q) F E a b P (GraphAnnular.natLabels cLabel) =
      GraphBridge.markedIndices a b Q cLabel F E P := by
  ext j
  rw [GraphAnnular.mem_markedIndices, GraphBridge.markedIndices, mem_filter, mem_Icc]
  apply and_congr_right
  intro _
  have hh {p : ℕ} (h : p ∈ F ∪ E) := hit_iff_modEq a hP hbP (hFE p h) cLabel j
  constructor
  · rintro ⟨m,p,hp,h⟩
    exact ⟨fun q hq h' => m q hq ((hh (mem_union_left E hq)).mpr h'),
      p,hp,(hh (mem_union_right F hp)).mp h⟩
  · rintro ⟨m,p,hp,h⟩
    exact ⟨fun q hq h' => m q hq ((hh (mem_union_left E hq)).mp h'),
      p,hp,(hh (mem_union_right F hp)).mpr h⟩

/-- Sharper version at `N = ⌊Q⌋₊ - 2`. Every prime of `S` is kept, including
off columns. Height enforces the necessary terminal unit, so no denominator
exclusion is charged to the population. -/
theorem eventually_large_mean_floor : ∃ J : ℕ, ∃ c > (0 : ℝ), ∀ dens : ℝ, 0 < dens →
    ∀ᶠ R : ℝ in atTop, ∀ (Q : ℝ) (A : ℚ) (cLabel : ℕ → ℕ) (S : Finset ℕ),
    (log R)^2 ≤ ((⌊Q⌋₊ - 2 : ℕ) : ℝ) → ((⌊Q⌋₊ - 2 : ℕ) : ℝ)^(2*J+2) ≤ height R A →
    (height R A)^2 ≤ R → dens*R/log R ≤ (S.card : ℝ) →
    (∀ P ∈ S, P.Prime ∧ 11*R/10 ≤ (P : ℝ) ∧ (P : ℝ) ≤ 9*R/5) →
    (∀ P ∈ S, ∀ p ∈ inner Q ∪ marks Q, p < P) →
    c * (Q/log Q) * S.card ≤ ((∑ P ∈ S,
      (GraphBridge.markedIndices A.num A.den Q cLabel (inner Q) (marks Q) P).card : ℕ) : ℝ) := by
  obtain ⟨J,c,hc,main⟩ := GraphAnnular.annular_prime_mean
  refine ⟨J,c,hc,?_⟩
  intro dens hdens
  filter_upwards [main 1 dens zero_lt_one hdens, eventually_gt_atTop (0 : ℝ)] with R row hR
  intro Q A cLabel S hlen hmin hmax hpop hS hlt
  have hb : (0 : ℤ) < A.den := by exact_mod_cast A.den_pos
  have hK : GraphSlope.height R A.num A.den = height R A := by
    simp only [GraphSlope.height, height, Int.cast_natCast]
  have band : GraphAnnular.PrimeBand R (inner Q ∪ marks Q) S := by
    intro P hP
    obtain ⟨hp,hl,hu⟩ := hS P hP
    exact ⟨hp,by linarith only [hR,hl],by linarith only [hR,hu],hlt P hP⟩
  have h := ((row Q hlen A.num A.den hb A.isCoprime_num_den (hK.symm ▸ hmin) (hK.symm ▸ hmax)
    (GraphAnnular.natLabels cLabel) S band).2 hpop).1
  have he : (∑ P ∈ S, GraphAnnular.annularCount Q A.num A.den (GraphAnnular.natLabels cLabel) P) =
      ∑ P ∈ S, (GraphBridge.markedIndices A.num A.den Q cLabel (inner Q) (marks Q) P).card := by
    apply sum_congr rfl
    intro P hP
    obtain ⟨hp,hRP,_⟩ := band P hP
    have hden := GraphAnnular.denom_coprime hR hb (hK.symm ▸ hmax) hp hRP
    apply congrArg Finset.card (markedIndices_eq A.num hp hden Q cLabel _ _ ?_)
    intro p hm
    rcases mem_union.mp hm with hi | he
    · exact Nat.prime_of_mem_primesLE hi
    · exact Nat.prime_of_mem_primesLE (mem_sdiff.mp he).1
  rw [← he]
  exact h

/-- The convenient real-power cutoff for a height split. For the full closed
band take `S := closedPrimes R` and `fun _ h => mem_closedPrimes.mp h`. -/
theorem eventually_large_mean : ∃ J : ℕ, ∃ c > (0 : ℝ), ∀ dens : ℝ, 0 < dens →
    ∀ᶠ R : ℝ in atTop, ∀ (Q : ℝ) (A : ℚ) (cLabel : ℕ → ℕ) (S : Finset ℕ),
    1 ≤ Q → (log R)^2 ≤ ((⌊Q⌋₊ - 2 : ℕ) : ℝ) → Q^(2*J+2) ≤ height R A →
    (height R A)^2 ≤ R → dens*R/log R ≤ (S.card : ℝ) →
    (∀ P ∈ S, P.Prime ∧ 11*R/10 ≤ (P : ℝ) ∧ (P : ℝ) ≤ 9*R/5) →
    (∀ P ∈ S, ∀ p ∈ inner Q ∪ marks Q, p < P) →
    c * (Q/log Q) * S.card ≤ ((∑ P ∈ S,
      (GraphBridge.markedIndices A.num A.den Q cLabel (inner Q) (marks Q) P).card : ℕ) : ℝ) := by
  obtain ⟨J,c,hc,main⟩ := eventually_large_mean_floor
  refine ⟨J,c,hc,?_⟩
  intro dens hdens
  filter_upwards [main dens hdens] with R row
  intro Q A cLabel S hQ hlen hmin hmax hpop hS hlt
  have hn : ((⌊Q⌋₊ - 2 : ℕ) : ℝ) ≤ Q :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (zero_le_one.trans hQ))
  exact row Q A cLabel S hlen ((pow_le_pow_left₀ (Nat.cast_nonneg _) hn _).trans hmin) hmax hpop hS hlt

/-- Specialization to **all** primes of the closed band. Only a lower bound
for their ordinary population is required, not one in any residue class. -/
theorem eventually_closed_mean : ∃ J : ℕ, ∃ c > (0 : ℝ), ∀ dens : ℝ, 0 < dens →
    ∀ᶠ R : ℝ in atTop, ∀ (Q : ℝ) (A : ℚ) (cLabel : ℕ → ℕ),
    1 ≤ Q → (log R)^2 ≤ ((⌊Q⌋₊ - 2 : ℕ) : ℝ) → Q^(2*J+2) ≤ height R A →
    (height R A)^2 ≤ R → dens*R/log R ≤ ((closedPrimes R).card : ℝ) →
    (∀ P ∈ closedPrimes R, ∀ p ∈ inner Q ∪ marks Q, p < P) →
    c * (Q/log Q) * (closedPrimes R).card ≤ ((∑ P ∈ closedPrimes R,
      (GraphBridge.markedIndices A.num A.den Q cLabel (inner Q) (marks Q) P).card : ℕ) : ℝ) := by
  obtain ⟨J,c,hc,main⟩ := eventually_large_mean
  refine ⟨J,c,hc,?_⟩
  intro dens hdens
  filter_upwards [main dens hdens] with R row
  intro Q A cLabel hQ hlen hmin hmax hpop hlt
  exact row Q A cLabel _ hQ hlen hmin hmax hpop (fun _ hp => mem_closedPrimes.mp hp) hlt

end
end Erdos970.LargeGraphRows10
