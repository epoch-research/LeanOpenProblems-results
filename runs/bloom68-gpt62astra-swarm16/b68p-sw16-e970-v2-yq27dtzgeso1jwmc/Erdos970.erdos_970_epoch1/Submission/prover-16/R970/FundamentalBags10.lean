import Submission.R970.FundamentalUnits10

/-! # Level-bounded sieve discrepancies on physical weighted bags

The forcing sums measure actual incidences on the given finite sites, which
need not form an interval or a single progression. A single discrepancy bound
on this aggregate suffices; errors at the *individual* sites need not be small.
-/

namespace Erdos970.Fundamental
open Finset EulerBridge
noncomputable section

/-- Weight times a statistic of the hit mask, summed over the physical bag. -/
def weighted {ι : Type*} (A : Finset ι) (w : ι → ℝ) (hit : ι → Finset ℕ)
    (f : Finset ℕ → ℝ) : ℝ := ∑ i ∈ A, w i * f (hit i)

def forced {ι : Type*} (A : Finset ι) (w : ι → ℝ) (hit : ι → Finset ℕ) (d : ℕ) :=
  weighted A w hit (fun H => allHit H d)

def marked (F E H : Finset ℕ) : ℝ := if Disjoint F H ∧ ¬ Disjoint E H then 1 else 0

theorem marked_eq_sub (F E H : Finset ℕ) : marked F E H = misses F H - misses (F∪E) H := by
  by_cases hf : Disjoint F H <;> by_cases he : Disjoint E H <;>
    simp [marked, misses, disjoint_union_left, hf, he]

theorem eval_forced {ι : Type*} (A : Finset ι) (w : ι → ℝ) (hit : ι → Finset ℕ) (S : Finset ℕ) :
    eval S (forced A w hit) = weighted A w hit (fun H => eval S (allHit H)) := by
  simp only [eval, forced, weighted, mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro d _; ring

private theorem weighted_mono {ι : Type*} {A : Finset ι} {w : ι → ℝ} {hit : ι → Finset ℕ}
    (hw : ∀ i ∈ A, 0 ≤ w i) {f g : Finset ℕ → ℝ} (h : ∀ H, f H ≤ g H) :
    weighted A w hit f ≤ weighted A w hit g :=
  sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h (hit i)) (hw i hi))

/-- Error of a single certificate on only the moduli with nonzero coefficients. -/
theorem eval_error (S : Finset ℕ) (N g : ℕ → ℝ) (X : ℝ) :
    |eval S N - X*eval S g| ≤ ∑ d ∈ S, |N d - X*g d| := by
  simp only [eval, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro d _
  rw [show sgn d * N d - X * (sgn d * g d) = sgn d * (N d - X * g d) by ring,
    abs_mul, abs_sgn, one_mul]

private theorem support_error (S P : Finset ℕ) (D : ℕ) (N g : ℕ → ℝ) (X err : ℝ)
    (hs : ∀ d ∈ S, Squarefree d ∧ d.primeFactors ⊆ P ∧ d ≤ D)
    (herr : 0 ≤ err) (he : ∀ d, Squarefree d → d.primeFactors ⊆ P → d ≤ D → |N d-X*g d| ≤ err) :
    |eval S N - X*eval S g| ≤ D*err := by
  have hsub : S ⊆ Icc 1 D := by
    intro d hd; have h := hs d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero h.1.ne_zero, h.2.2⟩
  have hc : S.card ≤ D := by simpa [Nat.card_Icc] using card_le_card hsub
  refine (eval_error S N g X).trans <| (sum_le_sum (g:=fun _ => err) (fun d hd => ?_)).trans ?_
  · obtain ⟨h1,h2,h3⟩ := hs d hd; exact he d h1 h2 h3
  · simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : (S.card:ℝ)≤D) herr

/-- Transfer of a certified bracket to physical sites, with an absolute error
only on squarefree `d≤D` composed of the actual sieve primes. -/
theorem weighted_transfer {ι : Type*} {A : Finset ι} {w : ι → ℝ} {hit : ι → Finset ℕ}
    {P lo hi : Finset ℕ} {D : ℕ} {eps V X err : ℝ} (g : ℕ → ℝ)
    (hs : ∀ d ∈ lo∪hi, Squarefree d ∧ d.primeFactors ⊆ P ∧ d ≤ D)
    (hp : ∀ H, eval lo (allHit H) ≤ misses P H ∧ misses P H ≤ eval hi (allHit H))
    (hm : (1-eps)*V ≤ eval lo g ∧ eval hi g ≤ (1+eps)*V)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hX : 0 ≤ X) (herr : 0 ≤ err)
    (he : ∀ d, Squarefree d → d.primeFactors ⊆ P → d ≤ D → |forced A w hit d - X*g d| ≤ err) :
    X*((1-eps)*V) - D*err ≤ weighted A w hit (misses P) ∧
      weighted A w hit (misses P) ≤ X*((1+eps)*V) + D*err := by
  have hl := support_error lo P D _ g X err (fun d hd => hs d (mem_union_left _ hd)) herr he
  have hu := support_error hi P D _ g X err (fun d hd => hs d (mem_union_right _ hd)) herr he
  have hp' := weighted_mono (hit:=hit) hw (fun H => (hp H).1)
  have hp'' := weighted_mono (hit:=hit) hw (fun H => (hp H).2)
  rw [eval_forced] at hl hu
  constructor
  · apply le_trans _ hp'; linarith only [(abs_le.mp hl).1,mul_le_mul_of_nonneg_left hm.1 hX]
  · apply le_trans hp''; linarith only [(abs_le.mp hu).2,mul_le_mul_of_nonneg_left hm.2 hX]

theorem Bracket.transfer {ι : Type*} {A : Finset ι} {w : ι → ℝ} {hit : ι → Finset ℕ}
    {P : Finset ℕ} {D : ℕ} {eps X err : ℝ} (B : Bracket P D eps)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hX : 0 ≤ X) (herr : 0 ≤ err)
    (he : ∀ d, Squarefree d → d.primeFactors ⊆ P → d ≤ D → |forced A w hit d - X/d| ≤ err) :
    X*((1-eps)*euler P) - D*err ≤ weighted A w hit (misses P) ∧
      weighted A w hit (misses P) ≤ X*((1+eps)*euler P) + D*err := by
  exact weighted_transfer recip B.support B.pointwise B.harmonic hw hX herr
    (fun d hs hp hd => by simpa [recip, div_eq_mul_inv] using he d hs hp hd)

theorem Bracket.transfer_marked {ι : Type*} {A : Finset ι} {w : ι → ℝ} {hit : ι → Finset ℕ}
    {F E : Finset ℕ} {D : ℕ} {eps X err : ℝ} (B : Bracket F D eps) (U : Bracket (F∪E) D eps)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hX : 0 ≤ X) (herr : 0 ≤ err)
    (he : ∀ d, Squarefree d → d.primeFactors ⊆ F∪E → d ≤ D → |forced A w hit d - X/d| ≤ err) :
    X*((1-eps)*euler F - (1+eps)*euler (F∪E)) - 2*D*err ≤ weighted A w hit (marked F E) := by
  have hl := (B.transfer hw hX herr (fun d hd hf hD => he d hd (hf.trans subset_union_left) hD)).1
  have hu := (U.transfer hw hX herr he).2
  have hm : weighted A w hit (marked F E) = weighted A w hit (misses F) -
      weighted A w hit (misses (F∪E)) := by simp [weighted,marked_eq_sub,mul_sub,sum_sub_distrib]
  linarith only [hl,hu,hm]

end
end Erdos970.Fundamental

namespace Erdos970.FundamentalUnits
open Fundamental (forced weighted weighted_transfer marked sgn eval allHit misses)
open Finset
noncomputable section

theorem Bracket.transfer {ι : Type*} {A : Finset ι} {w : ι → ℝ} {hit : ι → Finset ℕ}
    {P : Finset ℕ} {D : ℕ} {eps X err : ℝ} {den : ℕ → ℕ} (B : Bracket P den D eps)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hX : 0 ≤ X) (herr : 0 ≤ err)
    (he : ∀ d, Squarefree d → d.primeFactors ⊆ P → d ≤ D → |forced A w hit d - X*model den d| ≤ err) :
    X*((1-eps)*euler den P) - D*err ≤ weighted A w hit (misses P) ∧
      weighted A w hit (misses P) ≤ X*((1+eps)*euler den P) + D*err :=
  weighted_transfer _ B.support B.pointwise B.harmonic hw hX herr he

theorem Bracket.transfer_marked {ι : Type*} {A : Finset ι} {w : ι → ℝ} {hit : ι → Finset ℕ}
    {F E : Finset ℕ} {D : ℕ} {eps X err : ℝ} {den : ℕ → ℕ}
    (B : Bracket F den D eps) (U : Bracket (F∪E) den D eps)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hX : 0 ≤ X) (herr : 0 ≤ err)
    (he : ∀ d, Squarefree d → d.primeFactors ⊆ F∪E → d ≤ D → |forced A w hit d - X*model den d| ≤ err) :
    X*((1-eps)*euler den F - (1+eps)*euler den (F∪E)) - 2*D*err ≤ weighted A w hit (marked F E) := by
  have hl := (B.transfer hw hX herr (fun d hd hf hD => he d hd (hf.trans subset_union_left) hD)).1
  have hu := (U.transfer hw hX herr he).2
  have hm : weighted A w hit (marked F E) = weighted A w hit (misses F) -
      weighted A w hit (misses (F∪E)) := by
    simp [Fundamental.weighted,Fundamental.marked_eq_sub,mul_sub,sum_sub_distrib]
  linarith only [hl,hu,hm]

end
end Erdos970.FundamentalUnits
