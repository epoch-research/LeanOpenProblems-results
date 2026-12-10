import Submission.Proof.W18.Charge18
import Submission.Proof.Work13.Cofactor
import Submission.Proof.W14.Macro

/-!
# Signed Rosser budgets in cofactor coordinates

The global signed interval `(A,A+X]`, its row positions in `[1,X]`, and the local
integer cofactor interval `(A/d,A/d+len]` have *different* left endpoints.  These
identities also apply when the signed interval crosses zero.  The root support and
main terms can therefore be compared directly to the actual decoder count.
-/

namespace Budget18
open Finset Pass31 Pass31.Macro14

/-- Shift an arbitrary test from actual integers to one-based positions. -/
theorem card_shift (A : ℤ) (X : ℕ) (T : ℤ → Prop) [DecidablePred T] :
    ((Ioc A (A+X)).filter T).card = ((Icc 1 X).filter (fun n : ℕ => T (A+n))).card := by
  apply card_bij' (fun i _ => (i-A).toNat) (fun n _ => A+n)
  · intro i hi
    obtain ⟨hi,hT⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    have he : ((i-A).toNat : ℤ) = i-A := Int.toNat_of_nonneg (by omega)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rwa [he, add_sub_cancel]
  · intro n hn
    obtain ⟨hn,hT⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hT⟩
  · intro i hi
    have h := (mem_Ioc.mp (mem_filter.mp hi).1).1
    omega
  · intro n _; simp

/-- All multiple counts, including those on selectively expanded levels, agree. -/
theorem test_eq_card_row (A : ℤ) (X d : ℕ) : test A X d = ((Cof13.row A X d).card : ℝ) := by
  exact congrArg ((↑) : ℕ → ℝ) (card_shift A X (fun i => (d : ℤ) ∣ i))

theorem test_eq_len (A : ℤ) (X : ℕ) {d : ℕ} (hd : 0 < d) : test A X d = (Cof13.len A X d : ℝ) := by
  rw [test_eq_card_row,Cof13.card_row hd]

/-- Physical survivor count in the one-based `Cof13` convention. -/
noncomputable def physical (A : ℤ) (X d w : ℕ) : ℕ :=
  ((Cof13.row A X d).filter fun n : ℕ => ∀ p ∈ w.primesBelow, ¬ (p : ℤ) ∣ A+n).card

/-- Tests in natural cofactor coordinates, not the original `X` interval. -/
noncomputable def cofactorCount (A : ℤ) (X d w : ℕ) : ℕ :=
  ((Icc 1 (Cof13.len A X d)).filter fun n => ∀ p ∈ w.primesBelow, (n : ZMod p) ≠ Cof13.word A d p).card

theorem sift_eq_physical (A : ℤ) (X d w : ℕ) : sift A X d w = physical A X d w := by
  unfold sift sifted multiples physical Cof13.row
  rw [filter_filter,filter_filter]
  apply congrArg ((↑) : ℕ → ℝ)
  rw [card_shift]
  apply congrArg Finset.card
  apply filter_congr; intro n _
  simp only [Nat.mem_primesBelow, and_imp]

/-- The two row counts are equal on every modulus with no prime factor below the cutoff. -/
theorem physical_eq_cofactor (A : ℤ) (X : ℕ) {d w : ℕ} (hd : 0 < d)
    (hc : ∀ p < w, Nat.Prime p → d.Coprime p) : physical A X d w = cofactorCount A X d w := by
  exact Cof13.survivor_compress hd w.primesBelow (fun p hp =>
    (hc p (Nat.mem_primesBelow.mp hp).1 (Nat.mem_primesBelow.mp hp).2).symm)

/-- The decoder count is *also* a signed-interval count at the micro origin `A/d`. -/
theorem cofactor_eq_micro_sift (A : ℤ) (X d w : ℕ) :
    (cofactorCount A X d w : ℝ) = sift (A/(d:ℤ)) (Cof13.len A X d) 1 w := by
  rw [sift_eq_physical]
  simp only [cofactorCount,physical,Cof13.row,Nat.cast_one,one_dvd,filter_true]
  apply congrArg ((↑) : ℕ → ℝ)
  apply congrArg Finset.card
  apply filter_congr; intro j _
  simp only [Cof13.dvd_iff_word A d]

/-- Exact compression for the actual signed sieve on any passed row. -/
theorem sift_eq_micro_sift (A : ℤ) (X : ℕ) {d w : ℕ} (hd : 0 < d)
    (hc : ∀ p < w, Nat.Prime p → d.Coprime p) :
    sift A X d w = sift (A/(d:ℤ)) (Cof13.len A X d) 1 w := by
  rw [sift_eq_physical,physical_eq_cofactor A X hd hc,cofactor_eq_micro_sift]

/-- The signed independent comparator only spends one local support norm in the
negative direction, including before rounding `X/d` to the integer row length. -/
theorem local_floor_lower (A : ℤ) (X : ℕ) {s : State} (hs : Safe s)
    {t : ℝ} {ps : List ℕ} (hp : ps ∈ s.targetPaths t) :
    -(((endState s ps).paths.card : ℕ) : ℝ) ≤
    sift A X ps.prod (endState s ps).w - ((X:ℝ)/ps.prod) * main (endState s ps) := by
  obtain ⟨hp,ht⟩ := mem_targetPaths.mp hp
  have h := charge_nonneg A X ps.prod _ (safe_end hs ps hp) (path_prod_coprime hp)
  have h' := charge_le_weighted_sift_minus_main A X hp.prod_pos (endState s ps)
  simp only [sg,ht.phase,Bool.false_eq_true,ite_false,one_mul] at h'
  linarith only [h,h']

/-- Residual state indexed by the modulus rather than an arbitrary list representative. -/
noncomputable def atProduct (s : State) (d : ℕ) : State := endState s d.primeFactorsList.reverse

theorem atProduct_eq_end {s : State} {ps : List ℕ} (hp : Passes s ps) :
    atProduct s ps.prod = endState s ps := congrArg (endState s) hp.eq_reverse_primeFactorsList.symm

theorem atProduct_E {s : State} {d : ℕ} {t : ℝ} (hd : d ∈ D s t) :
    (atProduct s d).E = s.E / d := by
  rw [atProduct,endState_E,List.prod_reverse,Nat.prod_primeFactorsList (D_spec.mp hd).1]

/-- The true integer cofactor count minus the *real* natural main, in product coordinates. -/
noncomputable def productError (A : ℤ) (X : ℕ) (s : State) (d : ℕ) : ℝ :=
  cofactorCount A X d (atProduct s d).w - ((X:ℝ)/d) * main (atProduct s d)

theorem productError_of_passes (A : ℤ) (X : ℕ) {s : State} {ps : List ℕ} (hp : Passes s ps) :
    productError A X s ps.prod = sift A X ps.prod (endState s ps).w -
      ((X:ℝ)/ps.prod) * main (endState s ps) := by
  rw [productError,atProduct_eq_end hp,sift_eq_physical,physical_eq_cofactor A X hp.prod_pos (path_prod_coprime hp)]

/-- The passed-antichain bound in exactly the finite set indexed by each squarefree `d` once. -/
theorem sum_productError (A : ℤ) (X : ℕ) (t : ℝ) :
    (∑ d ∈ D (root X) t, productError A X (root X) d) ≤
      sift A X 1 (root X).w - X * main (root X) + 2 * (root X).paths.card := by
  rw [sum_D]
  apply le_trans _ (positive_target_budget A X _ (safe_sqrt _ (Nat.cast_nonneg _)) rfl t)
  apply sum_le_sum; intro ps hp
  rw [productError_of_passes _ _ (mem_targetPaths.mp hp).1]
  exact le_max_right ..

theorem productError_floor (A : ℤ) (X : ℕ) {d : ℕ} {t : ℝ} (hd : d ∈ D (root X) t) :
    -(((atProduct (root X) d).paths.card : ℕ) : ℝ) ≤ productError A X (root X) d := by
  obtain ⟨ps,hp,rfl⟩ := mem_image.mp hd
  rw [productError_of_passes _ _ (mem_targetPaths.mp hp).1,atProduct_eq_end (mem_targetPaths.mp hp).1]
  apply local_floor_lower A X (safe_sqrt _ (Nat.cast_nonneg _)) hp

end Budget18
