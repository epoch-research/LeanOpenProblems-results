import Submission.E66MixedTags

/-! # Uniform dyadic tape theorem and mixed product-weight adapter -/
set_option autoImplicit false
noncomputable section
namespace E66DynamicSigns
open Finset SignBalance
open scoped BigOperators

abbrev Obs (D m : ℕ) := Pattern D × ZMod (2*m) × Fin (2*m+1) × Fin (2*m+1) × Bool × Bool

def tests (D m : ℕ) : ℕ := 16^D * (2*m) * (2*m+1)^2 * 4

theorem obs_card_le (D m : ℕ) [NeZero m] : Fintype.card (Obs D m) ≤ tests D m := by
  let A := (Finset (Fin D) × (Fin D → Bool)) × (Finset (Fin D) × (Fin D → Bool))
  have h : Fintype.card (Pattern D) ≤ Fintype.card A := Fintype.card_subtype_le _
  have hs : Fintype.card A = 16^D := by simp [A,Fintype.card_finset,← mul_pow]
  rw [hs] at h
  simp only [Obs,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ZMod.card,tests]
  calc
    _ ≤ 16^D * ((2*m)*((2*m+1)*((2*m+1)*(2*2)))) := by gcongr
    _ = _ := by ring

def Obs.piece {D m : ℕ} [NeZero m] (u : Obs D m) : Piece (ℕ × ℕ) :=
  dyadicPiece u.1 u.2.1 u.2.2.1.val u.2.2.2.1.val u.2.2.2.2.1 u.2.2.2.2.2

/-- Upper bound for the entire eighth-moment budget at one stage (`radius` is per oriented
block, measured additively in the unnormalized tag sum). -/
def stageCost (D m : ℕ) (radius : ℝ) : ℝ := tests D m * ((4:ℝ)^8 * (m:ℝ)^4 / radius^8)

/-- One tape works through *infinitely many* stages, with literal prefix agreement at all
natural row/tag pairs. `budget` needs only a summable tail of `O(16^D/(η^8*m))`
when `radius=η*m`. There is no charge for the number of epochs that use a stage. -/
theorem exists_dyadic_tape {ι : Type} (D m : ι → ℕ) [∀ z, NeZero (m z)]
    (radius : ι → ℝ) (hr : ∀ z, 0 < radius z)
    (budget : ∀ s : Finset ι, ∑ z ∈ s, stageCost (D z) (m z) (radius z) ≤ 1) :
    ∃ ω : RowTape, ∀ (z) (p : Pattern (D z)) (J : ZMod (2*m z)) (a b : ℕ),
      |((∑ t ∈ tagInterval (2*m z) a b, mixed p ω J t : ℤ) : ℝ)| ≤ 4*radius z+4 := by
  classical
  let E := (z : ι) × Obs (D z) (m z)
  let P (e : E) := Obs.piece e.2
  let C (z : ι) : ℝ := 4^8 * (m z:ℝ)^4 / (radius z)^8
  have hC (z) : 0 ≤ C z := by dsimp [C]; positivity
  have hb (s : Finset E) : ∑ e ∈ s, ((4:ℝ)^8 * ((P e).rows.card:ℝ)^4) / radius e.1^8 ≤ 1 := by
    let T : Finset ι := s.image Sigma.fst
    have hsub : s ⊆ T.sigma (fun _ ↦ univ) := fun e he ↦ mem_sigma.mpr ⟨mem_image_of_mem _ he, mem_univ _⟩
    calc
      _ ≤ ∑ e ∈ s, C e.1 := by
        apply sum_le_sum; intro e _
        have h : (P e).rows.card ≤ m e.1 := dyadicPiece_rows_le ..
        dsimp only [C]; gcongr
      _ ≤ ∑ e ∈ T.sigma (fun z ↦ (univ : Finset (Obs (D z) (m z)))), C e.1 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ hC e.1)
      _ = ∑ z ∈ T, (Fintype.card (Obs (D z) (m z)):ℝ) * C z := by rw [sum_sigma]; simp
      _ ≤ ∑ z ∈ T, stageCost (D z) (m z) (radius z) := by
        apply sum_le_sum; intro z _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast obs_card_le (D z) (m z)) (hC z)
      _ ≤ 1 := budget T
  obtain ⟨ω,hω⟩ := exists_tape_of_budget P 4 (by decide) (fun e ↦ radius e.1) (fun e ↦ hr e.1) hb
  refine ⟨ω,fun z p J a b ↦ ?_⟩
  let A : Fin (2*m z+1) := ⟨min a (2*m z),by omega⟩
  let B : Fin (2*m z+1) := ⟨min b (2*m z),by omega⟩
  have h := wide_bound p ω J A.val B.val (ρ:=radius z) (fun u v ↦ hω ⟨z,p,J,A,B,u,v⟩)
  simpa only [A,B,tagInterval,min_assoc,min_self] using h

/-- Concrete sign profile for the grid AP. Range/CRT hypotheses are independent of the
width cohort. No new sign is ever chosen at a previously fixed `(c,i)` coordinate. -/
def gridSigns {D Q : ℕ} (ω : RowTape) (i : Fin D × Fin Q) : ℤ := sign (ω (i.1.val,i.2.val))

theorem gridSigns_cases {D Q : ℕ} (ω : RowTape) (i : Fin D × Fin Q) :
    gridSigns ω i = 1 ∨ gridSigns ω i = -1 := sign_cases _

/-- An actual subset of a list of common factors, with unrelated left/right injections
and unrelated width flags, defines a single `Pattern`. Thus the powerset expansion need
only pay for the number of *factors*, not for the number of possible slope IDs. -/
def ofFactors {d D : ℕ} (l r : Fin d ↪ Fin D) (lf rf : Fin d → Bool) (S : Finset (Fin d))
    (hS : S.Nonempty) : Pattern D :=
  ⟨((S.map l,Function.extend l lf (fun _ ↦ false)),(S.map r,Function.extend r rf (fun _ ↦ false))),
    hS.map⟩

theorem mixed_ofFactors {d D m : ℕ} (l r : Fin d ↪ Fin D) (lf rf : Fin d → Bool)
    (S : Finset (Fin d)) (hS : S.Nonempty) (ω : RowTape) (J t : ZMod (2*m)) :
    mixed (ofFactors l r lf rf S hS) ω J t = ∏ c ∈ S,
      sign (ω ((l c).val,tagArg (lf c) t)) * sign (ω ((r c).val,tagArg (rf c) (J-t))) := by
  simp only [mixed,ofFactors,prod_map,Function.Injective.extend_apply l.injective,
    Function.Injective.extend_apply r.injective,prod_mul_distrib]

/-- Total curve weight with different left/right rows and width choices on *each* factor.
`η` is the bound on the complete mixed interval correlation (e.g. `4*radius+4`). -/
theorem mixed_weight_error {d D m : ℕ} (ω : RowTape) (l r : Fin d ↪ Fin D) (lf rf : Fin d → Bool)
    (δ : Fin d → ℝ) (hδ : ∀ c, |δ c| ≤ 1) (J : ZMod (2*m)) (a b : ℕ) {η : ℝ}
    (h : ∀ p : Pattern D, |((∑ t ∈ tagInterval (2*m) a b, mixed p ω J t : ℤ) : ℝ)| ≤ η) :
    |(∑ t ∈ tagInterval (2*m) a b, ∏ c, (1 + δ c * ((sign (ω ((l c).val,tagArg (lf c) t)) *
      sign (ω ((r c).val,tagArg (rf c) (J-t))) : ℤ) : ℝ))) - (tagInterval (2*m) a b).card| ≤
        ((2:ℝ)^d-1)*η := by
  let σ (c : Fin d) (k : Bool × ZMod (2*m)) : ℤ :=
    if k.1 then sign (ω ((r c).val,tagArg (rf c) k.2)) else sign (ω ((l c).val,tagArg (lf c) k.2))
  apply weight_error_le σ δ hδ _ (fun t ↦ (false,t)) (fun t ↦ (true,J-t))
  intro S hS
  simpa only [corr,σ,Bool.false_eq_true,↓reduceIte,mixed_ofFactors] using h (ofFactors l r lf rf S hS)

/-- Explicit, deliberately loose stage envelope: `r=32+n`, at most `⌊n/32⌋` sign rows,
per-piece radius `m / 2^⌊n/32⌋`. The bound is summable over *every* exponent `r`, not just
a selected sparsely spaced subsequence. -/
theorem explicit_stageCost (D n : ℕ) (hd : D ≤ n/32) :
    stageCost D (2^(32+n)) ((2:ℝ)^(32+n)/2^(n/32)) ≤ (1/4:ℝ) * (3/4:ℝ)^n := by
  let k := n/32
  let M : ℝ := 2^(32+n)
  let t : ℝ := 2^k
  have hM : 0 < M := by dsimp [M]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hM' : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hpow : (16:ℝ)^D * t^8 ≤ (3/2:ℝ)^n := calc
    _ ≤ 16^k * t^8 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (by positivity)
    _ = ((2:ℝ)^12)^k := by
      dsimp only [t]; rw [← pow_mul,Nat.mul_comm k 8,pow_mul,← mul_pow]; norm_num
    _ ≤ ((3/2:ℝ)^32)^k := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = (3/2:ℝ)^(32*k) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le n 32)
  simp only [stageCost,tests,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  change (16^D*(2*M)*(2*M+1)^2*4) * (4^8*M^4/(M/t)^8) ≤ _
  calc
    _ ≤ (16^D*(2*M)*(3*M)^2*4) * (4^8*M^4/(M/t)^8) := by gcongr; linarith
    _ = (72*4^8) * (16^D*t^8) / M := by field_simp; ring
    _ ≤ (72*4^8) * (3/2)^n / M := by gcongr
    _ = (72*4^8/2^32) * (3/4:ℝ)^n := by
      have he : (3/4:ℝ)^n = (3/2:ℝ)^n / 2^n := by rw [← div_pow]; norm_num
      dsimp only [M]; rw [pow_add,he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- No budget assumption: one immutable tape balances the dyadic interval tests at ALL
sufficiently large powers of two. The number of rows may already grow linearly in the tag
exponent, and the relative error decreases exponentially in that exponent. -/
theorem exists_explicit_tape (D : ℕ → ℕ) (hd : ∀ n, D n ≤ n/32) :
    ∃ ω : RowTape, ∀ (n) (p : Pattern (D n)) (J : ZMod (2*2^(32+n))) (a b : ℕ),
      |((∑ i ∈ tagInterval (2*2^(32+n)) a b, mixed p ω J i : ℤ) : ℝ)| ≤
        4*((2:ℝ)^(32+n)/2^(n/32))+4 := by
  have hsum := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ)<1)
  apply exists_dyadic_tape D (fun n ↦ 2^(32+n)) (fun n ↦ (2:ℝ)^(32+n) / 2^(n/32)) (by intro n; positivity)
  intro s
  calc
    _ ≤ ∑ n ∈ s, (1/4:ℝ) * (3/4:ℝ)^n := sum_le_sum fun n _ ↦ explicit_stageCost _ _ (hd n)
    _ = (1/4:ℝ) * ∑ n ∈ s, (3/4:ℝ)^n := (mul_sum ..).symm
    _ ≤ (1/4:ℝ) * ∑' n : ℕ, (3/4:ℝ)^n :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum s (fun n _ ↦ by positivity)) (by norm_num)
    _ = 1 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

end E66DynamicSigns
