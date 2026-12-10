import Submission.R970.Marks3
import Submission.R970.Dyads3
import Submission.R970.TailForSpec3

/-!
# The final interval consumer for the mesoscopic annular sieve

One absolute `c > 0` in the per-dyad mass and mark estimates suffices. It need
only hold on a cofinal set of *fixed* micro-exponents. No lower bound on a signed
sieve main term is a hypothesis: the bare floor score comes from the even-parity
comparison, the credits come from true sites, and the upper tail is paid on
the same signed interval.
-/
namespace Erdos970.Final3
open Filter Real Finset Rosser Marks3 Dyads3
noncomputable section

abbrev core (H : ℕ) := primesDescending (H.sqrt+1)
abbrev markCredit (H : ℕ) (a : ℤ) (d : ℕ) : ℝ := (credited a H (core H) d).card

/-- The exact interface for weighted, signed or offset-indexed per-dyad proofs:
`G` may depend on the dyad, and is compared to the actual `markCredit` there. -/
def Rows (c : ℝ) : Prop := ∃ᶠ A : ℝ in atTop, ∀ᶠ H : ℕ in atTop, ∀ (a : ℤ) (j : ℕ),
    (log H)^A ≤ dyad j → dyad j ≤ (log H)^(2*A) →
    ∃ (S : Finset ℕ) (G : ℕ → ℝ), Row c H (dyad j) S G (markCredit H a)

private theorem cap_core (H : ℕ) (p : ℕ) (hp : p ∈ core H) : p^2 ≤ H := by
  have h : p < H.sqrt+1 := (Nat.mem_primesBelow.mp ((mem_sort _).mp hp)).1
  exact Nat.le_sqrt'.mp (Nat.lt_succ_iff.mp h)

/-- For the actual signed sites in every large interval, the loss from the bare
score has a *fixed* absolute constant. This estimate is independent of the row
inputs and of all (possibly very large) micro-exponents. -/
theorem exists_score_lower : ∃ C : ℝ, 0 < C ∧ ∀ {H : ℕ}, 1 < H → ∀ a : ℤ,
    -C*((H:ℝ)/(log H)^2) ≤ siftFormula (cubeCut H) (leaf a H) (core H) 1 false := by
  obtain ⟨C,hC,h⟩ := cubeCut_bare_floor_lower
  refine ⟨C,hC,fun {H} hH a => ?_⟩
  let hs := primeSegment_primesDescending (H.sqrt+1)
  exact h hH _ hs (cap_core H) _ fun d hd =>
    leaf_error a H (mem_cubeCut_moduli_size hH.le hs.descending
      (fun p hp => ⟨hs.prime _ hp,cap_core H p hp⟩) hd).1

/-- After the fixed baseline is paid, the core on *all lengths*, not merely
squares, has arbitrarily large constant in the `H loglog H / log²H` unit. -/
theorem core_of_rows {c : ℝ} (hc : 0 < c) (hin : Rows c) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ a : ℤ, B*creditUnit H ≤ ((actual a H (core H) 1).card : ℝ) := by
  obtain ⟨C,hC,hbase⟩ := exists_score_lower
  obtain ⟨A,hsets⟩ := exists_exponent_of_local_exists hc hin (B+1)
  have ht : Tendsto (fun H : ℕ => log (log H)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hsets, ht.eventually_ge_atTop C, eventually_gt_atTop 1] with H hH hLL hlarge a
  obtain ⟨S,_,_,pay⟩ := hH a
  have slack := credits_le_slack a H (primeSegment_primesDescending (H.sqrt+1))
    ((window (log H) A).biUnion S)
  have sumCredit := pay.union_lower.trans slack
  have hb := hbase hlarge a
  have hCunit : C*((H:ℝ)/(log H)^2) ≤ creditUnit H := by
    calc
      _ ≤ log (log H) * ((H:ℝ)/(log H)^2) := mul_le_mul_of_nonneg_right hLL (by positivity)
      _ = creditUnit H := by unfold creditUnit; ring
  linarith only [sumCredit,hb,hCunit]

/-- Pointwise geometric version of the input: both estimates share the absolute
`c`, but the actual parent set can be chosen after `A,H,a,j` are fixed. -/
def AnnularInput (c : ℝ) : Prop := ∃ᶠ A : ℝ in atTop, ∀ᶠ H : ℕ in atTop, ∀ (a : ℤ) (j : ℕ),
    (log H)^A ≤ dyad j → dyad j ≤ (log H)^(2*A) → ∃ s : Finset ℕ,
    InBand H (dyad j) s ∧ c*log (dyad j)/(log H)^2 ≤ ∑ d∈s, (1:ℝ)/d ∧
    ∀ d∈s, Parent H (core H) ((dyad j)^(2/5:ℝ)) d ∧
      c*(dyad j)/log (dyad j) ≤ ((annular a H (dyad j) d).card : ℝ)

theorem rows_of_annular {c : ℝ} (hin : AnnularInput c) : Rows c := by
  apply hin.mono
  intro A hA
  filter_upwards [hA] with H hH a j hlo hhi
  obtain ⟨s,hband,hm,hp⟩ := hH a j hlo hhi
  refine ⟨s,fun d => ((annular a H (dyad j) d).card:ℝ), hband, hm,
    Or.inl (fun d hd => (hp d hd).2),fun d hd => ?_⟩
  exact Nat.cast_le.mpr (card_le_card (annular_subset (primeSegment_primesDescending _) (pow_pos two_pos j)
    (hp d hd).1 (hband d hd).2))

/-- All start/modulus escapes eventually, no `Spec` imports. -/
theorem ordinary_square_of_rows {c : ℝ} (hc : 0 < c) (hin : Rows c) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < k^2 ∧ (a+i).natAbs.Coprime n := by
  apply Tail3.eventual_escape_below (z:=fun k => k+1) (Eventually.of_forall Nat.le_succ) (B:=385) (by norm_num)
  have h := (tendsto_pow_atTop (α:=ℕ) (by decide : 2 ≠ 0)).eventually (core_of_rows hc hin 385)
  filter_upwards [h] with k hcore a
  simpa only [core,primesDescending,Nat.sqrt_eq',creditUnit,Tail3.price] using hcore a

/-- An abstract natural-valued function needs only the defining infimum upper
bound at squares. Its own finitely many initial values absorb all exceptions. -/
theorem quadratic_for_infimum (f : ℕ → ℕ)
    (hf : ∀ k, (∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k → ∀ a : ℤ,
      ∃ i : ℕ, i < k^2 ∧ (a+i).natAbs.Coprime n) → f k ≤ k^2)
    (hrows : ∃ c : ℝ, 0 < c ∧ Rows c) : ∃ C > (0:ℝ), ∀ k : ℕ, 0 < k → (f k : ℝ) ≤ C*k^2 := by
  classical
  obtain ⟨c,hc,hin⟩ := hrows
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ordinary_square_of_rows hc hin)
  let T : ℕ := (range N).sup f + 1
  have ht : (1:ℝ) ≤ T := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨T,zero_lt_one.trans_le ht,?_⟩
  intro k hk
  by_cases h : N ≤ k
  · exact (show (f k:ℝ) ≤ (k:ℝ)^2 by exact_mod_cast hf k (hN k h)).trans
      (le_mul_of_one_le_left (sq_nonneg _) ht)
  · have hle : f k ≤ T := (le_sup (f:=f) (mem_range.mpr (Nat.lt_of_not_ge h))).trans (Nat.le_succ _)
    exact (Nat.cast_le.mpr hle).trans (le_mul_of_one_le_right (Nat.cast_nonneg T)
      (one_le_pow₀ (by exact_mod_cast hk)))

end
end Erdos970.Final3
