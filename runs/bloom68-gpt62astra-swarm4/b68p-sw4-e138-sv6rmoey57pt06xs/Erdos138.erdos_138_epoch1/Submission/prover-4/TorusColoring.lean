import Submission.TorusActual
import Submission.TorusRates
import Submission.TorusFairAux
import Submission.TorusSparseAux
import Submission.TorusPairFair
import Submission.TorusPairSparse

/-! # Coloring an interval using two tables

The fair table balances every injective-cell or bounded-multiplicity track. For a flat
track, the sparse table charges only its full, locally cataloged word. For a balanced
track, a monochromatic outcome needs at least one eighth of the run in distinct marked
keys; the resulting bound can pay for all actual progression indices.
-/

namespace Torus138

open Filter

namespace ClockRun

variable (r : ClockRun)

/-- The two numerical budgets at the exponents needed for the concrete catalogs. -/
abbrev Budget (p : ℝ) := TorusRateBounds r.b r.K r.D r.k 8 2 6
  (catExponent r.D) (catExponent r.D) 2 (catFineExponent r.D) p (1/8) (1/16)

open scoped Classical in
private theorem exists_fair {p : ℝ} (h : r.Budget p) :
    ∃ b : Finset r.CKey, ∀ a ∈ r.injSet ∪ r.boundedSet, Balanced (fun t => r.coarse a t ∈ b) := by
  let e := 2 * Real.exp (-(1/8) * r.k)
  let d := 2 * Real.exp (-(1/16) * r.H)
  have hA (a : r.A) (ha : a ∈ r.injSet) :
      bitProb (1/2) (wordKeys (r.coarse a)) (fun b => ¬ Balanced (fun t => r.coarse a t ∈ b)) ≤ e := by
    apply (fairAux_unbalanced_le_eighth (r.coarse a) (by decide : 0 < 1)
      (fun x _ => r.coarse_visits_inj ha x)).trans
    dsimp only [e]
    rw [Nat.cast_one, mul_one]
    apply le_of_eq; congr 2; ring
  have hB (a : r.A) (ha : a ∈ r.boundedSet) :
      bitProb (1/2) (wordKeys (r.coarse a)) (fun b => ¬ Balanced (fun t => r.coarse a t ∈ b)) ≤ d := by
    apply (fairAux_unbalanced_le_eighth (r.coarse a) (Nat.zero_lt_succ _)
      (fun x _ => r.coarse_visits_bounded ha x)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      Real.exp (-(r.k:ℝ)/(8*(r.Wt:ℝ))) = Real.exp (-(1/8)*(r.k:ℝ)/(r.Wt:ℝ)) := by
        congr 1; ring
      _ ≤ Real.exp (-((1/8)/2)*(r.H:ℝ)) :=
        exp_neg_div_natDiv_succ_le (paramH_lt r.hk).le (by norm_num)
      _ = Real.exp (-(1/16)*(r.H:ℝ)) := by norm_num
  obtain ⟨b, hb⟩ := exists_balanced_pairTable r.hk r.injSet r.boundedSet r.coarse
    (r.Q^r.D * r.k^catExponent r.D) (r.k^catExponent r.D) e d
    (by dsimp [e]; positivity) (by dsimp [d]; positivity)
    (fun x => by convert! r.card_inj x using 1; congr; apply Subsingleton.elim)
    (fun x => by convert! r.card_bounded x using 1; congr; apply Subsingleton.elim) hA hB
    (h.fair_of_le le_rfl le_rfl le_rfl le_rfl)
  exact ⟨b, by simpa only [Finset.mem_union] using hb⟩

open scoped Classical in
private theorem no_mono_of_no_flip (b : Finset r.CKey) (f : Finset r.FKey)
    (h : ∀ a : r.A, ¬ MonoFlip (r.fine a) (fun t => r.coarse a t ∈ b) f) :
    ∃ c : ℕ → Bool, ∀ a : r.A, ¬ ∃ v : Bool, ∀ t, c (a.term t) = v := by
  let c (n : ℕ) : Bool := decide (r.fineAt n ∈ f ↔ r.coarseAt n ∈ b)
  refine ⟨c, fun a => ?_⟩
  rintro ⟨v, hv⟩
  apply h a
  cases v with
  | true =>
    left; intro t
    have ht := hv t
    simpa only [c, ← r.fine_term, ← r.coarse_term, decide_eq_true_eq] using ht
  | false =>
    right; intro t
    have ht := hv t
    simp only [c, ← r.fine_term, ← r.coarse_term, decide_eq_false_iff_not] at ht
    tauto

open scoped Classical in
/-- At scales satisfying both deletion budgets the resulting integer coloring splits all APs. -/
theorem color {p : ℝ} (hb : 0 < r.b) (hp : 0 ≤ p) (hpHalf : p ≤ 1/2) (h : r.Budget p) :
    ∃ c : ℕ → Bool, ∀ a : r.A, ¬ ∃ v : Bool, ∀ t, c (a.term t) = v := by
  obtain ⟨b, hbal⟩ := r.exists_fair h
  have hk0 : 0 < r.k := lt_of_lt_of_le (by decide : 0 < 2) r.hk
  have hp1 : p ≤ 1 := by linarith
  let e := 2 * p^(r.k/8)
  let d := 2 * (1-p)^(r.k/2)
  have hel : 0 ≤ e := by dsimp [e]; positivity
  have hdl : 0 ≤ d := by dsimp [d]; exact mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have he (a : r.A) (ha : a ∈ r.injSet ∪ r.boundedSet) :
      bitProb p (wordKeys (r.fine a)) (MonoFlip (r.fine a) (fun t => r.coarse a t ∈ b)) ≤ e :=
    sparseAux_monoFlip_le_of_balanced _ _ hk0 hp hpHalf (r.fine_visits a) (hbal a ha)
  have hd (a : r.A) :
      bitProb p (wordKeys (r.fine a)) (MonoFlip (r.fine a) (fun t => r.coarse a t ∈ b)) ≤ d :=
    sparseAux_monoFlip_le _ _ hk0 hp hpHalf (r.fine_visits a)
  obtain ⟨f, hgood⟩ := exists_sparse_pairTable r.hk hp hp1 r.injSet r.boundedSet r.flatSet r.coarse
    r.fine b (r.N^2 * r.k^2) (r.R^6 * r.k^catFineExponent r.D) e d hel hdl
    ((Finset.card_le_univ _).trans (r.card_aps hb))
    (fun x => by convert! r.card_flat x using 1; congr; apply Subsingleton.elim)
    (fun a ha => he a (by simpa only [Finset.mem_union] using ha)) (fun a _ => hd a)
    (h.sparse_of_le hp le_rfl le_rfl le_rfl
      (mul_le_mul_of_nonneg_left (one_sub_pow_le_exp_neg_mul hp1 _) (by norm_num)))
  apply r.no_mono_of_no_flip b f
  intro a
  apply hgood a
  have hu : a ∈ r.injSet ∪ r.boundedSet ∪ r.flatSet := r.cover.symm ▸ Finset.mem_univ a
  simpa only [Finset.mem_union] using hu

end ClockRun

/-- For every fixed integer base at least two, eventually the whole interval of length
`b^k` has a two-coloring containing no monochromatic progression of length `k`. -/
theorem eventually_no_monoAP (b : ℕ) (hb : 2 ≤ b) :
    ∀ᶠ k : ℕ in atTop, ∃ c : ℕ → Bool, ∀ a : AP (b^k) k,
      ¬ ∃ v : Bool, ∀ t, c (a.term t) = v := by
  obtain ⟨D, h⟩ := (eventually_fairSparseBudgets b (by norm_num : (0:ℝ) < 1/8)
    (by norm_num : (0:ℝ) < 1/16)).exists
  obtain ⟨K, g, h⟩ := h.exists
  filter_upwards [h (catExponent D) (catExponent D) 2 (catFineExponent D),
    eventually_catalogArith_bounds (paramG b) D, eventually_ge_atTop 2] with k hk hcat hk2
  let r : ClockRun := ⟨b,K,D,k,g.D_pos,hk2,hk.mesh_lt,hcat⟩
  exact r.color (by dsimp [r]; omega) g.p_pos.le g.p_le_half hk

end Torus138
