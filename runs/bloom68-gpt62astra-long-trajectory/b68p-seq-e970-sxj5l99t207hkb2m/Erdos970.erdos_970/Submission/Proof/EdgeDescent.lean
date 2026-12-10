import Submission.Proof.EdgeEnvelope

/-! # Transport of the signed comparison on the actual finite prime tree

Each parent carries its whole interval and conductor in the Buchstab identity.
Only nonnegative allowances, not the signed discrepancies, are enlarged to
complete prime bands. The induction is well-founded on the sieve pool: the
first hit prime is absent from its own child's strict pool.
-/

namespace Erdos970.Research.Brun.Edge
open Finset Real
noncomputable section

/-- A prefix can include or exclude its last integer label. -/
def PrefixAt (z : ℝ) (P : Finset ℕ) : Prop :=
  Nat.primesBelow ⌊z⌋₊ ⊆ P ∧ P ⊆ Nat.primesLE ⌊z⌋₊

theorem below_subset_le (n : ℕ) : Nat.primesBelow n ⊆ Nat.primesLE n := by
  intro q hq
  obtain ⟨hlt,hp⟩ := Nat.mem_primesBelow.mp hq
  exact Nat.mem_primesLE.mpr ⟨hlt.le,hp⟩

theorem prefixAt_inclusive (z : ℝ) : PrefixAt z (Nat.primesLE ⌊z⌋₊) := ⟨below_subset_le _,Subset.rfl⟩

theorem prefixAt_strict (p : ℕ) : PrefixAt (p : ℝ) (Nat.primesBelow p) := by
  simp only [PrefixAt, Nat.floor_natCast]
  exact ⟨Subset.rfl, below_subset_le _⟩

private theorem prefix_filter_lt {z : ℝ} {P : Finset ℕ} (h : PrefixAt z P) {p : ℕ} (hp : p ∈ P) :
    P.filter (· < p) = Nat.primesBelow p := by
  have hpz := Nat.le_of_mem_primesLE (h.2 hp)
  ext q
  rw [mem_filter, Nat.mem_primesBelow]
  exact ⟨fun ⟨hq,hlt⟩ => ⟨hlt,Nat.prime_of_mem_primesLE (h.2 hq)⟩,
    fun ⟨hlt,hq⟩ => ⟨h.1 (Nat.mem_primesBelow.mpr ⟨hlt.trans_le hpz,hq⟩),hlt⟩⟩

private theorem signed_le_abs {σ g : ℝ} (hσ : σ = 1 ∨ σ = -1) : -σ * g ≤ |g| := by
  rcases hσ with rfl | rfl
  · simpa only [neg_one_mul] using neg_le_abs g
  · simpa only [neg_neg, one_mul] using le_abs_self g

/-- Interior charge for any subset. This also transports arbitrary positive
linear combinations of the two scales. -/
theorem allowance_contraction {T V s A B : ℝ} {R : Finset ℕ} (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V)
    (hy : discreteThreshold ≤ T^(1/V)) (hR : R ⊆ interiorChildren T V s) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑ p ∈ R, allowance A B (T / (p : ℝ)) * wt (childParam T p)) ≤
      (199/200) * (allowance A B T * wt s) := by
  have hTpos := zero_lt_one.trans hT
  have hL := log_pos hT
  have hcont := unit_contraction hT hs hsV hy
  have bound (U : ℝ → ℝ) (hu : 0 < U T)
      (hr : ∀ p ∈ interiorChildren T V s, 0 ≤ U (T/p))
      (hb : (∑ p ∈ interiorChildren T V s, U (T/p)/U T * wt (childParam T p)) ≤ (199/200) * wt s) :
      (∑ p ∈ R, U (T/p) * wt (childParam T p)) ≤ (199/200) * wt s * U T := by
    calc
      _ = (∑ p ∈ R, U (T/p)/U T * wt (childParam T p)) * U T := by
        rw [sum_mul]; apply sum_congr rfl; intro p _; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hR (fun p hp _ =>
        mul_nonneg (div_nonneg (hr p hp) hu.le) (wt_pos _).le)).trans hb) hu.le
  have ht (p) (hp : p ∈ interiorChildren T V s) : 1 < T/p := by
    have he := (mem_filter.mp hp).1
    have hprime := (mem_edgeChildren.mp he).1
    exact (Nat.one_lt_cast.mpr hprime.one_lt : 1 < (p:ℝ)).trans_le
      (prime_le_child_length hT hprime (one_le_childParam_of_mem_edgeChildren hT hs hsV he))
  have hprim := bound primaryUnit (div_pos hTpos hL) (fun p hp =>
    div_nonneg (zero_lt_one.trans (ht p hp)).le (log_pos (ht p hp)).le) (hcont.1.trans hcont.2)
  have hsec := bound secondaryUnit (div_pos hTpos (sq_pos_of_pos hL)) (fun p hp =>
    div_nonneg (zero_lt_one.trans (ht p hp)).le (sq_nonneg _)) hcont.2
  calc
    _ = A * (∑ p ∈ R, primaryUnit (T/p) * wt (childParam T p)) +
        B * (∑ p ∈ R, secondaryUnit (T/p) * wt (childParam T p)) := by
      simp only [allowance, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hprim hA) (mul_le_mul_of_nonneg_left hsec hB)).trans_eq
      (by unfold allowance; ring)

/-- Uniform comparison for *all* the depths, not an asymptotic extrapolation
from any bounded collection of levels. The count at `a,m` is never replaced
by the count at a newly optimized starting position. -/
theorem envelope_comparison {X V h A B : ℝ} (cert : Envelope X V h A B) (P : Finset ℕ) :
    ∀ {T s σ : ℝ}, 2 ≤ T → T ≤ X → 2 ≤ s → s ≤ V → PrefixAt (T^(1/s)) P →
    ∀ {d : ℕ}, 0 < d → (∀ q ∈ P, d.Coprime q) → ∀ (a : ℤ) (m : ℕ), (m : ℝ)/d = T →
    σ = 1 ∨ σ = -1 → -σ * Model.gap σ h T P d a m ≤ allowance A B T * wt s := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
    intro T s σ hT hX hs hsV hP d hd hc a m hlen hσ
    have habs : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
    by_cases hw : 12*h ≤ log T
    · let r := ⌊T^(1/V)⌋₊
      let R := P.filter (r < ·)
      let I := R.filter (fun p => 2 ≤ childParam T p)
      let E := R.filter (fun p => ¬2 ≤ childParam T p)
      let g := fun (p : ℕ) => -(-σ) * Model.gap (-σ) h (T/p) (Nat.primesBelow p) (d*p) a m
      have hpr (p) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primesLE (hP.2 hp)
      have hsmall : P.filter (· ≤ r) ⊆ Nat.primesLE ⌊T^(1/V)⌋₊ := by
        intro q hq
        exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hq).2,hpr _ (mem_filter.mp hq).1⟩
      have hseed := cert.seed hT hX hw hsmall hd (fun p hp => hc p (mem_filter.mp hp).1) a m hlen habs
      have hchild (p) (hp : p ∈ R) : p ∈ P := (mem_filter.mp hp).1
      have hR : R ⊆ edgeChildren T V s := by
        intro p hp
        exact mem_sdiff.mpr ⟨hP.2 (hchild p hp), fun he => ((mem_filter.mp hp).2 : r < p).not_ge
          (Nat.le_of_mem_primesLE he)⟩
      have hI : I ⊆ interiorChildren T V s := by
        intro p hp
        exact mem_filter.mpr ⟨hR (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
      have hE : E ⊆ exitChildren T V s := by
        intro p hp
        exact mem_exitChildren.mpr ⟨hR (mem_filter.mp hp).1,lt_of_not_ge (mem_filter.mp hp).2⟩
      have hcop (p) (hp : p ∈ R) : ∀ q ∈ Nat.primesBelow p, (d*p).Coprime q := by
        rw [← prefix_filter_lt hP (hchild p hp)]
        exact Model.child_coprime hpr hc (hchild p hp)
      have hT₁ := one_lt_two.trans_le hT
      have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
      have hiex : (∑ p ∈ I, g p) ≤ (199/200) * (allowance A B T * wt s) := by
        refine (sum_le_sum fun p hp => ?_).trans (allowance_contraction hT₁ hs hsV (cert.cutoff hT hX hw)
          hI cert.primary cert.secondary)
        have hpR := (mem_filter.mp hp).1
        have hpP := hchild p hpR
        have hppr := hpr p hpP
        have hv : 2 ≤ childParam T p := (mem_filter.mp hp).2
        have hv₀ := (by norm_num : (0 : ℝ) < 2).trans_le hv
        have hv₁ := one_le_two.trans hv
        have hvV := ((mem_interiorChildren_iff hT₁ hs hsV).mp (hI hp)).2.2
        have hSS : Nat.primesBelow p ⊂ P := by
          rw [← prefix_filter_lt hP hpP]
          exact filter_ssubset.mpr ⟨p,hpP,lt_irrefl p⟩
        exact ih (Nat.primesBelow p) hSS ((Nat.cast_le.mpr hppr.two_le : (2:ℝ) ≤ p).trans
          (prime_le_child_length hT₁ hppr hv₁))
          ((div_le_self (zero_lt_one.trans hT₁).le (Nat.one_le_cast.mpr hppr.one_le)).trans hX) hv
          (by linarith only [hvV]) (by rw [child_cut_eq_prime hT₁ hppr hv₀]; exact prefixAt_strict p)
          (Nat.mul_pos hd hppr.pos) (hcop p hpR) a m (Model.child_length hlen p) hσ'
      have heex : (∑ p ∈ E, g p) ≤ exitSumConst * exitBudget h T :=
        exit_sum_le hT₁ hs hsV hE hd (fun p hp => hcop p (mem_filter.mp hp).1) hlen cert.width hw hσ'
      have hid : -σ * Model.gap σ h T P d a m =
          -σ * Model.gap σ h T (P.filter (· ≤ r)) d a m + ∑ p ∈ R, g p := by
        rw [Model.oriented_gap_buchstab hpr hc r]
        congr 1
        exact sum_congr rfl fun p hp => by rw [prefix_filter_lt hP (hchild p hp)]
      have hbudget := cert.budget hT hX hs hsV hw
      have hsplit : (∑ p ∈ I, g p) + ∑ p ∈ E, g p = ∑ p ∈ R, g p :=
        sum_filter_add_sum_filter_not R _ g
      linarith only [hid, hsplit, (signed_le_abs hσ).trans hseed, hbudget, hiex, heex]
    · exact (signed_le_abs hσ).trans ((crude_gap_le hT hs cert.width habs hP.1 hd hc hlen).trans
        (cert.bottom hT hX hs hsV (lt_of_not_ge hw)))

end
end Erdos970.Research.Brun.Edge
