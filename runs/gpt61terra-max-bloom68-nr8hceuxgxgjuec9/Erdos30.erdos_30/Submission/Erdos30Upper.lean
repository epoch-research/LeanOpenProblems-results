import FormalConjecturesUtil
import Mathlib.Combinatorics.Additive.Energy

/-!
# An unconditional upper bound for Erdős problem 30

The proofs use mathlib together with the definitions of `IsSidon` and
`Finset.maxSidonSubsetCard`.  They do not import `Submission.Spec` or use
either conjectural assertion there.  The main combinatorial input is a
sliding-window/additive-energy inequality.
-/

namespace Erdos30Upper

open scoped Pointwise

/-- A Sidon set has at most one ordered representation of each nonzero difference. -/
lemma sidon_difference_unique {A : Finset ℕ} (hA : IsSidon (A : Set ℕ))
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a + d = c + b) : a = c ∧ b = d := by
  rcases hA a ha c hc d hd b hb heq with h | h
  · exact ⟨h.1, h.2.symm⟩
  · exact (hab h.1).elim

/-- Energy of a Sidon set against any set of shifts.  Diagonal shift pairs
contribute `|A| |T|`; each off-diagonal shift pair contributes at most once. -/
theorem sidon_addEnergy_le (A T : Finset ℕ) (hA : IsSidon (A : Set ℕ)) :
    Finset.addEnergy A T ≤ A.card * T.card + T.card * (T.card - 1) := by
  classical
  let Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (((A ×ˢ A) ×ˢ (T ×ˢ T)).filter fun z => z.1.1 + z.2.1 = z.1.2 + z.2.2)
  let D := Q.filter (fun z => z.2.1 = z.2.2)
  let O := Q.filter (fun z => ¬ z.2.1 = z.2.2)
  have hsplit : Q.card = D.card + O.card := by
    dsimp [D, O]
    exact (Finset.card_filter_add_card_filter_not (s := Q) _).symm
  have hdiag : D.card ≤ A.card * T.card := by
    rw [← Finset.card_product A T]
    apply Finset.card_le_card_of_injOn (fun z => (z.1.1, z.2.1))
    · intro z hz
      rcases z with ⟨⟨a, b⟩, ⟨s, t⟩⟩
      simp only [Finset.mem_coe, D, Q, Finset.mem_filter, Finset.mem_product] at hz
      simp only [Finset.mem_coe, Finset.mem_product]
      exact ⟨hz.1.1.1.1, hz.1.1.2.1⟩
    · intro x hx y hy hxy
      rcases x with ⟨⟨a, b⟩, ⟨s, t⟩⟩
      rcases y with ⟨⟨c, d⟩, ⟨u, v⟩⟩
      simp only [Finset.mem_coe, D, Q, Finset.mem_filter, Finset.mem_product] at hx hy
      simp only [Prod.mk.injEq] at hxy ⊢
      have hab : a = b := by omega
      have hcd : c = d := by omega
      exact ⟨⟨hxy.1, by omega⟩, ⟨hxy.2, by omega⟩⟩
  have hoff : O.card ≤ T.card * (T.card - 1) := by
    have hoff' : O.card ≤ T.offDiag.card := by
      apply Finset.card_le_card_of_injOn (fun z => z.2)
      · intro z hz
        rcases z with ⟨⟨a, b⟩, ⟨s, t⟩⟩
        simp only [Finset.mem_coe, O, Q, Finset.mem_filter, Finset.mem_product] at hz
        simp only [Finset.mem_coe, Finset.mem_offDiag]
        exact ⟨hz.1.1.2.1, hz.1.1.2.2, hz.2⟩
      · intro x hx y hy hxy
        rcases x with ⟨⟨a, b⟩, ⟨s, t⟩⟩
        rcases y with ⟨⟨c, d⟩, ⟨u, v⟩⟩
        simp only [Finset.mem_coe, O, Q, Finset.mem_filter, Finset.mem_product] at hx hy
        simp only [Prod.mk.injEq] at hxy ⊢
        have hab : a ≠ b := by omega
        have heq : a + d = c + b := by omega
        have he := sidon_difference_unique hA hx.1.1.1.1 hx.1.1.1.2
          hy.1.1.1.1 hy.1.1.1.2 hab heq
        exact ⟨⟨he.1, he.2⟩, hxy⟩
    simpa only [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one] using hoff'
  change Q.card ≤ _
  omega

/-- Sliding-window inequality.  For a Sidon subset of `[1,N]`, and a
positive window length `t`, Cauchy–Schwarz and the energy bound give
`|A|² t ≤ (N+t-1)(|A|+t-1)`. -/
theorem sidon_window_inequality {A : Finset ℕ} {N t : ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hA : IsSidon (A : Set ℕ)) (ht : 0 < t) :
    A.card ^ 2 * t ≤ (N + t - 1) * (A.card + t - 1) := by
  classical
  let U : Finset ℕ := Finset.Ico 1 (N + t)
  have hcover : ∀ z ∈ A ×ˢ Finset.range t, z.1 + z.2 ∈ U := by
    intro z hz
    obtain ⟨ha, hs⟩ := Finset.mem_product.mp hz
    have ha' := Finset.mem_Icc.mp (hsub ha)
    have hs' := Finset.mem_range.mp hs
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hfilter : ((A ×ˢ Finset.range t).filter (fun z => z.1 + z.2 ∈ U)) =
      A ×ˢ Finset.range t := Finset.filter_eq_self.mpr hcover
  have hcs := Finset.card_sq_le_card_mul_addEnergy A (Finset.range t) U
  rw [hfilter, Finset.card_product, Finset.card_range] at hcs
  have hU : U.card = N + t - 1 := Nat.card_Ico 1 (N + t)
  rw [hU] at hcs
  have henergy := sidon_addEnergy_le A (Finset.range t) hA
  simp only [Finset.card_range] at henergy
  have hcount : (A.card * t) ^ 2 ≤ (N + t - 1) *
      (A.card * t + t * (t - 1)) :=
    hcs.trans (Nat.mul_le_mul_left _ henergy)
  have heq : A.card * t + t * (t - 1) = (A.card + t - 1) * t := by
    rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one]
    have hle : t ≤ t * t := by nlinarith
    omega
  rw [heq] at hcount
  have hcancel : (A.card ^ 2 * t) * t ≤
      ((N + t - 1) * (A.card + t - 1)) * t := by
    calc
      _ = (A.card * t) ^ 2 := by ring
      _ ≤ (N + t - 1) * ((A.card + t - 1) * t) := hcount
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hcancel ht

/-- The maximum in the definition of `maxSidonSubsetCard` is attained. -/
lemma exists_max_sidon_subset (B : Finset ℕ) :
    ∃ A : Finset ℕ, A ⊆ B ∧ IsSidon (A : Set ℕ) ∧
      A.card = Finset.maxSidonSubsetCard B := by
  classical
  let C : Finset (Finset ℕ) := B.powerset.filter (fun A => IsSidon (A : Set ℕ))
  have hne : C.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [C, IsSidon]
  obtain ⟨A, hmem, hmax⟩ := Finset.exists_mem_eq_sup C hne Finset.card
  have hmem' := Finset.mem_filter.mp hmem
  refine ⟨A, Finset.mem_powerset.mp hmem'.1, hmem'.2, ?_⟩
  exact hmax.symm

/-- The window inequality for the maximum Sidon-subset cardinality itself. -/
theorem maxSidon_window_inequality (N t : ℕ) (ht : 0 < t) :
    (Finset.maxSidonSubsetCard (Finset.Icc 1 N)) ^ 2 * t ≤
      (N + t - 1) * (Finset.maxSidonSubsetCard (Finset.Icc 1 N) + t - 1) := by
  obtain ⟨A, hsub, hsidon, hcard⟩ := exists_max_sidon_subset (Finset.Icc 1 N)
  simpa only [hcard] using sidon_window_inequality hsub hsidon ht

/-- The elementary optimization needed for the window bound.  Here `x` is
`N^(1/4)` and `t` is the rounded-up value of `x^3`. -/
lemma window_optimization {x k t : ℝ} (hx : 1 ≤ x)
    (htlo : x ^ 3 ≤ t) (hthi : t ≤ x ^ 3 + 1)
    (hwindow : k ^ 2 * t ≤ (x ^ 4 + t - 1) * (k + t - 1)) :
    k ≤ x ^ 2 + x + 1 / 2 := by
  let e : ℝ := t - x ^ 3
  let B : ℝ := x ^ 2 + x + 1 / 2
  have he0 : 0 ≤ e := by dsimp [e]; linarith
  have he1 : e ≤ 1 := by dsimp [e]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have htd : 0 < t := by
    have : 0 < x ^ 3 := by positivity
    linarith
  have hpiece : 0 ≤ e * (x ^ 2 - e) := by
    exact mul_nonneg he0 (by linarith)
  have hpoly_nonneg : 0 ≤ e * (x ^ 2 - e) + (7 / 4 : ℝ) * e +
      (1 / 2 : ℝ) * x ^ 4 + (7 / 4 : ℝ) * x ^ 3 + x ^ 2 + x - 1 / 2 := by
    have h3 : 0 ≤ x ^ 3 := by positivity
    have h4 : 0 ≤ x ^ 4 := by positivity
    nlinarith
  have hpoly : 0 ≤ B ^ 2 * t - (x ^ 4 + t - 1) * (B + t - 1) := by
    have hid : B ^ 2 * t - (x ^ 4 + t - 1) * (B + t - 1) =
        e * (x ^ 2 - e) + (7 / 4 : ℝ) * e +
          (1 / 2 : ℝ) * x ^ 4 + (7 / 4 : ℝ) * x ^ 3 + x ^ 2 + x - 1 / 2 := by
      dsimp [B, e]
      ring
    rw [hid]
    exact hpoly_nonneg
  have hB : x + 1 ≤ B := by dsimp [B]; linarith
  have htx : x ^ 4 ≤ t * x := by
    have h := mul_le_mul_of_nonneg_right htlo hx0
    nlinarith
  have htb : x ^ 4 + t - 1 ≤ t * B := by
    have h := mul_nonneg (le_of_lt htd) (sub_nonneg.mpr hB)
    nlinarith
  by_contra hcontr
  have hlt : B < k := by dsimp [B] at hcontr ⊢; linarith
  have hkpos : 0 < k := by dsimp [B] at hlt; nlinarith
  have hfactor : 0 < t * (k + B) - (x ^ 4 + t - 1) := by
    have h := mul_pos htd hkpos
    nlinarith
  have hprod := mul_pos (sub_pos.mpr hlt) hfactor
  have hid : (k - B) * (t * (k + B) - (x ^ 4 + t - 1)) =
      (k ^ 2 * t - (x ^ 4 + t - 1) * (k + t - 1)) -
      (B ^ 2 * t - (x ^ 4 + t - 1) * (B + t - 1)) := by ring
  rw [hid] at hprod
  linarith

/-- An unconditional Lindström-type upper bound, valid for every `N`:
`h(N) ≤ √N + N^(1/4) + 1/2`. -/
theorem maxSidon_le_sqrt_add_fourth_root (N : ℕ) :
    (Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℝ) ≤
      Real.sqrt (N : ℝ) + Real.sqrt (Real.sqrt (N : ℝ)) + 1 / 2 := by
  by_cases hN : N = 0
  · subst N
    have hzero : Finset.maxSidonSubsetCard (∅ : Finset ℕ) = 0 := by
      simp [Finset.maxSidonSubsetCard, IsSidon]
    simp [hzero]
  · have hn1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    let x : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn1
    have hroot1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      simpa using Real.sqrt_le_sqrt hN1
    have hx1 : 1 ≤ x := by
      dsimp [x]
      simpa using Real.sqrt_le_sqrt hroot1
    have hxpos : 0 < x := by linarith
    let t : ℕ := ⌈x ^ 3⌉₊
    have htpos : 0 < t := by
      dsimp [t]
      apply Nat.ceil_pos.mpr
      positivity
    have htlo : x ^ 3 ≤ (t : ℝ) := by
      dsimp [t]
      exact Nat.le_ceil _
    have hthi : (t : ℝ) ≤ x ^ 3 + 1 := by
      dsimp [t]
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ x ^ 3)).le
    let H := Finset.maxSidonSubsetCard (Finset.Icc 1 N)
    have hw : H ^ 2 * t ≤ (N + t - 1) * (H + t - 1) :=
      maxSidon_window_inequality N t htpos
    have hnsub : 1 ≤ N + t := by omega
    have hhsub : 1 ≤ H + t := by omega
    have hwreal : (H : ℝ) ^ 2 * (t : ℝ) ≤
        ((N : ℝ) + (t : ℝ) - 1) * ((H : ℝ) + (t : ℝ) - 1) := by
      have hcast : ((H ^ 2 * t : ℕ) : ℝ) ≤
          (((N + t - 1) * (H + t - 1) : ℕ) : ℝ) := by exact_mod_cast hw
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hnsub,
        Nat.cast_sub hhsub, Nat.cast_add, Nat.cast_one] using hcast
    have hx2 : x ^ 2 = Real.sqrt (N : ℝ) := by
      dsimp [x]
      exact Real.sq_sqrt (Real.sqrt_nonneg _)
    have hx4 : x ^ 4 = (N : ℝ) := by
      calc
        x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [hx2]
        _ = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    have hopt : (H : ℝ) ≤ x ^ 2 + x + 1 / 2 :=
      window_optimization hx1 htlo hthi (by simpa only [hx4] using hwreal)
    change (H : ℝ) ≤ Real.sqrt (N : ℝ) + x + 1 / 2
    rw [← hx2]
    exact hopt

/-- The same upper bound with the fourth root written as a real power. -/
theorem maxSidon_le_sqrt_add_rpow (N : ℕ) :
    (Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℝ) ≤
      Real.sqrt (N : ℝ) + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 / 2 := by
  have hfourth : Real.sqrt (Real.sqrt (N : ℝ)) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    norm_num
  simpa only [hfourth] using maxSidon_le_sqrt_add_fourth_root N

/-- The same bound applies to every Sidon set in `[1,N]`, not just a
maximizing one. -/
theorem sidon_card_le_sqrt_add_fourth_root {A : Finset ℕ} {N : ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hA : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ Real.sqrt (N : ℝ) + Real.sqrt (Real.sqrt (N : ℝ)) + 1 / 2 := by
  have hmax : A.card ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 N) := by
    unfold Finset.maxSidonSubsetCard
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hA⟩)
  exact (show (A.card : ℝ) ≤ (Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℝ) by
    exact_mod_cast hmax).trans (maxSidon_le_sqrt_add_fourth_root N)

/-- A fully natural-number corollary, involving only integer square roots. -/
theorem maxSidon_le_nat_sqrt (N : ℕ) :
    Finset.maxSidonSubsetCard (Finset.Icc 1 N) ≤
      Nat.sqrt N + Nat.sqrt (Nat.sqrt N) + 2 := by
  have hr : Real.sqrt (N : ℝ) < (Nat.sqrt N : ℝ) + 1 :=
    Real.real_sqrt_lt_nat_sqrt_succ
  have hn : Nat.sqrt N + 1 ≤ (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := by
    simpa only [Nat.succ_eq_add_one] using
      Nat.succ_le_of_lt (Nat.lt_succ_sqrt' (Nat.sqrt N))
  have hnr : (Nat.sqrt N : ℝ) + 1 ≤ ((Nat.sqrt (Nat.sqrt N) : ℝ) + 1) ^ 2 := by
    exact_mod_cast hn
  have hx2 : (Real.sqrt (Real.sqrt (N : ℝ))) ^ 2 = Real.sqrt (N : ℝ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hx0 := Real.sqrt_nonneg (Real.sqrt (N : ℝ))
  have hx : Real.sqrt (Real.sqrt (N : ℝ)) < (Nat.sqrt (Nat.sqrt N) : ℝ) + 1 := by
    have hq : (0 : ℝ) ≤ (Nat.sqrt (Nat.sqrt N) : ℝ) := by positivity
    nlinarith
  have hm := maxSidon_le_sqrt_add_fourth_root N
  by_contra hcontr
  have hn' : Nat.sqrt N + Nat.sqrt (Nat.sqrt N) + 3 ≤
      Finset.maxSidonSubsetCard (Finset.Icc 1 N) := by omega
  have hr' : (Nat.sqrt N : ℝ) + (Nat.sqrt (Nat.sqrt N) : ℝ) + 3 ≤
      (Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℝ) := by exact_mod_cast hn'
  linarith

end Erdos30Upper
