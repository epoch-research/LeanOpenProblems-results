import Submission.Extremal

/-!
# An elementary signed-sum bound for strong B₃ sets

Singletons and the canonical errors `a + b - c` (an unordered pair, with repetition,
from `A.erase c`) inject into the integer interval `[2 - N, 2 * N - 1]`.
This improves the elementary upper coefficient to `6^(1/3)`, not the conjectured
coefficient `1`. This module is independent of `Submission.Spec`.
-/

open Finset Filter

namespace Erdos241.SignedSums

open BoseChowla Extremal

private def pair {A : Finset ℕ} (c : A) (p : Sym ↥(A.erase c) 2) : Multiset ℕ :=
  p.val.map Subtype.val

private lemma pair_card {A : Finset ℕ} (c : A) (p : Sym ↥(A.erase c) 2) :
    (pair c p).card = 2 := by simp [pair]

private lemma pair_mem {A : Finset ℕ} (c : A) (p : Sym ↥(A.erase c) 2)
    {x : ℕ} (hx : x ∈ pair c p) : x ∈ A.erase c := by
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
  exact a.property

private abbrev Errors (A : Finset ℕ) := A ⊕ ((c : A) × Sym ↥(A.erase c) 2)

private def value {A : Finset ℕ} : Errors A → ℤ
  | .inl a => a.val
  | .inr ⟨c, p⟩ => (pair c p).sum - (c.val : ℤ)

private lemma value_injective {A : Finset ℕ} (hB : StrongB3 A) :
    Function.Injective (value (A := A)) := by
  have hmem (c : A) (p : Sym ↥(A.erase c) 2) : ∀ x ∈ pair c p, x ∈ A :=
    fun _ hx => mem_of_mem_erase (pair_mem c p hx)
  have hnot (c : A) (p : Sym ↥(A.erase c) 2) : c.val ∉ pair c p :=
    fun hx => (mem_erase.mp (pair_mem c p hx)).1 rfl
  have hmix (a c : A) (p : Sym ↥(A.erase c) 2) :
      (a.val : ℤ) ≠ (pair c p).sum - (c.val : ℤ) := by
    intro heq
    have hs : (pair c p).sum = a.val + c.val := by omega
    have hm := hB (a.val ::ₘ pair c p) (a.val ::ₘ a.val ::ₘ c.val ::ₘ 0)
      (by simp [pair_card]) (by simp)
      (by simpa only [Multiset.mem_cons, forall_eq_or_imp] using And.intro a.property (hmem c p))
      (by simp [a.property, c.property]) (by simp [hs])
    have hp := (Multiset.cons_inj_right a.val).mp hm
    exact hnot c p (by rw [hp]; simp)
  intro x y h
  rcases x with a | ⟨c, p⟩ <;> rcases y with b | ⟨d, q⟩
  · exact congrArg Sum.inl (Subtype.ext (Int.ofNat_inj.mp h))
  · exact False.elim (hmix a d q h)
  · exact False.elim (hmix b c p h.symm)
  · have hs : d.val + (pair c p).sum = c.val + (pair d q).sum := by
      change (pair c p).sum - (c.val : ℤ) = (pair d q).sum - (d.val : ℤ) at h
      omega
    have hm := hB (d.val ::ₘ pair c p) (c.val ::ₘ pair d q)
      (by simp [pair_card]) (by simp [pair_card])
      (by simpa only [Multiset.mem_cons, forall_eq_or_imp] using And.intro d.property (hmem c p))
      (by simpa only [Multiset.mem_cons, forall_eq_or_imp] using And.intro c.property (hmem d q))
      (by simpa using hs)
    have hcd : c = d := by
      apply Subtype.ext
      have hc : c.val ∈ d.val ::ₘ pair c p := by rw [hm]; simp
      exact (Multiset.mem_cons.mp hc).resolve_right (hnot c p)
    subst d
    have hpq : p = q := Sym.ext (Multiset.map_injective Subtype.val_injective
      ((Multiset.cons_inj_right c.val).mp hm))
    subst q
    rfl

/-- The exact count of canonical signed errors in their integer interval. -/
theorem signed_count_bound {N : ℕ} {A : Finset ℕ} (hN : 1 ≤ N)
    (hsub : A ⊆ Icc 1 N) (hB : StrongB3 A) :
    A.card + A.card * A.card.choose 2 ≤ 3 * N - 2 := by
  classical
  have hbound (e : Errors A) : value e ∈ Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1) := by
    apply mem_Icc.mpr
    rcases e with a | ⟨c, p⟩
    · have ha := mem_Icc.mp (hsub a.property)
      dsimp [value]
      omega
    · have hc := mem_Icc.mp (hsub c.property)
      have hlo := Multiset.card_nsmul_le_sum (s := pair c p) (a := 1)
        (fun x hx => (mem_Icc.mp (hsub (mem_of_mem_erase (pair_mem c p hx)))).1)
      have hhi := Multiset.sum_le_card_nsmul (pair c p) N
        (fun x hx => (mem_Icc.mp (hsub (mem_of_mem_erase (pair_mem c p hx)))).2)
      simp only [pair_card, nsmul_eq_mul] at hlo hhi
      dsimp [value]
      omega
  let g : Errors A → ↥(Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1)) :=
    fun e => ⟨value e, hbound e⟩
  have hinj : Function.Injective g := fun _ _ heq =>
    value_injective hB (congrArg Subtype.val heq)
  have hcard (c : A) : Fintype.card (Sym ↥(A.erase c) 2) = A.card.choose 2 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_coe, card_erase_of_mem c.property]
    congr 1
    have := card_pos.mpr ⟨c.val, c.property⟩
    omega
  have h := Fintype.card_le_of_injective g hinj
  simp only [Errors, Fintype.card_sum, Fintype.card_sigma, hcard, sum_const,
    card_univ, Fintype.card_coe, smul_eq_mul, Int.card_Icc] at h
  have hlen : (2 * (N : ℤ) - 1 + 1 - (2 - (N : ℤ))).toNat = 3 * N - 2 := by omega
  rwa [hlen] at h

/-- A real-polynomial form of the signed-error count. -/
theorem card_polynomial_bound {N : ℕ} {A : Finset ℕ} (hN : 1 ≤ N)
    (hsub : A ⊆ Icc 1 N) (hB : StrongB3 A) :
    (A.card : ℝ) ^ 3 - (A.card : ℝ) ^ 2 + 2 * A.card ≤ 6 * (N : ℝ) - 4 := by
  have h := signed_count_bound hN hsub hB
  have hn : 2 ≤ 3 * N := by omega
  have hr : (A.card : ℝ) + A.card * (A.card.choose 2 : ℝ) ≤ 3 * (N : ℝ) - 2 := by
    exact_mod_cast h
  rw [Nat.cast_choose_two] at hr
  nlinarith

/-- A convenient cubic consequence, with subtraction in `ℝ`. -/
theorem card_sub_one_cube_le {N : ℕ} {A : Finset ℕ} (hN : 1 ≤ N)
    (hsub : A ⊆ Icc 1 N) (hB : StrongB3 A) :
    ((A.card : ℝ) - 1) ^ 3 ≤ 6 * (N : ℝ) := by
  have h := card_polynomial_bound hN hsub hB
  nlinarith [sq_nonneg ((A.card : ℝ) - 1)]

/-- The exact signed-error bound for the attained extremal cardinality. -/
theorem maxCard_signed_count_bound {N : ℕ} (hN : 1 ≤ N) :
    maxCard N + maxCard N * (maxCard N).choose 2 ≤ 3 * N - 2 := by
  obtain ⟨A, hsub, hB, hcard⟩ := maxCard_attained N
  rw [hcard]
  exact signed_count_bound hN hsub hB

/-- The polynomial upper bound for the extremal cardinality. -/
theorem maxCard_polynomial_bound {N : ℕ} (hN : 1 ≤ N) :
    (maxCard N : ℝ) ^ 3 - (maxCard N : ℝ) ^ 2 + 2 * maxCard N ≤ 6 * (N : ℝ) - 4 := by
  obtain ⟨A, hsub, hB, hcard⟩ := maxCard_attained N
  rw [hcard]
  exact card_polynomial_bound hN hsub hB

/-- The shifted cubic bound for the extremal cardinality. -/
theorem maxCard_sub_one_cube_le {N : ℕ} (hN : 1 ≤ N) :
    ((maxCard N : ℝ) - 1) ^ 3 ≤ 6 * (N : ℝ) := by
  obtain ⟨A, hsub, hB, hcard⟩ := maxCard_attained N
  rw [hcard]
  exact card_sub_one_cube_le hN hsub hB

/-- An explicit cube-root upper bound; its leading coefficient is not sharp. -/
theorem maxCard_le_root_add_one {N : ℕ} (hN : 1 ≤ N) :
    (maxCard N : ℝ) ≤ (6 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
  have hr : ((6 * (N : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 = 6 * (N : ℝ) := by
    simpa using
      Real.rpow_inv_natCast_pow (by positivity : 0 ≤ 6 * (N : ℝ)) (by decide : 3 ≠ 0)
  have h : (maxCard N : ℝ) - 1 ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 3) := by
    apply (show Odd (3 : ℕ) by decide).pow_le_pow.mp
    rw [hr]
    exact maxCard_sub_one_cube_le hN
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg N)] at h
  linarith

/-- The finite ratio estimate, including its vanishing error term. -/
theorem maxCard_ratio_le {N : ℕ} (hN : 1 ≤ N) :
    (maxCard N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤
      (6 : ℝ) ^ ((1 : ℝ) / 3) + 1 / (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hp : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  calc
    _ ≤ ((6 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) + 1) /
        (N : ℝ) ^ ((1 : ℝ) / 3) := div_le_div_of_nonneg_right (maxCard_le_root_add_one hN) hp.le
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hp.ne']

/-- An eventual upper coefficient `6^(1/3)`, not the conjectured coefficient `1`. -/
theorem eventually_ratio_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (maxCard N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤
      (6 : ℝ) ^ ((1 : ℝ) / 3) + ε := by
  have ht : Tendsto (fun N : ℕ => 1 / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop (nhds 0) := by
    simpa only [one_div] using!
      ((tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.mp ht).2 ε hε] with N hN hεN
  exact (maxCard_ratio_le hN).trans (by linarith)

end Erdos241.SignedSums
