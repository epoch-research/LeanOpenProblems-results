import Submission.BoseAsymptotic

/-!
# Bounding the normalized ratio and formal liminf/limsup

An independent, elementary counting bound on all unordered `r`-term sums
makes the normalized ratio bounded. This lets the previous lower estimates be
stated directly using `Filter.liminf` and `Filter.limsup` in `ℝ`.
-/

open Filter Finset Topology

namespace BoseCounting

/-- The exact multiset admissibility condition from `Erdos241.f`. -/
def IsBr (A : Finset ℕ) (r : ℕ) : Prop :=
  ∀ m n : Multiset ℕ, m.card = r → n.card = r →
    (∀ x ∈ m, x ∈ A) → (∀ x ∈ n, x ∈ A) →
    m.sum = n.sum → m = n

lemma empty_br (r : ℕ) : IsBr ∅ r := by
  intro m n _ _ hm hn _
  have em : m = 0 := by
    by_contra h
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
    simpa using hm x hx
  have en : n = 0 := by
    by_contra h
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
    simpa using hn x hx
  exact em.trans en.symm

/-- The finite supremum in the specification is attained. -/
lemma f_attained (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsBr A r ∧ A.card = Erdos241.f N r := by
  classical
  let C := (Icc 1 N).powerset.filter (fun A => IsBr A r)
  have hne : C.Nonempty := by
    refine ⟨∅, ?_⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), empty_br r⟩
  obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_sup C hne Finset.card
  rcases Finset.mem_filter.mp hA with ⟨hsub, hb⟩
  exact ⟨A, Finset.mem_powerset.mp hsub, hb, heq.symm⟩

/-- Every unordered `r`-tuple gives a distinct sum between 0 and `r*N`. -/
theorem unordered_sum_count {N r : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Icc 1 N) (hb : IsBr A r) :
    Nat.choose (A.card + r - 1) r ≤ r*N + 1 := by
  classical
  let T := {x : ℕ // x ∈ A}
  let S := Sym T r
  let ms : S → Multiset ℕ := fun z => (z : Multiset T).map Subtype.val
  have ms_card (z : S) : (ms z).card = r := by simp [ms]
  have ms_mem (z : S) : ∀ x ∈ ms z, x ∈ A := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact a.property
  let F : S → {x : ℕ // x ∈ Icc 0 (r*N)} := fun z => ⟨(ms z).sum, by
    have hu : (ms z).sum ≤ r*N := by
      have h := Multiset.sum_le_card_nsmul (ms z) N (by
        intro x hx
        exact (mem_Icc.mp (hsub (ms_mem z x hx))).2)
      simpa [ms_card, nsmul_eq_mul] using h
    exact mem_Icc.mpr ⟨Nat.zero_le _, hu⟩⟩
  have hFi : Function.Injective F := by
    intro x y hxy
    apply Sym.ext
    apply Multiset.map_injective Subtype.val_injective
    exact hb (ms x) (ms y) (ms_card x) (ms_card y) (ms_mem x) (ms_mem y)
      (congrArg Subtype.val hxy)
  have hcard := Fintype.card_le_of_injective F hFi
  simpa only [S, T, Sym.card_sym_eq_choose, Fintype.card_coe, Nat.card_Icc,
    Nat.sub_zero] using hcard

/-- Sharper interval counting: every `r`-term sum lies in `[r,r*N]`. -/
theorem unordered_sum_count_tight {N r : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Icc 1 N) (hb : IsBr A r) :
    Nat.choose (A.card + r - 1) r ≤ r*N + 1 - r := by
  classical
  let T := {x : ℕ // x ∈ A}
  let S := Sym T r
  let ms : S → Multiset ℕ := fun z => (z : Multiset T).map Subtype.val
  have ms_card (z : S) : (ms z).card = r := by simp [ms]
  have ms_mem (z : S) : ∀ x ∈ ms z, x ∈ A := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact a.property
  let F : S → {x : ℕ // x ∈ Icc r (r*N)} := fun z => ⟨(ms z).sum, by
    have hl : r ≤ (ms z).sum := by
      have h := Multiset.card_nsmul_le_sum (s := ms z) (a := 1) (by
        intro x hx
        exact (mem_Icc.mp (hsub (ms_mem z x hx))).1)
      simpa [ms_card] using h
    have hu : (ms z).sum ≤ r*N := by
      have h := Multiset.sum_le_card_nsmul (ms z) N (by
        intro x hx
        exact (mem_Icc.mp (hsub (ms_mem z x hx))).2)
      simpa [ms_card, nsmul_eq_mul] using h
    exact mem_Icc.mpr ⟨hl, hu⟩⟩
  have hFi : Function.Injective F := by
    intro x y hxy
    apply Sym.ext
    apply Multiset.map_injective Subtype.val_injective
    exact hb (ms x) (ms y) (ms_card x) (ms_card y) (ms_mem x) (ms_mem y)
      (congrArg Subtype.val hxy)
  have hcard := Fintype.card_le_of_injective F hFi
  simpa only [S, T, Sym.card_sym_eq_choose, Fintype.card_coe, Nat.card_Icc] using hcard

/-- The sharper count applies to the actual extremal function. -/
theorem f_choose_bound_tight (N r : ℕ) :
    Nat.choose (Erdos241.f N r + r - 1) r ≤ r*N + 1 - r := by
  obtain ⟨A, hsub, hb, hcard⟩ := f_attained N r
  simpa only [hcard] using unordered_sum_count_tight hsub hb

/-- The resulting counting bound for the actual supremum. -/
theorem f_choose_bound (N r : ℕ) :
    Nat.choose (Erdos241.f N r + r - 1) r ≤ r*N + 1 := by
  obtain ⟨A, hsub, hb, hcard⟩ := f_attained N r
  simpa only [hcard] using unordered_sum_count hsub hb

/-- Elementary polynomial growth bound, uniform in the exponent. -/
theorem f_power_bound {r : ℕ} (hr : 0 < r) (N : ℕ) :
    (Erdos241.f N r : ℝ)^r ≤ (r.factorial : ℝ) * ((r : ℝ)*(N : ℝ) + 1) := by
  let k := Erdos241.f N r
  have hs : (k + r - 1 + 1 - r : ℕ) = k := by omega
  have hlow := (Nat.pow_le_choose (α := ℝ) r (k + r - 1))
  rw [hs] at hlow
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hmul : (k : ℝ)^r ≤ ((k + r - 1).choose r : ℝ) * (r.factorial : ℝ) := by
    have h := (div_le_iff₀ hfac).mp hlow
    simpa only [Nat.cast_pow] using h
  have hhigh : ((k + r - 1).choose r : ℝ) ≤ (r : ℝ) * (N : ℝ) + 1 := by
    exact_mod_cast f_choose_bound N r
  dsimp only [k] at hmul hhigh
  calc
    (Erdos241.f N r : ℝ)^r ≤ ((Erdos241.f N r + r - 1).choose r : ℝ) *
        (r.factorial : ℝ) := hmul
    _ ≤ (r.factorial : ℝ) * ((r : ℝ)*(N : ℝ) + 1) := by
      nlinarith

/-- For each fixed `r`, the normalized ratio is eventually bounded above. -/
theorem eventually_ratio_bounded {r : ℕ} (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop,
      (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N ≤
        (r.factorial * (r+1) : ℕ) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  let C : ℕ := r.factorial * (r + 1)
  have hC : (C : ℝ) ≤ (C : ℝ)^r := by exact_mod_cast Nat.le_self_pow (by omega : r ≠ 0) C
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hupper : (Erdos241.f N r : ℝ)^r ≤ (C : ℝ) * (N : ℝ) := by
    have h := f_power_bound hr N
    dsimp [C]
    push_cast
    have hfac : (0 : ℝ) ≤ r.factorial := by positivity
    have hrnonneg : (0 : ℝ) ≤ r := by positivity
    nlinarith
  have hpow : (Erdos241.f N r : ℝ)^r ≤ ((C : ℝ) * BoseAsymptotic.scale r N)^r := by
    calc
      _ ≤ (C : ℝ) * (N : ℝ) := hupper
      _ ≤ (C : ℝ)^r * (N : ℝ) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = ((C : ℝ) * BoseAsymptotic.scale r N)^r := by
        rw [mul_pow, BoseAsymptotic.scale_pow r N (by omega)]
  have hscale : 0 < BoseAsymptotic.scale r N := BoseAsymptotic.scale_pos (by omega)
  have hroot : (Erdos241.f N r : ℝ) ≤ (C : ℝ) * BoseAsymptotic.scale r N := by
    apply (pow_le_pow_iff_left₀ (by positivity)
      (mul_nonneg (by positivity) hscale.le) (by omega : r ≠ 0)).mp
    exact hpow
  apply (div_le_iff₀ hscale).2
  simpa only [C, mul_comm] using hroot

/-- Explicit lower bound on the true real liminf, unconditional. -/
theorem liminf_ratio_ge_half {r : ℕ} (hr : 2 ≤ r) :
    (1 / 2 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop := by
  have hupper := eventually_ratio_bounded (r := r) (by omega)
  have hco : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) :=
    IsCoboundedUnder.of_frequently_le hupper.frequently
  apply le_liminf_of_le hco
  exact (BoseAsymptotic.eventually_ratio_gt_half hr).mono fun _ h => h.le

/-- Explicit lower bound on the true real limsup, unconditional. -/
theorem limsup_ratio_ge_one {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) ≤ Filter.limsup
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop := by
  have hupper := eventually_ratio_bounded (r := r) (by omega)
  have hb : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) :=
    isBoundedUnder_of_eventually_le hupper
  apply le_limsup_of_frequently_le _ hb
  exact (BoseAsymptotic.frequently_ratio_gt_one hr).mono fun _ h => h.le

/-- If the explicitly stated relative-prime-gap input is supplied, the real
liminf is at least 1. -/
theorem liminf_ratio_ge_one_of_prime_gaps (hgap : BoseAsymptotic.RelativePrimeGaps)
    {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop := by
  let L := Filter.liminf
    (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop
  have hupper := eventually_ratio_bounded (r := r) (by omega)
  have hco : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) :=
    IsCoboundedUnder.of_frequently_le hupper.frequently
  by_contra h
  have hL : L < 1 := lt_of_not_ge h
  let ε := (1 - L) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have he := BoseAsymptotic.eventually_ratio_one_of_prime_gaps hgap hr ε hε
  have hb : 1 - ε ≤ L := le_liminf_of_le hco he
  dsimp [ε] at hb
  linarith

#print axioms f_attained
#print axioms unordered_sum_count
#print axioms unordered_sum_count_tight
#print axioms f_choose_bound_tight
#print axioms f_choose_bound
#print axioms f_power_bound
#print axioms eventually_ratio_bounded
#print axioms liminf_ratio_ge_half
#print axioms limsup_ratio_ge_one
#print axioms liminf_ratio_ge_one_of_prime_gaps

end BoseCounting
