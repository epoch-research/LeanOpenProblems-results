import Submission.Cofinal

/-! # From cofinal row avoidance to the root limit for van der Waerden numbers -/

namespace VDW

open Filter

namespace Bridge

/-- Endpoints at which every interval coloring has a monochromatic `k`-term AP. -/
private def guarantee (r k : ℕ) : Set ℕ :=
  {M | ∀ coloring : Finset.Icc 1 M → Fin r, ContainsMonoAPofLength coloring k}

private theorem ap_eq_range (a d k : ℕ) :
    {x : ℕ | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < (k : ℕ∞), a + n • d = x} =
    Set.range (fun i : Fin k ↦ a + i.val * d) := by
  ext x
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨⟨n, by exact_mod_cast hn⟩, by simpa [nsmul_eq_mul] using h⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, by exact_mod_cast i.isLt, by simp⟩

private theorem ap_range_iff {k : ℕ} (hk : 2 ≤ k) {s : Set ℕ} :
    s.IsAPOfLength k ↔ ∃ a d : ℕ, 0 < d ∧ s = Set.range (fun i : Fin k ↦ a + i.val * d) := by
  constructor
  · rintro ⟨a, d, hc, he⟩
    refine ⟨a, d, ?_, he.trans (ap_eq_range a d k)⟩
    by_contra! hd
    obtain rfl : d = 0 := by omega
    have : NeZero k := ⟨by omega⟩
    have h₁ : s = {a} := by simpa using he.trans (ap_eq_range a 0 k)
    rw [h₁] at hc
    have h₂ : (1 : ℕ∞) = (k : ℕ∞) := by simpa using hc
    have : 1 = k := by exact_mod_cast h₂
    omega
  · rintro ⟨a, d, hd, rfl⟩
    refine ⟨a, d, ?_, (ap_eq_range a d k).symm⟩
    have hi : Function.Injective (fun i : Fin k ↦ a + i.val * d) :=
      fun i j h ↦ Fin.ext (Nat.mul_right_cancel hd (Nat.add_left_cancel h))
    rw [← ENat.card_congr (Equiv.ofInjective _ hi), ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- Standard witness: an increasing arithmetic progression contained in the domain, all one color. -/
private def ParamMono {M : Set ℕ} {κ : Type} (col : M → κ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∃ (pt : Fin k → M) (c : κ),
  (∀ i, (pt i : ℕ) = a + i.val * d) ∧ ∀ i, col (pt i) = c

private theorem mono_iff {M : Set ℕ} {κ : Type} [Finite κ] (col : M → κ) (k : ℕ) (hk : 2 ≤ k) :
    ContainsMonoAPofLength col k ↔ ParamMono col k := by
  constructor
  · rintro ⟨c, ap, hap, hc⟩
    obtain ⟨a, d, hd, he⟩ := (ap_range_iff hk).mp hap
    have hex (i : Fin k) : ∃ m ∈ ap, (m : ℕ) = a + i.val * d := by
      change a + i.val * d ∈ Subtype.val '' ap
      rw [he]
      exact ⟨i, rfl⟩
    choose pt hp hval using hex
    exact ⟨a, d, hd, pt, c, hval, fun i ↦ hc _ (hp i)⟩
  · rintro ⟨a, d, hd, pt, c, hval, hc⟩
    refine ⟨c, Set.range pt, (ap_range_iff hk).mpr ⟨a, d, hd, ?_⟩, ?_⟩
    · rw [← Set.range_comp']
      exact congrArg Set.range (funext hval)
    · rintro _ ⟨i, rfl⟩
      exact hc i

/-- Projecting a combinatorial line by the sum of the coordinates produces
an AP with positive step (the number of variable coordinates). -/
private theorem hj_bound {k r : ℕ} (hk : 2 ≤ k) (ι : Type) [Fintype ι]
    (hHJ : ∀ C : (ι → Fin k) → Fin r, ∃ l : Combinatorics.Line (Fin k) ι, l.IsMono C) :
    1 + Fintype.card ι * (k-1) ∈ guarantee r k := by
  classical
  intro col
  let P (v : ι → Fin k) : Finset.Icc 1 (1 + Fintype.card ι * (k-1)) :=
    ⟨1 + ∑ i, (v i).val, Finset.mem_Icc.mpr ⟨by omega, by
      refine Nat.add_le_add_left ?_ 1
      calc
        (∑ i, (v i).val) ≤ ∑ _i : ι, (k-1) := Finset.sum_le_sum fun i _ => by have := (v i).isLt; omega
        _ = Fintype.card ι * (k-1) := by simp⟩⟩
  obtain ⟨l, m, hm⟩ := hHJ (fun v ↦ col (P v))
  let s : Finset ι := Finset.univ.filter (fun i ↦ l.idxFun i = none)
  let b := ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0
  have hsum (t : Fin k) : (∑ i : ι, (l t i).val) = s.card * t.val + b := by
    rw [← Finset.sum_add_sum_compl s (fun i ↦ (l t i).val)]
    congr 1
    · apply Finset.sum_const_nat
      intro i hi
      have h : l.idxFun i = none := by simpa [s] using hi
      simp [h]
    · apply Finset.sum_congr rfl
      intro i hi
      have h : l.idxFun i ≠ none := by simpa [s] using hi
      cases h' : l.idxFun i with
      | none => exact (h h').elim
      | some y => simp [h']
  apply (mono_iff col k hk).mpr
  refine ⟨1 + b, s.card, Finset.card_pos.mpr ?_, fun t ↦ P (l t), m, ?_, hm⟩
  · obtain ⟨i, hi⟩ := l.proper
    exact ⟨i, by simpa [s] using hi⟩
  · intro t
    change 1 + (∑ j : ι, (l t j).val) = _
    rw [hsum]; ac_rfl

private theorem guarantee_nonempty {k r : ℕ} (hk : 2 ≤ k) : (guarantee r k).Nonempty := by
  obtain ⟨ι, hι, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  exact ⟨_, hj_bound hk ι hHJ⟩

/-- On any longer AP, the first `K n` points give a row after shifting by `-1`.
Thus even the least guaranteeing endpoint for length `k` must exceed `N C n`. -/
private theorem endpoint_lt_of_row_avoid {C n k : ℕ} (hk : 2 ≤ k) (hl : K n ≤ k)
    (col : Fin (N C n) → Bool)
    (hcol : ∀ v : Row C n, ∃ i j : Fin (K n), col (point C n v i) ≠ col (point C n v j)) :
    N C n < sInf (guarantee 2 k) := by
  by_contra! hsmall
  let M := sInf (guarantee 2 k)
  have hM : M ≤ N C n := hsmall
  let shift (x : Finset.Icc 1 M) : Fin (N C n) :=
    ⟨x.val - 1, by obtain ⟨_, _⟩ := Finset.mem_Icc.mp x.property; omega⟩
  let chi (x : Finset.Icc 1 M) : Fin 2 := finTwoEquiv.symm (col (shift x))
  have hmem : M ∈ guarantee 2 k := Nat.sInf_mem (guarantee_nonempty hk)
  obtain ⟨a, d, hd, pt, c, hval, hc⟩ := (mono_iff chi k hk).mp (hmem chi)
  have hbounds (i : Fin k) : 1 ≤ a + i.val * d ∧ a + i.val * d ≤ M := by
    rw [← hval i]
    exact Finset.mem_Icc.mp (pt i).property
  have ha : 1 ≤ a ∧ a ≤ M := by simpa using hbounds ⟨0, by omega⟩
  have had : a + d ≤ M := by simpa using (hbounds ⟨1, by omega⟩).2
  have hlast : a + (K n - 1) * d ≤ M := (hbounds ⟨K n - 1, by omega⟩).2
  let r : Row C n := ⟨(⟨a - 1, by omega⟩, ⟨d, by omega⟩), hd, by
    change a - 1 + (K n - 1) * d < N C n
    omega⟩
  have hpt (i : Fin (K n)) : point C n r i = shift (pt (i.castLE hl)) := by
    apply Fin.ext
    change a - 1 + i.val * d = (pt (i.castLE hl)).val - 1
    rw [hval]
    exact (Nat.sub_add_comm ha.1).symm
  obtain ⟨i, j, hij⟩ := hcol r
  apply hij
  rw [hpt, hpt]
  exact finTwoEquiv.symm.injective ((hc (i.castLE hl)).trans (hc (j.castLE hl)).symm)

/-- Interpolate between successive sixtieth powers, compensating for their ratio
by applying the cofinal construction at the fixed base `A ^ (2 ^ 60)`. -/
private theorem eventually_pow_le (h : CofinalAvoid) {A : ℕ} (hA : 2 ≤ A) :
    ∀ᶠ k : ℕ in atTop, A ^ k ≤ sInf (guarantee 2 k) := by
  let C := A ^ (2 ^ 60 : ℕ)
  have hC : 2 ≤ C := hA.trans (Nat.le_self_pow (by positivity) A)
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp (h C hC)
  refine eventually_atTop.mpr ⟨(max n₀ 2) ^ 60, fun k hk ↦ ?_⟩
  let n := Nat.nthRoot 60 k
  have hn : max n₀ 2 ≤ n := (Nat.le_nthRoot_iff (by decide : 60 ≠ 0)).mpr hk
  have hn₂ : 2 ≤ n := (le_max_right _ _).trans hn
  have hnk : K n ≤ k := Nat.pow_nthRoot_le (.inl (by decide : 60 ≠ 0))
  have hk₂ : 2 ≤ k := hn₂.trans ((Nat.le_self_pow (by decide : 60 ≠ 0) n).trans hnk)
  obtain ⟨col, hcol⟩ := h₀ n ((le_max_left _ _).trans hn)
  have hub : k < (n + 1) ^ 60 :=
    (Nat.nthRoot_lt_iff (by decide : 60 ≠ 0)).mp (Nat.lt_succ_self n)
  calc
    A ^ k ≤ A ^ ((2 * n) ^ 60) := Nat.pow_le_pow_right (by omega)
      (hub.le.trans (Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 * n) _))
    _ = N C n := by rw [mul_pow, pow_mul]
    _ ≤ sInf (guarantee 2 k) := (endpoint_lt_of_row_avoid hk₂ hnk col hcol).le

end Bridge

/-- The cofinal row-avoiding colorings force the `k`th root of the van der Waerden
number to eventually exceed every fixed real bound. -/
theorem root_limit_of_cofinal (h : CofinalAvoid) :
    Filter.Tendsto (fun k : ℕ =>
      ((sInf {N : ℕ | ∀ coloring : Finset.Icc 1 N → Fin 2,
        ContainsMonoAPofLength coloring k} : ℕ) : ℝ) ^ (1 / (k : ℝ))) Filter.atTop Filter.atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨a, ha⟩ := exists_nat_ge b
  let A := max a 2
  have haA : a ≤ A := le_max_left _ _
  filter_upwards [Bridge.eventually_pow_le h (show 2 ≤ A from le_max_right _ _),
    eventually_ge_atTop 1] with k hpow hk
  refine ha.trans ((Nat.cast_le.mpr haA).trans ?_)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg A) (Nat.cast_nonneg _) hkpos,
    Real.rpow_natCast]
  exact_mod_cast hpow

end VDW
