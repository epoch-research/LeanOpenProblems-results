import FormalConjecturesUtil

/-! # From avoiding words to the van der Waerden root limit

The infimum over the guaranteeing endpoints is attained, by finite Hales–Jewett.
If that endpoint were strictly below the word length, the word restricted to the
interval would both contain and avoid a monochromatic progression.
-/

namespace E138
open Filter
open scoped BigOperators

private abbrev guarantees (k : ℕ) : Set ℕ :=
  {N : ℕ | ∀ coloring : Finset.Icc 1 N → Fin 2, ContainsMonoAPofLength coloring k}

/-- A positive-step word gives an AP of the required set cardinality. -/
private theorem mono_of_word {k N : ℕ} (c : Finset.Icc 1 N → Fin 2)
    (x : Fin k → Finset.Icc 1 N) (a d : ℕ) (hd : 0 < d)
    (hx : ∀ j : Fin k, (x j).val = a + j.val * d)
    {col : Fin 2} (hc : ∀ j, c (x j) = col) : ContainsMonoAPofLength c k := by
  let g (j : Fin k) := a + j.val * d
  refine ⟨col, Set.range x, ?_, ?_⟩
  · change (Subtype.val '' Set.range x).IsAPOfLength k
    rw [← Set.range_comp, show Subtype.val ∘ x = g from funext hx]
    refine ⟨a, d, ?_, ?_⟩
    · have hinj : Function.Injective g := fun u v huv =>
        Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel huv))
      rw [← ENat.card_congr (Equiv.ofInjective g hinj), ENat.card_eq_coe_fintype_card]
      simp
    · ext v
      simp [g, Fin.exists_iff]
  · rintro _ ⟨j, rfl⟩
    exact hc j

private theorem guarantees_nonempty (k : ℕ) : (guarantees k).Nonempty := by
  classical
  obtain ⟨ι, inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  let : Fintype ι := inst
  let N := 1 + Fintype.card ι * k
  let enc (x : ι → Fin k) : Finset.Icc 1 N := ⟨1 + ∑ i, (x i : ℕ), by
    apply Finset.mem_Icc.mpr
    constructor
    · omega
    · apply Nat.add_le_add_left
      calc
        (∑ i, (x i : ℕ)) ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ => (x i).isLt.le
        _ = Fintype.card ι * k := by simp ⟩
  refine ⟨N, ?_⟩
  intro c
  obtain ⟨l, col, hcol⟩ := hι (c ∘ enc)
  let S : Finset ι := Finset.univ.filter fun i => l.idxFun i = none
  have hd : 0 < S.card := Finset.card_pos.mpr
    ⟨l.proper.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.proper.choose_spec⟩⟩
  let A := ∑ i ∈ Sᶜ, ((l.idxFun i).map Fin.val).getD 0
  refine mono_of_word c (fun j => enc (l j)) (1 + A) S.card hd ?_ hcol
  intro j
  change 1 + (∑ i, (l j i : ℕ)) = 1 + A + j.val * S.card
  have hs : (∑ i ∈ S, (l j i : ℕ)) = j.val * S.card := calc
    (∑ i ∈ S, (l j i : ℕ)) = ∑ _i ∈ S, j.val := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [l.apply_none j i (Finset.mem_filter.mp hi).2]
    _ = j.val * S.card := by simp [Nat.mul_comm]
  have ht : (∑ i ∈ Sᶜ, (l j i : ℕ)) = A := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn : l.idxFun i ≠ none := by
      intro hh
      exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hn
    simp [← hy]
  rw [← Finset.sum_add_sum_compl S, hs, ht]
  omega

/-- A word avoiding APs on `[0,N)` rules out every guaranteeing endpoint `M < N`. -/
private theorem bound_of_word {k M N : ℕ} (hk : 2 ≤ k) (hM : M ∈ guarantees k)
    (f : ℕ → Bool) (hf : ∀ x d : ℕ, 0 < d → (∀ i : Fin k, x + i.val * d < N) →
      ∃ i j : Fin k, f (x + i.val * d) ≠ f (x + j.val * d)) : N ≤ M := by
  by_contra! hMN
  obtain ⟨col, s, ⟨a, d, hcard, hs⟩, hc⟩ := hM (fun y => finTwoEquiv.symm (f y.val))
  have hd : 0 < d := by
    by_contra! h
    have hd0 : d = 0 := by omega
    have hsub : Subtype.val '' s ⊆ {a} := by
      rw [hs, hd0]
      rintro _ ⟨n, _, rfl⟩
      simp
    have hle := Set.encard_le_encard hsub
    change (Subtype.val '' s).encard = k at hcard
    rw [hcard, Set.encard_singleton] at hle
    have : k ≤ 1 := by exact_mod_cast hle
    omega
  have term (i : Fin k) : a + i.val * d ≤ M ∧ finTwoEquiv.symm (f (a + i.val * d)) = col := by
    have hi : a + i.val * d ∈ Subtype.val '' s := by
      rw [hs]
      exact ⟨i.val, ENat.natCast_lt_natCast.mpr i.isLt, by simp⟩
    obtain ⟨y, hy, he⟩ := hi
    rw [← he]
    exact ⟨(Finset.mem_Icc.mp y.property).2, hc y hy⟩
  obtain ⟨i, j, hij⟩ := hf a d hd (fun i => (term i).1.trans_lt hMN)
  exact hij (finTwoEquiv.symm.injective ((term i).2.trans (term j).2.symm))

/-- Words of every fixed exponential rate force the roots of `W` to diverge. -/
theorem limit_of_avoiding (W : ℕ → ℕ)
    (hW : ∀ k, W k = sInf {N : ℕ | ∀ coloring : Finset.Icc 1 N → Fin 2,
      ContainsMonoAPofLength coloring k})
    (words : ∀ A : ℝ, 0 ≤ A → ∀ᶠ k : ℕ in atTop, ∃ f : ℕ → Bool, ∀ x d : ℕ, 0 < d →
      (∀ i : Fin k, x + i.val * d < ⌈Real.exp (A * k)⌉₊) →
      ∃ i j : Fin k, f (x + i.val * d) ≠ f (x + j.val * d)) :
    atTop.Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop := by
  apply tendsto_atTop.2
  intro b
  let A := max b 0
  have hb : b ≤ Real.exp A := by
    linarith only [show b ≤ A from le_max_left _ _, Real.add_one_le_exp A]
  filter_upwards [eventually_ge_atTop (2 : ℕ), words A (le_max_right _ _)] with k hk hw
  obtain ⟨f, hf⟩ := hw
  have hM : W k ∈ guarantees k := by
    rw [hW k]
    exact Nat.sInf_mem (guarantees_nonempty k)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply hb.trans
  rw [one_div, Real.le_rpow_inv_iff_of_pos (Real.exp_nonneg A) (Nat.cast_nonneg _) hk', ← Real.exp_mul]
  exact Nat.ceil_le.mp (bound_of_word hk hM f hf)

end E138
