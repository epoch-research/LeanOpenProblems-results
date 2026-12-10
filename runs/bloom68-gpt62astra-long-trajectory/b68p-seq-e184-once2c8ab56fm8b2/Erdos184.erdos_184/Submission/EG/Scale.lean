import Submission.EG.Interface

/-! Scale selection and the room needed after discarding far or high-degree vertices. -/

namespace EG

/-- Every fixed coefficient used below is at most `2 ^ 7`. -/
private theorem coeff_le_scale {c q : ℕ} (hq : 2 ^ 10000 ≤ q) (hc : c ≤ 128) : c ≤ q :=
  calc
    c ≤ 2 ^ 7 := hc
    _ ≤ 2 ^ 10000 := pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (by decide)
    _ ≤ q := hq

/-- One extra exponent absorbs any of the fixed coefficients. -/
private theorem absorb_coeff {c q i j : ℕ} (hq : 2 ^ 10000 ≤ q) (hc : c ≤ 128) (hij : i < j) :
    c * q ^ i ≤ q ^ j := calc
  _ ≤ q * q ^ i := Nat.mul_le_mul_right _ (coeff_le_scale hq hc)
  _ = q ^ (i + 1) := (pow_succ' q i).symm
  _ ≤ q ^ j := pow_le_pow_right' (coeff_le_scale hq (by decide)) hij

set_option exponentiation.threshold 10001 in
theorem large_scale : ∃ t₀ : ℕ, ∀ t : ℕ, t₀ < t →
    ∃ q : ℕ, 2 ^ 10000 ≤ q ∧ q ^ 10000 ≤ t ∧ t ≤ q ^ 10001 := by
  refine ⟨(2 ^ 10000) ^ 10000, ?_⟩
  intro t ht
  let q := Nat.nthRoot 10000 t
  have hn : (10000 : ℕ) ≠ 0 := by decide
  have hq : 2 ^ 10000 ≤ q := (Nat.le_nthRoot_iff hn).2 ht.le
  refine ⟨q, hq, Nat.pow_nthRoot_le (.inl hn), ?_⟩
  have hstep : q + 1 ≤ q * 2 := by
    rw [mul_two]
    exact Nat.add_le_add_left (coeff_le_scale hq (by decide)) q
  calc
    t ≤ (q + 1) ^ 10000 := (Nat.lt_pow_nthRoot_add_one hn t).le
    _ ≤ (q * 2) ^ 10000 := Nat.pow_le_pow_left hstep _
    _ = q ^ 10000 * 2 ^ 10000 := mul_pow ..
    _ ≤ q ^ 10000 * q := Nat.mul_le_mul_left _ hq
    _ = q ^ 10001 := (pow_succ q 10000).symm

/-- Count neighbor incidences from `T` into `S`. Each neighbor gives a distinct
incident edge, and each edge has at most two endpoints in `T`. -/
private theorem sum_nbr_card_le (T : Finset ℕ) {S : Finset ℕ} {K : Edges} (hK : On S K) :
    ∑ v ∈ T, (nbr S K v).card ≤ 2 * K.card := by
  classical
  let inc (v : ℕ) (e : Edge) : Prop := v ∈ ({e.1, e.2} : Finset ℕ)
  have hdeg (v : ℕ) : (nbr S K v).card ≤ (K.filter (inc v)).card := by
    apply Finset.card_le_card_of_injOn (edge v)
    · intro u hu
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, ?_⟩
      rcases le_total v u with h | h
      · simp [inc, edge, min_eq_left h]
      · simp [inc, edge, max_eq_left h]
    · intro a _ b _ he
      apply Nat.add_left_cancel (n := v)
      simpa only [edge, min_add_max] using congrArg (fun e : Edge => e.1 + e.2) he
  calc
    _ ≤ ∑ v ∈ T, (K.filter (inc v)).card := Finset.sum_le_sum fun v _ => hdeg v
    _ = ∑ e ∈ K, (T.filter fun v => inc v e).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow inc
    _ ≤ ∑ _e ∈ K, 2 := by
      refine Finset.sum_le_sum fun e he => ?_
      have hsub : (T.filter fun v => inc v e) ⊆ {e.1, e.2} := fun _ hv => (Finset.mem_filter.mp hv).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair (hK e he).2.2.ne)
    _ = 2 * K.card := by simp [Nat.mul_comm]

theorem prune_far {q : ℕ} (hq : 2 ^ 10000 ≤ q) {W S R : Finset ℕ} {K : Edges}
    (ht : q ^ 10000 ≤ W.card) (hs : W.card ≤ 16 * S.card) (hsw : S ⊆ W)
    (hr : R.card ≤ q ^ 7800) (hK : On S K) (hk : K.card ≤ q ^ 15700) :
    ∃ D : Finset ℕ, D ⊆ S ∧ Disjoint D R ∧ W.card ≤ 32 * D.card ∧
      ∀ v ∈ D, (nbr S K v).card ≤ q ^ 6500 := by
  let H := W.filter fun v => q ^ 6500 < (nbr S K v).card
  have h1 : 1 ≤ q := coeff_le_scale hq (by decide)
  have hH : H.card ≤ 2 * q ^ 9200 := by
    refine Nat.le_of_mul_le_mul_right (c := q ^ 6500) ?_ (pow_pos h1 _)
    calc
      H.card * q ^ 6500 ≤ ∑ v ∈ H, (nbr S K v).card := by
        simpa only [Nat.nsmul_eq_mul] using
          H.card_nsmul_le_sum (fun v => (nbr S K v).card) (q ^ 6500)
            (fun _ hv => (Finset.mem_filter.mp hv).2.le)
      _ ≤ 2 * K.card := sum_nbr_card_le H hK
      _ ≤ 2 * q ^ 15700 := Nat.mul_le_mul_left 2 hk
      _ = (2 * q ^ 9200) * q ^ 6500 := by rw [mul_assoc, ← pow_add]
  let D := S \ (H ∪ R)
  refine ⟨D, Finset.sdiff_subset, Finset.sdiff_disjoint.mono_right Finset.subset_union_right, ?_, ?_⟩
  · have hrem : (H ∪ R).card ≤ 2 * q ^ 9200 + q ^ 7800 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add hH hr)
    have hcover : S.card ≤ D.card + (H ∪ R).card := Finset.card_le_card_sdiff_add_card
    have hpow : q ^ 7800 ≤ q ^ 9200 := pow_le_pow_right' h1 (by decide)
    have hbudget : 32 * (2 * q ^ 9200 + q ^ 7800) ≤ q ^ 10000 := calc
      _ ≤ 96 * q ^ 9200 := by omega
      _ ≤ q ^ 10000 := absorb_coeff hq (by decide) (by decide)
    omega
  · intro v hv
    obtain ⟨hvS, hvfree⟩ := Finset.mem_sdiff.mp hv
    exact le_of_not_gt fun h => hvfree (Finset.mem_union_left R
      (show v ∈ H from Finset.mem_filter.mpr ⟨hsw hvS, h⟩))

theorem link_room {q : ℕ} (hq : 2 ^ 10000 ≤ q) :
    max (q ^ 100 + 1) (2 * q ^ 6500 + 2) + 2 * ((q ^ 7800 + 2) + q ^ 6500) < q ^ 8000 := by
  have h1 : 1 ≤ q := coeff_le_scale hq (by decide)
  have h100 : q ^ 100 ≤ q ^ 7800 := pow_le_pow_right' h1 (by decide)
  have h6500 : q ^ 6500 ≤ q ^ 7800 := pow_le_pow_right' h1 (by decide)
  have hpos : 0 < q ^ 7800 := pow_pos h1 _
  calc
    _ < 16 * q ^ 7800 := by omega
    _ ≤ q ^ 8000 := absorb_coeff hq (by decide) (by decide)

theorem small_extra {q : ℕ} (hq : 2 ^ 10000 ≤ q) : 10 * q ^ 6800 ≤ q ^ 10000 :=
  absorb_coeff hq (by decide) (by decide)

end EG
