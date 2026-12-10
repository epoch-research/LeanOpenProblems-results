import Submission.ReservoirHit

/-!
# A reserve of common neighbors

Repeatedly hit the common-neighbor sets of the ordered pairs that are still
short of the target, always choosing the hit outside the reserve built so far.
-/

namespace Erdos184.Highmin

/-- The binary-logarithmic cost of hitting up to `N * N` constraints is at
most `k` at all sufficiently large scales, uniformly for `N ≤ 2 * k ^ 1000`. -/
theorem log_scale : ∃ K : ℕ, ∀ k ≥ K, ∀ N : ℕ, N ≤ 2 * k ^ 1000 →
    Nat.log2 (N * N + 1) + 1 ≤ k := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, (k : ℝ) ^ 2001 / 2 ^ k < 1 :=
    Filter.eventually_atTop.mp <|
      (tendsto_pow_const_div_const_pow_of_one_lt 2001 (by norm_num : (1 : ℝ) < 2)).eventually
        (gt_mem_nhds zero_lt_one)
  refine ⟨max 5 K, fun k hk N hN => ?_⟩
  obtain ⟨h5, hkK⟩ := max_le_iff.mp hk
  have hexp : k ^ 2001 < 2 ^ k := by
    exact_mod_cast (show (k : ℝ) ^ 2001 < 2 ^ k by
      simpa using (div_lt_iff₀ (by positivity)).mp (hK k hkK))
  apply Nat.succ_le_of_lt ((Nat.log2_lt (Nat.succ_ne_zero _)).2 ?_)
  apply lt_of_le_of_lt _ hexp
  have hpos : 0 < k ^ 2000 := pow_pos (by omega) _
  calc
    N * N + 1 ≤ (2 * k ^ 1000) * (2 * k ^ 1000) + 1 := Nat.succ_le_succ (Nat.mul_le_mul hN hN)
    _ = 4 * k ^ 2000 + 1 := by ring
    _ ≤ 5 * k ^ 2000 := by omega
    _ ≤ k * k ^ 2000 := Nat.mul_le_mul_right _ h5
    _ = k ^ 2001 := by ring

private theorem log_cost_mono {a b : ℕ} (hab : a ≤ b) :
    Nat.log2 (a + 1) + 1 ≤ Nat.log2 (b + 1) + 1 := by
  simp only [Nat.log2_eq_log_two]
  exact Nat.succ_le_succ (Nat.log_monotone (Nat.succ_le_succ hab))

/-- Hit the deficient constraints once per round. A constraint that has not yet
reached `T` always has at least `r` vertices available outside the current set. -/
private theorem repeated_hitting {V I : Type*} [Fintype V] [DecidableEq V]
    (M : Finset I) (f : I → Finset V) {T r R : ℕ}
    (hV : 0 < Fintype.card V) (hr : 0 < r) (hR : Fintype.card V ≤ r * R)
    (hf : ∀ i ∈ M, r + T ≤ (f i).card) :
    ∃ Z : Finset V, Z.card ≤ T * (R * (Nat.log2 (M.card + 1) + 1)) ∧
      ∀ i ∈ M, T ≤ (f i ∩ Z).card := by
  let B := R * (Nat.log2 (M.card + 1) + 1)
  have build (t : ℕ) : t ≤ T → ∃ Z : Finset V, Z.card ≤ t * B ∧
      ∀ i ∈ M, t ≤ (f i ∩ Z).card := by
    induction t with
    | zero => exact fun _ => ⟨∅, by simp, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨Z, hZcard, hZ⟩ := ih ((Nat.le_succ t).trans ht)
      let D := M.filter fun i => (f i ∩ Z).card < T
      have hrem (i : I) (hi : i ∈ D) : r ≤ (f i \ Z).card := by
        obtain ⟨hiM, hdef⟩ := Finset.mem_filter.mp hi
        have hsize := hf i hiM
        have hsplit := Finset.card_sdiff_add_card_inter (f i) Z
        omega
      obtain ⟨H, _, hit, hHcard⟩ := Core.exists_small_hitting_set_of_card_le_mul
        D (fun i => f i \ Z) hV hr hR hrem
      have hDcard : D.card ≤ M.card := Finset.card_filter_le _ _
      have hH : H.card ≤ B := hHcard.trans (Nat.mul_le_mul_left R (log_cost_mono hDcard))
      refine ⟨Z ∪ H, (Finset.card_union_le _ _).trans ?_, ?_⟩
      · simpa only [Nat.succ_mul] using Nat.add_le_add hZcard hH
      · intro i hi
        have hsub : f i ∩ Z ⊆ f i ∩ (Z ∪ H) :=
          Finset.inter_subset_inter_left Finset.subset_union_left
        by_cases hdef : (f i ∩ Z).card < T
        · obtain ⟨w, hw⟩ := hit i (Finset.mem_filter.mpr ⟨hi, hdef⟩)
          obtain ⟨hwH, hwrem⟩ := Finset.mem_inter.mp hw
          obtain ⟨hwf, hwZ⟩ := Finset.mem_sdiff.mp hwrem
          have hlt : f i ∩ Z ⊂ f i ∩ (Z ∪ H) := (Finset.ssubset_iff_of_subset hsub).2
            ⟨w, Finset.mem_inter.mpr ⟨hwf, Finset.mem_union_right _ hwH⟩,
              fun hw' => hwZ (Finset.mem_inter.mp hw').2⟩
          exact (hZ i hi).trans_lt (Finset.card_lt_card hlt)
        · exact ht.trans ((Nat.le_of_not_gt hdef).trans (Finset.card_le_card hsub))
  exact build T le_rfl

open scoped Classical in
/-- A small pool retains `k ^ 85` common neighbors of every ordered `J`-adjacent
pair, uniformly in the graphs at all sufficiently large scales. -/
theorem midpool : ∃ K : ℕ, ∀ {V : Type*} [Fintype V] (G J : SimpleGraph V) (k : ℕ),
    K ≤ k → 0 < Fintype.card V → Fintype.card V ≤ 2 * k ^ 1000 →
    (∀ x y, J.Adj x y → k ^ 100 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card) →
    ∃ Z : Finset V, Z.card ≤ k ^ 990 ∧ ∀ x y, J.Adj x y →
      k ^ 85 ≤ ((G.neighborFinset x ∩ G.neighborFinset y) ∩ Z).card := by
  obtain ⟨K, hK⟩ := log_scale
  refine ⟨max K 4, ?_⟩
  intro V _ G J k hk hV hcard hcommon
  obtain ⟨hkK, hk4⟩ := max_le_iff.mp hk
  let M : Finset (V × V) := Finset.univ.filter fun p => J.Adj p.1 p.2
  let f (p : V × V) := G.neighborFinset p.1 ∩ G.neighborFinset p.2
  -- Round the half up so that `r * (4 * k^900)` really bounds the universe.
  let r := (k ^ 100 + 1) / 2
  have hsep : 2 * k ^ 85 ≤ k ^ 100 := calc
    2 * k ^ 85 ≤ k ^ 15 * k ^ 85 :=
      Nat.mul_le_mul_right _ ((show 2 ≤ k by omega).trans (Nat.le_pow (by decide)))
    _ = k ^ 100 := (pow_add k 15 85).symm
  have hr : 0 < r := by
    have : 0 < k ^ 100 := pow_pos (by omega) _
    dsimp [r]; omega
  have hspace : r + k ^ 85 ≤ k ^ 100 := by dsimp [r]; omega
  have hR : Fintype.card V ≤ r * (4 * k ^ 900) := calc
    Fintype.card V ≤ 2 * k ^ 1000 := hcard
    _ = (2 * k ^ 100) * k ^ 900 := by ring
    _ ≤ (r * 4) * k ^ 900 := Nat.mul_le_mul_right _ (by dsimp [r]; omega)
    _ = r * (4 * k ^ 900) := Nat.mul_assoc ..
  obtain ⟨Z, hZcard, hZ⟩ := repeated_hitting M f hV hr hR fun p hp =>
    hspace.trans (hcommon p.1 p.2 (Finset.mem_filter.mp hp).2)
  have hMcard : M.card ≤ Fintype.card V * Fintype.card V := by
    simpa only [Fintype.card_prod] using M.card_le_univ
  have hlog := (log_cost_mono hMcard).trans (hK k hkK (Fintype.card V) hcard)
  refine ⟨Z, hZcard.trans ?_,
    fun x y hxy => hZ (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)⟩
  calc
    k ^ 85 * (4 * k ^ 900 * _) ≤ k ^ 85 * (4 * k ^ 900 * k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlog)
    _ = 4 * k ^ 986 := by ring
    _ ≤ k ^ 4 * k ^ 986 := Nat.mul_le_mul_right _ (hk4.trans (Nat.le_pow (by decide)))
    _ = k ^ 990 := by ring

end Erdos184.Highmin
