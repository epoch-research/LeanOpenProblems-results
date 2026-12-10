import Submission.RegularizeCount

/-! A deterministic almost-regularization lemma for an induced subgraph of
maximal power-normalized edge density. -/

namespace E571.RegularizeTools
open SimpleGraph Finset
open scoped Classical

private theorem partition_scale {a m q s : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (hq : 0 < q)
    (hqs : 4 * (3 : ℝ)^(1+s) ≤ q^s) :
    4 * (q * (a * (3*m/q)^(1+s))) ≤ a * m^(1+s) := by
  have hpow := Real.rpow_pos_of_pos hq s
  calc
    _ = (4 * (3 : ℝ)^(1+s) / q^s) * (a * m^(1+s)) := by
      rw [Real.div_rpow (by positivity) hq.le, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hm,
        Real.rpow_add hq, Real.rpow_one]
      field_simp
    _ ≤ 1 * (a * m^(1+s)) := mul_le_mul_of_nonneg_right ((div_le_one hpow).mpr hqs)
      (mul_nonneg ha (Real.rpow_nonneg hm _))
    _ = _ := one_mul _

variable {V : Type} (G : SimpleGraph V)

/-- If the power-normalized density on every subset is at most `a`, then no
set `B` of at most a `1/q` fraction of the vertices carries much incident mass.
To see this, distribute the other endpoint among `q` nearly equal parts `T`.
All incidences from `T` to `B` occur in the small induced graph on `B ∪ T`. -/
theorem incident_mass_le {s a : ℝ} (hs : 0 ≤ 1+s) (ha : 0 ≤ a) {q : ℕ} (hq : 0 < q)
    (hqs : 4 * (3:ℝ)^(1+s) ≤ (q:ℝ)^s) {B S : Finset V} (hBS : B ⊆ S)
    (hB : B.card * q ≤ S.card)
    (hmax : ∀ T ⊆ S, (mass G T T : ℝ) ≤ a * (T.card:ℝ)^(1+s)) :
    4 * (mass G B S : ℝ) ≤ a * (S.card:ℝ)^(1+s) := by
  rcases B.eq_empty_or_nonempty with rfl | hBn
  · simpa [mass] using mul_nonneg ha (Real.rpow_nonneg (Nat.cast_nonneg S.card) (1+s))
  have hqS : q ≤ S.card := (Nat.le_mul_of_pos_left _ hBn.card_pos).trans hB
  obtain ⟨P, hP, hnum⟩ := Finpartition.exists_equipartition_card_eq S hq.ne' hqS
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have size (T : Finset V) (hT : T ∈ P.parts) : ((B ∪ T).card:ℝ) ≤ 3*S.card/q := by
    have ht := hP.card_part_le_average_add_one hT
    rw [hnum] at ht
    have hTq : T.card * q ≤ 2*S.card := calc
      _ ≤ (S.card / q + 1) * q := Nat.mul_le_mul_right _ ht
      _ ≤ _ := by rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self S.card q; omega
    apply (le_div_iff₀ hqR).mpr
    exact_mod_cast (calc
      (B ∪ T).card * q ≤ (B.card + T.card) * q := Nat.mul_le_mul_right _ (card_union_le ..)
      _ ≤ 3*S.card := by rw [Nat.add_mul]; omega)
  have each (T : Finset V) (hT : T ∈ P.parts) :
      (mass G T B : ℝ) ≤ a * (3*S.card/q : ℝ)^(1+s) := calc
    _ ≤ (mass G (B ∪ T) (B ∪ T) : ℝ) := by
      exact_mod_cast mass_mono G (subset_union_right (s₁ := B) (s₂ := T))
        (subset_union_left (s₁ := B) (s₂ := T))
    _ ≤ _ := (hmax _ (union_subset hBS (P.le hT))).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (size T hT) hs) ha
  have hsum : (mass G B S : ℝ) ≤ q * (a * (3*S.card/q : ℝ)^(1+s)) := calc
    _ = ∑ T ∈ P.parts, (mass G T B : ℝ) := by rw [mass_partition G B S P, Nat.cast_sum]
    _ ≤ ∑ _T ∈ P.parts, a * (3*S.card/q : ℝ)^(1+s) := sum_le_sum each
    _ = _ := by simp [hnum]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 4)).trans
    (partition_scale ha (Nat.cast_nonneg _) hqR hqs)

/-- Local almost-regularization. Suppose `S` attains the bound `a` on the
normalized ordered edge count. It contains a nonempty induced graph with
all degrees between `d` and `8*q*d`, where `8*d ≥ a*|S|^s`. -/
theorem regular_core {s a : ℝ} (hs : 0 ≤ 1+s) (ha : 0 ≤ a) {q : ℕ} (hq : 0 < q)
    (hqs : 4 * (3:ℝ)^(1+s) ≤ (q:ℝ)^s) (S : Finset V) (he : 0 < mass G S S)
    (heq : (mass G S S : ℝ) = a * (S.card:ℝ)^(1+s))
    (hmax : ∀ T ⊆ S, (mass G T T : ℝ) ≤ a * (T.card:ℝ)^(1+s)) :
    ∃ (U : Finset V) (d : ℕ), U ⊆ S ∧ U.Nonempty ∧ a * (S.card:ℝ)^s ≤ 8*d ∧
      ∀ x ∈ U, d ≤ degOn G U x ∧ degOn G U x ≤ (8*q)*d := by
  have hn : S.Nonempty := by
    by_contra! hempty
    simp [hempty, mass] at he
  let t : ℝ := a * (S.card:ℝ)^s / 8
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hnR : (0:ℝ) < S.card := by exact_mod_cast hn.card_pos
  have htM : 8*t*S.card = (mass G S S : ℝ) := by
    rw [heq, Real.rpow_add hnR, Real.rpow_one]; dsimp [t]; ring
  let B := S.filter fun x => q * mass G S S < S.card * degOn G S x
  have hBS : B ⊆ S := filter_subset ..
  have hsmall := incident_mass_le G hs ha hq hqs hBS (high_card G S q he) hmax
  rw [← heq] at hsmall
  let L := S \ B
  have hLS : L ⊆ S := sdiff_subset
  have hmass : (mass G S S : ℝ) ≤ mass G L L + 2 * (mass G B S : ℝ) := by
    exact_mod_cast mass_remove G hBS
  have hdense : 2*t*L.card < (mass G L L : ℝ) := calc
    _ ≤ 2*t*S.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hLS)) (by positivity)
    _ < _ := by have heR : (0:ℝ) < mass G S S := by exact_mod_cast he
                linarith
  obtain ⟨U, hUL, hUn, hdeg⟩ := nonempty_core G L t hdense
  have hUS := hUL.trans hLS
  refine ⟨U, ⌈t⌉₊, hUS, hUn, ?_, ?_⟩
  · have hd := Nat.le_ceil t
    dsimp [t] at hd ⊢
    linarith
  · intro x hx
    refine ⟨Nat.ceil_le.mpr (hdeg x hx), (degOn_mono G hUS x).trans ?_⟩
    obtain ⟨hxS, hxB⟩ := mem_sdiff.mp (hUL hx)
    have hnat : S.card * degOn G S x ≤ q * mass G S S := by
      by_contra! hbig
      exact hxB (mem_filter.mpr ⟨hxS, hbig⟩)
    have hreal : (S.card:ℝ) * degOn G S x ≤ (q:ℝ) * mass G S S := by exact_mod_cast hnat
    rw [← htM] at hreal
    have hupper : (degOn G S x : ℝ) ≤ (8*(q:ℝ))*t := by
      apply le_of_mul_le_mul_left _ hnR
      calc
        _ ≤ _ := hreal
        _ = _ := by ring
    have hd := hupper.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil t) (by positivity))
    exact_mod_cast hd

end E571.RegularizeTools
