import Submission.E66Weight

/-!
# Weighted estimates on aligned period windows

`estimate` compares a profile-weighted sum to its unmasked sum on any `Finset.Ico L U`.
`MassOn` only needs a lower mass bound on *included* blocks and an upper mass bound
on each block's *intersection* with the interval. `AlignedMass.massOn` supplies these
hypotheses from whole-block bounds, and `alignedMass_of_periodic` needs just one period.
There is no pointwise upper bound on the profile. Only cut blocks need a weight cap;
`estimate_counted` charges nothing for endpoints on an aligned interval. `estimate_endpoints`
uses the literal endpoint values when even the clipped pieces have ratio at most two.

`model_estimate` is the unrounded `E66Weight.w` specialization. `nextGrid_estimate`
uses the two strictly next multiples, with different grid widths allowed. In addition,
`nextGrid_estimate_log` and `nextGrid_estimate_buffer` compare the masked rounded sum
**directly to the unmasked unrounded model**. For a margin `H ≤ min L (n+1-U)`,
`Qo,Qn ≤ q`, and `0 < B ≤ (H+1)/q`, the latter error divided by `log(n+2)` is at most
`π*δ + (5*π+4)/B`. No graph layout or probability model is defined here.
-/

noncomputable section

open Finset

namespace E66Window

/-- The `k`-th aligned block, with exactly `q` sites. -/
def block (q k : ℕ) : Finset ℕ := Ico (k * q) ((k + 1) * q)

@[simp] theorem card_block (q k : ℕ) : (block q k).card = q := by
  simp [block, Nat.add_mul]

theorem mem_block_iff {q k a : ℕ} (hq : 0 < q) : a ∈ block q k ↔ a / q = k := by
  rw [block, mem_Ico, Nat.div_eq_iff hq, Nat.add_mul, Nat.one_mul]; omega

/-- Bounds on the mass of every aligned block, without a periodicity assumption. -/
def AlignedMass (q : ℕ) (δ : ℝ) (W : ℕ → ℝ) : Prop :=
  ∀ k, (∑ a ∈ block q k, W a) ∈ Set.Icc ((1 - δ) * q) ((1 + δ) * q)

theorem alignedMass_of_periodic {q : ℕ} {δ : ℝ} {W : ℕ → ℝ} (hp : Function.Periodic W q)
    (hm : (∑ a ∈ range q, W a) ∈ Set.Icc ((1 - δ) * q) ((1 + δ) * q)) : AlignedMass q δ W := by
  intro k
  have he : ∑ a ∈ block q k, W a = ∑ a ∈ range q, W a := by
    rw [block, sum_Ico_eq_sum_range, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    exact sum_congr rfl fun a _ ↦ by simpa only [Nat.cast_id, add_comm a] using hp.nat_mul k a
  rwa [he]

/-- The local certificate. Upper bounds on the portions of cut blocks are essential:
control of *only* blocks wholly inside the interval says nothing about its ends. -/
structure MassOn (q L U : ℕ) (δ : ℝ) (W : ℕ → ℝ) : Prop where
  lower : ∀ k, block q k ⊆ Ico L U → (1 - δ) * q ≤ ∑ a ∈ block q k, W a
  upper : ∀ k, (∑ a ∈ Ico L U ∩ block q k, W a) ≤ (1 + δ) * q

theorem AlignedMass.massOn {q L U : ℕ} {δ : ℝ} {W : ℕ → ℝ} (h : AlignedMass q δ W)
    (hW : ∀ a, 0 ≤ W a) : MassOn q L U δ W where
  lower k _ := (h k).1
  upper k := (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun a _ _ ↦ hW a)).trans (h k).2

/-- The certificate is unchanged by editing a profile outside the interval. -/
theorem MassOn.congr {q L U : ℕ} {δ : ℝ} {W V : ℕ → ℝ} (h : MassOn q L U δ W)
    (hv : ∀ a ∈ Ico L U, W a = V a) : MassOn q L U δ V where
  lower k hk := (h.lower k hk).trans_eq (sum_congr rfl fun a ha ↦ hv a (hk ha))
  upper k := (sum_congr rfl fun a ha ↦ (hv a (mem_inter.mp ha).1).symm).le.trans (h.upper k)

/-- Only the values *on the interval* need agree with the periodic residue table. -/
theorem massOn_of_residues {q L U : ℕ} {δ : ℝ} {P W : ℕ → ℝ} (hq : 0 < q)
    (hP : ∀ r < q, 0 ≤ P r) (hm : (∑ r ∈ range q, P r) ∈ Set.Icc ((1 - δ) * q) ((1 + δ) * q))
    (he : ∀ a ∈ Ico L U, P (a % q) = W a) : MassOn q L U δ W := by
  let V a := P (a % q)
  have hp : Function.Periodic V q := fun a ↦ congrArg P (Nat.add_mod_right a q)
  have hs : (∑ r ∈ range q, V r) = ∑ r ∈ range q, P r :=
    sum_congr rfl fun r hr ↦ congrArg P (Nat.mod_eq_of_lt (mem_range.mp hr))
  exact ((alignedMass_of_periodic hp (hs ▸ hm)).massOn (fun a ↦ hP _ (Nat.mod_lt a hq))).congr he

/-- Adapter for two periodic graph masks. Natural subtraction in `B (n-a)` need not
be periodic past `n`: the proof only identifies the residue table where `a ≤ n`. -/
theorem massOn_reflected {q n L U : ℕ} {δ : ℝ} {A B : ℕ → ℝ} (hq : 0 < q) (hU : U ≤ n + 1)
    (ha : Function.Periodic A q) (hb : Function.Periodic B q) (hA : ∀ a, 0 ≤ A a) (hB : ∀ a, 0 ≤ B a)
    (hm : (∑ r ∈ range q, A r * B (n - r)) ∈ Set.Icc ((1 - δ) * q) ((1 + δ) * q)) :
    MassOn q L U δ (fun a ↦ A a * B (n - a)) := by
  apply massOn_of_residues hq (fun r _ ↦ mul_nonneg (hA r) (hB _)) hm
  intro a hi
  have h := (mem_Ico.mp hi).2
  have he : n - a % q = n - a + (a / q) * q := by
    have := Nat.div_add_mod a q
    rw [Nat.mul_comm] at this
    omega
  rw [ha.map_mod_nat, he]
  exact congrArg (A a * ·) (by simpa only [Nat.cast_id] using hb.nat_mul (a / q) (n - a))

/-- Division-free ratio hypothesis; zero weights are allowed. -/
def StableOn (q L U : ℕ) (γ : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ k, block q k ⊆ Ico L U → ∀ a ∈ block q k, ∀ b ∈ block q k, u a ≤ (1 + γ) * u b

/-- `M` need only dominate weights in the incomplete blocks, not the interior. -/
def EdgeBound (q L U : ℕ) (u : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ a ∈ Ico L U, ¬ block q (a / q) ⊆ Ico L U → u a ≤ M

/-- The block indices actually cut by the interval (zero, one, or two of them). -/
def cuts (q L U : ℕ) : Finset ℕ :=
  ((Ico L U).image (· / q)).filter fun k ↦ ¬ block q k ⊆ Ico L U

theorem endpoint_mem_of_cut {q k L U a : ℕ} (ha : a ∈ Ico L U) (hb : a ∈ block q k)
    (hcut : ¬ block q k ⊆ Ico L U) : L ∈ block q k ∨ U - 1 ∈ block q k := by
  obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp hcut
  simp only [block, mem_Ico] at *
  omega

theorem card_cuts_le_two {q L U : ℕ} (hq : 0 < q) : (cuts q L U).card ≤ 2 := by
  apply le_trans (card_le_card (t := {L / q, (U - 1) / q}) ?_) card_le_two
  intro k hk
  obtain ⟨hi, hcut⟩ := mem_filter.mp hk
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  have h := endpoint_mem_of_cut ha ((mem_block_iff hq).2 rfl) hcut
  simpa [mem_block_iff hq, eq_comm] using h

/-- No edge loss for an interval whose two ends are aligned. -/
theorem cuts_aligned {q : ℕ} (hq : 0 < q) (i j : ℕ) : cuts q (i * q) (j * q) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hi, hcut⟩ := mem_filter.mp hk
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp ha
  have lo := (Nat.le_div_iff_mul_le hq).2 h₁
  have hi := (Nat.div_lt_iff_lt_mul hq).2 h₂
  apply hcut
  intro b hb
  exact mem_Ico.mpr ⟨(Nat.mul_le_mul_right q lo).trans (mem_Ico.mp hb).1,
    (mem_Ico.mp hb).2.trans_le (Nat.mul_le_mul_right q hi)⟩

/-- A cap in terms of the two literal endpoint values when the ratio bound also holds
on the clipped portions of blocks. No monotonicity of `u` is required. -/
theorem edgeBound_of_ratio {q L U : ℕ} {γ : ℝ} {u : ℕ → ℝ} (hq : 0 < q) (hγ : 0 ≤ γ)
    (hr : ∀ a ∈ Ico L U, ∀ b ∈ Ico L U, a / q = b / q → u a ≤ (1 + γ) * u b) :
    EdgeBound q L U u ((1 + γ) * max (u L) (u (U - 1))) := by
  intro a ha hc
  have hi := mem_Ico.mp ha
  rcases endpoint_mem_of_cut ha ((mem_block_iff hq).2 rfl) hc with h | h
  · exact (hr a ha L (mem_Ico.mpr (by omega)) ((mem_block_iff hq).1 h).symm).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by linarith))
  · exact (hr a ha (U - 1) (mem_Ico.mpr (by omega)) ((mem_block_iff hq).1 h).symm).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by linarith))

/-- A single full window (in fact any nonempty finite set). The mixed term allows
arbitrary nonnegative `δ,γ`, without silently using a small-error assumption. -/
theorem full_error_le {ι : Type*} {s : Finset ι} {W u : ι → ℝ} {δ γ : ℝ}
    (hs : s.Nonempty) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hW : ∀ a ∈ s, 0 ≤ W a)
    (hu : ∀ a ∈ s, 0 ≤ u a) (hr : ∀ a ∈ s, ∀ b ∈ s, u a ≤ (1 + γ) * u b)
    (hm : (∑ a ∈ s, W a) ∈ Set.Icc ((1 - δ) * s.card) ((1 + δ) * s.card)) :
    |(∑ a ∈ s, W a * u a) - ∑ a ∈ s, u a| ≤ (δ + (1 + δ) * γ) * ∑ a ∈ s, u a := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image s u hs
  let m := u i
  have hm₀ : 0 ≤ m := hu i hi
  have h₁ : (s.card : ℝ) * m ≤ ∑ a ∈ s, u a := by
    simpa using sum_le_sum (fun a ha ↦ hmin a ha)
  have h₂ : (∑ a ∈ s, u a) ≤ (s.card : ℝ) * ((1 + γ) * m) := by
    simpa using sum_le_sum (fun a ha ↦ hr a ha i hi)
  have h₃ : (1 - δ) * s.card * m ≤ ∑ a ∈ s, W a * u a := calc
    _ ≤ (∑ a ∈ s, W a) * m := mul_le_mul_of_nonneg_right hm.1 hm₀
    _ ≤ _ := by rw [sum_mul]; exact sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hmin a ha) (hW a ha)
  have h₄ : (∑ a ∈ s, W a * u a) ≤ (1 + δ) * s.card * ((1 + γ) * m) := calc
    _ ≤ ∑ a ∈ s, W a * ((1 + γ) * m) :=
      sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hr a ha i hi) (hW a ha)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hm.2 (by positivity)
  have hn : 0 ≤ (s.card : ℝ) * m := by positivity
  have hC : 0 ≤ δ + (1 + δ) * γ := by positivity
  have hc := mul_le_mul_of_nonneg_left h₁ hC
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith only [h₂, h₃, hc, mul_nonneg (mul_nonneg hδ hγ) hn]
  · nlinarith only [h₁, h₄, hc]

private theorem cut_error_le {s : Finset ℕ} {W u : ℕ → ℝ} {δ M : ℝ} {q : ℕ}
    (hs : s.card ≤ q) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hW : ∀ a ∈ s, 0 ≤ W a)
    (hu : ∀ a ∈ s, 0 ≤ u a) (he : ∀ a ∈ s, u a ≤ M) (hm : (∑ a ∈ s, W a) ≤ (1 + δ) * q) :
    |(∑ a ∈ s, W a * u a) - ∑ a ∈ s, u a| ≤ (1 + δ) * q * M := by
  have h₁ : (∑ a ∈ s, u a) ≤ (q : ℝ) * M := calc
    _ ≤ (s.card : ℝ) * M := by simpa using sum_le_sum he
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hM
  have h₂ : (∑ a ∈ s, W a * u a) ≤ (1 + δ) * q * M := calc
    _ ≤ ∑ a ∈ s, W a * M := sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (he a ha) (hW a ha)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hm hM
  apply abs_le.mpr
  constructor
  · nlinarith only [h₁, sum_nonneg (s := s) (fun a ha ↦ mul_nonneg (hW a ha) (hu a ha)),
      mul_nonneg hδ (mul_nonneg (Nat.cast_nonneg q) hM)]
  · linarith only [h₂, sum_nonneg hu]

/-- The finite window estimate. The edge charge counts only distinct incomplete blocks,
including for a short or empty interval. The hypotheses on both functions are local. -/
theorem estimate_counted {q L U : ℕ} {W u : ℕ → ℝ} {δ γ M : ℝ} (hq : 0 < q)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hW : ∀ a ∈ Ico L U, 0 ≤ W a)
    (hu : ∀ a ∈ Ico L U, 0 ≤ u a) (hm : MassOn q L U δ W) (hr : StableOn q L U γ u)
    (he : EdgeBound q L U u M) :
    |(∑ a ∈ Ico L U, W a * u a) - ∑ a ∈ Ico L U, u a| ≤
      (δ + (1 + δ) * γ) * (∑ a ∈ Ico L U, u a) + (cuts q L U).card * ((1 + δ) * q * M) := by
  let I := Ico L U
  let K := I.image (· / q)
  let F k := I ∩ block q k
  let C := δ + (1 + δ) * γ
  let E := (1 + δ) * q * M
  have split (f : ℕ → ℝ) : (∑ k ∈ K, ∑ a ∈ F k, f a) = ∑ a ∈ I, f a := by
    have hf k : F k = I.filter (fun a ↦ a / q = k) := by ext; simp [F, mem_block_iff hq]
    simp_rw [hf]
    exact sum_fiberwise_of_maps_to (fun a ha ↦ mem_image_of_mem (· / q) ha) f
  have piece k (hk : k ∈ K) : |(∑ a ∈ F k, W a * u a) - ∑ a ∈ F k, u a| ≤
      C * (∑ a ∈ F k, u a) + (if ¬ block q k ⊆ I then E else 0) := by
    by_cases h : block q k ⊆ I
    · have hf : F k = block q k := inter_eq_right.mpr h
      have hm' := hm.upper k
      change (∑ a ∈ F k, W a) ≤ _ at hm'
      rw [hf] at hm'
      rw [hf, if_neg (not_not_intro h), add_zero]
      apply full_error_le (card_pos.mp (by simpa using hq)) hδ hγ (fun a ha ↦ hW a (h ha))
        (fun a ha ↦ hu a (h ha)) (hr k h)
      simpa using And.intro (hm.lower k h) hm'
    · rw [if_pos h]
      have hu' : ∀ a ∈ F k, 0 ≤ u a := fun a ha ↦ hu a (mem_inter.mp ha).1
      have hcard : (F k).card ≤ q := (card_le_card inter_subset_right).trans_eq (card_block q k)
      have hb := cut_error_le hcard hδ hM (fun a ha ↦ hW a (mem_inter.mp ha).1) hu' (fun a ha ↦
        he a (mem_inter.mp ha).1 (by rwa [(mem_block_iff hq).1 (mem_inter.mp ha).2])) (hm.upper k)
      exact hb.trans (le_add_of_nonneg_left (mul_nonneg (by dsimp [C]; positivity) (sum_nonneg hu')))
  calc
    _ = |∑ k ∈ K, ((∑ a ∈ F k, W a * u a) - ∑ a ∈ F k, u a)| := by rw [sum_sub_distrib, split, split]
    _ ≤ ∑ k ∈ K, |(∑ a ∈ F k, W a * u a) - ∑ a ∈ F k, u a| := abs_sum_le_sum_abs ..
    _ ≤ _ := sum_le_sum piece
    _ = _ := by rw [sum_add_distrib, ← mul_sum, split, ← sum_filter]; simp [cuts, I, K, E, C]

/-- Small mass defects give absolute constants independent of the number of windows. -/
theorem estimate {q L U : ℕ} {W u : ℕ → ℝ} {δ γ M : ℝ} (hq : 0 < q)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hW : ∀ a ∈ Ico L U, 0 ≤ W a)
    (hu : ∀ a ∈ Ico L U, 0 ≤ u a) (hm : MassOn q L U δ W) (hr : StableOn q L U γ u)
    (he : EdgeBound q L U u M) :
    |(∑ a ∈ Ico L U, W a * u a) - ∑ a ∈ Ico L U, u a| ≤
      (δ + 2 * γ) * (∑ a ∈ Ico L U, u a) + 4 * q * M := by
  apply (estimate_counted hq hδ hγ hM hW hu hm hr he).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hδ₁ hγ]) (sum_nonneg hu)
  · have hc : ((cuts q L U).card : ℝ) ≤ 2 := by exact_mod_cast card_cuts_le_two (L := L) (U := U) hq
    calc
      _ ≤ 2 * ((1 + δ) * q * M) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hδ₁ (mul_nonneg (Nat.cast_nonneg q) hM)]

/-- Literal endpoint-value version. If weights are comparable even on the two clipped
pieces (`γ ≤ 1`), there is no need to supply a separate cap `M`. -/
theorem estimate_endpoints {q L U : ℕ} {W u : ℕ → ℝ} {δ γ : ℝ} (hq : 0 < q) (hLU : L < U)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hW : ∀ a ∈ Ico L U, 0 ≤ W a)
    (hu : ∀ a ∈ Ico L U, 0 ≤ u a) (hm : MassOn q L U δ W)
    (hr : ∀ a ∈ Ico L U, ∀ b ∈ Ico L U, a / q = b / q → u a ≤ (1 + γ) * u b) :
    |(∑ a ∈ Ico L U, W a * u a) - ∑ a ∈ Ico L U, u a| ≤
      (δ + 2 * γ) * (∑ a ∈ Ico L U, u a) + 8 * q * max (u L) (u (U - 1)) := by
  let M := max (u L) (u (U - 1))
  have hM : 0 ≤ M := (hu L (mem_Ico.mpr ⟨le_rfl, hLU⟩)).trans (le_max_left ..)
  have hs : StableOn q L U γ u := fun k hk a ha b hb ↦ hr a (hk ha) b (hk hb)
    (((mem_block_iff hq).1 ha).trans ((mem_block_iff hq).1 hb).symm)
  apply (estimate hq hδ hδ₁ hγ (mul_nonneg (by linarith) hM) hW hu hm hs (edgeBound_of_ratio hq hγ hr)).trans
  apply add_le_add_right
  change 4 * (q : ℝ) * ((1 + γ) * M) ≤ 8 * q * M
  nlinarith only [mul_le_mul_of_nonneg_right hγ₁ (mul_nonneg (Nat.cast_nonneg q) hM)]

open E66Weight Real

/-- The shifted logarithm in the numerator grows more slowly than the denominator,
even on the step from zero to one. -/
theorem w_antitone : Antitone w := by
  apply antitone_nat_of_succ_le
  intro i
  let x : ℝ := i + 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : 0 ≤ x - 1 := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hd : log (x + 1) - log x ≤ x⁻¹ := calc
    _ = log ((x + 1) / x) := (log_div (by positivity) hx.ne').symm
    _ ≤ (x + 1) / x - 1 := log_le_sub_one_of_pos (by positivity)
    _ = _ := by field_simp; ring
  have hstep : log (x + 1) * (x - 1) ≤ log x * x := by
    nlinarith only [one_sub_inv_le_log_of_pos hx, mul_le_mul_of_nonneg_left hd hx', mul_inv_cancel₀ hx.ne']
  unfold w logShift
  apply sqrt_le_sqrt
  rw [Nat.cast_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  dsimp [x] at hstep
  simpa only [show (i : ℝ) + 1 + 2 = i + 2 + 1 by ring, show (i : ℝ) + 2 - 1 = i + 1 by ring,
    show (i : ℝ) + 1 + 1 = i + 2 by ring] using hstep

/-- One rectangular ratio bound. Only the ratio of the *denominators* is needed. -/
theorem w_le_sqrt_mul {a b : ℕ} {R : ℝ} (hR : 1 ≤ R) (hab : (b : ℝ) + 1 ≤ R * (a + 1)) :
    w a ≤ √R * w b := by
  rcases le_total a b with h | h
  · unfold w
    rw [← sqrt_mul (by linarith : 0 ≤ R)]
    apply sqrt_le_sqrt
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ logShift b * (b + 1) := mul_le_mul_of_nonneg_right (logShift_mono h) (by positivity)
      _ ≤ logShift b * (R * (a + 1)) := mul_le_mul_of_nonneg_left hab (logShift_pos _).le
      _ = _ := by ring
  · exact (w_antitone h).trans (le_mul_of_one_le_left (w_pos _).le (one_le_sqrt.mpr hR))

/-- Dimensionless displacement error `d/(H+1)` with central margin `H`. -/
def rel (d H : ℕ) : ℝ := (d : ℝ) / ((H : ℝ) + 1)

theorem rel_nonneg (d H : ℕ) : 0 ≤ rel d H := by unfold rel; positivity

theorem w_le_of_near {a b H d : ℕ} (hH : H ≤ a) (hd : b ≤ a + d) : w a ≤ √(1 + rel d H) * w b := by
  apply w_le_sqrt_mul (by linarith [rel_nonneg d H])
  have hr : (d : ℝ) ≤ rel d H * (a + 1) := calc
    _ = rel d H * (H + 1) := by rw [rel, div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hH 1) (rel_nonneg ..)
  have hb : (b : ℝ) ≤ a + d := by exact_mod_cast hd
  linarith

/-- Comparing two weights costs one common ratio, not its square. -/
theorem w_mul_le_of_near {a b c e H d : ℕ} (ha : H ≤ a) (hb : H ≤ b) (hc : c ≤ a + d) (he : e ≤ b + d) :
    w a * w b ≤ (1 + rel d H) * (w c * w e) := calc
  _ ≤ (√(1 + rel d H) * w c) * (√(1 + rel d H) * w e) := mul_le_mul
    (w_le_of_near ha hc) (w_le_of_near hb he) (w_pos _).le (mul_nonneg (sqrt_nonneg _) (w_pos _).le)
  _ = _ := by rw [mul_mul_mul_comm, mul_self_sqrt (by linarith [rel_nonneg d H])]

/-- The strictly next grid point, including when `a` is itself a multiple of `Q`. -/
def nextGrid (Q a : ℕ) : ℕ := (a / Q + 1) * Q

/-- A rightward perturbation by at most `d`, not necessarily monotone or periodic. -/
def UpTo (d : ℕ) (f : ℕ → ℕ) : Prop := ∀ a, a ≤ f a ∧ f a ≤ a + d

theorem nextGrid_upTo {Q d : ℕ} (hQ : 0 < Q) (hd : Q ≤ d) : UpTo d (nextGrid Q) := by
  intro a
  have h := (Nat.div_eq_iff hQ).mp (rfl : a / Q = a / Q)
  simp only [nextGrid, Nat.add_mul, Nat.one_mul]; omega

/-- The existing `E66Weight.w` evaluated at the two perturbed sites of an antidiagonal. -/
def pairWeight (n : ℕ) (f g : ℕ → ℕ) (a : ℕ) : ℝ := w (f a) * w (g (n - a))

theorem pairWeight_pos (n a : ℕ) (f g : ℕ → ℕ) : 0 < pairWeight n f g a := mul_pos (w_pos _) (w_pos _)

theorem pairWeight_ratio {q k n H d a b : ℕ} {f g : ℕ → ℕ} (hf : UpTo d f) (hg : UpTo d g)
    (ha : H ≤ a) (ha' : H ≤ n - a) (hab : a ∈ block q k) (hbb : b ∈ block q k) :
    pairWeight n f g a ≤ (1 + rel (q + d) H) * pairWeight n f g b := by
  simp only [block, mem_Ico, Nat.add_mul, Nat.one_mul] at hab hbb
  have h₁ := hf a; have h₂ := hf b; have h₃ := hg (n-a); have h₄ := hg (n-b)
  apply w_mul_le_of_near <;> omega

theorem pairWeight_stable {q n L U H d : ℕ} {f g : ℕ → ℕ} (hL : H ≤ L) (hU : U + H ≤ n + 1)
    (hf : UpTo d f) (hg : UpTo d g) : StableOn q L U (rel (q + d) H) (pairWeight n f g) := by
  intro k hk a ha b hb
  have hi := mem_Ico.mp (hk ha)
  exact pairWeight_ratio hf hg (by omega) (by omega) ha hb

/-- Pointwise comparison with the unrounded model. -/
theorem pairWeight_sandwich {n H d a : ℕ} {f g : ℕ → ℕ} (hf : UpTo d f) (hg : UpTo d g)
    (ha : H ≤ a) (ha' : H ≤ n - a) :
    pairWeight n f g a ≤ w a * w (n - a) ∧ w a * w (n - a) ≤ (1 + rel d H) * pairWeight n f g a :=
  ⟨mul_le_mul (w_antitone (hf a).1) (w_antitone (hg _).1) (w_pos _).le (w_pos _).le,
    w_mul_le_of_near ha ha' (hf a).2 (hg _).2⟩

/-- Uniform endpoint-weight cap on the trimmed antidiagonal. -/
def edgeScale (n H : ℕ) : ℝ := logShift n / √(((H : ℝ) + 1) * ((n - H : ℕ) + 1 : ℝ))

theorem edgeScale_nonneg (n H : ℕ) : 0 ≤ edgeScale n H := div_nonneg (logShift_pos _).le (sqrt_nonneg _)

theorem w_mul_le_edgeScale {n H a : ℕ} (ha : a ≤ n) (h₁ : H ≤ a) (h₂ : H ≤ n - a) :
    w a * w (n - a) ≤ edgeScale n H := by
  have he : (a : ℝ) + ((n - a : ℕ) : ℝ) = n := by exact_mod_cast Nat.add_sub_of_le ha
  have h₁' : (H : ℝ) ≤ a := by exact_mod_cast h₁
  have h₂' : (H : ℝ) ≤ ((n - a : ℕ) : ℝ) := by exact_mod_cast h₂
  have hden : ((H : ℝ) + 1) * ((n - H : ℕ) + 1 : ℝ) ≤ ((a : ℝ) + 1) * ((n - a : ℕ) + 1 : ℝ) := by
    rw [Nat.cast_sub (h₁.trans ha), ← he]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁') (sub_nonneg.mpr h₂')]
  rw [w, w, sqrt_div (logShift_pos _).le, sqrt_div (logShift_pos _).le, div_mul_div_comm, edgeScale,
    ← sqrt_mul (by positivity : 0 ≤ (a : ℝ) + 1)]
  apply div_le_div₀ (logShift_pos n).le _ (sqrt_pos.2 (by positivity)) (sqrt_le_sqrt hden)
  calc
    _ ≤ √(logShift n) * √(logShift n) := mul_le_mul (sqrt_le_sqrt (logShift_mono ha))
      (sqrt_le_sqrt (logShift_mono (Nat.sub_le ..))) (sqrt_nonneg _) (sqrt_nonneg _)
    _ = _ := mul_self_sqrt (logShift_pos n).le

/-- A uniform upper bound in the same logarithmic normalization as the convolution limit.
This uses the Wallis comparison and exact binomial mass proved in `E66Weight`. -/
theorem sum_model_le {n L U : ℕ} (hU : U ≤ n + 1) :
    (∑ a ∈ Ico L U, w a * w (n - a)) ≤ π * logShift n := by
  have hw {t : ℕ} (ht : t ≤ n) : w t ≤ b t * (√π * √(logShift n)) := by
    have h := (inv_le_iff_one_le_mul₀ (sqrt_pos.2 pi_pos)).1 (inv_sqrt_pi_le_regular t)
    rw [w, sqrt_div (logShift_pos _).le, div_le_iff₀ (sqrt_pos.2 (by positivity))]
    have h' := mul_le_mul_of_nonneg_right h (sqrt_nonneg (logShift n))
    calc
      _ ≤ √(logShift n) := sqrt_le_sqrt (logShift_mono ht)
      _ ≤ _ := by linarith only [h']
  calc
    _ ≤ ∑ a ∈ range (n + 1), w a * w (n-a) := sum_le_sum_of_subset_of_nonneg
      (fun a ha ↦ mem_range.mpr ((mem_Ico.mp ha).2.trans_le hU)) (fun a _ _ ↦ mul_nonneg (w_pos _).le (w_pos _).le)
    _ ≤ ∑ a ∈ range (n + 1), (b a * b (n-a)) * (π * logShift n) := by
      apply sum_le_sum
      intro a ha
      have h := mul_le_mul (hw (Nat.le_of_lt_succ (mem_range.mp ha))) (hw (Nat.sub_le n a))
        (w_pos (n-a)).le (mul_nonneg (b_pos _).le (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
      convert h using 1
      rw [mul_mul_mul_comm (b a) (√π * √(logShift n)), ← sq, mul_pow, sq_sqrt pi_pos.le, sq_sqrt (logShift_pos n).le]
    _ = _ := by rw [← sum_mul, sum_b_mul_b, one_mul]

variable {n q L U H d Qo Qn : ℕ} {W : ℕ → ℝ} {δ : ℝ}

private theorem margins {a : ℕ} (hL : H ≤ L) (hU : U + H ≤ n + 1) (hi : a ∈ Ico L U) :
    a ≤ n ∧ H ≤ a ∧ H ≤ n - a := by have := mem_Ico.mp hi; omega

/-- Window estimate for any two rightward perturbations. One may take
`H = min L (n+1-U)`; the error parameters do not involve the number of blocks. -/
theorem pairWeight_estimate {f g : ℕ → ℕ} (hq : 0 < q) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hL : H ≤ L) (hU : U + H ≤ n + 1) (hf : UpTo d f) (hg : UpTo d g)
    (hW : ∀ a ∈ Ico L U, 0 ≤ W a) (hm : MassOn q L U δ W) :
    |(∑ a ∈ Ico L U, W a * pairWeight n f g a) - ∑ a ∈ Ico L U, pairWeight n f g a| ≤
      (δ + 2 * rel (q + d) H) * (∑ a ∈ Ico L U, pairWeight n f g a) + 4 * q * edgeScale n H := by
  apply estimate hq hδ hδ₁ (rel_nonneg ..) (edgeScale_nonneg ..) hW (fun a _ ↦ (pairWeight_pos ..).le)
    hm (pairWeight_stable hL hU hf hg)
  intro a ha _
  obtain ⟨han, h₁, h₂⟩ := margins hL hU ha
  exact (pairWeight_sandwich hf hg h₁ h₂).1.trans (w_mul_le_edgeScale han h₁ h₂)

/-- The original unrounded `w(a) w(n-a)` requires only `γ = q/(H+1)`. -/
theorem model_estimate (hq : 0 < q) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hL : H ≤ L) (hU : U + H ≤ n + 1)
    (hW : ∀ a ∈ Ico L U, 0 ≤ W a) (hm : MassOn q L U δ W) :
    |(∑ a ∈ Ico L U, W a * (w a * w (n - a))) - ∑ a ∈ Ico L U, w a * w (n - a)| ≤
      (δ + 2 * rel q H) * (∑ a ∈ Ico L U, w a * w (n - a)) + 4 * q * edgeScale n H := by
  have hid : UpTo 0 id := by simp [UpTo]
  simpa [pairWeight] using pairWeight_estimate hq hδ hδ₁ hL hU hid hid hW hm

/-- Both grid widths may differ; neither divisibility nor phase alignment with `q` is needed. -/
theorem nextGrid_estimate (hq : 0 < q) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hL : H ≤ L) (hU : U + H ≤ n + 1)
    (ho : 0 < Qo) (hn : 0 < Qn) (hW : ∀ a ∈ Ico L U, 0 ≤ W a) (hm : MassOn q L U δ W) :
    let u := pairWeight n (nextGrid Qo) (nextGrid Qn)
    |(∑ a ∈ Ico L U, W a * u a) - ∑ a ∈ Ico L U, u a| ≤
      (δ + 2 * rel (q + max Qo Qn) H) * (∑ a ∈ Ico L U, u a) + 4 * q * edgeScale n H :=
  pairWeight_estimate hq hδ hδ₁ hL hU (nextGrid_upTo ho (le_max_left ..))
    (nextGrid_upTo hn (le_max_right ..)) hW hm

/-- Compare the *masked perturbed* sum directly to the *unmasked unperturbed* sum. -/
theorem pairWeight_estimate_model {f g : ℕ → ℕ} (hq : 0 < q) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hL : H ≤ L) (hU : U + H ≤ n + 1) (hf : UpTo d f) (hg : UpTo d g)
    (hW : ∀ a ∈ Ico L U, 0 ≤ W a) (hm : MassOn q L U δ W) :
    |(∑ a ∈ Ico L U, W a * pairWeight n f g a) - ∑ a ∈ Ico L U, w a * w (n - a)| ≤
      (δ + 2 * rel (q + d) H + rel d H) * (∑ a ∈ Ico L U, w a * w (n - a)) + 4 * q * edgeScale n H := by
  let S := ∑ a ∈ Ico L U, pairWeight n f g a
  let T := ∑ a ∈ Ico L U, w a * w (n-a)
  have hs a (ha : a ∈ Ico L U) := pairWeight_sandwich hf hg (margins hL hU ha).2.1 (margins hL hU ha).2.2
  have hST : S ≤ T := sum_le_sum fun a ha ↦ (hs a ha).1
  have hTS : T ≤ (1 + rel d H) * S := by
    dsimp only [T, S]; rw [mul_sum]; exact sum_le_sum fun a ha ↦ (hs a ha).2
  have herr : |S - T| ≤ rel d H * T := by
    rw [abs_of_nonpos (sub_nonpos.mpr hST)]
    linarith only [hTS, mul_le_mul_of_nonneg_left hST (rel_nonneg d H)]
  calc
    _ ≤ |(∑ a ∈ Ico L U, W a * pairWeight n f g a) - S| + |S - T| := abs_sub_le ..
    _ ≤ ((δ + 2 * rel (q+d) H) * S + 4 * q * edgeScale n H) + rel d H * T :=
      add_le_add (pairWeight_estimate hq hδ hδ₁ hL hU hf hg hW hm) herr
    _ ≤ _ := by
      change _ ≤ (δ + 2 * rel (q+d) H + rel d H) * T + _
      linarith only [mul_le_mul_of_nonneg_left hST (show 0 ≤ δ + 2 * rel (q+d) H by linarith [rel_nonneg (q+d) H])]

/-- Explicit log-scale error for using the two next-macro biases in place of the raw
model. In the edge coefficient the denominator is `sqrt((H+1)(n-H+1))`. -/
theorem nextGrid_estimate_log (hq : 0 < q) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hL : H ≤ L) (hU : U + H ≤ n + 1)
    (ho : 0 < Qo) (hn : 0 < Qn) (hW : ∀ a ∈ Ico L U, 0 ≤ W a) (hm : MassOn q L U δ W) :
    let d := max Qo Qn
    |(∑ a ∈ Ico L U, W a * pairWeight n (nextGrid Qo) (nextGrid Qn) a) - ∑ a ∈ Ico L U, w a * w (n - a)| ≤
      ((δ + 2 * rel (q + d) H + rel d H) * π + 4 * q / √(((H : ℝ) + 1) * ((n - H : ℕ) + 1 : ℝ))) * logShift n := by
  dsimp only
  apply (pairWeight_estimate_model hq hδ hδ₁ hL hU (nextGrid_upTo ho (le_max_left Qo Qn))
    (nextGrid_upTo hn (le_max_right ..)) hW hm).trans
  let C := δ + 2 * rel (q + max Qo Qn) H + rel (max Qo Qn) H
  have hC : 0 ≤ C := by dsimp [C]; linarith [rel_nonneg (q + max Qo Qn) H, rel_nonneg (max Qo Qn) H]
  calc
    _ ≤ C * (π * logShift n) + 4 * q * edgeScale n H := add_le_add_left
      (mul_le_mul_of_nonneg_left (sum_model_le (by omega : U ≤ n+1)) hC) _
    _ = _ := by dsimp [C, edgeScale]; ring

/-- A convenient `H_min` rule: if both grids are at most the window and `B*q ≤ H+1`,
the normalized absolute error is at most `π*δ + (5*π+4)/B`. -/
theorem nextGrid_estimate_buffer {B : ℝ} (hB : 0 < B) (hq : 0 < q) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hLU : L < U) (hL : H ≤ L) (hU : U + H ≤ n + 1) (hbuf : B * q ≤ (H : ℝ) + 1)
    (ho : 0 < Qo) (hn : 0 < Qn) (ho' : Qo ≤ q) (hn' : Qn ≤ q)
    (hW : ∀ a ∈ Ico L U, 0 ≤ W a) (hm : MassOn q L U δ W) :
    |(∑ a ∈ Ico L U, W a * pairWeight n (nextGrid Qo) (nextGrid Qn) a) - ∑ a ∈ Ico L U, w a * w (n - a)| /
      logShift n ≤ π * δ + (5 * π + 4) / B := by
  let d := max Qo Qn
  have hd : (d : ℝ) ≤ q := by exact_mod_cast max_le ho' hn'
  have hqB : rel q H ≤ 1 / B := (div_le_div_iff₀ (by positivity) hB).2 (by linarith only [hbuf])
  have hdB : rel d H ≤ 1 / B := (div_le_div_of_nonneg_right hd (by positivity : 0 ≤ (H : ℝ) + 1)).trans hqB
  have hadd : rel (q+d) H = rel q H + rel d H := by simp [rel, add_div]
  have hs : (H : ℝ) + 1 ≤ √(((H : ℝ) + 1) * ((n - H : ℕ) + 1 : ℝ)) := by
    apply le_sqrt_of_sq_le
    rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show H + 1 ≤ n - H + 1 by omega)) (by positivity)
  have he : (q : ℝ) / √(((H : ℝ) + 1) * ((n - H : ℕ) + 1 : ℝ)) ≤ 1 / B :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hs).trans hqB
  apply (div_le_iff₀ (logShift_pos n)).2
  apply (nextGrid_estimate_log hq hδ hδ₁ hL hU ho hn hW hm).trans
  apply mul_le_mul_of_nonneg_right _ (logShift_pos n).le
  change (δ + 2 * rel (q+d) H + rel d H) * π + _ ≤ _
  rw [hadd]
  have hc : δ + 2 * (rel q H + rel d H) + rel d H ≤ δ + 5 * (1 / B) := by linarith
  calc
    _ ≤ (δ + 5 * (1 / B)) * π + 4 * (1 / B) := add_le_add
      (mul_le_mul_of_nonneg_right hc pi_pos.le) (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
    _ = _ := by ring

end E66Window
