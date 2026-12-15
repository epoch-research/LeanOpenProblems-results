import Submission.ClockBase

/-! Passing from the clock geometry and reserved designs to valid windows. -/
namespace Erdos66.Clock
open Filter Finset Real
noncomputable section

variable {S : Stock} {m : ℝ → ℕ} {B : Book} {I : Finset ℕ} {u a b : ℕ}

/-- At large levels even the preceding level is past all the exceptional slots. -/
private lemma gifts (made : Constructed S m B) :
    ∀ᶠ u : ℕ in atTop, ∀ i, u ≤ freq m B.D i + 1 →
      Gift S.f S.K (B.rank i) (B.D i) (B.des i) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp made.provided
  let f := fun i ↦ freq m B.D i + 1
  filter_upwards [eventually_gt_atTop ((range n).sup f)] with u hu
  intro i hi
  apply hn
  exact le_of_not_gt fun h ↦ hu.not_ge (hi.trans (Finset.le_sup (f := f) (mem_range.mpr h)))

private lemma rank_bounds (t : Timed B m) {i : ℕ}
    (h : u ≤ freq m B.D i + 1 ∧ freq m B.D i ≤ u) :
    u ≤ B.rank i + 1 ∧ B.rank i ∈ levels u := by
  rw [t.rank, priority, prio]
  exact ⟨h.1.trans (Nat.succ_le_succ (Nat.left_le_pair ..)),
    mem_biUnion.mpr ⟨freq m B.D i, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_succ_of_le h.2)),
      mem_image_of_mem _ (mem_range.mpr (Nat.mod_lt i (Nat.succ_pos _)))⟩⟩

/-- An injectively ranked set uses each factor of the prefix at most once. -/
private lemma bran_prefix (made : Constructed S m B) (hinj : Set.InjOn B.rank I)
    {n : ℕ} (hlt : ∀ i ∈ I, B.rank i < n) :
    B.bran I ≤ ∏ r ∈ range n, 2 * S.K r := by
  have hsub : I.image B.rank ⊆ range n := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (hlt i hi)
  calc
    B.bran I = ∏ r ∈ I.image B.rank, 2 * S.K r := by
      rw [prod_image hinj]
      simp only [Book.bran, made.cap]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le' hsub fun r _ _ ↦ Nat.mul_pos (by decide) (S.good r)

private lemma bran_bound (made : Constructed S m B) (hinj : Set.InjOn B.rank I)
    (hl : ∀ i ∈ I, B.rank i ∈ levels u) : B.bran I ≤ (S.f u).G := by
  rcases I.eq_empty_or_nonempty with rfl | h
  · simpa [Book.bran] using (S.f u).hG
  obtain ⟨i, hi, hmax⟩ := exists_max_image I B.rank h
  refine le_trans ?_ (S.limit _ _ (hl i hi))
  exact bran_prefix made hinj fun j hj ↦ Nat.lt_succ_of_le (hmax j hj)

private lemma load_bound (made : Constructed S m B) (hinj : Set.InjOn B.rank I) (i : ℕ) :
    B.load I i ≤ budget S.K (B.rank i) := by
  rw [Book.load, made.cap, budget, prod_range_succ]
  apply Nat.mul_le_mul_right
  exact bran_prefix made (hinj.mono (coe_subset.mpr (filter_subset _ _))) fun j hj ↦
    (mem_filter.mp hj).2

/-- Rounding the exponential up costs at most one on the log scale. -/
private lemma log_hashes (made : Constructed S m B) (a : ℕ) :
    S.rate (m a) * a ≤ log (B.hashes a) ∧ log (B.hashes a) ≤ S.rate (m a) * a + 1 := by
  let x := S.rate (m a) * (a : ℝ)
  have hr : 0 ≤ S.rate (m a) :=
    (mul_nonneg (S.f (m a)).hg.le (by norm_num : (0:ℝ) ≤ 2)).trans (S.rate_lo _ _ le_rfl)
  have hx : 0 ≤ x := mul_nonneg hr (Nat.cast_nonneg _)
  have hc := Nat.le_ceil (exp x)
  rw [made.hash, hashes]
  constructor
  · exact (log_exp x).symm.trans_le (log_le_log (exp_pos _) hc)
  · apply (log_le_iff_le_exp ((exp_pos x).trans_le hc)).mpr
    calc
      _ ≤ exp x + 1 := (Nat.ceil_lt_add_one (exp_pos x).le).le
      _ ≤ exp x * 2 := by linarith only [one_le_exp hx]
      _ ≤ exp x * exp 1 := mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos _).le
      _ = _ := (exp_add x 1).symm

private lemma hash_lower (made : Constructed S m B) (ha : (S.f u).Close a b) (hu : m a ≤ u) :
    (S.f u).γ * b ≤ log (B.hashes a) := by
  have hb : (b : ℝ) ≤ 2 * a := by
    have h := ha.2
    unfold Params.α at h
    have h0 := Nat.cast_nonneg (α := ℝ) b
    linarith only [h0, h, mul_le_mul_of_nonneg_right (S.f u).hb' h0]
  calc
    _ ≤ (S.f u).γ * (2 * a) := mul_le_mul_of_nonneg_left hb (S.f u).hg.le
    _ = (S.f u).γ * 2 * a := (mul_assoc ..).symm
    _ ≤ S.rate (m a) * a := mul_le_mul_of_nonneg_right (S.rate_lo u _ hu) (Nat.cast_nonneg _)
    _ ≤ _ := (log_hashes made a).1

/-- The rate and the rounding error each consume at most an eighth of the slack. -/
private lemma hash_upper (made : Constructed S m B) (hH : S.H u ≤ b)
    (ha : a ≤ b) (hu : u ≤ m a + 1) :
    ((S.f u).G : ℝ) * log (B.hashes a) ≤ (S.f u).slack / 4 * b := by
  have h0 := (S.f u).hs.le
  have hG := (S.hashes u).trans (mul_le_mul_of_nonneg_left hH h0)
  calc
    _ ≤ ((S.f u).G : ℝ) * (S.rate (m a) * a + 1) :=
      mul_le_mul_of_nonneg_left (log_hashes made a).2 (Nat.cast_nonneg _)
    _ = (S.f u).G * S.rate (m a) * a + (S.f u).G := by rw [mul_add, mul_one, ← mul_assoc]
    _ ≤ (S.f u).slack / 8 * b + (S.f u).G :=
      add_le_add_left (mul_le_mul (S.rate_hi _ _ hu) (Nat.cast_le.mpr ha)
        (Nat.cast_nonneg _) (div_nonneg h0 (by norm_num))) _
    _ ≤ _ := by linarith only [hG]

theorem windows (geo : Geometry) {S : Stock} {m : ℝ → ℕ} {B : Book}
    (hm : Meter m S.H) (made : Constructed S m B) :
    ∀ᶠ b : ℕ in Filter.atTop, B.Valid (S.f (m b)) b := by
  have mt : Tendsto (fun b : ℕ ↦ m b) atTop atTop :=
    hm.2.2.1.comp tendsto_natCast_atTop_atTop
  filter_upwards [geo hm made.toTimed, mt.eventually S.shape,
    tendsto_natCast_atTop_atTop.eventually hm.2.2.2, mt.eventually (gifts made)] with b hg hs hH gift
  intro a ha
  obtain ⟨hgeo, ⟨ha₁, ha₂⟩, hfreq, hinj, hd⟩ := hg _ hs _ ha
  have hrank (i : ℕ) (hi : i ∈ B.band a b) := rank_bounds made.toTimed (hfreq i hi)
  have given (i : ℕ) (hi : i ∈ B.band a b) := gift i (hfreq i hi).1
  have hdes (i : ℕ) (hi : i ∈ B.band a b) := (given i hi).2 _ (hrank i hi).1
  refine ⟨hgeo, fun i hi ↦ (hdes i hi).1, ?_, ?_,
    bran_bound made hinj (fun i hi ↦ (hrank i hi).2), hash_lower made ha ha₂, ?_⟩
  · intro i _
    rw [made.cap]
    exact S.good _
  · intro i hi
    rw [made.cap]
    exact (given i hi).1
  intro i hi
  have hl := load_bound made hinj i
  have hG : (B.load (B.band a b) i : ℝ) ≤ (S.f (m b)).G :=
    Nat.cast_le.mpr (hl.trans (S.limit _ _ (hrank i hi).2))
  have hlabel := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (log_natCast_nonneg (B.des i).labels.card)).trans
    ((hdes i hi).2.trans (mul_le_mul_of_nonneg_left (hd i hi).2
      (div_nonneg (S.f _).hs.le (by norm_num))))
  have hh (c : ℕ) (hc : c ≤ b) (hu : m b ≤ m c + 1) :=
    (mul_le_mul_of_nonneg_right hG (log_natCast_nonneg (B.hashes c))).trans
      (hash_upper made hH.1 hc hu)
  rw [mul_add, mul_add]
  linarith only [hlabel, hh a ha.1 ha₁, hh b le_rfl (Nat.le_succ _),
    mul_nonneg (S.f (m b)).hs.le (Nat.cast_nonneg (α := ℝ) b)]

end
end Erdos66.Clock
