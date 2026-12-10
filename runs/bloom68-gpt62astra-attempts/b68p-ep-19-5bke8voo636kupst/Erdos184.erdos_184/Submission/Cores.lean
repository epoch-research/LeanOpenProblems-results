import Submission.Graph

/-! # Real-threshold cores and the two-threshold retirement step

`kCore S E h` is the greatest subset of `S` of internal minimum degree at least `h`.
Peeling charges each lost edge to the first of its endpoints removed. In particular the
outside edge budget uses no factor of two.

`stable_core_thresholds` retains the natural logarithm, `c₀ = 1/(log N)^12`,
`cᵢ₊₁ = cᵢ^100` and `R = 100^8`. Instead of bounding a prescribed number of steps,
we use the accumulated growth `R^i |K₀| ≤ |Kᵢ|` at a stable step. In the non-small
case this gives `(100^i)^8 ≤ (log N)^2`, enough for the eventual degree estimate.
-/

namespace EG

open Finset

/-- Minimum degree tested against a real threshold; the empty set qualifies vacuously. -/
def CoreDegree (E : Edges) (T : Vert) (h : ℝ) : Prop :=
  ∀ v ∈ T, h ≤ ((nb E T v).card : ℝ)

/-- All qualifying subsets are contained in their union, which itself qualifies. -/
noncomputable def kCore (S : Vert) (E : Edges) (h : ℝ) : Vert := by
  classical
  exact (S.powerset.filter (fun T => CoreDegree E T h)).biUnion id

private theorem core_nb_mono (E : Edges) {A B : Vert} (hAB : A ⊆ B) (v : ℕ) :
    ((nb E A v).card : ℝ) ≤ (nb E B v).card := by
  exact_mod_cast card_le_card (Finset.filter_subset_filter _ hAB)

theorem kCore_subset (S : Vert) (E : Edges) (h : ℝ) : kCore S E h ⊆ S := by
  classical
  intro v hv
  obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv
  exact mem_powerset.mp (mem_filter.mp hT).1 hvT

theorem subset_kCore {S T : Vert} {E : Edges} {h : ℝ} (hT : T ⊆ S) (hd : CoreDegree E T h) :
    T ⊆ kCore S E h := by
  classical
  exact subset_biUnion_of_mem id (mem_filter.mpr ⟨mem_powerset.mpr hT, hd⟩)

theorem kCore_degree (S : Vert) (E : Edges) (h : ℝ) : CoreDegree E (kCore S E h) h := by
  classical
  intro v hv
  obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv
  obtain ⟨hTS, hd⟩ := mem_filter.mp hT
  exact (hd v hvT).trans (core_nb_mono E (subset_kCore (mem_powerset.mp hTS) hd) v)

/-- Lowering the threshold can only enlarge the core. -/
theorem kCore_antitone (S : Vert) (E : Edges) : Antitone (kCore S E) := by
  intro a b hab
  exact subset_kCore (kCore_subset S E b) fun v hv => hab.trans (kCore_degree S E b v hv)

/-- Removing `v` loses at most its current degree in edges. -/
private theorem inside_erase_charge (E : Edges) (T : Vert) (v : ℕ) :
    (inside E T).card ≤ (inside E (T.erase v)).card + (nb E T v).card := by
  classical
  have hsub : inside E T ⊆ inside E (T.erase v) ∪ (nb E T v).image (Sym2.mk v) := by
    intro e he
    obtain ⟨heE, heT⟩ := mem_filter.mp he
    by_cases hv : v ∈ e
    · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
        ⟨heT w (Sym2.mem_mk_right v w), heE⟩))
    · exact mem_union_left _ (mem_filter.mpr ⟨heE, fun w hw =>
        mem_erase.mpr ⟨fun h => hv (h ▸ hw), heT w hw⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

/-- The sharp peeling budget counts only the vertices actually removed. It holds even
for negative `h` (then no vertices are removed). -/
theorem kCore_peeling {S : Vert} {E : Edges} (hOn : On S E) (h : ℝ) :
    (E.card : ℝ) - (inside E (kCore S E h)).card ≤
      ((S.card : ℝ) - (kCore S E h).card) * h := by
  classical
  let K := kCore S E h
  have peel (T : Vert) (hKT : K ⊆ T) (hTS : T ⊆ S) :
      ((inside E T).card : ℝ) - (inside E K).card ≤ ((T.card : ℝ) - K.card) * h := by
    induction T using Finset.strongInduction with | H T ih => _
    by_cases hd : CoreDegree E T h
    · have heq : T = K := Finset.Subset.antisymm (subset_kCore hTS hd) hKT
      simp [heq]
    · obtain ⟨v, hv, hlow⟩ : ∃ v ∈ T, ((nb E T v).card : ℝ) < h := by
        simpa [CoreDegree] using hd
      have hvK : v ∉ K := fun hmem => hlow.not_ge <|
        (kCore_degree S E h v hmem).trans (core_nb_mono E hKT v)
      have hind := ih (T.erase v) (erase_ssubset hv) (subset_erase.mpr ⟨hKT, hvK⟩)
        ((erase_subset v T).trans hTS)
      have hc : ((T.erase v).card : ℝ) + 1 = T.card := by exact_mod_cast card_erase_add_one hv
      have he : ((inside E T).card : ℝ) ≤ (inside E (T.erase v)).card + ((nb E T v).card : ℝ) :=
        by exact_mod_cast inside_erase_charge E T v
      rw [← hc]
      linarith only [hind, hlow, he]
  have hall : inside E S = E := filter_true_of_mem fun e he => (hOn e he).2
  simpa only [hall, K] using peel S (kCore_subset S E h) (Subset.refl S)

/-- Edges with at least one endpoint outside a nonnegative-threshold core. -/
theorem kCore_edge_budget {S : Vert} {E : Edges} (hOn : On S E) {h : ℝ} (hh : 0 ≤ h) :
    (E.card : ℝ) - (inside E (kCore S E h)).card ≤ S.card * h :=
  (kCore_peeling hOn h).trans (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hh)

/-- The peeling estimate in terms of the actual remainder and a relative threshold. -/
theorem kCore_off_edges {S : Vert} {E : Edges} (hOn : On S E) {c : ℝ} (hc : 0 ≤ c) :
    ((E \ inside E (kCore S E (S.card * c))).card : ℝ) ≤ (S.card : ℝ) ^ 2 * c := by
  classical
  have hsub : inside E (kCore S E (S.card * c)) ⊆ E := filter_subset ..
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  exact (kCore_edge_budget hOn (mul_nonneg (Nat.cast_nonneg _) hc)).trans_eq (by ring)

/-- Incidences going from `A ⊆ T` to the outside of `T` count distinct off-`T` edges. -/
theorem ec_to_outside_le {S T A : Vert} (E : Edges) (hAT : A ⊆ T) :
    ec E A (S \ T) ≤ (E \ inside E T).card := by
  classical
  rw [ec, ← card_sigma]
  apply card_le_card_of_injOn (fun p : Σ _ : ℕ, ℕ => s(p.1, p.2))
  · rintro ⟨u, w⟩ hp
    obtain ⟨hw, he⟩ := mem_filter.mp (mem_sigma.mp hp).2
    exact mem_sdiff.mpr ⟨he, fun hin => (mem_sdiff.mp hw).2
      ((mem_filter.mp hin).2 w (Sym2.mem_mk_right u w))⟩
  · rintro ⟨u, w⟩ hp ⟨v, z⟩ hq heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim ((mem_sdiff.mp (mem_filter.mp (mem_sigma.mp hp).2).1).2
        (hAT (mem_sigma.mp hq).1))

/-- Vertices in `K₁` having more than `d` neighbors outside the buffer `K₂`. -/
noncomputable def coreExceptional (S : Vert) (E : Edges) (K₁ K₂ : Vert) (d : ℝ) : Vert := by
  classical
  exact K₁.filter fun u => d < ((nb E (S \ K₂) u).card : ℝ)

/-- The exceptional-vertex bound only needs the outside edge budget, not core maximality. -/
theorem coreExceptional_card_le {S K₁ K₂ : Vert} {E : Edges} {N c : ℝ} (hK : K₁ ⊆ K₂)
    (hN : 0 < N) (hc : 0 < c) (hoff : ((E \ inside E K₂).card : ℝ) ≤ N ^ 2 * c ^ 100) :
    ((coreExceptional S E K₁ K₂ (N * c ^ 30)).card : ℝ) ≤ N * c ^ 70 := by
  classical
  let H := coreExceptional S E K₁ K₂ (N * c ^ 30)
  have hH : H ⊆ K₁ := filter_subset ..
  have hd (u : ℕ) (hu : u ∈ H) : N * c ^ 30 ≤ ((nb E (S \ K₂) u).card : ℝ) :=
    le_of_lt (mem_filter.mp hu).2
  have hsum : (H.card : ℝ) * (N * c ^ 30) ≤ (ec E H (S \ K₂) : ℝ) := by
    simpa only [ec, Nat.cast_sum, sum_const, nsmul_eq_mul] using sum_le_sum hd
  apply (mul_le_mul_iff_left₀ (show 0 < N * c ^ 30 by positivity)).mp
  calc
    _ ≤ (ec E H (S \ K₂) : ℝ) := hsum
    _ ≤ ((E \ inside E K₂).card : ℝ) := by exact_mod_cast ec_to_outside_le E (hH.trans hK)
    _ ≤ N ^ 2 * c ^ 100 := hoff
    _ = _ := by ring

open Filter

/-- At some step growth stops, and up to that step one can retain the product of the
previous growth factors. Otherwise `a` would be a bounded strictly increasing sequence. -/
private theorem exists_stable_index {n R : ℕ} (hR : 1 ≤ R) (a : ℕ → ℕ) (ha : ∀ i, a i ≤ n) :
    ∃ i, R ^ i * a 0 ≤ a i ∧ a (i + 1) ≤ R * a i := by
  by_contra! h
  have hg (i : ℕ) : R ^ i * a 0 ≤ a i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (Nat.mul_le_mul_left R ih).trans (h i ih).le
  have hinc : StrictMono a := strictMono_nat_of_lt_succ fun i =>
    (Nat.le_mul_of_pos_left _ hR).trans_lt (h i (hg i))
  exact (Nat.not_succ_le_self n) ((hinc.id_le (n + 1)).trans (ha (n + 1)))

/-- With `x = log N` and `m = 100^i`, the size budget will give `m^8 ≤ x^2`.
We only use `m ≤ √x`, since `log x = o(√x)`. This avoids rounding a logarithmic
stopping index or fixing a numerical lower cutoff on `N`. -/
private theorem eventually_core_floor :
    ∀ᶠ N : ℝ in atTop, 0 < N ∧ 1 ≤ Real.log N ∧ ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ 8 ≤ (Real.log N) ^ 2 →
      N ^ (0.999 : ℝ) ≤ N * ((1 / (Real.log N) ^ 12) ^ m) ^ 100 := by
  have hsmall : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ Real.log x ≤ Real.sqrt x / 1200000 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (isLittleO_log_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).bound
        (show 0 < (1 / 1200000 : ℝ) by norm_num)] with x hx hb
    refine ⟨hx, ?_⟩
    simpa only [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.log_nonneg hx), one_div_mul_eq_div] using hb
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually hsmall]
    with N hN ⟨hx, hlog⟩
  refine ⟨hN, hx, ?_⟩
  intro m hm hm8
  let x := Real.log N
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_le : (m : ℝ) ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    apply le_of_pow_le_pow_left₀ two_ne_zero hx0
    calc
      ((m : ℝ) ^ 2) ^ 2 = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 8 := pow_le_pow_right₀ hm' (by decide)
      _ ≤ x ^ 2 := hm8
  have hmul := mul_le_mul hm_le hlog (Real.log_nonneg hx) (Real.sqrt_nonneg x)
  have hscale : 1200 * (m : ℝ) * Real.log x ≤ x / 1000 := by
    nlinarith only [hmul, Real.sq_sqrt hx0]
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hc : 0 < ((1 / x ^ 12) ^ m) ^ 100 := by positivity
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hN _) (mul_pos hN hc)).mp
  rw [Real.log_rpow hN, Real.log_mul hN.ne' hc.ne', Real.log_pow, Real.log_pow, one_div,
    Real.log_inv, Real.log_pow]
  push_cast
  linarith only [hscale]

/-- Certificate for the non-small alternative. The tight core is `K₁`; `K₂` is its
weak-core buffer. Both are the greatest cores at the stated thresholds. -/
structure StableCorePair (S : Vert) (E : Edges) (N c : ℝ) (K₁ K₂ : Vert) : Prop where
  pos : 0 < c
  le_initial : c ≤ 1 / (Real.log N) ^ 12
  threshold_floor : N ^ (0.999 : ℝ) ≤ N * c ^ 100
  first_core : K₁ = kCore S E (N * c)
  second_core : K₂ = kCore S E (N * c ^ 100)
  nested : K₁ ⊆ K₂
  subset : K₂ ⊆ S
  large : N / (Real.log N) ^ 2 < K₁.card
  growth : K₂.card ≤ 100 ^ 8 * K₁.card
  first_degree : CoreDegree E K₁ (N * c)
  second_degree : CoreDegree E K₂ (N * c ^ 100)
  off_edges : ((E \ inside E K₂).card : ℝ) ≤ N ^ 2 * c ^ 100
  exceptional : ((coreExceptional S E K₁ K₂ (N * c ^ 30)).card : ℝ) ≤ N * c ^ 70

/-- **Stable retirement thresholds.** Uniformly over all graphs on `n` vertices, for
sufficiently large `n`, either the initial core at degree `N / (log N)^12` is small, or two consecutive
cores are comparable in size and even the weaker degree threshold is at least `N^0.999`.
The small case also gives the actual edge budget for the sparse remainder. -/
theorem stable_core_thresholds :
    ∀ᶠ n : ℕ in atTop, ∀ (S : Vert) (E : Edges), S.card = n → On S E →
      let N : ℝ := n
      let x := Real.log N
      let K₀ := kCore S E (N * (1 / x ^ 12))
      ((K₀.card : ℝ) ≤ N / x ^ 2 ∧ CoreDegree E K₀ (N ^ (0.999 : ℝ)) ∧
        ((E \ inside E K₀).card : ℝ) ≤ N ^ 2 / x ^ 12) ∨
      ∃ c K₁ K₂, StableCorePair S E N c K₁ K₂ := by
  filter_upwards [eventually_core_floor.natCast_atTop] with n ⟨hN, hx, hfloor⟩
  intro S E hcard hOn
  subst n
  let N : ℝ := S.card
  let x := Real.log N
  let c₀ := 1 / x ^ 12
  let K₀ := kCore S E (N * c₀)
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₀1 : c₀ ≤ 1 := (div_le_one (pow_pos hxpos 12)).mpr (one_le_pow₀ hx)
  by_cases hsmall : (K₀.card : ℝ) ≤ N / x ^ 2
  · left
    have h₁ : ((1 : ℕ) : ℝ) ^ 8 ≤ x ^ 2 := by
      simpa only [Nat.cast_one, one_pow] using (one_le_pow₀ hx : 1 ≤ x ^ 2)
    have hmin : N ^ (0.999 : ℝ) ≤ N * c₀ ^ 100 := by
      simpa only [pow_one] using hfloor 1 le_rfl h₁
    have hweak : c₀ ^ 100 ≤ c₀ := pow_le_of_le_one hc₀.le hc₀1 (by decide)
    refine ⟨hsmall, fun v hv => (hmin.trans (mul_le_mul_of_nonneg_left hweak hN.le)).trans
      (kCore_degree S E _ v hv), ?_⟩
    exact (kCore_off_edges hOn hc₀.le).trans_eq (by change N ^ 2 * (1 / x ^ 12) = _; ring)
  · right
    let coeff (i : ℕ) := c₀ ^ (100 ^ i : ℕ)
    let K (i : ℕ) := kCore S E (N * coeff i)
    have hzero : K 0 = K₀ := by simp [K, coeff, K₀]
    have hstep (i : ℕ) : coeff (i + 1) = coeff i ^ 100 := by
      dsimp only [coeff]
      rw [pow_succ (100 : ℕ) i, pow_mul]
    have hb (i : ℕ) : (K i).card ≤ S.card := card_le_card (kCore_subset ..)
    obtain ⟨i, hg, hstop⟩ :=
      exists_stable_index (R := 100 ^ 8) (by decide) (fun i => (K i).card) hb
    let m : ℕ := 100 ^ i
    have hm1 : 1 ≤ m := one_le_pow₀ (by decide : 1 ≤ (100 : ℕ))
    -- R^i |K₀| ≤ |Kᵢ| ≤ N and |K₀| > N / x², so m^8 = R^i ≤ x².
    have hg' : (m : ℝ) ^ 8 * K₀.card ≤ N := by
      have hnat : ((100 : ℕ) ^ 8) ^ i * (K 0).card ≤ S.card := hg.trans (hb i)
      rw [hzero, ← pow_mul, Nat.mul_comm 8 i, pow_mul] at hnat
      dsimp only [N, m]
      exact_mod_cast hnat
    have hbig : N / x ^ 2 < (K₀.card : ℝ) := lt_of_not_ge hsmall
    have hm8 : (m : ℝ) ^ 8 ≤ x ^ 2 := by
      apply (mul_le_mul_iff_left₀ hN).mp
      calc
        (m : ℝ) ^ 8 * N ≤ (m : ℝ) ^ 8 * (K₀.card * x ^ 2) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hxpos 2)).mp hbig.le) (by positivity)
        _ = ((m : ℝ) ^ 8 * K₀.card) * x ^ 2 := (mul_assoc ..).symm
        _ ≤ N * x ^ 2 := mul_le_mul_of_nonneg_right hg' (sq_nonneg x)
        _ = x ^ 2 * N := mul_comm ..
    let c := coeff i
    let K₂ := kCore S E (N * c ^ 100)
    have hc : 0 < c := pow_pos hc₀ m
    have hle : c ≤ c₀ := pow_le_of_le_one hc₀.le hc₀1 (by omega : m ≠ 0)
    have hweak : c ^ 100 ≤ c := pow_le_of_le_one hc.le (hle.trans hc₀1) (by decide)
    have hK : K i ⊆ K₂ := kCore_antitone S E (mul_le_mul_of_nonneg_left hweak hN.le)
    have hKi : K₀ ⊆ K i := kCore_antitone S E (mul_le_mul_of_nonneg_left hle hN.le)
    have hnext : K (i + 1) = K₂ := by dsimp only [K, K₂, c]; rw [hstep]
    have hoff : ((E \ inside E K₂).card : ℝ) ≤ N ^ 2 * c ^ 100 :=
      kCore_off_edges hOn (pow_nonneg hc.le _)
    exact ⟨c, K i, K₂, {
      pos := hc
      le_initial := hle
      threshold_floor := hfloor m hm1 hm8
      first_core := rfl
      second_core := rfl
      nested := hK
      subset := kCore_subset ..
      large := hbig.trans_le (by exact_mod_cast card_le_card hKi)
      growth := by simpa only [hnext] using hstop
      first_degree := kCore_degree S E _
      second_degree := kCore_degree S E _
      off_edges := hoff
      exceptional := coreExceptional_card_le hK hN hc hoff }⟩

end EG
