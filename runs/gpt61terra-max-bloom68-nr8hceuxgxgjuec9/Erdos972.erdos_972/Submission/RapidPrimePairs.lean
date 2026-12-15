import Submission.PrimeRatioDensity

/-!
# Generic slopes with arbitrarily rapid prime-pair approximations

For every prescribed positive error function, a dense `Gδ` of slopes admits
infinitely many one-sided approximations by ratios of two primes at that rate.
This is a generic result and does not settle the universal conjecture.
-/

noncomputable section

namespace Erdos972.RapidPrimePairs

open Erdos972.GenericSlopes Erdos972.ClosedSlopes

/-- The union of the prime-ratio windows with a prescribed width. -/
def rapidWindow (ε : ℕ → ℝ) (N : ℕ) : Set ℝ :=
  ⋃ p : ℕ, ⋃ _hp : p.Prime, ⋃ _hN : N < p,
    ⋃ q : ℕ, ⋃ _hq : q.Prime,
      Set.Ioo ((q : ℝ) / p) ((q : ℝ) / p + min 1 (ε p) / p)

/-- The same windows in the domain of slopes strictly above one. -/
def rapidWindowRel (ε : ℕ → ℝ) (N : ℕ) : Set Slope :=
  ((↑) : Slope → ℝ) ⁻¹' rapidWindow ε N

theorem rapidWindow_isOpen (ε : ℕ → ℝ) (N : ℕ) : IsOpen (rapidWindow ε N) := by
  unfold rapidWindow
  exact isOpen_iUnion fun p => isOpen_iUnion fun _hp => isOpen_iUnion fun _hN =>
    isOpen_iUnion fun q => isOpen_iUnion fun _hq => isOpen_Ioo

theorem rapidWindowRel_isOpen (ε : ℕ → ℝ) (N : ℕ) : IsOpen (rapidWindowRel ε N) :=
  (rapidWindow_isOpen ε N).preimage continuous_subtype_val

theorem mem_rapidWindow_iff (ε : ℕ → ℝ) (N : ℕ) (α : ℝ) :
    α ∈ rapidWindow ε N ↔ ∃ p q : ℕ, p.Prime ∧ N < p ∧ q.Prime ∧
      (q : ℝ) / p < α ∧ α < (q : ℝ) / p + min 1 (ε p) / p := by
  simp only [rapidWindow, Set.mem_iUnion, Set.mem_Ioo]
  constructor
  · rintro ⟨p, hp, hn, q, hq, hlo, hhi⟩
    exact ⟨p, q, hp, hn, hq, hlo, hhi⟩
  · rintro ⟨p, q, hp, hn, hq, hlo, hhi⟩
    exact ⟨p, hp, hn, q, hq, hlo, hhi⟩

theorem rapidWindow_meets_interval (ε : ℕ → ℝ) (hε : ∀ p, 0 < ε p)
    (N : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ x ∈ rapidWindow ε N, a < x ∧ x < b := by
  obtain ⟨p, q, hp, hpN, hq, hrlo, hrhi⟩ := primeRatioDense N a b ha hab
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdiv : 0 < min 1 (ε p) / (p : ℝ) :=
    div_pos (lt_min (by norm_num) (hε p)) hp0
  let r : ℝ := (q : ℝ) / (p : ℝ)
  let x : ℝ := (r + min b (r + min 1 (ε p) / (p : ℝ))) / 2
  have hm : r < min b (r + min 1 (ε p) / (p : ℝ)) := by
    apply lt_min
    · exact hrhi
    · linarith
  have hxlo : r < x := by dsimp [x]; linarith
  have hxhi : x < r + min 1 (ε p) / (p : ℝ) := by
    have := min_le_right b (r + min 1 (ε p) / (p : ℝ))
    dsimp [x]
    linarith
  have hxb : x < b := by
    have := min_le_left b (r + min 1 (ε p) / (p : ℝ))
    dsimp [x]
    linarith
  refine ⟨x, (mem_rapidWindow_iff ε N x).2 ⟨p, q, hp, hpN, hq, hxlo, hxhi⟩,
    ?_, hxb⟩
  exact hrlo.trans hxlo

private theorem dense_restriction_of_between {s : Set ℝ}
    (h : ∀ a b : ℝ, 1 ≤ a → a < b → ∃ x ∈ s, a < x ∧ x < b) :
    Dense (((↑) : Slope → ℝ) ⁻¹' s) := by
  have hd : Dense (s ∪ Set.Iio (1 : ℝ)) := by
    apply dense_of_exists_between
    intro a b hab
    by_cases ha : a < 1
    · let t : ℝ := min b 1
      have hat : a < t := lt_min hab ha
      have hmidlo : a < (a + t) / 2 := by linarith
      have hmidhi : (a + t) / 2 < t := by linarith
      refine ⟨(a + t) / 2, ?_, hmidlo, ?_⟩
      · exact Or.inr (lt_of_lt_of_le hmidhi (min_le_right b 1))
      · exact lt_of_lt_of_le hmidhi (min_le_left b 1)
    · obtain ⟨x, hx, hlo, hhi⟩ := h a b (not_lt.1 ha) hab
      exact ⟨x, Or.inl hx, hlo, hhi⟩
  have hd' : Dense (((↑) : Slope → ℝ) ⁻¹' (s ∪ Set.Iio (1 : ℝ))) :=
    hd.preimage (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).isOpenMap_subtype_val
  apply hd'.mono
  intro α hα
  change (α : ℝ) ∈ s ∪ Set.Iio (1 : ℝ) at hα
  rcases hα with hs | hl
  · exact hs
  · have hα1 : (1 : ℝ) < α := α.property
    exact (not_lt_of_ge hα1.le hl).elim

theorem rapidWindowRel_dense (ε : ℕ → ℝ) (hε : ∀ p, 0 < ε p) (N : ℕ) :
    Dense (rapidWindowRel ε N) :=
  dense_restriction_of_between (fun _ _ ha hab => rapidWindow_meets_interval ε hε N ha hab)

/-- Slopes admitting arbitrarily large prime-ratio approximants at the
prescribed rate. -/
def rapidSlopes (ε : ℕ → ℝ) : Set Slope := ⋂ N : ℕ, rapidWindowRel ε N

theorem rapidSlopes_isGδ (ε : ℕ → ℝ) : IsGδ (rapidSlopes ε) :=
  IsGδ.iInter_of_isOpen (rapidWindowRel_isOpen ε)

theorem rapidSlopes_dense (ε : ℕ → ℝ) (hε : ∀ p, 0 < ε p) :
    Dense (rapidSlopes ε) := by
  let : BaireSpace Slope := (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).baireSpace
  exact dense_iInter_of_isOpen_nat (rapidWindowRel_isOpen ε) (rapidWindowRel_dense ε hε)

theorem rapidSlopes_witnesses (ε : ℕ → ℝ) {α : Slope} (hα : α ∈ rapidSlopes ε) :
    ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ p.Prime ∧ q.Prime ∧
      0 < (α : ℝ) * p - q ∧ (α : ℝ) * p - q < min 1 (ε p) := by
  intro N
  have hw : (α : ℝ) ∈ rapidWindow ε N := (Set.mem_iInter.1 hα) N
  obtain ⟨p, q, hp, hpN, hq, hlo, hhi⟩ := (mem_rapidWindow_iff ε N α).1 hw
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlo' : (q : ℝ) < (α : ℝ) * p := (div_lt_iff₀ hp0).1 hlo
  have hhi' : (α : ℝ) * p < (q : ℝ) + min 1 (ε p) := by
    have hf : (q : ℝ) / p + min 1 (ε p) / p =
        ((q : ℝ) + min 1 (ε p)) / p := by ring
    rw [hf] at hhi
    exact (lt_div_iff₀ hp0).1 hhi
  exact ⟨p, q, hpN, hp, hq, by linarith, by linarith⟩

theorem rapidSlopes_infinite (ε : ℕ → ℝ) {α : Slope}
    (hα : α ∈ rapidSlopes ε) : (primeSet (α : ℝ)).Infinite := by
  apply Set.infinite_iff_exists_gt.2
  intro N
  obtain ⟨p, q, hpN, hp, hq, hlo, hhi⟩ := rapidSlopes_witnesses ε hα N
  have hhi1 : (α : ℝ) * p - q < 1 := hhi.trans_le (min_le_left _ _)
  have hαone : (1 : ℝ) < α := α.property
  have hαpos : 0 < (α : ℝ) := by linarith
  have hpos : 0 ≤ (α : ℝ) * p := mul_nonneg hαpos.le (Nat.cast_nonneg _)
  have hf : ⌊(α : ℝ) * (p : ℝ)⌋₊ = q :=
    (Nat.floor_eq_iff hpos).2 ⟨by linarith, by linarith⟩
  exact ⟨p, ⟨hp, by simpa only [hf] using hq⟩, hpN⟩

/-- Intersecting with the residual Liouville numbers gives a dense `Gδ`
family of transcendental good slopes at any prescribed positive rate. -/
def liouvilleRapidSlopes (ε : ℕ → ℝ) : Set Slope :=
  {α : Slope | Liouville (α : ℝ)} ∩ rapidSlopes ε

theorem liouvilleRapidSlopes_isGδ (ε : ℕ → ℝ) : IsGδ (liouvilleRapidSlopes ε) := by
  exact (IsGδ.setOfPred_liouville.preimage continuous_subtype_val).inter (rapidSlopes_isGδ ε)

theorem liouvilleRapidSlopes_dense (ε : ℕ → ℝ) (hε : ∀ p, 0 < ε p) :
    Dense (liouvilleRapidSlopes ε) := by
  let : BaireSpace Slope := (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).baireSpace
  have hli : IsGδ {α : Slope | Liouville (α : ℝ)} :=
    IsGδ.setOfPred_liouville.preimage continuous_subtype_val
  have hld : Dense {α : Slope | Liouville (α : ℝ)} :=
    dense_liouville.preimage (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).isOpenMap_subtype_val
  exact hld.inter_of_Gδ hli (rapidSlopes_isGδ ε) (rapidSlopes_dense ε hε)

theorem liouvilleRapidSlopes_properties (ε : ℕ → ℝ) {α : Slope}
    (hα : α ∈ liouvilleRapidSlopes ε) :
    Liouville (α : ℝ) ∧ Irrational (α : ℝ) ∧ (primeSet (α : ℝ)).Infinite ∧
      ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ p.Prime ∧ q.Prime ∧
        0 < (α : ℝ) * p - q ∧ (α : ℝ) * p - q < ε p := by
  refine ⟨hα.1, hα.1.irrational, rapidSlopes_infinite ε hα.2, ?_⟩
  intro N
  obtain ⟨p, q, hpN, hp, hq, hlo, hhi⟩ := rapidSlopes_witnesses ε hα.2 N
  exact ⟨p, q, hpN, hp, hq, hlo, hhi.trans_le (min_le_right _ _)⟩


/-- A single Liouville slope can simultaneously have arbitrarily accurate
prime-ratio approximations for every member of a countable family of rates. -/
def manyRapidSlopes (ε : ℕ → ℕ → ℝ) : Set Slope :=
  {α : Slope | Liouville (α : ℝ)} ∩ ⋂ i : ℕ, rapidSlopes (ε i)

theorem manyRapidSlopes_isGδ (ε : ℕ → ℕ → ℝ) : IsGδ (manyRapidSlopes ε) := by
  exact (IsGδ.setOfPred_liouville.preimage continuous_subtype_val).inter
    (IsGδ.iInter fun i => rapidSlopes_isGδ (ε i))

theorem manyRapidSlopes_dense (ε : ℕ → ℕ → ℝ) (hε : ∀ i p, 0 < ε i p) :
    Dense (manyRapidSlopes ε) := by
  let : BaireSpace Slope := (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).baireSpace
  have hli : IsGδ {α : Slope | Liouville (α : ℝ)} :=
    IsGδ.setOfPred_liouville.preimage continuous_subtype_val
  have hld : Dense {α : Slope | Liouville (α : ℝ)} :=
    dense_liouville.preimage (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).isOpenMap_subtype_val
  have hrg : IsGδ (⋂ i : ℕ, rapidSlopes (ε i)) :=
    IsGδ.iInter fun i => rapidSlopes_isGδ (ε i)
  have hrd : Dense (⋂ i : ℕ, rapidSlopes (ε i)) :=
    dense_iInter_of_Gδ (fun i => rapidSlopes_isGδ (ε i))
      (fun i => rapidSlopes_dense (ε i) (hε i))
  exact hld.inter_of_Gδ hli hrg hrd

theorem manyRapidSlopes_properties (ε : ℕ → ℕ → ℝ) {α : Slope}
    (hα : α ∈ manyRapidSlopes ε) :
    Liouville (α : ℝ) ∧ Irrational (α : ℝ) ∧ Transcendental ℤ (α : ℝ) ∧
      (primeSet (α : ℝ)).Infinite ∧
      ∀ i N : ℕ, ∃ p q : ℕ, N < p ∧ p.Prime ∧ q.Prime ∧
        0 < (α : ℝ) * p - q ∧ (α : ℝ) * p - q < ε i p := by
  have hr : ∀ i, α ∈ rapidSlopes (ε i) := Set.mem_iInter.1 hα.2
  refine ⟨hα.1, hα.1.irrational, hα.1.transcendental,
    rapidSlopes_infinite (ε 0) (hr 0), ?_⟩
  intro i N
  obtain ⟨p, q, hpN, hp, hq, hlo, hhi⟩ := rapidSlopes_witnesses (ε i) (hr i) N
  exact ⟨p, q, hpN, hp, hq, hlo, hhi.trans_le (min_le_right _ _)⟩

/-- The real slopes underlying a relative-subspace family. -/
def manyRapidSlopesReal (ε : ℕ → ℕ → ℝ) : Set ℝ :=
  {x : ℝ | ∃ h : 1 < x, (⟨x, h⟩ : Slope) ∈ manyRapidSlopes ε}

/-- In every open interval meeting `(1,∞)` there are uncountably many
Liouville slopes meeting all of the prescribed rates simultaneously. -/
theorem manyRapidSlopes_uncountable_in_interval (ε : ℕ → ℕ → ℝ)
    (hε : ∀ i p, 0 < ε i p) {a b : ℝ} (hab : a < b) (hb : 1 < b) :
    ¬ (Set.Ioo a b ∩ manyRapidSlopesReal ε).Countable := by
  let : BaireSpace Slope := (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).baireSpace
  intro hc
  let S : Set ℝ := Set.Ioo a b ∩ manyRapidSlopesReal ε
  have hc' : S.Countable := hc
  have hcompG : IsGδ (((↑) : Slope → ℝ) ⁻¹' Sᶜ) :=
    hc'.isGδ_compl.preimage continuous_subtype_val
  have hcompD : Dense (((↑) : Slope → ℝ) ⁻¹' Sᶜ) :=
    (hc'.dense_compl ℝ).preimage
      (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).isOpenMap_subtype_val
  have hboth : Dense (manyRapidSlopes ε ∩ (((↑) : Slope → ℝ) ⁻¹' Sᶜ)) :=
    (manyRapidSlopes_dense ε hε).inter_of_Gδ
      (manyRapidSlopes_isGδ ε) hcompG hcompD
  let U : Set Slope := ((↑) : Slope → ℝ) ⁻¹' Set.Ioo a b
  have hUopen : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hl : max a 1 < b := max_lt hab hb
  have h1 : 1 < (max a 1 + b) / 2 := by have := le_max_right a (1 : ℝ); linarith
  have ha : a < (max a 1 + b) / 2 := by have := le_max_left a (1 : ℝ); linarith
  have hupper : (max a 1 + b) / 2 < b := by linarith
  have hUne : U.Nonempty := ⟨⟨(max a 1 + b) / 2, h1⟩, ha, hupper⟩
  obtain ⟨α, hαU, hαgood, hαnot⟩ := hboth.inter_open_nonempty U hUopen hUne
  apply hαnot
  exact ⟨hαU, α.property, hαgood⟩



/-- A statement of the uncountability result directly in terms of the original
prime set, without referring to the auxiliary relative-slope definitions. -/
theorem uncountably_many_liouville_good_with_rates (ε : ℕ → ℕ → ℝ)
    (hε : ∀ i p, 0 < ε i p) {a b : ℝ} (hab : a < b) (hb : 1 < b) :
    ¬ (Set.Ioo a b ∩ {x : ℝ | 1 < x ∧ Liouville x ∧ (primeSet x).Infinite ∧
      ∀ i N : ℕ, ∃ p q : ℕ, N < p ∧ p.Prime ∧ q.Prime ∧
        0 < x * p - q ∧ x * p - q < ε i p}).Countable := by
  intro hc
  apply manyRapidSlopes_uncountable_in_interval ε hε hab hb
  apply hc.mono
  rintro x ⟨hx, hxrapid⟩
  rcases hxrapid with ⟨hxone, hxmany⟩
  obtain ⟨hL, hI, hT, hInf, hrate⟩ := manyRapidSlopes_properties ε hxmany
  exact ⟨hx, hxone, hL, hInf, hrate⟩



/-- A rate depending on a fixed slope, chosen to be half the fractional part
of its product by the denominator. -/
def avoidRate (α : ℝ) (p : ℕ) : ℝ :=
  if p = 0 then 1 else (α * (p : ℝ) - (⌊α * (p : ℝ)⌋₊ : ℝ)) / 2

theorem avoidRate_pos {α : Slope} (hi : Irrational (α : ℝ)) :
    ∀ p : ℕ, 0 < avoidRate (α : ℝ) p := by
  intro p
  by_cases hp : p = 0
  · simp [avoidRate, hp]
  · have hαone : (1 : ℝ) < α := α.property
    have hαpos : 0 < (α : ℝ) := by linarith
    have hpos : 0 ≤ (α : ℝ) * (p : ℝ) := mul_nonneg hαpos.le (Nat.cast_nonneg _)
    have hfloor : (⌊(α : ℝ) * (p : ℝ)⌋₊ : ℝ) ≤ (α : ℝ) * (p : ℝ) := Nat.floor_le hpos
    have hne : (α : ℝ) * (p : ℝ) ≠ (⌊(α : ℝ) * (p : ℝ)⌋₊ : ℝ) :=
      (hi.mul_natCast hp).ne_nat _
    have hlt : (⌊(α : ℝ) * (p : ℝ)⌋₊ : ℝ) < (α : ℝ) * (p : ℝ) :=
      lt_of_le_of_ne hfloor hne.symm
    simp only [avoidRate, if_neg hp]
    linarith

theorem not_mem_rapidSlopes_avoidRate (α : Slope) :
    α ∉ rapidSlopes (avoidRate (α : ℝ)) := by
  intro hrapid
  obtain ⟨p, q, hpN, hp, hq, hlo, hhi⟩ :=
    rapidSlopes_witnesses (avoidRate (α : ℝ)) hrapid 0
  have hqle : q ≤ ⌊(α : ℝ) * (p : ℝ)⌋₊ :=
    Nat.le_floor (by linarith : (q : ℝ) ≤ (α : ℝ) * (p : ℝ))
  have hqleR : (q : ℝ) ≤ (⌊(α : ℝ) * (p : ℝ)⌋₊ : ℝ) := by exact_mod_cast hqle
  have hhi' := hhi.trans_le (min_le_right _ _)
  have hrate : avoidRate (α : ℝ) p =
      ((α : ℝ) * p - (⌊(α : ℝ) * (p : ℝ)⌋₊ : ℝ)) / 2 := by
    simp [avoidRate, hp.ne_zero]
  rw [hrate] at hhi'
  linarith

/-- Even arbitrarily rapid residual prime-ratio approximation can exclude
any given irrational slope. This records the pointwise gap explicitly. -/
theorem exists_positive_rate_excluding_fixed_irrational (α : Slope)
    (hi : Irrational (α : ℝ)) :
    ∃ ε : ℕ → ℝ, (∀ p, 0 < ε p) ∧ IsGδ (rapidSlopes ε) ∧
      Dense (rapidSlopes ε) ∧ α ∉ rapidSlopes ε := by
  refine ⟨avoidRate α, avoidRate_pos hi, rapidSlopes_isGδ _, ?_,
    not_mem_rapidSlopes_avoidRate α⟩
  exact rapidSlopes_dense _ (avoidRate_pos hi)


#print axioms rapidWindow_meets_interval
#print axioms rapidSlopes_dense
#print axioms rapidSlopes_witnesses
#print axioms rapidSlopes_infinite
#print axioms liouvilleRapidSlopes_dense
#print axioms liouvilleRapidSlopes_properties
#print axioms manyRapidSlopes_dense
#print axioms manyRapidSlopes_properties
#print axioms manyRapidSlopes_uncountable_in_interval
#print axioms uncountably_many_liouville_good_with_rates
#print axioms exists_positive_rate_excluding_fixed_irrational

assert_no_sorry Erdos972.RapidPrimePairs.rapidWindow_meets_interval
assert_no_sorry Erdos972.RapidPrimePairs.rapidSlopes_dense
assert_no_sorry Erdos972.RapidPrimePairs.rapidSlopes_witnesses
assert_no_sorry Erdos972.RapidPrimePairs.rapidSlopes_infinite
assert_no_sorry Erdos972.RapidPrimePairs.liouvilleRapidSlopes_dense
assert_no_sorry Erdos972.RapidPrimePairs.liouvilleRapidSlopes_properties
assert_no_sorry Erdos972.RapidPrimePairs.manyRapidSlopes_dense
assert_no_sorry Erdos972.RapidPrimePairs.manyRapidSlopes_properties
assert_no_sorry Erdos972.RapidPrimePairs.manyRapidSlopes_uncountable_in_interval
assert_no_sorry Erdos972.RapidPrimePairs.uncountably_many_liouville_good_with_rates
assert_no_sorry Erdos972.RapidPrimePairs.exists_positive_rate_excluding_fixed_irrational

end Erdos972.RapidPrimePairs
