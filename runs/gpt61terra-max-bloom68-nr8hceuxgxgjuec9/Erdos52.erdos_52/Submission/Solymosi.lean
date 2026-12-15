import Mathlib

/-!
# Elementary sum-product bounds by slope sectors

This standalone file does not import the conjecture's specification.  For a
finite positive real set it proves the exact adjacent-ray inequality and a
bound for every dyadic class of slopes.  Summing the equivalent rich-ray
threshold estimates via a harmonic-number layer-cake gives the logarithmic
energy estimate; no incidence theorem is assumed.

After reducing signs and embedding the integers into the reals, the main
results are `solymosi_integers_quotient`, namely

  |A|⁴ / (486 log(2|A|)) ≤ |A+A|² |AA|,

and `erdos_52_restricted`, the target inequality for each `2/3 < ε < 1`.
Here `solymosi_integers_power` even supplies the explicit positive constant
`1 / (81 * (3 + 2 / (3ε - 2)))` for `2/3 < ε < 2`. The empty set is covered
by Lean's totalized logarithm and division. The full conjecture, including
`0 < ε ≤ 2/3`, is not proved.
-/

open scoped Pointwise BigOperators

namespace Erdos52Solymosi

noncomputable section

/-- Slope of a point with nonzero first coordinate. -/
def slope (p : ℝ × ℝ) : ℝ := p.2 / p.1

/-- The points of `A × A` lying on the ray of slope `r`. -/
def ray (A : Finset ℝ) (r : ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ A).filter (fun p => slope p = r)

/-- The slopes attained by points of `A × A`. -/
def slopes (A : Finset ℝ) : Finset ℝ :=
  (A ×ˢ A).image slope

/-- Sums of one point from each of two specified rays. -/
def sector (A : Finset ℝ) (r s : ℝ) : Finset (ℝ × ℝ) :=
  ((ray A r) ×ˢ (ray A s)).image (fun pq => pq.1 + pq.2)

lemma ray_mem (A : Finset ℝ) (r : ℝ) (p : ℝ × ℝ) :
    p ∈ ray A r ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ slope p = r := by
  simp [ray, and_assoc]

lemma ray_first_pos {A : Finset ℝ} (hA : ∀ x ∈ A, 0 < x)
    {r : ℝ} {p : ℝ × ℝ} (hp : p ∈ ray A r) : 0 < p.1 :=
  hA _ (ray_mem A r p |>.mp hp).1

lemma slope_eq_line {p : ℝ × ℝ} {r : ℝ} (hp : p.1 ≠ 0)
    (hr : slope p = r) : p.2 = r * p.1 := by
  exact (div_eq_iff hp).mp hr

/-- Sums of vectors on two distinct lines have a unique ordered decomposition. -/
theorem two_ray_unique (r s : ℝ) (hrs : r ≠ s) (p p' q q' : ℝ × ℝ)
    (hp : p.2 = r * p.1) (hp' : p'.2 = r * p'.1)
    (hq : q.2 = s * q.1) (hq' : q'.2 = s * q'.1)
    (h : p + q = p' + q') : p = p' ∧ q = q' := by
  have hx : p.1 + q.1 = p'.1 + q'.1 := congrArg Prod.fst h
  have hy : p.2 + q.2 = p'.2 + q'.2 := congrArg Prod.snd h
  have hsx := congrArg (fun x : ℝ => s * x) hx
  have hmul : (r - s) * (p.1 - p'.1) = 0 := by
    nlinarith [hp, hp', hq, hq', hy, hsx]
  have hfirst : p.1 = p'.1 := by
    rcases mul_eq_zero.mp hmul with hbad | hgood
    · exact False.elim (hrs (sub_eq_zero.mp hbad))
    · exact sub_eq_zero.mp hgood
  have hqfirst : q.1 = q'.1 := by linarith
  constructor
  · apply Prod.ext hfirst
    rw [hp, hp', hfirst]
  · apply Prod.ext hqfirst
    rw [hq, hq', hqfirst]

/-- A positive vector sum falls strictly between the two summands' slopes. -/
theorem slope_sum_between (p q : ℝ × ℝ)
    (hp : 0 < p.1) (hq : 0 < q.1) (hlt : slope p < slope q) :
    slope p < slope (p + q) ∧ slope (p + q) < slope q := by
  have hp' : p.2 = slope p * p.1 := slope_eq_line hp.ne' rfl
  have hq' : q.2 = slope q * q.1 := slope_eq_line hq.ne' rfl
  have hpos : 0 < p.1 + q.1 := add_pos hp hq
  have hgapq : 0 < (slope q - slope p) * q.1 := mul_pos (sub_pos.mpr hlt) hq
  have hgapp : 0 < (slope q - slope p) * p.1 := mul_pos (sub_pos.mpr hlt) hp
  constructor
  · change slope p < (p.2 + q.2) / (p.1 + q.1)
    rw [lt_div_iff₀ hpos]
    nlinarith [hp', hq', hgapq]
  · change (p.2 + q.2) / (p.1 + q.1) < slope q
    rw [div_lt_iff₀ hpos]
    nlinarith [hp', hq', hgapp]

/-- Each two-ray sector is a set of sums from `(A + A) × (A + A)`. -/
lemma sector_subset (A : Finset ℝ) (r s : ℝ) :
    sector A r s ⊆ (A + A) ×ˢ (A + A) := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨⟨p,q⟩, hpq, rfl⟩
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
  obtain ⟨hp1, hp2, _⟩ := (ray_mem A r p).mp hp
  obtain ⟨hq1, hq2, _⟩ := (ray_mem A s q).mp hq
  simp only [Finset.mem_product]
  exact ⟨Finset.add_mem_add hp1 hq1, Finset.add_mem_add hp2 hq2⟩

/-- The slope of a sum lies in the open sector. -/
lemma sector_slope_between {A : Finset ℝ} (hA : ∀ x ∈ A, 0 < x)
    {r s : ℝ} (hrs : r < s) {z : ℝ × ℝ} (hz : z ∈ sector A r s) :
    r < slope z ∧ slope z < s := by
  rcases Finset.mem_image.mp hz with ⟨⟨p,q⟩, hpq, rfl⟩
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
  have hp0 := ray_first_pos hA hp
  have hq0 := ray_first_pos hA hq
  have hpSlope := (ray_mem A r p).mp hp |>.2.2
  have hqSlope := (ray_mem A s q).mp hq |>.2.2
  simpa [hpSlope, hqSlope] using
    (slope_sum_between p q hp0 hq0 (by simpa [hpSlope, hqSlope] using hrs))

/-- Different open sectors are disjoint, even if they share an endpoint. -/
lemma sector_disjoint {A : Finset ℝ} (hA : ∀ x ∈ A, 0 < x)
    {r s r' s' : ℝ} (hrs : r < s) (hr's' : r' < s') (hsep : s ≤ r') :
    Disjoint (sector A r s) (sector A r' s') := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have h₁ := sector_slope_between hA hrs hz
  have h₂ := sector_slope_between hA hr's' hz'
  linarith

/-- There are exactly the product of the two ray populations in each sector. -/
lemma card_sector {A : Finset ℝ} (hA : ∀ x ∈ A, 0 < x)
    {r s : ℝ} (hrs : r ≠ s) :
    (sector A r s).card = (ray A r).card * (ray A s).card := by
  unfold sector
  rw [Finset.card_image_of_injOn, Finset.card_product]
  intro pq hpq uv huv h
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  have hp0 := (ray_first_pos hA hp).ne'
  have hq0 := (ray_first_pos hA hq).ne'
  have hu0 := (ray_first_pos hA hu).ne'
  have hv0 := (ray_first_pos hA hv).ne'
  have hp' := slope_eq_line hp0 ((ray_mem A r pq.1).mp hp).2.2
  have hq' := slope_eq_line hq0 ((ray_mem A s pq.2).mp hq).2.2
  have hu' := slope_eq_line hu0 ((ray_mem A r uv.1).mp hu).2.2
  have hv' := slope_eq_line hv0 ((ray_mem A s uv.2).mp hv).2.2
  obtain ⟨h1,h2⟩ := two_ray_unique r s hrs pq.1 uv.1 pq.2 uv.2 hp' hu' hq' hv' h
  exact Prod.ext h1 h2


/-- Rays with at least `t` points. -/
def rich (A : Finset ℝ) (t : ℕ) : Finset ℝ :=
  (slopes A).filter (fun r => t ≤ (ray A r).card)

/-- For any ordered selection of slopes, sums from successive rays occupy
pairwise disjoint open sectors.  This is the exact adjacent-ray inequality. -/
theorem adjacent_ray_count (A B : Finset ℝ) (hA : ∀ x ∈ A, 0 < x)
    {k : ℕ} (hB : B.card = k + 1) :
    (∑ i : Fin k, (ray A (B.orderEmbOfFin hB i.castSucc)).card *
      (ray A (B.orderEmbOfFin hB i.succ)).card) ≤ (A + A).card ^ 2 := by
  let f := B.orderEmbOfFin hB
  let T : Fin k → Finset (ℝ × ℝ) := fun i => sector A (f i.castSucc) (f i.succ)
  have hlt (i : Fin k) : f i.castSucc < f i.succ :=
    f.strictMono Fin.castSucc_lt_succ
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint T := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hindex : i.succ ≤ j.castSucc := by
        apply Fin.le_def.mpr
        simp only [Fin.val_succ, Fin.val_castSucc]
        exact hij
      exact sector_disjoint hA (hlt i) (hlt j) (f.monotone hindex)
    · have hindex : j.succ ≤ i.castSucc := by
        apply Fin.le_def.mpr
        simp only [Fin.val_succ, Fin.val_castSucc]
        exact hji
      exact (sector_disjoint hA (hlt j) (hlt i) (f.monotone hindex)).symm
  have hsub : (Finset.univ.biUnion T) ⊆ (A + A) ×ˢ (A + A) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    exact sector_subset A _ _ hzi
  calc
    (∑ i : Fin k, (ray A (f i.castSucc)).card * (ray A (f i.succ)).card)
        = ∑ i : Fin k, (T i).card := by
          apply Finset.sum_congr rfl
          intro i _
          exact (card_sector hA (ne_of_lt (hlt i))).symm
    _ = (Finset.univ.biUnion T).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((A + A) ×ˢ (A + A)).card := Finset.card_le_card hsub
    _ = (A + A).card ^ 2 := by simp [pow_two]

/-- A rich ray threshold gives `(number of rays - 1) * t² ≤ |A+A|²`. -/
theorem rich_ray_count (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) (t : ℕ) :
    ((rich A t).card - 1) * t ^ 2 ≤ (A + A).card ^ 2 := by
  cases hcard : (rich A t).card with
  | zero => simp
  | succ k =>
    have hsum := adjacent_ray_count A (rich A t) hA hcard
    have hpop (j : Fin (k + 1)) :
        t ≤ (ray A ((rich A t).orderEmbOfFin hcard j)).card := by
      have hm := (rich A t).orderEmbOfFin_mem hcard j
      exact (Finset.mem_filter.mp hm).2
    have hbound : k * t ^ 2 ≤
        ∑ i : Fin k, (ray A ((rich A t).orderEmbOfFin hcard i.castSucc)).card *
          (ray A ((rich A t).orderEmbOfFin hcard i.succ)).card := by
      calc
        k * t ^ 2 = ∑ _i : Fin k, t ^ 2 := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          simpa [pow_two] using Nat.mul_le_mul (hpop i.castSucc) (hpop i.succ)
    simpa [hcard] using hbound.trans hsum

/-- A ray contains at most one point over each first coordinate. -/
theorem ray_card_le (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) (r : ℝ) :
    (ray A r).card ≤ A.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact ((ray_mem A r p).mp hp).1
  · intro p hp q hq hpq
    have hp' := slope_eq_line (ray_first_pos hA hp).ne' ((ray_mem A r p).mp hp).2.2
    have hq' := slope_eq_line (ray_first_pos hA hq).ne' ((ray_mem A r q).mp hq).2.2
    apply Prod.ext hpq
    rw [hp', hq', hpq]


/-- Ordered pairs of points on the same slope. -/
def equalSlopePairs (A : Finset ℝ) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A))).filter (fun pq => slope pq.1 = slope pq.2)

/-- Swapping two coordinates identifies multiplicative-energy quadruples
with ordered pairs of points on the same ray. -/
theorem mulEnergy_eq_equalSlopePairs (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) :
    Finset.mulEnergy A A = (equalSlopePairs A).card := by
  let e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toFun := fun x => (x.1, (x.2.2, x.2.1))
      invFun := fun x => (x.1, (x.2.2, x.2.1))
      left_inv := by rintro ⟨⟨a,b⟩,c,d⟩; rfl
      right_inv := by rintro ⟨⟨a,b⟩,c,d⟩; rfl }
  unfold Finset.mulEnergy equalSlopePairs
  apply Finset.card_equiv e
  rintro ⟨⟨a,b⟩,c,d⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  change (((a ∈ A ∧ b ∈ A) ∧ c ∈ A ∧ d ∈ A) ∧ a * c = b * d) ↔
    (((a ∈ A ∧ b ∈ A) ∧ d ∈ A ∧ c ∈ A) ∧ b / a = c / d)
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hc,hd⟩, h⟩
    refine ⟨⟨⟨ha,hb⟩,hd,hc⟩, ?_⟩
    apply (div_eq_div_iff (hA a ha).ne' (hA d hd).ne').2
    nlinarith [h]
  · rintro ⟨⟨⟨ha,hb⟩,hd,hc⟩, h⟩
    refine ⟨⟨⟨ha,hb⟩,hc,hd⟩, ?_⟩
    have h' := (div_eq_div_iff (hA a ha).ne' (hA d hd).ne').1 h
    nlinarith [h']

/-- Multiplicative energy is the sum of the squares of the ray populations. -/
theorem mulEnergy_eq_sum_ray_sq (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) :
    (Finset.mulEnergy A A : ℝ) =
      ∑ r ∈ slopes A, ((ray A r).card : ℝ) ^ 2 := by
  let E := equalSlopePairs A
  have hfiber (r : ℝ) : E.filter (fun pq => slope pq.1 = r) =
      (ray A r) ×ˢ (ray A r) := by
    ext ⟨p,q⟩
    simp only [E, equalSlopePairs, ray, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hp, hq⟩, heq⟩, hr⟩
      exact ⟨⟨hp, hr⟩, ⟨hq, heq.symm.trans hr⟩⟩
    · rintro ⟨⟨hp, hr⟩, ⟨hq, hr'⟩⟩
      exact ⟨⟨⟨hp, hq⟩, hr.trans hr'.symm⟩, hr⟩
  have hfilter : E.filter (fun pq => slope pq.1 ∈ slopes A) = E := by
    apply Finset.filter_eq_self.mpr
    intro pq hpq
    have hp := (Finset.mem_filter.mp hpq).1
    have hp' := (Finset.mem_product.mp hp).1
    exact Finset.mem_image.mpr ⟨pq.1, hp', rfl⟩
  have hsum := Finset.sum_card_fiberwise_eq_card_filter E (slopes A)
    (fun pq => slope pq.1)
  rw [hfilter] at hsum
  have hnat : Finset.mulEnergy A A =
      ∑ r ∈ slopes A, (ray A r).card ^ 2 := by
    rw [mulEnergy_eq_equalSlopePairs A hA]
    change E.card = _
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hfiber, Finset.card_product, pow_two]
  exact_mod_cast hnat


/-- A version of the rich-ray estimate with no truncated subtraction. -/
theorem rich_ray_count_scaled (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) (t : ℕ) :
    (rich A t).card * t ^ 2 ≤ (A + A).card ^ 2 + t ^ 2 := by
  have h := rich_ray_count A hA t
  cases hcard : (rich A t).card with
  | zero => simp
  | succ k =>
    simp only [hcard, Nat.succ_sub_one] at h
    rw [Nat.succ_mul]
    omega

/-- A dyadic class of rays: all occupancies lie in `[t, 2t)`. -/
def dyadicRayClass (A : Finset ℝ) (t : ℕ) : Finset ℝ :=
  (slopes A).filter (fun r => t ≤ (ray A r).card ∧ (ray A r).card < 2 * t)

/-- Solymosi's dyadic-class estimate, before discarding the final `t²`
term coming from the last ray. -/
theorem dyadic_ray_energy_bound (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) (t : ℕ) :
    (∑ r ∈ dyadicRayClass A t, (ray A r).card ^ 2) ≤
      4 * ((A + A).card ^ 2 + t ^ 2) := by
  have hsub : dyadicRayClass A t ⊆ rich A t := by
    intro r hr
    have h := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
  have hcard := Finset.card_le_card hsub
  calc
    (∑ r ∈ dyadicRayClass A t, (ray A r).card ^ 2) ≤
        ∑ _r ∈ dyadicRayClass A t, (2 * t) ^ 2 := by
      apply Finset.sum_le_sum
      intro r hr
      have hr' := (Finset.mem_filter.mp hr).2.2
      exact Nat.pow_le_pow_left (Nat.le_of_lt hr') 2
    _ = (dyadicRayClass A t).card * (2 * t) ^ 2 := by simp
    _ ≤ (rich A t).card * (2 * t) ^ 2 := Nat.mul_le_mul_right _ hcard
    _ = 4 * ((rich A t).card * t ^ 2) := by ring
    _ ≤ 4 * ((A + A).card ^ 2 + t ^ 2) :=
      Nat.mul_le_mul_left _ (rich_ray_count_scaled A hA t)

/-- Every relevant dyadic class has multiplicative-energy contribution at
most `8|A+A|²`. -/
theorem dyadic_ray_energy_le (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x)
    (t : ℕ) (ht : t ≤ A.card) :
    (∑ r ∈ dyadicRayClass A t, (ray A r).card ^ 2) ≤
      8 * (A + A).card ^ 2 := by
  have h := dyadic_ray_energy_bound A hA t
  have ht' : t ≤ (A + A).card := ht.trans (Finset.card_le_card_add_self (s := A))
  have hsq := Nat.pow_le_pow_left ht' 2
  nlinarith

/-- Sum of the first `n` odd numbers. -/
lemma sum_odd (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1)) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Layer-cake identity for a family of bounded natural multiplicities. -/
theorem sum_sq_eq_threshold_layers {α : Type*} [DecidableEq α]
    (U : Finset α) (r : α → ℕ) (n : ℕ) (hr : ∀ a ∈ U, r a ≤ n) :
    (∑ a ∈ U, (r a : ℝ) ^ 2) =
      ∑ i ∈ Finset.range n,
        (2 * (i : ℝ) + 1) * ((U.filter (fun a => i < r a)).card : ℝ) := by
  calc
    (∑ a ∈ U, (r a : ℝ) ^ 2) =
        ∑ a ∈ U, ∑ i ∈ Finset.range n,
          if i < r a then (2 * (i : ℝ) + 1) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_filter]
      have hf : (Finset.range n).filter (fun i => i < r a) = Finset.range (r a) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨lt_of_lt_of_le h (hr a ha), h⟩
      rw [hf, sum_odd]
    _ = ∑ i ∈ Finset.range n, ∑ a ∈ U,
          if i < r a then (2 * (i : ℝ) + 1) else 0 := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n,
          (2 * (i : ℝ) + 1) * ((U.filter (fun a => i < r a)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp [mul_comm, add_mul]

/-- The multiplicative energy expressed by rich-ray thresholds. -/
theorem mulEnergy_eq_rich_layers (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) :
    (Finset.mulEnergy A A : ℝ) =
      ∑ i ∈ Finset.range A.card,
        (2 * (i : ℝ) + 1) * ((rich A (i + 1)).card : ℝ) := by
  rw [mulEnergy_eq_sum_ray_sq A hA]
  have h := sum_sq_eq_threshold_layers (slopes A) (fun r => (ray A r).card) A.card
    (fun r _ => ray_card_le A hA r)
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2

/-- One layer in the rich-ray inequality contributes at most an odd number
plus `2|A+A|²/t`. -/
lemma rich_layer_bound (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) (i : ℕ) :
    (2 * (i : ℝ) + 1) * ((rich A (i + 1)).card : ℝ) ≤
      (2 * (i : ℝ) + 1) +
        2 * ((A + A).card : ℝ) ^ 2 * ((i : ℝ) + 1)⁻¹ := by
  let x : ℝ := i
  let S : ℝ := (A + A).card
  let K : ℝ := (rich A (i + 1)).card
  have hx0 : 0 ≤ x := Nat.cast_nonneg i
  have hx : 0 < x + 1 := by linarith
  have hscaled : K * (x + 1) ^ 2 ≤ S ^ 2 + (x + 1) ^ 2 := by
    dsimp [K, x, S]
    exact_mod_cast rich_ray_count_scaled A hA (i + 1)
  have hk : K ≤ 1 + S ^ 2 / (x + 1) ^ 2 := by
    have h := (le_div_iff₀ (sq_pos_of_pos hx)).2 hscaled
    have he : (S ^ 2 + (x + 1) ^ 2) / (x + 1) ^ 2 =
        1 + S ^ 2 / (x + 1) ^ 2 := by
      field_simp
      ring
    rwa [he] at h
  have hw : 0 ≤ 2 * x + 1 := by linarith
  have hm := mul_le_mul_of_nonneg_left hk hw
  have hfrac : (2 * x + 1) * S ^ 2 / (x + 1) ^ 2 ≤ 2 * S ^ 2 / (x + 1) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hx) hx).2
    have hnonneg := mul_nonneg (sq_nonneg S) hx.le
    nlinarith [hnonneg]
  dsimp only [x, S, K] at *
  simp only [div_eq_mul_inv] at hfrac hm
  nlinarith [hfrac, hm]

/-- The standard Solymosi energy estimate, in a sharp layer-cake form. -/
theorem mulEnergy_le_harmonic (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) :
    (Finset.mulEnergy A A : ℝ) ≤
      (A.card : ℝ) ^ 2 + 2 * ((A + A).card : ℝ) ^ 2 * (harmonic A.card : ℝ) := by
  rw [mulEnergy_eq_rich_layers A hA]
  calc
    (∑ i ∈ Finset.range A.card,
        (2 * (i : ℝ) + 1) * ((rich A (i + 1)).card : ℝ))
        ≤ ∑ i ∈ Finset.range A.card,
          ((2 * (i : ℝ) + 1) +
            2 * ((A + A).card : ℝ) ^ 2 * ((i : ℝ) + 1)⁻¹) := by
          apply Finset.sum_le_sum
          intro i _
          exact rich_layer_bound A hA i
    _ = (A.card : ℝ) ^ 2 + 2 * ((A + A).card : ℝ) ^ 2 * (harmonic A.card : ℝ) := by
      rw [Finset.sum_add_distrib, sum_odd, ← Finset.mul_sum]
      congr 1
      simp [harmonic, Nat.cast_add, Rat.cast_sum]

/-- A convenient logarithmic upper bound for the energy. -/
theorem mulEnergy_le_sumset_sq_log (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) :
    (Finset.mulEnergy A A : ℝ) ≤
      ((A + A).card : ℝ) ^ 2 * (3 + 2 * Real.log (A.card : ℝ)) := by
  have h := mulEnergy_le_harmonic A hA
  have hh : (harmonic A.card : ℝ) ≤ 1 + Real.log (A.card : ℝ) :=
    harmonic_le_one_add_log A.card
  have hn : (A.card : ℝ) ≤ (A + A).card := by
    exact_mod_cast (Finset.card_le_card_add_self (s := A))
  have hs : (A.card : ℝ) ^ 2 ≤ ((A + A).card : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hn 2
  have hmul := mul_nonneg (sq_nonneg ((A + A).card : ℝ)) (sub_nonneg.mpr hh)
  nlinarith [hmul]


/-- Solymosi's sum-product bound for finite positive real sets, with an
explicit logarithmic loss. It holds also for the empty set. -/
theorem solymosi_positive (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) :
    (A.card : ℝ) ^ 4 ≤
      ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) *
        (3 + 2 * Real.log (A.card : ℝ)) := by
  have hcs : (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 ≤
      ((A * A).card : ℝ) * (Finset.mulEnergy A A : ℝ) := by
    exact_mod_cast (Finset.le_card_mul_mul_mulEnergy A A)
  calc
    (A.card : ℝ) ^ 4 = (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 := by ring
    _ ≤ ((A * A).card : ℝ) * (Finset.mulEnergy A A : ℝ) := hcs
    _ ≤ ((A * A).card : ℝ) *
        (((A + A).card : ℝ) ^ 2 * (3 + 2 * Real.log (A.card : ℝ))) :=
      mul_le_mul_of_nonneg_left (mulEnergy_le_sumset_sq_log A hA) (by positivity)
    _ = _ := by ring


/-- Except for the singleton zero set, a real set has a positive subset or
reflected negative subset of at least one third its size, and the two derived
set cardinalities do not increase. -/
theorem positive_part_dominates (A : Finset ℝ) (hA : 2 ≤ A.card) :
    ∃ B : Finset ℝ, (∀ x ∈ B, 0 < x) ∧
      A.card ≤ 3 * B.card ∧ B.card ≤ A.card ∧
      (B + B).card ≤ (A + A).card ∧ (B * B).card ≤ (A * A).card := by
  let P := A.filter (fun x => 0 < x)
  let N := A.filter (fun x => x < 0)
  have hP : P ⊆ A := Finset.filter_subset _ _
  have hN : N ⊆ A := Finset.filter_subset _ _
  have hcover : A ⊆ (P ∪ N) ∪ {0} := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, P, N, Finset.mem_filter]
    rcases lt_trichotomy 0 x with hpos | heq | hneg
    · exact Or.inl (Or.inl ⟨hx, hpos⟩)
    · exact Or.inr heq.symm
    · exact Or.inl (Or.inr ⟨hx, hneg⟩)
  have hcard : A.card ≤ P.card + N.card + 1 := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (P ∪ N) ({0} : Finset ℝ)
    have h3 := Finset.card_union_le P N
    simp only [Finset.card_singleton] at h2
    omega
  by_cases hPN : N.card ≤ P.card
  · refine ⟨P, ?_, ?_, Finset.card_le_card hP, ?_, ?_⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · omega
    · exact Finset.card_le_card (Finset.add_subset_add hP hP)
    · exact Finset.card_le_card (Finset.mul_subset_mul hP hP)
  · refine ⟨-N, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp hx
      have hy' : y < 0 := (Finset.mem_filter.mp hy).2
      linarith
    · rw [Finset.card_neg]
      omega
    · rw [Finset.card_neg]
      exact Finset.card_le_card hN
    · rw [← neg_add, Finset.card_neg]
      exact Finset.card_le_card (Finset.add_subset_add hN hN)
    · rw [neg_mul_neg]
      exact Finset.card_le_card (Finset.mul_subset_mul hN hN)


/-- A sign-unrestricted version of Solymosi's bound.  The factor 81 comes
from passing to a positive part with at least one third of the elements. -/
theorem solymosi_real (A : Finset ℝ) :
    (A.card : ℝ) ^ 4 ≤
      81 * ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) *
        (3 + 2 * Real.log (A.card : ℝ)) := by
  by_cases hsmall : A.card < 2
  · have hz : A.card = 0 ∨ A.card = 1 := by omega
    rcases hz with hz | ho
    · have hA : A = ∅ := Finset.card_eq_zero.mp hz
      simp [hA]
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp ho
      norm_num [Finset.singleton_add_singleton, Finset.singleton_mul_singleton]
  · have hsize : 2 ≤ A.card := by omega
    obtain ⟨B, hB, hbig, hBA, hSB, hPB⟩ := positive_part_dominates A hsize
    have hb1 : 1 ≤ B.card := by omega
    have hbpos : 0 < (B.card : ℝ) := by exact_mod_cast (show 0 < B.card by omega)
    have hb1' : 1 ≤ (B.card : ℝ) := by exact_mod_cast hb1
    have hBA' : (B.card : ℝ) ≤ A.card := by exact_mod_cast hBA
    have hSB' : ((B + B).card : ℝ) ≤ (A + A).card := by exact_mod_cast hSB
    have hPB' : ((B * B).card : ℝ) ≤ (A * A).card := by exact_mod_cast hPB
    have hbig' : (A.card : ℝ) ≤ 3 * (B.card : ℝ) := by exact_mod_cast hbig
    have hlog : Real.log (B.card : ℝ) ≤ Real.log (A.card : ℝ) :=
      Real.log_le_log hbpos hBA'
    have hlognonneg : 0 ≤ Real.log (B.card : ℝ) := Real.log_nonneg hb1'
    have hL : 0 ≤ 3 + 2 * Real.log (B.card : ℝ) := by linarith
    have hSsq : ((B + B).card : ℝ) ^ 2 ≤ ((A + A).card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hSB' 2
    have hprod : ((B + B).card : ℝ) ^ 2 * ((B * B).card : ℝ) ≤
        ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) := by
      exact mul_le_mul hSsq hPB' (by positivity) (by positivity)
    have hbound : (B.card : ℝ) ^ 4 ≤
        ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) *
          (3 + 2 * Real.log (A.card : ℝ)) := by
      calc
        (B.card : ℝ) ^ 4 ≤
            ((B + B).card : ℝ) ^ 2 * ((B * B).card : ℝ) *
              (3 + 2 * Real.log (B.card : ℝ)) := solymosi_positive B hB
        _ ≤ ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) *
              (3 + 2 * Real.log (A.card : ℝ)) := by
          apply mul_le_mul hprod (by linarith) hL (by positivity)
    calc
      (A.card : ℝ) ^ 4 ≤ (3 * (B.card : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hbig' 4
      _ = 81 * (B.card : ℝ) ^ 4 := by ring
      _ ≤ 81 * (((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) *
          (3 + 2 * Real.log (A.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = _ := by ring


/-- A concrete uniform constant, positive when `ε > 2/3`. -/
def powerConstant (ε : ℝ) : ℝ := (81 * (3 + 2 / (3 * ε - 2)))⁻¹

lemma powerConstant_pos (ε : ℝ) (hε : (2 : ℝ) / 3 < ε) :
    0 < powerConstant ε := by
  have hδ : 0 < 3 * ε - 2 := by linarith
  unfold powerConstant
  positivity

/-- Every fixed exponent below `4/3` follows from the logarithmic bound,
with an explicit constant uniform over all finite real sets. The upper
restriction `ε < 2` also handles the empty set correctly. -/
theorem solymosi_real_power (ε : ℝ)
    (hε : (2 : ℝ) / 3 < ε) (hε2 : ε < 2) (A : Finset ℝ) :
    (max (A + A).card (A * A).card : ℝ) ≥
      powerConstant ε * (A.card : ℝ) ^ (2 - ε) := by
  let δ : ℝ := 3 * ε - 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let D : ℝ := 81 * (3 + 2 / δ)
  have hD : 1 ≤ D := by
    have hdiv : 0 ≤ 2 / δ := div_nonneg (by norm_num) hδ.le
    dsimp [D]
    nlinarith
  have hDpos : 0 < D := by linarith
  change D⁻¹ * (A.card : ℝ) ^ (2 - ε) ≤ _
  by_cases hz : A.card = 0
  · have he : 2 - ε ≠ 0 := ne_of_gt (by linarith)
    have hA : A = ∅ := Finset.card_eq_zero.mp hz
    simp [hA, Real.zero_rpow he]
  · let n : ℝ := A.card
    let M : ℝ := (max (A + A).card (A * A).card : ℝ)
    have hn1 : 1 ≤ n := by
      dsimp [n]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hnpos : 0 < n := by linarith
    have hn0 : 0 ≤ n := hnpos.le
    have hM0 : 0 ≤ M := by dsimp [M]; positivity
    have hS : ((A + A).card : ℝ) ≤ M := by
      dsimp [M]
      exact_mod_cast le_max_left (A + A).card (A * A).card
    have hP : ((A * A).card : ℝ) ≤ M := by
      dsimp [M]
      exact_mod_cast le_max_right (A + A).card (A * A).card
    have hSM : ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) ≤ M ^ 3 := by
      have hsq : ((A + A).card : ℝ) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (by positivity) hS 2
      calc
        ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) ≤ M ^ 2 * M :=
          mul_le_mul hsq hP (by positivity) (by positivity)
        _ = M ^ 3 := by ring
    have hlog := Real.log_le_rpow_div hn0 hδ
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hpow1 : 1 ≤ n ^ δ := Real.one_le_rpow hn1 hδ.le
    have hlogbound : 81 * (3 + 2 * Real.log n) ≤ D * n ^ δ := by
      dsimp [D]
      have htmp : 81 * (3 + 2 * Real.log n) ≤
          81 * (3 * n ^ δ + 2 * (n ^ δ / δ)) := by linarith
      convert htmp using 1; ring
    have hraw := solymosi_real A
    have hmain : n ^ 4 ≤ M ^ 3 * D * n ^ δ := by
      calc
        n ^ 4 ≤ 81 * ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) *
            (3 + 2 * Real.log n) := hraw
        _ = (((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ)) *
              (81 * (3 + 2 * Real.log n)) := by ring
        _ ≤ M ^ 3 * (D * n ^ δ) := by
          apply mul_le_mul hSM hlogbound (by positivity) (by positivity)
        _ = M ^ 3 * D * n ^ δ := by ring
    have hexp : (n ^ (2 - ε)) ^ 3 * n ^ δ = n ^ 4 := by
      rw [← Real.rpow_natCast (n ^ (2 - ε)) 3,
        ← Real.rpow_mul hn0, ← Real.rpow_add hnpos]
      have h : (2 - ε) * 3 + δ = (4 : ℝ) := by dsimp [δ]; ring
      norm_num only [Nat.cast_ofNat]
      rw [h]
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast n 4
    have hδpow : 0 < n ^ δ := Real.rpow_pos_of_pos hnpos _
    have hcancel : (n ^ (2 - ε)) ^ 3 ≤ M ^ 3 * D := by
      apply le_of_mul_le_mul_right ?_ hδpow
      rw [hexp]
      exact hmain
    have hD3 : D ≤ D ^ 3 := by
      have hD2 : 1 ≤ D ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hD2 (show 0 ≤ D by linarith)
      nlinarith [hmul]
    have hcube : (n ^ (2 - ε)) ^ 3 ≤ (D * M) ^ 3 := by
      calc
        (n ^ (2 - ε)) ^ 3 ≤ M ^ 3 * D := hcancel
        _ ≤ M ^ 3 * D ^ 3 := mul_le_mul_of_nonneg_left hD3 (by positivity)
        _ = (D * M) ^ 3 := by ring
    have hbase : n ^ (2 - ε) ≤ D * M :=
      (pow_le_pow_iff_left₀ (Real.rpow_nonneg hn0 _) (mul_nonneg hDpos.le hM0)
        (by norm_num : (3 : ℕ) ≠ 0)).mp hcube
    have hfinal : (n ^ (2 - ε)) / D ≤ M := by
      apply (div_le_iff₀ hDpos).2
      linarith
    change D⁻¹ * n ^ (2 - ε) ≤ M
    simpa [div_eq_mul_inv, mul_comm] using hfinal


/-- The specification's fixed-exponent conclusion holds for all finite real
sets when `2/3 < ε < 1`. -/
theorem erdos_52_real_above_two_thirds (ε : ℝ)
    (hε : (2 : ℝ) / 3 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ,
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  refine ⟨powerConstant ε, powerConstant_pos ε hε, ?_⟩
  intro A
  exact solymosi_real_power ε hε (by linarith) A

/-- Integer version of the explicit logarithmic bound. -/
theorem solymosi_integers (A : Finset ℤ) :
    (A.card : ℝ) ^ 4 ≤
      81 * ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) *
        (3 + 2 * Real.log (A.card : ℝ)) := by
  let f := Int.castRingHom ℝ
  have hf : Function.Injective f := Int.cast_injective
  have h0 := Finset.card_image_of_injective A hf
  have h1 := Finset.card_image_of_injective (A + A) hf
  have h2 := Finset.card_image_of_injective (A * A) hf
  rw [Finset.image_add f] at h1
  rw [Finset.image_mul f] at h2
  have hh := solymosi_real (A.image f)
  rw [h0, h1, h2] at hh
  exact hh

/-- A customary form with `log (2|A|)`. The convention `log 0 = 0`
makes the empty-set case valid without an extra hypothesis. -/
theorem solymosi_integers_log_two (A : Finset ℤ) :
    (A.card : ℝ) ^ 4 ≤
      486 * ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) *
        Real.log (2 * (A.card : ℝ)) := by
  by_cases h0 : A.card = 0
  · have hA : A = ∅ := Finset.card_eq_zero.mp h0
    simp [hA]
  · have hn1 : 1 ≤ (A.card : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hnpos : 0 < (A.card : ℝ) := by linarith
    have hlognonneg : 0 ≤ Real.log (A.card : ℝ) := Real.log_nonneg hn1
    have hlogtwo : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h
      exact h
    have hlog : 3 + 2 * Real.log (A.card : ℝ) ≤
        6 * Real.log (2 * (A.card : ℝ)) := by
      rw [Real.log_mul (by norm_num) hnpos.ne']
      linarith
    calc
      (A.card : ℝ) ^ 4 ≤
          81 * ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) *
            (3 + 2 * Real.log (A.card : ℝ)) := solymosi_integers A
      _ ≤ 81 * ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) *
            (6 * Real.log (2 * (A.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring

/-- Explicit quotient form of the integer sum-product estimate. -/
theorem solymosi_integers_quotient (A : Finset ℤ) :
    (A.card : ℝ) ^ 4 / (486 * Real.log (2 * (A.card : ℝ))) ≤
      ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) := by
  by_cases h0 : A.card = 0
  · have hA : A = ∅ := Finset.card_eq_zero.mp h0
    simp [hA]
  · have hn1 : 1 ≤ (A.card : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hlogpos : 0 < Real.log (2 * (A.card : ℝ)) := by
      apply Real.log_pos
      linarith
    apply (div_le_iff₀ (mul_pos (by norm_num) hlogpos)).2
    have h := solymosi_integers_log_two A
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- A uniform fixed-exponent integer bound with the concrete constant above.
It applies throughout `2/3 < ε < 2`. -/
theorem solymosi_integers_power (ε : ℝ)
    (hε : (2 : ℝ) / 3 < ε) (hε2 : ε < 2) (A : Finset ℤ) :
    (max (A + A).card (A * A).card : ℝ) ≥
      powerConstant ε * (A.card : ℝ) ^ (2 - ε) := by
  let f := Int.castRingHom ℝ
  have hf : Function.Injective f := Int.cast_injective
  have h0 := Finset.card_image_of_injective A hf
  have h1 := Finset.card_image_of_injective (A + A) hf
  have h2 := Finset.card_image_of_injective (A * A) hf
  rw [Finset.image_add f] at h1
  rw [Finset.image_mul f] at h2
  have hh := solymosi_real_power ε hε hε2 (A.image f)
  rw [h0, h1, h2] at hh
  exact hh

/-- The assertion in the integer specification holds unconditionally for
every fixed `2/3 < ε < 1`; no claim is made for smaller positive ε. -/
theorem erdos_52_above_two_thirds (ε : ℝ)
    (hε : (2 : ℝ) / 3 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  refine ⟨powerConstant ε, powerConstant_pos ε hε, ?_⟩
  intro A
  exact solymosi_integers_power ε hε (by linarith) A

/-- The same restricted result in the quantifier order of the specification. -/
theorem erdos_52_restricted : ∀ (ε : ℝ), 0 < ε → ε < 1 → (2 : ℝ) / 3 < ε →
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  intro ε _ hε1 hε
  exact erdos_52_above_two_thirds ε hε hε1

end


end Erdos52Solymosi
