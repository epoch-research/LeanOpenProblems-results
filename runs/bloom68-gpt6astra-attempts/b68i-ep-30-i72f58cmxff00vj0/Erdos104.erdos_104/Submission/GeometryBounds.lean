import FormalConjecturesUtil

/-! Elementary counting bounds for the unit-circle problem. -/

open EuclideanGeometry Classical
open scoped BigOperators

namespace UnitCircleBounds

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma finrank_plane : Module.finrank ℝ Plane = 2 := by simp [Plane]

lemma circle_eq_of_three {s t : Sphere Plane} {a b c : Plane}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (has : a ∈ s) (hbs : b ∈ s) (hcs : c ∈ s)
    (hat : a ∈ t) (hbt : b ∈ t) (hct : c ∈ t) : s = t := by
  by_contra hst
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two finrank_plane
    hst hab has hbs hcs hat hbt hct with h | h
  · exact hac h.symm
  · exact hbc h.symm

lemma centers_two {a b c₁ c₂ c : Plane} (hab : a ≠ b) (hc : c₁ ≠ c₂)
    (h₁a : dist c₁ a = 1) (h₂a : dist c₂ a = 1) (ha : dist c a = 1)
    (h₁b : dist c₁ b = 1) (h₂b : dist c₂ b = 1) (hb : dist c b = 1) :
    c = c₁ ∨ c = c₂ :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_plane hab hc h₁a h₂a ha h₁b h₂b hb

lemma incident_ncard (P : Finset Plane) (s : Sphere Plane) :
    {p ∈ (P : Set Plane) | p ∈ s}.ncard = (P.filter (· ∈ s)).card := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

def qualifying (P : Finset Plane) : Set (Sphere Plane) :=
  {s | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set Plane) | p ∈ s}.ncard}

lemma exists_three_subset {P : Finset Plane} {s : Sphere Plane} (hs : s ∈ qualifying P) :
    ∃ t ∈ P.powersetCard 3, ∀ p ∈ t, p ∈ s := by
  have hc : 3 ≤ (P.filter (· ∈ s)).card := by
    rw [← incident_ncard]
    exact hs.2
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hc
  refine ⟨t, Finset.mem_powersetCard.mpr ⟨hts.trans (Finset.filter_subset _ _), htcard⟩,
    fun p hp => (Finset.mem_filter.mp (hts hp)).2⟩

lemma qualifying_finite_and_bound (P : Finset Plane) :
    (qualifying P).Finite ∧ (qualifying P).ncard ≤ P.card.choose 3 := by
  choose t htm hts using (fun s : qualifying P => exists_three_subset s.property)
  let f : qualifying P → ↥(P.powersetCard 3) := fun s => ⟨t s, htm s⟩
  have hf : Function.Injective f := by
    intro s₁ s₂ h
    have he : t s₁ = t s₂ := congrArg Subtype.val h
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card_iff.mp (by rw [(Finset.mem_powersetCard.mp (htm s₁)).2]; decide)
    apply Subtype.ext
    apply circle_eq_of_three hab hac hbc (hts s₁ a ha) (hts s₁ b hb) (hts s₁ c hc)
    · exact hts s₂ a (he ▸ ha)
    · exact hts s₂ b (he ▸ hb)
    · exact hts s₂ c (he ▸ hc)
  let : Finite (qualifying P) := Finite.of_injective f hf
  let : Fintype (qualifying P) := Fintype.ofFinite _
  refine ⟨Set.toFinite _, ?_⟩
  simpa [Set.fintypeCard_eq_ncard, Fintype.card_coe, Finset.card_powersetCard] using
    Fintype.card_le_of_injective f hf

lemma circle_eq_or_eq_of_pair {s₁ s₂ s : Sphere Plane} {a b : Plane}
    (hab : a ≠ b) (hs : s₁ ≠ s₂)
    (hr₁ : s₁.radius = 1) (hr₂ : s₂.radius = 1) (hr : s.radius = 1)
    (ha₁ : a ∈ s₁) (ha₂ : a ∈ s₂) (ha : a ∈ s)
    (hb₁ : b ∈ s₁) (hb₂ : b ∈ s₂) (hb : b ∈ s) : s = s₁ ∨ s = s₂ := by
  have hc : s₁.center ≠ s₂.center := (Sphere.center_ne_iff_ne_of_mem ha₁ ha₂).mpr hs
  have h := centers_two hab hc ((mem_sphere'.mp ha₁).trans hr₁)
    ((mem_sphere'.mp ha₂).trans hr₂) ((mem_sphere'.mp ha).trans hr)
    ((mem_sphere'.mp hb₁).trans hr₁) ((mem_sphere'.mp hb₂).trans hr₂)
    ((mem_sphere'.mp hb).trans hr)
  exact h.imp (fun h => Sphere.ext h (hr.trans hr₁.symm))
    (fun h => Sphere.ext h (hr.trans hr₂.symm))

lemma qualifying_quadratic (P : Finset Plane) :
    (qualifying P).ncard * 3 ≤ (P.card.choose 2) * 2 := by
  let C := (qualifying_finite_and_bound P).1.toFinset
  let B := P.powersetCard 2
  let r : Sphere Plane → Finset Plane → Prop := fun s t => ∀ p ∈ t, p ∈ s
  have hlow : ∀ s ∈ C, 3 ≤ (Finset.bipartiteAbove r B s).card := by
    intro s hs
    have hs' : s ∈ qualifying P := by simpa [C] using hs
    obtain ⟨t, htm, hts⟩ := exists_three_subset hs'
    have htc : t.card = 3 := (Finset.mem_powersetCard.mp htm).2
    have htP : t ⊆ P := (Finset.mem_powersetCard.mp htm).1
    have hsub : t.powersetCard 2 ⊆ Finset.bipartiteAbove r B s := by
      intro u hu
      obtain ⟨hut, huc⟩ := Finset.mem_powersetCard.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hut.trans htP, huc⟩,
        fun p hp => hts p (hut hp)⟩
    simpa [Finset.card_powersetCard, htc] using Finset.card_le_card hsub
  have hupp : ∀ t ∈ B, (Finset.bipartiteBelow r C t).card ≤ 2 := by
    intro t ht
    obtain ⟨a, b, hab, rfl⟩ :=
      Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
    by_contra hn
    obtain ⟨s₁, s₂, s, h₁, h₂, h, h₁₂, h₁s, h₂s⟩ :=
      Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge hn)
    have hh₁ := Finset.mem_filter.mp h₁
    have hh₂ := Finset.mem_filter.mp h₂
    have hh := Finset.mem_filter.mp h
    have hs₁ : s₁ ∈ qualifying P := by simpa [C] using hh₁.1
    have hs₂ : s₂ ∈ qualifying P := by simpa [C] using hh₂.1
    have hs : s ∈ qualifying P := by simpa [C] using hh.1
    have ha₁ : a ∈ s₁ := hh₁.2 a (by simp)
    have ha₂ : a ∈ s₂ := hh₂.2 a (by simp)
    have ha : a ∈ s := hh.2 a (by simp)
    have hb₁ : b ∈ s₁ := hh₁.2 b (by simp)
    have hb₂ : b ∈ s₂ := hh₂.2 b (by simp)
    have hb : b ∈ s := hh.2 b (by simp)
    rcases circle_eq_or_eq_of_pair hab h₁₂ hs₁.1 hs₂.1 hs.1 ha₁ ha₂ ha hb₁ hb₂ hb with he | he
    · exact h₁s he.symm
    · exact h₂s he.symm
  have h := Finset.card_mul_le_card_mul r hlow hupp
  rw [Set.ncard_eq_toFinset_card _ (qualifying_finite_and_bound P).1]
  simpa only [C, B, Finset.card_powersetCard] using h

noncomputable def count (P : Finset Plane) : ℕ := (qualifying P).ncard

def possible (n : ℕ) : Set ℕ := {k | ∃ P : Finset Plane, P.card = n ∧ count P = k}

noncomputable def maxCount (n : ℕ) : ℕ := sSup (possible n)

lemma possible_nonempty (n : ℕ) : (possible n).Nonempty := by
  obtain ⟨P, hP⟩ := Finset.exists_card_eq (α := Plane) n
  exact ⟨count P, P, hP, rfl⟩

lemma possible_bdd (n : ℕ) : BddAbove (possible n) := by
  refine ⟨n.choose 3, ?_⟩
  rintro k ⟨P, hP, rfl⟩
  simpa only [count, hP] using (qualifying_finite_and_bound P).2

lemma max_attained (n : ℕ) : ∃ P : Finset Plane, P.card = n ∧ count P = maxCount n :=
  Nat.sSup_mem (possible_nonempty n) (possible_bdd n)

lemma count_le_max (P : Finset Plane) : count P ≤ maxCount P.card :=
  le_csSup (possible_bdd _) ⟨P, rfl, rfl⟩

lemma max_quadratic (n : ℕ) : maxCount n * 3 ≤ (n.choose 2) * 2 := by
  obtain ⟨P, hP, hC⟩ := max_attained n
  have h : count P * 3 ≤ P.card.choose 2 * 2 := qualifying_quadratic P
  simpa only [hP, hC] using h

lemma max_littleO_of_uniform
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card →
      (count P : ℝ) ≤ ε * (P.card : ℝ) ^ 2) :
    (fun n : ℕ => (maxCount n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  obtain ⟨P, hP, hC⟩ := max_attained n
  have hbound := hN P (hP ▸ hn)
  rw [hP, hC] at hbound
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (maxCount n) : (0 : ℝ) ≤ _),
    abs_of_nonneg (sq_nonneg (n : ℝ))] using hbound

/-- Unit circles containing at least `k` of the input points. -/
def richCircles (P : Finset Plane) (k : ℕ) : Set (Sphere Plane) :=
  {s | s.radius = 1 ∧ k ≤ {p ∈ (P : Set Plane) | p ∈ s}.ncard}

lemma richCircles_finite (P : Finset Plane) {k : ℕ} (hk : 3 ≤ k) :
    (richCircles P k).Finite :=
  (qualifying_finite_and_bound P).1.subset fun _ hs => ⟨hs.1, hk.trans hs.2⟩

lemma pair_multiplicity (C : Finset (Sphere Plane))
    (hC : ∀ s ∈ C, s.radius = 1) {a b : Plane} (hab : a ≠ b) :
    (C.filter fun s => a ∈ s ∧ b ∈ s).card ≤ 2 := by
  by_contra hn
  obtain ⟨s₁, s₂, s, h₁, h₂, h, h₁₂, h₁s, h₂s⟩ :=
    Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge hn)
  obtain ⟨h₁C, ha₁, hb₁⟩ := Finset.mem_filter.mp h₁
  obtain ⟨h₂C, ha₂, hb₂⟩ := Finset.mem_filter.mp h₂
  obtain ⟨hC', ha, hb⟩ := Finset.mem_filter.mp h
  rcases circle_eq_or_eq_of_pair hab h₁₂ (hC _ h₁C) (hC _ h₂C) (hC _ hC')
      ha₁ ha₂ ha hb₁ hb₂ hb with he | he
  · exact h₁s he.symm
  · exact h₂s he.symm

/-- The pair budget also bounds every higher-richness tail. -/
lemma richCircles_bound (P : Finset Plane) {k : ℕ} (hk : 3 ≤ k) :
    (richCircles P k).ncard * k.choose 2 ≤ (P.card.choose 2) * 2 := by
  let C := (richCircles_finite P hk).toFinset
  let B := P.powersetCard 2
  let r : Sphere Plane → Finset Plane → Prop := fun s t => ∀ p ∈ t, p ∈ s
  have hlow : ∀ s ∈ C, k.choose 2 ≤ (Finset.bipartiteAbove r B s).card := by
    intro s hs
    have hs' : s ∈ richCircles P k := by simpa [C] using hs
    have hc : k ≤ (P.filter (· ∈ s)).card := by
      rw [← incident_ncard]
      exact hs'.2
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hc
    have htP : t ⊆ P := hts.trans (Finset.filter_subset _ _)
    have hsub : t.powersetCard 2 ⊆ Finset.bipartiteAbove r B s := by
      intro u hu
      obtain ⟨hut, huc⟩ := Finset.mem_powersetCard.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hut.trans htP, huc⟩,
        fun p hp => (Finset.mem_filter.mp (hts (hut hp))).2⟩
    simpa only [Finset.card_powersetCard, htcard] using Finset.card_le_card hsub
  have hupp : ∀ t ∈ B, (Finset.bipartiteBelow r C t).card ≤ 2 := by
    intro t ht
    obtain ⟨a, b, hab, rfl⟩ :=
      Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
    have hrad : ∀ s ∈ C, s.radius = 1 := by
      intro s hs
      have hs' : s ∈ richCircles P k := by simpa [C] using hs
      exact hs'.1
    simpa [Finset.bipartiteBelow, r] using pair_multiplicity C hrad hab
  have h := Finset.card_mul_le_card_mul r hlow hupp
  rw [Set.ncard_eq_toFinset_card _ (richCircles_finite P hk)]
  simpa only [C, B, Finset.card_powersetCard] using h

lemma common_distance_card (P : Finset Plane) (d : ℝ) {a b : Plane} (hab : a ≠ b) :
    (P.filter fun p => dist p a = d ∧ dist p b = d).card ≤ 2 := by
  by_contra hn
  obtain ⟨p₁, p₂, p, h₁, h₂, h, h₁₂, h₁p, h₂p⟩ :=
    Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge hn)
  obtain ⟨_, h₁a, h₁b⟩ := Finset.mem_filter.mp h₁
  obtain ⟨_, h₂a, h₂b⟩ := Finset.mem_filter.mp h₂
  obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp h
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_plane hab h₁₂
      h₁a h₂a ha h₁b h₂b hb with he | he
  · exact h₁p he.symm
  · exact h₂p he.symm

noncomputable def distanceNeighbors (P : Finset Plane) (d : ℝ) (a : Plane) : Finset Plane :=
  P.filter fun b => dist a b = d

noncomputable def distancePairs (P : Finset Plane) (d : ℝ) : Finset (Plane × Plane) :=
  (P ×ˢ P).filter fun ab => dist ab.1 ab.2 = d

lemma distancePairs_card (P : Finset Plane) (d : ℝ) :
    (distancePairs P d).card = ∑ a ∈ P, (distanceNeighbors P d a).card := by
  simp only [distancePairs, distanceNeighbors, Finset.card_filter, Finset.sum_product]

lemma distance_wedge_bound (P : Finset Plane) (d : ℝ) :
    (∑ a ∈ P, ((distanceNeighbors P d a).card).choose 2) ≤ P.card.choose 2 * 2 := by
  let B := P.powersetCard 2
  let r : Plane → Finset Plane → Prop := fun a t => ∀ b ∈ t, dist a b = d
  have habove (a : Plane) :
      Finset.bipartiteAbove r B a = (distanceNeighbors P d a).powersetCard 2 := by
    ext t
    simp only [Finset.mem_bipartiteAbove, B, Finset.mem_powersetCard, r,
      distanceNeighbors, Finset.subset_iff, Finset.mem_filter]
    aesop
  have hupp : ∀ t ∈ B, (Finset.bipartiteBelow r P t).card ≤ 2 := by
    intro t ht
    obtain ⟨a, b, hab, rfl⟩ :=
      Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
    simpa [Finset.bipartiteBelow, r] using common_distance_card P d hab
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := P) (t := B)
  simp_rw [habove, Finset.card_powersetCard] at h
  rw [h]
  calc
    _ ≤ ∑ _t ∈ B, 2 := Finset.sum_le_sum hupp
    _ = _ := by simp [B]

lemma distancePairs_sq_bound (P : Finset Plane) (d : ℝ) :
    ((distancePairs P d).card : ℝ) ^ 2 ≤ 3 * (P.card : ℝ) ^ 3 := by
  let deg : Plane → ℝ := fun a => (distanceNeighbors P d a).card
  have hw : (∑ a ∈ P, ((distanceNeighbors P d a).card.choose 2 : ℝ)) ≤
      (P.card.choose 2 : ℝ) * 2 := by
    exact_mod_cast distance_wedge_bound P d
  simp_rw [Nat.cast_choose_two] at hw
  have hid : (∑ a ∈ P, (deg a) ^ 2) =
      2 * (∑ a ∈ P, deg a * (deg a - 1) / 2) + ∑ a ∈ P, deg a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have hd : ∑ a ∈ P, deg a ≤ (P.card : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _a ∈ P, (P.card : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        change ((P.filter fun b => dist a b = d).card : ℝ) ≤ _
        exact_mod_cast Finset.card_filter_le P (fun b => dist a b = d)
      _ = _ := by simp [sq]
  have hs : (∑ a ∈ P, (deg a) ^ 2) ≤ 3 * (P.card : ℝ) ^ 2 := by
    change (∑ a ∈ P, deg a * (deg a - 1) / 2) ≤
      (P.card : ℝ) * ((P.card : ℝ) - 1) / 2 * 2 at hw
    nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq P deg (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  rw [distancePairs_card, Nat.cast_sum]
  change (∑ a ∈ P, deg a) ^ 2 ≤ _
  calc
    _ ≤ (∑ a ∈ P, (deg a) ^ 2) * (P.card : ℝ) := hc
    _ ≤ (3 * (P.card : ℝ) ^ 2) * (P.card : ℝ) :=
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Unit circles for which the configuration contains the endpoints of a diameter. -/
def diameterCircles (P : Finset Plane) : Set (Sphere Plane) :=
  {s | s.radius = 1 ∧ ∃ a ∈ P, ∃ b ∈ P, s.IsDiameter a b}

lemma diameterCircles_eq_image (P : Finset Plane) :
    diameterCircles P =
      (fun ab : Plane × Plane => Sphere.ofDiameter ab.1 ab.2) ''
        (distancePairs P 2 : Set (Plane × Plane)) := by
  ext s
  constructor
  · rintro ⟨hr, a, ha, b, hb, hd⟩
    refine ⟨(a, b), ?_, hd.ofDiameter_eq⟩
    simp only [Finset.mem_coe, distancePairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, hb⟩, by simpa [hr] using hd.dist_left_right⟩
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    obtain ⟨⟨ha, hb⟩, hd⟩ : (a ∈ P ∧ b ∈ P) ∧ dist a b = 2 := by
      simpa [distancePairs] using hab
    refine ⟨?_, a, ha, b, hb, Sphere.isDiameter_ofDiameter a b⟩
    simp [Sphere.ofDiameter, hd]

lemma diameterCircles_finite (P : Finset Plane) : (diameterCircles P).Finite := by
  rw [diameterCircles_eq_image]
  exact (distancePairs P 2).finite_toSet.image _

lemma diameterCircles_ncard_le (P : Finset Plane) :
    (diameterCircles P).ncard ≤ (distancePairs P 2).card := by
  rw [diameterCircles_eq_image]
  simpa using Set.ncard_image_le (s := (distancePairs P 2 : Set (Plane × Plane)))

lemma diameterCircles_sq_bound (P : Finset Plane) :
    ((diameterCircles P).ncard : ℝ) ^ 2 ≤ 3 * (P.card : ℝ) ^ 3 := by
  have h : ((diameterCircles P).ncard : ℝ) ≤ (distancePairs P 2).card := by
    exact_mod_cast diameterCircles_ncard_le P
  have h' := distancePairs_sq_bound P 2
  have h₀ : (0 : ℝ) ≤ (diameterCircles P).ncard := Nat.cast_nonneg _
  nlinarith

/-- Diameter-containing circles are uniformly subquadratic. -/
lemma diameterCircles_subquadratic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card →
      ((diameterCircles P).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (3 / ε ^ 2)
  refine ⟨N, fun P hP => ?_⟩
  have hn : (N : ℝ) ≤ P.card := by exact_mod_cast hP
  have he : 0 < ε ^ 2 := sq_pos_of_pos hε
  have h3 : 3 ≤ ε ^ 2 * (P.card : ℝ) := by
    have hh := (div_le_iff₀ he).mp (hN.trans hn)
    simpa only [mul_comm] using hh
  have hp : 0 ≤ (P.card : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) _
  have hprod := mul_le_mul_of_nonneg_right h3 hp
  have hd := diameterCircles_sq_bound P
  have hnonneg : 0 ≤ ε * (P.card : ℝ) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  nlinarith [sq_nonneg (((diameterCircles P).ncard : ℝ) - ε * (P.card : ℝ) ^ 2)]

/-- The rich circles remaining after removing all diameter-pair degeneracies. -/
def nonDiametricCircles (P : Finset Plane) : Set (Sphere Plane) :=
  qualifying P \ diameterCircles P

lemma nonDiametricCircles_finite (P : Finset Plane) : (nonDiametricCircles P).Finite :=
  (qualifying_finite_and_bound P).1.subset Set.sdiff_subset

lemma count_le_nonDiametric_add_diameter (P : Finset Plane) :
    count P ≤ (nonDiametricCircles P).ncard + (diameterCircles P).ncard :=
  Set.ncard_le_ncard_sdiff_add_ncard (qualifying P) (diameterCircles P)
    (diameterCircles_finite P)

/-- It suffices to establish the subquadratic estimate for non-diametric rich circles. -/
lemma max_littleO_of_nonDiametric
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card →
      ((nonDiametricCircles P).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2) :
    (fun n : ℕ => (maxCount n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  apply max_littleO_of_uniform
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, h₁⟩ := h (ε / 2) hhalf
  obtain ⟨N₂, h₂⟩ := diameterCircles_subquadratic (ε / 2) hhalf
  refine ⟨max N₁ N₂, fun P hP => ?_⟩
  have hb₁ := h₁ P ((le_max_left _ _).trans hP)
  have hb₂ := h₂ P ((le_max_right _ _).trans hP)
  have hb : (count P : ℝ) ≤
      ((nonDiametricCircles P).ncard : ℝ) + ((diameterCircles P).ncard : ℝ) := by
    exact_mod_cast count_le_nonDiametric_add_diameter P
  linarith

lemma max_littleO_iff_uniform :
    ((fun n : ℕ => (maxCount n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card →
      (count P : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Asymptotics.isLittleO_iff.mp h hε)
    refine ⟨N, fun P hP => ?_⟩
    have hb := hN P.card hP
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (maxCount P.card) : (0 : ℝ) ≤ _),
      abs_of_nonneg (sq_nonneg (P.card : ℝ))] at hb
    have hc : (count P : ℝ) ≤ maxCount P.card := by exact_mod_cast count_le_max P
    exact hc.trans hb
  · exact max_littleO_of_uniform

end UnitCircleBounds
