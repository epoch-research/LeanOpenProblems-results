import Mathlib

/-!
# Extracting favorite nine-sets from aggregate triple agreement

Everything is counted with replacement, including the ordered neighbor pairs. At a fixed root,
a bad quadruple has a bad triple on positions 213 or 324. A smallest failure row in the table
of *two independent pairs* therefore supplies a frequent actual nine-element list.

`extract` measures the exceptional count by the variance and the unnormalized mass of failing
triples for the degree-squared root law. In `extract_small`, normalized bounds `u³` and `u²`
on these two quantities give at most `3 u n` exceptions, with pair error at most `u d²`
uniformly on the other roots. Any positive `d` is allowed, in particular `√(9n)` for `n > 0`.
-/

namespace NonFano.Favorite

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The actual common-neighbor list (not just its cardinality). -/
def cn (a b : V) : Finset V := G.neighborFinset a ∩ G.neighborFinset b

lemma cn_comm (a b : V) : cn G a b = cn G b a := inter_comm _ _

/-- Ordered pairs of neighbors, with replacement. -/
def neighborPairs (w : V) : Finset (V × V) := (G.neighborFinset w).product (G.neighborFinset w)

omit [DecidableEq V] in
@[simp] lemma card_neighborPairs (w : V) : (neighborPairs G w).card = G.degree w ^ 2 := by
  simp [neighborPairs, sq]

/-- Ordered neighbor pairs not exhibiting `s`. Definitionally `TwinPick.badPairs`. -/
def badPairs (w : V) (s : Finset V) : Finset (V × V) :=
  (neighborPairs G w).filter (fun p => cn G p.1 p.2 ≠ s)

/-- Ordered pairs exhibiting exactly `s`, including diagonal pairs. -/
def goodPairs (w : V) (s : Finset V) : Finset (V × V) :=
  (neighborPairs G w).filter (fun p => cn G p.1 p.2 = s)

lemma card_goodPairs_add_badPairs (w : V) (s : Finset V) :
    (goodPairs G w s).card + (badPairs G w s).card = G.degree w ^ 2 := by
  rw [goodPairs, badPairs, card_filter_add_card_filter_not, card_neighborPairs]

/-- Triples `(a,b,c)` of neighbors whose lists on `ab` and `ac` disagree or are not nine-sets. -/
def badTriples (w : V) : Finset (V × V × V) :=
  ((G.neighborFinset w).product (neighborPairs G w)).filter
    (fun q => cn G q.1 q.2.1 ≠ cn G q.1 q.2.2 ∨ (cn G q.1 q.2.1).card ≠ 9)

/-- Bad quadruples: the lists on the first and last pair are not the same nine-set. -/
def badQuads (w : V) : Finset ((V × V) × (V × V)) :=
  ((neighborPairs G w).product (neighborPairs G w)).filter
    (fun q => cn G q.1.1 q.1.2 ≠ cn G q.2.1 q.2.2 ∨ (cn G q.1.1 q.1.2).card ≠ 9)

lemma card_badTriples_le (w : V) : (badTriples G w).card ≤ G.degree w ^ 3 := by
  calc
    _ ≤ ((G.neighborFinset w).product (neighborPairs G w)).card := card_filter_le _ _
    _ = _ := by simp; ring

/-- The two overlapping triple tests bound the failures of agreement of independent pairs. -/
theorem card_badQuads_le (w : V) :
    (badQuads G w).card ≤ 2 * (badTriples G w).card * G.degree w := by
  let N := G.neighborFinset w
  let A := badTriples G w
  let f : (V × V × V) × V → (V × V) × (V × V) := fun ⟨(b,a,c),e⟩ => ((a,b),(c,e))
  let g : V × (V × V × V) → (V × V) × (V × V) := fun ⟨a,c,b,e⟩ => ((a,b),(c,e))
  have hsub : badQuads G w ⊆ (A ×ˢ N).image f ∪ (N ×ˢ A).image g := by
    rintro ⟨⟨a,b⟩,c,e⟩ hq
    obtain ⟨habce, hfail⟩ := mem_filter.mp hq
    obtain ⟨hab, hce⟩ := mem_product.mp habce
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨hc, he⟩ := mem_product.mp hce
    change cn G a b ≠ cn G c e ∨ (cn G a b).card ≠ 9 at hfail
    by_cases h : cn G b a ≠ cn G b c ∨ (cn G b a).card ≠ 9
    · have hA : (b,a,c) ∈ A :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hb, mem_product.mpr ⟨ha,hc⟩⟩, h⟩
      exact mem_union_left _ (mem_image.mpr ⟨((b,a,c),e), mem_product.mpr ⟨hA, he⟩, rfl⟩)
    · push Not at h
      rw [cn_comm G a b, h.1, cn_comm G b c] at hfail
      have hA : (c,b,e) ∈ A :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hc, mem_product.mpr ⟨hb,he⟩⟩, hfail⟩
      exact mem_union_right _ (mem_image.mpr ⟨(a,c,b,e), mem_product.mpr ⟨ha, hA⟩, rfl⟩)
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (A ×ˢ N).card + (N ×ˢ A).card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [A, N]; ring

/-- A nine-set of frequency at least the independent-pair agreement probability. The strict
hypothesis just says there is some successful quadruple; without it a nine-set need not exist. -/
theorem exists_favorite_of_badQuads_lt (w : V) (h : (badQuads G w).card < G.degree w ^ 4) :
    ∃ s : Finset V, s.card = 9 ∧ w ∈ s ∧
      (badPairs G w s).card * G.degree w ^ 2 ≤ (badQuads G w).card := by
  let P := neighborPairs G w
  let R := fun p : V × V => P.filter (fun q => cn G p.1 p.2 ≠ cn G q.1 q.2 ∨ (cn G p.1 p.2).card ≠ 9)
  have hsum : (badQuads G w).card = ∑ p ∈ P, (R p).card := by
    simp only [badQuads, R, P, card_filter, product_eq_sprod, sum_product]
  have ht : 0 < G.degree w := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h
  have hP : P.card = G.degree w ^ 2 := card_neighborPairs G w
  obtain ⟨p, hp, hmin⟩ := exists_min_image P (fun p => (R p).card)
    (card_pos.mp (hP ▸ pow_pos ht 2))
  have hsmall : (R p).card * G.degree w ^ 2 ≤ (badQuads G w).card := calc
    _ = ∑ _q ∈ P, (R p).card := by simp [hP, Nat.mul_comm]
    _ ≤ _ := (sum_le_sum hmin).trans_eq hsum.symm
  have hs : (cn G p.1 p.2).card = 9 := by
    by_contra hn
    have hfull : R p = P := by simp [R, hn]
    rw [hfull, hP] at hsmall
    have he : G.degree w ^ 2 * G.degree w ^ 2 = G.degree w ^ 4 := by ring
    exact (not_lt_of_ge (he ▸ hsmall)) h
  have hR : R p = badPairs G w (cn G p.1 p.2) := by
    apply filter_congr
    intro q _
    simp [hs, ne_comm]
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  refine ⟨cn G p.1 p.2, hs, mem_inter.mpr ⟨?_,?_⟩, hR ▸ hsmall⟩
  · exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ha).symm
  · exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hb).symm

/-- At a positive-agreement root, at most `2 |A_w| / t³` of all `t²` pairs miss the favorite.
There are no divisions or positivity side conditions hidden in the conclusion. -/
theorem exists_favorite (w : V) (h : 2 * (badTriples G w).card < G.degree w ^ 3) :
    ∃ s : Finset V, s.card = 9 ∧ w ∈ s ∧
      (badPairs G w s).card * G.degree w ≤ 2 * (badTriples G w).card := by
  have ht : 0 < G.degree w := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h
  have h4 : (badQuads G w).card < G.degree w ^ 4 := calc
    _ ≤ _ := card_badQuads_le G w
    _ < G.degree w ^ 3 * G.degree w := Nat.mul_lt_mul_of_pos_right h ht
    _ = _ := by ring
  obtain ⟨s, hs, hw, hpair⟩ := exists_favorite_of_badQuads_lt G w h4
  refine ⟨s, hs, hw, Nat.le_of_mul_le_mul_right ?_ ht⟩
  calc
    _ = (badPairs G w s).card * G.degree w ^ 2 := by ring
    _ ≤ _ := hpair
    _ ≤ _ := card_badQuads_le G w

/-- Literal frequency form of the integer bound in `exists_favorite`. -/
theorem exists_frequent_nineSet (w : V) (h : 2 * (badTriples G w).card < G.degree w ^ 3) :
    ∃ s : Finset V, s.card = 9 ∧ w ∈ s ∧
      1 - 2 * ((badTriples G w).card : ℝ) / (G.degree w : ℝ)^3 ≤
        ((goodPairs G w s).card : ℝ) / (G.degree w : ℝ)^2 := by
  obtain ⟨s, hs, hw, herr⟩ := exists_favorite G w h
  refine ⟨s, hs, hw, ?_⟩
  have ht : (0 : ℝ) < G.degree w := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun hz => by simp [hz] at h))
  have hb : ((badPairs G w s).card : ℝ) * G.degree w ≤ 2 * ((badTriples G w).card : ℝ) := by
    exact_mod_cast herr
  have hf : ((badPairs G w s).card : ℝ) / (G.degree w : ℝ)^2 ≤
      2 * ((badTriples G w).card : ℝ) / (G.degree w : ℝ)^3 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ = (((badPairs G w s).card : ℝ) * G.degree w) * (G.degree w : ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have htotal : ((goodPairs G w s).card : ℝ) + (badPairs G w s).card = (G.degree w : ℝ)^2 := by
    exact_mod_cast card_goodPairs_add_badPairs G w s
  have hfreq : ((goodPairs G w s).card : ℝ) / (G.degree w : ℝ)^2 +
      ((badPairs G w s).card : ℝ) / (G.degree w : ℝ)^2 = 1 := by
    rw [← add_div, htotal, div_self (pow_ne_zero _ ht.ne')]
  linarith only [hf, hfreq]

/-- The unnormalized failing mass of one root for the degree-squared root law. -/
noncomputable def rootMass (w : V) : ℝ := ((badTriples G w).card : ℝ) / max 1 (G.degree w : ℝ)

/-- Sum of the unnormalized failing masses. -/
noncomputable def failureMass : ℝ := ∑ w, rootMass G w

/-- Sum of squared degree deviations from the target `d` (not necessarily the mean). -/
noncomputable def degreeVariance (d : ℝ) : ℝ := ∑ w, ((G.degree w : ℝ) - d) ^ 2

/-- Unweighted count of failing rooted triples. -/
def rawFailures : ℕ := ∑ w, (badTriples G w).card

lemma rootMass_nonneg (w : V) : 0 ≤ rootMass G w :=
  div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (le_max_left _ _))

lemma rootMass_mul_degree (w : V) : rootMass G w * (G.degree w : ℝ) = (badTriples G w).card := by
  by_cases ht : G.degree w = 0
  · have h := card_badTriples_le G w
    simp [ht] at h
    simp [h, ht]
  · have hone : (1 : ℝ) ≤ G.degree w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
    rw [rootMass, max_eq_right hone, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ht)]

lemma rootMass_le_sq (w : V) : rootMass G w ≤ (G.degree w : ℝ) ^ 2 := by
  unfold rootMass
  apply (div_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mpr
  calc
    _ ≤ (G.degree w : ℝ) ^ 3 := by exact_mod_cast card_badTriples_le G w
    _ = (G.degree w : ℝ) ^ 2 * G.degree w := pow_succ _ 2
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)

/-- With `Z = ∑ w, (G.degree w : ℝ)^2`, this is precisely the root-weighted failure probability.
The algebraic identity also handles isolates and needs no positivity hypothesis on `Z`. -/
theorem failureMass_div_eq (Z : ℝ) : failureMass G / Z =
    ∑ w, ((G.degree w : ℝ) ^ 2 / Z) * (((badTriples G w).card : ℝ) / (G.degree w : ℝ) ^ 3) := by
  rw [failureMass, sum_div]
  apply sum_congr rfl
  intro w _
  by_cases ht : G.degree w = 0
  · have hM := rootMass_le_sq G w
    simp [ht] at hM
    simp [ht, le_antisymm hM (rootMass_nonneg G w)]
  · have ht' : (G.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
    rw [← rootMass_mul_degree G w]
    field_simp

/-- Weight removal costs at most the degree cap. No lower bound on individual degrees is needed. -/
theorem rawFailures_le_of_max (d : ℝ) (hmax : ∀ w, (G.degree w : ℝ) ≤ 2*d) :
    (rawFailures G : ℝ) ≤ (2*d) * failureMass G := by
  rw [rawFailures, Nat.cast_sum, failureMass, mul_sum]
  apply sum_le_sum
  intro w _
  rw [← rootMass_mul_degree G w, mul_comm (2*d)]
  exact mul_le_mul_of_nonneg_left (hmax w) (rootMass_nonneg G w)

/-- Conversely, below degree `d/2` the variance pays for the *entire* root mass; above it,
division by degree costs at most `2/d`. In particular the two failure assumptions give the same
little-o criterion at scales `n d³` and `n d²` under degree concentration and the cap. -/
theorem failureMass_le_of_raw (d : ℝ) (hd : 0 < d) :
    failureMass G ≤ degreeVariance G d + (2/d) * (rawFailures G : ℝ) := by
  rw [rawFailures, Nat.cast_sum, failureMass, degreeVariance, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  by_cases h : d/2 ≤ (G.degree w : ℝ)
  · have hmul : rootMass G w * d ≤ 2 * ((badTriples G w).card : ℝ) := calc
      _ ≤ rootMass G w * (2 * (G.degree w : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h]) (rootMass_nonneg G w)
      _ = 2 * (rootMass G w * (G.degree w : ℝ)) := by ring
      _ = _ := by rw [rootMass_mul_degree]
    have hm : rootMass G w ≤ (2/d) * ((badTriples G w).card : ℝ) := calc
      _ ≤ 2 * ((badTriples G w).card : ℝ) / d := (le_div_iff₀ hd).mpr hmul
      _ = _ := by ring
    exact le_add_of_nonneg_of_le (sq_nonneg _) hm
  · have hsq : (G.degree w : ℝ) ^ 2 ≤ ((G.degree w : ℝ) - d) ^ 2 := calc
      _ ≤ (d - (G.degree w : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [not_le.mp h]) 2
      _ = _ := by ring
    exact le_add_of_le_of_nonneg ((rootMass_le_sq G w).trans hsq) (by positivity)

/-- The two deterministic root tests: a strict degree window and an absolute favorite-error
budget. Testing the weighted mass directly avoids a second degree-ratio loss in Markov. -/
noncomputable def centers (d u : ℝ) : Finset V := univ.filter (fun w =>
  |(G.degree w : ℝ) - d| < u*d ∧ 2 * rootMass G w ≤ u*d^2)

lemma mem_centers {d u : ℝ} {w : V} : w ∈ centers G d u ↔
    |(G.degree w : ℝ) - d| < u*d ∧ 2 * rootMass G w ≤ u*d^2 := by simp [centers]

/-- Joint Markov bound, valid even when all vertices fail the tests. -/
theorem card_outside_centers_le (d u : ℝ) (hd : 0 < d) (hu : 0 < u) :
    ((univ \ centers G d u).card : ℝ) ≤ degreeVariance G d / (u*d)^2 + 2*failureMass G / (u*d^2) := by
  let cost := fun w : V => ((G.degree w : ℝ) - d)^2 / (u*d)^2 + 2*rootMass G w / (u*d^2)
  have h₁ : 0 < (u*d)^2 := by positivity
  have h₂ : 0 < u*d^2 := by positivity
  have hdv (w : V) : 0 ≤ ((G.degree w : ℝ) - d)^2 / (u*d)^2 := div_nonneg (sq_nonneg _) h₁.le
  have hms (w : V) : 0 ≤ 2*rootMass G w / (u*d^2) :=
    div_nonneg (mul_nonneg (by norm_num) (rootMass_nonneg G w)) h₂.le
  have hoff (w : V) (hw : w ∈ univ \ centers G d u) : (1 : ℝ) ≤ cost w := by
    have hout := (mem_sdiff.mp hw).2
    by_cases h : |(G.degree w : ℝ) - d| < u*d
    · have hfail : ¬ 2*rootMass G w ≤ u*d^2 := fun hm => hout ((mem_centers G).mpr ⟨h,hm⟩)
      exact le_add_of_nonneg_of_le (hdv w) ((le_div_iff₀ h₂).mpr (by linarith only [not_le.mp hfail]))
    · have hsq := (sq_le_sq₀ (mul_pos hu hd).le (abs_nonneg _)).mpr (le_of_not_gt h)
      rw [sq_abs] at hsq
      exact le_add_of_le_of_nonneg ((le_div_iff₀ h₁).mpr (by simpa using hsq)) (hms w)
  calc
    _ = ∑ _w ∈ univ \ centers G d u, (1 : ℝ) := by simp
    _ ≤ ∑ w ∈ univ \ centers G d u, cost w := sum_le_sum hoff
    _ ≤ ∑ w, cost w := sum_le_univ_sum_of_nonneg (fun w => add_nonneg (hdv w) (hms w))
    _ = _ := by simp only [cost, sum_add_distrib, ← sum_div, ← mul_sum, degreeVariance, failureMass]

/-- Uniform properties of the chosen centers. The pair estimate in `d²` units is the one used
by `TwinPick`; `local_le` retains the sharper individual `2 |A_w| / t³` relative estimate. -/
structure GoodCenters (d u : ℝ) (X : Finset V) (S : V → Finset V) : Prop where
  degree_lo : ∀ w ∈ X, (1-u)*d < (G.degree w : ℝ)
  degree_hi : ∀ w ∈ X, (G.degree w : ℝ) < (1+u)*d
  card_eq : ∀ w ∈ X, (S w).card = 9
  self_mem : ∀ w ∈ X, w ∈ S w
  bad_le : ∀ w ∈ X, ((badPairs G w (S w)).card : ℝ) ≤ u*d^2
  local_le : ∀ w ∈ X, (badPairs G w (S w)).card * G.degree w ≤ 2 * (badTriples G w).card

private lemma center_degrees {d u : ℝ} {w : V} (hw : w ∈ centers G d u) :
    (1-u)*d < (G.degree w : ℝ) ∧ (G.degree w : ℝ) < (1+u)*d := by
  obtain ⟨hl,hh⟩ := abs_lt.mp ((mem_centers G).mp hw).1
  constructor <;> linarith only [hl,hh]

/-- Every center passing the two tests has an actual favorite, in both the absolute and local
units. Near-mean degree and `u ≤ 1/4` ensure that its triple-failure fraction is below `1/2`. -/
theorem exists_favorite_of_mem_centers (d u : ℝ) (hd : 0 < d) (hu' : u ≤ 1/4)
    {w : V} (hw : w ∈ centers G d u) :
    ∃ s : Finset V, s.card = 9 ∧ w ∈ s ∧ ((badPairs G w s).card : ℝ) ≤ u*d^2 ∧
      (badPairs G w s).card * G.degree w ≤ 2 * (badTriples G w).card := by
  have hlow : d/2 < (G.degree w : ℝ) := calc
    _ < (1-u)*d := by
      have hhalf : (1:ℝ)/2 < 1-u := by linarith only [hu']
      linarith only [mul_lt_mul_of_pos_right hhalf hd]
    _ < _ := (center_degrees G hw).1
  have ht : 0 < (G.degree w : ℝ) := by linarith only [hd, hlow]
  have htol : u*d^2 < (G.degree w : ℝ)^2 := calc
    _ ≤ (1/4)*d^2 := mul_le_mul_of_nonneg_right hu' (sq_nonneg _)
    _ = (d/2)^2 := by ring
    _ < _ := (sq_lt_sq₀ (by positivity) ht.le).mpr hlow
  have hm := ((mem_centers G).mp hw).2
  have htr : 2 * ((badTriples G w).card : ℝ) < (G.degree w : ℝ) ^ 3 := calc
    _ = (2*rootMass G w) * G.degree w := by rw [mul_assoc, rootMass_mul_degree]
    _ < (G.degree w : ℝ)^2 * G.degree w := mul_lt_mul_of_pos_right (hm.trans_lt htol) ht
    _ = _ := by ring
  obtain ⟨s, hs, hw', herr⟩ := exists_favorite G w (by exact_mod_cast htr)
  have hmul : ((badPairs G w s).card : ℝ) * G.degree w ≤ 2 * ((badTriples G w).card : ℝ) := by
    exact_mod_cast herr
  rw [← rootMass_mul_degree G w, ← mul_assoc] at hmul
  exact ⟨s, hs, hw', ((mul_le_mul_iff_of_pos_right ht).mp hmul).trans hm, herr⟩

/-- Finite extraction with an explicit exceptional-cardinality bound. `d` is arbitrary positive;
no degree cap is needed until removing the weights or applying `TwinPick.select`. -/
theorem extract (d u : ℝ) (hd : 0 < d) (hu : 0 < u) (hu' : u ≤ 1/4) :
    ∃ (X : Finset V) (S : V → Finset V), GoodCenters G d u X S ∧
      ((univ \ X).card : ℝ) ≤ degreeVariance G d / (u*d)^2 + 2*failureMass G / (u*d^2) := by
  let X := centers G d u
  let fav (w : V) (hw : w ∈ X) := exists_favorite_of_mem_centers G d u hd hu' hw
  let S (w : V) : Finset V := if hw : w ∈ X then (fav w hw).choose else ∅
  have hS (w : V) (hw : w ∈ X) : (S w).card = 9 ∧ w ∈ S w ∧
      ((badPairs G w (S w)).card : ℝ) ≤ u*d^2 ∧
      (badPairs G w (S w)).card * G.degree w ≤ 2 * (badTriples G w).card := by
    simpa only [S, dif_pos hw] using (fav w hw).choose_spec
  exact ⟨X, S, ⟨fun _ hw => (center_degrees G hw).1, fun _ hw => (center_degrees G hw).2,
    fun w hw => (hS w hw).1, fun w hw => (hS w hw).2.1, fun w hw => (hS w hw).2.2.1,
    fun w hw => (hS w hw).2.2.2⟩, card_outside_centers_le G d u hd hu⟩

/-- The finite `o(n)` form: take `u → 0` slowly enough to dominate the normalized variance
(to the power `1/3`) and the normalized triple-failure mass (to the power `1/2`). -/
theorem extract_small (d u : ℝ) (hd : 0 < d) (hu : 0 < u) (hu' : u ≤ 1/4)
    (hv : degreeVariance G d ≤ u^3 * (Fintype.card V : ℝ) * d^2)
    (hm : failureMass G ≤ u^2 * (Fintype.card V : ℝ) * d^2) :
    ∃ (X : Finset V) (S : V → Finset V), GoodCenters G d u X S ∧
      ((univ \ X).card : ℝ) ≤ 3*u*(Fintype.card V : ℝ) := by
  obtain ⟨X, S, hX, h⟩ := extract G d u hd hu hu'
  refine ⟨X, S, hX, h.trans ?_⟩
  have h₁ : degreeVariance G d / (u*d)^2 ≤ u*(Fintype.card V : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (hv.trans_eq (by ring))
  have h₂ : 2*failureMass G / (u*d^2) ≤ 2*u*(Fintype.card V : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  linarith only [h₁,h₂]

end NonFano.Favorite
