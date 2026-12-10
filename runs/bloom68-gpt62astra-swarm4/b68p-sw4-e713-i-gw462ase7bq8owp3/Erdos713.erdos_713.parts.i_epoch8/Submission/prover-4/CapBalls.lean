import Submission.CapStats

/-! # Exact balls before cloud packing

The radius in the ball predicate is absolute. For a normalized radius `ρ`,
we test the radii `ρ * diam t n` and `2 * ρ * diam t n`. A failure at a
normal-degree center forces a whole square of ordered neighbor pairs to pay a
charge. Off-diagonal pairs of nonexact codegree pay from `wd`, and exact
pairs pay from `distMass`. The equal-root pairs are counted separately.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Cap713.Balls

open Cap713.Stats

variable {n t : ℕ}

-- This is definitionally the same absolute-radius ball as `Cap713.Round.ball`.
private def ball (G : Graph n) (r : ℝ) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun y ↦ (symmCount G x y : ℝ) ≤ r

private lemma Dpos (hn : 0 < n) (ht : 0 < t) : 0 < diam t n :=
  Real.sqrt_pos.mpr (by positivity)

private lemma radius_bounds (ht : 0 < t) {ρ : ℝ} (hr : 0 < ρ)
    (hcap : ρ ≤ 1 / (100 * (t : ℝ))) : ρ ≤ 1 ∧ ((t : ℝ) + 1) * (2 * ρ) ≤ 1 / 4 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h := (le_div_iff₀ (by positivity : 0 < 100 * (t : ℝ))).mp hcap
  have h' := mul_le_mul_of_nonneg_left ht' hr.le
  constructor <;> nlinarith

private lemma nbr_swap (G : Graph n) (p x : Fin n) :
    p ∈ G.neighborFinset x ↔ x ∈ G.neighborFinset p := by
  simpa only [mem_neighborFinset] using G.adj_comm x p

-- Nonexact pairs off the diagonal. The `code` convention zeroes the diagonal,
-- but the literal pool used in the wedge exchange need not be empty there.
private def off (t : ℕ) (G : Graph n) (p q : Fin n) : ℝ :=
  if p ≠ q ∧ code G p q ≠ t then 1 else 0

private def cost (t : ℕ) (G : Graph n) (p q x : Fin n) : ℝ :=
  if reg t G p q then (∑ m ∈ pool G p q, min 1 (Stats.dist t G x m)) / code G p q else 0

private lemma cost_nonneg (t : ℕ) (G : Graph n) (p q x : Fin n) :
    0 ≤ cost t G p q x := by unfold cost Stats.dist Stats.diam; positivity

private lemma off_nonneg (t : ℕ) (G : Graph n) (p q : Fin n) :
    0 ≤ off t G p q := by unfold off; positivity

private def charge (t : ℕ) (G : Graph n) (ρ : ℝ) (p q x : Fin n) : ℝ :=
  (if p = q then 1 else 0) + off t G p q + ((t : ℝ) / ρ) * cost t G p q x

private lemma charge_nonneg (t : ℕ) (G : Graph n) {ρ : ℝ} (hr : 0 < ρ) (p q x : Fin n) :
    0 ≤ charge t G ρ p q x := by
  have := off_nonneg t G p q
  have := cost_nonneg t G p q x
  unfold charge; positivity

private lemma charge_of_nonexact (t : ℕ) (G : Graph n) {ρ : ℝ} (hr : 0 < ρ) {p q : Fin n}
    (h : code G p q ≠ t) (x : Fin n) : 1 ≤ charge t G ρ p q x := by
  have hcost := mul_nonneg (show 0 ≤ (t : ℝ) / ρ by positivity) (cost_nonneg t G p q x)
  by_cases he : p = q
  · subst q; simpa [charge, off] using hcost
  · simpa [charge, off, h, he] using hcost

-- If the small ball is too small, every exact-codegree pair has at least one
-- of its t pool members outside it. That member pays at least ρ before the
-- division by the codegree.
private lemma charge_of_small (hn : 0 < n) (ht : 0 < t) (G : Graph n) {ρ : ℝ}
    (hr : 0 < ρ) (hr1 : ρ ≤ 1) {x : Fin n} (hsmall : (ball G (ρ * diam t n) x).card < t)
    (p q : Fin n) : 1 ≤ charge t G ρ p q x := by
  by_cases hc : code G p q = t
  · have hpq : p ≠ q := by rintro rfl; simp [code] at hc; omega
    have hcard : (pool G p q).card = t := by simpa [code, hpq] using hc
    have hns : ¬pool G p q ⊆ ball G (ρ * diam t n) x := fun h ↦ by
      have := card_le_card h; omega
    obtain ⟨m, hm, hfar⟩ := not_subset.mp hns
    have hfar' : ρ * diam t n < (symmCount G x m : ℝ) := by simpa [ball] using hfar
    have hsum : ρ ≤ ∑ m ∈ pool G p q, min 1 (Stats.dist t G x m) :=
      (le_min hr1 ((le_div_iff₀ (Dpos hn ht)).2 hfar'.le)).trans
        (single_le_sum (f := fun m ↦ min 1 (Stats.dist t G x m))
          (fun m _ ↦ by unfold Stats.dist Stats.diam; positivity) hm)
    have hreg : reg t G p q := Or.inl hc
    simp only [charge, hpq, if_false, off, hc, ne_eq, not_true_eq_false, and_false,
      zero_add, cost, hreg, if_true]
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    calc
      1 = ((t : ℝ) / ρ) * (ρ / t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum ht'.le) (by positivity)
  · exact charge_of_nonexact t G hr hc x

-- All neighbors in K see all t+1 witnesses in the large ball simultaneously.
private lemma big_ball_neighbors (hn : 0 < n) (ht : 0 < t) (G : Graph n) {ρ : ℝ}
    (hr : 0 < ρ) (hcap : ρ ≤ 1 / (100 * (t : ℝ))) {x : Fin n}
    (hlo : 3 * diam t n / 4 ≤ (G.degree x : ℝ))
    (hbig : t < (ball G (2 * ρ * diam t n) x).card) :
    ∃ K ⊆ G.neighborFinset x, diam t n / 2 ≤ (K.card : ℝ) ∧
      ∀ p ∈ K, ∀ q ∈ K, code G p q ≠ t := by
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (show t+1 ≤ _ from hbig)
  let U := T.biUnion fun m ↦ G.neighborFinset x \ G.neighborFinset m
  have hU : (U.card : ℝ) ≤ diam t n / 4 := by
    calc
      (U.card : ℝ) ≤ ∑ m ∈ T, ((G.neighborFinset x \ G.neighborFinset m).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := T) (t := fun m ↦ G.neighborFinset x \ G.neighborFinset m))
      _ ≤ ∑ _m ∈ T, 2 * ρ * diam t n := by
        refine sum_le_sum fun m hm ↦ ?_
        have hh : (symmCount G x m : ℝ) ≤ 2 * ρ * diam t n := by simpa [ball] using hT hm
        exact le_trans (by exact_mod_cast (Nat.le_add_right _ _) :
          ((G.neighborFinset x \ G.neighborFinset m).card : ℝ) ≤ symmCount G x m) hh
      _ = (((t : ℝ) + 1) * (2 * ρ)) * diam t n := by simp [hcard]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (radius_bounds ht hr hcap).2 (Dpos hn ht).le).trans_eq
        (by ring)
  let K := G.neighborFinset x \ U
  have hK : (G.degree x : ℝ) ≤ (K.card : ℝ) + U.card := by
    rw [← card_neighborFinset_eq_degree]; exact_mod_cast (card_le_card_sdiff_add_card (t := U))
  have hseen {p : Fin n} (hp : p ∈ K) {m : Fin n} (hm : m ∈ T) : m ∈ G.neighborFinset p := by
    apply (nbr_swap G p m).mp
    by_contra h
    exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨m, hm, mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1, h⟩⟩)
  refine ⟨K, sdiff_subset, by linarith, ?_⟩
  intro p hp q hq
  by_cases he : p = q
  · simp [code, he, ht.ne]
  · have hs : T ⊆ pool G p q := fun m hm ↦ mem_inter.mpr ⟨hseen hp hm, hseen hq hm⟩
    have hh := card_le_card hs
    simp only [code, if_neg he]; omega

private def pairSum (s : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :=
  ∑ p ∈ s, ∑ q ∈ s, f p q

private lemma pairSum_nonneg (s : Finset (Fin n)) {f : Fin n → Fin n → ℝ}
    (hf : ∀ p q, 0 ≤ f p q) : 0 ≤ pairSum s f :=
  sum_nonneg fun p _ ↦ sum_nonneg fun q _ ↦ hf p q

private lemma pairSum_mono_set {K S : Finset (Fin n)} {f : Fin n → Fin n → ℝ}
    (hK : K ⊆ S) (hf : ∀ p q, 0 ≤ f p q) : pairSum K f ≤ pairSum S f := by
  apply le_trans (sum_le_sum fun p _ ↦ sum_le_sum_of_subset_of_nonneg hK (fun q _ _ ↦ hf p q))
  exact sum_le_sum_of_subset_of_nonneg hK (fun p _ _ ↦ sum_nonneg fun q _ ↦ hf p q)

private lemma sum_charge (t : ℕ) (G : Graph n) (ρ : ℝ) (x : Fin n) :
    pairSum (G.neighborFinset x) (fun p q ↦ charge t G ρ p q x) =
      G.degree x + pairSum (G.neighborFinset x) (off t G) +
        ((t : ℝ) / ρ) * pairSum (G.neighborFinset x) (fun p q ↦ cost t G p q x) := by
  have hdiag : (∑ p ∈ G.neighborFinset x, ∑ q ∈ G.neighborFinset x,
      (if p = q then 1 else 0 : ℝ)) = G.degree x := by
    calc
      _ = ∑ _p ∈ G.neighborFinset x, (1 : ℝ) := by
        refine sum_congr rfl fun p hp ↦ ?_; rw [sum_ite_eq, if_pos hp]
      _ = _ := by simp
  simp only [pairSum, charge, sum_add_distrib, ← mul_sum, hdiag]

private def goodSet (t : ℕ) (G : Graph n) (ρ : ℝ) := univ.filter fun x ↦
  t ≤ (ball G (ρ * diam t n) x).card ∧ (ball G (2 * ρ * diam t n) x).card ≤ t

-- In either failure mode at least (D/2)² ordered pairs pay a unit charge.
private lemma normal_failure (hn : 0 < n) (ht : 0 < t) (G : Graph n) {ρ : ℝ}
    (hr : 0 < ρ) (hcap : ρ ≤ 1 / (100 * (t : ℝ))) {x : Fin n}
    (hlo : 3 * diam t n / 4 ≤ (G.degree x : ℝ)) (hx : x ∉ goodSet t G ρ) :
    (diam t n)^2 ≤ 4 * pairSum (G.neighborFinset x) (fun p q ↦ charge t G ρ p q x) := by
  have hK : ∃ K ⊆ G.neighborFinset x, diam t n / 2 ≤ (K.card : ℝ) ∧
      ∀ p ∈ K, ∀ q ∈ K, 1 ≤ charge t G ρ p q x := by
    by_cases hsmall : t ≤ (ball G (ρ * diam t n) x).card
    · have hbig : t < (ball G (2 * ρ * diam t n) x).card := by simpa [goodSet, hsmall] using hx
      obtain ⟨K, hK, hsize, hpair⟩ := big_ball_neighbors hn ht G hr hcap hlo hbig
      exact ⟨K, hK, hsize, fun p hp q hq ↦ charge_of_nonexact t G hr (hpair p hp q hq) x⟩
    · refine ⟨G.neighborFinset x, Subset.rfl, ?_, fun p _ q _ ↦
        charge_of_small hn ht G hr (radius_bounds ht hr hcap).1 (lt_of_not_ge hsmall) p q⟩
      rw [card_neighborFinset_eq_degree]; linarith [Dpos hn ht]
  obtain ⟨K, hKsub, hKsize, hunit⟩ := hK
  have hsq := pow_le_pow_left₀ (div_nonneg (Dpos hn ht).le (by norm_num)) hKsize 2
  calc
    (diam t n)^2 ≤ 4 * (K.card : ℝ)^2 := by linarith
    _ = 4 * pairSum K (fun _ _ ↦ 1) := by simp [pairSum, sq]
    _ ≤ 4 * pairSum K (fun p q ↦ charge t G ρ p q x) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun p hp ↦ sum_le_sum (hunit p hp)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pairSum_mono_set hKsub (fun p q ↦ charge_nonneg t G hr p q x))
      (by norm_num)

-- Pointwise estimate prior to division by D². Excluding degree outliers costs
-- their squared degree error, not their total wedge mass.
private lemma local_bound (hn : 0 < n) (ht : 0 < t) (G : Graph n) {ρ : ℝ}
    (hr : 0 < ρ) (hcap : ρ ≤ 1 / (100 * (t : ℝ))) (x : Fin n) :
    (if x ∉ goodSet t G ρ then 1 else 0 : ℝ) * (diam t n)^2 ≤
      16 * ((G.degree x : ℝ) - diam t n)^2 + 5 * diam t n +
      4 * pairSum (G.neighborFinset x) (off t G) +
      4 * ((t : ℝ) / ρ) * pairSum (G.neighborFinset x) (fun p q ↦ cost t G p q x) := by
  have hD := Dpos hn ht
  have hB := pairSum_nonneg (G.neighborFinset x) (off_nonneg t G)
  have hC := pairSum_nonneg (G.neighborFinset x) (fun p q ↦ cost_nonneg t G p q x)
  by_cases hx : x ∉ goodSet t G ρ
  · simp only [if_pos hx, one_mul]
    by_cases hd : |(G.degree x : ℝ) - diam t n| ≤ diam t n / 4
    · have hlu := abs_le.mp hd
      have h := normal_failure hn ht G hr hcap (by linarith [hlu.1]) hx
      rw [sum_charge] at h
      linarith [sq_nonneg ((G.degree x : ℝ) - diam t n), hlu.2]
    · have h := pow_le_pow_left₀ (by positivity : 0 ≤ diam t n / 4) (le_of_not_ge hd) 2
      rw [sq_abs] at h
      calc
        (diam t n)^2 ≤ 16 * ((G.degree x : ℝ) - diam t n)^2 := by linarith
        _ ≤ _ := by linarith only [hD, hB,
          mul_nonneg (show 0 ≤ 4 * ((t : ℝ) / ρ) by positivity) hC]
  · simp only [if_neg hx, zero_mul]; positivity

private lemma sum_mem_all (s : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by rw [sum_ite_mem, univ_inter]

private lemma by_roots (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ x, pairSum (G.neighborFinset x) (fun p q ↦ f p q x)) =
      ∑ p, ∑ q, ∑ x ∈ pool G p q, f p q x := by
  have hm (p q x : Fin n) : x ∈ pool G p q ↔ p ∈ G.neighborFinset x ∧ q ∈ G.neighborFinset x := by
    rw [pool, mem_inter, nbr_swap G x p, nbr_swap G x q]
  symm
  calc
    _ = ∑ p, ∑ q, ∑ x, if x ∈ pool G p q then f p q x else 0 := by simp only [sum_mem_all]
    _ = ∑ p, ∑ x, ∑ q, if x ∈ pool G p q then f p q x else 0 :=
      sum_congr rfl (fun _ _ ↦ sum_comm)
    _ = ∑ x, ∑ p, ∑ q, if x ∈ pool G p q then f p q x else 0 := sum_comm
    _ = _ := by simp_rw [hm, ite_and, ← ite_sum_zero, sum_mem_all]; rfl

private lemma sum_off (hn : 0 < n) (t : ℕ) (G : Graph n) :
    (∑ x, pairSum (G.neighborFinset x) (off t G)) = (n : ℝ)^2 * wd G (· ≠ t) := by
  rw [by_roots G (fun p q _ ↦ off t G p q), wd, avg2, mul_div_cancel₀ _ (by positivity)]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  by_cases he : p = q
  · subst q; simp [off, code]
  · have heq : (pool G p q).card = code G p q := by simp [code, he]
    by_cases h : code G p q = t <;> simp [off, he, h, heq]

private lemma sum_cost (hn : 0 < n) (ht : 0 < t) (G : Graph n) :
    (∑ x, pairSum (G.neighborFinset x) (fun p q ↦ cost t G p q x)) =
      ((t : ℝ) * (n : ℝ)^2) * distMass t G := by
  rw [by_roots G (cost t G), distMass, wedge, avg2, mul_assoc, mul_div_cancel₀ _ (by positivity), mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases h : reg t G p q
  · simp only [cost, if_pos h, mul_div_cancel₀ _ (by positivity : (t : ℝ) ≠ 0)]
  · simp [cost, h]

private lemma goodSet_bound (hn : 0 < n) (ht : 0 < t) (G : Graph n) {ρ : ℝ}
    (hρ : 0 < ρ) (hcap : ρ ≤ 1 / (100 * (t : ℝ))) :
    ((n : ℝ) - (goodSet t G ρ).card) / n ≤ 16 * varDeg t G / t + 5 / diam t n +
      4 * wd G (· ≠ t) / t + 4 * (t : ℝ) * (distMass t G / ρ) := by
  let S := goodSet t G ρ
  change ((n : ℝ) - S.card) / n ≤ _
  have hmiss : (∑ x, (if x ∉ S then 1 else 0 : ℝ)) = (n : ℝ) - S.card := by
    rw [sum_boole]
    have he : univ.filter (fun x ↦ x ∉ S) = Sᶜ := by ext; simp
    rw [he, card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ S)]
  have hV : (∑ x, ((G.degree x : ℝ) - diam t n)^2) = (n : ℝ)^2 * varDeg t G := by
    rw [varDeg, mul_div_cancel₀ _ (by positivity)]
  have H := sum_le_sum (s := univ) fun x _ ↦ local_bound hn ht G hρ hcap x
  change (∑ x, (if x ∉ S then 1 else 0 : ℝ) * (diam t n)^2) ≤ _ at H
  simp only [← sum_mul, hmiss, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    card_fin, sum_off hn t G, sum_cost hn ht G, hV] at H
  have hD := Dpos hn ht
  have hDsq : (diam t n)^2 = (t : ℝ) * n := Real.sq_sqrt (by positivity)
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).2
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hD)).mp
  refine H.trans_eq ?_
  conv_rhs => rw [mul_assoc, add_mul, add_mul, add_mul]
  rw [show 5 / diam t n * ((n : ℝ) * (diam t n)^2) = 5 * n * diam t n by field_simp, hDsq]
  field_simp

/-- Finite exact-ball step. The small and large ball inequalities are for the
literal adjacency-row symmetric difference. The result is uniform over
all finite graphs, without assumptions on `edgeRatio` or other statistics.
The `5 / diam t n` term includes the equal-root wedges. -/
theorem exists_exact_balls (hn : 0 < n) (ht : 0 < t) (G : Graph n) {ρ : ℝ}
    (hρ : 0 < ρ) (hcap : ρ ≤ 1 / (100 * (t : ℝ))) :
    ∃ S : Finset (Fin n),
      (∀ x ∈ S, t ≤ (univ.filter (fun y ↦ (symmCount G x y : ℝ) ≤ ρ * diam t n)).card) ∧
      (∀ x ∈ S, (univ.filter (fun y ↦ (symmCount G x y : ℝ) ≤ 2 * ρ * diam t n)).card ≤ t) ∧
      ((n : ℝ) - S.card) / n ≤ 16 * varDeg t G / t + 5 / diam t n +
        4 * wd G (· ≠ t) / t + 4 * (t : ℝ) * (distMass t G / ρ) := by
  exact ⟨goodSet t G ρ, fun _ hx ↦ (mem_filter.mp hx).2.1,
    fun _ hx ↦ (mem_filter.mp hx).2.2, goodSet_bound hn ht G hρ hcap⟩

open Filter Topology

/-- Vanishing-radius version for a graph family. The ball bounds hold at every
index; only the density conclusion uses a limit. We choose the normalized
radius `sqrt (distMass t (G i)) + 1 / ((N i : ℝ) + 1)`, so no subsequence or
diagonal extraction is necessary. -/
theorem exists_exact_balls_tendsto {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    (ht : 0 < t) (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop)
    (hvar : Tendsto (fun i ↦ varDeg t (G i)) F (𝓝 0))
    (hwd : Tendsto (fun i ↦ wd (G i) (· ≠ t)) F (𝓝 0))
    (hdist : Tendsto (fun i ↦ distMass t (G i)) F (𝓝 0)) :
    ∃ (ρ : ι → ℝ) (S : (i : ι) → Finset (Fin (N i))),
      (∀ i, 0 < ρ i) ∧ Tendsto ρ F (𝓝 0) ∧
      Tendsto (fun i ↦ ((S i).card : ℝ) / N i) F (𝓝 1) ∧
      (∀ i x, x ∈ S i → t ≤ (univ.filter (fun y ↦
        (symmCount (G i) x y : ℝ) ≤ ρ i * diam t (N i))).card) ∧
      (∀ i x, x ∈ S i → (univ.filter (fun y ↦
        (symmCount (G i) x y : ℝ) ≤ 2 * ρ i * diam t (N i))).card ≤ t) := by
  let M i := distMass t (G i)
  let ρ i := Real.sqrt (M i) + 1 / ((N i : ℝ) + 1)
  let S i := goodSet t (G i) (ρ i)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hM (i) : 0 ≤ M i := by unfold M distMass wedge avg2 Stats.dist Stats.diam; positivity
  have hpos (i) : 0 < ρ i := by dsimp [ρ]; positivity
  have hnR : Tendsto (fun i ↦ (N i : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  have hD : Tendsto (fun i ↦ diam t (N i)) F atTop :=
    Real.tendsto_sqrt_atTop.comp (hnR.const_mul_atTop ht')
  have hsqrt : Tendsto (fun i ↦ Real.sqrt (M i)) F (𝓝 0) := by simpa using hdist.sqrt
  have hr : Tendsto ρ F (𝓝 0) := by
    simpa only [add_zero] using hsqrt.add ((tendsto_atTop_add_const_right F 1 hnR).const_div_atTop 1)
  have hquot : Tendsto (fun i ↦ M i / ρ i) F (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun i ↦ div_nonneg (hM i) (hpos i).le) _ hsqrt
    refine .of_forall fun i ↦ (div_le_iff₀ (hpos i)).2 ?_
    calc
      M i = Real.sqrt (M i) * Real.sqrt (M i) := (Real.mul_self_sqrt (hM i)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
  have hnpos := hn.eventually_gt_atTop 0
  have hfrac : Tendsto (fun i ↦ ((N i : ℝ) - (S i).card) / N i) F (𝓝 0) := by
    refine squeeze_zero' (g := fun i ↦
      16 * varDeg t (G i) / t + 5 / diam t (N i) + 4 * wd (G i) (· ≠ t) / t + 4*(t : ℝ)*(M i/ρ i))
      (.of_forall fun i ↦ ?_) ?_ ?_
    · apply div_nonneg _ (Nat.cast_nonneg _)
      exact sub_nonneg.mpr (by exact_mod_cast (by simpa using card_le_univ (S i) : (S i).card ≤ N i))
    · filter_upwards [hnpos, hr.eventually_le_const (by positivity : 0 < 1 / (100 * (t : ℝ)))] with i hi hc
      exact goodSet_bound hi ht (G i) (hpos i) hc
    · simpa only [mul_zero, zero_div, add_zero] using
        ((((hvar.const_mul 16).div_const (t : ℝ)).add (hD.const_div_atTop 5)).add
          ((hwd.const_mul 4).div_const (t : ℝ))).add (hquot.const_mul (4*(t : ℝ)))
  refine ⟨ρ, S, hpos, hr, ?_, fun _ _ hx ↦ (mem_filter.mp hx).2.1,
    fun _ _ hx ↦ (mem_filter.mp hx).2.2⟩
  have h := hfrac.const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hnpos] with i hi
  rw [sub_div, div_self (by positivity : (N i : ℝ) ≠ 0), sub_sub_cancel]

end Cap713.Balls
