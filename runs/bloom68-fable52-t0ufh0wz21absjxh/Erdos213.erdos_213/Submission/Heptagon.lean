import Submission.Spec

/-!
# Erdős Problem 213 — verified partial result (`4 ≤ n ≤ 7`)

This file does **not** settle the conjecture stated in `Submission/Spec.lean`
(both theorems there are still `sorry`).  It contains a machine-checked proof of the known
cases only: for every `n ≤ 7` there are `n` points of the Euclidean plane, no three on a line
and no four on a circle, with pairwise integral distances (`Erdos213.erdos_213_le_seven`).

The witness is the heptagon of Kreisel and Kurz (diameter `22270`, characteristic `2002`),
scaled by `3683` so that its vertices are `(X i, Y i · √2002)` with integers `X i`, `Y i`.
General position is checked by kernel evaluation (`decide +kernel`) of the
integer determinants `hcol` (collinearity) and `hcyc` (concyclicity).

It also records the logical shape of the open part (`Erdos213For.mono`,
`erdos_213_iff_unbounded`, `not_erdos_213_iff_bounded`): the conjecture holds iff there are
arbitrarily large configurations, and fails iff some `n ≥ 8` admits none.
-/

open EuclideanGeometry

namespace Erdos213

/-- The point `(x, y√2002)` of the Euclidean plane. -/
noncomputable def pt (x y : ℤ) : ℝ² := !₂[(x : ℝ), (y : ℝ) * Real.sqrt 2002]

@[simp] lemma pt_zero (x y : ℤ) : pt x y 0 = x := by simp [pt]
@[simp] lemma pt_one (x y : ℤ) : pt x y 1 = y * Real.sqrt 2002 := by simp [pt]

lemma dist_pt (x₁ y₁ x₂ y₂ D : ℤ) (hD : 0 ≤ D)
    (h : (x₁ - x₂) ^ 2 + 2002 * (y₁ - y₂) ^ 2 = D ^ 2) :
    dist (pt x₁ y₁) (pt x₂ y₂) = (D : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [pt_zero, pt_one, Real.dist_eq, sq_abs]
  have h2 : (Real.sqrt 2002) ^ 2 = 2002 := Real.sq_sqrt (by norm_num)
  have h' : ((x₁ : ℝ) - x₂) ^ 2 + 2002 * ((y₁ : ℝ) - y₂) ^ 2 = (D : ℝ) ^ 2 := by exact_mod_cast h
  have : ((x₁ : ℝ) - x₂) ^ 2 + ((y₁ : ℝ) * Real.sqrt 2002 - y₂ * Real.sqrt 2002) ^ 2 = (D : ℝ) ^ 2 := by
    rw [← h']; linear_combination ((y₁ : ℝ) - y₂) ^ 2 * h2
  rw [this]
  exact Real.sqrt_sq (by exact_mod_cast hD)

lemma cross_eq_zero_of_collinear {p q r : ℝ²} (h : Collinear ℝ ({p, q, r} : Set ℝ²)) :
    (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  rw [collinear_iff_of_mem (p₀ := p) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  have hq0 : q 0 = a * v 0 + p 0 := by rw [ha]; simp
  have hq1 : q 1 = a * v 1 + p 1 := by rw [ha]; simp
  have hr0 : r 0 = b * v 0 + p 0 := by rw [hb]; simp
  have hr1 : r 1 = b * v 1 + p 1 := by rw [hb]; simp
  rw [hq0, hq1, hr0, hr1]; ring

lemma det_eq_zero_of_cospherical {p₁ p₂ p₃ p₄ : ℝ²}
    (h : Cospherical ({p₁, p₂, p₃, p₄} : Set ℝ²)) :
    (p₂ 0 - p₁ 0) * ((p₃ 1 - p₁ 1) * ((p₄ 0 - p₁ 0) ^ 2 + (p₄ 1 - p₁ 1) ^ 2)
        - (p₄ 1 - p₁ 1) * ((p₃ 0 - p₁ 0) ^ 2 + (p₃ 1 - p₁ 1) ^ 2))
    - (p₂ 1 - p₁ 1) * ((p₃ 0 - p₁ 0) * ((p₄ 0 - p₁ 0) ^ 2 + (p₄ 1 - p₁ 1) ^ 2)
        - (p₄ 0 - p₁ 0) * ((p₃ 0 - p₁ 0) ^ 2 + (p₃ 1 - p₁ 1) ^ 2))
    + ((p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2) * ((p₃ 0 - p₁ 0) * (p₄ 1 - p₁ 1)
        - (p₄ 0 - p₁ 0) * (p₃ 1 - p₁ 1)) = 0 := by
  obtain ⟨c, R, hc⟩ := h
  have key : ∀ p ∈ ({p₁, p₂, p₃, p₄} : Set ℝ²), (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = R ^ 2 := by
    intro p hp
    have h1 := hc p hp
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two] at h1
    simp only [Real.dist_eq, sq_abs] at h1
    rw [← h1]
    exact (Real.sq_sqrt (by positivity)).symm
  have e1 := key p₁ (by simp)
  have e2 := key p₂ (by simp)
  have e3 := key p₃ (by simp)
  have e4 := key p₄ (by simp)
  linear_combination
    ((p₃ 0 - p₁ 0) * (p₄ 1 - p₁ 1) - (p₄ 0 - p₁ 0) * (p₃ 1 - p₁ 1)) * (e2 - e1)
    - ((p₂ 0 - p₁ 0) * (p₄ 1 - p₁ 1) - (p₄ 0 - p₁ 0) * (p₂ 1 - p₁ 1)) * (e3 - e1)
    + ((p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₃ 0 - p₁ 0) * (p₂ 1 - p₁ 1)) * (e4 - e1)

/-- x-coordinates of the Kreisel–Kurz heptagon (scaled by 3683). -/
def hX (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => 0 | 1 => 40693467 | 2 => 18920952 | 3 => 68032122
  | 4 => 17065572 | 5 => 30190218 | _ => -13354812

/-- y-coordinates (coefficients of `√2002`). -/
def hY (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => 0 | 1 => 0 | 2 => 776720 | 3 => 645160
  | 4 => 302760 | 5 => -908280 | _ => 645160

/-- distance table -/
def hDn (i j : ℕ) : ℤ :=
  match i, j with
  | 0, 1 => 40693467 | 0, 2 => 39570152 | 0, 3 => 73903078 | 0, 4 => 21788628 | 0, 5 => 50626518 | 0, 6 => 31806388
  | 1, 2 => 41010205 | 1, 3 => 39757985 | 1, 4 => 27235785 | 1, 5 => 41975151 | 1, 6 => 61274071
  | 2, 3 => 49462690 | 2, 4 => 21287740 | 2, 5 => 76230734 | 2, 6 => 32808164
  | 3, 4 => 53219350 | 3, 5 => 79140304 | 3, 6 => 81386934
  | 4, 5 => 55753254 | 4, 6 => 34060384
  | 5, 6 => 82020410
  | _, _ => 0

def hD (i j : Fin 7) : ℤ := if i.val ≤ j.val then hDn i.val j.val else hDn j.val i.val

def hcol (i j k : Fin 7) : ℤ :=
  (hX j - hX i) * (hY k - hY i) - (hY j - hY i) * (hX k - hX i)

def hcyc (i j k l : Fin 7) : ℤ :=
  (hX j - hX i) * ((hY k - hY i) * ((hX l - hX i) ^ 2 + 2002 * (hY l - hY i) ^ 2)
      - (hY l - hY i) * ((hX k - hX i) ^ 2 + 2002 * (hY k - hY i) ^ 2))
  - (hY j - hY i) * ((hX k - hX i) * ((hX l - hX i) ^ 2 + 2002 * (hY l - hY i) ^ 2)
      - (hX l - hX i) * ((hX k - hX i) ^ 2 + 2002 * (hY k - hY i) ^ 2))
  + ((hX j - hX i) ^ 2 + 2002 * (hY j - hY i) ^ 2) * ((hX k - hX i) * (hY l - hY i)
      - (hX l - hX i) * (hY k - hY i))

lemma hD_spec : ∀ i j : Fin 7,
    0 ≤ hD i j ∧ (hX i - hX j) ^ 2 + 2002 * (hY i - hY j) ^ 2 = hD i j ^ 2 := by
  decide +kernel

lemma hD_ne : ∀ i j : Fin 7, i ≠ j → hD i j ≠ 0 := by
  decide +kernel

lemma hcol_ne : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → hcol i j k ≠ 0 := by
  decide +kernel

lemma hcyc_ne : ∀ i j k l : Fin 7, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    hcyc i j k l ≠ 0 := by
  decide +kernel


/-- The `i`-th vertex of the heptagon. -/
noncomputable def hP (i : Fin 7) : ℝ² := pt (hX i) (hY i)

lemma dist_hP (i j : Fin 7) : dist (hP i) (hP j) = (hD i j : ℝ) :=
  dist_pt _ _ _ _ _ (hD_spec i j).1 (hD_spec i j).2

lemma hP_injective : Function.Injective hP := by
  intro i j hij
  by_contra hne
  have h := dist_hP i j
  rw [hij, dist_self] at h
  exact hD_ne i j hne (by exact_mod_cast h.symm)

lemma sqrt2002_ne_zero : Real.sqrt 2002 ≠ 0 := by
  rw [Ne, Real.sqrt_eq_zero (by norm_num)]; norm_num

lemma not_collinear_hP {i j k : Fin 7} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear ℝ ({hP i, hP j, hP k} : Set ℝ²) := by
  intro h
  have h0 := cross_eq_zero_of_collinear h
  simp only [hP, pt_zero, pt_one] at h0
  have h1 : ((hcol i j k : ℤ) : ℝ) * Real.sqrt 2002 = 0 := by
    simp only [hcol]; push_cast; linear_combination h0
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hcol_ne i j k hij hjk hik (by exact_mod_cast h2)
  · exact sqrt2002_ne_zero h2

lemma not_cospherical_hP {i j k l : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ¬ Cospherical ({hP i, hP j, hP k, hP l} : Set ℝ²) := by
  intro h
  have h0 := det_eq_zero_of_cospherical h
  simp only [hP, pt_zero, pt_one] at h0
  have hs : (Real.sqrt 2002) ^ 2 = 2002 := Real.sq_sqrt (by norm_num)
  have h1 : ((hcyc i j k l : ℤ) : ℝ) * Real.sqrt 2002 = 0 := by
    simp only [hcyc]; push_cast
    linear_combination h0 -
      ((((hX j : ℝ) - hX i) * (((hY k : ℝ) - hY i) * ((hY l : ℝ) - hY i) ^ 2
            - ((hY l : ℝ) - hY i) * ((hY k : ℝ) - hY i) ^ 2)
        - ((hY j : ℝ) - hY i) * (((hX k : ℝ) - hX i) * ((hY l : ℝ) - hY i) ^ 2
            - ((hX l : ℝ) - hX i) * ((hY k : ℝ) - hY i) ^ 2)
        + ((hY j : ℝ) - hY i) ^ 2 * (((hX k : ℝ) - hX i) * ((hY l : ℝ) - hY i)
            - ((hX l : ℝ) - hX i) * ((hY k : ℝ) - hY i))) * Real.sqrt 2002) * hs
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hcyc_ne i j k l hij hik hil hjk hjl hkl (by exact_mod_cast h2)
  · exact sqrt2002_ne_zero h2

/-- Every subset of the heptagon is in general position and has integral distances. -/
lemma heptagon_subset_good {S : Set ℝ²} (hS : S ⊆ Set.range hP) :
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy z hz hxy hyz hxz
    obtain ⟨i, rfl⟩ := hS hx
    obtain ⟨j, rfl⟩ := hS hy
    obtain ⟨k, rfl⟩ := hS hz
    exact not_collinear_hP (i := i) (j := j) (k := k) (fun h => hxy (congrArg hP h))
      (fun h => hyz (congrArg hP h)) (fun h => hxz (congrArg hP h))
  · rintro Q ⟨hQ, hcard⟩ hcos
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hcard
    obtain ⟨i, rfl⟩ := hS (hQ (show a ∈ ({a, b, c, d} : Set ℝ²) by simp))
    obtain ⟨j, rfl⟩ := hS (hQ (show b ∈ ({hP i, b, c, d} : Set ℝ²) by simp))
    obtain ⟨k, rfl⟩ := hS (hQ (show c ∈ ({hP i, hP j, c, d} : Set ℝ²) by simp))
    obtain ⟨l, rfl⟩ := hS (hQ (show d ∈ ({hP i, hP j, hP k, d} : Set ℝ²) by simp))
    exact not_cospherical_hP (i := i) (j := j) (k := k) (l := l)
      (fun h => hab (congrArg hP h)) (fun h => hac (congrArg hP h))
      (fun h => had (congrArg hP h)) (fun h => hbc (congrArg hP h))
      (fun h => hbd (congrArg hP h)) (fun h => hcd (congrArg hP h)) hcos
  · intro x hx y hy _
    obtain ⟨i, rfl⟩ := hS hx
    obtain ⟨j, rfl⟩ := hS hy
    exact ⟨hD i j, (dist_hP i j).symm⟩

/-- For every `n ≤ 7` there are `n` points in general position with integral distances. -/
theorem erdos213For_of_le_seven {n : ℕ} (hn : n ≤ 7) : Erdos213For n := by
  have hf : Function.Injective (fun i : Fin n => hP (Fin.castLE hn i)) :=
    hP_injective.comp (Fin.castLE_injective hn)
  refine ⟨Set.range (fun i : Fin n => hP (Fin.castLE hn i)), Set.finite_range _, ?_,
    heptagon_subset_good ?_⟩
  · rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩

/-- Partial result towards Erdős 213: the statement holds for `4 ≤ n ≤ 7`. -/
theorem erdos_213_le_seven : ∀ n : ℕ, n ≥ 4 → n ≤ 7 → Erdos213For n :=
  fun _ _ h => erdos213For_of_le_seven h

/-- The property is inherited by subsets: if an `m`-point configuration exists, so does an
`n`-point one for every `n ≤ m`. -/
theorem Erdos213For.mono {n m : ℕ} (hnm : n ≤ m) (h : Erdos213For m) : Erdos213For n := by
  obtain ⟨S, hfin, hcard, hnt, hcos, hpw⟩ := h
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_card_eq (s := S) (n := n) (hcard ▸ hnm)
  exact ⟨T, hfin.subset hTS, hT, Set.Triplewise.mono hTS hnt,
    fun Q hQ => hcos Q ⟨hQ.1.trans hTS, hQ.2⟩, hpw.mono hTS⟩

/-- The conjecture is equivalent to the existence of arbitrarily large configurations. -/
theorem erdos_213_iff_unbounded :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔ ∀ N : ℕ, ∃ n ≥ N, Erdos213For n := by
  constructor
  · intro h N
    exact ⟨max N 4, le_max_left _ _, h _ (le_max_right _ _)⟩
  · intro h n _
    obtain ⟨m, hm, hm'⟩ := h n
    exact hm'.mono hm

/-- The negation of the conjecture is equivalent to a uniform bound: some `n ≥ 8` admits no
configuration (equivalently, no configuration has `n` or more points). -/
theorem not_erdos_213_iff_bounded :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔ ∃ n : ℕ, n ≥ 8 ∧ ∀ m ≥ n, ¬ Erdos213For m := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := not_forall.mp h
    obtain ⟨_, hn⟩ := Classical.not_imp.mp hn
    have hn8 : 8 ≤ n := by
      by_contra hlt
      exact hn (erdos213For_of_le_seven (by omega))
    exact ⟨n, hn8, fun m hm hm' => hn (hm'.mono hm)⟩
  · rintro ⟨n, hn8, hn⟩ h
    exact hn n le_rfl (h n (by omega))

end Erdos213
