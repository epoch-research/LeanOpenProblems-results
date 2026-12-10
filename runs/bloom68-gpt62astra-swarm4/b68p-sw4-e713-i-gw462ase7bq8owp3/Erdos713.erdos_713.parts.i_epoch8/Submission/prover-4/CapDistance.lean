import Submission.CapStats

/-! # Distance in a regular common-neighbor pool

The measure `wedge` assigns weight `1/(t*n²)` to each regular ordered wedge.
`pairWedge` also samples a second center uniformly from the same pool. All
identities and estimates below are finite; in particular we keep the open-wedge
error explicit. -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Cap713.Stats

variable {n t : ℕ}

private lemma neighbor_mem_swap (G : Graph n) (x y : Fin n) :
    x ∈ G.neighborFinset y ↔ y ∈ G.neighborFinset x := by
  simpa only [mem_neighborFinset] using G.adj_comm y x

private lemma pool_mem_at_center (G : Graph n) (p q l : Fin n) :
    l ∈ pool G p q ↔ p ∈ G.neighborFinset l ∧ q ∈ G.neighborFinset l := by
  rw [pool, mem_inter, neighbor_mem_swap G l p, neighbor_mem_swap G l q]

private lemma degree_pos_at_center (G : Graph n) {p q l : Fin n} (hl : l ∈ pool G p q) :
    0 < (G.degree l : ℝ) := by
  have hp := ((pool_mem_at_center G p q l).mp hl).1
  exact_mod_cast (show 0 < (G.neighborFinset l).card from card_pos.mpr ⟨p, hp⟩)

lemma pool_card_eq_code_of_reg (ht : 0 < t) (G : Graph n) {p q : Fin n}
    (h : reg t G p q) : (pool G p q).card = code G p q := by
  by_cases he : p = q
  · have hc : code G p q = 0 := by simp [code, he]
    rcases h with h | h <;> omega
  · simp [code, he]

private lemma reg_code_ge (G : Graph n) {p q : Fin n} (h : reg t G p q) :
    t ≤ code G p q := by rcases h with h | h <;> omega

private lemma sum_mem_all {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by rw [sum_ite_mem, univ_inter]

/-- Double-count all wedges, including equal roots, either by roots or by center. -/
lemma wedge_center_sum (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ p, ∑ q, ∑ l ∈ pool G p q, f p q l) =
      ∑ l, ∑ p ∈ G.neighborFinset l, ∑ q ∈ G.neighborFinset l, f p q l := by
  calc
    _ = ∑ p, ∑ q, ∑ l, if l ∈ pool G p q then f p q l else 0 := by simp only [sum_mem_all]
    _ = ∑ p, ∑ l, ∑ q, if l ∈ pool G p q then f p q l else 0 :=
      sum_congr rfl (fun _ _ ↦ sum_comm)
    _ = ∑ l, ∑ p, ∑ q, if l ∈ pool G p q then f p q l else 0 := sum_comm
    _ = _ := by simp_rw [pool_mem_at_center, ite_and, ← ite_sum_zero, sum_mem_all]

/-- Root-first formula with a single normalization outside all sums. -/
lemma wedge_eq_root_sum (t : ℕ) (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) :
    wedge t G f = (∑ p, ∑ q, ∑ l ∈ pool G p q, if reg t G p q then f p q l else 0) /
      ((t : ℝ) * (n : ℝ)^2) := by
  unfold wedge avg2
  rw [← div_div]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_div]
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases h : reg t G p q <;> simp [h]

/-- Center-first regular wedge formula. -/
lemma wedge_eq_center_sum (t : ℕ) (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) :
    wedge t G f = (∑ l, ∑ p ∈ G.neighborFinset l, ∑ q ∈ G.neighborFinset l,
      if reg t G p q then f p q l else 0) / ((t : ℝ) * (n : ℝ)^2) := by
  rw [wedge_eq_root_sum, wedge_center_sum]

lemma wedge_mono_on {G : Graph n} {f g : Fin n → Fin n → Fin n → ℝ}
    (h : ∀ p q, reg t G p q → ∀ l ∈ pool G p q, f p q l ≤ g p q l) :
    wedge t G f ≤ wedge t G g := by
  rw [wedge_eq_root_sum, wedge_eq_root_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ sum_le_sum fun l hl ↦ ?_
  by_cases hr : reg t G p q <;> simp [hr, h, hl]

lemma wedge_congr_on {G : Graph n} {f g : Fin n → Fin n → Fin n → ℝ}
    (h : ∀ p q, reg t G p q → ∀ l ∈ pool G p q, f p q l = g p q l) :
    wedge t G f = wedge t G g :=
  le_antisymm (wedge_mono_on fun p q hr l hl ↦ (h p q hr l hl).le)
    (wedge_mono_on fun p q hr l hl ↦ (h p q hr l hl).ge)

lemma wedge_add (t : ℕ) (G : Graph n) (f g : Fin n → Fin n → Fin n → ℝ) :
    (wedge t G fun p q l ↦ f p q l + g p q l) = wedge t G f + wedge t G g := by
  simp only [wedge_eq_root_sum, ite_add_zero, sum_add_distrib, add_div]

lemma wedge_mul_left (t : ℕ) (G : Graph n) (k : ℝ) (f : Fin n → Fin n → Fin n → ℝ) :
    (wedge t G fun p q l ↦ k * f p q l) = k * wedge t G f := by
  simp only [wedge_eq_root_sum, mul_div_assoc', mul_sum, mul_ite, mul_zero]

lemma wedge_div (t : ℕ) (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) (k : ℝ) :
    (wedge t G fun p q l ↦ f p q l / k) = wedge t G f / k := by
  simp_rw [div_eq_inv_mul, wedge_mul_left]

lemma wedge_swap_roots (t : ℕ) (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) :
    (wedge t G fun p q l ↦ f q p l) = wedge t G f := by
  rw [wedge_eq_center_sum, wedge_eq_center_sum]
  congr 1
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  have hc : code G q p = code G p q := by
    by_cases h : p = q <;> simp [code, pool, h, Ne.symm, inter_comm]
  by_cases h : reg t G p q
  · have h' : reg t G q p := by simpa [reg, hc] using h
    simp [h, h']
  · have h' : ¬reg t G q p := by simpa [reg, hc] using h
    simp [h, h']

/-- Sample both ordered centers: the first by `wedge`, the second uniformly
in the pool of the same roots. -/
def pairWedge (t : ℕ) (G : Graph n) (f : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  wedge t G fun p q l ↦ (∑ m ∈ pool G p q, f p q l m) / code G p q

/-- The two sampled centers are exchangeable even before normalizing the total mass. -/
lemma pairWedge_swap (t : ℕ) (G : Graph n) (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (pairWedge t G fun p q l m ↦ f p q m l) = pairWedge t G f := by
  unfold pairWedge wedge avg2
  congr 1
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  by_cases h : reg t G p q
  · simp only [h, if_true, ← sum_div]
    rw [sum_comm]
  · simp [h]

lemma pairWedge_fst (ht : 0 < t) (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) :
    (pairWedge t G fun p q l _ ↦ f p q l) = wedge t G f := by
  apply wedge_congr_on
  intro p q h l _
  have hc : (code G p q : ℝ) ≠ 0 := by exact_mod_cast (ht.trans_le (reg_code_ge G h)).ne'
  simp [sum_const, nsmul_eq_mul, pool_card_eq_code_of_reg ht G h, hc]

lemma pairWedge_mono_on {G : Graph n} {f g : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : ∀ p q, reg t G p q → ∀ l ∈ pool G p q, ∀ m ∈ pool G p q,
      f p q l m ≤ g p q l m) : pairWedge t G f ≤ pairWedge t G g := by
  apply wedge_mono_on
  intro p q hr l hl
  exact div_le_div_of_nonneg_right (sum_le_sum (h p q hr l hl)) (Nat.cast_nonneg _)

lemma pairWedge_add (t : ℕ) (G : Graph n) (f g : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (pairWedge t G fun p q l m ↦ f p q l m + g p q l m) =
      pairWedge t G f + pairWedge t G g := by
  simp only [pairWedge, sum_add_distrib, add_div, wedge_add]

lemma pairWedge_mul_left (t : ℕ) (G : Graph n) (k : ℝ) (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (pairWedge t G fun p q l m ↦ k * f p q l m) = k * pairWedge t G f := by
  simp only [pairWedge, ← mul_sum, mul_div_assoc, wedge_mul_left]

/-- Uniform mean over the neighbors of a center (zero at an isolated center). -/
def nbrMean (G : Graph n) (l : Fin n) (f : Fin n → ℝ) : ℝ :=
  (∑ r ∈ G.neighborFinset l, f r) / G.degree l

private lemma nbrMean_mono {G : Graph n} {l : Fin n} {f g : Fin n → ℝ}
    (h : ∀ r ∈ G.neighborFinset l, f r ≤ g r) : nbrMean G l f ≤ nbrMean G l g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

private lemma nbrMean_add (G : Graph n) (l : Fin n) (f g : Fin n → ℝ) :
    (nbrMean G l fun r ↦ f r + g r) = nbrMean G l f + nbrMean G l g := by
  simp [nbrMean, sum_add_distrib, add_div]

private lemma nbrMean_div (G : Graph n) (l : Fin n) (f : Fin n → ℝ) (k : ℝ) :
    (nbrMean G l fun r ↦ f r / k) = nbrMean G l f / k := by
  simp only [nbrMean, ← sum_div, div_div, mul_comm k]

private lemma nbrMean_const (G : Graph n) {l : Fin n} (hd : 0 < (G.degree l : ℝ)) (k : ℝ) :
    (nbrMean G l fun _ ↦ k) = k := by
  simp [nbrMean, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, hd.ne']

/-- The directional discrepancy uses the degree at the *first* site. -/
def dirFrac (G : Graph n) (l m : Fin n) : ℝ :=
  (((G.neighborFinset l) \ (G.neighborFinset m)).card : ℝ) / G.degree l

private lemma dirFrac_nonneg (G : Graph n) (l m : Fin n) : 0 ≤ dirFrac G l m := by
  unfold dirFrac; positivity

private def missing (G : Graph n) (p q r : Fin n) : ℝ :=
  (((pool G p q) \ (G.neighborFinset r)).card : ℝ) / code G p q

private lemma sdiff_card_indicator (s : Finset (Fin n)) (G : Graph n) (x : Fin n) :
    ((s \ G.neighborFinset x).card : ℝ) = ∑ y ∈ s, if y ∉ G.neighborFinset x then 1 else 0 := by
  rw [sum_boole, sdiff_eq_filter]

/-- Inspect a uniform neighbor `r` first, rather than the second center `m`. -/
private lemma poolMean_dirFrac (G : Graph n) (p q l : Fin n) :
    (∑ m ∈ pool G p q, dirFrac G l m) / code G p q = nbrMean G l (missing G p q) := by
  unfold dirFrac nbrMean missing
  simp_rw [sdiff_card_indicator, ← sum_div]
  rw [div_div, div_div, mul_comm (G.degree l : ℝ), sum_comm]
  congr 1
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun m _ ↦ ?_
  by_cases h : r ∈ G.neighborFinset m
  · simp [h, (neighbor_mem_swap G r m).mp h]
  · simp [h, (neighbor_mem_swap G r m).not.mp h]

/-- Diagonal deficits are *not* charged in the missing-neighbor estimate. -/
private def loss (t : ℕ) (G : Graph n) (p r : Fin n) : ℕ :=
  if p = r then 0 else t - code G p r

private def bonus (t : ℕ) (G : Graph n) (p q : Fin n) : ℕ :=
  if code G p q = t+1 then 1 else 0

/-- For a closed third neighbor one of the two smaller pools covers enough of
`C ∩ N(r)`. The two root coincidences have no missing sites. -/
private lemma closed_missing_card (ht : 0 < t) (G : Graph n) (p q r : Fin n)
    (hr : reg t G p q) (h : ¬ IsOpen G p q r) :
    (pool G p q \ G.neighborFinset r).card ≤ bonus t G p q + loss t G p r + loss t G q r := by
  by_cases hp : p = r
  · subst r
    rw [sdiff_eq_empty_iff_subset.mpr (show pool G p q ⊆ G.neighborFinset p from inter_subset_left)]
    simp
  by_cases hq : q = r
  · subst r
    rw [sdiff_eq_empty_iff_subset.mpr (show pool G p q ⊆ G.neighborFinset q from inter_subset_right)]
    simp
  have hsub : pool G p r ⊆ pool G p q ∨ pool G q r ⊆ pool G p q := by
    by_contra! hno
    exact h ⟨Ne.symm hp, Ne.symm hq, hno.1, hno.2⟩
  have H (x : Fin n) (hx : x ≠ r) (hs : pool G x r ⊆ pool G p q) :
      code G x r ≤ ((pool G p q) ∩ G.neighborFinset r).card := by
    rw [code, if_neg hx]
    exact card_le_card (subset_inter hs (show pool G x r ⊆ G.neighborFinset r from inter_subset_right))
  have hc := card_sdiff_add_card_inter (pool G p q) (G.neighborFinset r)
  rw [pool_card_eq_code_of_reg ht G hr] at hc
  simp only [loss, if_neg hp, if_neg hq, bonus]
  rcases hsub with hs | hs
  · have := H p hp hs
    rcases hr with hr | hr <;> split <;> omega
  · have := H q hq hs
    rcases hr with hr | hr <;> split <;> omega

private lemma missing_le (ht : 0 < t) (G : Graph n) (p q r : Fin n) (hr : reg t G p q) :
    missing G p q r ≤ (if IsOpen G p q r then 1 else 0) +
      ((bonus t G p q : ℝ) + (loss t G p r : ℝ) + (loss t G q r : ℝ)) / t := by
  have hc := reg_code_ge G hr
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  by_cases h : IsOpen G p q r
  · rw [if_pos h]
    apply le_trans (b := (1:ℝ)) _ (le_add_of_nonneg_right (by positivity))
    apply (div_le_iff₀ (by exact_mod_cast (ht.trans_le hc) : (0:ℝ) < code G p q)).2
    rw [one_mul, ← pool_card_eq_code_of_reg ht G hr]
    exact_mod_cast (card_le_card (sdiff_subset : pool G p q \ G.neighborFinset r ⊆ pool G p q))
  · rw [if_neg h, zero_add]
    apply div_le_div₀ (by positivity) _ ht' (by exact_mod_cast hc)
    exact_mod_cast closed_missing_card ht G p q r hr h

/-- Integrate a nonnegative charge depending only on the first root and a
uniform third neighbor. Summing over the second root cancels the degree. -/
lemma wedge_first_neighbor_le (t : ℕ) (G : Graph n) (w : Fin n → Fin n → ℝ)
    (hw : ∀ p r, 0 ≤ w p r) :
    (wedge t G fun p _ l ↦ nbrMean G l (w p)) ≤
      (∑ p, ∑ r, ((pool G p r).card : ℝ) * w p r) / ((t : ℝ)*(n:ℝ)^2) := by
  rw [wedge_eq_center_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ l, ∑ p ∈ G.neighborFinset l, ∑ _q ∈ G.neighborFinset l, nbrMean G l (w p) := by
      refine sum_le_sum fun l _ ↦ sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ ?_
      split
      · exact le_rfl
      · exact div_nonneg (sum_nonneg fun r _ ↦ hw p r) (Nat.cast_nonneg _)
    _ = ∑ l, ∑ p ∈ G.neighborFinset l, ∑ r ∈ G.neighborFinset l, w p r := by
      refine sum_congr rfl fun l _ ↦ sum_congr rfl fun p hp ↦ ?_
      have hd : 0 < (G.degree l : ℝ) := by
        exact_mod_cast (show 0 < (G.neighborFinset l).card from card_pos.mpr ⟨p, hp⟩)
      simp [nbrMean, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, mul_div_assoc', hd.ne']
    _ = _ := by
      rw [← wedge_center_sum G (fun p r _ ↦ w p r)]
      simp [sum_const, nsmul_eq_mul]

private lemma wedge_loss_fst_le (ht : 0 < t) (G : Graph n) :
    (wedge t G fun p _ l ↦ nbrMean G l (fun r ↦ (loss t G p r : ℝ))) ≤ deficit t G := by
  calc
    _ ≤ _ := wedge_first_neighbor_le t G (fun p r ↦ (loss t G p r : ℝ)) (fun _ _ ↦ by positivity)
    _ ≤ (∑ p, ∑ r, (t : ℝ) * ((t - code G p r : ℕ) : ℝ)) / ((t:ℝ)*(n:ℝ)^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine sum_le_sum fun p _ ↦ sum_le_sum fun r _ ↦ ?_
      by_cases he : p = r
      · simp only [loss, if_pos he, Nat.cast_zero, mul_zero]; positivity
      · simp only [loss, if_neg he]
        by_cases hc : code G p r ≤ t
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa [code, he] using hc
        · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hc)]
    _ = _ := by
      have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      simp [deficit, avg2, ← mul_sum, mul_div_mul_left _ _ ht']

private lemma wedge_loss_snd_le (ht : 0 < t) (G : Graph n) :
    (wedge t G fun _ q l ↦ nbrMean G l (fun r ↦ (loss t G q r : ℝ))) ≤ deficit t G := by
  rw [wedge_swap_roots t G (fun p _ l ↦ nbrMean G l (fun r ↦ (loss t G p r : ℝ)))]
  exact wedge_loss_fst_le ht G

private lemma wedge_bonus (ht : 0 < t) (G : Graph n) :
    (wedge t G fun p q _ ↦ (bonus t G p q : ℝ)) = (1 + 1/(t:ℝ)) * surplusOne t G := by
  unfold wedge surplusOne avg2
  rw [mul_div_assoc']
  congr 1
  simp_rw [mul_sum]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  by_cases h : code G p q = t+1
  · have hr : reg t G p q := Or.inr h
    simp [hr, bonus, h, pool_card_eq_code_of_reg ht G hr]
    field_simp
  · simp [bonus, h]

private lemma poolMean_dirFrac_le (ht : 0 < t) (G : Graph n) (p q l : Fin n)
    (hr : reg t G p q) (hl : l ∈ pool G p q) :
    (∑ m ∈ pool G p q, dirFrac G l m) / code G p q ≤
      (((G.neighborFinset l).filter (IsOpen G p q)).card : ℝ) / G.degree l +
      ((bonus t G p q : ℝ) + nbrMean G l (fun r ↦ (loss t G p r : ℝ)) +
        nbrMean G l (fun r ↦ (loss t G q r : ℝ))) / t := by
  rw [poolMean_dirFrac]
  calc
    _ ≤ nbrMean G l (fun r ↦ (if IsOpen G p q r then (1:ℝ) else 0) +
        ((bonus t G p q : ℝ) + (loss t G p r : ℝ) + (loss t G q r : ℝ)) / t) :=
      nbrMean_mono fun r _ ↦ missing_le ht G p q r hr
    _ = _ := by
      simp only [nbrMean_add, nbrMean_div, nbrMean_const G (degree_pos_at_center G hl)]
      simp only [nbrMean, sum_boole]

/-- Integrated one-sided discrepancy, including the exact finite open-mass correction. -/
lemma pairWedge_dirFrac_le (ht : 0 < t) (G : Graph n) :
    (pairWedge t G fun _ _ l m ↦ dirFrac G l m) ≤ openMass t G +
      (((1 + 1/(t:ℝ))*surplusOne t G + deficit t G) + deficit t G) / t := by
  calc
    _ ≤ wedge t G (fun p q l ↦
      (((G.neighborFinset l).filter (IsOpen G p q)).card : ℝ) / G.degree l +
      ((bonus t G p q : ℝ) + nbrMean G l (fun r ↦ (loss t G p r : ℝ)) +
        nbrMean G l (fun r ↦ (loss t G q r : ℝ))) / t) :=
      wedge_mono_on fun p q hr l hl ↦ poolMean_dirFrac_le ht G p q l hr hl
    _ ≤ _ := by
      simp only [wedge_add, wedge_div, wedge_bonus ht G]
      exact add_le_add_right (div_le_div_of_nonneg_right
        (add_le_add (add_le_add_right (wedge_loss_fst_le ht G) _) (wedge_loss_snd_le ht G))
        (Nat.cast_nonneg t)) _

private def highSite (t : ℕ) (G : Graph n) (l : Fin n) : ℝ :=
  if 2 * diam t n < (G.degree l : ℝ) then 1 else 0

private lemma highSite_nonneg (t : ℕ) (G : Graph n) (l : Fin n) : 0 ≤ highSite t G l := by
  unfold highSite; split <;> norm_num

/-- Wedges with a high-degree center have mass at most `largeDeg / t`. -/
lemma wedge_highSite_le (t : ℕ) (G : Graph n) :
    (wedge t G fun _ _ l ↦ if 2 * diam t n < (G.degree l : ℝ) then 1 else 0) ≤
      largeDeg t G / t := by
  rw [wedge_eq_center_sum, largeDeg, div_div, mul_comm ((n:ℝ)^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun l _ ↦ ?_
  calc
    _ ≤ ∑ _p ∈ G.neighborFinset l, ∑ _q ∈ G.neighborFinset l, highSite t G l := by
      refine sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ ?_
      by_cases hr : reg t G p q
      · simp [hr, highSite]
      · simpa [hr] using highSite_nonneg t G l
    _ = _ := by
      by_cases hd : 2 * diam t n < (G.degree l : ℝ) <;>
        simp [highSite, hd, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, sq]

private lemma trimmed_dist_le (hn : 0 < n) (ht : 0 < t) (G : Graph n) {p q l m : Fin n}
    (hl : l ∈ pool G p q) (hm : m ∈ pool G p q) :
    min 1 (dist t G l m) ≤ (2 * dirFrac G l m + highSite t G l) +
      (2 * dirFrac G m l + highSite t G m) := by
  have hd := dirFrac_nonneg G l m
  have hd' := dirFrac_nonneg G m l
  have hH := highSite_nonneg t G l
  have hH' := highSite_nonneg t G m
  by_cases h₁ : 2 * diam t n < (G.degree l : ℝ)
  · have h : highSite t G l = 1 := if_pos h₁
    exact (min_le_left _ _).trans (by linarith)
  by_cases h₂ : 2 * diam t n < (G.degree m : ℝ)
  · have h : highSite t G m = 1 := if_pos h₂
    exact (min_le_left _ _).trans (by linarith)
  have hD : 0 < diam t n := Real.sqrt_pos.mpr (by positivity)
  have H (x y : Fin n) (hx : x ∈ pool G p q) (hh : ¬2 * diam t n < (G.degree x : ℝ)) :
      (((G.neighborFinset x) \ (G.neighborFinset y)).card : ℝ) / diam t n ≤
        2 * dirFrac G x y := by
    apply (div_le_iff₀ hD).2
    calc
      _ = dirFrac G x y * (G.degree x : ℝ) :=
        (div_mul_cancel₀ _ (degree_pos_at_center G hx).ne').symm
      _ ≤ dirFrac G x y * (2 * diam t n) :=
        mul_le_mul_of_nonneg_left (le_of_not_gt hh) (dirFrac_nonneg G x y)
      _ = _ := by ring
  apply (min_le_right _ _).trans
  simp only [dist, symmCount, Nat.cast_add, add_div, highSite, if_neg h₁, if_neg h₂, add_zero]
  exact add_le_add (H l m hl h₁) (H m l hm h₂)

/-- Finite distance estimate for regular wedges. No graph avoidance or degree
hypotheses are required. -/
theorem distMass_le (hn : 0 < n) (ht : 0 < t) (G : Graph n) :
    distMass t G ≤ (8*deficit t G + (4+4/(t:ℝ))*surplusOne t G + 2*largeDeg t G) / (t:ℝ) +
      4*openMass t G := by
  let f : Fin n → Fin n → Fin n → Fin n → ℝ := fun _ _ l m ↦ 2 * dirFrac G l m + highSite t G l
  have hf : pairWedge t G f ≤ 2 * (openMass t G +
      (((1 + 1/(t:ℝ))*surplusOne t G + deficit t G) + deficit t G) / t) + largeDeg t G / t := by
    dsimp only [f]
    rw [pairWedge_add, pairWedge_mul_left, pairWedge_fst ht]
    exact add_le_add (mul_le_mul_of_nonneg_left (pairWedge_dirFrac_le ht G) (by norm_num))
      (wedge_highSite_le t G)
  calc
    distMass t G ≤ pairWedge t G (fun p q l m ↦ f p q l m + f p q m l) :=
      pairWedge_mono_on fun _ _ _ _ hl _ hm ↦ trimmed_dist_le hn ht G hl hm
    _ = pairWedge t G f + pairWedge t G f := by rw [pairWedge_add, pairWedge_swap t G f]
    _ ≤ _ := (add_le_add hf hf).trans_eq (by ring)

/-- Numerical step, also applicable directly to the limiting `u`, `z`, and
large-degree mass when the open mass tends to zero. -/
lemma distMass_coeff_le_21 (ht : 100000 ≤ t) {u z L : ℝ} (hz : 0 ≤ z)
    (hu : u ≤ 1.001*z) (hL : L ≤ 4*z) :
    (8*u + (4+4/(t:ℝ))*z + 2*L) / (t:ℝ) ≤ 21*z/(t:ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg t)
  have ht' : (100000:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  have h : (4:ℝ)/(t:ℝ) ≤ 0.001 := (div_le_iff₀ (by linarith : 0 < (t:ℝ))).2 (by linarith)
  linarith [mul_le_mul_of_nonneg_right (add_le_add_right h 4) hz]

/-- Finite form with the constant `21`. The open term must be retained unless
one assumes zero open mass or takes the limit. -/
theorem distMass_le_21 (hn : 0 < n) (ht : 100000 ≤ t) (G : Graph n)
    (hu : deficit t G ≤ 1.001 * surplusOne t G) (hL : largeDeg t G ≤ 4 * surplusOne t G) :
    distMass t G ≤ 21*surplusOne t G/(t:ℝ) + 4*openMass t G := by
  have hz : 0 ≤ surplusOne t G := by unfold surplusOne avg2; positivity
  exact (distMass_le hn (by omega) G).trans (add_le_add_left (distMass_coeff_le_21 ht hz hu hL) _)

open Filter Topology

/-- The `21 z / t` limsup estimate. The high-degree hypothesis is only an
asymptotic upper bound: the high-degree masses need not converge. -/
theorem limsup_distMass_le_21 {ι : Type*} {F : Filter ι} [F.NeBot] {N : ι → ℕ}
    (G : (i : ι) → Graph (N i)) (hn : ∀ᶠ i in F, 0 < N i) (ht : 100000 ≤ t) {u z : ℝ}
    (hdef : Tendsto (fun i ↦ deficit t (G i)) F (𝓝 u))
    (hsur : Tendsto (fun i ↦ surplusOne t (G i)) F (𝓝 z))
    (hop : Tendsto (fun i ↦ openMass t (G i)) F (𝓝 0))
    (hu : u ≤ 1.001*z) (hL : ∀ B > 4*z, ∀ᶠ i in F, largeDeg t (G i) ≤ B) :
    limsup (fun i ↦ distMass t (G i)) F ≤ 21*z/(t:ℝ) := by
  have hz : 0 ≤ z := ge_of_tendsto' hsur fun i ↦ by unfold surplusOne avg2; positivity
  refine le_trans ?_ (distMass_coeff_le_21 ht hz hu (L := 4*z) le_rfl)
  let A := fun B : ℝ ↦ (8*u + (4+4/(t:ℝ))*z + 2*B)/(t:ℝ)
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hA' : Tendsto A (𝓝[>] (4*z)) (𝓝 (A (4*z))) :=
    hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hA'
  filter_upwards [self_mem_nhdsWithin] with B hB
  let rhs := fun i ↦ (8*deficit t (G i) + (4+4/(t:ℝ))*surplusOne t (G i) + 2*B)/(t:ℝ) +
    4*openMass t (G i)
  have hrhs : Tendsto rhs F (𝓝 (A B)) := by
    simpa [rhs, A] using (((((hdef.const_mul 8).add (hsur.const_mul (4 + 4/(t:ℝ)))).add_const
      (2*B)).div_const (t:ℝ)).add (hop.const_mul 4))
  have hle : (fun i ↦ distMass t (G i)) ≤ᶠ[F] rhs := by
    filter_upwards [hn, hL B hB] with i hi hLi
    apply (distMass_le hi (by omega) (G i)).trans
    dsimp [rhs]
    gcongr
  have hnonneg : ∀ i, 0 ≤ distMass t (G i) := by
    intro i; unfold distMass wedge avg2 dist diam; positivity
  exact (limsup_le_limsup hle (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall hnonneg)).isCoboundedUnder_le hrhs.isBoundedUnder_le).trans_eq hrhs.limsup_eq

end Cap713.Stats
