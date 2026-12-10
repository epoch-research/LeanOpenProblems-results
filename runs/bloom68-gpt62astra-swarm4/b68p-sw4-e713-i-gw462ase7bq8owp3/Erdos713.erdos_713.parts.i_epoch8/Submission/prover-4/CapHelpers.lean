import Submission.CapStats

/-! # Two nearest helpers for a fixed cap

All pairs are ordered. The diagonal has codegree zero, but is counted with its
literal common-neighbor pool when changing the order of wedge summation.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Cap713.Stats.Helpers

variable {n t : ℕ}

private def ind (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

private lemma avg1_mono {f g : Fin n → ℝ} (h : ∀ x, f x ≤ g x) : avg1 f ≤ avg1 g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ h x) (Nat.cast_nonneg n)

private lemma avg2_mono {f g : Fin n → Fin n → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    avg2 f ≤ avg2 g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ h x y) (sq_nonneg _)

private lemma avg1_add (f g : Fin n → ℝ) :
    avg1 (fun x ↦ f x + g x) = avg1 f + avg1 g := by simp [avg1, sum_add_distrib, add_div]

private lemma avg2_add (f g : Fin n → Fin n → ℝ) :
    avg2 (fun x y ↦ f x y + g x y) = avg2 f + avg2 g := by simp [avg2, sum_add_distrib, add_div]

private lemma avg1_scale (f : Fin n → ℝ) (k : ℝ) :
    avg1 (fun x ↦ k * f x) = k * avg1 f := by simp [avg1, ← mul_sum, mul_div_assoc]

private lemma avg2_scale (f : Fin n → Fin n → ℝ) (k : ℝ) :
    avg2 (fun x y ↦ k * f x y) = k * avg2 f := by simp [avg2, ← mul_sum, mul_div_assoc]

private lemma avg2_div (f : Fin n → Fin n → ℝ) (k : ℝ) :
    avg2 (fun x y ↦ f x y / k) = avg2 f / k := by simp [avg2, ← sum_div, div_right_comm]

private lemma Dsq (t n : ℕ) : (diam t n)^2 = (t : ℝ) * n := Real.sq_sqrt (by positivity)

private lemma Dpos (ht : 0 < t) (hn : 0 < n) : 0 < diam t n := Real.sqrt_pos.mpr (by positivity)

private lemma scaled1 (f : Fin n → ℝ) :
    avg1 (fun l ↦ f l / (diam t n)^2) = (∑ l, f l) / ((t : ℝ)*n^2) := by
  rw [avg1, ← sum_div, div_div, Dsq]; ring

private lemma nbr_swap (G : Graph n) (x y : Fin n) :
    x ∈ G.neighborFinset y ↔ y ∈ G.neighborFinset x := by
  simpa only [mem_neighborFinset] using G.adj_comm y x

private lemma pool_center (G : Graph n) (p q l : Fin n) :
    l ∈ pool G p q ↔ p ∈ G.neighborFinset l ∧ q ∈ G.neighborFinset l := by
  rw [pool, mem_inter, nbr_swap G l p, nbr_swap G l q]

private lemma sum_mem_all (s : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by rw [sum_ite_mem, univ_inter]

-- The unnormalized roots/center exchange, including equal roots.
private lemma by_center (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ p, ∑ q, ∑ l ∈ pool G p q, f p q l) =
      ∑ l, ∑ p ∈ G.neighborFinset l, ∑ q ∈ G.neighborFinset l, f p q l := by
  calc
    _ = ∑ p, ∑ q, ∑ l, if l ∈ pool G p q then f p q l else 0 := by simp only [sum_mem_all]
    _ = ∑ p, ∑ l, ∑ q, if l ∈ pool G p q then f p q l else 0 :=
      sum_congr rfl (fun _ _ ↦ sum_comm)
    _ = ∑ l, ∑ p, ∑ q, if l ∈ pool G p q then f p q l else 0 := sum_comm
    _ = _ := by simp_rw [pool_center, ite_and, ← ite_sum_zero, sum_mem_all]

private lemma avg_by_center (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) :
    avg2 (fun p q ↦ (∑ l ∈ pool G p q, f p q l) / t) =
      avg1 (fun l ↦ (∑ p ∈ G.neighborFinset l, ∑ q ∈ G.neighborFinset l, f p q l) /
        (diam t n)^2) := by
  rw [scaled1, avg2]; simp_rw [← sum_div]; rw [div_div, by_center]

private lemma wedge_center_only (G : Graph n) (f : Fin n → ℝ) :
    (wedge t G fun _ _ l ↦ f l) = avg1 fun l ↦ rowReg t G l * f l := by
  calc
    _ = avg2 fun p q ↦ (∑ l ∈ pool G p q, if reg t G p q then f l else 0) / t := by
      unfold wedge; congr 1; funext p q; by_cases h : reg t G p q <;> simp [h]
    _ = _ := by
      rw [avg_by_center]; congr 1; funext l
      simp only [rowReg, div_mul_eq_mul_div, sum_mul, ite_mul, one_mul, zero_mul]

private lemma card_of_pos_code (G : Graph n) {p q : Fin n} (h : 0 < code G p q) :
    (pool G p q).card = code G p q := by
  by_cases e : p = q
  · simp [code, e] at h
  · simp [code, e]

/-- Distance truncated at one, as used in `distMass`. -/
def trim (t : ℕ) (G : Graph n) (x m : Fin n) := min 1 (dist t G x m)

private lemma trim_nonneg (G : Graph n) (x m : Fin n) : 0 ≤ trim t G x m := by
  unfold trim dist diam; positivity

/-- The first and second choices minimize successively, omitting the root itself.
No uniqueness of minimizers is required. -/
structure NearestTwo (t : ℕ) (G : Graph n) (a b : Fin n → Fin n) : Prop where
  first_ne : ∀ x, a x ≠ x
  second_ne : ∀ x, b x ≠ x
  distinct : ∀ x, a x ≠ b x
  first_min : ∀ x m, m ≠ x → trim t G x (a x) ≤ trim t G x m
  second_min : ∀ x m, m ≠ x → m ≠ a x → trim t G x (b x) ≤ trim t G x m

theorem exists_nearestTwo (hn : 3 ≤ n) (t : ℕ) (G : Graph n) : ∃ a b, NearestTwo t G a b := by
  have ex (x : Fin n) : ∃ a b : Fin n, a ≠ x ∧ b ≠ x ∧ a ≠ b ∧
      (∀ m, m ≠ x → trim t G x a ≤ trim t G x m) ∧
      (∀ m, m ≠ x → m ≠ a → trim t G x b ≤ trim t G x m) := by
    let s := univ.erase x
    have hs : s.card = n-1 := by simp [s]
    obtain ⟨a, ha, hma⟩ := s.exists_min_image (trim t G x) (card_pos.mp (by omega))
    have hs' := card_erase_add_one ha
    obtain ⟨b, hb, hmb⟩ := (s.erase a).exists_min_image (trim t G x) (card_pos.mp (by omega))
    simp only [s, mem_erase, mem_univ, and_true] at ha hb hma hmb
    exact ⟨a,b,ha,hb.2,hb.1.symm,hma,fun m h₁ h₂ ↦ hmb m ⟨h₂,h₁⟩⟩
  choose a b h using ex
  exact ⟨a,b,⟨fun x ↦ (h x).1,fun x ↦ (h x).2.1,fun x ↦ (h x).2.2.1,
    fun x ↦ (h x).2.2.2.1,fun x ↦ (h x).2.2.2.2⟩⟩

/-- Unconditional mean of the second distance restricted to rows with enough regular wedges. -/
def secondMean (t : ℕ) (G : Graph n) (b : Fin n → Fin n) :=
  avg1 fun x ↦ if 1/20 ≤ rowReg t G x then trim t G x (b x) else 0

/-- Exact finite loss for ignoring the root and the first minimizer in a pool of size ≥ t. -/
def secondBound (t : ℕ) (M : ℝ) := M / ((1/20) * (1 - 2/(t:ℝ)))

private lemma pool_second (ht : 2 < t) {G : Graph n} {a b : Fin n → Fin n}
    (h : NearestTwo t G a b) (p q x : Fin n) (hr : reg t G p q) :
    (1-2/(t:ℝ))*trim t G x (b x) ≤ (∑ m ∈ pool G p q, trim t G x m) / code G p q := by
  have hc : t ≤ code G p q := by rcases hr with e|e <;> omega
  have htr : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hcr : (0:ℝ) < code G p q := by exact_mod_cast (show 0 < code G p q by omega)
  let s := ((pool G p q).erase x).erase (a x)
  have he (v : Fin n) (u : Finset (Fin n)) : u.card ≤ (u.erase v).card + 1 := by
    by_cases hv : v ∈ u
    · exact (card_erase_add_one hv).ge
    · simp [erase_eq_of_notMem hv]
  have hcard : code G p q ≤ s.card + 2 := by
    rw [← card_of_pos_code G (by omega : 0 < code G p q)]
    dsimp [s]; have := he x (pool G p q); have := he (a x) ((pool G p q).erase x); omega
  have hcoef : (1-2/(t:ℝ))*(code G p q : ℝ) ≤ s.card := by
    have htwo : (2:ℝ) ≤ 2/(t:ℝ) * code G p q := by
      calc
        2 = 2/(t:ℝ)*t := (div_mul_cancel₀ _ htr.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
    have hh : (code G p q : ℝ) ≤ (s.card : ℝ)+2 := by exact_mod_cast hcard
    linarith
  apply (le_div_iff₀ hcr).2
  calc
    _ = ((1-2/(t:ℝ))*(code G p q : ℝ))*trim t G x (b x) := by ring
    _ ≤ s.card * trim t G x (b x) := mul_le_mul_of_nonneg_right hcoef (trim_nonneg G _ _)
    _ = ∑ _m ∈ s, trim t G x (b x) := by simp
    _ ≤ ∑ m ∈ s, trim t G x m := sum_le_sum fun m hm ↦
      h.second_min x m (mem_erase.mp (mem_erase.mp hm).2).1 (mem_erase.mp hm).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((erase_subset ..).trans (erase_subset ..))
      fun i _ _ ↦ trim_nonneg G _ i

private lemma second_denom_pos (ht : 2 < t) : (0:ℝ) < (1/20)*(1-2/(t:ℝ)) := by
  have ht' : (2:ℝ) < t := by exact_mod_cast ht
  have : (2:ℝ)/t < 1 := (div_lt_one (by linarith)).2 ht'
  positivity

theorem secondMean_le (ht : 2 < t) {G : Graph n} {a b : Fin n → Fin n} (h : NearestTwo t G a b) :
    secondMean t G b ≤ secondBound t (distMass t G) := by
  apply (le_div_iff₀ (second_denom_pos ht)).2
  rw [mul_comm, secondMean, ← avg1_scale]
  calc
    _ ≤ avg1 fun l ↦ rowReg t G l * ((1-2/(t:ℝ))*trim t G l (b l)) := by
      apply avg1_mono; intro l
      have hk : 0 ≤ (1:ℝ)-2/t := by have := second_denom_pos ht; linarith
      have hh := mul_nonneg hk (trim_nonneg (t := t) G l (b l))
      split_ifs with hr
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hr hh
      · rw [mul_zero]; exact mul_nonneg (by unfold rowReg; positivity) hh
    _ = _ := (wedge_center_only G _).symm
    _ ≤ distMass t G := by
      apply avg2_mono; intro p q
      by_cases hr : reg t G p q
      · simp only [hr, if_true]
        exact div_le_div_of_nonneg_right (sum_le_sum fun l _ ↦ pool_second ht h p q l hr)
          (Nat.cast_nonneg t)
      · simp [hr]

/-- Degree window in the good set. -/
def normal (t : ℕ) (G : Graph n) (x : Fin n) : Prop :=
  |(G.degree x : ℝ) - diam t n| ≤ diam t n / 40

/-- Good centers, using the second-nearest prescription `b`. -/
def goodSet (t : ℕ) (G : Graph n) (b : Fin n → Fin n) :=
  univ.filter fun x ↦ normal t G x ∧ 1/20 ≤ rowReg t G x ∧ trim t G x (b x) ≤ 1/4

private lemma mem_good {G : Graph n} {x : Fin n} {b : Fin n → Fin n} :
    x ∈ goodSet t G b ↔ normal t G x ∧ 1/20 ≤ rowReg t G x ∧ trim t G x (b x) ≤ 1/4 := by
  simp [goodSet]

/-- Diagonal correction: all the equal-root wedges have this total normalized mass. -/
def diagError (t : ℕ) (G : Graph n) := (∑ l, (G.degree l : ℝ)) / ((t:ℝ)*n^2)

/-- Bound on the vertex fraction outside the good set; `E` is the diagonal correction. -/
def complementBound (t : ℕ) (V B W E M : ℝ) :=
  1600*V/t + (1600/1441)*(B + W/t + E) + 4*secondBound t M

private def irregRow (t : ℕ) (G : Graph n) (x : Fin n) :=
  (∑ p ∈ G.neighborFinset x, ∑ q ∈ G.neighborFinset x, if reg t G p q then 0 else (1:ℝ)) /
    (diam t n)^2

private lemma row_partition (G : Graph n) (x : Fin n) :
    rowReg t G x + irregRow t G x = (G.degree x : ℝ)^2 / (diam t n)^2 := by
  unfold rowReg irregRow
  have h (p q : Fin n) : (if reg t G p q then (1:ℝ) else 0) + (if reg t G p q then 0 else 1) = 1 :=
    by split <;> simp [*]
  simp only [← add_div, ← sum_add_distrib, h, sum_const, nsmul_eq_mul, mul_one,
    card_neighborFinset_eq_degree, sq]

private lemma row_irregular_mass (ht : 0 < t) (G : Graph n) :
    avg1 (irregRow t G) ≤ bad t G + high t G / t + diagError t G := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  calc
    _ = avg2 fun p q ↦ (∑ _l ∈ pool G p q, if reg t G p q then 0 else (1:ℝ)) / t :=
      (avg_by_center G (fun p q _ ↦ if reg t G p q then 0 else 1)).symm
    _ ≤ avg2 fun p q ↦ (if reg t G p q then 0 else (1:ℝ)) +
        (if t+2 ≤ code G p q then (code G p q : ℝ) else 0) / t +
        (if p = q then (G.degree p : ℝ) else 0) / t := by
      refine avg2_mono fun p q ↦ (div_le_iff₀ ht').2 ?_
      rw [add_mul, add_mul, div_mul_cancel₀ _ ht'.ne', div_mul_cancel₀ _ ht'.ne']
      by_cases e : p = q
      · subst q
        have h0 : ¬ reg t G p p := by simp [reg, code, ht.ne', Ne.symm ht.ne']
        simp [h0, pool, card_neighborFinset_eq_degree, code]
      by_cases hr : reg t G p q
      · simp [hr, e]; positivity
      have hcard : (pool G p q).card = code G p q := by simp [code, e]
      simp only [hr, if_false, sum_const, nsmul_eq_mul, mul_one, hcard, one_mul, e, add_zero]
      split_ifs with hh
      · linarith
      · have hle : code G p q ≤ t := by unfold reg at hr; omega
        simpa using (Nat.cast_le.mpr hle : (code G p q : ℝ) ≤ t)
    _ = _ := by
      rw [avg2_add, avg2_add, avg2_div, avg2_div]
      have hW : (avg2 fun p q ↦ if t+2 ≤ code G p q then (code G p q : ℝ) else 0) = high t G := by
        unfold high wd; congr 1; funext p q; dsimp only; split_ifs <;> rfl
      rw [hW]; apply congrArg ((bad t G + high t G/t) + ·)
      simp [avg2, diagError, div_div, mul_comm]

private lemma normal_lo {G : Graph n} {x : Fin n} (hnorm : normal t G x) :
    (39/40:ℝ)*diam t n ≤ G.degree x := by have := (abs_le.mp hnorm).1; linarith

private lemma degree_failure {G : Graph n} {x : Fin n} (hn : 0 < n) (ht : 0 < t)
    (h : ¬normal t G x) : 1 ≤ 1600*((G.degree x : ℝ)-diam t n)^2 / (diam t n)^2 := by
  have hD := Dpos ht hn
  have h' := pow_le_pow_left₀ (by positivity : 0 ≤ diam t n / 40) (le_of_not_ge h) 2
  rw [sq_abs] at h'
  apply (le_div_iff₀ (sq_pos_of_pos hD)).2; linarith

private lemma row_failure {G : Graph n} {x : Fin n} (hn : 0 < n) (ht : 0 < t)
    (hnorm : normal t G x) (hr : ¬1/20 ≤ rowReg t G x) : 1 ≤ (1600/1441)*irregRow t G x := by
  have hD := Dpos ht hn
  have hh := pow_le_pow_left₀ (by positivity) (normal_lo hnorm) 2
  have hrat : (39/40:ℝ)^2 ≤ (G.degree x : ℝ)^2 / (diam t n)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).2
    simpa only [mul_pow] using hh
  linarith [row_partition (t := t) G x]

private lemma avg1_outside (S : Finset (Fin n)) :
    avg1 (fun x ↦ ind (x ∉ S)) = (Sᶜ.card : ℝ) / n := by
  unfold avg1 ind; dsimp only; rw [sum_boole (fun x ↦ x ∉ S)]
  have he : univ.filter (fun x ↦ x ∉ S) = Sᶜ := by ext x; simp
  rw [he]

/-- Finite bound on the complement of S. There is no regularity or avoidance
hypothesis on the graph. -/
theorem goodSet_compl_le (hn : 0 < n) (ht : 2 < t) {G : Graph n} {a b : Fin n → Fin n}
    (h : NearestTwo t G a b) : ((goodSet t G b)ᶜ.card : ℝ) / n ≤
      complementBound t (varDeg t G) (bad t G) (high t G) (diagError t G) (distMass t G) := by
  rw [← avg1_outside]
  calc
    _ ≤ avg1 fun x ↦ 1600*((G.degree x : ℝ)-diam t n)^2 / (diam t n)^2 +
        (1600/1441)*irregRow t G x +
        4*(if 1/20 ≤ rowReg t G x then trim t G x (b x) else 0) := by
      apply avg1_mono; intro x
      have hv : 0 ≤ 1600*((G.degree x : ℝ)-diam t n)^2 / (diam t n)^2 := by positivity
      have hR : 0 ≤ irregRow t G x := by unfold irregRow; positivity
      have hT := trim_nonneg (t := t) G x (b x)
      by_cases hN : normal t G x
      · by_cases hrow : 1/20 ≤ rowReg t G x
        · by_cases htrim : trim t G x (b x) ≤ 1/4 <;>
            simp only [ind, mem_good, hN, hrow, htrim, and_self, not_true_eq_false,
              and_false, not_false_eq_true, if_true, if_false] <;> linarith
        · have := row_failure hn (by omega) hN hrow
          simp only [ind, mem_good, hN, hrow, false_and, and_false, not_false_eq_true, if_true, if_false]; linarith
      · have hh := degree_failure hn (by omega) hN
        simp only [ind, mem_good, hN, false_and, not_false_eq_true, if_true]
        split <;> linarith
    _ = 1600*varDeg t G/t + (1600/1441)*avg1 (irregRow t G) + 4*secondMean t G b := by
      simp only [avg1_add, avg1_scale, secondMean, scaled1, varDeg, ← mul_sum]; ring
    _ ≤ _ := by
      unfold complementBound
      linarith [row_irregular_mass (t := t) (by omega) G, secondMean_le ht h]

private lemma lost_le (ht : 0 < t) (hn : 0 < n) (G : Graph n) {x m : Fin n}
    (hh : trim t G x m ≤ 1/4) :
    ((G.neighborFinset x \ G.neighborFinset m).card : ℝ) ≤ trim t G x m * diam t n := by
  have hdist : dist t G x m ≤ 1/4 := (min_le_iff.mp hh).resolve_left (by norm_num)
  rw [trim, min_eq_right (hdist.trans (by norm_num)), dist, div_mul_cancel₀ _ (Dpos ht hn).ne']
  unfold symmCount; exact_mod_cast Nat.le_add_right _ _

private lemma close_code (hn : 0 < n) (ht : 4 ≤ t) {G : Graph n} {x m : Fin n}
    (hm : m ≠ x) (hN : normal t G x) (hh : trim t G x m ≤ 1/4) :
    Real.sqrt n ≤ (code G x m : ℝ) := by
  have hD := Dpos (show 0 < t by omega) hn
  have h₂ : (2:ℝ) ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast ht)
  have hroot : 2*Real.sqrt n ≤ diam t n := by
    rw [diam, Real.sqrt_mul (by positivity)]; gcongr
  have he : ((G.neighborFinset x \ G.neighborFinset m).card : ℝ) + (code G x m : ℝ) = G.degree x := by
    rw [code, if_neg hm.symm]; unfold pool
    exact_mod_cast (card_sdiff_add_card_inter (G.neighborFinset x) (G.neighborFinset m)).trans
      (card_neighborFinset_eq_degree ..)
  linarith [normal_lo hN, lost_le (by omega) hn G hh, mul_le_mul_of_nonneg_right hh hD.le]

/-- Both nearest helpers at every good vertex meet the literal `GoodHelpers` codegree cutoff. -/
theorem goodSet_helpers (hn : 0 < n) (ht : 4 ≤ t) {G : Graph n} {a b : Fin n → Fin n}
    (h : NearestTwo t G a b) {x : Fin n} (hx : x ∈ goodSet t G b) : GoodHelpers G x (a x) (b x) := by
  obtain ⟨hN,_,hh⟩ := mem_good.mp hx
  exact ⟨h.first_ne x, h.second_ne x, h.distinct x,
    close_code hn ht (h.first_ne x) hN ((h.first_min x _ (h.second_ne x)).trans hh),
    close_code hn ht (h.second_ne x) hN hh⟩

/-- Failed two-hit tests, one orientation and one prescription. -/
def missMass (t : ℕ) (G : Graph n) (S : Finset (Fin n)) (u : Fin n → Fin n) :=
  avg2 fun x y ↦ if x ∈ S ∧ code G x y = t+1 ∧ ¬sees G x y (u x) then 1 else 0

private lemma sum_notmem (s k : Finset (Fin n)) :
    (∑ l ∈ s, ind (l ∉ k)) = ((s \ k).card : ℝ) := by
  unfold ind; rw [sum_boole (fun l ↦ l ∉ k)]
  have h : s.filter (fun l ↦ l ∉ k) = s \ k := by ext l; simp
  rw [h]

private lemma miss_roots_le (ht : 0 < t) (G : Graph n) (S : Finset (Fin n)) (u : Fin n → Fin n) :
    missMass t G S u ≤ avg2 fun x y ↦
      (∑ l ∈ pool G x y, ind (x ∈ S ∧ l ∉ G.neighborFinset (u x))) / t := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  apply avg2_mono; intro x y
  apply (le_div_iff₀ ht').2
  split_ifs with h
  · obtain ⟨hx,hc,hs⟩ := h
    have hcard := card_of_pos_code G (by omega : 0 < code G x y)
    have hmiss := card_sdiff_add_card_inter (pool G x y) (G.neighborFinset (u x))
    unfold sees at hs
    have hh : t ≤ ((pool G x y) \ G.neighborFinset (u x)).card := by omega
    simp only [one_mul, hx, true_and]; rw [sum_notmem]; exact_mod_cast hh
  · simp only [zero_mul]; unfold ind; positivity

-- Count the marked incidences at a center before choosing the other root.
private def charge (G : Graph n) (S : Finset (Fin n)) (u : Fin n → Fin n) (l : Fin n) :=
  ∑ x ∈ G.neighborFinset l, ind (x ∈ S ∧ l ∉ G.neighborFinset (u x))

private lemma sum_charge (G : Graph n) (S : Finset (Fin n)) (u : Fin n → Fin n) :
    ∑ l, charge G S u l =
      ∑ x, if x ∈ S then ((G.neighborFinset x \ G.neighborFinset (u x)).card : ℝ) else 0 := by
  unfold charge
  calc
    _ = ∑ l, ∑ x, if x ∈ G.neighborFinset l then ind (x ∈ S ∧ l ∉ G.neighborFinset (u x)) else 0 :=
      by simp only [sum_mem_all]
    _ = ∑ x, ∑ l, if x ∈ G.neighborFinset l then ind (x ∈ S ∧ l ∉ G.neighborFinset (u x)) else 0 :=
      sum_comm
    _ = _ := by
      refine sum_congr rfl fun x _ ↦ ?_
      simp_rw [nbr_swap G x, sum_mem_all]
      by_cases hx : x ∈ S
      · simp only [hx, true_and, if_true, sum_notmem]
      · simp [ind, hx]

private lemma charge_split (t : ℕ) (G : Graph n) (S : Finset (Fin n)) (u : Fin n → Fin n) (l : Fin n) :
    (∑ x ∈ G.neighborFinset l, ∑ _y ∈ G.neighborFinset l,
      ind (x ∈ S ∧ l ∉ G.neighborFinset (u x))) ≤
    (2*diam t n)*charge G S u l + (if 2*diam t n < (G.degree l : ℝ) then (G.degree l : ℝ)^2 else 0) := by
  have hC : 0 ≤ charge G S u l := by unfold charge ind; positivity
  have hD : 0 ≤ diam t n := Real.sqrt_nonneg _
  have hd := Nat.cast_nonneg (α := ℝ) (G.degree l)
  have hle : charge G S u l ≤ (G.degree l : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ G.neighborFinset l, (1:ℝ) := sum_le_sum fun x _ ↦ by unfold ind; split <;> norm_num
      _ = _ := by simp [card_neighborFinset_eq_degree]
  simp only [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, ← mul_sum]
  change (G.degree l : ℝ)*charge G S u l ≤ _
  split_ifs with hh
  · nlinarith [mul_nonneg hD hC, mul_le_mul_of_nonneg_left hle hd]
  · rw [add_zero]; exact mul_le_mul_of_nonneg_right (le_of_not_gt hh) hC

/-- One failed test costs at least t missed incidences. Normal-degree missed sites
have at most 2D possible second roots; high sites are charged at most d² each. -/
theorem goodSet_miss_le (hn : 0 < n) (ht : 0 < t) (G : Graph n) (b u : Fin n → Fin n)
    (hu : ∀ x ∈ goodSet t G b, trim t G x (u x) ≤ trim t G x (b x)) :
    missMass t G (goodSet t G b) u ≤ 2*secondMean t G b + largeDeg t G / t := by
  let S := goodSet t G b
  let B (x : Fin n) := if 1/20 ≤ rowReg t G x then trim t G x (b x) else 0
  let tail (l : Fin n) := if 2*diam t n < (G.degree l : ℝ) then (G.degree l : ℝ)^2 else 0
  have hD := Dpos ht hn
  have hcost : (∑ l, charge G S u l) ≤ diam t n * ∑ x, B x := by
    rw [sum_charge, mul_sum]; refine sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · obtain ⟨_,hr,hh⟩ := mem_good.mp hx
      simp only [hx, if_true, B, hr]
      rw [mul_comm]
      exact (lost_le ht hn G ((hu x hx).trans hh)).trans (mul_le_mul_of_nonneg_right (hu x hx) hD.le)
    · simp only [hx, if_false]; apply mul_nonneg hD.le
      dsimp only [B]; split <;> first | exact trim_nonneg G _ _ | rfl
  calc
    _ ≤ _ := miss_roots_le ht G S u
    _ = _ := avg_by_center G _
    _ ≤ avg1 fun l ↦ ((2*diam t n)*charge G S u l + tail l)/(diam t n)^2 :=
      avg1_mono fun l ↦ div_le_div_of_nonneg_right (charge_split t G S u l) (sq_nonneg _)
    _ = ((2*diam t n)*(∑ l, charge G S u l) + ∑ l, tail l) / ((t:ℝ)*n^2) := by
      rw [scaled1, sum_add_distrib, ← mul_sum]
    _ ≤ ((2*diam t n)*(diam t n * ∑ x, B x) + ∑ l, tail l) / ((t:ℝ)*n^2) := by gcongr
    _ = _ := by
      rw [show 2*diam t n*(diam t n*∑ x, B x) = 2*(diam t n)^2*(∑ x, B x) by ring, Dsq]
      change _ = 2*((∑ x, B x)/n) + ((∑ l, tail l)/(n:ℝ)^2)/t
      have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp

/-- Surplus pairs with the first root in `S`. -/
def fromMass (t : ℕ) (G : Graph n) (S : Finset (Fin n)) :=
  avg2 fun x y ↦ if x ∈ S ∧ code G x y = t+1 then 1 else 0

/-- Surplus pairs with at least one root in `S`. -/
def touchingMass (t : ℕ) (G : Graph n) (S : Finset (Fin n)) :=
  avg2 fun x y ↦ if (x ∈ S ∨ y ∈ S) ∧ code G x y = t+1 then 1 else 0

private lemma oriented (G : Graph n) (S : Finset (Fin n)) (a b : Fin n → Fin n)
    (hg : ∀ x ∈ S, GoodHelpers G x (a x) (b x)) :
    fromMass t G S ≤ helperMass t G a b + missMass t G S a + missMass t G S b := by
  unfold helperMass missMass
  rw [← avg2_add, ← avg2_add]
  apply avg2_mono; intro x y
  by_cases hx : x ∈ S
  · by_cases hc : code G x y = t+1
    · have h := hg x hx
      by_cases h₁ : sees G x y (a x) <;> by_cases h₂ : sees G x y (b x) <;> norm_num [hx,hc,h,h₁,h₂]
    · simp [hx,hc]
  · simp only [hx, false_and, if_false, add_zero]; positivity

private lemma code_swap (G : Graph n) (x y : Fin n) : code G y x = code G x y := by
  by_cases h : x = y <;> simp [code, pool, h, Ne.symm, inter_comm]

private lemma touching_le (G : Graph n) (S : Finset (Fin n)) :
    touchingMass t G S ≤ 2*fromMass t G S := by
  let f (x y : Fin n) := if x ∈ S ∧ code G x y = t+1 then (1:ℝ) else 0
  have hswap : (avg2 fun x y ↦ f y x) = avg2 f := by unfold avg2; rw [sum_comm]
  calc
    _ ≤ avg2 fun x y ↦ f x y + f y x := by
      apply avg2_mono; intro x y
      dsimp only [f]; rw [code_swap G x y]
      by_cases h₁ : x ∈ S <;> by_cases h₂ : y ∈ S <;> by_cases h₃ : code G x y = t+1 <;>
        norm_num [h₁,h₂,h₃]
    _ = _ := by rw [avg2_add, hswap, two_mul]; rfl

private lemma avg2_prod (f : Fin n → ℝ) : (avg2 fun x y ↦ f x * f y) = (avg1 f)^2 := by
  simp only [avg2, avg1, ← mul_sum, ← sum_mul, sq, div_mul_div_comm]

private lemma surplus_partition (G : Graph n) (S : Finset (Fin n)) :
    surplusOne t G ≤ ((Sᶜ.card : ℝ)/n)^2 + touchingMass t G S := by
  rw [← avg1_outside, ← avg2_prod, touchingMass, ← avg2_add]
  apply avg2_mono; intro x y
  by_cases h₁ : x ∈ S <;> by_cases h₂ : y ∈ S <;> by_cases h₃ : code G x y = t+1 <;>
    simp [ind,h₁,h₂,h₃]

/-- Symmetrized two-hit estimate. The factors of two for helpers and for root
orientations are separate; the high-degree tail is charged four times in total. -/
theorem goodSet_touching_le (hn : 0 < n) (ht : 4 ≤ t) {G : Graph n} {a b : Fin n → Fin n}
    (h : NearestTwo t G a b) : touchingMass t G (goodSet t G b) ≤
      2*helperMass t G a b + 8*secondBound t (distMass t G) + 4*largeDeg t G/t := by
  have h₁ := goodSet_miss_le hn (show 0 < t by omega) G b a (fun x _ ↦ h.first_min x _ (h.second_ne x))
  have h₂ := goodSet_miss_le hn (show 0 < t by omega) G b b (fun _ _ ↦ le_rfl)
  have h₃ := oriented (t := t) G (goodSet t G b) a b (fun _ hx ↦ goodSet_helpers hn ht h hx)
  rw [mul_div_assoc]
  linarith [touching_le (t := t) G (goodSet t G b), secondMean_le (by omega) h]

/-- Single finite inequality for f88, line 11. All statistics here are the
actual finite statistics, not subsequential limits. -/
theorem surplusOne_le (hn : 0 < n) (ht : 4 ≤ t) {G : Graph n} {a b : Fin n → Fin n}
    (h : NearestTwo t G a b) : surplusOne t G ≤
      (complementBound t (varDeg t G) (bad t G) (high t G) (diagError t G) (distMass t G))^2 +
      (2*helperMass t G a b + 8*secondBound t (distMass t G) + 4*largeDeg t G/t) := by
  refine (surplus_partition G (goodSet t G b)).trans (add_le_add ?_ (goodSet_touching_le hn ht h))
  exact pow_le_pow_left₀ (by positivity) (goodSet_compl_le hn (by omega) h) 2

/-- Self-contained version: a nearest prescription always exists at orders ≥ 3. -/
theorem exists_surplusOne_le (hn : 3 ≤ n) (ht : 4 ≤ t) (G : Graph n) : ∃ a b : Fin n → Fin n,
    NearestTwo t G a b ∧ surplusOne t G ≤
      (complementBound t (varDeg t G) (bad t G) (high t G) (diagError t G) (distMass t G))^2 +
      (2*helperMass t G a b + 8*secondBound t (distMass t G) + 4*largeDeg t G/t) := by
  obtain ⟨a,b,h⟩ := exists_nearestTwo hn t G
  exact ⟨a,b,h,surplusOne_le (by omega) ht h⟩

/-- In particular the explicit diagonal term tends to zero at growing orders
as soon as the degree variances stay bounded (fixed t > 0). -/
theorem diagError_le (hn : 0 < n) (ht : 0 < t) (G : Graph n) :
    diagError t G ≤ (2 + varDeg t G/t) / diam t n := by
  have hD := Dpos ht hn
  apply (le_div_iff₀ hD).2
  rw [diagError, div_mul_eq_mul_div, sum_mul]
  calc
    _ ≤ (∑ l, (2*(diam t n)^2 + ((G.degree l : ℝ)-diam t n)^2)) / ((t:ℝ)*n^2) := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun l _ ↦ ?_) (by positivity)
      nlinarith [sq_nonneg ((G.degree l : ℝ)-3/2*diam t n), sq_nonneg (diam t n)]
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Dsq, varDeg]
      have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp

private lemma secondBound_mono (ht : 2 < t) {M M' : ℝ} (hM : M ≤ M') :
    secondBound t M ≤ secondBound t M' := div_le_div_of_nonneg_right hM (second_denom_pos ht).le

private lemma complementBound_mono (ht : 2 < t) {v v' b b' w w' e e' m m' : ℝ}
    (hv : v ≤ v') (hb : b ≤ b') (hw : w ≤ w') (he : e ≤ e') (hm : m ≤ m') :
    complementBound t v b w e m ≤ complementBound t v' b' w' e' m' := by
  unfold complementBound
  have hs := secondBound_mono ht hm
  gcongr

/-- A deficit occurs only on a bad pair and is at most t there. -/
lemma deficit_le_t_bad (t : ℕ) (G : Graph n) : deficit t G ≤ (t:ℝ)*bad t G := by
  unfold bad; rw [← avg2_scale]; apply avg2_mono; intro x y
  by_cases h : reg t G x y
  · simp only [h, if_true, mul_zero]; rcases h with h | h <;> simp [h]
  · simp only [h, if_false, mul_one]; exact_mod_cast Nat.sub_le t (code G x y)

lemma secondBound_le_422 (ht : 100000 ≤ t) {z M : ℝ} (hz : 0 ≤ z) (hM : M ≤ 21*z/t) :
    secondBound t M ≤ 422*z/t := by
  have ht' : (100000:ℝ) ≤ t := by exact_mod_cast ht
  have he : (2:ℝ)/t ≤ 2/100000 := (div_le_iff₀ (by linarith : (0:ℝ)<t)).2 (by linarith)
  have hcoef : (21:ℝ) ≤ 422*((1/20)*(1-2/(t:ℝ))) := by linarith
  apply (div_le_iff₀ (second_denom_pos (by omega : 2 < t))).2
  calc
    _ ≤ 21*z/t := hM
    _ = 21*(z/t) := by ring
    _ ≤ (422*((1/20)*(1-2/(t:ℝ))))*(z/t) := mul_le_mul_of_nonneg_right hcoef (div_nonneg hz (Nat.cast_nonneg t))
    _ = _ := by ring

/-- Numerical evaluation of the two finite error expressions at the limiting scalar bounds.
The high term can even be absorbed using just `u ≤ t*b`, without the sharper deficit estimate. -/
theorem scalar_coefficients (ht : 100000 ≤ t) {b u z : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hu : u ≤ (t:ℝ)*b) :
    complementBound t z b ((32/((t:ℝ)-2))*u) 0 (21*z/t) ≤ 1.111*b + 3290*z/t ∧
    8*secondBound t (21*z/t) + 4*(4*z)/t ≤ 3392*z/t := by
  have ht' : (100000:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  let α : ℝ := 32/((t:ℝ)-2)
  have hα : 0 ≤ α := div_nonneg (by norm_num) (by linarith)
  have hα' : α ≤ 1/3000 := (div_le_iff₀ (by linarith : (0:ℝ)<t-2)).2 (by linarith)
  have hhi : α*u/t ≤ (1/3000)*b := by
    calc
      _ ≤ α*((t:ℝ)*b)/t := by gcongr
      _ = α*b := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hα' hb
  have hB : (1600/1441)*(b+α*u/t+0) ≤ 1.111*b := by
    calc
      _ ≤ (1600/1441)*(b+(1/3000)*b+0) := by gcongr
      _ = ((1600/1441)*(1+1/3000))*b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hb
  have hM := secondBound_le_422 ht hz (le_refl (21*z/t))
  change complementBound t z b (α*u) 0 _ ≤ _ ∧ _
  unfold complementBound; constructor
  · rw [mul_div_assoc 1600, mul_div_assoc 3290]; rw [mul_div_assoc 422] at hM
    linarith only [hB, hM, div_nonneg hz ht0.le]
  · rw [show 4*(4*z)/(t:ℝ) = 16*(z/t) by ring, mul_div_assoc 3392]; rw [mul_div_assoc 422] at hM
    linarith only [hM]

/-- Uniform contraction coefficient after using `b² ≤ .502 z`, `b,z ≤ 1`.
The inequality is still proportional to `z`, including at a fixed cap. -/
theorem contraction_coeff (ht : 100000 ≤ t) {b z : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hbz : b^2 ≤ 0.502*z) :
    (1.111*b + 3290*z/t)^2 + 3392*z/t ≤ 0.727735352*z := by
  have ht' : (100000:ℝ) ≤ t := by exact_mod_cast ht
  have he : z/(t:ℝ) ≤ z/100000 := by gcongr
  rw [mul_div_assoc 3290, mul_div_assoc 3392]
  calc
    _ ≤ (1.111*b + 3290*(z/100000))^2 + 3392*(z/100000) := by gcongr
    _ ≤ _ := by nlinarith only [hbz, mul_le_mul_of_nonneg_right hb' hz, mul_le_mul_of_nonneg_right hz' hz]

open Filter Topology

/-- Limit form of f88 line 11. An upper bound in the hypotheses means an *eventual*
upper bound at every strictly larger threshold. No convergence or extra subsequence
is required for the high, variance, large-degree, or pool-distance statistics.
Prescriptions can depend on the graph and order. -/
theorem limit_surplusOne_le {ι : Type*} {F : Filter ι} [F.NeBot] {N : ι → ℕ}
    (G : (i : ι) → Graph (N i)) (hN : Tendsto N F atTop) (ht : 100000 ≤ t) {u b z : ℝ}
    (hdef : Tendsto (fun i ↦ deficit t (G i)) F (𝓝 u))
    (hbad : Tendsto (fun i ↦ bad t (G i)) F (𝓝 b))
    (hsur : Tendsto (fun i ↦ surplusOne t (G i)) F (𝓝 z))
    (hV : ∀ r > z, ∀ᶠ i in F, varDeg t (G i) ≤ r)
    (hW : ∀ r > 32/((t:ℝ)-2)*u, ∀ᶠ i in F, high t (G i) ≤ r)
    (hL : ∀ r > 4*z, ∀ᶠ i in F, largeDeg t (G i) ≤ r)
    (hM : ∀ r > 21*z/t, ∀ᶠ i in F, distMass t (G i) ≤ r)
    (hhelper : ∀ a c : (i : ι) → Fin (N i) → Fin (N i),
      Tendsto (fun i ↦ helperMass t (G i) (a i) (c i)) F (𝓝 0)) :
    z ≤ (1.111*b + 3290*z/t)^2 + 3392*z/t := by
  have hex (i : ι) : ∃ a c : Fin (N i) → Fin (N i), 3 ≤ N i → NearestTwo t (G i) a c := by
    by_cases hi : 3 ≤ N i
    · obtain ⟨a,c,h⟩ := exists_nearestTwo hi t (G i); exact ⟨a,c,fun _ ↦ h⟩
    · exact ⟨id,id,fun h ↦ (hi h).elim⟩
  choose a c hac using hex
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hn3 := hN.eventually_ge_atTop 3
  have hD : Tendsto (fun i ↦ diam t (N i)) F atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop ht0)
  have hdiag : Tendsto (fun i ↦ diagError t (G i)) F (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i ↦ by unfold diagError; positivity) ?_
      (hD.const_div_atTop (2+(z+1)/(t:ℝ)))
    filter_upwards [hn3, hV (z+1) (by linarith)] with i hi hvi
    apply (diagError_le (by omega) (by omega) (G i)).trans
    have hDn := (Dpos (t := t) (n := N i) (by omega) (by omega)).le
    gcongr
  let W : ℝ := 32/((t:ℝ)-2)*u
  let M : ℝ := 21*z/t
  let C (e : ℝ) := complementBound t (z+e) (b+e) (W+e) e (M+e)
  let K (e : ℝ) := (C e)^2 + (2*e + 8*secondBound t (M+e) + 4*(4*z+e)/t)
  have hK : Continuous K := by unfold K C complementBound secondBound; fun_prop
  have hlim : z ≤ K 0 := by
    apply ge_of_tendsto (hK.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with e he
    have he' : 0 < e := he
    apply le_of_tendsto hsur
    filter_upwards [hn3, hV (z+e) (by linarith), hW (W+e) (by dsimp [W]; linarith),
      hL (4*z+e) (by linarith), hM (M+e) (by dsimp [M]; linarith),
      hbad.eventually_le_const (by linarith : b < b+e), hdiag.eventually_le_const he',
      (hhelper a c).eventually_le_const he'] with i hi hvi hwi hli hmi hbi hei hhi
    have h := hac i hi
    have hc := complementBound_mono (by omega : 2 < t) hvi hbi hwi hei hmi
    have h0 := (show 0 ≤ (((goodSet t (G i) (c i))ᶜ.card : ℝ)/N i) by positivity).trans
      (goodSet_compl_le (by omega) (by omega) h)
    apply (surplusOne_le (by omega) (by omega) h).trans
    apply add_le_add (pow_le_pow_left₀ h0 hc 2)
    have hm := secondBound_mono (by omega : 2 < t) hmi
    gcongr
  have hb := ge_of_tendsto' hbad fun i ↦ by unfold bad avg2; positivity
  have hz := ge_of_tendsto' hsur fun i ↦ by unfold surplusOne avg2; positivity
  have hu := le_of_tendsto_of_tendsto' hdef (hbad.const_mul (t:ℝ)) (fun i ↦ deficit_le_t_bad t (G i))
  obtain ⟨hc,hm⟩ := scalar_coefficients ht hb hz hu
  have hC0 : 0 ≤ complementBound t z b W 0 M := by
    have hu0 := ge_of_tendsto' hdef fun i ↦ by unfold deficit avg2; positivity
    have ht2 : (2:ℝ) < t := by exact_mod_cast (show 2 < t by omega)
    have hden := second_denom_pos (by omega : 2 < t)
    dsimp [complementBound, secondBound, W, M]; positivity
  simpa only [K, C, add_zero, mul_zero, zero_add] using
    hlim.trans (show K 0 ≤ _ by
      simpa only [K,C,W,M,add_zero,mul_zero,zero_add] using add_le_add (pow_le_pow_left₀ hC0 hc 2) hm)

end Cap713.Stats.Helpers
