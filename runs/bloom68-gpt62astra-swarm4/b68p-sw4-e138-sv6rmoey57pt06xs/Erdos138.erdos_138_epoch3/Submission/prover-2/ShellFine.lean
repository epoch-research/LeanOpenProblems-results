import Mathlib

/-!
# A sparse final flip table

A schedule pairs the bits from the old table with the addresses read from the
new table. Each new address may be read twice in a schedule. The proofs count
uniform tables `f : ι → Fin D`, declaring a flip exactly when `f i = z` for one
distinguished symbol `z`. All probabilities below are just `Finset.dens`.
-/
namespace SC138

open Finset

/-- A physical schedule, or a template for one: old bits and correction addresses. -/
abbrev FineSchedule (k : ℕ) (ι : Type*) := (Fin k → Bool) × (Fin k → ι)

/-- Both old bits occur in at least an eighth of the positions (no rounding loss). -/
def fineBalanced {k : ℕ} (old : Fin k → Bool) : Prop :=
  ∀ b : Bool, k ≤ 8 * (univ.filter fun t => old t = b).card

/-- No correction address is read more than twice. -/
def fineReadTwo {ι : Type*} [DecidableEq ι] {k : ℕ} (addr : Fin k → ι) : Prop :=
  ∀ i, (univ.filter fun t => addr t = i).card ≤ 2

/-- Explicit witnesses of nonconstancy of the corrected schedule. -/
def fineNonmono {ι : Type*} {k : ℕ} (T : ι → Bool) (w : FineSchedule k ι) : Prop :=
  ∃ s t : Fin k, Bool.xor (w.1 s) (T (w.2 s)) ≠ Bool.xor (w.1 t) (T (w.2 t))

/-- A union bound for finite uniform choices, written with a real upper bound. -/
private lemma fine_biUnion_bound {α Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (s : Finset α) (E : α → Finset Ω) (p : ℝ) (h : ∀ a ∈ s, ((E a).dens : ℝ) ≤ p) :
    ((s.biUnion E).dens : ℝ) ≤ s.card * p := calc
  _ ≤ ∑ a ∈ s, ((E a).dens : ℝ) := by exact_mod_cast dens_biUnion_le (s := s) (t := E)
  _ ≤ ∑ _a ∈ s, p := sum_le_sum h
  _ = _ := by simp

section Bounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k D : ℕ}

/-- Tables meeting a separate constraint at each coordinate in `s`. -/
private def fineBox (s : Finset ι) (a : ι → Finset (Fin D)) : Finset (ι → Fin D) :=
  Fintype.piFinset fun i => if i ∈ s then a i else univ

private lemma fine_mem_box {s : Finset ι} {a : ι → Finset (Fin D)} {f : ι → Fin D} :
    f ∈ fineBox s a ↔ ∀ i ∈ s, f i ∈ a i := by
  rw [fineBox, Fintype.mem_piFinset]
  constructor
  · intro h i hi; simpa [hi] using h i
  · intro h i; by_cases hi : i ∈ s <;> simp [hi, h]

/-- Product counting, including the unconstrained coordinates. -/
private lemma fine_box_bound (s : Finset ι) (a : ι → Finset (Fin D)) (p : ℝ)
    (hD : 0 < D) (h : ∀ i ∈ s, ((a i).card : ℝ) / D ≤ p) :
    ((fineBox s a).dens : ℝ) ≤ p ^ s.card := by
  have hn : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  calc
    _ = ∏ i, (((if i ∈ s then a i else univ).card : ℝ) / D) := by
      simp [fineBox, nnratCast_dens, prod_div_distrib]
    _ = ∏ i, (if i ∈ s then ((a i).card : ℝ) / D else 1) := by
      apply prod_congr rfl; intro i _; by_cases hi : i ∈ s <;> simp [hi, hn]
    _ = ∏ i ∈ s, ((a i).card : ℝ) / D := Fintype.prod_ite_mem ..
    _ ≤ ∏ _i ∈ s, p := prod_le_prod (fun _ _ => by positivity) h
    _ = _ := by simp

omit [Fintype ι] in
/-- Even on a subset of times, the number of distinct addresses is at least half
of the number of times. This does not assume the two occurrences are consecutive. -/
theorem fine_card_le_twice_image (addr : Fin k → ι) (hm : fineReadTwo addr)
    (s : Finset (Fin k)) : s.card ≤ 2 * (s.image addr).card := calc
  _ = ∑ i ∈ s.image addr, (s.filter fun t => addr t = i).card := card_eq_sum_card_image addr s
  _ ≤ ∑ _i ∈ s.image addr, 2 := sum_le_sum fun i _ =>
    (card_le_card (filter_subset_filter _ (s.subset_univ))).trans (hm i)
  _ = _ := by simp [Nat.mul_comm]

/-- The event that at least one eighth of the *times* flip. -/
def fineHeavy (addr : Fin k → ι) (z : Fin D) : Finset (ι → Fin D) :=
  univ.filter fun f => k ≤ 8 * (univ.filter fun t => f (addr t) = z).card

/-- There are at most `2^k` candidate time sets. For each large one, at least
`k/16` distinct addresses must all select the distinguished symbol. -/
theorem fine_heavy_flip_bound (addr : Fin k → ι) (hm : fineReadTwo addr)
    (z : Fin D) (hD : 2 ≤ D) :
    ((fineHeavy addr z).dens : ℝ) ≤ 2^k * (1 / (D : ℝ))^(k/16) := by
  classical
  let S := (univ : Finset (Finset (Fin k))).filter fun s => k ≤ 8 * s.card
  let E := fun s : Finset (Fin k) => fineBox (s.image addr) (fun _ => {z})
  have hc : fineHeavy addr z ⊆ S.biUnion E := by
    intro f hf
    let s := univ.filter fun t => f (addr t) = z
    refine mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩, ?_⟩
    apply fine_mem_box.mpr
    intro i hi; obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
    exact mem_singleton.mpr (mem_filter.mp ht).2
  have hD' : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have h1 : 1 / (D : ℝ) ≤ 1 := (div_le_one hD').mpr (by exact_mod_cast (show 1 ≤ D by omega))
  have he (s : Finset (Fin k)) (hs : s ∈ S) : ((E s).dens : ℝ) ≤ (1 / (D : ℝ))^(k/16) := by
    have hsize := (mem_filter.mp hs).2
    have himg := fine_card_le_twice_image addr hm s
    exact (fine_box_bound _ _ _ (by omega) (fun _ _ => by simp)).trans
      (pow_le_pow_of_le_one (by positivity) h1 (by omega))
  have hS : S.card ≤ 2^k := by simpa using (card_le_univ S)
  calc
    _ ≤ ((S.biUnion E).dens : ℝ) := by exact_mod_cast dens_le_dens hc
    _ ≤ S.card * (1 / (D : ℝ))^(k/16) := fine_biUnion_bound S E _ he
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)

/-- Tables on which the corrected word is constantly `b`. -/
def fineMonoBit (w : FineSchedule k ι) (z : Fin D) (b : Bool) : Finset (ι → Fin D) :=
  univ.filter fun f => ∀ t, Bool.xor (w.1 t) (decide (f (w.2 t) = z)) = b

private lemma fine_xor_condition {old b : Bool} {x z : Fin D} :
    Bool.xor old (decide (x = z)) = b ↔ (if old = b then x ≠ z else x = z) := by
  by_cases e : x = z <;> cases old <;> cases b <;> simp [e]

/-- On each distinct address, even a *single* representative time forces either
one symbol or all but one. Conflicting repeated reads can only decrease the count. -/
theorem fine_mono_bit_bound (w : FineSchedule k ι) (hm : fineReadTwo w.2)
    (z : Fin D) (hD : 2 ≤ D) (b : Bool) :
    ((fineMonoBit w z b).dens : ℝ) ≤ (1 - 1 / (D : ℝ))^(k/2) := by
  classical
  let s := univ.image w.2
  let A (i : ι) := (univ : Finset (Fin D)).filter fun x =>
    ∀ t, w.2 t = i → Bool.xor (w.1 t) (decide (x = z)) = b
  have hc : fineMonoBit w z b ⊆ fineBox s A := by
    intro f hf; apply fine_mem_box.mpr; intro i _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro t ht; subst i; exact (mem_filter.mp hf).2 t
  have hD' : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have ha (i : ι) (hi : i ∈ s) : ((A i).card : ℝ) / D ≤ 1 - 1 / (D : ℝ) := by
    obtain ⟨t, _, ht⟩ := mem_image.mp hi
    have hforce (x : Fin D) (hx : x ∈ A i) := fine_xor_condition.mp ((mem_filter.mp hx).2 t ht)
    have hlt : (A i).card < D := by
      by_cases eq : w.1 t = b
      · have hs : A i ⊆ univ.erase z := by
          intro x hx; exact mem_erase.mpr ⟨by simpa [eq] using hforce x hx, mem_univ _⟩
        have hh := card_le_card hs
        rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin] at hh
        omega
      · have hs : A i ⊆ {z} := by
          intro x hx; exact mem_singleton.mpr (by simpa [eq] using hforce x hx)
        have hh := card_le_card hs
        rw [card_singleton] at hh
        omega
    have hh : ((A i).card : ℝ) + 1 ≤ D := by exact_mod_cast hlt
    apply (div_le_iff₀ hD').mpr
    rw [sub_mul, one_mul, one_div_mul_cancel hD'.ne']; linarith only [hh]
  have h1 : 1 / (D : ℝ) ≤ 1 := (div_le_one hD').mpr (by exact_mod_cast (show 1 ≤ D by omega))
  have hsize : k ≤ 2*s.card := by simpa [s] using fine_card_le_twice_image w.2 hm univ
  calc
    _ ≤ ((fineBox s A).dens : ℝ) := by exact_mod_cast dens_le_dens hc
    _ ≤ (1 - 1 / (D : ℝ))^s.card := fine_box_bound s A _ (by omega) ha
    _ ≤ _ := pow_le_pow_of_le_one (sub_nonneg.mpr h1) (sub_le_self _ (by positivity))
      (by omega)

/-- The monochromatic event is the union of the two constant-output events. -/
def fineMono (w : FineSchedule k ι) (z : Fin D) : Finset (ι → Fin D) :=
  (univ : Finset Bool).biUnion (fineMonoBit w z)

/-- No balance condition on the old schedule is needed for the slow bound. -/
theorem fine_mono_bound (w : FineSchedule k ι) (hm : fineReadTwo w.2)
    (z : Fin D) (hD : 2 ≤ D) :
    ((fineMono w z).dens : ℝ) ≤ 2 * (1 - 1 / (D : ℝ))^(k/2) := by
  simpa [fineMono] using fine_biUnion_bound (univ : Finset Bool) (fineMonoBit w z) _
    (fun b _ => fine_mono_bit_bound w hm z hD b)

end Bounds

/-- Fewer than an eighth of the positions flip, so each old color has an
unchanged witness. This part does not need any bound on address multiplicities. -/
theorem fine_preserved_of_few {ι : Type*} {k : ℕ} (T : ι → Bool) (w : FineSchedule k ι)
    (hbal : fineBalanced w.1)
    (hfew : 8 * (univ.filter fun t => T (w.2 t) = true).card < k) : fineNonmono T w := by
  have h (b : Bool) : ∃ t : Fin k, Bool.xor (w.1 t) (T (w.2 t)) = b := by
    have hcard : (univ.filter fun t => T (w.2 t) = true).card <
        (univ.filter fun t => w.1 t = b).card := by have := hbal b; omega
    obtain ⟨t, ht, hn⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hfalse : T (w.2 t) = false := Bool.eq_false_of_not_eq_true
      (fun he => hn (mem_filter.mpr ⟨mem_univ _, he⟩))
    exact ⟨t, by rw [hfalse, Bool.xor_false]; exact (mem_filter.mp ht).2⟩
  obtain ⟨s, hs⟩ := h false
  obtain ⟨t, ht⟩ := h true
  exact ⟨s, t, by rw [hs, ht]; decide⟩

section Selection
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k D M J : ℕ}

/-- A single sparse correction table: few positions flip on every physical
schedule and every designated slow schedule is nonmonochromatic after XOR.
`slow` need not be a subfamily of `W`; only `W ∩ slow` is tested for monochromaticity. -/
theorem fine_sparse_table (W slow : Finset (FineSchedule k ι))
    (hm : ∀ w ∈ W, fineReadTwo w.2) (hM : W.card ≤ M) (hJ : slow.card ≤ J) (hD : 2 ≤ D)
    (hbudget : (M : ℝ) * 2^k * (1 / (D : ℝ))^(k/16) +
      2 * (J : ℝ) * (1 - 1 / (D : ℝ))^(k/2) < 1) :
    ∃ T : ι → Bool, (∀ w ∈ W, 8 * (univ.filter fun t => T (w.2 t) = true).card < k) ∧
      ∀ w ∈ W ∩ slow, fineNonmono T w := by
  classical
  let _ : NeZero D := ⟨by omega⟩
  let z := (0 : Fin D)
  let H := W.biUnion fun w => fineHeavy w.2 z
  let B := (W ∩ slow).biUnion fun w => fineMono w z
  let p : ℝ := 2^k * (1 / (D : ℝ))^(k/16)
  let q : ℝ := 2 * (1 - 1 / (D : ℝ))^(k/2)
  have hH : (H.dens : ℝ) ≤ W.card * p := fine_biUnion_bound W _ p
    (fun w hw => fine_heavy_flip_bound w.2 (hm w hw) z hD)
  have hB : (B.dens : ℝ) ≤ (W ∩ slow).card * q := fine_biUnion_bound (W ∩ slow) _ q
    (fun w hw => fine_mono_bound w (hm w (mem_inter.mp hw).1) z hD)
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hq0 : 0 ≤ 1 - 1 / (D : ℝ) := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hd1)).mpr hd1)
  have hc : (W ∩ slow).card ≤ J := (card_le_card inter_subset_right).trans hJ
  have hu : ((H ∪ B).dens : ℝ) < 1 := calc
    _ ≤ (H.dens : ℝ) + B.dens := by exact_mod_cast dens_union_le H B
    _ ≤ W.card * p + (W ∩ slow).card * q := add_le_add hH hB
    _ ≤ M * p + J * q := add_le_add
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by dsimp [p]; positivity))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by dsimp [q]; positivity))
    _ = _ := by dsimp only [p, q]; ring
    _ < 1 := hbudget
  obtain ⟨f, hf⟩ : ∃ f : ι → Fin D, f ∉ H ∪ B := by
    by_contra! hall
    simp [eq_univ_of_forall hall] at hu
  let T : ι → Bool := fun i => decide (f i = z)
  refine ⟨T, ?_, ?_⟩
  · intro w hw
    have hh : f ∉ fineHeavy w.2 z := fun h =>
      hf (mem_union_left B (mem_biUnion.mpr ⟨w, hw, h⟩))
    have hn : ¬ k ≤ 8 * (univ.filter fun t => f (w.2 t) = z).card := fun h =>
      hh (mem_filter.mpr ⟨mem_univ _, h⟩)
    simpa [T] using lt_of_not_ge hn
  · intro w hw
    have hh : f ∉ fineMono w z := fun h =>
      hf (mem_union_right H (mem_biUnion.mpr ⟨w, hw, h⟩))
    have hn (b : Bool) : ¬ ∀ t, Bool.xor (w.1 t) (T (w.2 t)) = b := fun h =>
      hh (mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    obtain ⟨s, hs⟩ := not_forall.mp (hn true)
    obtain ⟨t, ht⟩ := not_forall.mp (hn false)
    exact ⟨s, t, by rw [Bool.eq_false_of_not_eq_true hs, Bool.eq_true_of_not_eq_false ht]; decide⟩

/-- Final flip selection on paired schedules. Only nonexceptional words need
the old balance hypothesis; the cardinal bounds may be upper bounds. -/
theorem fine_flip_selection (W slow : Finset (FineSchedule k ι))
    (hm : ∀ w ∈ W, fineReadTwo w.2)
    (hg : ∀ w ∈ W, w ∉ slow → fineBalanced w.1)
    (hM : W.card ≤ M) (hJ : slow.card ≤ J) (hD : 2 ≤ D)
    (hbudget : (M : ℝ) * 2^k * (1 / (D : ℝ))^(k/16) +
      2 * (J : ℝ) * (1 - 1 / (D : ℝ))^(k/2) < 1) :
    ∃ T : ι → Bool, ∀ w ∈ W, fineNonmono T w := by
  obtain ⟨T, hcap, hslow⟩ := fine_sparse_table W slow hm hM hJ hD hbudget
  refine ⟨T, fun w hw => ?_⟩
  by_cases hs : w ∈ slow
  · exact hslow w (mem_inter.mpr ⟨hw, hs⟩)
  · exact fine_preserved_of_few T w (hg w hw hs) (hcap w hw)

/-- List interface: physical schedules and designated exceptional templates can
be supplied with repetitions. A length bound suffices for each list. -/
theorem fine_flip_selection_list (W slow : List (FineSchedule k ι))
    (hm : ∀ w ∈ W, fineReadTwo w.2)
    (hg : ∀ w ∈ W, w ∉ slow → fineBalanced w.1)
    (hM : W.length ≤ M) (hJ : slow.length ≤ J) (hD : 2 ≤ D)
    (hbudget : (M : ℝ) * 2^k * (1 / (D : ℝ))^(k/16) +
      2 * (J : ℝ) * (1 - 1 / (D : ℝ))^(k/2) < 1) :
    ∃ T : ι → Bool, ∀ w ∈ W, fineNonmono T w := by
  obtain ⟨T, hT⟩ := fine_flip_selection W.toFinset slow.toFinset
    (fun w hw => hm w (List.mem_toFinset.mp hw))
    (fun w hw hs => hg w (List.mem_toFinset.mp hw) (fun h => hs (List.mem_toFinset.mpr h)))
    (W.toFinset_card_le.trans hM) (slow.toFinset_card_le.trans hJ) hD hbudget
  exact ⟨T, fun w hw => hT w (List.mem_toFinset.mpr hw)⟩

end Selection
end SC138
