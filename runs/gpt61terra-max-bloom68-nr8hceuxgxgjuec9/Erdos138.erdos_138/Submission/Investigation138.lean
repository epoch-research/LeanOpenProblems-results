import Submission.Spec

/-!
# Verified auxiliary results for Erdős Problem 138

This file does not prove or disprove Erdős 138. It checks the interval and AP
semantics, proves finiteness of the guarantee set using the library's Hales-Jewett
and compactness theorems, and gives exact finite-coloring and dyadic criteria for
the superexponential limit. All results below are independent of the two
`sorry` declarations in `Submission.Spec`; their axioms can be audited with
`#print axioms`.
-/

open Nat Filter

namespace Erdos138Investigation

/-- Natural arithmetic progressions with positive difference have the intended set cardinality. -/
lemma ap_set (a d k : ℕ) (hd : 0 < d) :
    ((fun i : ℕ => a + i * d) '' (Finset.range k : Set ℕ)).IsAPOfLength k := by
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro i j hij
    apply Nat.eq_of_mul_eq_mul_right hd
    exact Nat.add_left_cancel hij
  refine ⟨a, d, ?_, ?_⟩
  · rw [ENat.card_coe_set_eq, hinj.encard_image]
    simpa only [Finset.card_range] using
      (Set.encard_coe_eq_coe_finsetCard (Finset.range k))
  · ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range, Set.mem_ofPred_eq,
      ENat.natCast_lt_natCast, nsmul_eq_mul, Nat.cast_id]
    constructor <;> rintro ⟨i, hi, he⟩ <;> exact ⟨i, hi, he⟩

/-- The guarantee predicate is upward-closed in the size of the interval. -/
lemma guarantee_upward {r k n N : ℕ} (hle : n ≤ N)
    (hn : n ∈ Erdos138.monoAP_guarantee_set r k) :
    N ∈ Erdos138.monoAP_guarantee_set r k := by
  intro C
  let inc : (Finset.Icc 1 n : Set ℕ) → (Finset.Icc 1 N : Set ℕ) := fun x =>
    ⟨x.val, by
      have hx := Finset.mem_Icc.mp x.property
      exact Finset.mem_Icc.mpr ⟨hx.1, hx.2.trans hle⟩⟩
  obtain ⟨c, ap, hap, hc⟩ := hn (C ∘ inc)
  refine ⟨c, inc '' ap, ?_, ?_⟩
  · simpa only [Set.image_image, Function.comp_def, inc] using hap
  · rintro _ ⟨x, hx, rfl⟩
    exact hc x hx

/-- Finitary van der Waerden, derived by compactness from mathlib's Hales-Jewett. -/
lemma guarantee_nonempty (r k : ℕ) : (Erdos138.monoAP_guarantee_set r k).Nonempty := by
  classical
  by_cases hr : r = 0
  · subst r
    refine ⟨1, ?_⟩
    intro C
    exact Fin.elim0 (C ⟨1, by simp⟩)
  let default : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  by_contra hnone
  have bad_exists (N : ℕ) : ∃ C : Finset.Icc 1 N → Fin r,
      ¬ContainsMonoAPofLength C k := by
    have notguar : N ∉ Erdos138.monoAP_guarantee_set r k := by
      intro h
      exact hnone ⟨N, h⟩
    simpa only [Erdos138.monoAP_guarantee_set, Set.mem_ofPred_eq, not_forall] using notguar
  choose bad hbad using bad_exists
  let g (t : Finset ℕ) (x : ℕ) : Fin r :=
    if hx : x ∈ Finset.Icc 1 (t.sup id) then bad _ ⟨x, hx⟩ else default
  obtain ⟨chi, hchi⟩ := Finset.rado_selection g
  obtain ⟨d, hd, b, c, hc⟩ := Combinatorics.exists_mono_homothetic_copy
    (Finset.range k) (fun n : ℕ => chi (n + 1))
  have hmono (i : ℕ) (hi : i < k) : chi (b + 1 + i * d) = c := by
    have h := hc i (Finset.mem_range.mpr hi)
    simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using h
  let s : Finset ℕ := (Finset.range k).image (fun i => b + 1 + i * d)
  obtain ⟨t, hst, hct⟩ := hchi s
  let N : ℕ := t.sup id
  have term_mem (i : ℕ) (hi : i < k) : b + 1 + i * d ∈ Finset.Icc 1 N := by
    have his : b + 1 + i * d ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have hin : b + 1 + i * d ∈ t := hst his
    have hle : b + 1 + i * d ≤ N := Finset.le_sup (f := id) hin
    exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  let f (i : Fin k) : Finset.Icc 1 N :=
    ⟨b + 1 + i.val * d, term_mem i.val i.isLt⟩
  let ap : Set (Finset.Icc 1 N) := Set.range f
  have himage : ((fun x : Finset.Icc 1 N => (x : ℕ)) '' ap) =
      ((fun i : ℕ => b + 1 + i * d) '' (Finset.range k : Set ℕ)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨f ⟨i, Finset.mem_range.mp hi⟩, ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩, rfl⟩
  apply hbad N
  refine ⟨c, ap, ?_, ?_⟩
  · change ((fun x : Finset.Icc 1 N => (x : ℕ)) '' ap).IsAPOfLength k
    rw [himage]
    exact ap_set _ _ _ hd
  · rintro _ ⟨i, rfl⟩
    have his : b + 1 + i.val * d ∈ s :=
      Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩
    have h := hct (b + 1 + i.val * d) his
    have hm := term_mem i.val i.isLt
    change b + 1 + i.val * d ∈ Finset.Icc 1 (t.sup id) at hm
    simp only [g] at h
    rw [dif_pos hm] at h
    change chi (b + 1 + i.val * d) = bad N (f i) at h
    exact h.symm.trans (hmono i.val i.isLt)

/-- A bad coloring supplies a rigorous lower bound, since the guarantee set is not empty. -/
lemma bad_coloring_lt {r k N : ℕ} (C : Finset.Icc 1 N → Fin r)
    (hC : ¬ContainsMonoAPofLength C k) : N < Erdos138.monoAPNumber r k := by
  have hm : Erdos138.monoAPNumber r k ∈ Erdos138.monoAP_guarantee_set r k :=
    Nat.sInf_mem (guarantee_nonempty r k)
  by_contra hn
  have h := guarantee_upward (Nat.le_of_not_gt hn) hm
  exact hC (h C)

lemma guarantee_iff {r k N : ℕ} :
    N ∈ Erdos138.monoAP_guarantee_set r k ↔ Erdos138.monoAPNumber r k ≤ N := by
  constructor
  · exact Nat.sInf_le
  · intro h
    exact guarantee_upward h (Nat.sInf_mem (guarantee_nonempty r k))

/-- A witnessed progression in [1,N] cannot have more than N points. -/
lemma mono_length_le {r k N : ℕ} (C : Finset.Icc 1 N → Fin r)
    (h : ContainsMonoAPofLength C k) : k ≤ N := by
  obtain ⟨c, ap, hap, hc⟩ := h
  have hsub : ((fun x => x.1) '' ap) ⊆ (Finset.Icc 1 N : Set ℕ) := by
    rintro x ⟨y, hy, rfl⟩
    exact y.2
  have hcard := Set.encard_le_encard hsub
  have hcard' : (k : ℕ∞) ≤ N := by
    calc
      (k : ℕ∞) = ((fun x => x.1) '' ap).encard := hap.card.symm
      _ ≤ (Finset.Icc 1 N : Set ℕ).encard := hcard
      _ = N := by simpa [Nat.card_Icc] using
        (Set.encard_coe_eq_coe_finsetCard (Finset.Icc 1 N))
  exact ENat.natCast_le_natCast.mp hcard'

lemma W_ge (k : ℕ) : k ≤ Erdos138.W k := by
  have hm : Erdos138.W k ∈ Erdos138.monoAP_guarantee_set 2 k :=
    Nat.sInf_mem (guarantee_nonempty 2 k)
  exact mono_length_le (fun _ => 0) (hm (fun _ => 0))

/-- Any initial segment of a monochromatic AP is again a monochromatic AP. -/
lemma mono_shorten {r N j k : ℕ} (C : Finset.Icc 1 N → Fin r)
    (hjk : j ≤ k) (h : ContainsMonoAPofLength C k) : ContainsMonoAPofLength C j := by
  classical
  obtain ⟨c, ap, ⟨a, d, hcard, heq⟩, hc⟩ := h
  have hsmall : ((fun i : ℕ => a + i * d) '' (Finset.range j : Set ℕ)).IsAPOfLength j := by
    by_cases hd : d = 0
    · have hsub : ((fun x => x.1) '' ap) ⊆ ({a} : Set ℕ) := by
        rw [heq]
        rintro x ⟨i, hi, rfl⟩
        simp [hd]
      have hle := Set.encard_le_encard hsub
      have hcard' : ((fun x => x.1) '' ap).encard = (k : ℕ∞) := hcard
      rw [hcard'] at hle
      have hk1 : k ≤ 1 := by
        have : (k : ℕ∞) ≤ (1 : ℕ∞) := by simpa using hle
        exact_mod_cast this
      have hj1 : j ≤ 1 := hjk.trans hk1
      interval_cases j
      · simp
      · simp [hd, Set.IsAPOfLength.one]
    · exact ap_set a d j (Nat.pos_of_ne_zero hd)
  let ap' : Set (Finset.Icc 1 N) :=
    {x | x ∈ ap ∧ ∃ i : ℕ, i < j ∧ x.val = a + i * d}
  have himage : ((fun x : Finset.Icc 1 N => (x : ℕ)) '' ap') =
      ((fun i : ℕ => a + i * d) '' (Finset.range j : Set ℕ)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, i, hi, hval⟩, rfl⟩
      exact ⟨i, Finset.mem_range.mpr hi, hval.symm⟩
    · rintro ⟨i, hi, rfl⟩
      have hik : i < k := (Finset.mem_range.mp hi).trans_le hjk
      have hit : (i : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hik
      have hm : a + i * d ∈ ((fun x => x.1) '' ap) := by
        rw [heq]
        exact ⟨i, hit, by simp⟩
      obtain ⟨y, hy, hval⟩ := hm
      exact ⟨y, ⟨hy, i, Finset.mem_range.mp hi, hval⟩, hval⟩
  refine ⟨c, ap', ?_, ?_⟩
  · change ((fun x : Finset.Icc 1 N => (x : ℕ)) '' ap').IsAPOfLength j
    rw [himage]
    exact hsmall
  · intro x hx
    exact hc x hx.1

lemma W_mono : Monotone Erdos138.W := by
  intro j k hjk
  have hmem : Erdos138.W k ∈ Erdos138.monoAP_guarantee_set 2 k :=
    Nat.sInf_mem (guarantee_nonempty 2 k)
  apply Nat.sInf_le
  intro C
  exact mono_shorten C hjk (hmem C)

/-- A cyclic template avoiding all short positive differences yields a long interval coloring. -/
lemma template_bound {q k : ℕ} (hk : 2 ≤ k) (χ : ℕ → Fin 2)
    (havoid : ∀ a d : ℕ, 0 < d → d < q →
      ∃ i : ℕ, i < k ∧ χ (a + i * d) ≠ χ a) :
    (k - 1) * q < Erdos138.W k := by
  let C : Finset.Icc 1 ((k - 1) * q) → Fin 2 := fun x => χ x.val
  apply bad_coloring_lt C
  intro h
  obtain ⟨c, ap, ⟨a, d, hcard, heq⟩, hc⟩ := h
  have hdpos : 0 < d := by
    by_contra hd
    have hd0 : d = 0 := by omega
    have hsub : ((fun x => x.1) '' ap) ⊆ ({a} : Set ℕ) := by
      rw [heq]
      rintro x ⟨i, hi, rfl⟩
      simp [hd0]
    have hle := Set.encard_le_encard hsub
    have hcard' : ((fun x => x.1) '' ap).encard = (k : ℕ∞) := hcard
    rw [hcard'] at hle
    have hk1 : k ≤ 1 := by
      have : (k : ℕ∞) ≤ (1 : ℕ∞) := by simpa using hle
      exact_mod_cast this
    omega
  have hterm (i : ℕ) (hi : i < k) : a + i * d ∈ ((fun x => x.1) '' ap) := by
    rw [heq]
    refine ⟨i, ?_, ?_⟩
    · exact_mod_cast hi
    · simp
  have hmem0 := hterm 0 (by omega)
  obtain ⟨x0, hx0, hval0⟩ := hmem0
  have hval0' : x0.val = a := by simpa using hval0
  have ha : 1 ≤ a := hval0' ▸ (Finset.mem_Icc.mp x0.property).1
  have hmem1 := hterm (k - 1) (by omega)
  obtain ⟨x1, hx1, hval1⟩ := hmem1
  have hN : a + (k - 1) * d ≤ (k - 1) * q := by
    exact hval1 ▸ (Finset.mem_Icc.mp x1.property).2
  have hdq : d < q := by
    by_contra hnot
    have hm : (k - 1) * q ≤ (k - 1) * d :=
      Nat.mul_le_mul_left _ (Nat.le_of_not_gt hnot)
    omega
  obtain ⟨i, hi, hneq⟩ := havoid a d hdpos hdq
  obtain ⟨xi, hxi, hvali⟩ := hterm i hi
  have hci := hc xi hxi
  have hc0 := hc x0 hx0
  change χ xi.val = c at hci
  change χ x0.val = c at hc0
  have heqcolor : χ (a + i * d) = χ a := by
    calc
      χ (a + i * d) = χ xi.val := congrArg χ hvali.symm
      _ = c := hci
      _ = χ x0.val := hc0.symm
      _ = χ a := congrArg χ hval0'
  exact hneq heqcolor

/-- Only finitely many starting residues and differences need checking for a periodic template. -/
lemma finite_cyclic_template_bound {q k : ℕ} (hq : 0 < q) (hk : 2 ≤ k) (χ : ℕ → Fin 2)
    (hperiod : Function.Periodic χ q)
    (hfinite : ∀ a < q, ∀ d, 0 < d → d < q →
      ∃ i : ℕ, i < k ∧ χ (a + i * d) ≠ χ a) :
    (k - 1) * q < Erdos138.W k := by
  apply template_bound hk χ
  intro a d hd hdq
  obtain ⟨i, hi, hne⟩ := hfinite (a % q) (Nat.mod_lt _ hq) d hd hdq
  refine ⟨i, hi, ?_⟩
  intro heq
  apply hne
  calc
    χ (a % q + i * d) = χ ((a % q + i * d) % q) := (hperiod.map_mod_nat _).symm
    _ = χ ((a + i * d) % q) := by rw [Nat.mod_add_mod]
    _ = χ (a + i * d) := hperiod.map_mod_nat _
    _ = χ a := heq
    _ = χ (a % q) := (hperiod.map_mod_nat a).symm

/-- A concrete seven-periodic cyclic certificate (the p = 3 field construction). -/
def periodSeven (n : ℕ) : Fin 2 :=
  if n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 then 1 else 0

lemma periodSeven_periodic : Function.Periodic periodSeven 7 := by
  intro n
  simp [periodSeven]

lemma periodSeven_avoids : ∀ a < 7, ∀ d, 0 < d → d < 7 →
    ∃ i : ℕ, i < 4 ∧ periodSeven (a + i * d) ≠ periodSeven a := by
  intro a ha d hd hd7
  interval_cases a <;> interval_cases d <;>
    first
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨3, by decide, by decide⟩

lemma W_four_gt_21 : 21 < Erdos138.W 4 := by
  simpa using finite_cyclic_template_bound (q := 7) (k := 4)
    (by decide) (by decide) periodSeven periodSeven_periodic periodSeven_avoids

lemma W_zero : Erdos138.W 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  intro C
  refine ⟨0, ∅, ?_, ?_⟩
  · simp
  · simp

lemma W_one : Erdos138.W 1 = 1 := by
  apply Nat.le_antisymm
  · apply Nat.sInf_le
    intro C
    let x : Finset.Icc 1 1 := ⟨1, by simp⟩
    refine ⟨C x, {x}, ?_, ?_⟩
    · change ((fun x : Finset.Icc 1 1 => (x : ℕ)) '' ({x} : Set _)).IsAPOfLength 1
      simp [Set.IsAPOfLength.one]
    · intro y hy
      have : y = x := by simpa using hy
      subst y
      rfl
  · exact W_ge 1

lemma injective_coloring_no_two {N : ℕ} (C : Finset.Icc 1 N → Fin 2)
    (hinj : Function.Injective C) : ¬ContainsMonoAPofLength C 2 := by
  rintro ⟨c, ap, hap, hcol⟩
  have hsub : ((fun x => x.1) '' ap).encard ≤ 1 := by
    apply Set.encard_le_one_iff.mpr
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    have : x = y := hinj ((hcol x hx).trans (hcol y hy).symm)
    exact congrArg Subtype.val this
  have hcard : ((fun x => x.1) '' ap).encard = 2 := hap.card
  rw [hcard] at hsub
  norm_num at hsub

lemma W_two : Erdos138.W 2 = 3 := by
  apply Nat.le_antisymm
  · apply Nat.sInf_le
    intro C
    have hcard : Fintype.card (Fin 2) < Fintype.card (Finset.Icc 1 3) := by
      rw [Fintype.card_fin, Fintype.card_coe, Nat.card_Icc]
      norm_num
    obtain ⟨x, y, hxy, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt C hcard
    have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    have hap : ({x.val, y.val} : Set ℕ).IsAPOfLength 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Nat.isAPOfLength_pair hlt
      · simpa [Set.pair_comm] using Nat.isAPOfLength_pair hgt
    refine ⟨C x, {x, y}, ?_, ?_⟩
    · change ((fun z : Finset.Icc 1 3 => (z : ℕ)) '' ({x, y} : Set _)).IsAPOfLength 2
      simpa only [Set.image_pair] using hap
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · rfl
      · have : z = y := Set.mem_singleton_iff.mp hz
        subst z
        exact hcol.symm
  · let C (x : Finset.Icc 1 2) : Fin 2 :=
      ⟨x.val - 1, by have hx := Finset.mem_Icc.mp x.property; omega⟩
    have hinj : Function.Injective C := by
      intro x y h
      apply Subtype.ext
      have hx := Finset.mem_Icc.mp x.property
      have hy := Finset.mem_Icc.mp y.property
      have hval := congrArg Fin.val h
      dsimp [C] at hval
      omega
    have hbad := bad_coloring_lt C (injective_coloring_no_two C hinj)
    exact hbad

lemma bad_coloring_iff {r k N : ℕ} :
    (∃ C : Finset.Icc 1 N → Fin r, ¬ContainsMonoAPofLength C k) ↔
      N < Erdos138.monoAPNumber r k := by
  classical
  constructor
  · rintro ⟨C, hC⟩
    exact bad_coloring_lt C hC
  · intro h
    by_contra hbad
    have hgood : N ∈ Erdos138.monoAP_guarantee_set r k := by
      intro C
      by_contra hC
      exact hbad ⟨C, hC⟩
    exact (Nat.not_le_of_gt h) (Nat.sInf_le hgood)

/-- Analytic reformulation, valid because `W k ≥ k`. -/
lemma root_iff_log :
    Tendsto (fun k : ℕ => (Erdos138.W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
    Tendsto (fun k : ℕ => Real.log (Erdos138.W k : ℝ) / (k : ℝ)) atTop atTop := by
  have heq : (fun k : ℕ => (Erdos138.W k : ℝ) ^ (1 / (k : ℝ))) =ᶠ[atTop]
      (fun k : ℕ => Real.exp (Real.log (Erdos138.W k : ℝ) / (k : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    have hW : (0 : ℝ) < Erdos138.W k := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < k) (W_ge k))
    rw [Real.rpow_def_of_pos hW]
    simp only [div_eq_mul_inv, one_mul]
  rw [Filter.tendsto_congr' heq, Real.tendsto_exp_comp_atTop]

lemma root_iff_eventual_powers :
    Tendsto (fun k : ℕ => (Erdos138.W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
    ∀ A : ℕ, ∀ᶠ k : ℕ in atTop, A ^ k ≤ Erdos138.W k := by
  constructor
  · intro h A
    filter_upwards [h.eventually_ge_atTop (A : ℝ), Filter.eventually_ge_atTop (1 : ℕ)]
      with k hk hk1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hb : (A : ℝ) ^ (k : ℝ) ≤ (Erdos138.W k : ℝ) :=
      (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hkpos).mp
        (by simpa only [one_div] using hk)
    have hb' : (A : ℝ) ^ k ≤ (Erdos138.W k : ℝ) := by simpa only [Real.rpow_natCast] using hb
    exact_mod_cast hb'
  · intro h
    apply Filter.tendsto_atTop.mpr
    intro x
    obtain ⟨A, hA⟩ := exists_nat_ge x
    filter_upwards [h A, Filter.eventually_ge_atTop (1 : ℕ)] with k hk hk1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hb' : (A : ℝ) ^ k ≤ (Erdos138.W k : ℝ) := by exact_mod_cast hk
    have hb : (A : ℝ) ^ (k : ℝ) ≤ (Erdos138.W k : ℝ) := by simpa only [Real.rpow_natCast] using hb'
    have hh := (Real.le_rpow_inv_iff_of_pos (by positivity : (0 : ℝ) ≤ A)
      (by positivity : (0 : ℝ) ≤ Erdos138.W k) hkpos).mpr hb
    exact hA.trans (by simpa only [one_div] using hh)

/-- Exact finite construction target equivalent to the original limit. -/
lemma root_iff_eventual_bad_coloring :
    Tendsto (fun k : ℕ => (Erdos138.W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
    ∀ A : ℕ, ∀ᶠ k : ℕ in atTop,
      ∃ C : Finset.Icc 1 (A ^ k) → Fin 2, ¬ContainsMonoAPofLength C k := by
  rw [root_iff_eventual_powers]
  constructor
  · intro h A
    filter_upwards [h (A + 1), Filter.eventually_ge_atTop (1 : ℕ)] with k hk hk1
    have hlt : A ^ k < (A + 1) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    exact bad_coloring_iff.mpr (hlt.trans_le hk)
  · intro h A
    filter_upwards [h A] with k hk
    have hlt := bad_coloring_iff.mp hk
    exact Nat.le_of_lt hlt

/-- Equivalent dyadic construction criterion. The squared base bridges the gaps. -/
lemma root_iff_dyadic_bad_coloring :
    Tendsto (fun k : ℕ => (Erdos138.W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
    ∀ A : ℕ, ∀ᶠ m : ℕ in atTop,
      ∃ C : Finset.Icc 1 (A ^ (2 ^ m)) → Fin 2, ¬ContainsMonoAPofLength C (2 ^ m) := by
  constructor
  · intro h A
    have hbad := root_iff_eventual_bad_coloring.mp h A
    have ht : Tendsto (fun m : ℕ => (2 : ℕ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact ht.eventually hbad
  · intro h
    apply root_iff_eventual_powers.mpr
    intro A
    obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp (h ((A + 1) ^ 2))
    apply Filter.eventually_atTop.mpr
    refine ⟨2 ^ m0, fun k hk => ?_⟩
    have hkpos : k ≠ 0 := by
      have hp : 0 < (2 : ℕ) ^ m0 := by positivity
      omega
    let m := Nat.log 2 k
    have hmge : m0 ≤ m := Nat.le_log_of_pow_le Nat.one_lt_two hk
    obtain ⟨C, hC⟩ := hm0 m hmge
    have hb : ((A + 1) ^ 2) ^ (2 ^ m) < Erdos138.W (2 ^ m) := bad_coloring_lt C hC
    have hlo : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hkpos
    have hhi : k ≤ 2 * 2 ^ m := by
      have hh := Nat.lt_pow_succ_log_self Nat.one_lt_two k
      rw [Nat.pow_succ] at hh
      change k < 2 ^ m * 2 at hh
      omega
    calc
      A ^ k ≤ (A + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ A) k
      _ ≤ (A + 1) ^ (2 * 2 ^ m) := Nat.pow_le_pow_right (Nat.zero_lt_succ A) hhi
      _ = ((A + 1) ^ 2) ^ (2 ^ m) := pow_mul _ _ _
      _ ≤ Erdos138.W (2 ^ m) := Nat.le_of_lt hb
      _ ≤ Erdos138.W k := W_mono hlo

/-- A finite-cyclic construction on dyadic lengths is sufficient for Erdős 138. -/
lemma root_of_finite_cyclic_templates
    (h : ∀ A : ℕ, ∀ᶠ m : ℕ in atTop,
      ∃ q : ℕ, A ^ (2 ^ m) ≤ q ∧ 0 < q ∧
        ∃ χ : ℕ → Fin 2, Function.Periodic χ q ∧
          ∀ a < q, ∀ d, 0 < d → d < q →
            ∃ i : ℕ, i < 2 ^ m ∧ χ (a + i * d) ≠ χ a) :
    Tendsto (fun k : ℕ => (Erdos138.W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop := by
  apply root_iff_dyadic_bad_coloring.mpr
  intro A
  filter_upwards [h A, Filter.eventually_ge_atTop (1 : ℕ)] with m hm hm1
  obtain ⟨q, hq, hqpos, χ, hperiod, hfinite⟩ := hm
  have hk : 2 ≤ 2 ^ m := by
    have hh := Nat.pow_le_pow_right (n := 2) (by norm_num) hm1
    simpa using hh
  have hb := finite_cyclic_template_bound hqpos hk χ hperiod hfinite
  have hmul : q ≤ (2 ^ m - 1) * q := by
    have hh : 1 ≤ 2 ^ m - 1 := by omega
    simpa using Nat.mul_le_mul_right q hh
  exact bad_coloring_iff.mpr ((hq.trans hmul).trans_lt hb)

end Erdos138Investigation
