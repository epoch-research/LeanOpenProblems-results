import Submission.CutBase

/-! # Sampling a central arrangement

We count ordered samples with replacement. A bad event is tested by first
reading some coordinates and then requiring *every* remaining coordinate to
belong to a small set determined by the coordinates read. This handles both
dependence of a subfamily and failure to hit the forms crossing a cone.
-/

namespace Erdos1083.Cut
open Finset Module Filter

section Counting

variable {A : Type} {m : ℕ}

private noncomputable def bad (Y : Finset A) (S : Finset (Fin m))
    (B : (Fin m → A) → Finset A) : Finset (Fin m → Y) := by
  classical
  exact univ.filter fun a => ∀ i ∉ S, (a i).val ∈ B (fun j => (a j).val)

private theorem mem_bad {Y : Finset A} {S : Finset (Fin m)} {B : (Fin m → A) → Finset A}
    {a : Fin m → Y} :
    a ∈ bad Y S B ↔ ∀ i ∉ S, (a i).val ∈ B (fun j => (a j).val) := by
  classical
  simp [bad]

/-- For each fixed assignment to `S`, inject the fiber into the set of
assignments to the complement taking values in `B`. -/
private theorem bad_card [Zero A] (Y : Finset A) (S : Finset (Fin m))
    (B : (Fin m → A) → Finset A) (p : ℝ)
    (hdep : ∀ f g, (∀ i ∈ S, f i = g i) → B f = B g)
    (hb : ∀ f, ((B f).card : ℝ) ≤ p * Y.card) :
    ((bad Y S B).card : ℝ) ≤ (Y.card : ℝ) ^ m * p ^ (m - S.card) := by
  classical
  let r : (Fin m → Y) → S → Y := fun a i => a i
  have fiber (g : S → Y) :
      (#{a ∈ bad Y S B | r a = g} : ℝ) ≤ (p * Y.card) ^ (m - S.card) := by
    let t := {a ∈ bad Y S B | r a = g}
    let f : Fin m → A := fun i => if h : i ∈ S then (g ⟨i, h⟩).val else 0
    have hmem (a : t) (i : ↥(Sᶜ)) : (a.val i).val ∈ B f := by
      obtain ⟨hbad, hr⟩ := mem_filter.mp a.property
      have he : B (fun j => (a.val j).val) = B f := by
        apply hdep
        intro j hj
        simp only [f, dif_pos hj]
        exact congrArg Subtype.val (congrFun hr ⟨j, hj⟩)
      rw [← he]
      exact mem_bad.mp hbad i (mem_compl.mp i.property)
    let e : t → ↥(Sᶜ) → ↥(B f) := fun a i => ⟨(a.val i).val, hmem a i⟩
    have hinj : Function.Injective e := by
      intro a b he
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ S
      · have hr : r a.val = r b.val := (mem_filter.mp a.property).2.trans
          (mem_filter.mp b.property).2.symm
        exact congrFun hr ⟨i, hi⟩
      · exact Subtype.ext (congrArg (fun z : ↥(B f) => z.val)
          (congrFun he ⟨i, mem_compl.mpr hi⟩))
    have hc := Fintype.card_le_of_injective e hinj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      card_compl, Fintype.card_fin] at hc
    calc
      (t.card : ℝ) ≤ ((B f).card : ℝ) ^ (m - S.card) := by exact_mod_cast hc
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hb f) _
  have hr : Set.MapsTo r (↑(bad Y S B)) (↑(univ : Finset (S → Y))) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hr, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ fun g _ => fiber g).trans_eq ?_
  rw [nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Nat.cast_pow, mul_pow, mul_comm (p ^ _), ← mul_assoc, ← pow_add,
    Nat.add_sub_of_le (show S.card ≤ m by simpa using card_le_univ S)]

private theorem union_bound {I X : Type} [Fintype I] [DecidableEq X]
    (F : I → Finset X) (b : ℝ) (h : ∀ i, ((F i).card : ℝ) ≤ b) :
    ((univ.biUnion F).card : ℝ) ≤ Fintype.card I * b := by
  calc
    _ ≤ ((∑ i, (F i).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      simpa only [nsmul_eq_mul, card_univ] using
        sum_le_card_nsmul univ (fun i => ((F i).card : ℝ)) b fun i _ => h i

/-- Union bound for the two types of bad events. -/
private theorem avoid_both {I J : Type} [Fintype I] [Fintype J] (Y : Finset A)
    (hY : Y.Nonempty) (F : I → Finset (Fin m → Y)) (G : J → Finset (Fin m → Y))
    (p q : ℝ) (hF : ∀ i, ((F i).card : ℝ) ≤ (Y.card : ℝ) ^ m * p)
    (hG : ∀ j, ((G j).card : ℝ) ≤ (Y.card : ℝ) ^ m * q)
    (h : (Fintype.card I : ℝ) * p + Fintype.card J * q < 1) :
    ∃ a : Fin m → Y, (∀ i, a ∉ F i) ∧ ∀ j, a ∉ G j := by
  classical
  have hpos : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  have hlt : ((univ.biUnion F ∪ univ.biUnion G).card : ℝ) <
      ((univ : Finset (Fin m → Y)).card : ℝ) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ ↑((univ.biUnion F).card + (univ.biUnion G).card) :=
        Nat.cast_le.mpr (card_union_le _ _)
      _ ≤ Fintype.card I * ((Y.card : ℝ) ^ m * p) +
          Fintype.card J * ((Y.card : ℝ) ^ m * q) := by
        rw [Nat.cast_add]
        exact add_le_add (union_bound F _ hF) (union_bound G _ hG)
      _ = (Y.card : ℝ) ^ m * (Fintype.card I * p + Fintype.card J * q) := by ring
      _ < _ := mul_lt_of_lt_one_right (pow_pos hpos _) h
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hlt)
  exact ⟨a, fun i hi => ha (mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)),
    fun j hj => ha (mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩))⟩

end Counting

variable {E : Type} [AddCommGroup E] [Module ℝ E] {n m : ℕ}

private noncomputable def formSpan (S : Finset (Fin m)) (f : Fin m → Dual ℝ E) :=
  Submodule.span ℝ (Set.range (fun i : S => f i))

private theorem formSpan_congr {S : Finset (Fin m)} {f g : Fin m → Dual ℝ E}
    (h : ∀ i ∈ S, f i = g i) : formSpan S f = formSpan S g := by
  have he : (fun i : S => f i) = (fun i : S => g i) := funext fun i => h i i.property
  rw [formSpan, formSpan, he]

/-- A fixed nonzero common zero of the forms in `W`, when one exists. -/
private noncomputable def pick (W : Submodule ℝ (Dual ℝ E)) : E := by
  classical
  exact if h : W.dualCoannihilator ≠ ⊥ then
    (Submodule.exists_mem_ne_zero_of_ne_bot h).choose else 0

private theorem pick_spec [FiniteDimensional ℝ E] {W : Submodule ℝ (Dual ℝ E)}
    (h : finrank ℝ W < finrank ℝ E) : pick W ∈ W.dualCoannihilator ∧ pick W ≠ 0 := by
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  have hne : W.dualCoannihilator ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  rw [pick, dif_pos hne]
  exact (Submodule.exists_mem_ne_zero_of_ne_bot hne).choose_spec

section GeneralPosition

private abbrev GPIndex (m : ℕ) := Fin m × Finset (Fin m)

private noncomputable def through (Y : Finset (Dual ℝ E)) (x : E) : Finset (Dual ℝ E) := by
  classical exact if x = 0 then ∅ else Y.filter (fun y => y x = 0)

/-- Read everything except coordinate `i`, test that coordinate against a
common zero of the forms at `T.erase i`. -/
private noncomputable def gpFail (Y : Finset (Dual ℝ E)) (u : GPIndex m) :=
  bad Y (univ.erase u.1) fun f => through Y (pick (formSpan (u.2.erase u.1) f))

private theorem gpFail_card (hm : 0 < m) {η : ℝ} (hη : 0 < η) (Y : Finset (Dual ℝ E))
    (h : ∀ x : E, x ≠ 0 → ((Y.filter fun y => y x = 0).card : ℝ) ≤ η * Y.card)
    (u : GPIndex m) : ((gpFail Y u).card : ℝ) ≤ (Y.card : ℝ) ^ m * η := by
  classical
  unfold gpFail
  refine (bad_card _ _ _ η ?_ ?_).trans_eq ?_
  · intro f g hfg
    have he : formSpan (u.2.erase u.1) f = formSpan (u.2.erase u.1) g := by
      apply formSpan_congr
      intro i hi
      exact hfg i (mem_erase.mpr ⟨(mem_erase.mp hi).1, mem_univ _⟩)
    rw [he]
  · intro f
    unfold through
    split
    · rw [card_empty, Nat.cast_zero]
      positivity
    · exact h _ ‹_›
  · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      show m - (m - 1) = 1 by omega, pow_one]

private theorem gp_of_avoid [FiniteDimensional ℝ E] {Y : Finset (Dual ℝ E)}
    {a : Fin m → Y} (ha : ∀ u : GPIndex m, a ∉ gpFail Y u) : GP (fun i => (a i).val) := by
  classical
  let f := fun i => (a i).val
  intro T hT
  change LinearIndepOn ℝ f ↑T
  apply linearIndepOn_iff_notMem_span.mpr
  intro i hi hspan
  let W := formSpan (T.erase i) f
  have hiW : f i ∈ W := by
    change f i ∈ Submodule.span ℝ (Set.range ((↑(T.erase i) : Set (Fin m)).domRestrict f))
    rw [Set.range_domRestrict, coe_erase]
    exact hspan
  have hdim : finrank ℝ W < finrank ℝ E := by
    have hle : finrank ℝ W ≤ Fintype.card ↥(T.erase i) :=
      finrank_range_le_card (fun j : T.erase i => f j)
    rw [Fintype.card_coe, card_erase_of_mem (show i ∈ T from hi)] at hle
    have ht := card_pos.mpr (show T.Nonempty from ⟨i, hi⟩)
    omega
  obtain ⟨hmem, hne⟩ := pick_spec hdim
  apply ha (i, T)
  apply mem_bad.mpr
  intro j hj
  have hji : j = i := by simpa using hj
  subst j
  change f i ∈ through Y (pick W)
  rw [through, if_neg hne]
  exact mem_filter.mpr ⟨(a i).property, (Submodule.mem_dualCoannihilator _).mp hmem _ hiW⟩

end GeneralPosition

section RayCodes

/-- A ray is encoded by an unordered set of `n` sample indices and an orientation. -/
private abbrev RayCode (n m : ℕ) :=
  ↥(powersetCard n (univ : Finset (Fin m))) × Bool

private abbrev Code (n m : ℕ) := Fin (n + 1) → RayCode n m

private def used (c : Code n m) : Finset (Fin m) := univ.biUnion fun j => (c j).1.val

private theorem used_card (c : Code n m) : (used c).card ≤ n * (n + 1) := by
  refine card_biUnion_le.trans ?_
  have hc (j : Fin (n + 1)) : (c j).1.val.card = n :=
    (mem_powersetCard.mp (c j).1.property).2
  simp [hc, mul_comm]

private theorem code_card (n m : ℕ) :
    (Fintype.card (Code n m) : ℝ) ≤ 2 ^ (n + 1) * (m : ℝ) ^ (n * (n + 1)) := by
  have h : Fintype.card (Code n m) ≤ 2 ^ (n + 1) * m ^ (n * (n + 1)) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
      card_powersetCard, card_univ, Fintype.card_fin, Fintype.card_fin,
      pow_mul, ← mul_pow, mul_comm 2]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.choose_le_pow m n)) _
  exact_mod_cast h

private noncomputable def ray (b : RayCode n m) (f : Fin m → Dual ℝ E) : E :=
  let z := pick (formSpan b.1.val f)
  if b.2 then z else -z

/-- Under GP the common kernel has dimension one, hence the orientation
suffices to reconstruct the ray up to a positive factor. -/
private theorem ray_exists [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 1)
    {f : Fin m → Dual ℝ E} (hg : GP f) {x : E} (hx : x ≠ 0)
    (h : n ≤ #{i | f i x = 0}) :
    ∃ b : RayCode n m, ∃ r : ℝ, 0 < r ∧ x = r • ray b f := by
  obtain ⟨T, ht, hcard⟩ := exists_subset_card_eq h
  let t : ↥(powersetCard n (univ : Finset (Fin m))) :=
    ⟨T, mem_powersetCard.mpr ⟨subset_univ T, hcard⟩⟩
  let W := formSpan T f
  have hw : finrank ℝ W = n := by
    unfold W formSpan
    rw [finrank_span_eq_card (hg T (by omega)), Fintype.card_coe, hcard]
  obtain ⟨hm, hne⟩ := pick_spec (W := W) (by omega)
  have hc : finrank ℝ W.dualCoannihilator = 1 := by
    have := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    omega
  have hxW : x ∈ W.dualCoannihilator := by
    change x ∈ ((Submodule.span ℝ (Set.range (fun i : T => f i))).dualCoannihilator : Set E)
    rw [Submodule.coe_dualCoannihilator_span]
    rintro _ ⟨i, rfl⟩
    exact (mem_filter.mp (ht i.property)).2
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hc hm hne] at hxW
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hxW
  rcases lt_trichotomy 0 r with hpos | hzero | hneg
  · exact ⟨(t, true), r, hpos, hr.symm⟩
  · rw [← hzero, zero_smul] at hr
    exact (hx hr.symm).elim
  · refine ⟨(t, false), -r, neg_pos.mpr hneg, ?_⟩
    change x = -r • -pick W
    rw [neg_smul, smul_neg, neg_neg, hr]

private theorem code_exists [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 1)
    {f : Fin m → Dual ℝ E} (hg : GP f) (v : Fin (n + 1) → E) (hv : LinearIndependent ℝ v)
    (h : ∀ j, n ≤ #{i | f i (v j) = 0}) :
    ∃ c : Code n m, Cross v = Cross (fun j => ray (c j) f) := by
  choose c r hr he using fun j => ray_exists hd hg (hv.ne_zero j) (h j)
  refine ⟨c, ?_⟩
  funext y
  apply propext
  have hp (j) : 0 < y (v j) ↔ 0 < y (ray (c j) f) := by
    rw [he j, map_smul, smul_eq_mul, mul_pos_iff_of_pos_left (hr j)]
  have hn (j) : y (v j) < 0 ↔ y (ray (c j) f) < 0 := by
    rw [he j, map_smul, smul_eq_mul, ← neg_pos, ← mul_neg,
      mul_pos_iff_of_pos_left (hr j), neg_pos]
  simp only [Cross, hp, hn]

end RayCodes

section MissedCones

/-- If more than `1/D` of `Y` satisfies `P`, the sample must not miss `P`.
Otherwise there is nothing to test. -/
private noncomputable def forbidden {A : Type} (Y : Finset A) (D : ℝ) (P : A → Prop) :
    Finset A := by
  classical
  exact if (Y.card : ℝ) / D < ((Y.filter P).card : ℝ) then Y.filter fun y => ¬ P y else ∅

private theorem forbidden_card {A : Type} (Y : Finset A) (D : ℝ) (P : A → Prop) :
    ((forbidden Y D P).card : ℝ) ≤ Real.exp (-1 / D) * Y.card := by
  classical
  unfold forbidden
  split
  · rename_i h
    have hc : ((Y.filter P).card : ℝ) + ((Y.filter (fun y => ¬ P y)).card : ℝ) = Y.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := Y) P
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1 / D))
      (show (0 : ℝ) ≤ Y.card by positivity))
    rw [add_mul, one_mul, div_mul_eq_mul_div, neg_one_mul, neg_div]
    linarith
  · rw [card_empty, Nat.cast_zero]
    positivity

private noncomputable def miss (Y : Finset (Dual ℝ E)) (D : ℝ) (c : Code n m) :=
  bad Y (used c) fun f => forbidden Y D (Cross fun j => ray (c j) f)

private theorem miss_card (Y : Finset (Dual ℝ E)) (D : ℝ) (c : Code n m) :
    ((miss Y D c).card : ℝ) ≤ (Y.card : ℝ) ^ m * Real.exp (-1 / D) ^ (m - (used c).card) := by
  apply bad_card
  · intro f g h
    have he : (fun j => ray (c j) f) = (fun j => ray (c j) g) := by
      funext j
      have he' : formSpan (c j).1.val f = formSpan (c j).1.val g := by
        apply formSpan_congr
        intro i hi
        exact h i (mem_biUnion.mpr ⟨j, mem_univ _, hi⟩)
      rw [ray, ray, he']
    rw [he]
  · intro f
    exact forbidden_card _ _ _

open scoped Classical in
private theorem crossing_of_avoid [FiniteDimensional ℝ E] (hd : finrank ℝ E = n + 1)
    {Y : Finset (Dual ℝ E)} {D : ℝ} {a : Fin m → Y} (hg : GP (fun i => (a i).val))
    (ha : ∀ c : Code n m, a ∉ miss Y D c) (v : Fin (n + 1) → E) (hv : LinearIndependent ℝ v)
    (h : ∀ j, n ≤ #{i | (a i).val (v j) = 0}) (hmiss : ∀ i, ¬ Cross v (a i).val) :
    ((Y.filter (Cross v)).card : ℝ) ≤ (Y.card : ℝ) / D := by
  obtain ⟨c, he⟩ := code_exists hd hg v hv h
  by_contra! hlt
  apply ha c
  apply mem_bad.mpr
  intro i _
  rw [← he, forbidden, if_pos hlt]
  exact mem_filter.mpr ⟨(a i).property, hmiss i⟩

end MissedCones

/-- At least half the coordinates remain, giving exponential decay in `m^δ`. -/
private theorem decay {k : ℕ} (hm : 0 < m) (hk : 2 * k ≤ m) (δ : ℝ) :
    Real.exp (-1 / (m : ℝ) ^ (1 - δ)) ^ (m - k) ≤ Real.exp (-(1/2) * (m : ℝ) ^ δ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hk' : (m : ℝ) / 2 ≤ (↑(m - k) : ℝ) := by
    rw [Nat.cast_sub (show k ≤ m by omega)]
    have : 2 * (k : ℝ) ≤ m := by exact_mod_cast hk
    linarith
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  calc
    _ ≤ ((m : ℝ) / 2) * (-1 / (m : ℝ) ^ (1 - δ)) :=
      mul_le_mul_of_nonpos_right hk' (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    _ = _ := by
      rw [Real.rpow_sub hm', Real.rpow_one]
      field_simp

/-- The union bound over the polynomially many codes tends to zero. -/
private theorem codes_small (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      (Fintype.card (Code n m) : ℝ) * Real.exp (-(1/2) * (m : ℝ) ^ δ) < 1/2 := by
  let k := n * (n + 1)
  let C : ℝ := 2 ^ (n + 1)
  have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / δ) (1/2)
    (by norm_num)).comp ht).const_mul C
  filter_upwards [h.eventually_lt_const (show C * 0 < 1/2 by norm_num)] with m hm
  change C * (((m : ℝ) ^ δ) ^ ((k : ℝ) / δ) * Real.exp (-(1/2) * (m : ℝ) ^ δ)) < 1/2 at hm
  rw [← Real.rpow_mul (by positivity : 0 ≤ (m : ℝ)), mul_div_cancel₀ _ hδ.ne',
    Real.rpow_natCast, ← mul_assoc] at hm
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (code_card n m) (Real.exp_pos _).le) hm

open scoped Classical in
/-- For all sufficiently large sample sizes, a family with few forms through
any nonzero point has a general-position sample hitting every heavy cone
whose rays each lie on at least `n` sample hyperplanes. -/
theorem sampling [FiniteDimensional ℝ E] {n : ℕ} (hd : finrank ℝ E = n + 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ η : ℝ, 0 < η ∧ ∀ Y : Finset (Dual ℝ E), Y.Nonempty →
      (∀ x : E, x ≠ 0 → ((Y.filter fun y => y x = 0).card : ℝ) ≤ η * Y.card) →
      ∃ f : Fin m → Dual ℝ E, (∀ i, f i ∈ Y) ∧ GP f ∧
        ∀ v : Fin (n + 1) → E, LinearIndependent ℝ v →
          (∀ j, n ≤ #{i | f i (v j) = 0}) → (∀ i, ¬ Cross v (f i)) →
          ((Y.filter (Cross v)).card : ℝ) ≤ (Y.card : ℝ) / (m : ℝ) ^ (1 - δ) := by
  filter_upwards [codes_small n hδ, eventually_gt_atTop (0 : ℕ),
    eventually_ge_atTop (2 * (n * (n + 1)))] with m hq hm hread
  let N : ℝ := Fintype.card (GPIndex m)
  let η := 1 / (2 * (N + 1))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hη : 0 < η := by unfold η; positivity
  have hp : N * η < 1/2 := by
    unfold η
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let D := (m : ℝ) ^ (1 - δ)
  let q := Real.exp (-(1/2) * (m : ℝ) ^ δ)
  refine ⟨η, hη, ?_⟩
  intro Y hY hlow
  have hmiss (c : Code n m) : ((miss Y D c).card : ℝ) ≤ (Y.card : ℝ) ^ m * q := by
    have hk : 2 * (used c).card ≤ m := (Nat.mul_le_mul_left 2 (used_card c)).trans hread
    exact (miss_card Y D c).trans (mul_le_mul_of_nonneg_left (decay hm hk δ) (by positivity))
  have h : N * η + Fintype.card (Code n m) * q < 1 :=
    (add_lt_add hp hq).trans_eq (by norm_num)
  obtain ⟨a, ha, hb⟩ := avoid_both Y hY (gpFail (m := m) Y) (miss (n := n) Y D) η q
    (gpFail_card hm hη Y hlow) hmiss h
  exact ⟨fun i => (a i).val, fun i => (a i).property, gp_of_avoid ha,
    crossing_of_avoid hd (gp_of_avoid ha) hb⟩

end Erdos1083.Cut
