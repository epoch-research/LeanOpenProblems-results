import Submission.TraceReduction
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Integer shadow interpolation

The lower shadow is the literal containment shadow from `TraceReduction`.
The interpolation proved here uses exact Kruskal--Katona, integer normalized
matching, and decreasing binomial shell slopes, not a real-binomial version of
Lovász's theorem. No matching or sharp boundary-chord hypothesis is involved.
-/

namespace Erdos1020.ShadowInterpolation

open BlockerCritical TraceReduction
open Finset.Colex

section Shadows

variable {α : Type*} [DecidableEq α]

/-- Literal lower shadows agree with Mathlib's iterated shadow on a uniform family. -/
theorem lowerShadow_eq_iterate {U : Finset (Finset α)} {e d : ℕ}
    (hu : (U : Set (Finset α)).Sized e) (hd : d ≤ e) :
    lowerShadow U d = Finset.shadow^[e - d] U := by
  ext S
  rw [mem_lowerShadow, Finset.mem_shadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨E, hE, hSE, hS⟩
    exact ⟨E, hE, hSE, by rw [hu hE, hS]; omega⟩
  · rintro ⟨E, hE, hSE, hcard⟩
    exact ⟨E, hE, hSE, by rw [hu hE] at hcard; omega⟩

theorem lowerShadow_mono {U W : Finset (Finset α)} (h : U ⊆ W) (d : ℕ) :
    lowerShadow U d ⊆ lowerShadow W d := by
  intro S hS
  obtain ⟨E, hE, hSE, hcard⟩ := mem_lowerShadow.mp hS
  exact mem_lowerShadow.mpr ⟨E, h hE, hSE, hcard⟩

/-- The shadow of a complete layer is a complete lower layer. -/
theorem lowerShadow_edges {V : Finset α} {d e : ℕ} (hd : d ≤ e) (he : e ≤ V.card) :
    lowerShadow (edges V e) d = edges V d := by
  apply Finset.Subset.antisymm (lowerShadow_uniform (Finset.Subset.refl _))
  intro S hS
  obtain ⟨hSV, hcard⟩ := Finset.mem_powersetCard.mp hS
  obtain ⟨E, hSE, hEV, hE⟩ := Finset.exists_subsuperset_card_eq hSV (hcard ▸ hd) he
  exact mem_lowerShadow.mpr ⟨E, Finset.mem_powersetCard.mpr ⟨hEV, hE⟩, hSE, hcard⟩

/-- Integer normalized matching, with both binomial denominators cleared.
This is a direct incidence double count and works on any finite ground set. -/
theorem normalized_matching {V : Finset α} {U : Finset (Finset α)} {d e : ℕ}
    (hU : U ⊆ edges V e) (hd : d ≤ e) :
    U.card * V.card.choose d ≤ (lowerShadow U d).card * V.card.choose e := by
  classical
  have hcount : U.card * e.choose d ≤
      (lowerShadow U d).card * (V.card - d).choose (e - d) := by
    apply Finset.card_mul_le_card_mul' (fun S E : Finset α => S ⊆ E)
    · intro E hE
      have hEc := (Finset.mem_powersetCard.mp (hU hE)).2
      rw [← hEc, ← Finset.card_powersetCard]
      apply Finset.card_le_card
      intro S hS
      obtain ⟨hSE, hc⟩ := Finset.mem_powersetCard.mp hS
      exact Finset.mem_filter.mpr ⟨mem_lowerShadow.mpr ⟨E, hE, hSE, hc⟩, hSE⟩
    · intro S hS
      obtain ⟨hSV, hSc⟩ := Finset.mem_powersetCard.mp (lowerShadow_uniform hU hS)
      rw [← hSc, ← Finset.card_sdiff_of_subset hSV, ← Finset.card_powersetCard]
      apply Finset.card_le_card_of_injOn (fun E => E \ S)
      · intro E hE
        obtain ⟨hEU, hSE⟩ := Finset.mem_filter.mp hE
        obtain ⟨hEV, hEc⟩ := Finset.mem_powersetCard.mp (hU hEU)
        exact Finset.mem_powersetCard.mpr ⟨(fun _ hx => Finset.mem_sdiff.mpr
          ⟨hEV (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩),
          by rw [Finset.card_sdiff_of_subset hSE, hEc]⟩
      · intro E hE F hF heq
        have hSE := (Finset.mem_filter.mp hE).2
        have hSF := (Finset.mem_filter.mp hF).2
        simpa [Finset.sdiff_union_of_subset hSE, Finset.sdiff_union_of_subset hSF] using
          congrArg (fun W => W ∪ S) heq
  apply Nat.le_of_mul_le_mul_right (c := e.choose d) ?_ (Nat.choose_pos hd)
  calc
    U.card * V.card.choose d * e.choose d =
        (U.card * e.choose d) * V.card.choose d := by ring
    _ ≤ ((lowerShadow U d).card * (V.card - d).choose (e - d)) * V.card.choose d :=
      Nat.mul_le_mul_right _ hcount
    _ = (lowerShadow U d).card * V.card.choose e * e.choose d := by
      rw [mul_assoc, mul_comm ((V.card - d).choose (e - d)), ← Nat.choose_mul hd]
      ring

end Shadows

/-- Mathlib's integer Lovász form, in the literal-shadow interface. -/
theorem choose_le_lowerShadow {n e b d : ℕ} {U : Finset (Finset (Fin n))}
    (hd : d ≤ e) (he : e ≤ b) (hb : b ≤ n)
    (hu : (U : Set (Finset (Fin n))).Sized e) (hcard : b.choose e ≤ U.card) :
    b.choose d ≤ (lowerShadow U d).card := by
  rw [lowerShadow_eq_iterate hu hd]
  have h := Finset.kruskal_katona_lovasz_form (Nat.sub_le e d) he hb hu hcard
  simpa only [Nat.sub_sub_self hd] using h

section ColexExistence

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- A uniform colex initial segment of every possible cardinality exists. -/
theorem exists_colex_card (e a : ℕ) (ha : a ≤ (Fintype.card α).choose e) :
    ∃ C : Finset (Finset α), IsInitSeg C e ∧ C.card = a := by
  classical
  induction a with
  | zero => exact ⟨∅, Finset.Colex.isInitSeg_empty, rfl⟩
  | succ a ih =>
    obtain ⟨C, hC, hc⟩ := ih (by omega)
    let full := (Finset.univ : Finset α).powersetCard e
    have hf : full.card = (Fintype.card α).choose e := by simp [full]
    have hnon : (full \ C).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro h
      have := Finset.card_le_card h
      omega
    obtain ⟨E, hE, hmin⟩ := (full \ C).exists_min_image toColex hnon
    obtain ⟨hEf, hEC⟩ := Finset.mem_sdiff.mp hE
    have hEc := (Finset.mem_powersetCard.mp hEf).2
    refine ⟨insert E C, ⟨?_, ?_⟩, by rw [Finset.card_insert_of_notMem hEC, hc]⟩
    · intro S hS
      rcases Finset.mem_insert.mp hS with rfl | hS
      · exact hEc
      · exact hC.1 hS
    · intro S T hS hTS
      rcases Finset.mem_insert.mp hS with rfl | hS
      · by_cases hTC : T ∈ C
        · exact Finset.mem_insert_of_mem hTC
        · have hTf : T ∈ full := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTS.2⟩
          exact (hTS.1.not_ge (hmin T (Finset.mem_sdiff.mpr ⟨hTf, hTC⟩))).elim
      · exact Finset.mem_insert_of_mem (hC.2 hS hTS)

end ColexExistence

section BinomialSlopes

/-- Binomial ratios decrease with the upper index, in cross-multiplied form. -/
theorem choose_ratio_antitone {a c j m : ℕ} (hac : a ≤ c) (hjm : j ≤ m) :
    j.choose c * m.choose a ≤ j.choose a * m.choose c := by
  apply Nat.le_of_mul_le_mul_right (c := c.choose a) ?_ (Nat.choose_pos hac)
  calc
    j.choose c * m.choose a * c.choose a =
        j.choose a * (j - a).choose (c - a) * m.choose a := by
      rw [mul_right_comm, Nat.choose_mul hac]
    _ ≤ j.choose a * (m - a).choose (c - a) * m.choose a := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.choose_le_choose _ (Nat.sub_le_sub_right hjm _)))
    _ = j.choose a * m.choose c * c.choose a := by
      rw [mul_assoc, mul_comm ((m - a).choose (c - a)), ← Nat.choose_mul hac, ← mul_assoc]

/-- Every later shell has slope at most the chord through the earlier shells. -/
theorem shell_le_chord {b m d e : ℕ} (hd : 0 < d) (hde : d ≤ e) (hbm : b ≤ m) :
    (m.choose d - b.choose d) * m.choose (e - 1) ≥
      (m.choose e - b.choose e) * m.choose (d - 1) := by
  have he : 0 < e := hd.trans_le hde
  induction m, hbm using Nat.le_induction with
  | base => simp
  | succ m hbm ih =>
    have hD := Nat.choose_le_choose d hbm
    have hE := Nat.choose_le_choose e hbm
    have hratio := choose_ratio_antitone (Nat.sub_le_sub_right hde 1) (Nat.le_succ m)
    have hp : 0 < m.choose (e - 1) ∨ m.choose (e - 1) = 0 :=
      (Nat.eq_zero_or_pos _).symm
    rcases hp with hp | hz
    · have hcross : (m.choose e - b.choose e) * (m + 1).choose (d - 1) ≤
          (m.choose d - b.choose d) * (m + 1).choose (e - 1) := by
        apply Nat.le_of_mul_le_mul_right (c := m.choose (e - 1)) ?_ hp
        calc
          _ = (m.choose e - b.choose e) *
              ((m + 1).choose (d - 1) * m.choose (e - 1)) := by ring
          _ ≤ (m.choose e - b.choose e) *
              (m.choose (d - 1) * (m + 1).choose (e - 1)) := Nat.mul_le_mul_left _ (by simpa [Nat.mul_comm] using hratio)
          _ = ((m.choose e - b.choose e) * m.choose (d - 1)) *
              (m + 1).choose (e - 1) := by ring
          _ ≤ ((m.choose d - b.choose d) * m.choose (e - 1)) *
              (m + 1).choose (e - 1) := Nat.mul_le_mul_right _ ih
          _ = _ := by ring
      rw [Nat.choose_succ_left m d hd, Nat.choose_succ_left m e he,
        Nat.add_sub_assoc hD, Nat.add_sub_assoc hE]
      nlinarith [hratio]
    · have hem : m < e - 1 := Nat.lt_of_not_ge (fun h => (Nat.choose_pos h).ne' hz)
      have hzero : m.choose e = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hbzero : b.choose e = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hsuczero : (m + 1).choose e = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [hsuczero, hbzero, Nat.sub_self, zero_mul, ge_iff_le, Nat.zero_le]

end BinomialSlopes

section Shells

variable {α : Type*} [DecidableEq α]

/-- Once the preceding complete layer is present, the remaining deficit is
bounded by normalized matching in the last-vertex link. -/
theorem full_head_shell {V : Finset α} {x : α} {U : Finset (Finset α)} {d e : ℕ}
    (hx : x ∉ V) (hd : 0 < d) (hde : d ≤ e) (he : e ≤ V.card)
    (hU : U ⊆ edges (insert x V) e) (hhead : edges V e ⊆ U) :
    (((V.card + 1).choose d : ℚ) - (lowerShadow U d).card) * V.card.choose (e - 1) ≤
      (((V.card + 1).choose e : ℚ) - U.card) * V.card.choose (d - 1) := by
  classical
  let tail := U.filter (fun E => x ∈ E)
  let J := tail.image (fun E => E.erase x)
  have ht : ∀ E ∈ tail, E ∈ U ∧ x ∈ E := fun _ h => Finset.mem_filter.mp h
  have hJ : J ⊆ edges V (e - 1) := by
    intro E hE
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hFU, hxF⟩ := ht F hF
    obtain ⟨hFV, hFc⟩ := Finset.mem_powersetCard.mp (hU hFU)
    refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hxF, hFc]⟩
    intro y hy
    obtain ⟨hyx, hyF⟩ := Finset.mem_erase.mp hy
    exact (Finset.mem_insert.mp (hFV hyF)).resolve_left hyx
  have hJc : J.card = tail.card := by
    apply Finset.card_image_of_injOn
    intro E hE F hF hEF
    have := congrArg (insert x) hEF
    simpa [Finset.insert_erase (ht E hE).2, Finset.insert_erase (ht F hF).2] using this
  have hfilter : U.filter (fun E => x ∉ E) = edges V e := by
    ext E
    constructor
    · intro hE
      obtain ⟨hEU, hxE⟩ := Finset.mem_filter.mp hE
      obtain ⟨hEV, hEc⟩ := Finset.mem_powersetCard.mp (hU hEU)
      refine Finset.mem_powersetCard.mpr ⟨?_, hEc⟩
      intro y hy
      exact (Finset.mem_insert.mp (hEV hy)).resolve_left (fun hyx => hxE (hyx ▸ hy))
    · intro hE
      exact Finset.mem_filter.mpr ⟨hhead hE,
        fun hxE => hx ((Finset.mem_powersetCard.mp hE).1 hxE)⟩
  have hUc : U.card = V.card.choose e + J.card := by
    have h := Finset.card_filter_add_card_filter_not (s := U) (fun E => x ∈ E)
    rw [hfilter, Finset.card_powersetCard] at h
    change tail.card + V.card.choose e = U.card at h
    omega
  have hxS : ∀ S ∈ lowerShadow J (d - 1), x ∉ S := by
    intro S hS hxS
    exact hx ((Finset.mem_powersetCard.mp (lowerShadow_uniform hJ hS)).1 hxS)
  have hinj : Set.InjOn (insert x) (lowerShadow J (d - 1) : Set (Finset α)) := by
    intro S hS T hT hST
    have h := congrArg (fun E => E.erase x) hST
    simpa [hxS S hS, hxS T hT] using h
  have hdisj : Disjoint (edges V d) ((lowerShadow J (d - 1)).image (insert x)) := by
    apply Finset.disjoint_left.mpr
    intro S hS hSi
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hSi
    exact hx ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self _ _))
  have hsub : edges V d ∪ (lowerShadow J (d - 1)).image (insert x) ⊆ lowerShadow U d := by
    intro S hS
    rcases Finset.mem_union.mp hS with hS | hS
    · exact lowerShadow_mono hhead d (by rwa [lowerShadow_edges hde he])
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨E, hE, hTE, hTc⟩ := mem_lowerShadow.mp hT
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
      refine mem_lowerShadow.mpr ⟨F, (ht F hF).1,
        Finset.insert_subset_iff.mpr ⟨(ht F hF).2, hTE.trans (Finset.erase_subset _ _)⟩, ?_⟩
      rw [Finset.card_insert_of_notMem (hxS T hT), hTc]
      omega
  have hsh : V.card.choose d + (lowerShadow J (d - 1)).card ≤ (lowerShadow U d).card := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard,
      Finset.card_image_of_injOn hinj] at h
  have hnorm := normalized_matching hJ (Nat.sub_le_sub_right hde 1)
  have hnormQ : (J.card : ℚ) * V.card.choose (d - 1) ≤
      (lowerShadow J (d - 1)).card * V.card.choose (e - 1) := by exact_mod_cast hnorm
  have hUcQ : (U.card : ℚ) = V.card.choose e + (J.card : ℚ) := by exact_mod_cast hUc
  have hshQ : (V.card.choose d : ℚ) + (lowerShadow J (d - 1)).card ≤
      (lowerShadow U d).card := by exact_mod_cast hsh
  have hepos : 0 < e := hd.trans_le hde
  rw [Nat.choose_succ_left _ _ hd, Nat.choose_succ_left _ _ hepos, Nat.cast_add, Nat.cast_add]
  nlinarith [mul_nonneg (show (0 : ℚ) ≤ V.card.choose (e - 1) by positivity)
    (sub_nonneg.mpr hshQ)]

end Shells

section InitialSegments

/-- Complete layers on an initial vertex segment are colex initial segments. -/
theorem isInitSeg_initialSegment (n m e : ℕ) :
    IsInitSeg (edges (initialSegment n m) e) e := by
  refine ⟨Set.sized_powersetCard _ _, ?_⟩
  intro S T hS hTS
  obtain ⟨hSV, _⟩ := Finset.mem_powersetCard.mp hS
  refine Finset.mem_powersetCard.mpr ⟨?_, hTS.2⟩
  intro x hx
  apply mem_initialSegment.mpr
  apply Finset.Colex.forall_lt_mono
    ((Finset.Colex.toColex_image_le_toColex_image Fin.val_strictMono).mpr hTS.1.le)
    (fun y hy => ?_) x.val (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  exact mem_initialSegment.mp (hSV hz)

/-- Cardinality orders colex initial segments by inclusion. -/
theorem colex_subset_of_card_le {α : Type*} [LinearOrder α]
    {C D : Finset (Finset α)} {e : ℕ} (hC : IsInitSeg C e) (hD : IsInitSeg D e)
    (hcard : C.card ≤ D.card) : C ⊆ D := by
  rcases hC.total hD with h | h
  · exact h
  · rw [Finset.eq_of_subset_of_card_le h hcard]

/-- Adding the next vertex to an initial segment. -/
theorem initialSegment_succ {n m : ℕ} (hm : m < n) :
    initialSegment n (m + 1) = insert ⟨m, hm⟩ (initialSegment n m) := by
  ext x
  simp only [mem_initialSegment, Finset.mem_insert, Fin.ext_iff]
  omega

end InitialSegments

section ChordAlgebra

/-- Mixing in a shell of smaller slope preserves the lower chord estimate. -/
private theorem mix_head {X Y s t a z : ℚ} (hX : 0 ≤ X) (ha : 0 ≤ a)
    (hax : a ≤ X) (hz : 0 ≤ z) (hs : 0 ≤ s)
    (hch : a * Y ≤ z * X) (hslope : X * t ≤ Y * s) :
    a * (Y + t) ≤ z * (X + s) := by
  rcases eq_or_lt_of_le hX with hX | hX
  · have hzero : a = 0 := by linarith
    rw [hzero, zero_mul]
    exact mul_nonneg hz (by linarith)
  · have hcross : a * t ≤ z * s := by
      apply (mul_le_mul_iff_right₀ hX).mp
      calc
        X * (a * t) = a * (X * t) := by ring
        _ ≤ a * (Y * s) := mul_le_mul_of_nonneg_left hslope ha
        _ = (a * Y) * s := by ring
        _ ≤ (z * X) * s := mul_le_mul_of_nonneg_right hch hs
        _ = X * (z * s) := by ring
    nlinarith

private theorem compare_slopes {p q X Y s t : ℚ} (hp : 0 ≤ p) (hX : 0 ≤ X)
    (hs : 0 < s) (hq : q * s ≤ p * t) (hsl : X * t ≤ Y * s) : q * X ≤ p * Y := by
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    s * (q * X) = (q * s) * X := by ring
    _ ≤ (p * t) * X := mul_le_mul_of_nonneg_right hq hX
    _ = p * (X * t) := by ring
    _ ≤ p * (Y * s) := mul_le_mul_of_nonneg_left hsl hp
    _ = s * (p * Y) := by ring

end ChordAlgebra

/-- Colex interpolation, proved by splitting off the greatest available vertex.
The rational casts only express subtraction; every input estimate is integral. -/
theorem colex_interpolation {n m b d e : ℕ} {U : Finset (Finset (Fin n))}
    (hd : 0 < d) (hde : d ≤ e) (he : e ≤ b) (hb : b ≤ m) (hm : m ≤ n)
    (hC : IsInitSeg U e) (hU : U ⊆ edges (initialSegment n m) e)
    (hcard : b.choose e ≤ U.card) :
    ((U.card : ℚ) - b.choose e) * ((m.choose d : ℚ) - b.choose d) ≤
      (((lowerShadow U d).card : ℚ) - b.choose d) * ((m.choose e : ℚ) - b.choose e) := by
  induction m, hb using Nat.le_induction with
  | base => simp
  | succ m hbm ih =>
    have hmn : m ≤ n := by omega
    have hmb : m < n := by omega
    have hepos : 0 < e := hd.trans_le hde
    have hmc := card_initialSegment (n := n) hmn
    have hE : b.choose e ≤ m.choose e := Nat.choose_le_choose e hbm
    have hD : b.choose d ≤ m.choose d := Nat.choose_le_choose d hbm
    have hX : (0 : ℚ) ≤ (m.choose e : ℚ) - b.choose e := sub_nonneg.mpr (by exact_mod_cast hE)
    have ha : (0 : ℚ) ≤ (U.card : ℚ) - b.choose e := sub_nonneg.mpr (by exact_mod_cast hcard)
    have hzNat := choose_le_lowerShadow hde he (hbm.trans hmn) hC.1 hcard
    have hz : (0 : ℚ) ≤ ((lowerShadow U d).card : ℚ) - b.choose d := by
      exact sub_nonneg.mpr (by exact_mod_cast hzNat)
    have hs : (0 : ℚ) < m.choose (e - 1) := by
      exact_mod_cast Nat.choose_pos ((Nat.sub_le e 1).trans (he.trans hbm))
    have hslNat := shell_le_chord hd hde hbm
    have hsl : ((m.choose e : ℚ) - b.choose e) * m.choose (d - 1) ≤
        ((m.choose d : ℚ) - b.choose d) * m.choose (e - 1) := by
      have h := (show (((m.choose e - b.choose e) * m.choose (d - 1) : ℕ) : ℚ) ≤
          (((m.choose d - b.choose d) * m.choose (e - 1) : ℕ) : ℚ) by exact_mod_cast hslNat)
      simpa only [Nat.cast_mul, Nat.cast_sub hE, Nat.cast_sub hD] using h
    by_cases hinside : U ⊆ edges (initialSegment n m) e
    · have hih := ih hmn hinside
      have hc : U.card ≤ m.choose e := by
        simpa only [Finset.card_powersetCard, hmc] using Finset.card_le_card hinside
      have hax : (U.card : ℚ) - b.choose e ≤ (m.choose e : ℚ) - b.choose e := by
        exact sub_le_sub_right (by exact_mod_cast hc) _
      have h := mix_head hX ha hax hz hs.le hih hsl
      rw [Nat.choose_succ_left m d hd, Nat.choose_succ_left m e hepos,
        Nat.cast_add, Nat.cast_add]
      nlinarith [h]
    · have hhead : edges (initialSegment n m) e ⊆ U :=
        (hC.total (isInitSeg_initialSegment n m e)).resolve_left hinside
      have hx : (⟨m, hmb⟩ : Fin n) ∉ initialSegment n m := by simp
      have htail := full_head_shell hx hd hde (by simpa only [hmc] using he.trans hbm)
        (by simpa only [initialSegment_succ hmb] using hU) hhead
      rw [hmc] at htail
      have hc : U.card ≤ (m + 1).choose e := by
        simpa only [Finset.card_powersetCard, card_initialSegment hm] using Finset.card_le_card hU
      have hp : (0 : ℚ) ≤ ((m + 1).choose e : ℚ) - U.card :=
        sub_nonneg.mpr (by exact_mod_cast hc)
      have hglobal : (0 : ℚ) ≤ ((m + 1).choose e : ℚ) - b.choose e :=
        sub_nonneg.mpr (by exact_mod_cast Nat.choose_le_choose e (by omega : b ≤ m + 1))
      have hslope : (((m + 1).choose e : ℚ) - b.choose e) * m.choose (d - 1) ≤
          (((m + 1).choose d : ℚ) - b.choose d) * m.choose (e - 1) := by
        rw [Nat.choose_succ_left m d hd, Nat.choose_succ_left m e hepos, Nat.cast_add, Nat.cast_add]
        nlinarith [hsl]
      have h := compare_slopes hp hglobal hs htail hslope
      nlinarith

/-- **Sharp integer shadow interpolation.** If an `e`-uniform family on `V`
has at least `b.choose e` members, its shadow lies above the chord between the
complete layers on `b` and `V.card` vertices. All differences and products here
are natural numbers. The endpoint `b = V.card` is included. -/
theorem shadow_interpolation {n b d e : ℕ} {V : Finset (Fin n)}
    {U : Finset (Finset (Fin n))} (hU : U ⊆ edges V e)
    (hd : d ≤ e) (he : e ≤ b) (hb : b ≤ V.card) (hcard : b.choose e ≤ U.card) :
    (V.card.choose d - (lowerShadow U d).card) * (V.card.choose e - b.choose e) ≤
      (V.card.choose e - U.card) * (V.card.choose d - b.choose d) := by
  classical
  have hu : (U : Set (Finset (Fin n))).Sized e :=
    fun _ h => (Finset.mem_powersetCard.mp (hU h)).2
  have hm : V.card ≤ n := by simpa using V.card_le_univ
  have hEc : U.card ≤ V.card.choose e := by
    simpa only [Finset.card_powersetCard] using Finset.card_le_card hU
  have hDc : (lowerShadow U d).card ≤ V.card.choose d := by
    simpa only [Finset.card_powersetCard] using Finset.card_le_card (lowerShadow_uniform hU)
  have hE : b.choose e ≤ V.card.choose e := Nat.choose_le_choose e hb
  have hD : b.choose d ≤ V.card.choose d := Nat.choose_le_choose d hb
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have h := choose_le_lowerShadow hd he (hb.trans hm) hu hcard
    simp only [Nat.choose_zero_right] at h ⊢
    rw [Nat.sub_eq_zero_of_le h, zero_mul]
    exact Nat.zero_le _
  obtain ⟨C, hC, hc⟩ := exists_colex_card (α := Fin n) e U.card
    (by simpa only [Fintype.card_fin] using hEc.trans (Nat.choose_le_choose e hm))
  have hCU : C ⊆ edges (initialSegment n V.card) e := by
    apply colex_subset_of_card_le hC (isInitSeg_initialSegment n V.card e)
    simpa only [hc, Finset.card_powersetCard, card_initialSegment hm] using hEc
  have hsh : (lowerShadow C d).card ≤ (lowerShadow U d).card := by
    rw [lowerShadow_eq_iterate hC.1 hd, lowerShadow_eq_iterate hu hd]
    exact Finset.iterated_kk hu hc.le hC
  have hinterp := colex_interpolation hdpos hd he hb hm hC hCU (by rwa [hc])
  rw [hc] at hinterp
  have hq : ((U.card : ℚ) - b.choose e) * ((V.card.choose d : ℚ) - b.choose d) ≤
      (((lowerShadow U d).card : ℚ) - b.choose d) * ((V.card.choose e : ℚ) - b.choose e) := by
    refine hinterp.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact sub_le_sub_right (by exact_mod_cast hsh) _
    · exact sub_nonneg.mpr (by exact_mod_cast hE)
  have hout : (((V.card.choose d - (lowerShadow U d).card) *
        (V.card.choose e - b.choose e) : ℕ) : ℚ) ≤
      (((V.card.choose e - U.card) * (V.card.choose d - b.choose d) : ℕ) : ℚ) := by
    simp only [Nat.cast_mul, Nat.cast_sub hDc, Nat.cast_sub hEc, Nat.cast_sub hE, Nat.cast_sub hD]
    nlinarith [hq]
  exact_mod_cast hout

/-- The missing-layer formulation of interpolation: an up-family whose
`e`-th rank is at most the star rank is dominated at every lower rank by the
same normalized star profile. No matching hypothesis is used. -/
theorem rank_profile_le {n r e d b : ℕ} {V : Finset (Fin n)}
    {T : Finset (Finset (Fin n))} (hT : Supported V r T) (hup : UpClosed V r T)
    (her : e ≤ r) (hd : d ≤ e) (he : e ≤ b) (hb : b ≤ V.card)
    (hcard : (level T e).card ≤ V.card.choose e - b.choose e) :
    (level T d).card * (V.card.choose e - b.choose e) ≤
      (level T e).card * (V.card.choose d - b.choose d) := by
  have hL := level_uniform (d := e) hT
  have hLc : (level T e).card ≤ V.card.choose e := by
    simpa only [Finset.card_powersetCard] using Finset.card_le_card hL
  have hUcard : (edges V e \ level T e).card = V.card.choose e - (level T e).card := by
    rw [Finset.card_sdiff_of_subset hL, Finset.card_powersetCard]
  have hlarge : b.choose e ≤ (edges V e \ level T e).card := by
    rw [hUcard]
    have := Nat.choose_le_choose e hb
    omega
  have hshadow := shadow_interpolation (V := V) Finset.sdiff_subset hd he hb hlarge
  have hlow := Finset.card_le_card (level_subset_lowerRank her hT hup (d := d))
  rw [card_lowerRank] at hlow
  rw [hUcard, Nat.sub_sub_self hLc] at hshadow
  exact (Nat.mul_le_mul_right _ hlow).trans hshadow

end Erdos1020.ShadowInterpolation
