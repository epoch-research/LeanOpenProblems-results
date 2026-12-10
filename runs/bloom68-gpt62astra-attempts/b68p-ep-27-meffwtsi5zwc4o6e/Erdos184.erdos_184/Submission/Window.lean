import Submission.Frame
import Submission.WindowEstimates

/-!
# Localizing a critical graph in a degree window

The band and all degree tests use degrees in the original edge set. Only the edges on the
extended tail that are not internal to the high set are sent to the bag division.
-/

namespace EG
open Thin (onV)

private lemma outside_endpoint {E : ES} {T : VS} {e : Sym2 ℕ} (he : e ∈ E)
    (hout : e ∉ onV E T) : ∃ x ∈ e.toFinset, x ∉ T :=
  Finset.not_subset.mp fun hs ↦ hout (Finset.mem_filter.mpr ⟨he, hs⟩)

private lemma induced_disjoint {T L : VS} (h : Disjoint T L) (E : ES) :
    Disjoint (onV E T) (onV E L) := by
  apply Finset.disjoint_left.mpr
  intro e ht hl
  have hx := Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)
  exact Finset.disjoint_left.mp h ((Finset.mem_filter.mp ht).2 hx) ((Finset.mem_filter.mp hl).2 hx)

private lemma degree_off {S : VS} {E : ES} (hv : Valid S E) {x : ℕ} (hx : x ∉ S) :
    deg E x = 0 := by
  rw [deg, Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.mpr fun e he hxe ↦ hx (Thin.ends hv he (Sym2.mem_toFinset.mpr hxe))

/-- Charge remaining crossing edges at their ends outside the extended tail. -/
private lemma cross_charge {S : VS} {E : ES} (hv : Valid S E) {z : ℝ} (hz : 0 ≤ z) :
    let T := degreeTail S (deg E) z
    let F := E \ (onV E T ∪ onV E (S \ T))
    (F.card : ℝ) ≤ S.card * z := by
  intro T F
  have hsub : F ⊆ Thin.atV E (S \ T) := by
    intro e he
    obtain ⟨heE, heout⟩ := Finset.mem_sdiff.mp he
    obtain ⟨x, hxe, hx⟩ := outside_endpoint heE (fun hin ↦ heout (Finset.mem_union_left _ hin))
    exact Finset.mem_filter.mpr ⟨heE, x, Finset.mem_sdiff.mpr ⟨Thin.ends hv heE hxe, hx⟩,
      Sym2.mem_toFinset.mp hxe⟩
  calc
    _ ≤ ∑ x ∈ S \ T, (deg E x : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Thin.card_atV_le E (S \ T))
    _ ≤ ∑ _x ∈ S \ T, z := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
      exact (lt_of_not_ge (fun hh ↦ hxT (Finset.mem_filter.mpr ⟨hxS, hh⟩))).le
    _ = ((S \ T).card : ℝ) * z := by simp
    _ ≤ S.card * z := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) hz

/-- Every work edge has a marked endpoint. Apply the marked-edge estimate to the entire
edge set of each work cycle, with degrees still taken in `E`. -/
private lemma work_cap {K z : ℝ} {S : VS} {E : ES} (hc : Critical K S E) (hK : 1 ≤ K)
    (T : VS) (hz : 0 ≤ z) {t : ℕ} (ht : 2 * w z ≤ t) :
    NoLongCycle (onV E T \ onV E (degreeTail S (deg E) z)) t := by
  classical
  intro C hC hcy
  have hCE : C ⊆ E := hC.trans (Finset.sdiff_subset.trans (Thin.onV_sub ..))
  have hall : C.filter (fun e ↦ ∃ x ∈ e.toFinset, (deg E x : ℝ) ≤ z) = C := by
    apply Finset.filter_eq_self.mpr
    intro e he
    obtain ⟨x, hxe, hx⟩ := outside_endpoint (hCE he) (Finset.mem_sdiff.mp (hC he)).2
    exact ⟨x, hxe, (lt_of_not_ge (fun hh ↦ hx (Finset.mem_filter.mpr
      ⟨Thin.ends hc.valid (hCE he) hxe, hh⟩))).le⟩
  have hn := hc.marked_cycle_edges hK hcy hCE hz
  rw [hall] at hn
  exact_mod_cast hn.trans ht

/-- The exact excess-copy account of the division pays for the overlap even after weighting
by `q`; it also bounds the sum of the orders without an additive rounding error. -/
private lemma divide_work {T : VS} {F : ES} {q : ℝ} {t u : ℕ} (hv : Valid T F)
    (hcap : NoLongCycle F t) (ht : 3 ≤ t) (hq : 1 ≤ q) (hu : 8 * (t : ℝ) * q ≤ u) :
    ∃ bs, BagDivision T F u bs ∧ bagOrder bs ≤ 2 * T.card ∧
      ((overlapVerts bs).card : ℝ) * q ≤ T.card := by
  have htu : 8 * t ≤ u := by
    exact_mod_cast (le_mul_of_one_le_right (by positivity : 0 ≤ 8 * (t : ℝ)) hq).trans hu
  obtain ⟨bs, extra, div, horder, hover, hcharge⟩ := bag_division hv hcap ht htu
  have hmul : (extra : ℝ) * q * (8 * t) ≤ T.card * (8 * (t : ℝ)) := calc
    _ = extra * (8 * t * q) := by ring
    _ ≤ (extra : ℝ) * u := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
    _ ≤ 8 * T.card * (t : ℝ) := by exact_mod_cast hcharge
    _ = _ := by ring
  have ht₀ : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hbound := (mul_le_mul_iff_left₀ (by positivity : 0 < 8 * (t : ℝ))).mp hmul
  have he : extra ≤ T.card := by
    exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg extra) hq).trans hbound
  exact ⟨bs, div, by omega, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hover)
    (zero_le_one.trans hq)).trans hbound⟩

/-- Assemble the four disjoint edge accounts and the division at one selected scale. -/
private theorem window_of_band {K d : ℝ} {S : VS} {E : ES} (hc : Critical K S E) (hK : 1 ≤ K)
    (hb : DegreeBandBounds S (deg E) bandR bandTheta bandC d)
    (hq16 : 16 ≤ d ^ (1 / 1000 : ℝ)) (hlog : 1 + Real.log S.card ≤ d ^ (1 / 1000 : ℝ))
    (hmass : 2 * Real.log S.card ^ 3 ≤ d ^ (1 / 1000 : ℝ)) (hcap : 2 * w (d ^ bandR) ≤ d ^ (1.01 : ℝ)) :
    Nonempty (Window S E (d ^ (1 / 1000 : ℝ))) := by
  let q := d ^ (1 / 1000 : ℝ)
  let T := degreeTail S (deg E) (d ^ bandTheta)
  let B := degreeBand S (deg E) d bandR
  let H := degreeTail S (deg E) (d ^ bandR)
  let I := onV E T
  let upper := onV E H
  let lower := onV E (S \ T)
  let work := I \ upper
  let cross := E \ (I ∪ lower)
  let t := ⌈d ^ (1.01 : ℝ)⌉₊
  let u := ⌈d ^ (1.02 : ℝ)⌉₊
  have hd := (Real.one_le_exp (Real.sqrt_nonneg _)).trans hb.exp_sqrt_le
  have hd₀ := zero_le_one.trans hd
  have hθ : bandTheta ≤ 1 := by norm_num [bandTheta]
  have hBT : B ⊆ T := hb.band_subset_tail hθ
  have hHT : H ⊆ T := degreeTail_antitone S (deg E)
    (Real.rpow_le_rpow_of_exponent_le hd (hθ.trans one_lt_bandR.le))
  have hUI : upper ⊆ I := Finset.monotone_filter_right E fun _ _ hs ↦ hs.trans hHT
  have hi := Thin.onV_valid hc.valid T
  have hl := Thin.onV_valid hc.valid (S \ T)
  have hh := Thin.onV_valid hc.valid H
  have hIL : Disjoint I lower := induced_disjoint Finset.disjoint_sdiff E
  have hIC : Disjoint (I ∪ lower) cross := Finset.disjoint_sdiff
  have hd₁ : Disjoint upper lower := hIL.mono_left hUI
  have hd₂ : Disjoint (upper ∪ lower) cross := hIC.mono_left
    (Finset.union_subset (hUI.trans Finset.subset_union_left) Finset.subset_union_right)
  have hd₃ : Disjoint (upper ∪ lower ∪ cross) work := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff, hIL.symm.mono_right Finset.sdiff_subset⟩,
      hIC.symm.mono_right (Finset.sdiff_subset.trans Finset.subset_union_left)⟩
  have cover : upper ∪ lower ∪ cross ∪ work = E := calc
    _ = (upper ∪ work) ∪ lower ∪ cross := by ac_rfl
    _ = I ∪ lower ∪ cross := by rw [show upper ∪ work = I from Finset.union_sdiff_of_subset hUI]
    _ = E := Finset.union_sdiff_of_subset (Finset.union_subset (Thin.onV_sub ..) (Thin.onV_sub ..))
  have hq₁ : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 16).trans hq16
  obtain ⟨ht, htu, hu⟩ := WindowProof.cutoffs hd₀ hq16
  have hwork : NoLongCycle work t := work_cap hc hK T (Real.rpow_nonneg hd₀ bandR)
    (hcap.trans (Nat.le_ceil _))
  obtain ⟨bs, div, hsum, hov⟩ := divide_work (hi.edge_subset (show work ⊆ I from Finset.sdiff_subset))
    hwork ht hq₁ htu
  have hn : (1 : ℝ) < S.card := hK.trans_lt (hc.order_gt (zero_le_one.trans hK))
  have hL := Real.log_pos hn
  have hn₀ := zero_lt_one.trans hn
  have qpow : q ^ 1000 = d := by
    rw [show q = d ^ (1 / 1000 : ℝ) from rfl, ← Real.rpow_mul_natCast hd₀]; norm_num
  refine ⟨{ T := T, B := B, H := H, upper := upper, lower := lower, cross := cross, work := work,
            u := u, bags := bs, valid := hc.valid, t_sub := Finset.filter_subset .., b_sub := hBT,
            b_pos := ?_, tail := hb.tail_le, high_small := hb.high_le, high_valid := hh,
            lower_clear := Finset.sdiff_disjoint.mono_left hl.1, cover := cover, dis1 := hd₁,
            dis2 := hd₂, dis3 := hd₃, high_deg := ?_, band_deg := ?_, cross_small := ?_,
            log_small := hlog, div := div, sum_small := hsum, overlap_small := hov, order_small := hu }⟩
  · exact_mod_cast (div_pos hn₀ (by positivity)).trans_le hb.band_large
  · intro x hx
    exact qpow.le.trans (Finset.mem_filter.mp hx).2.1
  · intro x hx
    have h₁ : deg upper x = 0 := degree_off hh (fun hxH ↦
      (Finset.mem_filter.mp hx).2.2.not_ge (Finset.mem_filter.mp hxH).2)
    have h₂ : deg lower x = 0 := degree_off hl (fun hxL ↦ (Finset.mem_sdiff.mp hxL).2 (hBT hx))
    calc
      _ = deg (upper ∪ lower ∪ cross ∪ work) x := congrArg (deg · x) cover.symm
      _ ≤ _ := by rw [Thin.deg_add hd₃, Thin.deg_add hd₂, Thin.deg_add hd₁, h₁, h₂]; omega
  · have hz := Real.rpow_nonneg hd₀ bandTheta
    have hzq : d ^ bandTheta ≤ q := Real.rpow_le_rpow_of_exponent_le hd (by norm_num [bandTheta])
    have hnT : (S.card : ℝ) ≤ T.card * q := calc
      _ ≤ T.card * (2 * Real.log S.card ^ 3) := (div_le_iff₀ (by positivity)).mp
        (hb.band_large.trans (Nat.cast_le.mpr (Finset.card_le_card hBT)))
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)
    calc
      (cross.card : ℝ) ≤ S.card * d ^ bandTheta := cross_charge hc.valid hz
      _ ≤ (T.card * q) * q := mul_le_mul hnT hzq hz (by positivity)
      _ = _ := by ring

/-- A loopless graph has at most `|S|-1` neighbors at each vertex of `S`. -/
private lemma degree_lt_order {S : VS} {E : ES} (hv : Valid S E) (x : ℕ) (hx : x ∈ S) :
    deg E x < S.card := by
  rw [deg, Thin.star_eq hv]
  exact Finset.card_image_le.trans_lt (Finset.card_lt_card (Finset.filter_ssubset.mpr
    ⟨x, hx, fun he ↦ hv.2 _ he (Sym2.mk_isDiag_iff.mpr rfl)⟩))

/-- Use the circumference separator to produce an actual cycle, then apply the marked-vertex
count to it at the seed threshold of the band selection. -/
private lemma critical_band {K : ℝ} {S : VS} {E : ES} (hc : Critical K S E) (hK : 1 ≤ K)
    (hn : 9 ≤ S.card) (hseed : (S.card : ℝ) / Real.log S.card ^ 3 + w ((S.card : ℝ) ^ (1 / bandR)) ≤
      S.card / (96 * Real.log S.card ^ 2)) :
    ∃ d : ℝ, DegreeBandBounds S (deg E) bandR bandTheta bandC d := by
  have hsep : ShortCycleSeparator S E := by
    intro t hcap ht horder
    obtain ⟨A, B, k, b⟩ := balanced_split hc.valid hcap ht horder
    exact ⟨A, B, k, ⟨b.cover, b.disjointAB, b.disjointAK, b.disjointBK, b.largeA, b.largeB, b.noCross⟩,
      b.small⟩
  obtain ⟨C, hCE, hcy, hlong⟩ := hc.exists_long_cycle_of_separator hK hsep
  let z := (S.card : ℝ) ^ (1 / bandR)
  have hcount := hc.cycle_high_degree_count (z := z) hK hcy hCE (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hin : S.filter (fun x ↦ z < (deg E x : ℝ)) ⊆ degreeTail S (deg E) z :=
    Finset.monotone_filter_right S fun _ _ h ↦ h.le
  apply exists_degreeBand hn (degree_lt_order hc.valid)
  have hnum : (S.card : ℝ) / Real.log S.card ^ 3 ≤ C.card - w z := by
    dsimp only [z]; linarith only [hseed, hlong]
  exact hnum.trans (hcount.trans (Nat.cast_le.mpr (Finset.card_le_card hin)))

open Filter in
/-- For arbitrarily large prescribed scale, every sufficiently large critical parameter
supplies a degree window at least at that scale. No separator or band hypothesis is needed. -/
theorem critical_window (Q : ℝ) : ∃ K₀ : ℝ, ∀ {K S E}, K₀ ≤ K → Critical K S E →
    ∃ q : ℝ, Q ≤ q ∧ Nonempty (Window S E q) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (WindowProof.eventually_seed.and (WindowProof.eventually_scales Q))
  refine ⟨max 9 N, ?_⟩
  intro K S E hk hc
  have h9 : 9 ≤ K := (le_max_left ..).trans hk
  have hK : 1 ≤ K := by linarith only [h9]
  have hn := hc.order_gt (zero_le_one.trans hK)
  have hn₉ : 9 ≤ S.card := by exact_mod_cast h9.trans hn.le
  obtain ⟨hseed, hscales⟩ := hN S.card (((le_max_right ..).trans hk).trans hn.le)
  obtain ⟨d, hb⟩ := critical_band hc hK hn₉ hseed
  obtain ⟨hq, hlog, hmass, hcap⟩ := hscales d hb.exp_sqrt_le
  exact ⟨_, (le_max_left ..).trans hq, window_of_band hc hK hb ((le_max_right ..).trans hq) hlog hmass hcap⟩

end EG
