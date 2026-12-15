import Submission.Charts

/-!
# Norm control and the extraction of triples

Outside a finite set of places the template bounds are sharp. Apply agreement to
norm-preservation tests for inverse transition maps. This controls all wires of the
regular windows simultaneously. For the finitely many other places, use larger
windows, remove the union of the exceptional sets, and retain a positive density of
marked triples with uniformly bounded transport factors.
-/

/- Sharp operator bounds outside finitely many places. -/
namespace Four
noncomputable section
open Finset

/-- Away from the exceptional places for the covering coefficients, every
nonzero template has unit mass and every spanning family detects the peak. -/
theorem exactLemma : ExactLemma := by
  intro K _ A J _ _
  obtain ⟨D, hD⟩ := coverLemma A K J
  obtain ⟨S, hS⟩ := outsideLemma D
  refine ⟨S, ?_⟩
  intro v hv
  obtain ⟨hNA, hunit⟩ := hS v hv
  have hle (x : K) (hx : x ∈ D) : modulus v x ≤ 1 := by
    by_cases hz : x = 0
    · simp [hz]
    · exact (hunit x hx hz).le
  have hmass (w : KV K J) (hw : Based A w) : mass (modulus v) w ≤ 1 :=
    mass_le.mpr fun j => hle _ (hD.1 w hw j)
  refine ⟨mass_bound hNA, ?_, ⟨le_rfl, ?_, ?_, ?_⟩⟩
  · intro w hw hw0
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.mp hw0
    refine le_antisymm (hmass w hw) ?_
    rw [← hunit _ (hD.1 w hw j) hj]
    exact mass_le.mp le_rfl j
  · intro G w hw
    simpa only [one_mul, mul_one] using (mass_bound hNA G w).trans
      (mul_le_mul_of_nonneg_left (hmass w hw) (peak_nn _ _))
  · intro G Y hY hlt hspan
    have expand := hD.2.1 Y hY hspan
    rcases Y.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨j⟩ := ‹Nonempty J›
      obtain ⟨a, _, ha⟩ := expand j
      have hj := congrFun ha j
      simp at hj
    -- Each basis vector expands with coefficients of modulus at most one.
    obtain ⟨w, hw, hmax⟩ := Y.exists_max_image (fun y => mass (modulus v) (G y)) hne
    simp only [one_mul] at hlt
    apply (hlt w hw).not_ge
    refine peak_le.mpr fun j => ?_
    obtain ⟨a, ha, he⟩ := expand j
    rw [← he, map_sum]
    refine mass_ultra hNA Y _ (mass_nn _ _) ?_
    intro y hy
    rw [map_smul, mass_smul]
    exact (mul_le_of_le_one_left (mass_nn _ _) (hle _ (ha y hy))).trans (hmax y hy)
  · intro x y z hx hy hz a b hab
    obtain ⟨ha, hb, _⟩ := hD.2.2 x y z hx hy hz a b hab
    simp [hunit a ha hab.1, hunit b hb hab.2.1]

end
end Four

/- Uniform operator bounds at a finite set of places. -/
namespace Four
noncomputable section
open Finset

variable {K : FieldR} {J : Type} [Fintype J] [Nonempty J]

/-- The loss for a linear combination is at most the number of terms times
an upper bound on the moduli of the coefficients. -/
private lemma mass_expansion {ι : Type} (v : Abs K) (G : Op K J) (L : Finset ι)
    (a : ι → K) (x : ι → KV K J) {F M : ℝ} (hF : 0 ≤ F)
    (ha : ∀ i ∈ L, v (a i) ≤ F) (hx : ∀ i ∈ L, mass v (G (x i)) ≤ M) :
    mass v (G (∑ i ∈ L, a i • x i)) ≤ (L.card : ℝ) * F * M := by
  rw [map_sum]
  refine (mass_sum v L _).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro i hi
  rw [map_smul, mass_smul]
  exact mul_le_mul (ha i hi) (hx i hi) (mass_nn _ _) hF

/-- A spanning family must detect the peak, since it expands each coordinate
vector with coefficients in the cover. -/
private lemma peak_of_span {A : Finset ℝ} {D : Finset K} (hD : Covers A K J D)
    (v : Abs K) {F : ℝ} (hF : 0 ≤ F) (hv : ∀ x ∈ D, v x ≤ F)
    (G : Op K J) (Y : Finset (KV K J)) (hY : ∀ w ∈ Y, Based A w)
    (hs : Submodule.span ℝ (castVec '' (Y : Set (KV K J))) = ⊤) :
    ∃ w ∈ Y, peak v G ≤ (Y.card : ℝ) * F * mass v (G w) := by
  have expand := hD.2.1 Y hY hs
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨a, _, ha⟩ := expand j
    have hj := congrFun ha j
    simp at hj
  obtain ⟨w, hw, hmax⟩ := Y.exists_max_image (fun y => mass v (G y)) hne
  refine ⟨w, hw, peak_le.mpr fun j => ?_⟩
  obtain ⟨a, ha, he⟩ := expand j
  rw [← he]
  exact mass_expansion v G Y a id hF (fun y hy => hv _ (ha y hy)) hmax

private lemma coeff_lower (v : Abs K) {x : K} {C : ℝ} (hx : x ≠ 0)
    (hinv : v (x⁻¹) ≤ C) : 1 ≤ C * v x := by
  calc
    1 = v (x⁻¹ * x) := by rw [inv_mul_cancel₀ hx, map_one]
    _ = v (x⁻¹) * v x := map_mul v _ _
    _ ≤ C * v x := mul_le_mul_of_nonneg_right hinv (v.nonneg _)

/-- One capacity suffices for all places in a finite set: both coordinate
expansions and spanning-family expansions have uniformly bounded length. -/
theorem boundLemma : BoundLemma := by
  classical
  intro K _ A J _ _ S
  obtain ⟨D, hD⟩ := coverLemma A K J
  let B := (basedFinite A K J).toFinset
  obtain ⟨M, hM⟩ := ((S ×ˢ D).finite_toSet.image (fun p => modulus p.1 p.2)).bddAbove
  let F := max 1 M
  have hF : 1 ≤ F := le_max_left _ _
  have hF0 := zero_le_one.trans hF
  let C := (↑(B.card + Fintype.card J + 1) : ℝ) * F
  have hsize (n : ℕ) (hn : n ≤ B.card + Fintype.card J + 1) : (n : ℝ) * F ≤ C :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hF0
  have hFC : F ≤ C := by simpa using hsize 1 (by omega)
  have hC := hF.trans hFC
  refine ⟨C, hC, ?_⟩
  intro v hv
  have hmod (x : K) (hx : x ∈ D) : modulus v x ≤ F :=
    le_max_of_le_right (hM ⟨(v, x), mem_product.mpr ⟨hv, hx⟩, rfl⟩)
  refine ⟨hC, ?_, ?_, ?_⟩
  · intro G w hw
    conv_lhs => rw [pi_eq_sum_univ' w]
    refine (mass_expansion (modulus v) G univ w (fun j => Pi.single j 1) hF0
      (fun j _ => hmod _ (hD.1 w hw j)) (fun j _ => peak_le.mp le_rfl j)).trans ?_
    rw [card_univ]
    exact mul_le_mul_of_nonneg_right (hsize _ (by omega)) (peak_nn _ _)
  · intro G Y hY hlt hs
    obtain ⟨w, hw, hpeak⟩ := peak_of_span hD (modulus v) hF0 hmod G Y hY hs
    have hsub : Y ⊆ B := fun y hy => (Set.Finite.mem_toFinset _).mpr (hY y hy)
    have hcard := card_le_card hsub
    exact (hlt w hw).not_ge (hpeak.trans (mul_le_mul_of_nonneg_right
      (hsize Y.card (by omega)) (mass_nn _ _)))
  · intro x y z hx hy hz a b hab
    obtain ⟨ha, hb, ha', hb'⟩ := hD.2.2 x y z hx hy hz a b hab
    have hcoeff (t : K) (ht : t ∈ D) := (hmod t ht).trans hFC
    exact ⟨hcoeff _ ha, coeff_lower _ hab.1 (hcoeff _ ha'),
      hcoeff _ hb, coeff_lower _ hab.2.1 (hcoeff _ hb')⟩

end
end Four

/- Control of three-point relations under a change of representatives. -/
namespace Four
noncomputable section

variable {K : FieldR} {J : Type}

/-- Pull a relation back through `G`, including uniqueness of its coefficients. -/
private lemma pullRel {G : Iso K J} {x y z u v w : KV K J} {r s t a b : K}
    (h : Rel u v w a b) (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hx : G x = r • u) (hy : G y = s • v) (hz : G z = t • w) :
    Rel x y z (r * a / s) (r * b / t) := by
  obtain ⟨ha, hb, he, hu⟩ := h
  have orig (c d : K) : u = c • v + d • w ↔ a = c ∧ b = d := by
    refine ⟨hu c d, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact he
  have pull (c d : K) : x = c • y + d • z ↔ r * a / s = c ∧ r * b / t = d := by
    rw [← G.injective.eq_iff, map_add, map_smul, map_smul, hx, hy, hz,
      ← mul_smul, ← mul_smul, ← eq_inv_smul_iff₀ hr, smul_add,
      ← mul_smul, ← mul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul, orig,
      eq_div_iff hr, eq_div_iff hr, div_eq_iff hs, div_eq_iff ht, mul_comm r a, mul_comm r b]
  exact ⟨div_ne_zero (mul_ne_zero hr ha) hs, div_ne_zero (mul_ne_zero hr hb) ht,
    (pull _ _).mpr ⟨rfl, rfl⟩, fun c d => (pull c d).mp⟩

/-- Two factors of `C` come from comparing the masses to the peak, the third
from the coefficient. -/
private lemma compared_of_bounds {C p x y a : ℝ} (hC : 0 ≤ C) (hy : 0 ≤ y)
    (hxu : x ≤ C * p) (hxl : p ≤ C * x) (hyu : y ≤ C * p) (hyl : p ≤ C * y)
    (hau : a ≤ C) (hal : 1 ≤ C * a) : Compared (C^3) x (a * y) := by
  have mulC {u t : ℝ} (h : u ≤ t) : C * u ≤ C * t := mul_le_mul_of_nonneg_left h hC
  have hlo : y ≤ C * (a * y) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hy hal
  have hhi : a * y ≤ C * y := mul_le_mul_of_nonneg_right hau hy
  simp only [Compared, pow_succ, pow_zero, one_mul, mul_assoc]
  exact ⟨hxu.trans (mulC (hyl.trans (mulC hlo))), hhi.trans (mulC (hyu.trans (mulC hxl)))⟩

variable [Fintype J] [Nonempty J]

/-- The same positive factor `v r` occurs on both sides of the comparison. -/
private lemma compared_of_scaled {v : Abs K} {D : ℝ} {r s a : K} {x y u w : KV K J}
    (hr : r ≠ 0) (hs : s ≠ 0) (hx : x = r • u) (hy : y = s • w)
    (h : Compared D (mass v x) (v (r * a / s) * mass v y)) :
    Compared D (mass v u) (v a * mass v w) := by
  rw [hx, hy, mass_smul, mass_smul, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hs,
    map_mul, mul_assoc] at h
  constructor
  · apply (mul_le_mul_iff_right₀ (v.pos hr)).mp
    rw [mul_left_comm (v r) D]
    exact h.1
  · apply (mul_le_mul_iff_right₀ (v.pos hr)).mp
    rw [mul_left_comm (v r) D]
    exact h.2

theorem controlLemma : ControlLemma := by
  intro K J _ _ A C v cap V w L G hbase hscale hlow i hi j hj k hk a b hrel
  obtain ⟨r, hr, ei⟩ := hscale i hi
  obtain ⟨s, hs, ej⟩ := hscale j hj
  obtain ⟨t, ht, ek⟩ := hscale k hk
  have h := pullRel (G := G) hrel hr hs ht ei ej ek
  obtain ⟨hau, hal, hbu, hbl⟩ :=
    cap.coeff _ _ _ (hbase i hi) (hbase j hj) (hbase k hk) _ _ h
  have hC : 0 ≤ C := zero_le_one.trans cap.one
  have upper (l : Wire) (hl : l ∈ L) : mass v (G (V l)) ≤ C * peak v G.toLinearMap :=
    cap.upper G.toLinearMap _ (hbase l hl)
  exact ⟨compared_of_scaled hr hs ei ej (compared_of_bounds hC (mass_nn v _)
      (upper i hi) (hlow i hi) (upper j hj) (hlow j hj) hau hal),
    compared_of_scaled hr ht ei ek (compared_of_bounds hC (mass_nn v _)
      (upper i hi) (hlow i hi) (upper k hk) (hlow k hk) hbu hbl)⟩

end
end Four

/- Propagation of exact norm control by agreement of peak tests. -/
namespace Four
noncomputable section
open Finset

/-- Off the two defect sets for `B` and `P.comp B`, the test on a
representative is equivalent to multiplicativity of the two peaks. -/
theorem matchLemma : MatchLemma := by
  classical
  intro d K A ρ v hv L hs U V w hV hb B hB P
  let D (Q : Op K (Ext d)) := L.filter fun l => mass v (Q (V l)) < peak v Q
  have small (Q : Op K (Ext d)) : ((D Q).card : ℝ) ≤ ρ := by
    simpa only [D, one_mul] using defectLemma hv.sharp hs hV hb Q
  have good (Q : Op K (Ext d)) (l : Wire) (hl : l ∈ L) (hg : l ∉ D Q) :
      mass v (Q (V l)) = peak v Q := by
    refine le_antisymm ?_ (le_of_not_gt fun hlt => hg (mem_filter.mpr ⟨hl, hlt⟩))
    simpa only [one_mul] using hv.sharp.upper Q _ (hb l hl)
  let Q := P.comp B.toLinearMap
  have hu : ((D Q ∪ D B.toLinearMap).card : ℝ) ≤ 2 * ρ := by
    rw [two_mul]
    refine le_trans ?_ (add_le_add (small Q) (small B.toLinearMap))
    exact_mod_cast card_union_le _ _
  unfold Near
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hu
  intro l hl
  obtain ⟨hl, hne⟩ := mem_filter.mp hl
  by_contra hn
  rw [mem_union, not_or] at hn
  apply hne
  apply propext
  rw [← good Q l hl hn.1, ← good B.toLinearMap l hl hn.2]
  obtain ⟨r, hr, he⟩ := hB l hl
  change MatchTest v P w l ↔ mass v (P (B (V l))) = peak v P * mass v (B (V l))
  unfold MatchTest
  rw [he, map_smul, mass_smul, mass_smul, mul_left_comm (peak v P) (v r)]
  exact ⟨congrArg (v r * ·), mul_left_cancel₀ (v.pos hr).ne'⟩

/-- Test the inverse transition of a regular window. The base window forces
its peak test to be true, giving a lower bound on *every* template vector. -/
theorem shieldLemma (hc : ControlLemma) : ShieldLemma := by
  intro d K A ρ W G H T w board ground v hv i hi
  have broad (j : Z) (hj : j ∈ G) : Broad (fun l : ↥(W j) => pointLift d l) :=
    broadLemma (board.light j hj) (Finset.Subset.refl _) (board.wide j hj)
  have hiG := board.sub hi
  obtain ⟨U, V, hV, hb⟩ := board.code i hiG
  obtain ⟨B, hB⟩ := (descentLemma (broad i hiG) hV (ground.written i hi)).2
  let P := B.symm.toLinearMap
  let f := MatchTest v P w
  let R : ℝ := (dim d + 2) * ρ
  have relax {j : Z} {b : Prop} (h : Near (W j) f b (2 * ρ)) : Near (W j) f b R :=
    le_trans h (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) board.nn)
  -- In uncoded windows the test holds wherever the representative vanishes.
  have uniform (j : Z) (hj : j ∈ G) : ∃ b : Prop, Near (W j) f b R := by
    rcases ground.split j hj with hw | hfew
    · obtain ⟨U', V', hV', hb'⟩ := board.code j hj
      obtain ⟨B', hB'⟩ := (descentLemma (broad j hj) hV' hw).2
      exact ⟨_, relax (matchLemma hv (board.light j hj) hV' hb' B' hB' P)⟩
    · refine ⟨True, ?_⟩
      have hr : dim d * ρ ≤ R :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) board.nn
      unfold Near
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hfew.trans hr)
      intro l hl
      simp only [mem_filter] at hl ⊢
      refine ⟨hl.1, fun he => hl.2 (eq_true ?_)⟩
      simp [f, MatchTest, he]
  -- At the base the transition is the identity, so its peak is one.
  obtain ⟨j, hj, hbase⟩ := ground.base
  have href : Near (W j) f True R := by
    apply relax
    have h := matchLemma hv (board.light j (board.sub hj)) (ground.written j hj) hbase
      (w := w) (LinearEquiv.refl K _) (fun l _ => ⟨1, one_ne_zero, (one_smul K (w l)).symm⟩) P
    simpa [f, LinearEquiv.refl_toLinearMap, peak_id] using h
  have htest := relax (matchLemma hv (board.light i hiG) hV hb B hB P)
  have he : peak v (P.comp B.toLinearMap) = peak v P * peak v B.toLinearMap :=
    (board.agree f uniform j hj i hi True _ href htest).mp trivial
  have hid : P.comp B.toLinearMap = LinearMap.id := B.symm_comp
  rw [hid, peak_id] at he
  have hlow (l : Wire) (hl : l ∈ W i) : peak v B.toLinearMap ≤ 1 * mass v (B (V l)) := by
    have hu := hv.units _ (hb l hl) ((hV l hl).ne_zero (pointLift_ne d l))
    have h := hv.strictBound P (B (V l))
    change mass v (P.comp B.toLinearMap (V l)) ≤ _ at h
    rw [hid, LinearMap.id_apply, hu] at h
    calc
      peak v B.toLinearMap = 1 * peak v B.toLinearMap := (one_mul _).symm
      _ ≤ peak v P * mass v (B (V l)) * peak v B.toLinearMap :=
        mul_le_mul_of_nonneg_right h (peak_nn _ _)
      _ = 1 * mass v (B (V l)) := by rw [mul_right_comm, ← he]
  simpa only [one_pow] using hc hv.sharp hb hB hlow

end
end Four

/- Simultaneous norm control outside a small union of exceptional sets. -/
namespace Four
noncomputable section
open Finset

/-- Use one bounded template for the whole coded family, discarding at most
`r` wires per place where its transition map contracts too much. -/
theorem shelterLemma (hc : ControlLemma) : ShelterLemma := by
  classical
  intro d K _ B r S C hB hcap L T w hs hcatalog M hsub hwide hw
  obtain ⟨U, V, hV, hb⟩ := codeLemma hB (hcatalog M hsub hw.written)
  obtain ⟨G, hG⟩ := (descentLemma (broadLemma hs hsub hwide) hV hw).2
  let E (v : Place K) := M.filter fun l =>
    C * mass (modulus v) (G (V l)) < peak (modulus v) G.toLinearMap
  refine ⟨S.biUnion E, ?_, ?_⟩
  · calc
      _ ≤ ∑ v ∈ S, ((E v).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _v ∈ S, r := sum_le_sum fun v hv =>
        defectLemma (hcap v hv) (hs.sub hsub) hV hb G.toLinearMap
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  · intro v hv
    refine hc (hcap v hv) (V := V) (G := G) (fun l hl => hb l (mem_sdiff.mp hl).1)
      (fun l hl => hG l (mem_sdiff.mp hl).1) ?_
    intro l hl
    obtain ⟨hm, hout⟩ := mem_sdiff.mp hl
    exact le_of_not_gt fun h => hout (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hm, h⟩⟩)

end
end Four

/- Selecting a listed window with many live regular centers. -/
namespace Four.Scene
noncomputable section
open Filter MeasureTheory Finset

variable {g : ℝ}

private def liveCenter (H : Set (Scene g)) : Set (Scene g) :=
  {x | x.live 0} ∩ H

/-- Even after discarding the exceptional centers, a positive fraction are live. -/
private lemma liveCenter_frequent {d : ℕ} {μ : Law g} (h : Cloud d μ)
    {H : Set (Scene g)} (hH : High μ (density μ / 2) H) : Frequent μ (liveCenter H) := by
  let L := {x : Scene g | x.live 0}
  have hL : MeasurableSet L := (clopen_live 0).isClosed.measurableSet
  have hev : event = L.indicator (1 : Scene g → ℝ) := by
    funext x
    simp [event, L, Set.indicator]
  have hd : density μ = (μ : Measure (Scene g)).real L := by
    rw [density, hev, integral_indicator_one hL]
  refine ⟨hL.inter hH.1, ?_⟩
  have hs : L ⊆ liveCenter H ∪ Hᶜ := by
    intro x hx
    by_cases hxH : x ∈ H
    · exact Or.inl ⟨hx, hxH⟩
    · exact Or.inr hxH
  have hle := (measureReal_mono (μ := (μ : Measure (Scene g))) hs).trans
    (measureReal_union_le _ _)
  linarith only [h.density, hd, hH.2, hle]

/-- Test the frequency before clearing the denominator, so measurability follows
immediately from that of the averages. -/
private lemma high_visits {μ : Law g} (he : Extremal (Invar g) μ)
    {E : Set (Scene g)} (hE : Frequent μ E) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, High μ τ
      {x | (μ : Measure (Scene g)).real E / 2 < (act g).avg n (E.indicator 1) x} := by
  have hm : Measurable (E.indicator (1 : Scene g → ℝ)) := measurable_const.indicator hE.1
  refine highLemma μ hτ (fun n => measurableSet_lt measurable_const
    ((act g).measurable_avg n hm)) ?_
  have ha := (act g).avg_ae he (f := E.indicator 1)
    ((integrable_const (1 : ℝ)).indicator hE.1) hm
  rw [integral_indicator_one hE.1] at ha
  filter_upwards [ha] with x hx
  exact hx.eventually_const_lt (half_lt_self hE.2)

/-- Visits from the shifted scene are exactly the team in the translated square. -/
private lemma team_avg (x : Scene g) (H : Set (Scene g)) (i : Z) (n : ℕ) :
    (act g).avg n ((liveCenter H).indicator 1) ((act g).shift i x) =
      ((x.team H i n).card : ℝ) / (sq n).card := by
  classical
  simp only [Act.avg, Set.indicator, Pi.one_apply, sum_boole]
  rw [team, sqAt, filter_map, card_map]
  congr 3
  refine filter_congr fun j _ => ?_
  change (act g).shift j ((act g).shift i x) ∈ liveCenter H ↔
    x.live (j + i) ∧ (act g).shift (j + i) x ∈ H
  rw [← (act g).add]
  simp only [liveCenter, Set.mem_inter_iff, Set.mem_ofPred_eq, live_shift, zero_add]

/-- Choose a common scale for the catalog test and the team frequency test. -/
theorem teamLemma : TeamLemma := by
  intro g d μ h H hH K hK s
  have hc := liveCenter_frequent h hH
  let p := (μ : Measure (Scene g)).real (liveCenter H)
  have hp : 0 < p := hc.2
  obtain ⟨ε, hε, hscale⟩ := exists_pos_mul_lt hp ((dim d : ℝ) + s)
  have ht : (0 : ℝ) < 1 / 3 := by norm_num
  obtain ⟨n, hn, hv, B, hB, hl⟩ := ((eventually_gt_atTop 0).and
    ((high_visits h.ext hc ht).and (listed h K hK ε hε (1/3) ht))).exists
  have hi := hv.inter hl
  refine ⟨ε, n, B, _, hε, hn, hB, ⟨hi.1, ?_⟩, ?_⟩
  · have hb := hi.2
    rw [probReal_compl_eq_one_sub hi.1] at hb
    linarith only [hb]
  · intro x i hx
    refine ⟨sight_listed hx.2, ?_⟩
    have hav : p / 2 < (act g).avg n ((liveCenter H).indicator 1) ((act g).shift i x) := hx.1
    rw [team_avg, lt_div_iff₀ (Nat.cast_pos.mpr (sq_card_pos n)), sq_card] at hav
    push_cast at hav
    calc
      _ ≤ (2 * (n : ℝ) + 1) * (p / 2 * (2 * n + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hscale.le (Nat.cast_nonneg n)).trans
          (by linarith only [hp])
      _ = p / 2 * (2 * (n : ℝ) + 1)^2 := by ring
      _ < _ := hav

end
end Four.Scene

/- The short paths needed to turn bounded local transports into a finite
alphabet of coefficients on a dense set of triples. -/
namespace Four
noncomputable section
open Finset

/-- One vertex dominates the second vertices of a dense subfamily. -/
def FocusLemma := ∀ δ : ℝ, 0 < δ → ∃ σ : ℝ, 0 < σ ∧
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (p q : κ → ι),
    Function.Injective (fun e => (p e,q e)) → ∀ n : ℕ, 0 < n → Fintype.card ι ≤ n →
    δ*(n:ℝ)^2 ≤ Fintype.card κ →
    ∃ (i : ι) (L : Finset κ), σ*(n:ℝ)^2 ≤ L.card ∧
      ∀ e ∈ L, ∃ h, p h = i ∧ q h = q e

variable {K : FieldR} [NumberField K] {J ι κ : Type} [Fintype J] [Nonempty J]

open scoped Classical in
def rate (S : Finset (Place K)) (C : ℝ) (v : Place K) : ℝ := if v ∈ S then C else 1

/-- A three-part incidence system, with transport bounded at all places. -/
structure Paid (K : FieldR) [NumberField K] (J ι κ : Type) [Fintype J] [Nonempty J]
    (S : Finset (Place K)) (C : ℝ) where
  u : ι → Vec J
  honest : Faithful u
  T : Coord J
  w : ι → KV K J
  chart : ∀ i, Shows T (u i) (w i)
  nz : ∀ i, w i ≠ 0
  p : κ → ι
  q : κ → ι
  r : κ → ι
  inj : Function.Injective (fun e => (p e,q e))
  a : κ → K
  b : κ → K
  rel : ∀ e, Rel (w (p e)) (w (q e)) (w (r e)) (a e) (b e)
  bounds : ∀ e v, Balanced (modulus v) (rate S C v)
    (w (p e)) (w (q e)) (w (r e)) (a e) (b e)

/-- Arbitrarily dense paid systems with a fixed height budget. -/
def Market (d : ℕ) (K : FieldR) [NumberField K] :=
  ∃ (S : Finset (Place K)) (C δ : ℝ), 1 ≤ C ∧ 0 < δ ∧ ∀ N : ℕ,
    ∃ (n : ℕ), N ≤ n ∧ ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ),
      Fintype.card ι ≤ n ∧ δ*(n:ℝ)^2 ≤ Fintype.card κ ∧ Nonempty (Paid K (Ext d) ι κ S C)

def PathLemma := ∀ {K : FieldR} [NumberField K] {J ι κ : Type} [Fintype J] [Nonempty J]
    {S : Finset (Place K)} {C : ℝ}, 1 ≤ C → ∀ P : Paid K J ι κ S C,
    ∀ (i : ι) (L : Finset κ), (∀ e ∈ L, ∃ h, P.p h = i ∧ P.q h = P.q e) →
    ∃ X Y Z : ι → K, (∀ i, X i ≠ 0 ∧ Y i ≠ 0 ∧ Z i ≠ 0) ∧
      ∀ e ∈ L, ∀ v : Place K,
        modulus v (X (P.p e) * P.a e / Y (P.q e)) ≤ rate S (C^6) v ∧
        modulus v (X (P.p e) * P.b e / Z (P.r e)) ≤ rate S (C^6) v

def StopLemma := ∀ (d : ℕ) (K : FieldR) [NumberField K], ¬ Market d K

namespace Scene

def MarketLemma := ∀ {g : ℝ} {d : ℕ} {μ : Law g}, Cloud d μ →
    ∃ (K : FieldR) (_ : NumberField K), Market d K
end Scene
end
end Four

/- Selection of the triples used in the final obstruction. -/
namespace Four
noncomputable section
open Finset

theorem shield : ShieldLemma := shieldLemma controlLemma
theorem shelter : ShelterLemma := shelterLemma controlLemma

namespace Scene
variable {g : ℝ} {d : ℕ} {K : FieldR} [NumberField K]

open scoped Classical in
def Fruit (x : Scene g) (T : Coord (Ext d)) (w : Wire → KV K (Ext d))
    (S : Finset (Place K)) (C : ℝ) (j : Z) :=
  x.live j ∧ (∀ k, Shows T (pointLift d (x.line j k)) (w (x.line j k))) ∧
    ∀ v : Place K, Controlled (modulus v) (rate S C v) w (univ.image (x.line j))

def PickLemma := ∀ {g : ℝ} {d : ℕ} {K : FieldR} [NumberField K] {S : Finset (Place K)}
    {A B : Finset ℝ} {ρ C ε : ℝ} {G H : Set (Scene g)} {m n : ℕ}
    {x : Scene g} {T : Coord (Ext d)} {w : Wire → KV K (Ext d)},
    x.Fine → 0 < m → 0 < n → 0 < ε →
    Board d K A ρ (fun j => x.sight j m) (x.centers G) (x.centers H) →
    Grounded d K A ρ (fun j => x.sight j m) (x.centers G) (x.centers H) T w →
    (∀ v ∉ S, ExactPlace A (modulus v) (Ext d)) →
    (↑B : Set ℝ) ⊆ (↑K : Set ℝ) → (∀ v ∈ S, Capacity B (modulus v) (Ext d) C) →
    ∀ i, Listed d K ε n B (x.sight i n) →
      (2*(n:ℝ)+1)*((dim d + (S.card:ℝ))*(ε*n)) < ((x.team H i n).card:ℝ) →
      ∃ j ∈ sqAt i n, Fruit x T w S (C^3) j

def GatherLemma := ∀ {g : ℝ} {d : ℕ} {K : FieldR} [NumberField K] {S : Finset (Place K)}
    {C δ : ℝ} {x : Scene g} {T : Coord (Ext d)} {w : Wire → KV K (Ext d)}
    {E : Set (Scene g)} {R n : ℕ} {L : Finset Wire} {V : Finset Z},
  0 < g → Flood d E R n δ x L V →
  (∀ i ∈ V, ∃ j ∈ sqAt i R, Fruit x T w S C j) →
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ), Fintype.card ι ≤ n ∧
      (δ/(sq R).card)*(n:ℝ)^2 ≤ Fintype.card κ ∧ Nonempty (Paid K (Ext d) ι κ S C)

end Scene
end
end Four

/- Picking a live event whose wires are controlled at every place. -/
namespace Four.Scene
noncomputable section
open Finset

variable {g : ℝ}

/-- A family meeting every event of a dense team must itself be large.
Translate the square and its wires together to use the incidence bound at zero. -/
private lemma team_cover_large {x : Scene g} {H : Set (Scene g)} {i : Z} {n : ℕ} {t : ℝ}
    (hdense : (2 * (n : ℝ) + 1) * t < ((x.team H i n).card : ℝ)) {D : Finset Wire}
    (hit : ∀ j ∈ x.team H i n, ∃ k, x.line j k ∈ D) : t < (D.card : ℝ) := by
  classical
  have hcount := ((act g).shift i x).touches_card n (D.image (Wire.move i))
  rw [card_image_of_injective _ (Wire.move_inj i)] at hcount
  have hle : (x.team H i n).card ≤ (2*n+1) * D.card := by
    refine le_trans ?_ hcount
    refine card_le_card_of_injOn (fun j => j - i) ?_ (fun _ _ _ _ he => sub_left_inj.mp he)
    intro j hj
    obtain ⟨k, hk⟩ := hit j hj
    obtain ⟨hs, hl, _⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_sqAt.mp hs, ?_, k, ?_⟩
    · simpa only [live_shift, sub_add_cancel] using hl
    · rw [line_shift, sub_add_cancel]
      exact mem_image_of_mem _ hk
  refine lt_of_mul_lt_mul_left (hdense.trans_le ?_) (by positivity)
  exact_mod_cast hle

/-- The team patch supports simultaneous control on all but a small set of wires.
The density bound leaves a whole event untouched by that deletion. -/
theorem pickLemma : PickLemma := by
  classical
  intro g d K _ S A B ρ C ε G H m n x T w hx hm hn hε hboard hground hexact hB hcap i hlist hdense
  let P := x.team H i n
  let M := x.patch P
  have hline (j : Z) (hj : j ∈ P) (k : Slot) : x.line j k ∈ M :=
    x.mem_patch.mpr ⟨j, hj, (mem_filter.mp hj).2.1, k, rfl⟩
  have hlocal (j : Z) (hl : x.live j) (k : Slot) : x.line j k ∈ x.sight j m :=
    hx.sight_event hm (by simp [mem_sqAt, mem_sq]) hl k
  have hsub : M ⊆ x.sight i n := by
    intro l hl
    obtain ⟨j, hj, hlive, k, rfl⟩ := x.mem_patch.mp hl
    exact hx.sight_event hn (mem_filter.mp hj).1 hlive k
  have hcoded : Coded (pointLift d) M T w := by
    intro l hl
    obtain ⟨j, hj, hlive, k, rfl⟩ := x.mem_patch.mp hl
    exact hground.written j (mem_filter.mp hj).2.2 _ (hlocal j hlive k)
  have hwide : (dim d : ℝ) * (ε*n) < (M.card : ℝ) := by
    refine lt_of_le_of_lt ?_ (team_cover_large hdense fun j hj => ⟨0, hline j hj 0⟩)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)
  obtain ⟨D, hD, hctrl⟩ := Four.shelter hB hcap hlist.1 hlist.2 M hsub hwide hcoded
  have hsurvive : ∃ j ∈ P, ∀ k, x.line j k ∉ D := by
    by_contra! hit
    refine (team_cover_large hdense hit).not_ge (hD.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
  obtain ⟨j, hj, havoid⟩ := hsurvive
  obtain ⟨hsq, hlive, hcenter⟩ := mem_filter.mp hj
  refine ⟨j, hsq, hlive, fun k => hcoded _ (hline j hj k), ?_⟩
  intro v
  by_cases hv : v ∈ S
  · rw [rate, if_pos hv]
    exact (hctrl v hv).sub (image_subset_iff.mpr fun k _ =>
      mem_sdiff.mpr ⟨hline j hj k, havoid k⟩)
  · rw [rate, if_neg hv]
    exact (Four.shield hboard hground (hexact v hv) j hcenter).sub
      (image_subset_iff.mpr fun k _ => hlocal j hlive k)

end
end Four.Scene

/- Gathering controlled events into a dense system of paid triples. -/
namespace Four.Scene
noncomputable section
open Finset

/-- Each selected event covers at most one square's worth of centers, and all
its incident wires belong to the secured family of the flood. -/
private lemma gather_support {g δ : ℝ} {d R n : ℕ} {E : Set (Scene g)} {x : Scene g}
    {L : Finset Wire} {V : Finset Z} {F : Z → Prop} (hf : Flood d E R n δ x L V)
    (hnear : ∀ i ∈ V, ∃ j ∈ sqAt i R, F j) :
    ∃ P : Finset Z, (δ / (sq R).card) * (n : ℝ)^2 ≤ P.card ∧ x.patch P ⊆ L ∧
      ∀ j ∈ P, F j := by
  classical
  let P := (V.biUnion fun i => sqAt i R).filter F
  have hcover : V ⊆ P.biUnion (fun j => sqAt j R) := by
    intro i hi
    obtain ⟨j, hj, hF⟩ := hnear i hi
    have hjP : j ∈ P := mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi, hj⟩, hF⟩
    refine mem_biUnion.mpr ⟨j, hjP, ?_⟩
    rw [mem_sqAt, mem_sq, norm_sub_rev]
    exact mem_sq.mp (mem_sqAt.mp hj)
  refine ⟨P, ?_, ?_, fun _ hj => (mem_filter.mp hj).2⟩
  · have hcnt : V.card ≤ P.card * (sq R).card :=
      (card_le_card hcover).trans
        (card_biUnion_le_card_mul _ _ _ fun j _ => (sqAt_card j R).le)
    rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (sq_card_pos R))]
    exact hf.many.trans (by exact_mod_cast hcnt)
  · intro l hl
    obtain ⟨j, hj, hlive, k, hk⟩ := x.mem_patch.mp hl
    obtain ⟨i, hi, hij⟩ := mem_biUnion.mp (mem_filter.mp hj).1
    exact hf.patches i hi (x.mem_patch.mpr ⟨j, hij, hlive, k, hk⟩)

/-- Use the selected events as triples and their patch as the point set. -/
theorem gatherLemma : GatherLemma := by
  classical
  intro g d K _ S C δ x T w E R n L V hg hf hnear
  obtain ⟨P, hsize, hsub, hfruit⟩ := gather_support hf hnear
  refine ⟨↥(x.patch P), ↥P, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact (card_le_card hsub).trans hf.bound
  · rwa [Fintype.card_coe]
  have hchart (l : ↥(x.patch P)) : Shows T (pointLift d l) (w l) := by
    obtain ⟨j, hj, _, k, hk⟩ := x.mem_patch.mp l.property
    rw [← hk]
    exact (hfruit j hj).2.1 k
  have good (j : ↥P) := hfruit j j.property
  let f (k : Slot) (j : ↥P) : ↥(x.patch P) :=
    ⟨x.line j k, x.mem_patch.mpr ⟨j, j.property, (good j).1, k, rfl⟩⟩
  choose a b hrel using fun j : ↥P => relLemma hg hf.fits (good j).1 (good j).2.1
  refine ⟨{
    u := pts d (x.patch P)
    honest := (hf.pin.sub hsub).1
    T := T
    w := fun l => w l
    chart := hchart
    nz := fun l => (hchart l).ne_zero (pointLift_ne d l)
    p := f 0
    q := f 1
    r := f 2
    inj := ?_
    a := a
    b := b
    rel := hrel
    bounds := ?_
  }⟩
  · intro i j hij
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj hij
    exact Subtype.ext (x.event_inj hg (good i).1 (good j).1 (by decide : (0 : Slot) ≠ 1)
      (congrArg Subtype.val h₀) (congrArg Subtype.val h₁))
  · intro j v
    have hm (k : Slot) := mem_image_of_mem (x.line j) (mem_univ k)
    exact (good j).2.2 v _ (hm 0) _ (hm 1) _ (hm 2) _ _ (hrel j)

end
end Four.Scene

/- Dense paid systems with a common field and height bound. -/
namespace Four.Scene
noncomputable section
open Finset

/-- Choose the exceptional places and the team scale before flooding, so that
both the cost of each triple and the density loss are uniform in the size. -/
theorem marketLemma (hp : PickLemma) (hg : GatherLemma) : MarketLemma := by
  classical
  intro g d μ h
  obtain ⟨K, A, ρ, m, G, H, hK, hm, hH, hboard⟩ := board h
  obtain ⟨S, hS⟩ := exactLemma (K := K) A (Ext d)
  obtain ⟨ε, n, B, E, hε, hn, hB, hE, hteam⟩ := teamLemma h hH K hK S.card
  obtain ⟨C, hC, hcap⟩ := boundLemma B (Ext d) S
  obtain ⟨δ, hδ, hflood⟩ := floodLemma h hE n
  refine ⟨K, hK, S, C^3, δ / (sq n).card, one_le_pow₀ hC,
    div_pos hδ (Nat.cast_pos.mpr (sq_card_pos n)), ?_⟩
  intro N
  obtain ⟨n', hn', x, L, V, hf⟩ := hflood (max N 1)
  have hn'pos : 0 < n' := (le_max_right N 1).trans hn'
  have hb := hboard x hf.fine
  have ht (i : Z) (hi : i ∈ V) := hteam x i (hf.shifts i hi)
  -- A single live regular center suffices to ground the whole board.
  have hne : (x.centers H).Nonempty := by
    have hV : 0 < (V.card : ℝ) := lt_of_lt_of_le (by positivity) hf.many
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.cast_pos.mp hV)
    have htpos : 0 < ((x.team H i n).card : ℝ) := lt_of_le_of_lt (by positivity) (ht i hi).2
    obtain ⟨j, hj⟩ := card_pos.mp (Nat.cast_pos.mp htpos)
    exact ⟨j, (mem_filter.mp hj).2.2⟩
  obtain ⟨T, w, hground⟩ := groundLemma hb hne
  refine ⟨n', (le_max_left N 1).trans hn', hg (T := T) (w := w) h.pos hf ?_⟩
  intro i hi
  exact hp hf.fine hm hn hε hb hground hS hB hcap i (ht i hi).1 (ht i hi).2

end
end Four.Scene
