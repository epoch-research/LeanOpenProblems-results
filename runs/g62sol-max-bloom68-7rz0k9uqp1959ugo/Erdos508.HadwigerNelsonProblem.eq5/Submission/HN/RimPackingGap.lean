import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Largest gaps of periodic closed subsets of the real line

The abstract obstruction from `hn-open-measure/fixed-rims.md`, §1, stated for real lifts.
-/

open Set Function

namespace HN.RimPacking

/-- The endpoints of a gap belong to the boundary, but no point strictly between them does.
We allow equal endpoints to make the space of candidate gaps closed. -/
structure Gap (B : Set ℝ) (a b : ℝ) : Prop where
  left_mem : a ∈ B
  right_mem : b ∈ B
  le : a ≤ b
  no_inside : ∀ t ∈ B, t ≤ a ∨ b ≤ t

private theorem Gap.sub_period {B : Set ℝ} {h a b : ℝ} (g : Gap B a b)
    (hp : Periodic (· ∈ B) h) : Gap B (a - h) (b - h) := by
  refine ⟨(hp.sub_eq a).mpr g.left_mem, (hp.sub_eq b).mpr g.right_mem,
    sub_le_sub_right g.le _, ?_⟩
  intro t ht
  rcases g.no_inside (t + h) ((hp t).mpr ht) with ht' | ht'
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- A gap cannot be wider than a positive period of the boundary. -/
theorem Gap.width_le_period {B : Set ℝ} {h a b : ℝ} (g : Gap B a b)
    (hh : 0 < h) (hp : Periodic (· ∈ B) h) : b - a ≤ h := by
  rcases g.no_inside (a + h) ((hp a).mpr g.left_mem) with ht | ht <;> linarith

private theorem exists_positive_gap {B : Set ℝ} (hB : IsClosed B) (hn : B.Nonempty)
    (hc : Bᶜ.Nonempty) {h : ℝ} (hh : 0 < h) (hp : Periodic (· ∈ B) h) :
    ∃ a b, a < b ∧ Gap B a b := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨t, ht⟩ := hc
  let k := ⌊(t - x) / h⌋
  let s := x + (k : ℝ) * h
  have hs : s ∈ B := (hp.int_mul k x).mpr hx
  have hs' : s + h ∈ B := (hp s).mpr hs
  have hst : s ≤ t := by
    have hk := (le_div_iff₀ hh).mp (Int.floor_le ((t - x) / h))
    dsimp [s, k]
    linarith
  have hts : t ≤ s + h := by
    have hk := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one ((t - x) / h))
    dsimp [s, k]
    linarith
  obtain ⟨a, ha, ham⟩ := (isCompact_Icc.inter_left hB).exists_isMaxOn
    (show (B ∩ Icc s t).Nonempty from ⟨s, hs, le_rfl, hst⟩) continuous_id.continuousOn
  obtain ⟨b, hb, hbm⟩ := (isCompact_Icc.inter_left hB).exists_isMinOn
    (show (B ∩ Icc t (s + h)).Nonempty from ⟨s + h, hs', hts, le_rfl⟩) continuous_id.continuousOn
  have ha' : a < t := lt_of_le_of_ne ha.2.2 (fun e ↦ ht (e ▸ ha.1))
  have hb' : t < b := lt_of_le_of_ne hb.2.1 (fun e ↦ ht (e.symm ▸ hb.1))
  refine ⟨a, b, ha'.trans hb', ha.1, hb.1, (ha'.trans hb').le, ?_⟩
  intro v hv
  by_cases hvt : v ≤ t
  · left
    by_cases hvs : v < s
    · exact hvs.le.trans ha.2.1
    · exact ham (show v ∈ B ∩ Icc s t from ⟨hv, le_of_not_gt hvs, hvt⟩)
  · right
    by_cases hsv : s + h < v
    · exact hb.2.2.trans hsv.le
    · exact hbm (show v ∈ B ∩ Icc t (s + h) from ⟨hv, le_of_not_ge hvt, le_of_not_gt hsv⟩)

private theorem isClosed_gap {B : Set ℝ} (hB : IsClosed B) :
    IsClosed {z : ℝ × ℝ | Gap B z.1 z.2} := by
  have he : {z : ℝ × ℝ | Gap B z.1 z.2} = (B ×ˢ B) ∩ {z | z.1 ≤ z.2} ∩
      ⋂ v : B, ({z | v.val ≤ z.1} ∪ {z | z.2 ≤ v.val}) := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iInter, mem_union, Subtype.forall]
    exact ⟨fun g ↦ ⟨⟨⟨g.left_mem, g.right_mem⟩, g.le⟩, g.no_inside⟩,
      fun g ↦ ⟨g.1.1.1, g.1.1.2, g.1.2, g.2⟩⟩
  rw [he]
  exact ((hB.prod hB).inter (isClosed_le continuous_fst continuous_snd)).inter
    (isClosed_iInter fun v ↦ (isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_snd continuous_const))

/-- A nonempty proper closed periodic set has a largest positive gap. Its left endpoint
can be placed in any interval of length one period by shifting by an integer period. -/
theorem exists_largest_gap {B : Set ℝ} (hB : IsClosed B) (hn : B.Nonempty)
    (hc : Bᶜ.Nonempty) {h : ℝ} (hh : 0 < h) (hp : Periodic (· ∈ B) h) (c : ℝ) :
    ∃ a b, Gap B a b ∧ a < b ∧ a ∈ Icc c (c + h) ∧ b ∈ Icc c (c + 2 * h) ∧
      ∀ u v, Gap B u v → v - u ≤ b - a := by
  let K := (Icc c (c + h) ×ˢ Icc c (c + 2 * h)) ∩ {z | Gap B z.1 z.2}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_gap hB)
  have reduce {a b : ℝ} (g : Gap B a b) : ∃ z ∈ K, z.2 - z.1 = b - a := by
    let k := ⌊(a - c) / h⌋
    let d : ℝ := (k : ℝ) * h
    have hl : c ≤ a - d := by
      have hk := (le_div_iff₀ hh).mp (Int.floor_le ((a - c) / h))
      dsimp [d, k]
      linarith
    have hr : a - d ≤ c + h := by
      have hk := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one ((a - c) / h))
      dsimp [d, k]
      linarith
    have hw := g.width_le_period hh hp
    refine ⟨(a - d, b - d), ⟨⟨⟨hl, hr⟩, ⟨?_, ?_⟩⟩, g.sub_period (hp.int_mul k)⟩, by ring⟩
    · linarith [g.le]
    · linarith
  obtain ⟨a, b, hab, g⟩ := exists_positive_gap hB hn hc hh hp
  obtain ⟨z, hz, hd⟩ := reduce g
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn ⟨z, hz⟩ (continuous_snd.sub continuous_fst).continuousOn
  have hzle : z.2 - z.1 ≤ w.2 - w.1 := hmax hz
  refine ⟨w.1, w.2, hw.2, by linarith, hw.1.1, hw.1.2, ?_⟩
  intro u v huv
  obtain ⟨q, hq, hqd⟩ := reduce huv
  have hqle : q.2 - q.1 ≤ w.2 - w.1 := hmax hq
  simpa only [hqd] using hqle

/-- A continuous real lift preserving membership in a nontrivial closed boundary cannot
strictly expand every interval in a sector of twice the boundary period. No global
invertibility of the lift is required: the intermediate value theorem suffices to show
that the expanded endpoints are again the endpoints of a gap. -/
theorem no_expanding_periodic_boundary {B : Set ℝ} (hB : IsClosed B) (hn : B.Nonempty)
    (hc : Bᶜ.Nonempty) {h : ℝ} (hh : 0 < h) (hp : Periodic (· ∈ B) h)
    {f : ℝ → ℝ} (hf : Continuous f) (hpres : ∀ t, f t ∈ B ↔ t ∈ B) {c : ℝ}
    (hexpand : StrictMonoOn (fun t ↦ f t - t) (Icc c (c + 2 * h))) : False := by
  obtain ⟨a, b, g, hab, ha, hb, hmax⟩ := exists_largest_gap hB hn hc hh hp c
  have hlt : f a - a < f b - b := hexpand ⟨ha.1, by linarith [ha.2]⟩ hb hab
  have hab' : f a < f b := by linarith
  have g' : Gap B (f a) (f b) := by
    refine ⟨(hpres a).mpr g.left_mem, (hpres b).mpr g.right_mem, hab'.le, ?_⟩
    intro z hz
    by_contra! h
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨h.1.le, h.2.le⟩
    rcases g.no_inside t ((hpres t).mp hz) with ht' | ht'
    · obtain rfl : t = a := le_antisymm ht' ht.1
      exact (lt_irrefl _) h.1
    · obtain rfl : t = b := le_antisymm ht.2 ht'
      exact (lt_irrefl _) h.2
  linarith [hmax _ _ g']

end HN.RimPacking
