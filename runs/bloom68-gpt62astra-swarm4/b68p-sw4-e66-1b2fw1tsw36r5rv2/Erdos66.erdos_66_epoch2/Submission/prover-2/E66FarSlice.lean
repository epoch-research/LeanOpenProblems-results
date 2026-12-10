import Submission.E66FarUncovered

/-! # One raw far slice, from physical data

One summand in the exposure budget for each represented old era; its paid denominator
and its counted macros both belong to that *same* era. The exponent is the physical
quarter-scale guarantee. Nothing in this module takes a probabilistic bound as input.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66BiGate E66Near E66NearCaps E66Far E66Certificate Finset Filter
open scoped Topology
namespace E66FarGlobal
attribute [local instance low] Classical.propDecidable

variable {P : SitePlan} {C : E66Time.Calendar} {level tags : ℕ → ℕ} {n k M B : ℕ}
  {few : ℕ → ℕ → Prop} {ctr del : Deletion}

/-- Raw graph suppliers need only act on **occupied** cells. The product check here is
stated at actual sites, for convenient application of a promoted-monitor lemma. -/
theorem Cells.of_frozen (hr : ∀ b ∈ Icc (n/2) n, (P.layout (P.era b)).Regular)
    (hM : ∀ b ∈ Icc (n/2) n, TagOK P M b)
    (h₀ : ∀ d e, (cell P n (central P n) d e).Nonempty → ∀ r u,
      frozenCount P d.1 (ctr d e) (rightSites P n (central P n) d e u) r ≤ B)
    (ht : ∀ a ∈ far P n k few, TagOK P (tags (E66Time.round C.N (P.era a))) a)
    (h₁ : ∀ d e, (cell P n (far P n k few) d e).Nonempty → ∀ r u,
      frozenCount P d.1 (del d e) (rightSites P n (far P n k few) d e u) r ≤ B)
    (hu : Units P n (far P n k few) del)
    (hp : ∀ a ∈ far P n k few, (2:ℝ)^(6*E66Time.width level (E66Time.round C.N (P.era a))) ≤
      testedProduct P (P.era a) (del (P.addr a) (P.addr (n-a)))) : Cells P C level tags n k few ctr del M B := by
  refine ⟨hr,hM,cap_sparse_of_incident h₀,ht,cap_sparse_of_incident h₁,hu,?_⟩
  intro d e hi; obtain ⟨a,ha⟩ := hi; obtain ⟨hs,rfl,rfl⟩ := mem_cell.mp ha; exact hp a hs

/-- Actual old keys of this batch lie in `macros s × range (tagMod s)`; no assumption
on the number of keys or conditional mean is made. The initial arbitrary era is never
used: the physical quarter already exceeds the first cut. -/
theorem Cells.old_keys (c : Cells P C level tags n k few ctr del M B) (h : CalendarOK P C level)
    (hq : C.cut 0 ≤ E66Medium.quarter k) {s : ℕ} (hs : s ∈ (lefts P (far P n k few)).image Prod.fst) :
    (((cellBatch P n (far P n k few) del B).old P).filter (fun d ↦ d.1 = s)).card ≤ E66TimeFar.keys C tags s := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  have ht := c.oldTags a ha
  refine ((cellBatch P n (far P n k few) del B).card_old_era_le_macros P _ (C.macros (P.era a)) ht.1 ?_).trans ?_
  · intro z hz he
    rw [cellBatch_sites] at hz
    have hqz : C.cut 0 ≤ z := hq.trans (mem_Ico.mp (far_sub P n k few hz)).1
    simpa only [← he] using h.mem_macros hqz
  · rw [E66TimeFar.keys,mul_comm]; exact Nat.mul_le_mul_right _ ht.2

def tilt (level : ℕ → ℕ) (k : ℕ) : ℝ := E66TimeFar.saving level k * Real.log 2

/-- Construct *all* the obligations of `Slice.Valid` for all ordinary targets in a dyad.
In particular `far_exp` sums the explicit bounds of `eraExposure_le_ratio`, only over
the represented eras above the physical quarter. -/
theorem CalendarOK.eventually_valid (h : CalendarOK P C level) (ht : E66Time.PolyBound tags) :
    ∀ᶠ k in atTop, ∀ n ∈ band k, ∀ {few ctr del M B}, Cells P C level tags n k few ctr del M B →
      (slice P n k few del B).Valid P n (leafBound M B) (tilt level k) := by
  filter_upwards [h.eventually_right,E66TimeFar.far_exp h.geometry h.level_le h.mono h.pieces h.epochs h.waits ht,
    E66Medium.quarter_tendsto.eventually_ge_atTop (C.cut 0), (E66TimeFar.saving_tendsto h.pieces).eventually_ge_atTop 1]
    with k hright hsum hq hu n hn few ctr del M B c
  let S := far P n k few
  let F := cellBatch P n S del B
  let I := (lefts P S).image Prod.fst
  let D := fun s ↦ 2^(6*E66Time.width level (E66Time.round C.N s))
  have htm := hright n hn
  have hcap (d : Address) : (F.rowCap d : ℝ) ≤ leafBound M B := Nat.cast_le.mpr (c.row_bound h htm.1 d)
  have hpos : 0 < (leafBound M B : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hI : I ⊆ E66TimeFar.oldEras C k := by
    intro s hs
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    have hz := far_sub P n k few ha
    change P.era a ∈ _
    rw [h.era]
    exact E66TimeFar.mem_oldEras (mem_Ico.mp hz).1 ((E66Medium.ordered hz).trans ((Nat.sub_le ..).trans_lt (mem_Ico.mp hn).2))
  have hμ (s : ℕ) (hs : s ∈ I) : F.eraExposure P s ≤ (leafBound M B : ℝ) * (E66TimeFar.keys C tags s / (D s : ℝ)) := by
    rw [← mul_div_assoc]
    refine F.eraExposure_le_ratio P s _ _ hpos.le (pow_pos (by decide) _) (c.old_keys h hq hs) (fun d _ _ ↦ hcap d) ?_
    intro d _ hds i _ hi
    have hic : (cell P n S d (addrCode.symm i)).Nonempty := by
      by_contra hx
      exact hi (if_neg hx)
    subst s
    simpa only [D,F,cellBatch,Nat.cast_pow,Nat.cast_ofNat] using c.tested d _ hic
  change Slice.Valid ⟨E66Medium.quarter k,rightEras P n,F⟩ P n _ _
  constructor
  · intro t ht; obtain ⟨b,hb,rfl⟩ := mem_image.mp ht; exact c.regular b hb
  · intro t ht; obtain ⟨b,hb,rfl⟩ := mem_image.mp ht; exact (c.rightTags b hb).1
  · exact htm.2
  · exact fun _ _ ha ↦ right_mem ha
  · exact cellBatch_geometry c.farCap
  · exact cellBatch_units c.units
  · simpa only [F,cellBatch_old,cellBatch_hubs] using (E66Medium.sites h.era_mono (far_sub P n k few)).sep
  · exact hpos
  · exact mul_pos (Nat.cast_pos.mpr hu) (Real.log_pos (by norm_num))
  · exact fun d _ ↦ hcap d
  · change F.exposure P ≤ _
    rw [F.exposure_eq_sum_era P I (fun d hd ↦ mem_image_of_mem _ (cellBatch_old ▸ hd))]
    exact hsum I hI D (fun _ _ ↦ le_rfl) _ hpos.le (F.eraExposure P) hμ

end E66FarGlobal
