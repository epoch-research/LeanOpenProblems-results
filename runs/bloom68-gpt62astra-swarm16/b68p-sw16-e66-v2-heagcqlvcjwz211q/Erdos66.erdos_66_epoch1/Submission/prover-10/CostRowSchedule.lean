import Submission.ScheduleResidual

/-! # Scheduled geometry of old/new rows in the residual bounds

`i`, `j` and `J` in the row records are chain indices. The two *physical* stages
(to which the deterministic count and cost estimates apply) are `i+1` and `j+1`.
No condition is imposed on the digit sets or colors, and no row counts or probability
estimates are used here.
-/

namespace Erdos66.Sliding.Chain

open Erdos66.Stream Finset Filter

variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

/-- Shape shared by the old/new rows in both residual estimates. -/
structure CostRow (C : Configuration) (J i j : ℕ) : Prop where
  ordered : i ≤ j
  right_le : j ≤ J
  adjacent : J ≤ j+1
  scales : s.X i ≤ s.X j
  root_right : Real.log (s.ldRoot J) ≤ s.X j
  lows : C.lo (i+1) ≤ C.lo (j+1)
  highs : C.hi (i+1) ≤ C.hi (j+1)
  old_top : C.hi (i+1) ≤ (i+1)+1

/-- Near rows have the common LD scale at **both** endpoints. `cut` is a chain index. -/
structure NearCostRow (C : Configuration) (cut J i j : ℕ) : Prop extends s.CostRow C J i j where
  cut_le : cut ≤ i
  near : s.hi j ≤ i
  root_left : Real.log (s.ldRoot J) ≤ s.X i

/-- In a far row the older shell fits in the new high window. If its own LD scale is
insufficient then it fits completely in the **free prefix** of the new shell. -/
structure FarCostRow (C : Configuration) (cut J i j : ℕ) : Prop extends s.CostRow C J i j where
  cut_le : cut ≤ i
  far : i < s.hi j
  distinct : i+1 ≠ j+1
  far_top : (i+1)+1 ≤ C.hi (j+1)
  pinned_or_slack : (i+1)+1 ≤ C.lo (j+1) ∨ Real.log (s.ldRoot J) ≤ s.X i

variable (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℕ)

private theorem costRow_of_shape {J i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) (hJ : J ≤ j+1)
    (hs : Real.log (s.ldRoot J) ≤ s.X j) : s.CostRow (s.config S c) J i j := by
  refine ⟨hij, hj, hJ, s.Xmono hij, hs, Nat.succ_le_succ (s.lo_mono hij),
    Nat.succ_le_succ (Nat.sub_le_sub_right hij 2048), ?_⟩
  change i - 2048 + 1 ≤ (i+1)+1
  omega

/-- Exact shape of the chain near list, including when natural subtraction saturates.
In particular the optional `hi j ≤ i` filter never removes an element of this list. -/
theorem costRow_mem_nearList_iff {n i j : ℕ} :
    (i,j) ∈ s.nearList n ↔ i ≤ j ∧ j ≤ s.epoch n ∧ s.epoch n ≤ j+1 ∧ s.hi j ≤ i := by
  classical
  constructor
  · intro h
    obtain ⟨⟨u,v⟩, huv, he⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    simp only [mem_range] at hu hv
    change (s.epoch n - u - v, s.epoch n - u) = (i,j) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    change _ ∧ _ ∧ _ ∧ s.epoch n - u - 2048 ≤ s.epoch n - u - v
    omega
  · rintro ⟨hij,hj,hJ,hn⟩
    change j-2048 ≤ i at hn
    refine mem_image.mpr ⟨(s.epoch n-j, j-i), mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩, ?_⟩
    change (s.epoch n - (s.epoch n-j) - (j-i), s.epoch n - (s.epoch n-j)) = (i,j)
    apply Prod.ext <;> dsimp <;> omega

/-- The cost bounds are uniform in the target, and all near indices pass every fixed
old-shell cutoff eventually. -/
theorem costRow_nearList (cut : ℕ) : ∀ᶠ J : ℕ in atTop, ∀ {n i j : ℕ},
    s.epoch n = J → (i,j) ∈ s.nearList n → s.NearCostRow (s.config S c) cut J i j := by
  obtain ⟨M,hM⟩ := s.suffix_bounds.exists_forall_of_atTop
  filter_upwards [s.common_slack, eventually_ge_atTop (M+1), eventually_ge_atTop (cut+2049)]
    with J hc hm hk n i j hn hrow
  obtain ⟨hij,hj,hJ,hnear⟩ := (s.costRow_mem_nearList_iff.mp hrow)
  rw [hn] at hj hJ
  obtain ⟨hnew, hold⟩ := hc j hj hJ
  have hlo := (hM j (by omega)).2.2
  have hslack := (hold i hij).resolve_left (by omega)
  refine ⟨s.costRow_of_shape S c hij hj hJ hnew, ?_, hnear, hslack⟩
  change j - 2048 ≤ i at hnear
  omega

/-- Physical-list form (definitionally the list `ScheduledHalf.T s n`). Eliminate
`⟨i,j,rfl,h⟩` to apply the slot bounds to the physical columns. -/
theorem costRow_nearList_physical (cut : ℕ) : ∀ᶠ J : ℕ in atTop, ∀ {n : ℕ} {u : ℕ × ℕ},
    s.epoch n = J →
    u ∈ ((s.nearList n).filter (fun z ↦ s.hi z.2 ≤ z.1)).image (fun z ↦ (z.1+1,z.2+1)) →
    ∃ i j, u = (i+1,j+1) ∧ s.NearCostRow (s.config S c) cut J i j := by
  filter_upwards [s.costRow_nearList S c cut] with J h n u hn hu
  obtain ⟨⟨i,j⟩, hm, rfl⟩ := mem_image.mp hu
  exact ⟨i,j,rfl,h hn (mem_filter.mp hm).1⟩

/-- The chain-index far criterion, exposed independently of the row enumeration. -/
theorem costRow_farShape : ∀ᶠ J : ℕ in atTop, ∀ {cut i j : ℕ},
    cut ≤ i → i < s.hi j → j ≤ J → J ≤ j+1 → s.FarCostRow (s.config S c) cut J i j := by
  filter_upwards [s.common_slack] with J hc cut i j hcut hfar hj hJ
  have hi : i < j := hfar.trans_le (Nat.sub_le j 2048)
  obtain ⟨hnew, hold⟩ := hc j hj hJ
  refine ⟨s.costRow_of_shape S c hi.le hj hJ hnew, hcut, hfar, by omega,
    Nat.succ_le_succ hfar, ?_⟩
  exact (hold i hi.le).imp_left (fun h ↦ Nat.succ_le_succ h)

/-- Far geometry for the actual ordered rows in the fixed target epoch. -/
theorem costRow_farList (cut : ℕ) : ∀ᶠ J : ℕ in atTop, ∀ {i j : ℕ},
    (i+1,j+1) ∈ s.farList cut J → s.FarCostRow (s.config S c) cut J i j := by
  filter_upwards [s.costRow_farShape S c] with J h i j hij
  obtain ⟨hc,hf,hj,hJ⟩ := s.succ_mem_farList.mp hij
  exact h hc hf hj hJ

/-- For a physical pair `u` in the finite far row sum, `rcases` the result as
`⟨i,j,rfl,h⟩`. Both chain indices are above the cutoff since `h.cut_le` and
`h.ordered` hold. -/
theorem costRow_farList_physical (cut : ℕ) : ∀ᶠ J : ℕ in atTop, ∀ {u : ℕ × ℕ},
    u ∈ s.farList cut J → ∃ i j, u = (i+1,j+1) ∧ s.FarCostRow (s.config S c) cut J i j := by
  filter_upwards [s.costRow_farShape S c] with J h u hu
  obtain ⟨i,j,rfl,hc,hf,hj,hJ⟩ := s.mem_farList_iff.mp hu
  exact ⟨i,j,rfl,h hc hf hj hJ⟩

/-- Live rows in either orientation have their larger stage equal to the target stage
or its predecessor. This statement for ordered *stage* indices does not require that
the **values** of the two summands are ordered, even on the diagonal. -/
theorem costRow_live_adjacent {n i j : ℕ} (hij : i ≤ j)
    (hlive : ((s.config S c).rawPairs (i+1) (j+1) n).Nonempty) :
    j ≤ s.epoch n ∧ s.epoch n ≤ j+1 := by
  obtain ⟨⟨a,b⟩, hab⟩ := hlive
  obtain ⟨hs, ha, hb⟩ := Configuration.mem_rawPairs.mp hab
  obtain ⟨haL,haU⟩ := mem_Ico.mp ((s.config_cell_succ S c i) ▸ ha.1)
  obtain ⟨hbL,hbU⟩ := mem_Ico.mp ((s.config_cell_succ S c j) ▸ hb.1)
  have he : s.epoch b = j := s.epoch_eq_of_bounds hbL hbU
  have hj : j ≤ s.epoch n := he ▸ s.epoch_mono (by dsimp at hs; omega : b ≤ n)
  have hn : s.Q 0 ≤ n := (s.Qmono.monotone (Nat.zero_le j)).trans (hbL.trans (by dsimp at hs; omega))
  have hbig : 2 * s.Q (j+1) ≤ s.Q (j+2) := by
    rw [s.step (j+1), Nat.mul_comm]; gcongr; exact s.posB _
  have ha' : a < s.Q (j+1) := haU.trans_le (s.Qmono.monotone (Nat.succ_le_succ hij))
  refine ⟨hj, ?_⟩
  by_contra! h
  have hbad : s.Q (j+2) ≤ n := (s.Qmono.monotone h).trans (s.epoch_bounds hn).1
  dsimp at hs hbU
  omega

/-- At an actual near ordered physical row, the chain pair is in the target's list. -/
theorem costRow_live_near {n i j : ℕ} (hij : i ≤ j) (hnear : s.hi j ≤ i)
    (hlive : ((s.config S c).rawPairs (i+1) (j+1) n).Nonempty) : (i,j) ∈ s.nearList n := by
  obtain ⟨hj,hJ⟩ := s.costRow_live_adjacent S c hij hlive
  exact s.costRow_mem_nearList_iff.mpr ⟨hij,hj,hJ,hnear⟩

/-- For non-initial targets every live diagonal physical row is genuinely in the near
list. Thus adding all diagonal rows to make a reflexive near predicate introduces no
extra live rows, even at the dummy physical stage. -/
theorem costRow_live_diagonal {n p : ℕ} (hn : s.epoch n ≠ 0)
    (hlive : ((s.config S c).rawPairs p p n).Nonempty) :
    (p,p) ∈ ((s.nearList n).filter (fun z ↦ s.hi z.2 ≤ z.1)).image (fun z ↦ (z.1+1,z.2+1)) := by
  cases p with
  | zero =>
    obtain ⟨⟨a,b⟩, hab⟩ := hlive
    obtain ⟨hs, ha, hb⟩ := Configuration.mem_rawPairs.mp hab
    have haU : a < s.Q 0 := (mem_Ico.mp ((s.config_cell_zero S c) ▸ ha.1)).2
    have hbU : b < s.Q 0 := (mem_Ico.mp ((s.config_cell_zero S c) ▸ hb.1)).2
    have hQ : s.Q (s.epoch n) ≤ n := (s.target_bounds hn rfl).1
    have h1 := (s.Qmono.monotone (show 1 ≤ s.epoch n by omega)).trans hQ
    have h2 : 2 * s.Q 0 ≤ s.Q 1 := by rw [s.step 0, Nat.mul_comm]; gcongr; exact s.posB _
    dsimp at hs
    omega
  | succ i =>
    have hnear : s.hi i ≤ i := Nat.sub_le _ _
    exact mem_image.mpr ⟨(i,i), mem_filter.mpr ⟨s.costRow_live_near S c le_rfl hnear hlive, hnear⟩, rfl⟩

/-- Live, retained, ordered physical rows are either enumerated by the shifted near
list or have exactly the shape required for the far list. A physical cutoff one
above the chain cutoff excludes both the calibration cell and the initial chain cells. -/
theorem costRow_cover_shape {cut n p q : ℕ} (hcut : cut+1 ≤ p) (hpq : p ≤ q)
    (hlive : ((s.config S c).rawPairs p q n).Nonempty) :
    (p,q) ∈ ((s.nearList n).filter (fun z ↦ s.hi z.2 ≤ z.1)).image (fun z ↦ (z.1+1,z.2+1)) ∨
      ∃ i j, p = i+1 ∧ q = j+1 ∧ cut ≤ i ∧ i < s.hi j ∧ j ≤ s.epoch n ∧ s.epoch n ≤ j+1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hij := Nat.le_of_succ_le_succ hpq
  obtain ⟨hj,hJ⟩ := s.costRow_live_adjacent S c hij hlive
  by_cases hn : s.hi j ≤ i
  · exact Or.inl (mem_image.mpr ⟨(i,j), mem_filter.mpr
      ⟨s.costRow_mem_nearList_iff.mpr ⟨hij,hj,hJ,hn⟩, hn⟩, rfl⟩)
  · exact Or.inr ⟨i,j,rfl,rfl,by omega,lt_of_not_ge hn,hj,hJ⟩

/-- Coverage by the actual two physical lists. This is uniform in the choice of a
cut and holds pointwise (the eventual thresholds enter only the scale estimates). -/
theorem costRow_cover {cut n p q : ℕ} (hcut : cut+1 ≤ p) (hpq : p ≤ q)
    (hlive : ((s.config S c).rawPairs p q n).Nonempty) :
    (p,q) ∈ ((s.nearList n).filter (fun z ↦ s.hi z.2 ≤ z.1)).image (fun z ↦ (z.1+1,z.2+1)) ∨
      (p,q) ∈ s.farList cut (s.epoch n) := by
  refine (s.costRow_cover_shape S c hcut hpq hlive).imp_right ?_
  rintro ⟨i,j,rfl,rfl,hc,hf,hj,hJ⟩
  exact s.succ_mem_farList.mpr ⟨hc,hf,hj,hJ⟩

/-- Order-free coverage: sorting the stages of any actual ordered representation
places it in exactly the direction used for the near and far cost estimates. -/
theorem costRow_cover_sorted {cut n p q : ℕ} (hcut : cut+1 ≤ min p q)
    (hlive : ((s.config S c).rawPairs p q n).Nonempty) :
    (min p q, max p q) ∈ ((s.nearList n).filter (fun z ↦ s.hi z.2 ≤ z.1)).image (fun z ↦ (z.1+1,z.2+1)) ∨
      (min p q, max p q) ∈ s.farList cut (s.epoch n) := by
  rcases le_total p q with hpq | hqp
  · simpa only [min_eq_left hpq, max_eq_right hpq] using
      s.costRow_cover S c (hcut.trans (min_le_left _ _)) hpq hlive
  · obtain ⟨⟨a,b⟩,hab⟩ := hlive
    obtain ⟨hs,ha,hb⟩ := Configuration.mem_rawPairs.mp hab
    have hrev : ((s.config S c).rawPairs q p n).Nonempty :=
      ⟨(b,a), Configuration.mem_rawPairs.mpr ⟨(Nat.add_comm b a).trans hs,hb,ha⟩⟩
    simpa only [min_eq_right hqp, max_eq_left hqp] using
      s.costRow_cover S c (hcut.trans (min_le_right _ _)) hqp hrev

end Erdos66.Sliding.Chain
