import Submission.ChooseRoot
import Submission.GermPatches

/-! Fixed-field propagation at *standard* scales in the cross-scale root germ.
The mixed estimate is applied to exact ordinary finite lift families. A single
external color on the top patch is represented coherently at every level.
Nothing about field membership has to transfer at unbounded complexity. -/
noncomputable section
namespace Erdos104.LiftCapture
open Filter Finset ChooseRoot RootPrep GridMax ExpandTile GermPatches
open scoped Classical
variable {ι E V : Type*} {N : ι → ℕ} {C : ℕ} {K δ c : ℝ} {u : Ultrafilter ι}
  {D : (i : ι) → Chart E V (N i) C K} {time : ι → V → E → ℕ}
  {p : Constants C K δ c} {F : PrepFamily u D time p} {s : ℕ}

abbrev loc (F : PrepFamily u D time p) (z : F.Index) := (F.chartAt z).loc (F.mark z)
abbrev region (F : PrepFamily u D time p) (j : ℕ) (z : F.Index) :=
  read (F.chartAt z).H (F.chartAt z).loc (loc F z) (2^j)
abbrev vertices (F : PrepFamily u D time p) (j : ℕ) (z : F.Index) :=
  (region F j z).biUnion (F.chartAt z).supp
abbrev width (_F : PrepFamily u D time p) (J : ℕ) := p.B*2^J
abbrev top (F : PrepFamily u D time p) (J : ℕ) (z : F.Index) :=
  (F.chartAt z).tile (width F J) (tileId (width F J) (loc F z))
abbrev topV (F : PrepFamily u D time p) (J : ℕ) (z : F.Index) := (top F J z).biUnion (F.chartAt z).supp
abbrev sup (F : PrepFamily u D time p) (z : F.Index) := (F.chartAt z).supp

private theorem bounded_real {I X : Type*} {W : Ultrafilter I} {A : I → Finset X} {r : ℝ}
    (h : ∀ᶠ i in W, ((A i).card : ℝ) ≤ r) : Bounded W A := by
  obtain ⟨m,hm⟩ := exists_nat_ge r
  exact ⟨m,h.mono fun i hi => Nat.cast_le.mp (hi.trans hm)⟩

private theorem card_le_real {I X : Type*} {W : Ultrafilter I} {A : I → Finset X} {r : ℝ}
    (h : ∀ᶠ i in W, ((A i).card : ℝ) ≤ r) : ((lift W A).card : ℝ) ≤ r := by
  obtain ⟨i,hi,he⟩ := (h.and (eventually_card (bounded_real h))).exists
  rwa [← he]

variable (T : F.Lift s)

theorem window_site_cap (j : ℕ) : ∀ᶠ z in T.w, ((vertices F j z).card:ℝ) ≤ p.L*2^j := by
  obtain ⟨J,hJ,hj⟩ := T.cofinal j
  obtain ⟨P,hP⟩ := T.partition J hJ
  filter_upwards [hP] with z hz
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz.participant_cap (Nat.two_pow_pos j)
    ((Nat.pow_le_pow_right (by decide : 0<2) hj).trans (hz.scales.2.2.1.trans hz.scales.2.2.2))

theorem top_site_cap {J : ℕ} (hJ : J ∈ T.tops) :
    ∀ᶠ z in T.w, ((topV F J z).card:ℝ) ≤ p.L*(width F J) := by
  obtain ⟨P,hP⟩ := T.partition J hJ
  exact hP.mono fun z hz => hz.load

theorem top_mark_bound {J : ℕ} (hJ : J ∈ T.tops) : Bounded T.w (top F J) := by
  apply bounded_real (r := K*(p.L*(width F J : ℝ))^2)
  filter_upwards [top_site_cap T hJ] with z hz
  have hh := ((F.chartAt z).tile_cap (width F J) (tileId (width F J) (loc F z))).participants
    (B := top F J z) Subset.rfl (fun e he => (F.chartAt z).within_tile he)
  exact hh.trans (by gcongr; exact p.K_pos.le)

theorem window_inside {J j : ℕ} (hJ : J ∈ T.tops) (hj : j ≤ J) : ∀ᶠ z in T.w, region F j z ⊆ top F J z := by
  obtain ⟨P,hP⟩ := T.partition J hJ
  exact hP.mono fun z hz => hz.read_sub_tile (Nat.pow_le_pow_right (by decide) hj)

theorem window_mark_bound (j : ℕ) : Bounded T.w (region F j) := by
  obtain ⟨J,hJ,hj⟩ := T.cofinal j
  exact (top_mark_bound T hJ).mono (window_inside T hJ hj)

/-- A surviving patch of sites: as many bottom pins as promised, a high degree at
*every* site into original marks wholly in the patch, and a linear upper site bill. -/
structure Patch (T : F.Lift s) (J : ℕ) (color : Point T.w V → Prop) where
  sites : Finset (Point T.w V)
  within : sites ⊆ lift T.w (topV F J)
  pins : p.a*2^s ≤ (sites ∩ lift T.w (vertices F s)).card
  mass : p.a*2^J ≤ sites.card
  pure : ∀ v ∈ sites, color v
  degrees : ∀ v ∈ sites, p.κ*(width F J) ≤
    (incident (lift T.w (top F J)) (fiber T.w (sup F)) sites v).card

lemma Patch.card_cap {J : ℕ} {color : Point T.w V → Prop} (G : Patch T J color) (hJ : J ∈ T.tops) :
    (G.sites.card:ℝ) ≤ p.L*(width F J) :=
  (Nat.cast_le.mpr (card_le_card G.within)).trans (card_le_real (top_site_cap T hJ))

/-- A fixed external color. The three families of field-cut hypotheses are static
finite-germ statements, with no transfer of rational formulas for a field element. -/
theorem capture {J : ℕ} (hJ : J ∈ T.tops)
    (arity : ∀ᶠ i in u, ∀ e ∈ (D i).H, ((D i).supp e).card ≤ 3)
    (pairs : ∀ᶠ i in u, ∀ v ∈ (D i).sites, ∀ w ∈ (D i).sites, w ≠ v →
      ((pairMarks (D i).H (D i).supp v w).card:ℝ) ≤ 2)
    (large : 2 ≤ p.γ*(width F J)) (color : Point T.w V → Prop)
    (seed : ∀ v ∈ lift T.w (vertices F s), color v)
    (mix : ∀ j ∈ Icc s J, ((mixed (lift T.w (region F j)) (fiber T.w (sup F)) color).card:ℝ) ≤ p.θ*(2:ℝ)^(2*j))
    (topMix : ((mixed (lift T.w (top F J)) (fiber T.w (sup F)) color).card:ℝ) ≤
      (p.α*(p.a/p.B)*(p.κ/2))*(width F J:ℝ)^2) : Nonempty (Patch T J color) := by
  let W := T.w
  let S := topV F J
  let hS : Bounded W S := bounded_real (top_site_cap T hJ)
  let full := top F J
  have hFull := top_mark_bound T hJ
  let lab := pull W S color
  have hlab : Represents W S color lab := represents_pull hS color
  have ins : ∀ᶠ z in W, ∀ e ∈ full z, sup F z e ⊆ S z :=
    Eventually.of_forall fun z e he v hv => mem_biUnion.mpr ⟨e,he,hv⟩
  have baseSub : ∀ᶠ z in W, vertices F s z ⊆ S z := (window_inside T hJ (T.bottom_le _ hJ)).mono
    fun z hz => biUnion_subset_biUnion_of_subset_left _ hz
  have hb0 := bounded_real (window_site_cap T s)
  have hseed : ∀ᶠ z in W, ∀ v ∈ vertices F s z, lab z v := (hlab.mono baseSub |>.forall_mem hb0).mp seed
  have htop := (eventually_card_mixed hFull hS ins hlab).mono fun z he => by
    change (mixed _ _ _).card = _ at he
    exact he ▸ topMix
  have hm : ∀ᶠ z in W, ∀ j ∈ Icc s J,
      ((mixed (region F j z) (sup F z) (lab z)).card:ℝ) ≤ p.θ*(2:ℝ)^(2*j) := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have within : ∀ᶠ z in W, ∀ e ∈ region F j z, sup F z e ⊆ S z :=
      ((window_inside T hJ (mem_Icc.mp hj).2).and ins).mono fun _ hz _ he => hz.2 _ (hz.1 he)
    filter_upwards [eventually_card_mixed (window_mark_bound T j) hS within hlab] with z he
    change (mixed _ _ _).card = _ at he
    rw [he]; exact mix j hj
  obtain ⟨P,hP⟩ := T.partition J hJ
  have hcap : ∀ᶠ z in W, ∃ U ⊆ S z, p.a*(2:ℝ)^s ≤ (U ∩ vertices F s z).card ∧
      p.a*(2:ℝ)^J ≤ U.card ∧ (∀v∈U,lab z v) ∧
      ∀ v ∈ U, p.κ*(width F J) ≤ (incident (full z) (sup F z) U v).card := by
    filter_upwards [T.tendsto_fst.eventually arity,T.tendsto_fst.eventually pairs,T.flags J,hP,hseed,htop,hm]
      with z har hpair hbad g hbase htop' hmix
    refine GrowClean.capture g T.start_le (T.bottom_le J hJ) rfl p.B_pos p.a_pos p.c_pos.le p.K_pos p.L_pos
      p.γ_pos.le p.α_pos p.θ_lt_β p.startSize p.growth large p.κ_eq (lab z) hbase
      (F.timeAt z) (F.realizes z.1) (fun e he => har e (F.sub _ he)) ?_ hbad hmix htop'
    intro v hv w hw hn
    apply le_trans _ (hpair v hv w hw hn)
    apply Nat.cast_le.mpr; apply card_le_card; intro e he
    exact mem_filter.mpr ⟨F.sub _ (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  obtain ⟨U,hU⟩ := Filter.skolem.mp hcap
  have sub := hU.mono fun _ hi => hi.1
  have boundedU := hS.mono sub
  have hbInter : Bounded W (fun z => U z ∩ vertices F s z) := boundedU.mono
    (Eventually.of_forall fun _ => inter_subset_left)
  have hb := eventually_card hbInter; rw [lift_inter boundedU hb0] at hb
  have hcoord := (hlab.mono sub |>.forall_mem boundedU).mpr (hU.mono fun _ hi => hi.2.2.2.1)
  refine ⟨⟨lift W U,(lift_subset_iff boundedU hS).mpr sub,?_,?_,hcoord,?_⟩⟩
  · obtain ⟨z,hi,hr⟩ := (hU.and hb).exists; exact hr ▸ hi.2.1
  · obtain ⟨z,hi,hr⟩ := (hU.and (eventually_card boundedU)).exists; exact hr ▸ hi.2.2.1
  · intro v hv
    induction v using Germ.inductionOn with | h v =>
      have hbinc : Bounded W (fun z => incident (full z) (sup F z) (U z) (v z)) := hFull.mono
        (Eventually.of_forall fun _ => (filter_subset ..).trans (filter_subset ..))
      have he := eventually_card hbinc
      have hie := lift_incident hFull (FibersBounded.of_subset hS ins) boundedU v
      change lift W (fun z => incident (full z) (sup F z) (U z) (v z)) = incident _ _ _ _ at hie
      rw [hie] at he
      obtain ⟨z,hi,hr,heq⟩ := (hU.and (((mem_lift boundedU v).mp hv).and he)).exists
      exact heq ▸ hi.2.2.2.2 (v z) hr

end Erdos104.LiftCapture
