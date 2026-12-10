import Submission.DenseWitness
import Submission.RoleBins
import Submission.ArcCharts

/-! # Homogeneous graph charts for a dense diagram in a generic orthonormal frame

The structure `Chart` supplies actual Cartesian site and center values, unit and
mobility conditions, and the graph comparisons needed for the rank odometer.
-/

open Finset Filter
open scoped EuclideanGeometry Classical

noncomputable section
namespace Erdos104.DenseWitness

open Cartesian ArcCharts

private def fromXY (p : Point) : ℝ² := WithLp.toLp 2 ![p.1, p.2]

private theorem xy_fromXY (p : Point) : xy (fromXY p) = p := Prod.ext rfl rfl

/-- Uniform cap for coincident unit bars from two distinct sites, in Cartesian coordinates. -/
theorem common_bar_cap (T : Finset Point) (p q : Point) (hpq : p ≠ q) :
    (T.filter fun e => sqDist e p = 1 ∧ sqDist e q = 1).card ≤ 2 := by
  let Q := T.filter fun e => sqDist e p = 1 ∧ sqDist e q = 1
  have hi : Function.Injective fromXY := (show Function.LeftInverse xy fromXY from xy_fromXY).injective
  change Q.card ≤ 2
  rw [← Finset.card_image_of_injOn (s := Q) hi.injOn]
  apply MobileTrim.circle_intersection (hi.ne hpq) _ (1:ℝ) 1
  intro _ he
  obtain ⟨e,heQ,rfl⟩ := Finset.mem_image.mp he
  simp only [← sqDist_xy, xy_fromXY]
  exact (Finset.mem_filter.mp heQ).2

/-- The `RoleBins` pair-count premise follows directly from the two-circle cap. -/
theorem Packet.pair_cap {K : ℕ} {D : Finset ℝ} (R : Packet K D) (p q : Point) (hpq : p ≠ q) :
    (RoleBins.pairCenters R.T R.w p q).card ≤ 2 := by
  refine (Finset.card_le_card (t := R.T.filter fun e => sqDist e p = 1 ∧ sqDist e q = 1) ?_).trans
    (common_bar_cap _ p q hpq)
  intro e he
  obtain ⟨heT,⟨i,rfl⟩,⟨j,rfl⟩⟩ := RoleBins.mem_pairCenters.mp he
  exact Finset.mem_filter.mpr ⟨heT,R.bars e heT i,R.bars e heT j⟩

/-- An honest packet after homogeneous extraction. Sites on every marked center
are now ordered into three disjoint roles; the first two families are strictly
slope-separated. The crossing sets include endpoints/ties. -/
structure Chart (K : ℕ) (D : Finset ℝ) extends Packet K D where
  A : Finset Point
  B : Finset Point
  C : Finset Point
  withinA : A ⊆ P
  withinB : B ⊆ P
  withinC : C ⊆ P
  disjointAB : Disjoint A B
  disjointAC : Disjoint A C
  disjointBC : Disjoint B C
  roles : ∀ e ∈ T, w e 0 ∈ A ∧ w e 1 ∈ B ∧ w e 2 ∈ C
  f : Point → ℝ → ℝ
  cont : ∀ p, Continuous (f p)
  hit : ∀ e ∈ T, ∀ i, f (w e i) e.1 = e.2
  order : ∀ a ∈ A, ∀ b ∈ B, StrictAnti (fun t => f a t - f b t)
  times : Point → Point → Finset ℝ
  times_le : ∀ p q, (times p q).card ≤ 2
  crossings : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ t, f p t = f q t → t ∈ times p q

/-- Extract a chart at a cost depending only on the density. The original
`Packet` was rotated once; this step does not change any points or distances. -/
theorem Packet.chart {K : ℕ} {D : Finset ℝ} (R : Packet K D) (hK : 1 ≤ K) (hn : 24*K ≤ R.P.card) :
    ∃ S : Chart (RoleBins.coeff K) D, S.P = R.P := by
  obtain ⟨d,h0,h1,hd⟩ := exists_cutoff R.P R.T R.ysep
  have existsSheet (e : Point) (he : e ∈ R.T) (i : Fin 3) : ∃ s : Bool, g d (R.w e i) s e.1 = e.2 :=
    exists_sheet_of_unit (R.w e i) e (hd _ he _ (R.sites _ he _) (R.bars _ he _)) (R.bars _ he _)
  let s (e : Point) (i : Fin 3) := if he : e ∈ R.T then (existsSheet e he i).choose else false
  have hs (e : Point) (he : e ∈ R.T) (i : Fin 3) : g d (R.w e i) (s e i) e.1 = e.2 := by
    simpa only [s,dif_pos he] using (existsSheet e he i).choose_spec
  have hx : Set.InjOn Prod.fst (R.P : Set Point) := R.xsep.mono (by simp)
  obtain ⟨r⟩ := RoleBins.exists_selection R.P R.T R.w Prod.fst s K hK hn R.dense R.inj R.sites
    (fun p _ q _ hh => R.pair_cap p q hh) hx
  let σ : Fin 3 → Fin 3 := ![r.i,r.j,r.k]
  have hσ : Function.Injective σ := by
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp_all [σ,r.i_ne_j,r.i_ne_k,r.j_ne_k,r.i_ne_j.symm,r.i_ne_k.symm,r.j_ne_k.symm]
  let sign (p : Point) := if p ∈ r.C then r.third else r.common
  let f (p : Point) := g d p (sign p)
  let times (p q : Point) := if h : p.1 ≠ q.1 then
    (exists_crossingTimes h0 h1 p q h (sign p) (sign q)).choose else ∅
  have hA {a : Point} (ha : a ∈ r.A) : sign a = r.common :=
    if_neg (Finset.disjoint_left.mp r.disjoint_AC ha)
  have hB {b : Point} (hb : b ∈ r.B) : sign b = r.common :=
    if_neg (Finset.disjoint_left.mp r.disjoint_BC hb)
  have hC {c : Point} (hc : c ∈ r.C) : sign c = r.third := if_pos hc
  have hsub : ((R.P ∪ r.T' : Finset Point) : Set Point) ⊆ ↑(R.P ∪ R.T) :=
    Finset.union_subset_union_right r.T'_subset
  refine ⟨{
    P := R.P, T := r.T', w := fun e i => R.w e (σ i), dense := r.density,
    xsep := R.xsep.mono hsub, ysep := R.ysep.mono hsub,
    inj := fun e he => (R.inj e (r.T'_subset he)).comp hσ,
    sites := fun e he i => R.sites e (r.T'_subset he) (σ i),
    bars := fun e he i => R.bars e (r.T'_subset he) (σ i),
    avoid := fun e he => R.avoid e (r.T'_subset he),
    A := r.A, B := r.B, C := r.C,
    withinA := r.A_subset, withinB := r.B_subset, withinC := r.C_subset,
    disjointAB := r.disjoint_AB, disjointAC := r.disjoint_AC, disjointBC := r.disjoint_BC,
    roles := fun _ he => ⟨(r.tagged he).1, (r.tagged he).2.1, (r.tagged he).2.2.1⟩,
    f := f, cont := fun p => continuous_g h0 h1 p (sign p),
    hit := ?_, order := ?_, times := times, times_le := ?_, crossings := ?_ }, rfl⟩
  · intro e he i
    obtain ⟨ha,hb,hc,hsa,hsb,hsc⟩ := r.tagged he
    have hh := hs e (r.T'_subset he) (σ i)
    change g d _ (sign _) _ = _
    rw [← hh]
    fin_cases i
    · exact congrArg (fun k => g d (R.w e r.i) k e.1) ((hA ha).trans hsa.symm)
    · exact congrArg (fun k => g d (R.w e r.j) k e.1) ((hB hb).trans hsb.symm)
    · exact congrArg (fun k => g d (R.w e r.k) k e.1) ((hC hc).trans hsc.symm)
  · intro a ha b hb
    dsimp only [f]; rw [hA ha, hB hb]
    cases h : r.common with
    | true => exact strictAnti_upper_sub h0 h1 (r.order_true h ha hb)
    | false =>
      intro t u htu
      have := strictMono_lower_sub h0 h1 (r.order_false h ha hb) htu
      dsimp only at this ⊢; linarith
  · intro p q
    by_cases hh : p.1 ≠ q.1
    · simpa [times,hh] using (exists_crossingTimes h0 h1 p q hh (sign p) (sign q)).choose_spec.1
    · simp only [times,dif_neg hh,Finset.card_empty,Nat.zero_le]
  · intro p hp q hq hpq t ht
    have hn : p.1 ≠ q.1 := fun he => hpq (hx hp hq he)
    rw [show times p q = _ from dif_pos hn]
    exact ((exists_crossingTimes h0 h1 p q hn (sign p) (sign q)).choose_spec.2 t).mpr ht

/-- Failure of precisely the conjectured little-o estimate gives arbitrarily
large positive-density charts avoiding arbitrary prescribed finite menus. -/
theorem charts_of_not_limit (h : ¬ Limit) : ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, ∀ D : Finset ℝ,
    ∃ S : Chart K D, N ≤ S.P.card := by
  obtain ⟨k,hk,hp⟩ := packets_of_not_limit h
  have hcoef (k : ℕ) (hk : 1 ≤ k) : 1 ≤ RoleBins.coeff k := by
    change 0 < 2*k*(96*k)^3
    have hp : 0 < k := hk
    positivity
  refine ⟨RoleBins.coeff k,hcoef _ hk,?_⟩
  intro N D
  obtain ⟨R,hR⟩ := hp (max N (24*k)) D
  obtain ⟨S,hS⟩ := R.chart hk ((le_max_right ..).trans hR)
  rw [← hS] at hR
  exact ⟨S,(le_max_left ..).trans hR⟩

/-- Convenient sequence form for an ultrafilter at infinity, with the original
`MobileGerm` exhaustion; no consistency of the drawings at different sizes is needed. -/
theorem mobile_charts (h : ¬ Limit) : ∃ K : ℕ, 1 ≤ K ∧
    ∃ S : (m : ℕ) → Chart K (MobileGerm.algMenu m), ∀ m : ℕ, m ≤ (S m).P.card := by
  obtain ⟨K,hK,hs⟩ := charts_of_not_limit h
  choose S hS using fun m : ℕ => hs m (MobileGerm.algMenu m)
  exact ⟨K,hK,S,hS⟩

end Erdos104.DenseWitness
