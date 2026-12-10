import Submission.LittleSupplier
import Submission.ChooseRoot

/-!
# Prepared roots on the original mobile circle drawings

`of_not_limit` yields the finite drawings, the thinning, and a projecting
ultrafilter for every later choice of bottom exponent. `Prepared.good_top`
chooses a good *standard* top above a prescribed bound on that same filter.
Neither the marks nor the sites are rank pairs: both still live in the real
plane. The rank locations and clocks come from `clock_of_homogeneous`.
-/

noncomputable section
namespace Erdos104.InitialRoot

open Finset Filter
local notation "Pt" => Erdos104.Cartesian.Point

variable {K : ℕ} {menu : Finset ℝ}

/-- The graph-clock certificate from the two ordered roles. Its construction uses
all three graph hits and the supplied covering sets of crossing times. -/
def clock (C : DenseWitness.Chart K menu) : LittleTiles.ClockChart C.T C.P C.w C.P.card 8 :=
  Classical.choice (LittleDrawing.clock_of_homogeneous C)

/-- Codegrees count original center labels, even after restricting to an arbitrary subfamily. -/
theorem pair_cap (C : DenseWitness.Chart K menu) {H : Finset Pt} (hH : H ⊆ C.T)
    {v w : Pt} (hne : v ≠ w) : (ExpandTile.pairMarks H (LittleTiles.supp C.w) v w).card ≤ 2 := by
  classical
  refine (card_le_card (t := RoleBins.pairCenters C.T C.w v w) ?_).trans (C.toPacket.pair_cap v w hne)
  intro e he
  simp only [ExpandTile.pairMarks, mem_filter] at he
  obtain ⟨he,hv,hw⟩ := he
  exact RoleBins.mem_pairCenters.mpr ⟨hH he, LittleTiles.mem_supp.mp hv, LittleTiles.mem_supp.mp hw⟩

/-- The hereditary quadratic cap is a consequence of two distinct true slots and codegree two. -/
theorem cap (C : DenseWitness.Chart K menu) : ExpandTile.Cap C.T (LittleTiles.supp C.w) C.P 2 := by
  apply ExpandTile.cap_of_pairs _ _ _ (by norm_num)
  · intro e he
    exact ⟨C.w e 0, LittleTiles.mem_supp.mpr ⟨0,rfl⟩, C.w e 1, LittleTiles.mem_supp.mpr ⟨1,rfl⟩,
      (C.inj e he).ne (by decide : (0 : Fin 3) ≠ 1)⟩
  · intro v _ w _ hvw
    exact_mod_cast pair_cap C Subset.rfl hvw

/-- On the input side of thinning, `H`, `sites` and `supp` are *definitionally*
`C.T`, `C.P` and the three designated sites `univ.image (C.w e)`. -/
def chart (C : DenseWitness.Chart K menu) : RootPrep.Chart Pt Pt C.P.card 8 2 where
  H := C.T
  sites := C.P
  supp := LittleTiles.supp C.w
  loc := (clock C).loc
  path := (clock C).path
  bounded := (clock C).box
  inj := (clock C).inj
  card_sites := le_rfl
  lip v _ t u := max_le_iff.mpr ((clock C).path_lip v t u)
  genuine e he v hv := ⟨(clock C).within e he v hv, (clock C).time v e,
    (clock C).stop e he v hv, (clock C).path_at he hv⟩
  cap := cap C

theorem mem_support (C : DenseWitness.Chart K menu) {v e : Pt} :
    v ∈ (chart C).supp e ↔ ∃ j, C.w e j = v := LittleTiles.mem_supp

/-- Extensional form of the support, independent of the receiver's decidable equality on points. -/
theorem support_eq_image [DecidableEq Pt] (C : DenseWitness.Chart K menu) (e : Pt) :
    (chart C).supp e = univ.image (C.w e) := by
  ext v
  simp only [mem_support, mem_image, mem_univ, true_and]

theorem support_card (C : DenseWitness.Chart K menu) {e : Pt} (he : e ∈ C.T) :
    ((chart C).supp e).card = 3 := by
  classical
  let _ : DecidableEq Pt := Classical.decEq _
  change (LittleTiles.supp C.w e).card = 3
  rw [LittleTiles.supp, card_image_of_injective _ (C.inj e he)]
  simp

theorem density (C : DenseWitness.Chart K menu) (hK : 1 ≤ K) :
    (K : ℝ)⁻¹ * (C.P.card : ℝ)^2 ≤ ((chart C).H.card : ℝ) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from hK)
  rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hK', mul_comm]
  exact_mod_cast C.dense

/-- The original-input family and clocks in the precise `ChooseRoot` type. No bound on
pair codegrees, clock times, path loads or exceptional marks is left as an assumption. -/
theorem from_homogeneous {ι : Type*} (u : Ultrafilter ι) {M : ι → Finset ℝ} (hK : 1 ≤ K)
    (C : (i : ι) → DenseWitness.Chart K (M i)) (hN : Tendsto (fun i => (C i).P.card) u atTop) :
    ∃ (c : ℝ) (p : ChooseRoot.Constants 8 2 (K : ℝ)⁻¹ c)
      (F : ChooseRoot.PrepFamily u (fun i => chart (C i)) (fun i => (clock (C i)).time) p),
      ∀ s, F.j0 ≤ s → Nonempty (F.Lift s) := by
  have hδ : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < K from hK))
  obtain ⟨c,_,_,p,F,hF⟩ := ChooseRoot.from_charts u hN (fun i => chart (C i))
    (fun i => (clock (C i)).time) (by norm_num) hδ (.of_forall fun i => density (C i) hK)
    (fun i _ he _ hv => (clock (C i)).path_at he hv) (fun i => (clock (C i)).stop)
  exact ⟨c,p,F,hF⟩

/-- One sequence of genuine mobile charts and its persistent preparation. The
coefficient `K` from the counterexample controls density, **not** the pair cap (which is two).
`F.j0` and `p` are available before choosing a bottom exponent `s`. -/
structure Prepared (u : Ultrafilter ℕ) where
  base_atTop : (u : Filter ℕ) ≤ atTop
  K : ℕ
  hK : 1 ≤ K
  C : (m : ℕ) → DenseWitness.Chart K (MobileGerm.algMenu m)
  size : ∀ m, m ≤ (C m).P.card
  c : ℝ
  p : ChooseRoot.Constants 8 2 (K : ℝ)⁻¹ c
  F : ChooseRoot.PrepFamily u (fun i => chart (C i)) (fun i => (clock (C i)).time) p
  lift : ∀ s, F.j0 ≤ s → Nonempty (F.Lift s)

/-- Works on any chosen ultrafilter at infinity, with the *original* menu index. -/
theorem of_not_limit_on (h : ¬ DenseWitness.Limit) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Nonempty (Prepared u) := by
  obtain ⟨K,hK,C,hC⟩ := DenseWitness.mobile_charts h
  have hN := (tendsto_atTop_mono hC tendsto_id).mono_left hu
  obtain ⟨c,p,F,L⟩ := from_homogeneous u hK C hN
  exact ⟨⟨hu,K,hK,C,hC,c,p,F,L⟩⟩

/-- Main entry: the negated limit alone supplies the prepared family. -/
theorem of_not_limit (h : ¬ DenseWitness.Limit) : Nonempty (Prepared (hyperfilter ℕ)) :=
  of_not_limit_on h _ Nat.hyperfilter_le_atTop

/-- Original geometric laws at a single physical center. Avoidance refers to *all*
distinct sites with true unit bars at that center, not just to pairs of designated slots. -/
structure MarkFacts (C : DenseWitness.Chart K menu) (e : Pt) : Prop where
  mem : e ∈ C.T
  inj : Function.Injective (C.w e)
  roles : C.w e 0 ∈ C.A ∧ C.w e 1 ∈ C.B ∧ C.w e 2 ∈ C.C
  sites : ∀ j, C.w e j ∈ C.P
  bars : ∀ j, Erdos104.Cartesian.sqDist e (C.w e j) = 1
  hit : ∀ j, C.f (C.w e j) e.1 = e.2
  avoid : ∀ v ∈ C.P, ∀ w ∈ C.P, v ≠ w → Erdos104.Cartesian.sqDist e v = 1 →
    Erdos104.Cartesian.sqDist e w = 1 → Erdos104.Cartesian.sqDist v w ∉ menu

/-- All designated sides avoid the menu; the stronger unrestricted avoidance is `b.avoid`. -/
theorem MarkFacts.side_avoid {C : DenseWitness.Chart K menu} {e : Pt} (b : MarkFacts C e)
    (j k : Fin 3) (hjk : j ≠ k) : Erdos104.Cartesian.sqDist (C.w e j) (C.w e k) ∉ menu :=
  b.avoid _ (b.sites j) _ (b.sites k) (b.inj.ne hjk) (b.bars j) (b.bars k)

namespace Prepared

variable {u : Ultrafilter ℕ} (R : Prepared u)

/-- All the center laws persist throughout the retained chart, including the exception. -/
theorem retained {i : ℕ} {e : Pt} (he : e ∈ R.F.H i) : MarkFacts (R.C i) e := by
  have h : e ∈ (R.C i).T := R.F.sub i he
  exact ⟨h, (R.C i).inj e h, (R.C i).roles e h, (R.C i).sites e h, (R.C i).bars e h,
    (R.C i).hit e h, (R.C i).avoid e h⟩

/-- Every index is an actual root, not an almost-everywhere choice of a dummy mark. -/
theorem at_root (z : R.F.Index) : MarkFacts (R.C z.1) (R.F.mark z) := R.retained (R.F.mark_mem z)

theorem arity (i : ℕ) {e : Pt} (he : e ∈ R.F.H i) : ((R.F.chart i).supp e).card = 3 :=
  support_card _ (R.retained he).mem

/-- The real codegree bound in the orientation used by `GrowClean.capture`. -/
theorem pairs (i : ℕ) (v w : Pt) (hwv : w ≠ v) :
    ((ExpandTile.pairMarks (R.F.H i) (R.F.chart i).supp v w).card : ℝ) ≤ 2 := by
  exact_mod_cast pair_cap (R.C i) (R.F.sub i) hwv.symm

/-- The rooted menu index (as well as the site count) tends to infinity. -/
theorem tendsto_menu {s : ℕ} (T : R.F.Lift s) : Tendsto (fun z : R.F.Index => z.1) T.w atTop :=
  T.tendsto_fst.mono_right R.base_atTop

abbrev Partition := GridMax.Grid → Finset (Finset Pt)

/-- A certificate at one standard top: preparation and the heavy-bin flags refer to
exactly the same original clock, retained mark family and rooted index. -/
structure AtScale (s J : ℕ) (P : Partition) (z : R.F.Index) : Prop where
  good : RootPrep.RootGood (R.F.chartAt z) (R.F.exAt z) (2^s) (2^J) (R.p.B*2^J)
    R.p.L R.p.α R.p.γ R.p.β R.p.θ P (R.F.mark z)
  flags : DominatedBins.badMarks (GrowClean.slots (R.F.chartAt z).supp (R.F.timeAt z))
    (R.F.H z.1) R.c R.F.j0 J ⊆ R.F.exAt z

/-- In particular the chosen root itself has not been charged to *either* error. -/
theorem AtScale.clean {R : Prepared u} {s J : ℕ} {P : Partition} {z : R.F.Index} (a : R.AtScale s J P z) :
    R.F.mark z ∉ (R.F.chartAt z).errors (R.F.exAt z) (R.p.B*2^J) R.p.L P :=
  a.good.not_error (R.p.θ_lt_β.trans R.p.β_lt_one)

/-- At every eligible level every flag bin of the root has the promised load in `F.H`,
not a load recomputed on the clean subset. -/
theorem AtScale.root_load {R : Prepared u} {s J : ℕ} {P : Partition} {z : R.F.Index}
    (a : R.AtScale s J P z) {j : ℕ} (hj : j ∈ Icc R.F.j0 J) {b : Pt × ℕ}
    (hb : b ∈ DominatedBins.labels (GrowClean.slots (R.F.chartAt z).supp (R.F.timeAt z)) j (R.F.mark z)) :
    R.c * 2^j ≤ ((DominatedBins.hits (GrowClean.slots (R.F.chartAt z).supp (R.F.timeAt z))
      (R.F.H z.1) j b).card : ℝ) := by
  exact RootPrep.bin_load_of_not_exception _ a.flags (R.F.mark_mem z)
    (fun h => a.clean (by simp only [RootPrep.Chart.errors, mem_union]; exact Or.inl h)) hj hb

/-- In particular, no abstract membership witness is needed to use the load at an actual slot. -/
theorem AtScale.slot_load {R : Prepared u} {s J : ℕ} {P : Partition} {z : R.F.Index}
    (a : R.AtScale s J P z) {j : ℕ} (hj : j ∈ Icc R.F.j0 J) (k : Fin 3) :
    let e := R.F.mark z
    let v := (R.C z.1).w e k
    R.c * 2^j ≤ ((DominatedBins.hits (GrowClean.slots (R.F.chartAt z).supp (R.F.timeAt z))
      (R.F.H z.1) j (v, R.F.timeAt z v e / 2^j)).card : ℝ) := by
  dsimp only
  apply a.root_load hj
  let v := (R.C z.1).w (R.F.mark z) k
  let t := R.F.timeAt z v (R.F.mark z)
  simp only [DominatedBins.labels, GrowClean.slots, mem_image]
  exact ⟨(v,t), ⟨v,LittleTiles.mem_supp.mpr ⟨k,rfl⟩,rfl⟩, rfl⟩

/-- For *each* fixed good top, representatives of the partition on the actual rooted filter. -/
theorem at_top {s : ℕ} (T : R.F.Lift s) (J : ℕ) (hJ : J ∈ T.tops) :
    ∃ P : R.F.Index → Partition, ∀ᶠ z in T.w, R.AtScale s J (P z) z := by
  obtain ⟨P,hP⟩ := T.partition J hJ
  exact ⟨P, (hP.and (T.flags J)).mono fun _ h => ⟨h.1,h.2⟩⟩

/-- The bound `m` may be chosen *after* `T.w`; no intersection of countably many
finite-witness events in that ultrafilter is claimed or needed. -/
theorem good_top {s : ℕ} (T : R.F.Lift s) (m : ℕ) : ∃ J ∈ T.tops, m ≤ J ∧
    ∃ P : R.F.Index → Partition, ∀ᶠ z in T.w, R.AtScale s J (P z) z := by
  obtain ⟨J,hJ,hm⟩ := T.cofinal m
  exact ⟨J,hJ,hm,R.at_top T J hJ⟩

end Prepared
end Erdos104.InitialRoot
