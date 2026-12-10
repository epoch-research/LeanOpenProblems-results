import Submission.TorusRadix
import Submission.TorusParams
import Submission.TorusTarget
import Submission.TorusBins
import Submission.TorusIncidence
import Submission.TorusGeometry
import Submission.TorusBits

/-! # The tracks sampled by progressions of integers

All words in the finite lists below come from actual progressions. Equal table keys on two
tracks are identified: the clocks used to define the coloring depend only on the integer.
-/

namespace Torus138

noncomputable section

set_option linter.style.openClassical false
open scoped Classical

/-- A choice of the scales, past the mesh and catalog thresholds. -/
structure ClockRun where
  b : ℕ
  K : ℕ
  D : ℕ
  k : ℕ
  hD : 0 < D
  hk : 2 ≤ k
  mesh : 4 * k * paramq k < paramQ K D k
  catalog : CatalogArithBounds (paramG b) D k

namespace ClockRun

variable (r : ClockRun)

abbrev N := paramN r.b r.k
abbrev G := paramG r.b
abbrev R := paramR r.G r.D r.k
abbrev Q := paramQ r.K r.D r.k
abbrev q := paramq r.k
abbrev H := paramH r.k
abbrev J := relDepth r.D (r.G*r.k / r.D + 1)
abbrev Wt := r.k/r.H + 1
abbrev A := AP r.N r.k
abbrev Tm := Fin r.k
abbrev CKey := CoarseKey r.D (RelSlotLabel r.J r.k)
abbrev FKey := (Fin r.D → ℤ) × ℤ

/-- The shifted integer orbit, with the standard lift to the unit cube. -/
def xAt (n : ℕ) (i : Fin r.D) := Int.fract (radixShift r.D r.R r.q + (n : ℝ)*radixTheta r.D r.R i)

def u (a : r.A) := r.xAt a.a
def beta (a : r.A) (i : Fin r.D) := Int.fract ((a.d : ℝ)*radixTheta r.D r.R i)

def yAt (n : ℕ) := radixHeight r.D r.R r.q n

def cellAt (n : ℕ) (i : Fin r.D) := ⌊(r.Q : ℝ) * r.xAt n i⌋

def coarseAt (n : ℕ) : r.CKey := (r.cellAt n, fun i => relSlot r.J r.k (r.yAt n i))

def fineAt (n : ℕ) : r.FKey := (r.cellAt n, quadBin (trWidth r.R r.k) (r.yAt n))

/-- Three constituents of the track words, written in the coordinates used by the catalogs. -/
abbrev m (a : r.A) := trM (k := r.k) r.Q (r.u a) (r.beta a)
abbrev s (a : r.A) := sword r.k r.q (relSlot r.J r.k) (r.u a) (r.beta a)
abbrev v (a : r.A) (t : r.Tm) := quadBin (trWidth r.R r.k) (trY r.q (r.u a) (r.beta a) t)

def coarse (a : r.A) := coarseTrack r.k r.Q r.q (relSlot r.J r.k) (r.u a) (r.beta a)
def fine (a : r.A) (t : r.Tm) : r.FKey := (r.m a t, r.v a t)

theorem trX_term (a : r.A) (t : r.Tm) (i : Fin r.D) :
    trX (r.u a) (r.beta a) t i = r.xAt (a.term t) i := by
  dsimp only [trX, u, beta, xAt, AP.term]
  rw [fract_add_nat_mul_fract]
  apply congrArg Int.fract
  push_cast
  ring

theorem trY_term (a : r.A) (t : r.Tm) : trY r.q (r.u a) (r.beta a) t = r.yAt (a.term t) := by
  funext i
  change Int.fract (_ * trX _ _ _ _) = Int.fract (_ * r.xAt (a.term t) i)
  rw [r.trX_term]

theorem trM_term (a : r.A) (t : r.Tm) : r.m a t = r.cellAt (a.term t) := by
  funext i
  change ⌊_ * trX _ _ _ _⌋ = ⌊_ * r.xAt (a.term t) i⌋
  rw [r.trX_term]

theorem coarse_term (a : r.A) (t : r.Tm) : r.coarse a t = r.coarseAt (a.term t) := by
  change (r.m a t, fun i => relSlot r.J r.k (trY r.q (r.u a) (r.beta a) t i)) = _
  rw [r.trM_term, r.trY_term]; rfl

theorem fine_term (a : r.A) (t : r.Tm) : r.fine a t = r.fineAt (a.term t) := by
  change (r.m a t, quadBin _ (trY r.q (r.u a) (r.beta a) t)) = _
  rw [r.trM_term, r.trY_term]; rfl

theorem separated (a : r.A) : StepSeparated r.k r.R (r.beta a) := by
  apply separated_of_fractScale
  intro g hg hlt
  have hd : a.d ≤ r.N := Nat.le_of_lt_succ a.val.2.isLt
  apply radixTheta_separation (two_le_paramR _ _ _) (Nat.mul_pos hg a.d_pos)
  exact (Nat.mul_le_mul hlt.le hd).trans_lt (mul_paramN_lt_paramM r.b r.k r.hD)

private theorem relative (a : r.A) (l t : r.Tm) (he : r.s a l = r.s a t) (i : Fin r.D) :
    |trY r.q (r.u a) (r.beta a) l i - trY r.q (r.u a) (r.beta a) t i| ≤
      min (trY r.q (r.u a) (r.beta a) l i) (1-trY r.q (r.u a) (r.beta a) l i) / (2*r.k) := by
  have h := congrFun he i
  change relSlot r.J r.k (trY r.q (r.u a) (r.beta a) l i) =
    relSlot r.J r.k (trY r.q (r.u a) (r.beta a) t i) at h
  rw [r.trY_term, r.trY_term] at h ⊢
  have hR : 0 < r.R := lt_of_lt_of_le (by decide : 0 < 2) (two_le_paramR _ _ _)
  have hl := radixHeight_bounds (D := r.D) hR (paramq_pos r.k) (a.term l) i
  have ht := radixHeight_bounds (D := r.D) hR (paramq_pos r.k) (a.term t) i
  exact relSlot_close_radix r.hk (R := r.R) rfl (le_refl r.J) hl.1 hl.2 ht.1 ht.2 h

/-- All three geometric alternatives, with multiplicities expressed as numbers of visits. -/
theorem geometry (a : r.A) :
    (∀ z, visits (fun t => r.fine a t = z) ≤ 2) ∧
    (Function.Injective (r.m a) ∨ CatalogSlope r.k r.Q (r.beta a) ∧
      ((∀ x, visits (fun t => r.coarse a t = x) ≤ r.Wt) ∨
        r.v a ∈ quadraticCatalog r.k (32*r.D*r.R^2*r.k^4))) := by
  classical
  have hk := r.hk
  have h := track_geometry (r.s a) (paramH_pos (by omega : 0 < r.k))
    (lt_of_lt_of_le (by decide : 0 < 2) (two_le_paramR r.G r.D r.k))
    (paramq_pos r.k) r.mesh (paramq_dvd_paramQ _ _ _) (fun _ => dvd_paramq)
    (fun _ => Int.fract_nonneg _) (fun _ => Int.fract_lt_one _) (r.separated a) (r.relative a)
  refine ⟨fun z => ?_, ?_⟩
  · unfold visits; convert! h.1 z using 1; congr
  · rcases h.2 with hinj | ⟨hn, hmul | ⟨A,B,C,hv⟩⟩
    · exact Or.inl hinj
    · refine Or.inr ⟨hn, Or.inl (fun x => ?_)⟩
      unfold visits; convert! hmul x using 1; congr
    · exact Or.inr ⟨hn, Or.inr (mem_quadraticCatalog_of_scaled hv (tr_quad_bounds _ _ _ _))⟩

/-- AP indices are used for selecting the catalog. Events within a class will instead be indexed
by the distinct words that occur, so that multiple realizations count only once. -/
def injSet : Finset r.A := Finset.univ.filter fun a => Function.Injective (r.m a)
def boundedSet : Finset r.A := Finset.univ.filter fun a =>
  ¬ Function.Injective (r.m a) ∧ ∀ x, visits (fun t => r.coarse a t = x) ≤ r.Wt
def flatSet : Finset r.A := Finset.univ.filter fun a =>
  ¬ Function.Injective (r.m a) ∧ ¬ ∀ x, visits (fun t => r.coarse a t = x) ≤ r.Wt

theorem classify (a : r.A) : a ∈ r.injSet ∨ a ∈ r.boundedSet ∨ a ∈ r.flatSet := by
  simp only [injSet, boundedSet, flatSet, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem coarse_visits_inj {a : r.A} (ha : a ∈ r.injSet) (x : r.CKey) :
    visits (fun t => r.coarse a t = x) ≤ 1 := by
  have hinj := (Finset.mem_filter.mp ha).2
  have hi : Function.Injective (r.coarse a) := fun _ _ h => hinj (congrArg Prod.fst h)
  unfold visits
  convert! injective_fiber_bound (r.coarse a) hi x using 1; congr

theorem coarse_visits_bounded {a : r.A} (ha : a ∈ r.boundedSet) (x : r.CKey) :
    visits (fun t => r.coarse a t = x) ≤ r.Wt := (Finset.mem_filter.mp ha).2.2 x

theorem fine_visits (a : r.A) (z : r.FKey) : visits (fun t => r.fine a t = z) ≤ 2 :=
  (r.geometry a).1 z

theorem near_bounded (a : r.A) (ha : a ∈ r.boundedSet) : CatalogSlope r.k r.Q (r.beta a) :=
  ((r.geometry a).2.resolve_left (Finset.mem_filter.mp ha).2.1).1

theorem near_flat (a : r.A) (ha : a ∈ r.flatSet) : CatalogSlope r.k r.Q (r.beta a) :=
  ((r.geometry a).2.resolve_left (Finset.mem_filter.mp ha).2.1).1

theorem quad_flat (a : r.A) (ha : a ∈ r.flatSet) :
    r.v a ∈ quadraticCatalog r.k (32*r.D*r.R^2*r.k^4) := by
  have h := (Finset.mem_filter.mp ha).2
  exact (((r.geometry a).2.resolve_left h.1).2).resolve_left h.2

private theorem meshCard : Fintype.card (RelCutIndex r.J r.k) ≤ catMeshSize r.G r.D r.k := by
  have hk := r.hk
  have hj : r.J + 1 ≤ catLength r.G r.D r.k := Nat.succ_le_succ (relDepth_le_linear _ _ _)
  have hs : 2*r.k + 1 ≤ 4*r.k := by omega
  rw [card_relCuts, catMeshSize]
  exact Nat.mul_le_mul_left 2 ((Nat.mul_le_mul hj hs).trans (by rw [Nat.mul_comm]; omega :
    catLength r.G r.D r.k * (4*r.k) ≤ 4*r.k*catLength r.G r.D r.k + 1))

/-- Compressed local budget for injective-cell progressions. -/
theorem card_inj (x : r.CKey) :
    ((r.injSet.image r.coarse).filter fun w => x ∈ wordKeys w).card ≤ r.Q^r.D * r.k^catExponent r.D := by
  have h := (card_anyWords_poly (k := r.k) (q := r.q) (relCuts_determine r.J r.k) (paramQ_pos r.K r.D r.k)
      r.catalog r.meshCard r.injSet r.u r.beta x.1 id (fun y => y = x) (fun _ h => congrArg Prod.fst h))
  simp only [mem_wordKeys]
  unfold incidenceWords at h
  convert! h using 1; congr

/-- Compressed local budget for bounded-multiplicity repeated progressions. -/
theorem card_bounded (x : r.CKey) :
    ((r.boundedSet.image r.coarse).filter fun w => x ∈ wordKeys w).card ≤ r.k^catExponent r.D := by
  have h := (card_repeatWords_poly (k := r.k) (q := r.q) (relCuts_determine r.J r.k) r.catalog r.meshCard
      r.boundedSet r.u r.beta r.near_bounded x.1 id (fun y => y = x) (fun _ h => congrArg Prod.fst h))
  simp only [mem_wordKeys]
  unfold incidenceWords at h
  convert! h using 1; congr

/-- Compressed incidence through a fine key; the flat catalog gives an extra `R^6` loss. -/
theorem card_flat (z : r.FKey) :
    ((r.flatSet.image (fun a t => (r.coarse a t, r.fine a t))).filter
      fun w => z ∈ wordKeys (fun t => (w t).2)).card ≤ r.R^6 * r.k^catFineExponent r.D := by
  let decode (x : r.CKey × ℤ) : r.CKey × r.FKey := (x.1, x.1.1, x.2)
  have h := (card_flatWords_poly (k := r.k) (q := r.q) (relCuts_determine r.J r.k) r.catalog r.meshCard
      (two_le_paramR r.G r.D r.k) r.flatSet r.u r.beta r.v r.near_flat r.quad_flat z.1 decode
      (fun y => y.2 = z) (fun _ h => congrArg Prod.fst h))
  simp only [mem_wordKeys]
  unfold incidenceWords at h
  convert! h using 1; congr; apply Subsingleton.elim

/-- For the uncompressed sparse-table charge we only need a bound on the number of actual APs. -/
theorem card_aps (hb : 0 < r.b) : Fintype.card r.A ≤ r.N ^ 2 * r.k ^ 2 := by
  have hk := r.hk
  have hN : 1 ≤ r.N := pow_pos hb _
  have hl : r.N + 1 ≤ r.N * r.k := calc
    r.N + 1 ≤ r.N + r.N := by omega
    _ = r.N * 2 := by omega
    _ ≤ r.N * r.k := Nat.mul_le_mul_left _ hk
  exact (AP.card_le r.N r.k).trans ((Nat.pow_le_pow_left hl 2).trans_eq (mul_pow _ _ _))

theorem cover : r.injSet ∪ r.boundedSet ∪ r.flatSet = Finset.univ := by
  ext a
  have := r.classify a
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  tauto

end ClockRun
end
end Torus138
