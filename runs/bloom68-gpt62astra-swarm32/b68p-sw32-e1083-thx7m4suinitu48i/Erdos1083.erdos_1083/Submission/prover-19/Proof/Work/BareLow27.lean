import Submission.Proof.Work.BareNode27
import Submission.Proof.Work.WCutMenu14
import Submission.Proof.Work.WCutTrace14Fiber

/-!
# The positive-dimensional low/low cut on an actual bare witness node

`menu` fixes all four numerical bounds before the node, its dimension, the active
coordinates, or the edge witnesses. `Menu.run` uses the two ambient low-trace relations
on the *actual* projected fibers of `s.lowLow`. The packet's one polynomial defines
`Output.lower`; the same original edge labels and their assigned witnesses survive there.
-/

noncomputable section
namespace Erdos1083.BareLow27

open BareNode27 BareFmt27 BareFormat8 BareRankGlue RealRank PolarForest32 PolarClaims5
open WitnessCut14 WitnessCut14.Forest Finset
open scoped Classical

-- The two arithmetic certificates from /workspace/BareDispatchCertificates.lean.
-- Keep them local to this namespace: the stand-alone audit is not a Work import.
/-- Arithmetic contract of `WitnessCut14.cut_at`, at the exact tangent threshold. -/
private theorem cutIff {d z j : ℕ} (hd : 0 < d) (hz : 0 < z) (hmax : z ≤ 2*d-1) :
    j * (2*d-1) ≤ z * (d-1) ↔ 2*j < z := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [show 2*(t+1)-1 = 2*t+1 by omega, show t.succ - 1 = t by omega]
  rw [show 2*(t+1)-1 = 2*t+1 by omega] at hmax
  constructor
  · intro h
    by_contra! hbad
    have hj : 0 < j := by omega
    have hmul := Nat.mul_le_mul_right t hbad
    nlinarith
  · intro h
    have hj : j ≤ t := by omega
    have hmul := Nat.mul_le_mul_right t (show 2*j+1 ≤ z by omega)
    nlinarith

/-- Nat truncation is harmless at positive z; the endpoint is *strictly* below half. -/
theorem takeLow {d z : ℕ} (hd : 0 < d) (hz : 0 < z) (hmax : z ≤ 2*d-1) :
    ((z+1)/2-1)*(2*d-1) ≤ z*(2*d-1-d) := by
  rw [show 2*d-1-d = d-1 by omega]
  exact (cutIff hd hz hmax).2 (by omega)

/-- The relation degree uses the common input format `b`, not the format of an
already chosen node. The trace order may vary with `z`; the packet bounds do not. -/
def Menu (d b : ℕ) (ε τ : ℝ) (B : Bounds) : Prop :=
  ∀ z, 0 < z → z ≤ 2*d-1 → Available d d z (halfUp z-1) (halfUp z-1)
    (relDeg (I d) b) (relDeg (I d) b) ε τ B

theorem menu {d : ℕ} (hd : 0 < d) (b : ℕ) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ B : Bounds, Menu d b ε τ B := by
  have slope (z : ℕ) (hz : 0 < z) (hm : z ≤ 2*d-1) :
      (halfUp z-1)*(d+d-1) ≤ z*(d+d-1-d) := by
    simpa only [two_mul] using takeLow hd hz hm
  exact through (2*d-1) (fun z ↦ halfUp z-1) (fun z ↦ halfUp z-1)
    (fun _ ↦ relDeg (I d) b) (fun _ ↦ relDeg (I d) b) hd hd slope slope hε hτ

variable {d L b : ℕ} {i : Input d L} {ε τ : ℝ} {B : Bounds}

theorem low_subset (s : Node i) : s.lowLow ⊆ s.E := filter_subset ..

/-- Uniform common vanishers on both finite filter-images required by #14. Arbitrary
coordinate subsets are allowed here; only the choice used for the wall has to be active. -/
theorem low_wallDeps (s : Node i) (hb : s.fmt ≤ b) (J : Finset (Witness (I d))) :
    (∀ u ∈ s.lowLow.image Prod.fst, Trace.WallDep
      ((s.lowLow.filter fun e ↦ e.1 = u).image (Gate.π J ∘ s.w))
      (halfUp (dim s.W)-1) (relDeg (I d) b)) ∧
    (∀ v ∈ s.lowLow.image Prod.snd, Trace.WallDep
      ((s.lowLow.filter fun e ↦ e.2 = v).image (Gate.π J ∘ s.w))
      (halfUp (dim s.W)-1) (relDeg (I d) b)) := by
  have fiber (v : Edge i → Space i.A.V)
      (hl : ∀ e ∈ s.lowLow, name i s.c (v e) ∈ lowAt s.W (halfUp (dim s.W)))
      (hw : ∀ e ∈ s.lowLow, s.w e ∈ traceAt s.W (name i s.c (v e))) :
      ∀ u ∈ s.lowLow.image v, Trace.WallDep
        ((s.lowLow.filter fun e ↦ v e = u).image (Gate.π J ∘ s.w))
        (halfUp (dim s.W)-1) (relDeg (I d) b) := by
    rintro u hu
    obtain ⟨e, he, rfl⟩ := mem_image.mp hu
    exact wallDep_of_subset_project (Gate.slots J) ((s.format.mono hb).lowWall (hl e he))
      (endpoint_subset_project (S := fun u ↦ traceAt s.W (name i s.c u)) (v := v)
        (Gate.slots J) (fun k hk ↦ ⟨s.w k, hw k hk, rfl⟩) (v e))
  exact ⟨fiber Prod.fst (fun _ he ↦ s.low_red he) (fun e he ↦ (s.assigned e (low_subset s he)).1),
    fiber Prod.snd (fun _ he ↦ s.low_blue he) (fun e he ↦ (s.assigned e (low_subset s he)).2)⟩

/-- Actual projected packet at a maximum active coordinate set of this node. -/
structure Output (s : Node i) (b : ℕ) (ε τ : ℝ) (B : Bounds) where
  fmt_le : s.fmt ≤ b
  J : Finset (Witness (I d))
  J_mem : J ∈ active s.W
  J_card : J.card = dim s.W
  packet : Packet (Fam d L) (i := i) s.lowLow (Gate.π J ∘ s.w) ε τ B

namespace Output
variable {s : Node i} (o : Output s b ε τ B)

/-- One child, not a list of projected points. Use the common degree cap even when
the returned polynomial is smaller. No injectivity of `s.w` is needed. -/
def lower : Node i :=
  s.child o.J o.packet.g o.fmt_le o.packet.deg
    (zeroMask (F := Fam d L) (i := i) s.lowLow (Gate.π o.J ∘ s.w) o.packet.g)
    ((filter_subset ..).trans (low_subset s)) (fun _ he ↦ (mem_filter.mp he).2)

@[simp] theorem lower_E : o.lower.E =
    zeroMask (F := Fam d L) (i := i) s.lowLow (Gate.π o.J ∘ s.w) o.packet.g := rfl

@[simp] theorem lower_W : o.lower.W = Gate.child s.W o.J o.packet.g := rfl

@[simp] theorem lower_w : o.lower.w = s.w := rfl

@[simp] theorem lower_c : o.lower.c = s.c := rfl

@[simp] theorem lower_fmt : o.lower.fmt = wallFmt b B.degree := rfl

/-- An original low/low occurrence is in the native wall child exactly when its
own assigned ambient matrix belongs to the new support. -/
theorem mem_lower_iff (e : Edge i) : e ∈ o.lower.E ↔ e ∈ s.lowLow ∧ s.w e ∈ o.lower.W := by
  change e ∈ s.lowLow.filter _ ↔ _
  constructor
  · intro he
    obtain ⟨hE, hg⟩ := mem_filter.mp he
    exact ⟨hE, s.assigned_mem e (low_subset s hE), hg⟩
  · rintro ⟨hE, hw⟩
    exact mem_filter.mpr ⟨hE, hw.2⟩

theorem lower_rank : o.lower.rank < s.rank := Gate.progress o.J_mem o.packet.nz

theorem strict_parent (k : Fin o.packet.ns) : (o.packet.strict k).E ⊆ s.E :=
  (o.packet.strict_sub k).trans (low_subset s)

theorem cover : (3/4:ℝ)*s.lowLow.card ≤ (o.lower.E.card:ℝ) + ∑ k, ((o.packet.strict k).E.card:ℝ) :=
  o.packet.cover

theorem pack : (∑ k, price d d (o.packet.strict k).r ε) ≤ τ * price d d i.R ε := o.packet.pack

end Output

/-- Apply the fixed menu to a large-radius, positive-dimensional witness node. All
threshold tests are on the original mask; the only wall passed on is `Output.lower`. -/
theorem Menu.run (m : Menu d b ε τ B) (hd : 0 < d) (s : Node i) (hb : s.fmt ≤ b)
    (hR : B.Rmin ≤ i.R) (hz : 0 < dim s.W) : Nonempty (Output s b ε τ B) := by
  obtain ⟨J,hJ,hcard⟩ := Gate.exists_max_active hz
  have hc : J.card = dim s.W := hcard
  have cut := m J.card (hc.symm ▸ hz) (hc.symm ▸ s.dim_le hd)
  obtain ⟨hx,hy⟩ := low_wallDeps s hb J
  rw [← hc] at hx hy
  obtain ⟨p⟩ := cut (Fam d L) i hR s.lowLow (Gate.π J ∘ s.w) ((low_subset s).trans s.eligible)
    hx hy
  exact ⟨⟨hb,J,hJ,hc,p⟩⟩

/-- A single before-input existential packages both the full menu and its node-level
producer. In particular the radius cutoff and the child's format budget can be read
from the very same `B` at every positive-dimensional node of format at most `b`. -/
theorem uniform {d : ℕ} (hd : 0 < d) (b : ℕ) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ B : Bounds, Menu d b ε τ B ∧ ∀ {L : ℕ} (i : Input d L) (s : Node i),
      s.fmt ≤ b → B.Rmin ≤ i.R → 0 < dim s.W → Nonempty (Output s b ε τ B) := by
  obtain ⟨B,m⟩ := menu hd b hε hτ
  exact ⟨B,m,fun {_} _ s ↦ m.run hd s⟩

end Erdos1083.BareLow27
