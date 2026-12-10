import Submission.Proof.Work.WCutMenu14
import Submission.Proof.Work.WCutTrace14Fiber
import Submission.Proof.Work.WCutTerminal14

/-!
# From assigned witnesses to a polar forest cut

A positive-dimensional stratum has three possible exceptional arms: its two high-trace
endpoint masks (sent to proper endpoint supports or directly charged), and ONE native
polynomial wall in the witness space. The two high masks may overlap. No witness or
endpoint label is manufactured on a strict leaf. The potential on the native wall is
proved to decrease even if its dimension stays constant. The rank-zero alternative
uses a bounded grid of possible witnesses and the price of a fixed-witness rectangle.
-/

namespace Erdos1083.WitnessCut14.Forest

open Finset HamCut.Partition PolarForest32 PolarClaims5 MvPolynomial
open scoped Classical

noncomputable section

variable {a b : ℕ} {F : Family a b} {i : F.ι} {G : Strata F} {s : G.Node i}
    {σ : Type*}

/-- One actual lift per selected incidence of a witness chart. `Sx` and `Sy` are
its two ambient trace families. They can already include the support and all gates. -/
structure Scene (F : Family a b) (i : F.ι) (σ : Type*) where
  E : Finset (F.Pair i)
  eligible : E ⊆ F.flags i
  W : Set (σ → ℝ)
  w : F.Pair i → σ → ℝ
  Sx : F.Left i → Set (σ → ℝ)
  Sy : F.Right i → Set (σ → ℝ)
  valid : ∀ e ∈ E, w e ∈ W ∧ w e ∈ Sx e.1 ∧ w e ∈ Sy e.2

/-- A bounded-complexity list of same-scale fallback nodes. The list need not be
disjoint or nonempty. The actual number of terms is used in its mass. -/
structure Arms (G : Strata F) {i : F.ι} (s : G.Node i) (fmt : ℕ) where
  n : ℕ
  node : Fin n → G.Node i
  lt : ∀ k, G.rank (node k) < G.rank s
  bound : ∀ k, G.fmt (node k) ≤ fmt

variable {D : ℕ}

def Arms.mass (l : Arms G s D) : ℝ := ∑ k, ((G.edges (l.node k)).card : ℝ)

def Arms.empty (G : Strata F) {i : F.ι} (s : G.Node i) (d : ℕ) : Arms G s d :=
  ⟨0, Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩

/-- An endpoint fallback or a new native wall may add a single node to the list. -/
def Arms.cons (l : Arms G s D) (x : G.Node i) (hx : G.rank x < G.rank s) (hd : G.fmt x ≤ D) :
    Arms G s D where
  n := l.n+1
  node := Fin.cases x l.node
  lt := Fin.cases hx l.lt
  bound := Fin.cases hd l.bound

@[simp] theorem Arms.mass_cons (l : Arms G s D) (x : G.Node i) (hx : G.rank x < G.rank s)
    (hd : G.fmt x ≤ D) : (l.cons x hx hd).mass = ((G.edges x).card:ℝ) + l.mass := by
  change (∑ k : Fin (l.n+1), ((G.edges (Fin.cases x l.node k)).card:ℝ)) = _
  rw [Fin.sum_univ_succ]
  simp [mass]

/-- Restrict a chart to edges with two low endpoints. High predicates may be determined
by rank in the whole witness stratum or by tests only in the chosen projection. -/
def Scene.low (A : Scene F i σ) (Xh : F.Left i → Prop) (Yh : F.Right i → Prop) :=
  A.E.filter fun e ↦ ¬Xh e.1 ∧ ¬Yh e.2

/-- One way to route the exceptions: each high red and high blue marked occurrence is
in the directly priced set or in some actual lower node. No bound is imposed on the
total population of any query support not yet processed. -/
def Routed (A : Scene F i σ) (Xh : F.Left i → Prop) (Yh : F.Right i → Prop)
    (direct : Finset (F.Pair i)) (l : Arms G s D) :=
  ∀ e ∈ A.E, Xh e.1 ∨ Yh e.2 → e ∈ direct ∨ ∃ k, e ∈ G.edges (l.node k)

/-- Uniform prune accounting: the heavy-cell loss is paid only on `A.low`.
The geometry can see `θ` of the current mask and choose `frac ≤ (3/4)*θ`. -/
theorem Routed.retained {A : Scene F i σ} {Xh : F.Left i → Prop} {Yh : F.Right i → Prop}
    {direct : Finset (F.Pair i)} {l : Arms G s D} (route : Routed A Xh Yh direct l)
    {frac θ : ℝ} (hfrac : frac ≤ (3/4:ℝ)*θ) (seen : θ*(G.edges s).card ≤ A.E.card) :
    frac*(G.edges s).card ≤ direct.card + l.mass + (3/4:ℝ)*(A.low Xh Yh).card := by
  have cover := card_cover A.E (direct ∪ A.low Xh Yh) (fun k ↦ G.edges (l.node k)) (by
    intro e he
    by_cases h : Xh e.1 ∨ Yh e.2
    · rcases route e he h with hd|hz
      · exact Or.inl (mem_union_left _ hd)
      · exact Or.inr hz
    · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨he,not_or.mp h⟩)))
  have hN : A.E.card ≤ direct.card + (A.low Xh Yh).card + ∑ k, (G.edges (l.node k)).card :=
    cover.trans (Nat.add_le_add_right (card_union_le ..) _)
  have hR : (A.E.card:ℝ) ≤ direct.card + ((A.low Xh Yh).card:ℝ) + l.mass := by
    dsimp [Arms.mass]; exact_mod_cast hN
  have h0 : 0 ≤ l.mass := by unfold Arms.mass; positivity
  have hd0 : (0:ℝ) ≤ direct.card := by positivity
  have hf := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg (α := ℝ) (G.edges s).card)
  linarith only [hf, seen, hR, h0, hd0]

/-- The representation of the wall is supplied by a node constructor, not by an
assumed incidence estimate. Its input is a literal nonzero ambient equation `P`,
with actual total degree and the already verified strict active-count descent. -/
def Scene.Sink [Fintype σ] (A : Scene F i σ) (G : Strata F) (s : G.Node i)
    (Cl : Finset (F.Pair i)) (deg fmt : ℕ) : Prop :=
  ∀ P : MvPolynomial σ ℝ, P ≠ 0 → P.totalDegree ≤ deg →
    let V := A.W ∩ {v | eval v P = 0}
    (RealRank.active V).card < (RealRank.active A.W).card →
      ∃ wall : G.Node i, G.rank wall < G.rank s ∧ G.fmt wall ≤ fmt ∧
        ∀ e ∈ Cl, A.w e ∈ V → e ∈ G.edges wall

/-- Core conversion to the original dependent polar family. The cut parameters may
come from a common menu also used at other types of nodes. -/
def Packet.into {B : Bounds} {ε η₀ η : ℝ} {E : Finset (F.Pair i)} {z : ℕ} {p : F.Pair i → Point z}
    (c : Packet F E p ε η₀ B) (Q : Limits) (hr : B.ratio ≤ Q.M) (hfan : B.fan ≤ Q.strictMax)
    (l : Arms G s Q.nextFmt) (hn : l.n+1 ≤ Q.wallMax) (wall : G.Node i)
    (hwl : G.rank wall < G.rank s) (hwf : G.fmt wall ≤ Q.nextFmt)
    (hw : zeroMask E p c.g ⊆ G.edges wall) (direct : Finset (F.Pair i))
    (bill : (direct.card:ℝ) ≤ Q.A*price a b (F.R i) ε)
    (retained : Q.frac*(G.edges s).card ≤ direct.card + l.mass + (3/4:ℝ)*E.card)
    (budget : η₀ ≤ Q.frac*η) : PolarForest32.Cut G ε η Q s where
  ns := c.ns
  strict j := growLeaf (c.strict j) hr
  ns_le := c.bound.trans hfan
  nw := l.n+1
  wall := (l.cons wall hwl hwf).node
  nw_le := hn
  lower := (l.cons wall hwl hwf).lt
  format_le := (l.cons wall hwl hwf).bound
  direct := direct
  direct_bill := bill
  cover := by
    change Q.frac*(G.edges s).card ≤ direct.card + (∑ j, ((c.strict j).E.card:ℝ)) + (l.cons wall hwl hwf).mass
    rw [Arms.mass_cons]
    have hz : ((zeroMask E p c.g).card:ℝ) ≤ (G.edges wall).card := by exact_mod_cast card_le_card hw
    linarith only [retained,c.cover,hz]
  packing := c.pack.trans (mul_le_mul_of_nonneg_right budget (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Direct finite-fiber version of the single witness-space cut. `hdx` and `hdy` are
required on the actually used low incidence lifts in the active projection, not on
labels in future wall nodes. In `sink`, the polynomial is evaluated on ambient witnesses. -/
theorem Scene.positive [Fintype σ] (A : Scene F i σ) (Xh : F.Left i → Prop) (Yh : F.Right i → Prop)
    (J : Finset σ) (hJ : J ∈ RealRank.active A.W) {jx jy Dx Dy : ℕ} {B : Bounds} {ε η₀ η : ℝ}
    (cut : Available a b J.card jx jy Dx Dy ε η₀ B) (hR : B.Rmin ≤ F.R i)
    (hdx : ∀ u ∈ (A.low Xh Yh).image Prod.fst, Trace.WallDep
      (((A.low Xh Yh).filter fun e ↦ e.1=u).image (Gate.π J ∘ A.w)) jx Dx)
    (hdy : ∀ v ∈ (A.low Xh Yh).image Prod.snd, Trace.WallDep
      (((A.low Xh Yh).filter fun e ↦ e.2=v).image (Gate.π J ∘ A.w)) jy Dy)
    (Q : Limits) (ratio : B.ratio ≤ Q.M) (fan : B.fan ≤ Q.strictMax) (l : Arms G s Q.nextFmt)
    (count : l.n+1 ≤ Q.wallMax) (direct : Finset (F.Pair i)) (bill : (direct.card:ℝ) ≤ Q.A*price a b (F.R i) ε)
    (retain : Q.frac*(G.edges s).card ≤ direct.card + l.mass + (3/4:ℝ)*(A.low Xh Yh).card)
    (budget : η₀ ≤ Q.frac*η) (sink : A.Sink G s (A.low Xh Yh) B.degree Q.nextFmt) :
    Nonempty (PolarForest32.Cut G ε η Q s) := by
  let E := A.low Xh Yh
  have he : E ⊆ A.E := filter_subset ..
  obtain ⟨c⟩ := cut F i hR E (Gate.π J ∘ A.w) (he.trans A.eligible) hdx hdy
  let P := Gate.ambient J c.g
  have hlt := Gate.progress hJ c.nz
  rw [Gate.child_eq_ambient] at hlt
  obtain ⟨v,hv,hd,cover⟩ := sink P (Gate.ambient_ne_zero.mpr c.nz) ((Gate.ambient_degree_le ..).trans c.deg) hlt
  exact ⟨c.into Q ratio fan l count v hv hd (fun e hh ↦ by
    obtain ⟨hE,hz⟩ := mem_filter.mp hh
    exact cover e hE ⟨(A.valid e (he hE)).1, (Gate.eval_ambient ..).trans hz⟩) direct bill retain budget⟩

/-- Derive both finite-fiber inputs from actual ambient low-trace relations. The gate
is arbitrary and may have been chosen only after the input support was known. -/
theorem Scene.low_wallDeps (A : Scene F i σ) (Xh : F.Left i → Prop) (Yh : F.Right i → Prop)
    (J : Finset σ) {jx jy Dx Dy : ℕ}
    (hx : ∀ u ∈ A.E.image Prod.fst, ¬Xh u → BareRankGlue.WallDep (A.Sx u) jx Dx)
    (hy : ∀ v ∈ A.E.image Prod.snd, ¬Yh v → BareRankGlue.WallDep (A.Sy v) jy Dy) :
    (∀ u ∈ (A.low Xh Yh).image Prod.fst, Trace.WallDep
      (((A.low Xh Yh).filter fun e ↦ e.1=u).image (Gate.π J ∘ A.w)) jx Dx) ∧
    (∀ v ∈ (A.low Xh Yh).image Prod.snd, Trace.WallDep
      (((A.low Xh Yh).filter fun e ↦ e.2=v).image (Gate.π J ∘ A.w)) jy Dy) := by
  have hpx (e : F.Pair i) (he : e ∈ A.low Xh Yh) : Gate.π J (A.w e) ∈ RealRank.project (Gate.slots J) (A.Sx e.1) :=
    ⟨A.w e,(A.valid e (mem_filter.mp he).1).2.1,rfl⟩
  have hpy (e : F.Pair i) (he : e ∈ A.low Xh Yh) : Gate.π J (A.w e) ∈ RealRank.project (Gate.slots J) (A.Sy e.2) :=
    ⟨A.w e,(A.valid e (mem_filter.mp he).1).2.2,rfl⟩
  constructor
  · rintro _ hu; obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    obtain ⟨he',hl,_⟩ := mem_filter.mp he
    exact wallDep_of_subset_project (Gate.slots J) (hx e.1 (mem_image_of_mem _ he') hl)
      (endpoint_subset_project (S := A.Sx) (Gate.slots J) hpx e.1)
  · rintro _ hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    obtain ⟨he',_,hl⟩ := mem_filter.mp he
    exact wallDep_of_subset_project (Gate.slots J) (hy e.2 (mem_image_of_mem _ he') hl)
      (endpoint_subset_project (S := A.Sy) (Gate.slots J) hpy e.2)

end
end Erdos1083.WitnessCut14.Forest
