import Submission.Proof.RetuneSource
import Submission.Proof.RetunePrune
import Submission.Proof.RetuneCut
import Submission.Proof.PreclusterStar

/-! The actual finite retuning construction. The incoming pack and original
activity are parameters, not replaced by a product/core/fund existence premise. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Retune713
open Finset SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def scale (n : ℕ) : ℝ := (n:ℝ)*Real.sqrt (n:ℝ)
def theta (D σ₀ : ℝ) : ℝ := σ₀/(32*D)
def vertexFloor (σ₀ : ℝ) : ℝ := σ₀/32
def sigma (σ₀ : ℝ) : ℝ := σ₀/8

/-- Fixed balanced input data. Its actual funds are `v.balanced=q_v/2`.
The R114 adapter below supplies these data with its original activity; this
predicate is NOT asserted for every fixed-M host. -/
structure Input (J : SimpleGraph V) (v : Balance713.SquareWeight J)
    (D σ₀ k : ℝ) (original : Sym2 V → ℝ) : Prop where
  free : F160.graph.Free J
  degree : ∀ x, (J.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V)
  density : σ₀*scale (Fintype.card V) ≤ v.mass
  cap : ∀ q, v.weight q ≤ k/Real.sqrt (Fintype.card V)
  off : ∀ q, q ∉ Balance713.squares J → v.weight q = 0
  load_cap : ∀ e, v.edgeLoad e ≤ 1/2
  activity : ∀ e, 2*v.edgeLoad e ≤ original e
  original_cap : ∀ e, original e ≤ 1
  beta : v.beta ≤ 1/2240

/-- The original carrier scale equals the mask-cleanup convention. -/
theorem scale_rpow (n : ℕ) : (n:ℝ)^(3/2:ℝ) = scale n := by
  by_cases hn : n = 0
  · subst n; norm_num [scale]
  · have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hp,Real.rpow_one,← Real.sqrt_eq_rpow]
    rfl

/-- Chosen from F160's OWN star theorem before any host, with only numerical
entrance guards in the actual finite construction below. -/
def starCutoff (K : ℕ) (D ε : ℝ) : ℕ :=
  if h : 0 < D ∧ 0 < ε then
    Classical.choose (StarRetune134.paid_precluster_star_cleanup.{u} K D ε h.1 h.2)
  else 0

theorem starCutoff_spec (K : ℕ) (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε)
    (J B : SimpleGraph V) (hn : starCutoff.{u} K D ε ≤ Fintype.card V)
    (hK : B.maxDegree ≤ K)
    (hd : (J.maxDegree:ℝ) ≤ D*Real.sqrt (Fintype.card V)) (hf : F160.graph.Free J) :
    ∃ C : Finset (Sym2 V), C ⊆ J.edgeFinset ∧
      (C.card:ℝ) ≤ ε*scale (Fintype.card V) ∧
      StarRetune134.BallCap (J.deleteEdges C) B := by
  have hs := Classical.choose_spec (StarRetune134.paid_precluster_star_cleanup.{u} K D ε hD hε)
  have hn' : Classical.choose (StarRetune134.paid_precluster_star_cleanup.{u} K D ε hD hε) ≤
      Fintype.card V := by simpa only [starCutoff,dif_pos (show 0 < D ∧ 0 < ε from ⟨hD,hε⟩)] using hn
  obtain ⟨C,hsub,hcost,hle,hball,hlocal⟩ := hs V J B hn' hK hd hf
  exact ⟨C,hsub,by simpa only [scale_rpow] using hcost,hball⟩

/-- Freeze ONCE in the incoming J and keep all B-avoiding coordinates. -/
def kept {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) : Gibbs713.SquareWeight J :=
  (toGibbs v).restrict (Gibbs713.allowedSquares J (frozen J u).edgeFinset)

def JB {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) : SimpleGraph V :=
  (kept v u).supportGraph

def vB {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) : Gibbs713.SquareWeight (JB v u) :=
  (kept v u).onSupport

/-- The sole physical cut, BEFORE Gibbs. -/
def v1 {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) (C : Finset (Sym2 V)) :
    Gibbs713.SquareWeight (JB v u) := PhysicalCut.pack (vB v u) C

def J0 {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) (C : Finset (Sym2 V)) : SimpleGraph V :=
  (v1 v u C).supportGraph

def oldPack {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) (C : Finset (Sym2 V)) :
    Gibbs713.SquareWeight (J0 v u C) := (v1 v u C).onSupport

@[simp] theorem vB_mass {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) :
    (vB v u).mass = (kept v u).mass := Gibbs713.SquareWeight.onSupport_mass _

@[simp] theorem oldPack_mass {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) (C : Finset (Sym2 V)) :
    (oldPack v u C).mass = (v1 v u C).mass := Gibbs713.SquareWeight.onSupport_mass _

/-- This support operation loses ZERO packing mass, with no physical-edge bill. -/
theorem kept_mass_split {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) :
    (kept v u).mass + (toSector v).sectorMass (frozen J u) = v.mass := by
  rw [kept,Gibbs713.SquareWeight.restrict_mass _ _ (Gibbs713.allowedSquares_subset _ _)]
  unfold Gibbs713.allowedSquares Sector713.SquareWeight.sectorMass Balance713.SquareWeight.mass
  rw [sum_filter]
  change (∑ q ∈ Gibbs713.squares J, if Gibbs713.Avoids (frozen J u).edgeFinset q then v.weight q else 0) +
    (∑ q ∈ Gibbs713.squares J, if ∃ p ∈ q, p ∈ (frozen J u).edgeFinset then v.weight q else 0) =
    ∑ q ∈ Gibbs713.squares J, v.weight q
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  change (if Gibbs713.Avoids (frozen J u).edgeFinset q then v.weight q else 0) +
    (if ∃ p ∈ q, p ∈ (frozen J u).edgeFinset then v.weight q else 0) = v.weight q
  by_cases h : Gibbs713.Avoids (frozen J u).edgeFinset q
  · have hn : ¬∃ p ∈ q, p ∈ (frozen J u).edgeFinset := by simpa [Gibbs713.Avoids] using h
    rw [if_pos h,if_neg hn,add_zero]
  · have hn : ∃ p ∈ q, p ∈ (frozen J u).edgeFinset := by simpa [Gibbs713.Avoids] using h
    rw [if_neg h,if_pos hn,zero_add]

theorem vB_budget {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) (e : Sym2 V) :
    (vB v u).edgeLoad e ≤ v.edgeLoad e := by
  rw [vB,Gibbs713.SquareWeight.onSupport_edgeLoad]
  exact (toGibbs v).edgeLoad_mono (fun q => (toGibbs v).restrict_le _ q) e

theorem oldPack_budget {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ)
    (C : Finset (Sym2 V)) (e : Sym2 V) : (oldPack v u C).edgeLoad e ≤ v.edgeLoad e := by
  rw [oldPack,Gibbs713.SquareWeight.onSupport_edgeLoad]
  exact ((vB v u).edgeLoad_mono (PhysicalCut.weight_le (vB v u) C) e).trans (vB_budget v u e)

theorem oldPack_weight_le {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ)
    (C : Finset (Sym2 V)) (q : Gibbs713.SquareKey V) : (oldPack v u C).weight q ≤ v.weight q :=
  (PhysicalCut.weight_le (vB v u) C q).trans ((toGibbs v).restrict_le _ q)

theorem J0_le_cut {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) (C : Finset (Sym2 V)) :
    J0 v u C ≤ (JB v u).deleteEdges C := PhysicalCut.support_le (vB v u) C

theorem J0_le {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) (C : Finset (Sym2 V)) :
    J0 v u C ≤ J := (v1 v u C).supportGraph_le.trans (kept v u).supportGraph_le

theorem oldPack_pos {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) (C : Finset (Sym2 V))
    (e : Sym2 V) (he : e ∈ (J0 v u C).edgeFinset) : 0 < (oldPack v u C).edgeLoad e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [oldPack,Gibbs713.SquareWeight.onSupport_edgeLoad,Gibbs713.SquareWeight.edgeLoad_pair]
    exact SimpleGraph.mem_edgeFinset.mp he

theorem oldPack_off {J : SimpleGraph V} (v : Balance713.SquareWeight J) (u : ℝ) (C : Finset (Sym2 V))
    (q : Gibbs713.SquareKey V) (hq : q ∈ Gibbs713.squares (J0 v u C))
    (hn : q ∉ Gibbs713.allowedSquares (J0 v u C) (frozen J u).edgeFinset) :
    (oldPack v u C).weight q = 0 := by
  have ha : ¬Gibbs713.Avoids (frozen J u).edgeFinset q := by
    intro h; exact hn (Gibbs713.mem_allowedSquares _ _ _ |>.mpr ⟨hq,h⟩)
  have hn' : q ∉ Gibbs713.allowedSquares J (frozen J u).edgeFinset := by simp [ha]
  simp [oldPack,v1,PhysicalCut.pack,vB,kept,Gibbs713.SquareWeight.onSupport_weight,
    Gibbs713.SquareWeight.restrict,hn']

/-- All construction witnesses, including the single actual cut, computed
positive old budgets, intermediate Gibbs multipliers, and fired pruning triggers. -/
structure Normalization (J : SimpleGraph V) (v : Balance713.SquareWeight J)
    (D σ₀ k u : ℝ) where
  cut : Finset (Sym2 V)
  cut_subset : cut ⊆ (JB v u).edgeFinset
  cut_cost : (cut.card:ℝ) ≤ (σ₀/8)*scale (Fintype.card V)
  star_clean : StarRetune134.BallCap ((JB v u).deleteEdges cut) (frozen J u)
  product : Gibbs713.ActualProduct (J0 v u cut)
    (Gibbs713.allowedSquares (J0 v u cut) (frozen J u).edgeFinset)
    (k/Real.sqrt (Fintype.card V)) (oldPack v u cut)
  residual : Gibbs713.NormalizedResidual (J0 v u cut) (frozen J u).edgeFinset
    (k/Real.sqrt (Fintype.card V)) (oldPack v u cut) (theta D σ₀)
    (vertexFloor σ₀*Real.sqrt (Fintype.card V))
  trace : ClosedTrace product residual
  same_factors : residual.factor = product.factor
  frozen_degree : ∀ x, (frozen J u).degree x ≤ K D u
  frozen_payment : (toSector v).sectorDemand (frozen J u) ≤ v.mass/4
  kept_mass : 3*v.mass/4 ≤ (vB v u).mass
  cut_debit : (vB v u).mass - (oldPack v u cut).mass ≤ ∑ e ∈ cut, (vB v u).edgeLoad e
  old_debit : (∑ e ∈ cut, (vB v u).edgeLoad e) ≤ (∑ e ∈ cut, v.edgeLoad e)
  cut_mass_bill : (vB v u).mass - (oldPack v u cut).mass ≤ (cut.card:ℝ)/2
  old_mass : 11*σ₀*scale (Fintype.card V)/16 ≤ (oldPack v u cut).mass
  edge_bill : theta D σ₀ * (J0 v u cut).edgeFinset.card ≤ σ₀*scale (Fintype.card V)/64
  vertex_bill : (vertexFloor σ₀*Real.sqrt (Fintype.card V))*(Fintype.card V)/2 ≤ σ₀*scale (Fintype.card V)/64
  strong_mass : 9*σ₀*scale (Fintype.card V)/64 ≤ residual.pack.mass
  mass : sigma σ₀*scale (Fintype.card V) ≤ residual.pack.mass

/-- ACTUAL input → old B-sector payment → zero-mass support → own physical
star cleanup → zero-mass support → actual Gibbs → actual closed pruning.
The only additional premises are numerical order guards. -/
theorem exists_normalization (J : SimpleGraph V) (v : Balance713.SquareWeight J)
    {D σ₀ k u : ℝ} {original : Sym2 V → ℝ} (I : Input J v D σ₀ k original)
    (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k) (hu : 0 < u)
    (hguard : (K D u+1:ℕ)/u ≤ Real.sqrt (Fintype.card V))
    (hpay : 174*((K D u).choose 71:ℝ) ≤ σ₀*Real.sqrt (Fintype.card V))
    (hstar : starCutoff.{u} (K D u) D (σ₀/8) ≤ Fintype.card V) :
    Nonempty (Normalization J v D σ₀ k u) := by
  have hs : 0 < Real.sqrt (Fintype.card V) :=
    lt_of_lt_of_le (by positivity : 0 < (K D u+1:ℕ)/u) hguard
  have hb : 0 < k/Real.sqrt (Fintype.card V) := div_pos hk hs
  have hB := frozen_degree J I.free hD hu I.degree hguard
  have hsector := sector_payment_7288 J I.free v (frozen J u) (K D u) hB
    v.beta_nonneg (q_le_beta_load v) I.load_cap
  have hpay' := mul_le_mul_of_nonneg_left hpay (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  have hsmall : (toSector v).sectorDemand (frozen J u) ≤ v.mass/4 := by
    have hm := mul_le_mul_of_nonneg_right I.beta v.mass_nonneg
    have hd := I.density
    dsimp [scale] at hd
    nlinarith
  have hkept : 3*v.mass/4 ≤ (vB v u).mass := by
    rw [vB_mass]
    have h := (toSector v).sectorMass_le_demand (frozen J u)
    linarith [kept_mass_split v u]
  have hJB : JB v u ≤ J := (kept v u).supportGraph_le
  have hfreeB : F160.graph.Free (JB v u) := by
    rintro ⟨f⟩
    exact I.free ⟨(SimpleGraph.Copy.ofLE (JB v u) J hJB).comp f⟩
  have hdegB : ((JB v u).maxDegree:ℝ) ≤ D*Real.sqrt (Fintype.card V) := by
    haveI : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp (Real.sqrt_pos.mp hs))
    obtain ⟨x,hx⟩ := (JB v u).exists_maximal_degree_vertex
    rw [hx]
    exact (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le hJB)).trans (I.degree x)
  obtain ⟨C,hC,hcost,hclean⟩ := starCutoff_spec (K D u) D (σ₀/8) hD (by positivity)
    (JB v u) (frozen J u) hstar
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ hB) hdegB hfreeB
  have hdebit : (vB v u).mass - (oldPack v u C).mass ≤ ∑ e ∈ C, (vB v u).edgeLoad e := by
    rw [oldPack_mass]
    exact PhysicalCut.mass_bill (vB v u) C
  have holddebit : (∑ e ∈ C, (vB v u).edgeLoad e) ≤ ∑ e ∈ C, v.edgeLoad e :=
    sum_le_sum (fun e _ => vB_budget v u e)
  have hhalf : (∑ e ∈ C, v.edgeLoad e) ≤ (C.card:ℝ)/2 := by
    calc
      _ ≤ ∑ _e ∈ C, (1/2:ℝ) := sum_le_sum (fun e _ => I.load_cap e)
      _ = _ := by simp [div_eq_mul_inv]
  have hbill : (vB v u).mass - (oldPack v u C).mass ≤ (C.card:ℝ)/2 :=
    hdebit.trans (holddebit.trans hhalf)
  have holdmass : 11*σ₀*scale (Fintype.card V)/16 ≤ (oldPack v u C).mass := by
    linarith [I.density]
  have hcap : ∀ q ∈ Gibbs713.allowedSquares (J0 v u C) (frozen J u).edgeFinset,
      (oldPack v u C).weight q ≤ k/Real.sqrt (Fintype.card V) :=
    fun q _ => (oldPack_weight_le v u C q).trans (I.cap q)
  obtain ⟨p⟩ := Gibbs713.exists_frozen_bounded_product
    (J0 v u C) (frozen J u).edgeFinset (oldPack v u C) hb hcap (oldPack_off v u C) (oldPack_pos v u C)
  obtain ⟨R,hf,⟨trace⟩⟩ := exists_residual_with_trace p
    (theta D σ₀) (vertexFloor σ₀*Real.sqrt (Fintype.card V))
    (by dsimp [theta]; positivity) (by dsimp [vertexFloor]; positivity)
  have he := Gibbs713.physical_edges_le_of_degree (J0 v u C)
    (D*Real.sqrt (Fintype.card V)) (fun x =>
      (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le (J0_le v u C))).trans (I.degree x))
  have hebill : theta D σ₀*(J0 v u C).edgeFinset.card ≤ σ₀*scale (Fintype.card V)/64 := by
    calc
      _ ≤ theta D σ₀*((Fintype.card V:ℝ)*(D*Real.sqrt (Fintype.card V))/2) :=
        mul_le_mul_of_nonneg_left he (by dsimp [theta]; positivity)
      _ = _ := by dsimp [theta,scale]; field_simp; ring
  have hvbill : (vertexFloor σ₀*Real.sqrt (Fintype.card V))*(Fintype.card V)/2 ≤
      σ₀*scale (Fintype.card V)/64 := by dsimp [vertexFloor,scale]; ring_nf; rfl
  have hstrong : 9*σ₀*scale (Fintype.card V)/64 ≤ R.pack.mass := by
    linarith [R.mass_paid]
  refine ⟨⟨C,hC,hcost,hclean,p,R,trace,hf,hB,hsmall,hkept,hdebit,holddebit,hbill,
    holdmass,hebill,hvbill,hstrong,?_⟩⟩
  dsimp [sigma]
  have hscale : 0 ≤ σ₀*scale (Fintype.card V) := by dsimp [scale]; positivity
  linarith

namespace Normalization
variable {J : SimpleGraph V} {v : Balance713.SquareWeight J} {D σ₀ k u : ℝ}
    (O : Normalization J v D σ₀ k u)

abbrev host : SimpleGraph V := O.residual.host
abbrev pack : Balance713.SquareWeight O.host := toBalance O.residual.pack

theorem host_le : O.host ≤ J := O.residual.host_le.trans (J0_le v u O.cut)

theorem ball_cap : StarRetune134.BallCap O.host (frozen J u) :=
  StarRetune134.ball_cap_mono (O.residual.host_le.trans (J0_le_cut v u O.cut)) O.star_clean

theorem local_degree : StarRetune134.LocalDegreeCap O.host (frozen J u) :=
  StarRetune134.local_degree_of_ball_cap _ _ O.ball_cap

theorem free (hf : F160.graph.Free J) : F160.graph.Free O.host := by
  rintro ⟨f⟩
  exact hf ⟨(SimpleGraph.Copy.ofLE O.host J O.host_le).comp f⟩

theorem budget (e : Sym2 V) : O.pack.edgeLoad e ≤ v.edgeLoad e :=
  (O.residual.budget e).trans (oldPack_budget v u O.cut e)

theorem original_activity {a : Sym2 V → ℝ} (ha : ∀ e, 2*v.edgeLoad e ≤ a e) (e : Sym2 V) :
    Balance713.activity O.pack O.pack.balanced e ≤ a e := by
  rw [O.pack.balanced_activity]
  linarith [O.budget e,ha e]

theorem degree {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a) (x : V) :
    (O.host.degree x:ℝ) ≤ D*Real.sqrt (Fintype.card V) :=
  (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le O.host_le)).trans (I.degree x)

/-- All actual roots, including newly created Gibbs coordinates; no +k/√n. -/
theorem q_bound (hk : 0 < k) (hn : 0 < Fintype.card V) (hu : 0 < u) (p : Sym2 V) (y : V) :
    O.pack.q p y ≤ k*u := by
  have hs : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hb : 0 ≤ k/Real.sqrt (Fintype.card V) := div_nonneg hk.le hs.le
  induction p using Sym2.inductionOn with
  | _ x z =>
    rw [← O.pack.rootMass_last_q x y z]
    by_cases hxz : x = z
    · subst z
      rw [Balance713.SquareWeight.rootMass_last]
      simp [Balance713.SquareWeight.kernel,Balance713.IsSquare,mul_nonneg hk.le hu.le]
    by_cases hB : s(x,z) ∈ (frozen J u).edgeFinset
    · change O.residual.pack.rootMass (x,y) 1 z ≤ k*u
      rw [O.residual.pack.rootMass_last_zero_of_forbidden _ O.residual.off_family x y z hB]
      exact mul_nonneg hk.le hu.le
    · have hc := off_frozen_codegree_real O.host_le u x z hxz hB
      have hc' : (Gibbs713.codegree O.host x z - 1:ℕ) ≤ (Gibbs713.codegree O.host x z:ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le _ _)
      change O.residual.pack.rootMass (x,y) 1 z ≤ k*u
      calc
        _ ≤ (k/Real.sqrt (Fintype.card V))*(Gibbs713.codegree O.host x z-1:ℕ) :=
          O.residual.pack.rootMass_last_le_codegree hb O.residual.cap x y z
        _ ≤ (k/Real.sqrt (Fintype.card V))*(u*Real.sqrt (Fintype.card V)) :=
          mul_le_mul_of_nonneg_left (hc'.trans hc.le) hb
        _ = _ := by field_simp

theorem beta_bound (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k)
    (hn : 0 < Fintype.card V) (hu : 0 < u) : O.pack.beta ≤ (k*u)/theta D σ₀ := by
  apply O.pack.beta_le_q_div (by dsimp [theta]; positivity) (by positivity)
    O.residual.edge_floor (O.q_bound hk hn hu)

/-- NEW balanced funds for the SAME original M, with just one original activity. -/
def funded {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a)
    (M : ℝ) (hk : 0 < k) (hn : 0 < Fintype.card V) (hu : 0 < u)
    (hfund : k*u/2 ≤ 1/M) : Balance713.FundedPack O.host (k/Real.sqrt (Fintype.card V)) M :=
  O.pack.fundedBalanced _ M
    (fun q hq => O.residual.off_family q (fun h => hq (Gibbs713.allowedSquares_subset _ _ h)))
    O.residual.cap
    (fun p y => (div_le_div_of_nonneg_right (O.q_bound hk hn hu p y) (by norm_num)).trans hfund)
    (fun e _ => by linarith [O.budget e,I.load_cap e])

@[simp] theorem funded_mu {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a)
    (M : ℝ) (hk : 0 < k) (hn : 0 < Fintype.card V) (hu : 0 < u)
    (hf : k*u/2 ≤ 1/M) (p : Sym2 V) (y : V) :
    (O.funded I M hk hn hu hf).mu (p,y) = O.pack.q p y/2 := rfl

end Normalization
end
end Retune713
