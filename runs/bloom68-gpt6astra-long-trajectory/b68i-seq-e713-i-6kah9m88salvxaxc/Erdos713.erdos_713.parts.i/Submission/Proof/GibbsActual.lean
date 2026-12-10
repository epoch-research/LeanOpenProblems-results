import Submission.Proof.GibbsCharge
import Submission.Proof.GibbsGeometry

/-! Unconditional construction on genuine actual square keys. The forbidden
pair family is frozen; neither old positive square support nor an abstract
covering/factorization certificate is substituted for the allowed family. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Gibbs713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Both diagonals avoid this one fixed forbidden-pair set. -/
def Avoids (B : Finset (Sym2 V)) (q : SquareKey V) : Prop := ∀ p ∈ q, p ∉ B

def allowedSquares (G : SimpleGraph V) (B : Finset (Sym2 V)) : Finset (SquareKey V) :=
  (squares G).filter (Avoids B)

@[simp] theorem mem_allowedSquares (G : SimpleGraph V) (B : Finset (Sym2 V)) (q : SquareKey V) :
    q ∈ allowedSquares G B ↔ q ∈ squares G ∧ Avoids B q := by simp [allowedSquares]

theorem allowedSquares_subset (G : SimpleGraph V) (B : Finset (Sym2 V)) :
    allowedSquares G B ⊆ squares G := filter_subset _ _

@[simp] theorem avoids_squareKey (B : Finset (Sym2 V)) (r s : Rung V) :
    Avoids B (squareKey r s) ↔ s(r.1,s.2) ∉ B ∧ s(r.2,s.1) ∉ B := by
  simp [Avoids, squareKey]

theorem sum_supported_subtype {X : Type*} [DecidableEq X] (S A : Finset X) (hA : A ⊆ S)
    (f : X → ℝ) (hf : ∀ q ∈ S, q ∉ A → f q = 0) :
    (∑ q ∈ S, f q) = ∑ q : A, f q := by
  rw [← sum_subtype A (fun _ => Iff.rfl)]
  exact (sum_subset hA hf).symm

namespace SquareWeight
variable {G : SimpleGraph V}

def ofFamily (A : Finset (SquareKey V)) (f : A → ℝ) (hf : ∀ q, 0 ≤ f q) : SquareWeight G where
  weight q := if h : q ∈ A then f ⟨q,h⟩ else 0
  nonneg q := by split_ifs <;> first | exact hf _ | exact le_rfl

@[simp] theorem ofFamily_weight (A : Finset (SquareKey V)) (f : A → ℝ) (hf : ∀ q, 0 ≤ f q) (q : A) :
    (ofFamily (G := G) A f hf).weight q = f q := dif_pos q.property

@[simp] theorem ofFamily_weight_off (A : Finset (SquareKey V)) (f : A → ℝ) (hf : ∀ q, 0 ≤ f q)
    (q : SquareKey V) (hq : q ∉ A) : (ofFamily (G := G) A f hf).weight q = 0 := dif_neg hq

theorem mass_eq_family (w : SquareWeight G) (A : Finset (SquareKey V)) (hA : A ⊆ squares G)
    (h0 : ∀ q ∈ squares G, q ∉ A → w.weight q = 0) :
    w.mass = ∑ q : A, w.weight q := sum_supported_subtype _ _ hA _ h0

theorem edgeLoad_eq_family (w : SquareWeight G) (A : Finset (SquareKey V)) (hA : A ⊆ squares G)
    (h0 : ∀ q ∈ squares G, q ∉ A → w.weight q = 0) (e : Sym2 V) :
    w.edgeLoad e = FiniteDual.load (fun q : A => squareEdges G q) (fun q => w.weight q) e := by
  unfold edgeLoad FiniteDual.load
  simp only [mem_squareEdges]
  apply sum_supported_subtype _ _ hA
  intro q hq hn
  rw [h0 q hq hn]
  simp

theorem ofFamily_mass (A : Finset (SquareKey V)) (hA : A ⊆ squares G)
    (f : A → ℝ) (hf : ∀ q, 0 ≤ f q) : (ofFamily (G := G) A f hf).mass = ∑ q, f q := by
  rw [mass_eq_family _ A hA (fun q _ hn => ofFamily_weight_off A f hf q hn)]
  simp

theorem ofFamily_edgeLoad (A : Finset (SquareKey V)) (hA : A ⊆ squares G)
    (f : A → ℝ) (hf : ∀ q, 0 ≤ f q) (e : Sym2 V) :
    (ofFamily (G := G) A f hf).edgeLoad e = FiniteDual.load (fun q : A => squareEdges G q) f e := by
  rw [edgeLoad_eq_family _ A hA (fun q _ hn => ofFamily_weight_off A f hf q hn)]
  simp

/-- Actual covering is a consequence of positive old physical loads and the
old support condition, not a premise supplied by a new oracle. -/
theorem covering_from_positive_load (w0 : SquareWeight G) (A : Finset (SquareKey V))
    (h0 : ∀ q ∈ squares G, q ∉ A → w0.weight q = 0) (e : Sym2 V) (he : 0 < w0.edgeLoad e) :
    ∃ q ∈ A, Incident G q e ∧ 0 < w0.weight q := by
  obtain ⟨q,hq,hpos⟩ := (sum_pos_iff_of_nonneg (fun q _ => by
    split_ifs <;> first | exact w0.nonneg q | exact le_rfl)).mp he
  have hi : Incident G q e := by by_contra hn; simp [hn] at hpos
  have hp : 0 < w0.weight q := by simpa only [if_pos hi] using hpos
  have ha : q ∈ A := by by_contra hn; rw [h0 q hq hn] at hp; exact lt_irrefl 0 hp
  exact ⟨q,ha,hi,hp⟩

end SquareWeight

/-- The mass of allowed squares avoiding every positive multiplier. -/
def zeroMultiplierMass {G : SimpleGraph V} (A : Finset (SquareKey V))
    (lam : Sym2 V → ℝ) (w : SquareWeight G) : ℝ :=
  ∑ q ∈ A, if ∀ e ∈ squareEdges G q, lam e = 0 then w.weight q else 0

/-- A real actual-square product pack, with all guarantees in the R110 §3.1
construction interface. This structure is an OUTPUT, never an input hypothesis. -/
structure ActualProduct (G : SimpleGraph V) (A : Finset (SquareKey V)) (b : ℝ) (w0 : SquareWeight G) where
  pack : SquareWeight G
  factor : Sym2 V → ℝ
  multiplier : Sym2 V → ℝ
  factor_pos : ∀ e, 0 < factor e
  factor_le_one : ∀ e, factor e ≤ 1
  multiplier_nonneg : ∀ e, 0 ≤ multiplier e
  factor_eq_exp : ∀ e, factor e = Real.exp (-multiplier e)
  product : ∀ q ∈ A, pack.weight q = b * ∏ e ∈ squareEdges G q, factor e
  positive : ∀ q ∈ A, 0 < pack.weight q
  cap : ∀ q, pack.weight q ≤ b
  off_family : ∀ q, q ∉ A → pack.weight q = 0
  budget : ∀ e, pack.edgeLoad e ≤ w0.edgeLoad e
  complementary : ∀ e, multiplier e * (w0.edgeLoad e - pack.edgeLoad e) = 0
  sharp_mass : w0.mass ≤ 4 * pack.mass - 3 * zeroMultiplierMass A multiplier pack
  quarter_mass : w0.mass / 4 ≤ pack.mass

/-- The actual bounded-factor existence theorem. `A` may contain squares of
zero old weight. The physical incidence is computed from the actual square
keys, and its rank four has already been proved, not assumed here. -/
theorem exists_actual_bounded_product (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset (SquareKey V)) (hA : A ⊆ squares G) (w0 : SquareWeight G)
    {b : ℝ} (hb : 0 < b)
    (hcap : ∀ q ∈ A, w0.weight q ≤ b)
    (h0 : ∀ q ∈ squares G, q ∉ A → w0.weight q = 0)
    (hpos : ∀ e ∈ G.edgeFinset, 0 < w0.edgeLoad e) :
    Nonempty (ActualProduct G A b w0) := by
  classical
  let I : A → Finset (Sym2 V) := fun q => squareEdges G q
  let f : A → ℝ := fun q => w0.weight q
  have hload (e : Sym2 V) : w0.edgeLoad e = FiniteDual.load I f e := w0.edgeLoad_eq_family A hA h0 e
  have hmass : w0.mass = ∑ q, f q := w0.mass_eq_family A hA h0
  obtain ⟨t,lam,w,ht,hw,hbounds,hbudget,hsharp,hquarter⟩ :=
    FiniteDual.exists_bounded_product_supported I
      (fun q => (squareEdges_card (hA q.property)).le) hb f
      (fun q => w0.nonneg q) (fun q => hcap q q.property) (fun e he => by
        obtain ⟨q,hq⟩ := he
        rw [← hload]
        exact hpos e (incident_mem_edges (mem_squareEdges G q e |>.mp hq)))
  let v : SquareWeight G := .ofFamily A w (fun q => (hbounds q).1.le)
  have hv (q : A) : v.weight q = w q := SquareWeight.ofFamily_weight _ _ _ q
  have hvm : v.mass = ∑ q, w q := SquareWeight.ofFamily_mass A hA _ _
  have hvl (e : Sym2 V) : v.edgeLoad e = FiniteDual.load I w e := SquareWeight.ofFamily_edgeLoad A hA _ _ e
  have hfree : zeroMultiplierMass A lam v = FiniteDual.freeMass I lam w := by
    unfold zeroMultiplierMass FiniteDual.freeMass
    rw [sum_subtype A (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro q _
    simp only [FiniteDual.activeCount_eq_zero I lam (fun e => (ht e).2.2.1), hv q, I]
  refine ⟨{ pack := v
            factor := t
            multiplier := lam
            factor_pos := fun e => (ht e).1
            factor_le_one := fun e => (ht e).2.1
            multiplier_nonneg := fun e => (ht e).2.2.1
            factor_eq_exp := fun e => (ht e).2.2.2
            product := ?_
            positive := ?_
            cap := ?_
            off_family := ?_
            budget := ?_
            complementary := ?_
            sharp_mass := ?_
            quarter_mass := ?_ }⟩
  · intro q hq
    exact (hv ⟨q,hq⟩).trans (hw ⟨q,hq⟩)
  · intro q hq
    rw [hv ⟨q,hq⟩]
    exact (hbounds ⟨q,hq⟩).1
  · intro q
    by_cases hq : q ∈ A
    · rw [hv ⟨q,hq⟩]
      exact (hbounds ⟨q,hq⟩).2
    · rw [SquareWeight.ofFamily_weight_off A w _ q hq]
      exact hb.le
  · exact fun q hq => SquareWeight.ofFamily_weight_off A w _ q hq
  · intro e
    rw [hvl, hload]
    exact (hbudget e).1
  · intro e
    rw [hvl, hload]
    exact (hbudget e).2
  · rw [hmass, hvm, hfree]
    exact hsharp
  · rw [hmass,hvm]
    exact hquarter

/-- In particular: every square allowed by this SAME frozen pair relation,
not merely every old positive square, receives a strictly positive product weight. -/
theorem exists_frozen_bounded_product (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset (Sym2 V)) (w0 : SquareWeight G) {b : ℝ} (hb : 0 < b)
    (hcap : ∀ q ∈ allowedSquares G B, w0.weight q ≤ b)
    (h0 : ∀ q ∈ squares G, q ∉ allowedSquares G B → w0.weight q = 0)
    (hpos : ∀ e ∈ G.edgeFinset, 0 < w0.edgeLoad e) :
    Nonempty (ActualProduct G (allowedSquares G B) b w0) :=
  exists_actual_bounded_product G _ (allowedSquares_subset G B) w0 hb hcap h0 hpos

namespace ActualProduct
variable {G : SimpleGraph V} {A : Finset (SquareKey V)} {b : ℝ} {w0 : SquareWeight G}

theorem load_budget (p : ActualProduct G A b w0) (r : Rung V) : p.pack.load r ≤ w0.load r := by
  simpa only [SquareWeight.edgeLoad_mk] using p.budget s(r.1,r.2)

theorem original_budget (p : ActualProduct G A b w0) (a : Sym2 V → ℝ)
    (ha : ∀ e, 2 * w0.edgeLoad e ≤ a e) (e : Sym2 V) : 2 * p.pack.edgeLoad e ≤ a e := by
  linarith [p.budget e, ha e]

end ActualProduct
end
end Gibbs713
