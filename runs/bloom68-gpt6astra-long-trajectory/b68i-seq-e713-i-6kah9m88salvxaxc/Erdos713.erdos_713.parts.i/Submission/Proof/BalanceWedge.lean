import Submission.Proof.BalanceGeometry
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Actual unordered pairs, ALL common-root wedges, and their two physical
incidences. The ambient vertex type is never changed. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

abbrev WedgeKey (V : Type u) := Sym2 V × V

/-- Proper unordered endpoints and an actual common root. No square-support
condition is imposed on the root. -/
def IsWedge (G : SimpleGraph V) (r : WedgeKey V) : Prop :=
  ¬r.1.IsDiag ∧ ∀ x ∈ r.1, G.Adj x r.2

def wedges (G : SimpleGraph V) : Finset (WedgeKey V) := univ.filter (IsWedge G)

def roots (G : SimpleGraph V) (p : Sym2 V) : Finset V :=
  univ.filter (fun v => IsWedge G (p,v))

/-- Zero on diagonal pairs; on every proper pair this is its CURRENT codegree. -/
def pairCodegree (G : SimpleGraph V) (p : Sym2 V) : ℕ := (roots G p).card

def wedgeEdges (r : WedgeKey V) : Finset (Sym2 V) :=
  r.1.toFinset.image (fun x => s(x,r.2))

@[simp] theorem isWedge_mk (G : SimpleGraph V) (x z v : V) :
    IsWedge G (s(x,z),v) ↔ x ≠ z ∧ G.Adj x v ∧ G.Adj z v := by
  simp [IsWedge, Sym2.mk_isDiag_iff]

@[simp] theorem mem_wedges (G : SimpleGraph V) (r : WedgeKey V) :
    r ∈ wedges G ↔ IsWedge G r := by simp [wedges]

@[simp] theorem mem_roots (G : SimpleGraph V) (p : Sym2 V) (v : V) :
    v ∈ roots G p ↔ IsWedge G (p,v) := by simp [roots]

/-- This equivalence explicitly includes every actual common root, even one
not used by any positive-weight square. -/
theorem all_common_roots (G : SimpleGraph V) {x z : V} (h : x ≠ z) :
    roots G s(x,z) = univ.filter (fun v => G.Adj x v ∧ G.Adj z v) := by
  ext v
  simp [h]

@[simp] theorem wedgeEdges_mk (x z v : V) :
    wedgeEdges (s(x,z),v) = {s(x,v),s(z,v)} := by
  simp [wedgeEdges, Sym2.toFinset_mk_eq]

theorem wedgeEdges_card {G : SimpleGraph V} {r : WedgeKey V} (hr : IsWedge G r) :
    (wedgeEdges r).card = 2 := by
  rcases r with ⟨p,v⟩
  induction p using Sym2.inductionOn with
  | _ x z =>
    have h := (isWedge_mk G x z v).mp hr
    rw [wedgeEdges_mk]
    have hn : s(x,v) ≠ s(z,v) := by
      intro he
      rcases Sym2.eq_iff.mp he with h1 | h1
      · exact h.1 h1.1
      · exact h.1 (h1.1.trans h1.2)
    exact card_pair hn

/-- Every funded incidence is a physical edge of the host. -/
theorem wedge_incidence_physical {G : SimpleGraph V} {r : WedgeKey V}
    (hr : IsWedge G r) {e : Sym2 V} (he : e ∈ wedgeEdges r) : e ∈ G.edgeFinset := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact mem_edgeFinset.mpr (hr.2 x (Sym2.mem_toFinset.mp hx))

theorem IsWedge.mono {J G : SimpleGraph V} (hJG : J ≤ G) {r : WedgeKey V}
    (h : IsWedge J r) : IsWedge G r := ⟨h.1, fun x hx => hJG (h.2 x hx)⟩

theorem wedges_mono {J G : SimpleGraph V} (hJG : J ≤ G) : wedges J ⊆ wedges G :=
  fun _ h => mem_wedges _ _ |>.mpr ((mem_wedges _ _ |>.mp h).mono hJG)

theorem roots_mono {J G : SimpleGraph V} (hJG : J ≤ G) (p : Sym2 V) : roots J p ⊆ roots G p :=
  fun _ h => mem_roots _ _ _ |>.mpr ((mem_roots _ _ _ |>.mp h).mono hJG)

theorem pairCodegree_mono {J G : SimpleGraph V} (hJG : J ≤ G) (p : Sym2 V) :
    pairCodegree J p ≤ pairCodegree G p := card_le_card (roots_mono hJG p)

theorem IsSquare.mono {J G : SimpleGraph V} (hJG : J ≤ G) {r s : Rung V}
    (h : IsSquare J r s) : IsSquare G r s := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,e1,e2,e3,e4⟩
  exact ⟨h1,h2,h3,h4,h5,h6,hJG e1,hJG e2,hJG e3,hJG e4⟩

theorem squares_mono {J G : SimpleGraph V} (hJG : J ≤ G) : squares J ⊆ squares G := by
  intro q hq
  obtain ⟨r,s,hs,rfl⟩ := mem_squares_iff.mp hq
  exact mem_squares_iff.mpr ⟨r,s,hs.mono hJG,rfl⟩

/-- Physical incidence of a surviving square is independent of which spanning
host is used to recognize it. -/
theorem incident_host_iff {J G : SimpleGraph V} (hJG : J ≤ G)
    {q : SquareKey V} (hq : q ∈ squares J) (e : Sym2 V) : Incident J q e ↔ Incident G q e := by
  obtain ⟨r,s,hs,rfl⟩ := mem_squares_iff.mp hq
  rw [incident_key_iff hs, incident_key_iff (hs.mono hJG)]

theorem squareEdges_host {J G : SimpleGraph V} (hJG : J ≤ G)
    {q : SquareKey V} (hq : q ∈ squares J) : squareEdges J q = squareEdges G q := by
  ext e
  simpa only [mem_squareEdges] using incident_host_iff hJG hq e

theorem diagonal_card {G : SimpleGraph V} {q : SquareKey V} (hq : q ∈ squares G) :
    q.toFinset.card = 2 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hs,rfl⟩ := mem_squares_iff.mp hq
  rcases hs with ⟨h1,h2,h3,h4,h5,h6,_⟩
  simp [squareKey, Sym2.toFinset_mk_eq, h1, h2]

theorem diagonal_proper {G : SimpleGraph V} {q : SquareKey V} (hq : q ∈ squares G)
    {p : Sym2 V} (hp : p ∈ q) : ¬p.IsDiag := by
  obtain ⟨r,s,hs,rfl⟩ := mem_squares_iff.mp hq
  simp only [squareKey, Sym2.mem_iff] at hp
  rcases hp with rfl | rfl
  · simpa only [Sym2.mk_isDiag_iff] using hs.2.2.1
  · simpa only [Sym2.mk_isDiag_iff] using hs.2.2.2.1

namespace SquareWeight
variable {G : SimpleGraph V} (w : SquareWeight G)

/-- A square is counted once at each of its two unordered diagonal pairs. -/
def demand (p : Sym2 V) : ℝ := ∑ q ∈ squares G, if p ∈ q then w.weight q else 0

theorem demand_nonneg (p : Sym2 V) : 0 ≤ w.demand p := by
  apply sum_nonneg
  intro q _
  split_ifs <;> first | exact w.nonneg q | exact le_rfl

end SquareWeight

def funding (G : SimpleGraph V) (mu : WedgeKey V → ℝ) (p : Sym2 V) : ℝ :=
  ∑ v ∈ roots G p, mu (p,v)

def fundLoad (G : SimpleGraph V) (mu : WedgeKey V → ℝ) (e : Sym2 V) : ℝ :=
  ∑ r ∈ wedges G, if e ∈ wedgeEdges r then mu r else 0

def activity {G : SimpleGraph V} (w : SquareWeight G) (mu : WedgeKey V → ℝ) (e : Sym2 V) : ℝ :=
  w.edgeLoad e + fundLoad G mu e

theorem funding_eq_wedges (G : SimpleGraph V) (mu : WedgeKey V → ℝ) (p : Sym2 V) :
    funding G mu p = ∑ r ∈ wedges G, if r.1 = p then mu r else 0 := by
  simp only [funding, roots, wedges, sum_filter, Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [show (∑ p', if IsWedge G (p',v) then (if p' = p then mu (p',v) else 0) else 0) =
      ∑ p', if p' = p then (if IsWedge G (p',v) then mu (p',v) else 0) else 0 by
    apply sum_congr rfl; intro p' _; split_ifs <;> rfl]
  simp

theorem funding_nonneg {G : SimpleGraph V} {mu : WedgeKey V → ℝ}
    (h : ∀ r, 0 ≤ mu r) (p : Sym2 V) : 0 ≤ funding G mu p := sum_nonneg (fun v _ => h (p,v))

theorem fundLoad_nonneg {G : SimpleGraph V} {mu : WedgeKey V → ℝ}
    (h : ∀ r, 0 ≤ mu r) (e : Sym2 V) : 0 ≤ fundLoad G mu e := by
  apply sum_nonneg
  intro r _
  split_ifs <;> first | exact h r | exact le_rfl

/-- Exactly the root-funded dual constraints, with zero extensions off the
actual coordinate sets. The square and wedge uses share ONE physical budget. -/
structure FundedPack (G : SimpleGraph V) (b M : ℝ) where
  pack : SquareWeight G
  mu : WedgeKey V → ℝ
  mu_nonneg : ∀ r, 0 ≤ mu r
  square_off : ∀ q, q ∉ squares G → pack.weight q = 0
  wedge_off : ∀ r, r ∉ wedges G → mu r = 0
  square_cap : ∀ q ∈ squares G, pack.weight q ≤ b
  wedge_cap : ∀ r ∈ wedges G, mu r ≤ 1 / M
  budget : ∀ e ∈ G.edgeFinset, activity pack mu e ≤ 1
  funded : ∀ p, pack.demand p ≤ funding G mu p

def FundedPack.Tight {G : SimpleGraph V} {b M : ℝ} (F : FundedPack G b M) : Prop :=
  ∀ p, funding G F.mu p = F.pack.demand p

end
end Balance713
