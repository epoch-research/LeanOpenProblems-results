import Submission.E101.Extract.RankTreeWindow

/-!
# Disjoint comparable bottom leaves from a good top

`harvest_of_top` starts at the output type of Jensen's top selection. It
constructs the quarter, the tree, local physical witnesses, **both** summed
bills, and a cardinality estimate on the very same finset of leaves. The
only inputs about the physical board are the actual bit certificates, the
tariff domination on `H`, and the speed bounds. Resolution and tolerance
can be fixed in that order before `j`, `l`, or the board size is known.

Here `e=m+2`, `q=2^e`, `k=2^(j+e)`, `L=2^l`, `D=diam G Q`. `Rates.γ=c/8`
is the lower path coefficient, `Rates.C=4/f` the upper squared-diameter
coefficient. In the band `[γ/4,B] * kD/L` we retain at least
`γ/(4B) * (L/k)^2` **distinct leaves of side exactly `k`**. This endpoint
does not yet thin their sites for physical spacing or discard unused wires.
-/
namespace E101.RankTree
noncomputable section
open Finset RankLocal RankBill

/-- Local time fraction and local area per squared diameter. -/
structure Rates where
  c : ℝ
  f : ℝ

namespace Rates

def γ (ρ : Rates) := ρ.c/8
def C (ρ : Rates) := 4/ρ.f
def B (ρ : Rates) := 4*ρ.C/ρ.γ

def Admits (ρ : Rates) (e : ℕ) (ε : ℝ) : Prop :=
  16*(2^e:ℝ)^2*ε < 1 ∧ ρ.B * loss e ε ≤ ρ.γ

private theorem positive {ρ : Rates} (hc : 0 < ρ.c) (hf : 0 < ρ.f) :
    0 < ρ.γ ∧ 0 < ρ.C ∧ 0 < ρ.B := by
  dsimp [B,C,γ]; exact ⟨by positivity,by positivity,by positivity⟩

/-- There is slack for both the quarter test and the large-leaf debit after
all local constants have been fixed. No uniformity in raw cell bills. -/
theorem exists_tolerance (ρ : Rates) (hc : 0 < ρ.c) (hf : 0 < ρ.f) (e : ℕ) :
    ∃ ε > 0, ρ.Admits e ε := by
  obtain ⟨hg,_,hB⟩ := positive hc hf
  let A := 16*(2^e:ℝ)^2
  let K := (36*(2:ℝ)^e)^2
  have ha : 0 < A := by dsimp [A]; positivity
  have hk : 0 < K := by dsimp [K]; positivity
  let ε := min ((1/2)/A) (ρ.γ/(ρ.B*K))
  have h₁ : ε*A ≤ 1/2 := (le_div_iff₀ ha).mp (min_le_left ..)
  have h₂ : ε*(ρ.B*K) ≤ ρ.γ := (le_div_iff₀ (mul_pos hB hk)).mp (min_le_right ..)
  refine ⟨ε,lt_min (by positivity) (by positivity),?_,?_⟩
  · change A*ε < 1; linarith only [h₁]
  · change ρ.B*(K*ε) ≤ ρ.γ; linarith only [h₂]

end Rates

def rates (m : ℕ) (V s : ℝ) : Rates :=
  let c := timeFraction V s (2^(m+2))
  ⟨c,s*c^2/4⟩

theorem rates_pos {G : Chart} {V s : ℝ} (v : Speeds G V s) (m : ℕ) :
    0 < (rates m V s).c ∧ 0 < (rates m V s).f := by
  have h := v.fraction_pos (2^(m+2))
  exact ⟨h,div_pos (mul_pos v.pos (sq_pos_of_pos h)) (by norm_num)⟩

def Resolution (m : ℕ) (d U : ℝ) : Prop := ∀ W : Window, W.q = 2^(m+2) → Fine W d U

theorem exists_resolution {d U : ℝ} (hd : 0 < d) (hU : 1 ≤ U) : ∃ m, Resolution m d U := by
  obtain ⟨m,hm⟩ := exists_dyadic_resolution hd hU
  exact ⟨m,fun W hw => hm W (hw ▸ Nat.pow_le_pow_right (by decide) (Nat.le_add_right m 2))⟩

/-- All outputs concern the *same* actual tree. `tree.partition` gives its
half-open cover; `box_disjoint` converts disjoint leaves to disjoint open
real-rank interiors for subsequent physical area arguments. -/
structure Harvest (e j : ℕ) (G : Chart) (sites : Finset Addr) (w : Addr → ℝ) (d U ε : ℝ)
    (ρ : Rates) (Q : Node) (F : Finset Node) : Prop extends Cover e j (siteBit sites) w d U ε Q F where
  root : Exposed G sites ρ.c ρ.f Q
  leaf : ∀ S ∈ F, Exposed G sites ρ.c ρ.f S
  bills : Bills Q F (diam G) (diam G Q) ρ.γ ρ.C
  count : ρ.γ/(4*ρ.B) * ((Q.side:ℝ)/(2:ℝ)^(j+e))^2 ≤
    (band F (j+e) (diam G) (step (j+e) Q * diam G Q) (ρ.γ/4) ρ.B).card

theorem Budget.harvest {N j l m : ℕ} {a : Addr} {G : Chart} {sites : Finset Addr} {w : Addr → ℝ}
    {d U V s ε : ℝ} (budget : Budget N j l a (siteBit sites) w d U ε) (room : j+(m+2) ≤ l)
    (res : Resolution m d U) (speed : Speeds G V s) (tol : (rates m V s).Admits (m+2) ε)
    (cert : ∀ p ∈ sites, G.Site p) (dom : ∀ z ∈ (top l a).cells, (bill G.count z:ℝ) ≤ w z) :
    ∃ F, Harvest (m+2) j G sites w d U ε (rates m V s) (Node.quarter l a) F := by
  let Q := Node.quarter l a
  let ρ := rates m V s
  obtain ⟨F,h⟩ := budget.cover room tol.1
  have expose {S : Node} (hs : S.cells ⊆ Q.cells) (floor : j+(m+2) ≤ S.lev)
      (pass : Passes (m+2) (siteBit sites) w d U S) : Exposed G sites ρ.c ρ.f S :=
    exposed_of_passes cert ((placed_quarter l a).of_sub hs) (by omega) pass
      (fun z hz => dom z (halo_in_top hs hz)) (res _ (window_q ..)) speed
  have root := expose (S := Q) Subset.rfl room h.tree.pass
  have leaf (S) (hs : S ∈ F) := expose (h.tree.partition.subset hs) (h.tree.terminal hs).2.1 (h.tree.terminal hs).1
  obtain ⟨hc,hf⟩ := rates_pos speed m
  have bills := physical_bills hf h.tree.partition root leaf
  obtain ⟨hg,_,hB⟩ := Rates.positive hc hf
  have high : 4*ρ.C ≤ ρ.γ*ρ.B := by unfold Rates.B; rw [mul_div_cancel₀ _ hg.ne']
  exact ⟨F,h,root,leaf,bills,h.count_of_bills bills root.diam_pos hg hB high tol.2⟩

/-- Part-valued interface for Jensen (`exists_block_top`, `exists_fixed_bottom`).
Write the selected sufficiently high top exponent as `l+2`. Neither passing
the enlarged test nor any *summed* geometric bound is an input. -/
theorem harvest_of_top {N j l m : ℕ} {H : Finset Addr} {G : Chart} {sites : Finset Addr} {w : Addr → ℝ}
    {d U V s ε : ℝ} (height : l+2 ≤ N) (room : j+(m+2) ≤ l)
    (part : H ∈ (Jensen.dyadic (Jensen.squareBoard N) (l+2)).parts)
    (bad : (Jensen.bad (Jensen.dyadic (Jensen.squareBoard N)) j (l+2) H (siteBit sites) w d U).card ≤ ε*H.card)
    (res : Resolution m d U) (speed : Speeds G V s) (tol : (rates m V s).Admits (m+2) ε)
    (cert : ∀ p ∈ sites, G.Site p) (dom : ∀ z ∈ H, (bill G.count z:ℝ) ≤ w z) :
    ∃ a, (top l a).cells = H ∧ ∃ F, Harvest (m+2) j G sites w d U ε (rates m V s) (Node.quarter l a) F := by
  obtain ⟨a,ha,budget⟩ := budget_of_part height part bad
  exact ⟨a,ha,budget.harvest room res speed tol cert (ha ▸ dom)⟩

end
end E101.RankTree
