import Submission.SidonNative

/-! # Native full-parent cells of the normalized line/parabola chart
The raw ordinate and abscissa are functions of the actual mark. Tangency may fail.
A cell of a *tangent anchor* in the full parent nevertheless coincides exactly with
its enhanced four-coordinate cell inside the accepted tangent mask.
-/
noncomputable section
open scoped Classical
namespace Erdos104.ParabolicCells
open Finset

structure Scores (F I J K E : Type*) [Field F] where
  M : Finset E
  a : E→I
  b : E→J
  c : E→K
  ξ : I→F
  u : J→F
  v : K→F
  h : J→F
  k : K→F
  x : E→F
  y : E→F
  r : F
  ne : r≠0
  owns : ∀ e∈M, ξ (a e)=x e
  line : ∀ e∈M, y e=h (b e)+(2/r^3)*(u (b e)*x e)
  quad : ∀ e∈M, y e=k (c e)+(2/r^3)*(x e^2-v (c e)*x e)

namespace Scores
variable {F I J K E : Type*} [Field F] [CharZero F] (L : Scores F I J K E)
def Tangent (e : E) := L.u (L.b e)+L.v (L.c e)=2*L.x e
def Same (e f : E) := L.x e=L.x f ∧ L.y e=L.y f ∧ L.u (L.b e)=L.u (L.b f) ∧ L.v (L.c e)=L.v (L.c f)
def cell (f : E) := L.M.filter fun e ↦ L.Same e f

def chart : Chart F I J K E where
  M := L.M; T := L.M.filter L.Tangent; sub := filter_subset ..; a := L.a; b := L.b; c := L.c
  ξ := L.ξ; u := L.u; v := L.v; h := L.h; k := L.k; ord := L.y; κ := 2/L.r^3
  κ_ne := div_ne_zero (by norm_num) (pow_ne_zero _ L.ne)
  tangent := fun e he ↦ by rw [L.owns e (mem_filter.mp he).1]; exact (mem_filter.mp he).2
  left_score := fun e he ↦ by rw [L.owns e (mem_filter.mp he).1,L.line e (mem_filter.mp he).1]; ring
  right_score := fun e he ↦ by rw [L.owns e (mem_filter.mp he).1,L.quad e (mem_filter.mp he).1]; ring

lemma tangent_of_same {e f} (hs : L.Same e f) (hf : L.Tangent f) : L.Tangent e := by
  obtain ⟨hx,_,hu,hv⟩ := hs; simpa only [Tangent,hx,hu,hv] using (show L.u (L.b f)+L.v (L.c f)=2*L.x f from hf)

/-- The old code's `Same` relation at the **raw** abscissa, equivalent to matching
all entries used by the accepted-submask chart (for any two parent marks). -/
lemma same_iff {e f} (he : e∈L.M) (hf : f∈L.M) : L.Same e f ↔ L.chart.pos e=L.chart.pos f := by
  simp only [Same,Chart.pos,chart,Prod.mk.injEq,L.owns e he,L.owns f hf]

lemma cell_eq [DecidableEq F] {e} (he : e∈L.chart.T) : L.cell e=fiber L.chart.T L.chart.pos e := by
  obtain ⟨hM,ht⟩ := mem_filter.mp he
  ext f
  constructor
  · intro hf
    obtain ⟨h,s⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,L.tangent_of_same s ht⟩,(L.same_iff h hM).mp s⟩
  · intro hf
    obtain ⟨hf,s⟩ := mem_filter.mp hf
    obtain ⟨h,_⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨h,(L.same_iff h hM).mpr s⟩

lemma defect_eq : L.chart.M \ L.chart.T = L.M.filter (fun e ↦ ¬L.Tangent e) := by
  ext e; simp only [chart,mem_sdiff,mem_filter]; tauto

/-- The native callback: all hypotheses and the answer are judged in the *full*
parent `M`. In particular a true nontangent mark with the same `(x,y)` as a tangent
mark is never counted in its four-coordinate child. -/
theorem near_native [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq F]
    {η ρ K₀ : ℝ} (he : 0<η) (he' : η≤1) (hρ : 0<ρ) (g : Tolerance ρ η K₀)
    (N n : ℕ) (hn : 2*(g.h*N)^2≤n) (hB : (L.M.image L.b).card≤n) (hC : (L.M.image L.c).card≤n)
    (hM : L.M.Nonempty) (hK : (n:ℝ)^2≤K₀*weight L.M L.a L.b L.c)
    (hden : (ρ-g.r)*weight L.M L.a L.b L.c ≤ L.M.card)
    (hd : (g.h:ℝ)*((L.M.filter (fun e ↦ ¬L.Tangent e)).card:ℝ) ≤ n^2)
    (hm : ∀ e∈L.M, L.Tangent e → N<(L.cell e).card → ((L.cell e).card:ℝ) ≤ (ρ+g.r)*weight (L.cell e) L.a L.b L.c) :
    ∃ e∈L.M, L.Tangent e ∧ Near η L.M (L.cell e) L.a L.b L.c := by
  obtain ⟨e,he,H⟩ := L.chart.near_fiber he he' hρ g N n hn hB hC hM hK hden (by rwa [L.defect_eq]) (by
    intro e hem; rw [← L.cell_eq hem]; exact hm e (mem_filter.mp hem).1 (mem_filter.mp hem).2)
  exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, (L.cell_eq he).symm ▸ H⟩
end Scores
end Erdos104.ParabolicCells
