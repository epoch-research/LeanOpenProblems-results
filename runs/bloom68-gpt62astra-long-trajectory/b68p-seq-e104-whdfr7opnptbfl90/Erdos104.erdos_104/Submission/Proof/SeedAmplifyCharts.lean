import Submission.Proof.SeedAmplify

/-! Adapter for the separate static arbitrary-mate and algebraic chart results.
The former counts nonidentifying *actual* thirds; the latter supplies a fixed
finite list of pairs of polynomial quotients. Neither result is postulated
as a Lean axiom. The amplifier consumes only their frame-local consequence. -/
namespace SeedAmplify
noncomputable section
open Finset MesoPack MvPolynomial
open scoped Classical

abbrev Input := Fin 6 × Bool
abbrev PChart := Bool → MvPolynomial Input ℚ × MvPolynomial Input ℚ

private theorem polynomial_tree {ι : Type*} (f : MvPolynomial ι ℚ) :
    ∃ e : Expr ι, ∀ v : ι → ℝ, e.Defined v ∧ e.value v = Expr.readPoly v f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨.lit c,fun _ => ⟨trivial,by simp [Expr.readPoly,Expr.value]⟩⟩
  | add f g ih jh =>
    obtain ⟨a,ha⟩ := ih; obtain ⟨b,hb⟩ := jh
    exact ⟨.add a b,fun v => ⟨⟨(ha v).1,(hb v).1⟩,by simp [Expr.value,(ha v).2,(hb v).2]⟩⟩
  | mul_X f x ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨.mul a (.var x),fun v => ⟨⟨(ha v).1,trivial⟩,by simp [Expr.value,(ha v).2,Expr.readPoly]⟩⟩

def tree {ι : Type*} (f : MvPolynomial ι ℚ) := (polynomial_tree f).choose

def PChart.chart (g : PChart) : Chart := fun c => .mul (tree (g c).1) (.inv (tree (g c).2))

def PChart.Applies (g : PChart) (v : Fin 6 → ℂ) (p : ℂ) := ∀ c,
  let ev := Expr.readPoly (fun i : Input => xy (v i.1) i.2)
  ev (g c).2 ≠ 0 ∧ ev (g c).1 = xy p c * ev (g c).2

theorem PChart.maps {g : PChart} {v : Fin 6 → ℂ} {p : ℂ} (h : g.Applies v p) : Maps g.chart v p := by
  intro c; let z := fun i : Input => xy (v i.1) i.2
  have a := (polynomial_tree (g c).1).choose_spec z
  have b := (polynomial_tree (g c).2).choose_spec z
  obtain ⟨nz,eq⟩ := h c
  refine ⟨⟨a.1,b.1,b.2 ▸ nz⟩,?_⟩
  change ((tree _).value z) * ((tree _).value z)⁻¹ = _
  unfold tree; rw [a.2,b.2,show (Expr.readPoly z) (g c).1 = xy p c * (Expr.readPoly z) (g c).2 from eq]
  exact mul_inv_cancel_right₀ nz _

/-- Static counting input, free of any chart, program or seed-set hypothesis. -/
def FewUnresolved : Prop := ∀ d > (0:ℝ), ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ T : Table,
  N ≤ T.pins.card → Dense T d → ∃ E ⊆ T.pins, (E.card : ℝ) ≤ ε*vol T ∧
    ∀ p ∈ T.pins \ E, ∀ h ∈ star T p, ∀ i ∈ star T p, Apart T.w p h i →
      (((star T p).filter (fun j => ¬Identifies T.w p h i j)).card : ℝ) ≤ d*vol T/8

/-- The separate algebraic theorem need only select a nonvanishing chart at
this input. In particular its index need not be uniform across placements. -/
def ChartsFor (M : Finset PChart) := ∀ T : Table, ∀ p h i j : ℂ, h ∈ star T p → i ∈ star T p → j ∈ star T p →
  Apart T.w p h i → Identifies T.w p h i j → ∃ g ∈ M, g.Applies (inputs T.w p h i j) p

theorem clean_of_charts (M : Finset PChart) (count : FewUnresolved) (charts : ChartsFor M) :
    FewBad (M.image PChart.chart) := by
  intro d hd ε hε; obtain ⟨N,f⟩ := count d hd ε hε
  refine ⟨N,?_⟩; intro T n D; obtain ⟨E,_sub,small,ready⟩ := f T n D
  apply le_trans (Nat.cast_le.mpr (card_le_card (t := E) ?_)) small
  intro p hp; obtain ⟨hpin,hbad⟩ := mem_sdiff.mp hp
  by_contra no; apply hbad; apply mem_filter.mpr ⟨hpin,?_⟩
  intro h hh i hi apart
  apply le_trans (Nat.cast_le.mpr (card_le_card ?_)) (ready p (mem_sdiff.mpr ⟨hpin,no⟩) h hh i hi apart)
  intro j hj; obtain ⟨hz,notChart⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hz,?_⟩; intro ok
  obtain ⟨g,hg,applies⟩ := charts T p h i j hh hi hz apart ok
  exact notChart ⟨ok,g.chart,mem_image_of_mem _ hg,PChart.maps applies⟩

/-- Polynomial-quotient input form of the uniform readout. `exceptional_small`
with `clean_of_charts` gives the uniform little-oh for this very deletion. -/
theorem read_from_charts (M : Finset PChart) (count : FewUnresolved) (charts : ChartsFor M)
    (d : ℝ) (hd : 0 < d) (r : ℕ) (hr : 0 < r) : ∃ C ≥ (0:ℝ), ∃ D : ℕ, ∀ T : Table, Dense T d →
      let V := T.pins \ exceptional (M.image PChart.chart) T d
      ∃ S ⊆ V, (S.card : ℝ) ≤ C*vol T^((r:ℝ)⁻¹) ∧ ∀ p ∈ V, Readout S D p := by
  obtain ⟨C,hC,D,_,run⟩ := (rational_core _ (clean_of_charts M count charts) d hd).2 r hr
  exact ⟨C,hC,D,fun T h => by obtain ⟨S,hs,c,prog⟩ := run T h; exact ⟨S,hs,c,fun p hp => (prog p hp).2⟩⟩

end
end SeedAmplify
