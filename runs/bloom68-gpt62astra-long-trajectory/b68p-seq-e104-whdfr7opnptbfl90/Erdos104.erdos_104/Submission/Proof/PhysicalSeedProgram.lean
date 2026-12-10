import Submission.Proof.MateGate

/-! Recompilation, not transport of pose-dependent coefficients. The same six
ordered partners still identify a unique proper pivot after a plane isometry.
Reselect from the rational menu at each gate. A site needs just one further
rational bisector solve on its three distinct nominated pins. -/
namespace Audit104.PhysicalSeed
noncomputable section
open Finset SeedAmplify
open scoped Classical

/-- The isometry is used on *values*. It is not a gate literal. -/
def barGauge (o p : ℂ) (unit : dist p o = 1) : ℂ ≃ᵢ ℂ where
  toFun z := (z-o)/(p-o)
  invFun z := z*(p-o)+o
  left_inv z := by have hn : p-o ≠ 0 := sub_ne_zero.mpr (dist_ne_zero.mp (unit ▸ one_ne_zero)); field_simp; abel
  right_inv z := by have hn : p-o ≠ 0 := sub_ne_zero.mpr (dist_ne_zero.mp (unit ▸ one_ne_zero)); simp [hn]
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    change dist ((z-o)/(p-o)) ((w-o)/(p-o)) = _
    rw [dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,← dist_eq_norm p o,unit,div_one,dist_eq_norm]

@[simp] theorem gauge_origin {o p : ℂ} (h : dist p o = 1) : barGauge o p h o = 0 := by
  change (o-o)/(p-o)=0; simp
@[simp] theorem gauge_unit {o p : ℂ} (h : dist p o = 1) : barGauge o p h p = 1 :=
  div_self (sub_ne_zero.mpr (dist_ne_zero.mp (h ▸ one_ne_zero)))

theorem completes_map (g : ℂ ≃ᵢ ℂ) {v : Fin 6 → ℂ} {p : ℂ} (h : Completes v p) :
    Completes (g ∘ v) (g p) := by
  obtain ⟨c,hc,hw⟩ := h
  exact ⟨g ∘ c,g.injective.comp hc,fun i => ⟨g.injective.ne (hw i).1,g.injective.ne (hw i).2.1,
    g.injective.ne (hw i).2.2.1,(g.dist_eq ..).trans (hw i).2.2.2.1,
    (g.dist_eq ..).trans (hw i).2.2.2.2.1,(g.dist_eq ..).trans (hw i).2.2.2.2.2⟩⟩

theorem unique_map (g : ℂ ≃ᵢ ℂ) {v : Fin 6 → ℂ} {p : ℂ} (h : ∀ q, Completes v q ↔ q=p) :
    ∀ q, Completes (g ∘ v) q ↔ q=g p := by
  intro q; constructor
  · intro hh; have back := completes_map g.symm hh
    have eq := (h (g.symm q)).mp (by simpa [Function.comp_def] using back)
    simpa using congrArg g eq
  · rintro rfl; exact completes_map g ((h _).mpr rfl)

/-- A rational syntax bound, on a *common indexed list* of scalar seeds. -/
def Computes {b : ℕ} (s : Fin b → ℝ) (B : ℕ) (z : ℂ) := ∀ a : Bool, ∃ e : Expr (Fin b),
  e.size ≤ B ∧ e.Defined s ∧ e.value s = xy z a

theorem compose_gate {b B : ℕ} {s : Fin b → ℝ} {z : ℂ} {v : Fin 6 → ℂ} {g : SeedAmplify.Chart}
    (gives : Maps g v z) (children : ∀ j, Computes s B (v j)) (bp : 1 ≤ B) {L : ℕ}
    (width : ∀ a, (g a).size ≤ L) : Computes s (L*B) z := by
  choose e sz de val using children
  let t (j : Input) := e j.1 j.2
  have eq : (fun j => (t j).value s) = fun j : Input => xy (v j.1) j.2 := funext fun j => val j.1 j.2
  intro a; refine ⟨(g a).subst t,((g a).size_subst t bp (fun j => sz j.1 j.2)).trans
    (Nat.mul_le_mul_right _ (width _)),?_,?_⟩
  · apply Expr.defined_subst (g a) t s (fun j => de j.1 j.2); rw [eq]; exact (gives a).1
  · rw [Expr.value_subst,eq]; exact (gives a).2

/-- Gate choices can change. No reapplication of the counting theorem and no
new exceptional set or leaf set in the new frame. -/
theorem compile_isometry {T : MesoPack.Table} {S : Finset ℂ} {l b : ℕ} {p : ℂ}
    (h : Built MateGate.menu T S l p) (g : ℂ ≃ᵢ ℂ) (s : Fin b → ℝ)
    (leaf : ∀ z ∈ S, Computes s 1 (g z)) : Computes s (format MateGate.menu ^ l) (g p) := by
  have base : 1 ≤ format MateGate.menu := Nat.le_add_right ..
  induction h with
  | seed hp =>
    intro a; obtain ⟨e,cs,de,ev⟩ := leaf _ hp a
    exact ⟨e,cs.trans (one_le_pow₀ base),de,ev⟩
  | @gate l p h i j _ _ _ _ third _ ih =>
    obtain ⟨f,hf,ok⟩ := MateGate.singleton_chart (unique_map g third.1.2.2)
    have mem : f.chart ∈ MateGate.menu := mem_image_of_mem _ hf
    rw [pow_succ']; exact compose_gate (PChart.maps ok) ih (one_le_pow₀ base) (size_chart mem)

open MateGate.Solve in
private def circPoly : PChart := fun b =>
  let v (i : Fin 3) (a : Bool) := (MvPolynomial.X (first i,a) : MateGate.Poly)
  (num v b,den v)

private def twice (c : Fin 3 → ℂ) : Fin 6 → ℂ := ![c 0,c 0,c 1,c 1,c 2,c 2]
private theorem twice_first (c : Fin 3 → ℂ) (i : Fin 3) : twice c (MateGate.Solve.first i) = c i := by
  fin_cases i <;> rfl

open MateGate.Solve in
private theorem circum_map {z : ℂ} {c : Fin 3 → ℂ} (inj : Function.Injective c)
    (unit : ∀ i, dist (c i) z = 1) : Maps circPoly.chart (twice c) z := by
  apply PChart.maps; intro b
  let ev := MateGate.atPins (twice c)
  let v (i : Fin 3) (a : Bool) := (MvPolynomial.X (first i,a) : MateGate.Poly)
  have eq : post ev v = xy3 c := by funext i a; simp [ev,v,Expr.readPoly,post,twice_first]
  change ev (den v) ≠ 0 ∧ ev (num v b) = xy z b * ev (den v)
  rw [map_den,map_num,eq]
  exact ⟨unit_den inj unit,unit_num (fun i => (unit_iff ..).mp (unit i)) b⟩

/-- Absolute syntax factor for a center (one nonrecursive last gate). -/
def siteFactor := 1 + max (circPoly.chart false).size (circPoly.chart true).size

theorem compile_site {b B : ℕ} {s : Fin b → ℝ} {z : ℂ} {c : Fin 3 → ℂ}
    (inj : Function.Injective c) (unit : ∀ i, dist (c i) z = 1)
    (pins : ∀ i, Computes s B (c i)) (bp : 1 ≤ B) : Computes s (siteFactor*B) z := by
  apply compose_gate (circum_map inj unit) _ bp
  · intro a; cases a <;> dsimp only [siteFactor] <;> omega
  · intro j; fin_cases j <;> first | exact pins 0 | exact pins 1 | exact pins 2

end
end Audit104.PhysicalSeed
