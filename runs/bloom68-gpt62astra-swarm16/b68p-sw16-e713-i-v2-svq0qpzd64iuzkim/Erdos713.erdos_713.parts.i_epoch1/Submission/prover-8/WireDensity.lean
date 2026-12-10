import Submission.WireBip
import Submission.WireMoments

/-! Combine the conditional collision count with the real symmetric walk moment
lemmas (`WireMoments.lean` is prover-11's unchanged f254). The public theorem has
NO spectral hypothesis. Both degrees, exposure loads and its density hypothesis
are finite cardinalities in the underlying undirected atom model. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos713.WireConflict.Bip
variable {X Y M L : Type*} (B : Bip X Y M)

def rect : Matrix X Y ℝ := fun x y => Nat.card {m : M // B.left m = x ∧ B.right m = y}

variable [Fintype X] [Fintype Y] [Fintype M] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [Fintype Y] in
theorem net_eq_bipAdj : B.net.mult = WireTrace.bipAdj B.rect := by
  ext i j
  cases i <;> cases j <;>
    simp only [Net.mult,Net.Fibre,WireTrace.bipAdj,Nat.card_eq_fintype_card,Fintype.card_subtype,
      Finset.card_filter,Fintype.sum_sum_type] <;>
    simp [net, and_comm, -Finset.sum_boole] <;>
    simp [rect,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,-Finset.sum_boole]

theorem sum_rect : (∑ x, ∑ y, B.rect x y) = Fintype.card M := by
  let e : (Σ x, Σ y, {m : M // B.left m = x ∧ B.right m = y}) ≃ M :=
    ⟨fun ⟨_,_,m⟩ => m.1, fun m => ⟨B.left m,B.right m,m,rfl,rfl⟩,
     fun ⟨x,y,m,hx,hy⟩ => by subst x; subst y; rfl, fun _ => rfl⟩
  simpa only [rect,Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum] using
    (congrArg ((↑) : ℕ → ℝ) (Fintype.card_congr e))

/-- Adjacent even-moment ratio sufficient for finding a conflict-free cycle. -/
def cost (k b DX DY tY tX : ℕ) : ℕ :=
  (4 * (Net.period k+1))^2 * (k+1)*b*max (DX*tY) (DY*tX)

private theorem sqrtBudget_lt (k b DX DY tY tX : ℕ) {v w : ℝ}
    (hv : 0 ≤ v) (hw : (cost k b DX DY tY tX : ℝ)*v < w) :
    (2*(Net.period k+1):ℕ) * ∑ d : Bool, Real.sqrt
      ((maxBy DX DY d * v) * (((k+1)*b*maxBy tY tX d : ℕ) * w)) < w := by
  let C : ℝ := (2*(Net.period k+1):ℕ)
  let P : ℝ := (k+1:ℕ)*b*max (DX*tY) (DY*tX)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hw' : 0 < w := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hv) hw
  have hcw : ((2*C)^2 * P)*v < w := by
    convert! hw using 1; push_cast [C,P,cost]; ring
  have hmax d : (maxBy DX DY d * maxBy tY tX d : ℕ) ≤ max (DX*tY) (DY*tX) := by
    cases d <;> simp [maxBy]
  have hterm d : Real.sqrt ((maxBy DX DY d * v) * (((k+1)*b*maxBy tY tX d : ℕ) * w)) ≤ Real.sqrt (P*v*w) := by
    apply Real.sqrt_le_sqrt
    have hm : (maxBy DX DY d * maxBy tY tX d : ℝ) ≤ (max (DX*tY) (DY*tX) : ℕ) := by exact_mod_cast hmax d
    push_cast [P] at *
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (show 0 ≤ ((k:ℝ)+1)*b by positivity)) hv) hw'.le
    linarith only [hh]
  change C * _ < w
  rw [Fintype.sum_bool]
  calc
    _ ≤ C * (Real.sqrt (P*v*w) + Real.sqrt (P*v*w)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hterm true) (hterm false)) hC
    _ < w := by
      have hsq := Real.sq_sqrt (mul_nonneg (mul_nonneg hP hv) hw'.le)
      have hlt := mul_lt_mul_of_pos_right hcw hw'
      have hsq' : (C*(Real.sqrt (P*v*w)+Real.sqrt (P*v*w)))^2 < w^2 := by
        calc
          _ = ((2*C)^2)* (Real.sqrt (P*v*w))^2 := by ring
          _ < _ := by rw [hsq]; nlinarith only [hlt]
      exact lt_of_pow_lt_pow_left₀ 2 hw'.le hsq'

/-- Bipartite Janzer rerouting with a purely cardinal, denominator-free density
test. Put `j=k+1`, `N=|X|+|Y|`, `C=16(2j+1)^2 j b max(D_X t_Y,D_Y t_X)`.
The test is `N (|X||Y| C)^j < |M|^(2j)`; empty fibres and parallel atoms are fine. -/
theorem exists_return_of_density [Nonempty X] [Nonempty Y] (k : ℕ) (hk : 0 < k)
    (vx : X → Finset L) (vy : Y → Finset L) (f block : M → Finset L)
    {DX DY tY tX b : ℕ}
    (hx : ∀ x, (univ.filter fun m => B.left m=x).card ≤ DX)
    (hy : ∀ y, (univ.filter fun m => B.right m=y).card ≤ DY)
    (hY : ∀ y a, (univ.filter fun m => B.right m=y ∧ a∈vx (B.left m) ∪ f m).card ≤ tY)
    (hX : ∀ x a, (univ.filter fun m => B.left m=x ∧ a∈vy (B.right m) ∪ f m).card ≤ tX)
    (hb : ∀ m, ((vx (B.left m) ∪ vy (B.right m)) ∪ (f m ∪ block m)).card ≤ b)
    (hfL : ∀ m, Disjoint (f m) (vx (B.left m))) (hfR : ∀ m, Disjoint (f m) (vy (B.right m)))
    (hd : (Fintype.card X+Fintype.card Y)*(Fintype.card X*Fintype.card Y*cost k b DX DY tY tX)^(k+1)
      < (Fintype.card M)^(2*(k+1))) :
    ∃ e : M ⊕ M, Nonempty (Net.SafeReturn (G := B.net) (Sum.elim vx vy) (f ∘ atom) (block ∘ atom)
      (Net.period k-1) e) := by
  apply B.exists_return k hk vx vy f block hx hy hY hX hb hfL hfR
  apply sqrtBudget_lt _ _ _ _ _ _ (WireTrace.halfTrace_nonneg B.net.mult k)
  by_contra! last
  have hupper := WireTrace.ratio_of_last (WireTrace.bip_symm B.rect)
    (Nat.cast_nonneg (α := ℝ) (cost k b DX DY tY tX)) k (by
      rw [B.net_eq_bipAdj] at last
      convert! last using 1)
  have hlower := WireTrace.bip_lower B.rect (k+1)
  rw [B.sum_rect] at hlower
  have h := hlower.trans (mul_le_mul_of_nonneg_left hupper (by positivity))
  rw [Fintype.card_sum] at h
  have hd' : ((Fintype.card X:ℝ)+Fintype.card Y) *
      ((Fintype.card X:ℝ)*Fintype.card Y*cost k b DX DY tY tX)^(k+1) <
      (Fintype.card M:ℝ)^(2*(k+1)) := by exact_mod_cast hd
  push_cast at h
  rw [mul_pow (a := ((Fintype.card X:ℝ)*Fintype.card Y))] at hd'
  linarith only [hd',h]

end Erdos713.WireConflict.Bip
