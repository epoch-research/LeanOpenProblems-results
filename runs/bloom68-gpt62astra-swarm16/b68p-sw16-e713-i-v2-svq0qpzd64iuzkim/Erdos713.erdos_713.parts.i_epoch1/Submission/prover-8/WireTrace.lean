import Submission.WireWalk

/-! A conditional one-direction collision estimate for a rooted split cycle.
`cap x y` contains the candidate darts x→y. After seeing the *whole* known
half-path y→z, an arbitrary subfamily `hit` of those darts may be forbidden.
We bound actual closed, decorated walks counted with their parallel edges.
No bound on how often a fixed label occurs in a reference list is needed. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos713.WireConflict

/-- Weighted Schur test, simultaneously over all choices of the middle endpoint `z`.
The two degree bounds are on opposite sides of the kernel. -/
theorem schur {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (C : X → Y → Z → ℝ) (F : X → Z → ℝ) (P : Y → Z → ℝ) {D s : ℝ}
    (hn : ∀ x y z, 0 ≤ C x y z)
    (hr : ∀ x z, ∑ y, C x y z ≤ D) (hc : ∀ y z, ∑ x, C x y z ≤ s) :
    (∑ z, ∑ x, ∑ y, C x y z * F x z * P y z)^2 ≤
      (D * ∑ z, ∑ x, F x z ^ 2) * (s * ∑ z, ∑ y, P y z ^ 2) := by
  let r (i : Z × X × Y) := C i.2.1 i.2.2 i.1 * F i.2.1 i.1 * P i.2.2 i.1
  let f (i : Z × X × Y) := C i.2.1 i.2.2 i.1 * F i.2.1 i.1 ^ 2
  let g (i : Z × X × Y) := C i.2.1 i.2.2 i.1 * P i.2.2 i.1 ^ 2
  have hf (i) : 0 ≤ f i := mul_nonneg (hn ..) (sq_nonneg _)
  have hg (i) : 0 ≤ g i := mul_nonneg (hn ..) (sq_nonneg _)
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Z × X × Y))
    (r := r) (f := f) (g := g) (fun i _ => hf i) (fun i _ => hg i)
    (fun i _ => by dsimp [r,f,g]; exact le_of_eq (by ring))
  have Hf : (∑ i, f i) ≤ D * ∑ z, ∑ x, F x z ^ 2 := by
    simp only [f,Fintype.sum_prod_type, ← Finset.sum_mul, Finset.mul_sum]
    exact sum_le_sum fun z _ => sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hr x z) (sq_nonneg _)
  have Hg : (∑ i, g i) ≤ s * ∑ z, ∑ y, P y z ^ 2 := by
    simp only [g,Fintype.sum_prod_type, Finset.mul_sum]
    apply sum_le_sum; intro z _
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hc y z) (sq_nonneg _)
  have h := cs.trans (mul_le_mul Hf Hg (sum_nonneg fun i _ => hg i)
    ((sum_nonneg fun i _ => hf i).trans Hf))
  simpa only [r,Fintype.sum_prod_type] using h

namespace Net
universe u v
variable {V : Type u} {E : Type v} (G : Net V E)

/-- Cut at the dart to be tested. First read x→y, then the known (k+1)-path y→z,
then the returning k-path z→x. This makes a closed walk of length 2(k+1). -/
abbrev View (k : ℕ) := Σ x, Σ y,
  G.Fibre x y × (Σ z, G.Walk (k+1) y z × G.Walk k z x)

def view (k : ℕ) : G.Closed ((k+1)+(k+1)) ≃ G.View k :=
  (Equiv.cast (congrArg G.Closed (show (k+1)+(k+1) = 1+((k+1)+k) by omega))).trans <|
  Equiv.sigmaCongrRight fun x => (G.split 1 ((k+1)+k) x x).trans <|
  Equiv.sigmaCongrRight fun y => (G.step x y).prodCongr (G.split (k+1) k y x)

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- Any rule for rejecting incoming darts after the path is known. -/
abbrev Rule (k : ℕ) := ∀ (x y z : V), G.Walk (k+1) y z → Finset (G.Fibre x y)

def Hits {k : ℕ} (hit : G.Rule k) (c : G.Closed ((k+1)+(k+1))) : Prop :=
  let v := G.view k c
  v.2.2.1 ∈ hit v.1 v.2.1 v.2.2.2.1 v.2.2.2.2.1

/-- Number of *rooted* decorated closed walks presenting this specific type of hit. -/
def bad {k : ℕ} (hit : G.Rule k) : ℕ := (univ.filter (G.Hits hit)).card

/-- Unfolding the actual closed-walk count by one change of root coordinates. -/
theorem bad_eq {k : ℕ} (hit : G.Rule k) : G.bad hit =
    ∑ z, ∑ x, ∑ y, (∑ p : G.Walk (k+1) y z, (hit x y z p).card) *
      Fintype.card (G.Walk k z x) := by
  rw [bad, Finset.card_filter]
  let test (v : G.View k) : ℕ :=
    if v.2.2.1 ∈ hit v.1 v.2.1 v.2.2.2.1 v.2.2.2.2.1 then 1 else 0
  have ht c : (if G.Hits hit c then 1 else 0 : ℕ) = test (G.view k c) := by
    by_cases h : G.Hits hit c <;> simp only [Hits] at h <;> simp [Hits,test,h]
  simp_rw [ht]
  rw [(G.view k).sum_comp]
  simp only [test,View,Fintype.sum_sigma,Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]; enter [2,x]; rw [Finset.sum_comm]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro z _
  rw [Finset.sum_comm, Finset.sum_mul]
  apply sum_congr rfl; intro p _
  rw [Finset.sum_comm]
  calc
    _ = ∑ _q : G.Walk k z x, (hit x y z p).card := by
      apply sum_congr rfl; intro q _
      exact (Finset.card_eq_sum_ite (Finset.subset_univ (hit x y z p))).symm
    _ = _ := by simp [Nat.mul_comm]

/-- Sharp rooted form of the Janzer conflict estimate, allowing parallel edges,
asymmetric tests and a test rule depending on the entire known path. The normalizing
factor is zero when no path exists, in which case there is no contribution. -/
theorem bad_sq_le {k : ℕ} (hit : G.Rule k)
    (cap : ∀ x y : V, Finset (G.Fibre x y)) {D s : ℕ}
    (hcap : ∀ x y z p, hit x y z p ⊆ cap x y)
    (hD : ∀ x, ∑ y, (cap x y).card ≤ D)
    (hs : ∀ y z (p : G.Walk (k+1) y z), ∑ x, (hit x y z p).card ≤ s) :
    (G.bad hit : ℝ)^2 ≤ (D * halfTrace G.mult k) * (s * halfTrace G.mult (k+1)) := by
  let P (y z : V) : ℝ := Fintype.card (G.Walk (k+1) y z)
  let F (x z : V) : ℝ := Fintype.card (G.Walk k z x)
  let B (x y z : V) : ℝ := ∑ p : G.Walk (k+1) y z, ((hit x y z p).card : ℝ)
  let C (x y z : V) : ℝ := B x y z / P y z
  have hp y z : 0 ≤ P y z := Nat.cast_nonneg _
  have hb x y z : 0 ≤ B x y z := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hn x y z : 0 ≤ C x y z := div_nonneg (hb ..) (hp ..)
  have hr x z : ∑ y, C x y z ≤ D := calc
    _ ≤ ∑ y, ((cap x y).card : ℝ) := by
      apply sum_le_sum; intro y _
      by_cases h : P y z = 0
      · simp [C,h]
      · apply (div_le_iff₀ (lt_of_le_of_ne (hp y z) (Ne.symm h))).2
        have b : B x y z ≤ ∑ _p : G.Walk (k+1) y z, ((cap x y).card : ℝ) :=
          sum_le_sum fun p _ => Nat.cast_le.mpr (Finset.card_le_card (hcap x y z p))
        simpa [P,mul_comm] using b
    _ ≤ D := by exact_mod_cast hD x
  have hc y z : ∑ x, C x y z ≤ s := by
    by_cases h : P y z = 0
    · simp [C,h]
    · simp only [C, ← Finset.sum_div]
      apply (div_le_iff₀ (lt_of_le_of_ne (hp y z) (Ne.symm h))).2
      simp only [B, Finset.sum_comm (s := univ (α := V)) (t := univ (α := G.Walk (k+1) y z))]
      calc
        _ ≤ ∑ _p : G.Walk (k+1) y z, (s : ℝ) := by
          apply sum_le_sum; intro p _; exact_mod_cast hs y z p
        _ = _ := by simp [P,mul_comm]
  have scale x y z : C x y z * P y z = B x y z := by
    by_cases h : P y z = 0
    · have he : IsEmpty (G.Walk (k+1) y z) := Fintype.card_eq_zero_iff.mp (by dsimp [P] at h; exact_mod_cast h)
      simp [h,B]
    · exact div_mul_cancel₀ _ h
  have eq : (G.bad hit : ℝ) = ∑ z, ∑ x, ∑ y, C x y z * F x z * P y z := by
    rw [G.bad_eq]
    push_cast
    simp_rw [mul_right_comm (C _ _ _) (F _ _) (P _ _), scale]
    rfl
  rw [eq]
  have h := schur C F P hn hr hc
  have pnorm : (∑ z, ∑ y, P y z ^ 2) = halfTrace G.mult (k+1) := by
    rw [Finset.sum_comm]
    simp only [P,card_walk_pow,halfTrace]
  simpa only [pnorm, F,card_walk_pow,halfTrace] using h

end Net
end Erdos713.WireConflict
