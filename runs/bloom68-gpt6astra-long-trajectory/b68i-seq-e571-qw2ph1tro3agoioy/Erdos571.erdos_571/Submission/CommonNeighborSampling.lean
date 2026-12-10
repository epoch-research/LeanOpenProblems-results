import Submission.StationaryTreeBounds
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Exact finite common-link sampling

Independent uniform coordinates, an unordered-pair collision union bound,
and finite Jensen give the dependent-random-choice estimate used below. All
counts are counts of actual functions on finite types; no copy-count input is
assumed. The relation need not be symmetric.
-/

noncomputable section
open scoped Classical

namespace Erdos571.CommonNeighbor
open Finset StationaryTree

variable {I X : Type*} [Fintype I] [Fintype X]

/-- The common link of an ordered list of role images. -/
def commonLink (R : X → X → Prop) (f : I → X) : Finset X :=
  Finset.univ.filter (fun y => ∀ i, R (f i) y)

/-- A column of the relation; the density counts ordered incidences. -/
def column (R : X → X → Prop) (y : X) : Finset X := Finset.univ.filter (fun x => R x y)

def relationDensity (R : X → X → Prop) : ℝ :=
  (∑ y : X, ((column R y).card : ℝ)) / (Fintype.card X : ℝ)^2

lemma relationDensity_nonneg (R : X → X → Prop) : 0 ≤ relationDensity R := by
  unfold relationDensity
  positivity

/-- Exact moment identity, before dividing by the number of independent lists. -/
lemma commonLink_moment_nat (R : X → X → Prop) :
    (∑ f : I → X, (commonLink R f).card) =
      ∑ y : X, (column R y).card ^ Fintype.card I := by
  classical
  simp only [commonLink, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.card_filter]
  change (Finset.univ.filter (fun f : I → X => ∀ i, R (f i) y)).card = _
  rw [← Fintype.card_subtype]
  have he : {f : I → X // ∀ i, R (f i) y} ≃ (I → {x : X // R x y}) :=
    Equiv.subtypePiEquivPi (α := I) (β := fun _ => X) (p := fun _ x => R x y)
  rw [Fintype.card_congr he, Fintype.card_fun, Fintype.card_subtype]
  rfl

lemma commonLink_moment (R : X → X → Prop) :
    (∑ f : I → X, ((commonLink R f).card : ℝ)) =
      ∑ y : X, ((column R y).card : ℝ) ^ Fintype.card I := by
  exact_mod_cast (commonLink_moment_nat (I := I) R)

/-- One collision among independent uniform coordinates, as an exact count. -/
lemma uniform_collision_pair_count (a b : I) (hab : a ≠ b) :
    (∑ f : I → X, if f a = f b then (1 : ℝ) else 0) =
      (Fintype.card X : ℝ) ^ (Fintype.card I - 1) := by
  classical
  rw [sum_assignments b]
  simp only [extend_at, extend_other b _ _ ⟨a, hab⟩]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Nat.cast_pow]
  have hc := card_without_add_one b
  congr 1
  omega

/-- The exact unordered-pair union-bound constant for independent lists. -/
lemma uniform_collision_count :
    (∑ f : I → X, if ¬Function.Injective f then (1 : ℝ) else 0) ≤
      (Nat.choose (Fintype.card I) 2 : ℝ) *
        (Fintype.card X : ℝ) ^ (Fintype.card I - 1) := by
  classical
  have hp (p : CollisionPair I) :
      eventMass (fun _ : I → X => (1 : ℝ)) (fun f => (p.val.map f).IsDiag) =
        (Fintype.card X : ℝ) ^ (Fintype.card I - 1) := by
    rcases p with ⟨p, hpair⟩
    induction p using Sym2.inductionOn with
    | _ a b =>
      simpa only [eventMass, Sym2.map_mk, Sym2.mk_isDiag_iff] using
        uniform_collision_pair_count (X := X) a b (by simpa using hpair)
  have hb : eventMass (fun _ : I → X => (1 : ℝ)) (fun f => ¬Function.Injective f) ≤
      (Nat.choose (Fintype.card I) 2 : ℝ) *
        (Fintype.card X : ℝ) ^ (Fintype.card I - 1) := by
    calc
      _ = eventMass (fun _ : I → X => (1 : ℝ))
          (fun f => ∃ p : CollisionPair I, (p.val.map f).IsDiag) :=
        eventMass_congr _ noninjective_iff_pair
      _ ≤ ∑ p : CollisionPair I, eventMass (fun _ : I → X => (1 : ℝ))
          (fun f => (p.val.map f).IsDiag) := eventMass_union_le (fun _ => by norm_num) _
      _ = _ := by
        simp_rw [hp]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [show Fintype.card (CollisionPair I) = (Fintype.card I).choose 2 from
          Sym2.card_subtype_not_diag]
  simpa only [eventMass] using hb

/-- If every distinct role list has link size at most `B`, its ordered incidence
density satisfies `k δ^s ≤ B + choose(s,2)`. Noninjective lists are charged by
the preceding collision calculation. -/
theorem density_power_bound [Nonempty I] [Nonempty X] (R : X → X → Prop)
    {B : ℝ} (hB : 0 ≤ B)
    (hlink : ∀ f : I → X, Function.Injective f → ((commonLink R f).card : ℝ) ≤ B) :
    (Fintype.card X : ℝ) * relationDensity R ^ Fintype.card I ≤
      B + (Nat.choose (Fintype.card I) 2 : ℝ) := by
  classical
  let k : ℝ := Fintype.card X
  let s : ℕ := Fintype.card I
  have hk : 0 < k := by
    change 0 < (Fintype.card X : ℝ)
    exact_mod_cast (Fintype.card_pos (α := X))
  have hs : 0 < s := Fintype.card_pos
  have hkpow : 0 < k^s := pow_pos hk _
  have hpows : k * k^(s-1) = k^s := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  have hupper : (∑ f : I → X, ((commonLink R f).card : ℝ)) ≤
      k^s * (B + (Nat.choose s 2 : ℝ)) := by
    have hpoint (f : I → X) : ((commonLink R f).card : ℝ) ≤
        B + k * if ¬Function.Injective f then 1 else 0 := by
      by_cases hf : Function.Injective f
      · simpa [hf] using hlink f hf
      · have hcard : ((commonLink R f).card : ℝ) ≤ k := by
          have hn : (commonLink R f).card ≤ Fintype.card X :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ
          change ((commonLink R f).card : ℝ) ≤ (Fintype.card X : ℝ)
          exact_mod_cast hn
        simpa [hf] using hcard.trans (le_add_of_nonneg_left hB)
    calc
      _ ≤ ∑ f : I → X, (B + k * if ¬Function.Injective f then 1 else 0) :=
        Finset.sum_le_sum (fun f _ => hpoint f)
      _ = k^s * B + k * (∑ f : I → X, if ¬Function.Injective f then (1 : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [k, s]
      _ ≤ k^s * B + k * ((Nat.choose s 2 : ℝ) * k^(s-1)) :=
        by
          gcongr
          exact uniform_collision_count (I := I) (X := X)
      _ = k^s * (B + (Nat.choose s 2 : ℝ)) := by
        rw [mul_left_comm k, hpows]; ring
  have hw : (∑ _y : X, (1 / k : ℝ)) = 1 := by simp [k, ne_of_gt hk]
  have hj := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset X)
    (fun _ => 1/k) (fun y => ((column R y).card : ℝ)/k)
    (fun _ _ => le_of_lt (one_div_pos.mpr hk)) hw (fun _ _ => by positivity) s
  have hmean : (∑ y : X, (1/k) * (((column R y).card : ℝ)/k)) = relationDensity R := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    dsimp [relationDensity, k]
    ring
  have hmoment : (∑ y : X, (1/k) * (((column R y).card : ℝ)/k)^s) =
      (∑ f : I → X, ((commonLink R f).card : ℝ)) / (k * k^s) := by
    simp_rw [div_pow]
    rw [← Finset.mul_sum, ← Finset.sum_div, commonLink_moment]
    ring
  rw [hmean, hmoment] at hj
  have hj' := (le_div_iff₀ (mul_pos hk hkpow)).mp hj
  have he : k * relationDensity R ^ s * k^s ≤ (B + (Nat.choose s 2 : ℝ)) * k^s := by
    nlinarith [hj'.trans hupper]
  exact (mul_le_mul_iff_left₀ hkpow).mp he

end Erdos571.CommonNeighbor
