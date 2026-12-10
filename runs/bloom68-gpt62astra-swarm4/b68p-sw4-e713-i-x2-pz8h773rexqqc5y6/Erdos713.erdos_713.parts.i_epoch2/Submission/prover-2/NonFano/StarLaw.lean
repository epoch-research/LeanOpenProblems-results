import Submission.NonFano.StarLawEvents

/-! # Marginals and support of the finite iid star law

All leaf slots (red included) are exchangeable given the center. The marginal
for **two distinct slots** involves the full codegree, also when the requested
values coincide. There is no independence assertion for leaves in the same star.
-/
namespace NonFano.StarTest
open Finset
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {r b : ℕ}

/-- The center and a single specified leaf before summing out the center. -/
theorem root_mul_leaf (z x : V) :
    rootWt G z * leafWt G z x = if G.Adj z x then (G.degree z : ℝ) / Z G else 0 := by
  by_cases h : G.Adj z x
  · have hd : (G.degree z : ℝ) ≠ 0 := by exact_mod_cast h.degree_pos_left.ne'
    simp [rootWt, leafWt, h, div_eq_mul_inv, sq, mul_right_comm, mul_assoc, hd]
  · simp [leafWt, h]

/-- Two independent neighbors of the degree-square-biased center. -/
theorem sum_root_mul_leaf_mul_leaf (x y : V) :
    (∑ z, rootWt G z * leafWt G z x * leafWt G z y) = (ThickUI.codeg G x y : ℝ) / Z G := by
  classical
  have hc : univ.filter (fun z => G.Adj z x ∧ G.Adj z y) =
      G.neighborFinset x ∩ G.neighborFinset y := by ext z; simp [G.adj_comm z]
  calc
    _ = ∑ z, if G.Adj z x ∧ G.Adj z y then (Z G)⁻¹ else 0 := by
      apply sum_congr rfl; intro z _; rw [root_mul_leaf G]; unfold leafWt
      by_cases hx : G.Adj z x <;> by_cases hy : G.Adj z y <;> simp [hx, hy]
      have hd : (G.degree z : ℝ) ≠ 0 := by exact_mod_cast hx.degree_pos_left.ne'
      rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hd, one_mul]
    _ = _ := by simp only [← sum_filter, hc, sum_const, nsmul_eq_mul, ThickUI.codeg, div_eq_mul_inv]

theorem probStar_two_leaf {p q : Option (Fin b)} (hpq : p ≠ q) (x y : V) :
    probStar G (fun s : Star b V => s.leaf p = x ∧ s.leaf q = y) = (ThickUI.codeg G x y : ℝ) / Z G := by
  rw [probStar_slice G (fun _ f => f p = x ∧ f q = y), ← sum_root_mul_leaf_mul_leaf G]
  apply sum_congr rfl; intro z _; by_cases hz : 0 < G.degree z
  · rw [mass_pi_two (fun _ => leafWt G z) (fun _ => sum_leafWt G z hz) hpq (· = x) (· = y)]
    simp [mass, sum_filter, mul_assoc]
  · simp [rootWt, Nat.eq_zero_of_not_pos hz]

theorem probStar_leaf (p : Option (Fin b)) (x : V) :
    probStar G (fun s : Star b V => s.leaf p = x) = (∑ z ∈ G.neighborFinset x, (G.degree z : ℝ)) / Z G := by
  classical
  rw [probStar_slice G (fun _ f => f p = x)]
  calc
    _ = ∑ z, rootWt G z * leafWt G z x := by
      apply sum_congr rfl; intro z _; by_cases hz : 0 < G.degree z
      · rw [mass_pi_one (fun _ => leafWt G z) (fun _ => sum_leafWt G z hz) p (· = x)]
        simp [mass, sum_filter]
      · simp [rootWt, Nat.eq_zero_of_not_pos hz]
    _ = _ := by
      have hc : univ.filter (fun z => G.Adj z x) = G.neighborFinset x := by ext z; simp [G.adj_comm z]
      simp only [root_mul_leaf, ← sum_filter, hc, sum_div]

theorem probStar_leaf_le (p : Option (Fin b)) (v : V) :
    probStar G (fun s : Star b V => s.leaf p = v) ≤ (G.maxDegree : ℝ)^2 / Z G := by
  rw [probStar_leaf]; apply div_le_div_of_nonneg_right _ (Z_nonneg G)
  calc
    _ ≤ ∑ _z ∈ G.neighborFinset v, (G.maxDegree : ℝ) := sum_le_sum fun z _ => by exact_mod_cast G.degree_le_maxDegree z
    _ = (G.degree v : ℝ) * G.maxDegree := by simp
    _ ≤ _ := by rw [sq]; gcongr; exact_mod_cast G.degree_le_maxDegree v

/-- A center or one of its leaves, in the same encoding as `slot`. -/
def Star.atSlot (s : Star b V) : Option (Option (Fin b)) → V := Option.elim' s.center s.leaf

theorem slot_eq_atSlot (a : Sample r b V) (p : Slot r b) : slot a p = (a p.1).atSlot p.2 := rfl

theorem probStar_slot_le (p : Option (Option (Fin b))) (v : V) :
    probStar G (fun s : Star b V => s.atSlot p = v) ≤ (G.maxDegree : ℝ)^2 / Z G := by
  cases p with
  | none =>
    change probStar G (fun s : Star b V => s.center = v) ≤ _
    rw [probStar_center, rootWt]; apply div_le_div_of_nonneg_right _ (Z_nonneg G)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast G.degree_le_maxDegree v) 2
  | some j => exact probStar_leaf_le G j v

theorem probStar_center_leaf (p : Option (Fin b)) (c v : V) :
    probStar G (fun s : Star b V => s.center = c ∧ s.leaf p = v) = rootWt G c * leafWt G c v := by
  classical
  rw [probStar_slice G (fun y f => y = c ∧ f p = v)]
  calc
    _ = ∑ y : V, if y = c then rootWt G c *
        mass (fun f : Option (Fin b) → V => ∏ q, leafWt G c (f q)) (fun f => f p = v) else 0 := by
      apply sum_congr rfl; intro y _; by_cases h : y = c
      · subst y; simp
      · simp [h, mass]
    _ = _ := by
      rw [sum_ite_eq' univ c]; simp only [mem_univ, if_true]
      by_cases hc : 0 < G.degree c
      · rw [mass_pi_one (fun _ => leafWt G c) (fun _ => sum_leafWt G c hc) p (· = v)]
        simp [mass, sum_filter]
      · simp [rootWt, Nat.eq_zero_of_not_pos hc]

open scoped Classical in
/-- Exact same-group pair law for an arbitrary test (including a diagonal test). -/
theorem probStar_two_leaf_event {p q : Option (Fin b)} (hpq : p ≠ q) (P : V → V → Prop) :
    probStar G (fun s => P (s.leaf p) (s.leaf q)) =
    ∑ t : V × V with P t.1 t.2, (ThickUI.codeg G t.1 t.2 : ℝ) / Z G := by
  rw [show probStar G (fun s => P (s.leaf p) (s.leaf q)) = _ from
    mass_map (starWt G) (fun s => (s.leaf p, s.leaf q)) (fun t => P t.1 t.2)]
  apply sum_congr rfl; intro t _; simp only [Prod.ext_iff]; exact probStar_two_leaf G hpq t.1 t.2

theorem prob_same_group_two_leaf (hZ : 0 < Z G) (i : Fin r) {p q : Option (Fin b)} (hpq : p ≠ q) (x y : V) :
    prob G (fun a : Sample r b V => branch a (i,p) = x ∧ branch a (i,q) = y) =
      (ThickUI.codeg G x y : ℝ) / Z G :=
  (prob_one G hZ i (fun s => s.leaf p = x ∧ s.leaf q = y)).trans (probStar_two_leaf G hpq x y)

theorem prob_slot_le (hZ : 0 < Z G) (p : Slot r b) (v : V) :
    prob G (fun a => slot a p = v) ≤ (G.maxDegree : ℝ)^2 / Z G := by
  rw [show (fun a : Sample r b V => slot a p = v) = (fun a => (a p.1).atSlot p.2 = v) from rfl,
    prob_one G hZ p.1 (fun s => s.atSlot p.2 = v)]
  exact probStar_slot_le G p.2 v

/-- On positive weight, every displayed center-leaf edge really exists. -/
theorem sampleWt_pos_incident {a : Sample r b V} (ha : 0 < sampleWt G a) (p : Branch r b) :
    G.Adj (a p.1).center (branch a p) := by
  classical
  have hs : starWt G (a p.1) ≠ 0 := prod_ne_zero_iff.mp ha.ne' _ (mem_univ _)
  rw [starWt_eq_prod_leaf] at hs
  have hl := prod_ne_zero_iff.mp (right_ne_zero_of_mul hs) p.2 (mem_univ _)
  by_contra h; exact hl (if_neg h)

theorem starWt_pos_iff_incident (hZ : 0 < Z G) (s : Star b V) :
    0 < starWt G s ↔ ∀ p, G.Adj s.center (s.leaf p) := by
  classical
  rw [starWt_eq_prod_leaf]; constructor
  · intro h p; have hl := prod_ne_zero_iff.mp (right_ne_zero_of_mul h.ne') p (mem_univ _)
    by_contra hn; exact hl (if_neg hn)
  · intro h
    have hd : 0 < (G.degree s.center : ℝ) := by exact_mod_cast (h none).degree_pos_left
    apply mul_pos (div_pos (sq_pos_of_pos hd) hZ); apply prod_pos; intro p _
    rw [leafWt, if_pos (h p)]; exact inv_pos.mpr hd

theorem sampleWt_pos_iff_incident (hZ : 0 < Z G) (a : Sample r b V) :
    0 < sampleWt G a ↔ ∀ p : Branch r b, G.Adj (a p.1).center (branch a p) := by
  refine ⟨fun h => sampleWt_pos_incident G h, fun h => prod_pos (fun i _ => ?_)⟩
  exact (starWt_pos_iff_incident G hZ (a i)).mpr (fun q => h (i,q))

theorem prob_nonneg (P : Sample r b V → Prop) : 0 ≤ prob G P := sum_nonneg fun _ _ => sampleWt_nonneg ..
theorem probStar_nonneg (P : Star b V → Prop) : 0 ≤ probStar G P := sum_nonneg fun _ _ => starWt_nonneg ..
theorem probStar_mono {P Q : Star b V → Prop} (h : ∀ s, P s → Q s) : probStar G P ≤ probStar G Q :=
  mass_mono _ (starWt_nonneg G) h

theorem probStar_exists_le {ι : Type*} [Fintype ι] (P : ι → Star b V → Prop) :
    probStar G (fun s => ∃ i, P i s) ≤ ∑ i, probStar G (P i) := mass_exists_le _ (starWt_nonneg G) P

theorem exists_of_probStar_pos {P : Star b V → Prop} (h : 0 < probStar G P) : ∃ s, P s ∧ 0 < starWt G s :=
  exists_of_mass_pos _ h

/-- A useful endpoint of a union bound: discard a bad event of smaller mass. -/
theorem exists_good_of_prob_lt {P B : Sample r b V → Prop} (h : prob G B < prob G P) :
    ∃ a, P a ∧ ¬ B a ∧ 0 < sampleWt G a := by
  by_contra! hn
  apply h.not_ge; classical
  simp only [prob, sum_filter]; apply sum_le_sum; intro a _
  by_cases hp : P a <;> by_cases hb : B a <;> simp [hp, hb, sampleWt_nonneg, hn]

end NonFano.StarTest
