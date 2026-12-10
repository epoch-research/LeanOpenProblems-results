import Submission.CommonNeighborLocal
import Submission.TreeCutOrientation

/-!
# Ordinary, individually oriented P2 tails

`P2` is the ordinary three-vertex star (a two-edge path), with middle `none`
and distinct endpoint roles `some false`, `some true`. Its probability is the
existing normalized stationary oriented tree law. We prove, rather than assume,
its equality with the stationary average of `localTail`.
-/

noncomputable section
open scoped Classical

namespace Erdos571.CommonNeighbor
open Finset SimpleGraph StationaryTree TreeCut

/-- The ordinary two-edge path, not a folded or shadow source. -/
abbrev P2 : SimpleGraph (Option Bool) := starGraph none

lemma P2_isTree : P2.IsTree := isTree_starGraph none

abbrev P2Color (c : Bool) : Option Bool → Bool := Option.elim' c (fun _ => !c)

lemma P2Color_proper (c : Bool) : ProperColor P2 (P2Color c) := by
  rintro (_ | a) (_ | b) hab
  · exact (P2.irrefl hab).elim
  · cases c <;> simp [P2Color]
  · cases c <;> simp [P2Color]
  · simp [P2, starGraph_adj] at hab

/-- Parameterize the actual three source coordinates by a triple. -/
def p2AssignmentEquiv (V : Type*) : (Option Bool → V) ≃ V × V × V where
  toFun f := (f none, f (some false), f (some true))
  invFun p := fun w => match w with
    | none => p.1
    | some false => p.2.1
    | some true => p.2.2
  left_inv f := by funext w; cases w with
                  | none => rfl
                  | some b => cases b <;> rfl
  right_inv p := by rcases p with ⟨v,x,y⟩; rfl

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
lemma P2_isHom_iff (f : Option Bool → V) :
    IsHom G P2 f ↔ G.Adj (f none) (f (some false)) ∧ G.Adj (f none) (f (some true)) := by
  constructor
  · intro hh
    exact ⟨hh (by simp [P2]), hh (by simp [P2])⟩
  · rintro ⟨h0, h1⟩ (_ | a) (_ | b) hab
    · exact (P2.irrefl hab).elim
    · cases b <;> assumption
    · cases a
      · exact h0.symm
      · exact h1.symm
    · simp [P2, starGraph_adj] at hab

omit [Fintype V] [DecidableRel G.Adj] in
lemma P2_injective_iff (f : Option Bool → V) (hh : IsHom G P2 f) :
    Function.Injective f ↔ f (some false) ≠ f (some true) := by
  have h0 := ((P2_isHom_iff G f).mp hh).1.ne
  have h1 := ((P2_isHom_iff G f).mp hh).2.ne
  constructor
  · intro hf he
    have := hf he
    cases this
  · intro h01
    rintro (_ | a) (_ | b) he
    · rfl
    · cases b <;> simp_all
    · cases a <;> simp_all
    · cases a <;> cases b <;> simp_all

lemma P2_weight (hG : ∀ v, 0 < G.degree v) (f : Option Bool → V) :
    weight G P2 f = if G.Adj (f none) (f (some false)) ∧ G.Adj (f none) (f (some true))
      then pi G (f none) / (G.degree (f none) : ℝ)^2 else 0 := by
  by_cases hh : IsHom G P2 f
  · rw [if_pos ((P2_isHom_iff G f).mp hh), weight_of_hom G hh]
    have hk : (G.degree (f none) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hG (f none)))
    simp only [P2, Fintype.prod_option, Fintype.prod_bool]
    rw [degree_starGraph_center, degree_starGraph_of_ne_center (by simp : some true ≠ (none : Option Bool)),
      degree_starGraph_of_ne_center (by simp : some false ≠ (none : Option Bool))]
    norm_num [StationaryTree.pi]
    field_simp
  · rw [weight_of_not_hom G hh, if_neg (fun he => hh ((P2_isHom_iff G f).mpr he))]

/-- Sum over actual neighbours, with arbitrary observables. -/
lemma sum_neighbor (v : V) (F : V → ℝ) :
    (∑ x : Neighbor G v, F x.val) = ∑ x : V, if G.Adj v x then F x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) F).symm

lemma localTail_eq_pairs (L : ℕ) (v : V) :
    localTail G L v = ∑ x : V, ∑ y : V,
      if G.Adj v x ∧ G.Adj v y ∧ Heavy G L x y then 1/(G.degree v : ℝ)^2 else 0 := by
  have he : localTail G L v = ∑ x : Neighbor G v, ∑ y : Neighbor G v,
      if Heavy G L x.val y.val then 1/(G.degree v : ℝ)^2 else 0 := by
    unfold localTail relationDensity column
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      card_neighbor, Finset.sum_div, ite_div, zero_div]
    rw [Finset.sum_comm]
  rw [he]
  have hrow (x : V) : (∑ y : Neighbor G v, if Heavy G L x y.val
      then 1/(G.degree v : ℝ)^2 else 0) = ∑ y : V,
      if G.Adj v y then (if Heavy G L x y then 1/(G.degree v : ℝ)^2 else 0) else 0 :=
    sum_neighbor G v (fun y => if Heavy G L x y then 1/(G.degree v : ℝ)^2 else 0)
  simp_rw [hrow]
  rw [sum_neighbor G v (fun x => ∑ y : V,
    if G.Adj v y then (if Heavy G L x y then 1/(G.degree v : ℝ)^2 else 0) else 0)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : G.Adj v x
  · rw [if_pos hx]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : G.Adj v y <;> by_cases hh : Heavy G L x y <;> simp [hx, hy, hh]
  · simp [hx]

/-- The unconditioned injective-heavy event under the normalized prescribed
orientation. It is NOT renormalized after imposing injectivity. -/
def P2Tail (side : V → Bool) (c : Bool) (L : ℕ) : ℝ :=
  orientedProb G P2 side (P2Color c) (fun f => Function.Injective f ∧
    L ≤ codegree G (f (some false)) (f (some true)))

lemma P2Tail_nonneg (side : V → Bool) (c : Bool) (L : ℕ) : 0 ≤ P2Tail G side c L :=
  orientedProb_nonneg _ _ _ _ _

/-- Exact stationary disintegration of the ordinary P2 event, in either one
specified orientation. The factor two comes solely from conditioning on the
middle colour. -/
theorem P2Tail_eq_average (hG : ∀ v, 0 < G.degree v) (side : V → Bool)
    (hside : ProperColor G side) (c : Bool) (L : ℕ) :
    P2Tail G side c L = ∑ v : V,
      (if side v = c then 2 * pi G v else 0) * localTail G L v := by
  have hpoint (f : Option Bool → V) :
      (if Function.Injective f ∧ L ≤ codegree G (f (some false)) (f (some true)) then
        orientedWeight G P2 side (P2Color c) f else 0) =
      (if side (f none) = c then 2*pi G (f none) else 0) *
        (if G.Adj (f none) (f (some false)) ∧ G.Adj (f none) (f (some true)) ∧
          Heavy G L (f (some false)) (f (some true)) then 1/(G.degree (f none) : ℝ)^2 else 0) := by
    rw [orientedWeight_eq_anchor G P2_isTree.connected side (P2Color c) hside (P2Color_proper c) none]
    unfold anchorWeight
    rw [P2_weight G hG]
    dsimp only [P2Color, Option.elim']
    by_cases hh : IsHom G P2 f
    · have he := (P2_isHom_iff G f).mp hh
      simp only [P2_injective_iff G f hh]
      by_cases hc : side (f none) = c <;>
        simp [hc, he.1, he.2, Heavy, div_eq_mul_inv, mul_assoc]
    · have he : ¬ (G.Adj (f none) (f (some false)) ∧ G.Adj (f none) (f (some true))) :=
        fun he => hh ((P2_isHom_iff G f).mpr he)
      have he' : ¬ (G.Adj (f none) (f (some false)) ∧ G.Adj (f none) (f (some true)) ∧
          Heavy G L (f (some false)) (f (some true))) := fun h => he ⟨h.1, h.2.1⟩
      simp [he, he']
  unfold P2Tail orientedProb eventMass
  trans ∑ f : Option Bool → V,
    (if side (f none) = c then 2*pi G (f none) else 0) *
      (if G.Adj (f none) (f (some false)) ∧ G.Adj (f none) (f (some true)) ∧
        Heavy G L (f (some false)) (f (some true)) then 1/(G.degree (f none) : ℝ)^2 else 0)
  · apply Finset.sum_congr
    · ext f; simp
    · intro f _
      convert hpoint f using 1
      congr 1
  · rw [← (p2AssignmentEquiv V).symm.sum_comp]
    simp only [Fintype.sum_prod_type, p2AssignmentEquiv, Equiv.coe_fn_symm_mk]
    apply Finset.sum_congr rfl
    intro v _
    rw [localTail_eq_pairs]
    simp only [Finset.mul_sum]
    congr 3

namespace LeafCore
variable {A B R : Type*} {m : ℕ}
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable (P : LeafCore A B R m)

/-- The exact target-only P2 pruning bound, for one prescribed orientation.
The host may be irregular or disconnected. Its source is the ordinary P2.
Only absence of the same target power in this orientation is needed. -/
theorem P2Tail_pow_le [Nonempty V] (side : V → Bool) (hside : ProperColor G side)
    (c : Bool) (t L : ℕ) (hL : P.threshold t < L) {d K : ℝ}
    (hd : (Fintype.card A : ℝ) ≤ d) (hK : 1 ≤ K)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (hmax : ∀ v, (G.degree v : ℝ) ≤ K*d)
    (hfree : P.OrientedFree G side t c) :
    P2Tail G side c L ^ Fintype.card A ≤ P.pruningBound t d K L := by
  have hdpos : 0 < d := lt_of_lt_of_le (by exact_mod_cast (Fintype.card_pos (α := A))) hd
  have hG : ∀ v, 0 < G.degree v := fun v => by exact_mod_cast (hdpos.trans_le (hmin v))
  let w : V → ℝ := fun v => if side v = c then 2*pi G v else 0
  have hw : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ w v := by
    intro v _; dsimp [w]; split_ifs <;> positivity [pi_nonneg G v]
  have hsum : (∑ v : V, w v) = 1 := by
    simpa only [eventMass, w] using sum_two_pi_color G hG side hside c
  have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ w (localTail G L)
    hw hsum (fun v _ => localTail_nonneg G L v) (Fintype.card A)
  rw [P2Tail_eq_average G hG side hside]
  apply hj.trans
  calc
    (∑ v : V, w v * localTail G L v ^ Fintype.card A) ≤
        ∑ v : V, w v * P.pruningBound t d K L := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hc : side v = c
      · apply mul_le_mul_of_nonneg_left _ (hw v (Finset.mem_univ v))
        apply P.localTail_pow_le G side hside t L hL hdpos (by linarith) hmin hmax v
        rwa [hc]
      · simp [w, hc]
    _ = P.pruningBound t d K L := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Under actual unoriented target-power freeness the bound holds separately
for BOTH prescribed middle colours. No source is recoloured inside a sample. -/
theorem P2Tail_pow_le_of_free [Nonempty V] (side : V → Bool) (hside : ProperColor G side)
    (t L : ℕ) (hL : P.threshold t < L) {d K : ℝ}
    (hd : (Fintype.card A : ℝ) ≤ d) (hK : 1 ≤ K)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (hmax : ∀ v, (G.degree v : ℝ) ≤ K*d)
    (hfree : (RootedGraph.power P.target (Fin t)).Free G) (c : Bool) :
    P2Tail G side c L ^ Fintype.card A ≤ P.pruningBound t d K L :=
  P.P2Tail_pow_le G side hside c t L hL hd hK hmin hmax
    (P.orientedFree_of_free G side t c hfree)

end LeafCore
end Erdos571.CommonNeighbor
