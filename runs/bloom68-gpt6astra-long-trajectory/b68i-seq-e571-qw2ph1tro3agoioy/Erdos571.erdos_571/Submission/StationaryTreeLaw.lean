import Submission.StationaryTreeMarkov
import Submission.StationaryTreeFinite

/-!
# The stationary homomorphism law of a finite tree

The law is defined without choosing a root. On graph homomorphisms its atom
is `volume G⁻¹ * ∏ v, deg_G(φ v) ^ (1 - deg_T(v))`, with **integer**
exponents; on other assignments it is zero. Leaf factorization proves both
normalization and its equality with every rooted growth law.
-/

noncomputable section

open scoped Classical

namespace Erdos571.StationaryTree

open Finset SimpleGraph

universe u

variable {W : Type u} {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An unbundled graph homomorphism. -/
def IsHom (T : SimpleGraph W) (φ : W → V) : Prop :=
  ∀ ⦃v w⦄, T.Adj v w → G.Adj (φ v) (φ w)

omit [Fintype V] [DecidableRel G.Adj] in
lemma isHom_iff (T : SimpleGraph W) (φ : W → V) :
    IsHom G T φ ↔ ∃ f : T →g G, (f : W → V) = φ := by
  constructor
  · intro h
    exact ⟨⟨φ, fun {a b} hab => h hab⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    exact fun {a b} hab => f.map_rel hab

/-- The root-free degree product. -/
def degreeProduct [Fintype W] (T : SimpleGraph W) (φ : W → V) : ℝ :=
  ∏ v : W, (G.degree (φ v) : ℝ) ^ (1 - (T.degree v : ℤ))

/-- The degree formula agrees with any supplied decidability instance on the source. -/
lemma degreeProduct_eq [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj] (φ : W → V) :
    degreeProduct G T φ = ∏ v : W, (G.degree (φ v) : ℝ) ^ (1 - (T.degree v : ℤ)) := by
  unfold degreeProduct
  simp only [degree_eq_natCard]

/-- Probability weight of an assignment, zero unless it is a homomorphism. -/
def weight [Fintype W] (T : SimpleGraph W) (φ : W → V) : ℝ :=
  if IsHom G T φ then (volume G)⁻¹ * degreeProduct G T φ else 0

lemma weight_of_hom [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj]
    {φ : W → V} (h : IsHom G T φ) :
    weight G T φ = (volume G)⁻¹ *
      ∏ v, (G.degree (φ v) : ℝ) ^ (1 - (T.degree v : ℤ)) := by
  rw [weight, if_pos h, degreeProduct_eq]

lemma weight_of_not_hom [Fintype W] {T : SimpleGraph W} {φ : W → V}
    (h : ¬IsHom G T φ) : weight G T φ = 0 := if_neg h

lemma weight_nonneg [Fintype W] (T : SimpleGraph W) (φ : W → V) : 0 ≤ weight G T φ := by
  unfold weight degreeProduct
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (volume_nonneg G))
      (Finset.prod_nonneg fun _ _ => zpow_nonneg (Nat.cast_nonneg _) _)
  · exact le_rfl

lemma weight_pos_iff [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    [Fintype W] (T : SimpleGraph W) (φ : W → V) :
    0 < weight G T φ ↔ IsHom G T φ := by
  by_cases h : IsHom G T φ
  · rw [weight_of_hom G h]
    exact iff_of_true (mul_pos (inv_pos.mpr (volume_pos G hG))
      (Finset.prod_pos fun v _ => zpow_pos (by exact_mod_cast hG (φ v)) _)) h
  · simp [weight, h]

lemma weight_singleton [Fintype W] [Subsingleton W] (T : SimpleGraph W)
    (φ : W → V) (r : W) : weight G T φ = pi G (φ r) := by
  have hhom : IsHom G T φ := fun {v w} h => (h.ne (Subsingleton.elim v w)).elim
  rw [weight_of_hom G hhom, Fintype.prod_subsingleton _ r]
  simp [pi, div_eq_mul_inv, mul_comm]

omit [Fintype V] [DecidableRel G.Adj] in
lemma isHom_leaf {T : SimpleGraph W} {v p : W} (h : Leaf T v p) (φ : W → V) :
    IsHom G T φ ↔ IsHom G (prune T v) (fun w => φ w.val) ∧ G.Adj (φ p) (φ v) := by
  constructor
  · intro hf
    exact ⟨fun {a b} hab => hf hab, hf h.adj.symm⟩
  · rintro ⟨hf, he⟩ a b hab
    by_cases ha : a = v
    · subst a
      have hb : b = p := (h b).mp hab
      simpa [hb] using he.symm
    · by_cases hb : b = v
      · subst b
        have hap : a = p := (h a).mp hab.symm
        simpa [hap] using he
      · exact hf (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) hab

lemma degreeProduct_leaf (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} {v p : W} (h : Leaf T v p) (φ : W → V) :
    degreeProduct G T φ = degreeProduct G (prune T v) (fun w => φ w.val) *
      (G.degree (φ p) : ℝ)⁻¹ := by
  unfold degreeProduct
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ v]
  simp only [h.degree, Nat.cast_one, sub_self, zpow_zero, one_mul]
  let p' : Without v := ⟨p, h.ne.symm⟩
  have hp' (w : Without v) : w.val = p ↔ w = p' := by
    simp [p', Subtype.ext_iff]
  have hpoint (w : Without v) :
      (G.degree (φ w.val) : ℝ) ^ (1 - (T.degree w.val : ℤ)) =
      (G.degree (φ w.val) : ℝ) ^ (1 - ((prune T v).degree w : ℤ)) *
        (if w = p' then (G.degree (φ p) : ℝ)⁻¹ else 1) := by
    rw [h.degree_prune w]
    by_cases hw : w.val = p
    · rw [if_pos hw, if_pos ((hp' w).mp hw), Nat.cast_add, Nat.cast_one]
      rw [show (1 - (((prune T v).degree w : ℤ) + 1)) =
        (1 - ((prune T v).degree w : ℤ)) + (-1) by omega]
      rw [zpow_add₀ (by exact_mod_cast ne_of_gt (hG (φ w.val))), zpow_neg_one, hw]
    · rw [if_neg hw, if_neg (fun he => hw ((hp' w).mpr he))]
      simp
  simp_rw [hpoint]
  rw [Finset.prod_mul_distrib]
  simp

/-- The fundamental tree-walk factorization at a leaf. -/
lemma weight_leaf (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} {v p : W} (h : Leaf T v p) (φ : W → V) :
    weight G T φ = weight G (prune T v) (fun w => φ w.val) *
      transition G (φ p) (φ v) := by
  unfold weight
  rw [isHom_leaf G h, degreeProduct_leaf G hG h]
  by_cases hf : IsHom G (prune T v) (fun w => φ w.val) <;>
    by_cases he : G.Adj (φ p) (φ v) <;> simp [hf, he, transition, mul_assoc]

lemma weight_extend (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} {v p : W} (h : Leaf T v p) (a : V) (ψ : Without v → V) :
    weight G T (extend v a ψ) = weight G (prune T v) ψ *
      transition G (ψ ⟨p, h.ne.symm⟩) a := by
  rw [weight_leaf G hG h]
  simp only [extend_restrict, extend_at, extend_other v a ψ ⟨p, h.ne.symm⟩]

lemma sum_weight_extend (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} {v p : W} (h : Leaf T v p) (ψ : Without v → V) :
    ∑ a : V, weight G T (extend v a ψ) = weight G (prune T v) ψ := by
  simp_rw [weight_extend G hG h]
  rw [← Finset.mul_sum, sum_transition G hG, mul_one]

/-- Integrating out a leaf preserves every observable on the remaining tree. -/
lemma sum_weight_restrict_leaf (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} {v p : W} (h : Leaf T v p) (F : (Without v → V) → ℝ) :
    ∑ φ, weight G T φ * F (fun w => φ w.val) =
      ∑ ψ, weight G (prune T v) ψ * F ψ := by
  rw [sum_assignments v]
  simp only [extend_restrict]
  simp_rw [← Finset.sum_mul, sum_weight_extend G hG h]

/-- The degree-formula weights sum to one on every finite tree. -/
theorem sum_weight_canonical [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) : ∑ φ : W → V, weight G T φ = 1 := by
  apply tree_leaf_induction (fun {W} _ T => ∑ φ : W → V, weight G T φ = 1) ?_ ?_ hT
  · intro W _ _ _ T
    let : Unique W := uniqueOfSubsingleton (Classical.choice (inferInstance : Nonempty W))
    simp_rw [weight_singleton G T _ (default : W)]
    exact ((Equiv.funUnique W V).sum_comp (pi G)).trans (sum_pi G hG)
  · intro W _ T _ v p h ih
    rw [sum_assignments v]
    simp_rw [sum_weight_extend G hG h]
    convert ih using 2; (ext φ; simp)

/-- Normalization with any finite enumeration of the assignment space. -/
theorem sum_weight [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    [Fintype (W → V)] {T : SimpleGraph W} (hT : T.IsTree) :
    ∑ φ : W → V, weight G T φ = 1 := by
  convert sum_weight_canonical G hG hT using 2
  ext φ
  simp

/-- An arbitrary real observable at any one source vertex has stationary expectation. -/
theorem sum_weight_vertex_canonical [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (r : W) (f : V → ℝ) :
    ∑ φ, weight G T φ * f (φ r) = ∑ a, pi G a * f a := by
  apply tree_leaf_induction
    (fun {W} _ T => ∀ r : W, ∀ f : V → ℝ,
      ∑ φ, weight G T φ * f (φ r) = ∑ a, pi G a * f a) ?_ ?_ hT r f
  · intro W _ _ _ T r f
    let : Unique W := uniqueOfSubsingleton r
    simp_rw [weight_singleton G T _ r]
    exact (Equiv.funUnique W V).sum_comp (fun a => pi G a * f a)
  · intro W _ T _ v p h ih r f
    by_cases hr : r = v
    · subst r
      rw [sum_assignments v, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [weight_extend G hG h, extend_at, ← Finset.sum_mul]
      have hi : (∑ ψ : Without v → V, weight G (prune T v) ψ *
          transition G (ψ ⟨p, h.ne.symm⟩) a) = pi G a := by
        convert (ih ⟨p, h.ne.symm⟩ (fun z => transition G z a)).trans
          (stationary G hG a) using 2; (ext φ; simp)
      rw [hi]
    · have he := sum_weight_restrict_leaf G hG h (fun ψ => f (ψ ⟨r, hr⟩))
      have hi : (∑ ψ : Without v → V, weight G (prune T v) ψ * f (ψ ⟨r, hr⟩)) =
          ∑ a, pi G a * f a := by
        convert ih ⟨r, hr⟩ f using 2; (ext ψ; simp)
      exact he.trans hi

/-- Vertex expectation with any finite enumeration of the assignment space. -/
theorem sum_weight_vertex [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    [Fintype (W → V)] {T : SimpleGraph W} (hT : T.IsTree) (r : W) (f : V → ℝ) :
    ∑ φ, weight G T φ * f (φ r) = ∑ a, pi G a * f a := by
  convert sum_weight_vertex_canonical G hG hT r f using 2
  ext φ
  simp

/-- In particular every source vertex has marginal `pi`. -/
theorem vertex_marginal [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    [Fintype (W → V)] {T : SimpleGraph W} (hT : T.IsTree) (r : W) (a : V) :
    (∑ φ : W → V, if φ r = a then weight G T φ else 0) = pi G a := by
  have h := sum_weight_vertex G hG hT r (fun b => if b = a then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h

/-- A rooted growth law: start with `pi` and attach each new leaf using `transition`. -/
def Growth.law (G : SimpleGraph V) [DecidableRel G.Adj] {W : Type u}
    {T : SimpleGraph W} {r : W} (g : Growth T r) (φ : W → V) : ℝ :=
  match g with
  | .singleton r _ => pi G (φ r)
  | @Growth.leaf _ _ v p _ _ old =>
      Growth.law G old (fun w => φ w.val) * transition G (φ p) (φ v)

/-- Every growth construction, and hence every choice of root, has the same law. -/
theorem Growth.law_eq_weight (hG : ∀ v, 0 < G.degree v) {W : Type u}
    {T : SimpleGraph W} {r : W} (g : Growth T r) :
    ∀ [Fintype W] (φ : W → V), Growth.law G g φ = weight G T φ := by
  induction g with
  | singleton r hr =>
    intro _ φ
    let : Subsingleton _ := ⟨fun a b => (hr a).trans (hr b).symm⟩
    exact (weight_singleton G _ φ r).symm
  | @leaf W T v p h r old ih =>
    intro _ φ
    rw [Growth.law, ih, weight_leaf G hG h]

/-- Root independence, comparing arbitrary growth orders at arbitrary roots. -/
theorem root_independent (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} {r s : W} (gr : Growth T r) (gs : Growth T s) (φ : W → V) :
    Growth.law G gr φ = Growth.law G gs φ := by
  rw [Growth.law_eq_weight G hG, Growth.law_eq_weight G hG]

/-- The requested formula on bundled homomorphisms, with the edge-count denominator. -/
theorem hom_weight_formula [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj] (f : T →g G) :
    weight G T f = (2 * (G.edgeFinset.card : ℝ))⁻¹ *
      ∏ v, (G.degree (f v) : ℝ) ^ (1 - (T.degree v : ℤ)) := by
  rw [weight_of_hom G (fun {a b} hab => f.map_rel hab), volume_eq_twice_edges]

/-- Choose a combinatorial growth order at a specified root of an ordinary tree.
Every choice gives the same law, as `rootedLaw_eq_weight` proves. -/
def rootedLaw [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (r : W) (φ : W → V) : ℝ :=
  Growth.law G (Classical.choice (exists_growth hT r)) φ

theorem rootedLaw_eq_weight (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (r : W) (φ : W → V) :
    rootedLaw G hT r φ = weight G T φ :=
  Growth.law_eq_weight G hG _ φ

theorem rootedLaw_root_independent (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (r s : W) (φ : W → V) :
    rootedLaw G hT r φ = rootedLaw G hT s φ := by
  rw [rootedLaw_eq_weight G hG, rootedLaw_eq_weight G hG]

theorem rootedLaw_formula (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (r : W) (f : T →g G) :
    rootedLaw G hT r f = (2 * (G.edgeFinset.card : ℝ))⁻¹ *
      ∏ v, (G.degree (f v) : ℝ) ^ (1 - (T.degree v : ℤ)) := by
  rw [rootedLaw_eq_weight G hG, hom_weight_formula]

theorem sum_rootedLaw [Nonempty V] (hG : ∀ v, 0 < G.degree v) [Fintype W]
    [Fintype (W → V)] {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    ∑ φ : W → V, rootedLaw G hT r φ = 1 := by
  simp_rw [rootedLaw_eq_weight G hG]
  exact sum_weight G hG hT

end Erdos571.StationaryTree
