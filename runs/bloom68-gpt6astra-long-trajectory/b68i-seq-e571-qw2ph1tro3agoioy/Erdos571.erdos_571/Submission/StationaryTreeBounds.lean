import Submission.StationaryTreeProbability

/-!
# Collision and full-atom bounds

Distinct source positions collide with probability at most `1 / d`; the
union bound uses unordered source pairs and therefore has constant
`choose |V(T)| 2`, not the number of ordered pairs.

The full-tree atom bound has an explicit hypothesis that the source has
at least one edge. Singleton weights are `pi`, not uniform vertex weights.
-/

noncomputable section

open scoped Classical

namespace Erdos571.StationaryTree

open Finset SimpleGraph

universe u

variable {W : Type u} {V : Type*} [Fintype V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma collision_leaf_le_inv (hG : ∀ v, 0 < G.degree v) {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) {v p : W} (h : Leaf T v p)
    (b : W) (hb : b ≠ v) : prob G T (fun φ => φ v = φ b) ≤ d⁻¹ := by
  have heq : prob G T (fun φ => φ v = φ b) =
      ∑ ψ : Without v → V, weight G (prune T v) ψ *
        transition G (ψ ⟨p, h.ne.symm⟩) (ψ ⟨b, hb⟩) := by
    unfold prob eventMass
    rw [sum_assignments v]
    apply Finset.sum_congr rfl
    intro ψ _
    simp only [extend_at, extend_other v _ ψ ⟨b, hb⟩, weight_extend G hG h]
    simp
  rw [heq]
  calc
    _ ≤ ∑ ψ : Without v → V, weight G (prune T v) ψ * d⁻¹ :=
      Finset.sum_le_sum fun ψ _ => mul_le_mul_of_nonneg_left
        (transition_le_inv G hd hmin _ _) (weight_nonneg G _ ψ)
    _ = d⁻¹ := by
      rw [← Finset.sum_mul]
      have hs : (∑ ψ : Without v → V, weight G (prune T v) ψ) = 1 := by
        exact sum_weight G hG (h.isTree_prune hT)
      rw [hs, one_mul]

/-- Any two distinct source coordinates collide with probability at most `1/d`. -/
theorem collision_pair_le_inv (hG : ∀ v, 0 < G.degree v) {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (a b : W) (hab : a ≠ b) :
    prob G T (fun φ => φ a = φ b) ≤ d⁻¹ := by
  apply tree_leaf_induction
    (fun {W} _ T => ∀ a b : W, a ≠ b → prob G T (fun φ => φ a = φ b) ≤ d⁻¹)
    ?_ ?_ hT a b hab
  · intro W _ _ _ T a b hab
    exact (hab (Subsingleton.elim a b)).elim
  · intro W _ T hT v p h ih a b hab
    by_cases ha : a = v
    · subst a
      exact collision_leaf_le_inv G hG hd hmin hT h b hab.symm
    · by_cases hb : b = v
      · subst b
        rw [prob_congr G T (fun φ => eq_comm (a := φ a) (b := φ v))]
        exact collision_leaf_le_inv G hG hd hmin hT h a ha
      · have he := prob_restrict_leaf G hG h
          (fun ψ => ψ ⟨a, ha⟩ = ψ ⟨b, hb⟩)
        exact he.le.trans (ih ⟨a, ha⟩ ⟨b, hb⟩ (fun he => hab (congrArg Subtype.val he)))

/-- Unordered distinct source pairs, each counted once. -/
abbrev CollisionPair (W : Type*) := {p : Sym2 W // ¬p.IsDiag}

omit [Fintype V] [Nonempty V] in
lemma noninjective_iff_pair (φ : W → V) :
    ¬Function.Injective φ ↔ ∃ p : CollisionPair W, (p.val.map φ).IsDiag := by
  constructor
  · intro hn
    obtain ⟨a, b, heq, hne⟩ := Function.not_injective_iff.mp hn
    exact ⟨⟨s(a, b), by simpa using hne⟩, by simpa using heq⟩
  · rintro ⟨p, hp⟩ hinj
    exact p.property ((Sym2.isDiag_map hinj).mp hp)

/-- Collision probability of the whole source, including all source positions. -/
theorem collision_le_choose (hG : ∀ v, 0 < G.degree v) {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) :
    prob G T (fun φ => ¬Function.Injective φ) ≤ (Nat.choose (Fintype.card W) 2 : ℝ) / d := by
  have hp (p : CollisionPair W) : prob G T (fun φ => (p.val.map φ).IsDiag) ≤ d⁻¹ := by
    rcases p with ⟨p, hpair⟩
    induction p using Sym2.inductionOn with
    | _ a b =>
      simpa only [Sym2.map_mk, Sym2.mk_isDiag_iff] using
        collision_pair_le_inv G hG hd hmin hT a b (by simpa using hpair)
  calc
    _ = prob G T (fun φ => ∃ p : CollisionPair W, (p.val.map φ).IsDiag) :=
      prob_congr G T noninjective_iff_pair
    _ ≤ ∑ p : CollisionPair W, prob G T (fun φ => (p.val.map φ).IsDiag) :=
      prob_union_le G T _
    _ ≤ ∑ _p : CollisionPair W, d⁻¹ := Finset.sum_le_sum fun p _ => hp p
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show Fintype.card (CollisionPair W) = (Fintype.card W).choose 2 from
        Sym2.card_subtype_not_diag]
      rfl

/-- The unconditioned stationary law is injective with the usual collision loss. -/
theorem injective_prob_ge (hG : ∀ v, 0 < G.degree v) {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) :
    1 - (Nat.choose (Fintype.card W) 2 : ℝ) / d ≤ prob G T Function.Injective := by
  have hc := collision_le_choose G hG hd hmin hT
  have he := prob_add_compl G hG hT Function.Injective
  linarith

section Atoms

lemma zpow_antitone_base {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {k : ℤ} (hk : k ≤ 0) :
    b ^ k ≤ a ^ k := by
  have hp := zpow_le_zpow_left₀ (by omega : 0 ≤ -k) ha.le hab
  have hi := inv_anti₀ (zpow_pos ha (-k)) hp
  simpa only [zpow_neg, inv_inv] using hi

lemma prod_zpow_const {I : Type*} (a : ℝ) (ha : a ≠ 0) (s : Finset I) (f : I → ℤ) :
    (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, zpow_add₀ ha]

lemma degree_exponent_sum [Fintype W] {T : SimpleGraph W} [Fintype T.edgeSet] (hT : T.IsTree) :
    ∑ v : W, (1 - (T.degree v : ℤ)) = 1 - (T.edgeFinset.card : ℤ) := by
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.cast_sum, T.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  have hc : (T.edgeFinset.card : ℤ) + 1 = (Fintype.card W : ℤ) := by
    exact_mod_cast hT.card_edgeFinset
  simp only [edgeCard_eq_natCard] at hc ⊢
  omega

omit [Nonempty V] in
/-- The degree product estimate is valid for non-singleton trees only. -/
lemma degreeProduct_le {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    [Fintype W] {T : SimpleGraph W} [Fintype T.edgeSet] (hT : T.IsTree) (he : 1 ≤ T.edgeFinset.card)
    (φ : W → V) : degreeProduct G T φ ≤ d ^ (1 - (T.edgeFinset.card : ℤ)) := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by
    have := hT.card_edgeFinset
    omega)
  calc
    degreeProduct G T φ ≤ ∏ v : W, d ^ (1 - (T.degree v : ℤ)) := by
      apply Finset.prod_le_prod
      · intro v _
        exact zpow_nonneg (Nat.cast_nonneg _) _
      · intro v _
        apply zpow_antitone_base hd (hmin (φ v))
        have := hT.preconnected.degree_pos_of_nontrivial v
        omega
    _ = _ := by rw [prod_zpow_const d (ne_of_gt hd), degree_exponent_sum hT]

/-- Every full atom of a tree with at least one edge is at most
`1 / (n * d ^ |E(T)|)`. **There is no singleton version.** -/
theorem weight_le_inv_card_pow {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) [Fintype W]
    {T : SimpleGraph W} [Fintype T.edgeSet] (hT : T.IsTree) (he : 1 ≤ T.edgeFinset.card) (φ : W → V) :
    weight G T φ ≤ 1 / ((Fintype.card V : ℝ) * d ^ T.edgeFinset.card) := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hv : (volume G)⁻¹ ≤ ((Fintype.card V : ℝ) * d)⁻¹ :=
    inv_anti₀ (mul_pos hn hd) (card_mul_le_volume G hmin)
  by_cases hh : IsHom G T φ
  · rw [weight, if_pos hh]
    calc
      _ ≤ ((Fintype.card V : ℝ) * d)⁻¹ * d ^ (1 - (T.edgeFinset.card : ℤ)) :=
        mul_le_mul hv (degreeProduct_le G hd hmin hT he φ)
          (Finset.prod_nonneg fun _ _ => zpow_nonneg (Nat.cast_nonneg _) _)
          (inv_nonneg.mpr (mul_nonneg hn.le hd.le))
      _ = _ := by
        rw [zpow_sub₀ (ne_of_gt hd), zpow_one, zpow_natCast]
        field_simp
  · rw [weight_of_not_hom G hh]
    positivity

end Atoms

end Erdos571.StationaryTree
