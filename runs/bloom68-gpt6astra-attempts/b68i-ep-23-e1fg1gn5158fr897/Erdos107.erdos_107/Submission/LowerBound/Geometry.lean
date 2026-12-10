import FormalConjecturesUtil

/-!
# Determinant criteria for the sharp Erdős–Szekeres lower construction

The auxiliary four-point condition is necessary for convex independence.
It is useful because translations preserve it directly.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace ErdosSzekeresLower

noncomputable section

/-- Twice the signed area. -/
def turn (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma turn_swap (a b c : ℝ²) : turn b a c = -turn a b c := by
  unfold turn
  ring

lemma turn_cycle (a b c : ℝ²) : turn b c a = turn a b c := by
  unfold turn
  ring

lemma turn_swap_last (a b c : ℝ²) : turn a c b = -turn a b c := by
  unfold turn
  ring

@[simp] lemma turn_translate (a b c t : ℝ²) :
    turn (a + t) (b + t) (c + t) = turn a b c := by
  simp only [turn, PiLp.add_apply]
  ring

lemma turn_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) : turn a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp h
  obtain ⟨r, rfl⟩ := hv b (by simp)
  obtain ⟨s, rfl⟩ := hv c (by simp)
  simp only [turn, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Explicit barycentric determinant criterion, with nonnegative weights. -/
lemma mem_triangle_of_turn {a b c p : ℝ²}
    (hd : 0 < turn a b c)
    (ha : 0 ≤ turn p b c) (hb : 0 ≤ turn a p c) (hc : 0 ≤ turn a b p) :
    p ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := by
  let D := turn a b c
  have hD : D ≠ 0 := ne_of_gt hd
  apply mem_convexHull_of_exists_fintype
    ![turn p b c / D, turn a p c / D, turn a b p / D] ![a, b, c]
  · intro i
    fin_cases i
    · exact div_nonneg ha hd.le
    · exact div_nonneg hb hd.le
    · exact div_nonneg hc hd.le
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero]
    dsimp [D]
    field_simp
    unfold turn
    ring
  · intro i
    fin_cases i <;> simp
  · apply PiLp.ext
    intro i
    fin_cases i <;>
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    all_goals
      dsimp [D]
      field_simp
      unfold turn
      ring

/-- A necessary four-point condition for convex independence, in x order. -/
def ConvexLike (S : Finset ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a 0 < b 0 → b 0 < c 0 → c 0 < d 0 →
    (0 < turn a b d → 0 < turn a c d → 0 < turn b c d → 0 < turn a b c) ∧
    (turn a b c < 0 → turn a b d < 0 → turn a c d < 0 → turn b c d < 0)

lemma convexLike_of_convexIndep {S : Finset ℝ²} (hS : ConvexIndep (S : Set ℝ²)) :
    ConvexLike S := by
  intro a ha b hb c hc d hd hab hbc hcd
  have hab' : a ≠ b := fun h => hab.ne (congrArg (fun p : ℝ² => p 0) h)
  have hbc' : b ≠ c := fun h => hbc.ne (congrArg (fun p : ℝ² => p 0) h)
  have hcd' : c ≠ d := fun h => hcd.ne (congrArg (fun p : ℝ² => p 0) h)
  have hac' : a ≠ c := fun h => (hab.trans hbc).ne (congrArg (fun p : ℝ² => p 0) h)
  have hbd' : b ≠ d := fun h => (hbc.trans hcd).ne (congrArg (fun p : ℝ² => p 0) h)
  constructor
  · intro habd hacd hbcd
    by_contra hbad
    have hmem : b ∈ convexHull ℝ ({a, c, d} : Set ℝ²) :=
      mem_triangle_of_turn hacd hbcd.le habd.le (by
        rw [turn_swap_last]
        linarith)
    apply hS b hb
    apply convexHull_mono (s := ({a, c, d} : Set ℝ²)) _ hmem
    intro p hp
    rcases hp with rfl | rfl | rfl <;> simp [ha, hc, hd, hab', hbc'.symm, hbd'.symm]
  · intro habc habd hacd
    by_contra hbad
    have hmem : c ∈ convexHull ℝ ({b, a, d} : Set ℝ²) := by
      apply mem_triangle_of_turn
      · rw [turn_swap]
        linarith
      · rw [turn_swap]
        linarith
      · exact le_of_not_gt hbad
      · rw [turn_swap]
        linarith
    apply hS c hc
    apply convexHull_mono (s := ({b, a, d} : Set ℝ²)) _ hmem
    intro p hp
    rcases hp with rfl | rfl | rfl <;> simp [ha, hb, hd, hbc', hac', hcd'.symm]

/-- A cup, including the usual vacuous cases of size at most two. -/
def Cup (S : Finset ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a 0 < b 0 → b 0 < c 0 → 0 < turn a b c

/-- A cap, including the usual vacuous cases of size at most two. -/
def Cap (S : Finset ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a 0 < b 0 → b 0 < c 0 → turn a b c < 0

/-- Distinct horizontal coordinates. -/
def DistinctX (S : Finset ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a 0 = b 0 → a = b

/-- The signed area of every x-ordered triple is nonzero. -/
def OrderedGP (S : Finset ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a 0 < b 0 → b 0 < c 0 → turn a b c ≠ 0

lemma nonTrilinear_of_orderedGP {S : Finset ℝ²} (hx : DistinctX S) (hg : OrderedGP S) :
    NonTrilinear (S : Set ℝ²) := by
  intro a ha b hb c hc hab hbc hac hcol
  have hturn := turn_eq_zero_of_collinear hcol
  have habx : a 0 ≠ b 0 := fun h => hab (hx a ha b hb h)
  have hbcx : b 0 ≠ c 0 := fun h => hbc (hx b hb c hc h)
  have hacx : a 0 ≠ c 0 := fun h => hac (hx a ha c hc h)
  rcases lt_or_gt_of_ne habx with habx | hbax
  · rcases lt_or_gt_of_ne hbcx with hbcx | hcbx
    · exact hg a ha b hb c hc habx hbcx hturn
    · rcases lt_or_gt_of_ne hacx with hacx | hcax
      · apply hg a ha c hc b hb hacx hcbx
        rw [turn_swap_last, hturn, neg_zero]
      · apply hg c hc a ha b hb hcax habx
        rw [← turn_cycle, hturn]
  · rcases lt_or_gt_of_ne hacx with hacx | hcax
    · apply hg b hb a ha c hc hbax hacx
      rw [turn_swap, hturn, neg_zero]
    · rcases lt_or_gt_of_ne hbcx with hbcx | hcbx
      · apply hg b hb c hc a ha hbcx hcax
        rw [turn_cycle, hturn]
      · apply hg c hc b hb a ha hcbx hbax
        rw [turn_swap b c a, turn_cycle a b c, hturn, neg_zero]

lemma Cup.mono {S T : Finset ℝ²} (h : Cup T) (hst : S ⊆ T) : Cup S := by
  intro a ha b hb c hc
  exact h a (hst ha) b (hst hb) c (hst hc)

lemma Cap.mono {S T : Finset ℝ²} (h : Cap T) (hst : S ⊆ T) : Cap S := by
  intro a ha b hb c hc
  exact h a (hst ha) b (hst hb) c (hst hc)

lemma ConvexLike.mono {S T : Finset ℝ²} (h : ConvexLike T) (hst : S ⊆ T) : ConvexLike S := by
  intro a ha b hb c hc d hd
  exact h a (hst ha) b (hst hb) c (hst hc) d (hst hd)

end
end ErdosSzekeresLower
