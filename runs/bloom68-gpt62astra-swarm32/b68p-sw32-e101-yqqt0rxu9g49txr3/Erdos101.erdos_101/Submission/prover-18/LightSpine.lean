import Mathlib

/-!
# Counting paths with few light edges

`Tree.split h l` designates its first child as heavy and its second as light.
Only the spine capacity matters here: no balance or entropy hypothesis is needed.
`Admissible.reachable_le_power` is the finite estimate; `uniform_subquadratic`
puts the asymptotic threshold outside the quantifier over trees.
-/

open scoped NNReal
open Filter

noncomputable section
namespace LightSpine

inductive Tree where
  | leaf (weight : ℝ≥0)
  | split (heavy light : Tree)

namespace Tree

def mass : Tree → ℝ≥0
  | .leaf w => w
  | .split h l => h.mass + l.mass

/-- Sum of the weights of leaves reached using at most the indicated number of light edges. -/
def reachable : Tree → ℕ → ℝ≥0
  | .leaf w, _ => w
  | .split h _, 0 => h.reachable 0
  | .split h l, r + 1 => h.reachable (r + 1) + l.reachable r

/-- One light sibling for each split on the heavy path, counted by occurrence. -/
def lightSiblings : Tree → List Tree
  | .leaf _ => []
  | .split h l => l :: h.lightSiblings

def spineCost (t : Tree) : ℝ≥0 :=
  (t.lightSiblings.map fun l => NNReal.sqrt l.mass).sum

@[simp] theorem spineCost_leaf (w : ℝ≥0) : (leaf w).spineCost = 0 := rfl

@[simp] theorem spineCost_split (h l : Tree) :
    (split h l).spineCost = NNReal.sqrt l.mass + h.spineCost := by
  simp [spineCost, lightSiblings]

theorem reachable_le_mass (t : Tree) (r : ℕ) : t.reachable r ≤ t.mass := by
  induction t generalizing r with
  | leaf => exact le_rfl
  | split h l ih il =>
    cases r with
    | zero => exact (ih 0).trans le_self_add
    | succ r => exact add_le_add (ih _) (il _)

end Tree

/-- Every leaf has mass at most `L`; the heavy spine starting at *each* node costs at most `S`. -/
inductive Admissible (L S : ℝ≥0) : Tree → Prop where
  | leaf {w : ℝ≥0} : w ≤ L → Admissible L S (.leaf w)
  | split {h l : Tree} : Admissible L S h → Admissible L S l →
      (Tree.split h l).spineCost ≤ S → Admissible L S (.split h l)

variable {L S : ℝ≥0} {t : Tree}

theorem Admissible.spineCost_le (ht : Admissible L S t) : t.spineCost ≤ S := by
  cases ht with
  | leaf => simp
  | split _ _ hc => exact hc

theorem Admissible.reachable_zero_le (ht : Admissible L S t) : t.reachable 0 ≤ L := by
  induction ht with
  | leaf hw => exact hw
  | split _ _ _ ih _ => exact ih

/-- Bound the contribution of a first light turn by the geometric mean of its two bounds. -/
private theorem le_sqrt_mul_sqrt {x a b : ℝ≥0} (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ NNReal.sqrt a * NNReal.sqrt b :=
  calc x = NNReal.sqrt x * NNReal.sqrt x := (NNReal.mul_self_sqrt _).symm
       _ ≤ _ := mul_le_mul' (NNReal.sqrt.monotone ha) (NNReal.sqrt.monotone hb)

theorem Admissible.reachable_succ_le (ht : Admissible L S t) (r : ℕ) {B : ℝ≥0}
    (hr : ∀ u, Admissible L S u → u.reachable r ≤ B) :
    t.reachable (r + 1) ≤ L + t.spineCost * NNReal.sqrt B := by
  induction ht with
  | leaf hw => simpa [Tree.reachable] using hw
  | @split h l _ hl _ ih _ =>
    calc (Tree.split h l).reachable (r + 1) = h.reachable (r + 1) + l.reachable r := rfl
         _ ≤ (L + h.spineCost * NNReal.sqrt B) + NNReal.sqrt l.mass * NNReal.sqrt B :=
           add_le_add ih (le_sqrt_mul_sqrt (l.reachable_le_mass r) (hr l hl))
         _ = _ := by rw [Tree.spineCost_split]; ring

/-- A uniform counting bound for any terminal cap `L` and spine capacity `S`. -/
def envelope (L S : ℝ≥0) : ℕ → ℝ≥0
  | 0 => L
  | r + 1 => L + S * NNReal.sqrt (envelope L S r)

theorem Admissible.reachable_le_envelope (ht : Admissible L S t) (r : ℕ) :
    t.reachable r ≤ envelope L S r := by
  induction r generalizing t with
  | zero => exact ht.reachable_zero_le
  | succ r ih =>
    exact (ht.reachable_succ_le r (fun _ hu => ih hu)).trans
      (add_le_add_right (mul_le_mul' ht.spineCost_le le_rfl) L)

def exponent (r : ℕ) : ℝ := 2 - (1 / 2 : ℝ) ^ (r + 1)

@[simp] theorem exponent_zero : exponent 0 = 3 / 2 := by norm_num [exponent]

theorem exponent_succ (r : ℕ) : exponent (r + 1) = 1 + exponent r / 2 := by
  unfold exponent
  rw [pow_succ _ (r + 1)]
  ring

theorem base_le_exponent (r : ℕ) : 3 / 2 ≤ exponent r := by
  induction r with
  | zero => rw [exponent_zero]
  | succ r ih => rw [exponent_succ]; linarith

theorem envelope_le_power {M : ℝ≥0} (hM : 1 ≤ M) (C : ℝ≥0) (r : ℕ) :
    envelope (M ^ (3 / 2 : ℝ)) (C * M) r ≤ (C + 1) ^ 2 * M ^ exponent r := by
  have hMpos := lt_of_lt_of_le zero_lt_one hM
  induction r with
  | zero =>
    rw [envelope, exponent_zero]
    exact le_mul_of_one_le_left' (one_le_pow₀ (show 1 ≤ C + 1 from le_add_self))
  | succ r ih =>
    have hs : NNReal.sqrt (M ^ exponent r) = M ^ (exponent r / 2) := by
      rw [NNReal.sqrt_eq_rpow, ← NNReal.rpow_mul, mul_one_div]
    have he : M * M ^ (exponent r / 2) = M ^ exponent (r + 1) := by
      rw [exponent_succ, NNReal.rpow_add hMpos.ne', NNReal.rpow_one]
    have hk : 1 + C * (C + 1) ≤ (C + 1) ^ 2 := calc
      _ ≤ (C + 1) + C * (C + 1) := add_le_add_left le_add_self _
      _ = _ := by ring
    calc envelope _ _ (r + 1)
        ≤ M ^ exponent (r + 1) + (C * M) * NNReal.sqrt ((C + 1) ^ 2 * M ^ exponent r) :=
          add_le_add (NNReal.rpow_le_rpow_of_exponent_le hM (base_le_exponent _))
            (mul_le_mul' le_rfl (NNReal.sqrt.monotone ih))
      _ = (1 + C * (C + 1)) * M ^ exponent (r + 1) := by
          rw [NNReal.sqrt_mul, NNReal.sqrt_sq, hs, ← he]; ring
      _ ≤ _ := mul_le_mul' hk le_rfl

/-- The prefactor is independent of the tree and even of `r`. -/
theorem Admissible.reachable_le_power {M C : ℝ≥0} (ht : Admissible (M ^ (3 / 2 : ℝ)) (C * M) t)
    (hM : 1 ≤ M) (r : ℕ) : t.reachable r ≤ (C + 1) ^ 2 * M ^ (2 - (1 / 2 : ℝ) ^ (r + 1)) :=
  (ht.reachable_le_envelope r).trans (envelope_le_power hM C r)

/-- Uniform little-o: the threshold for `M` depends only on `C`, `r` and `ε`, not on the tree. -/
theorem uniform_subquadratic (C : ℝ≥0) (r : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ M : ℝ≥0 in atTop, ∀ t : Tree,
      Admissible (M ^ (3 / 2 : ℝ)) (C * M) t → t.reachable r < ε * M ^ 2 := by
  let δ := (1 / 2 : ℝ) ^ (r + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0),
    (NNReal.tendsto_rpow_atTop hδ).eventually_gt_atTop ((C + 1) ^ 2 / ε)] with M hM hlarge
  intro t ht
  have hMpos := lt_of_lt_of_le zero_lt_one hM
  have hx : (C + 1) ^ 2 < ε * M ^ δ := mul_comm (M ^ δ) ε ▸ (div_lt_iff₀ hε).mp hlarge
  calc t.reachable r ≤ (C + 1) ^ 2 * M ^ exponent r := ht.reachable_le_power hM r
       _ < (ε * M ^ δ) * M ^ exponent r := mul_lt_mul_of_pos_right hx (NNReal.rpow_pos hMpos)
       _ = ε * M ^ 2 := by
         rw [mul_assoc, ← NNReal.rpow_add hMpos.ne', show δ + exponent r = 2 by simp [δ, exponent],
           NNReal.rpow_two]

/-- Filter form for a varying family, e.g. a sequence of trees at natural-number scales. -/
theorem reachable_isLittleO {ι : Type*} {l : Filter ι} {m : ι → ℝ≥0} {T : ι → Tree}
    {C : ℝ≥0} (hm : Tendsto m l atTop)
    (hT : ∀ᶠ i in l, Admissible (m i ^ (3 / 2 : ℝ)) (C * m i) (T i)) (r : ℕ) :
    (fun i => ((T i).reachable r : ℝ)) =o[l] (fun i => (m i : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let ε : ℝ≥0 := ⟨c, hc.le⟩
  filter_upwards [hT, hm.eventually (uniform_subquadratic C r (show 0 < ε from hc))] with i hi h
  simp only [Real.norm_eq_abs, abs_pow, NNReal.abs_eq]
  exact NNReal.coe_le_coe.mpr (h (T i) hi).le

/-- A disjoint roster for one cut type pays its share of the spine capacity. -/
theorem sum_sqrt_le_card_of_disjoint {ι α : Type*} (s : Finset ι) (U : Finset α)
    (roster : ι → Finset α) (w : ι → ℝ≥0) (hsub : ∀ i ∈ s, roster i ⊆ U)
    (hd : (s : Set ι).PairwiseDisjoint roster) (hw : ∀ i ∈ s, w i ≤ ((roster i).card : ℝ≥0) ^ 2) :
    ∑ i ∈ s, NNReal.sqrt (w i) ≤ (U.card : ℝ≥0) := by
  classical
  calc (∑ i ∈ s, NNReal.sqrt (w i)) ≤ ∑ i ∈ s, ((roster i).card : ℝ≥0) :=
         Finset.sum_le_sum fun i hi => NNReal.sqrt_le_iff_le_sq.mpr (hw i hi)
       _ = ((s.biUnion roster).card : ℝ≥0) := by rw [Finset.card_biUnion hd, Nat.cast_sum]
       _ ≤ _ := by exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

end LightSpine
