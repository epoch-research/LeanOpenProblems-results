import Submission.StarWindowColorGreedy
import Submission.StarWindowAtomPreparation

/-!
# Concrete source-private and shared palettes

Private colors carry their ORIGINAL source host and a label in `Fin (16*m_i)`.
Shared colors carry a label in `Fin q`. These are literal disjoint finite sets,
not separate copies of an unidentified global palette. The complete private
bill is `16 * sum m_i`, and the actual prepared cores prove it is at most `16N`.
A private color is active only at its source, so an external exceptional port's
host is inactive. Nothing in this module multiplies all global labels by the
number of hosts.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowColor
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- A label is source-private or shared, literally as a disjoint sum. -/
abbrev Label (m : H → ℕ) (q : ℕ) := Sum ((i : H) × Fin (16 * m i)) (Fin q)

def labelBlock {m : H → ℕ} {q : ℕ} : Label m q → Option H
  | .inl c => some c.1
  | .inr _ => none

def privatePalette (m : H → ℕ) (q : ℕ) (i : H) : Finset (Label m q) :=
  Finset.univ.image fun c : Fin (16 * m i) => Sum.inl ⟨i, c⟩

def sharedPalette (m : H → ℕ) (q : ℕ) : Finset (Label m q) :=
  Finset.univ.image Sum.inr

def palette (m : H → ℕ) (q : ℕ) : Option H → Finset (Label m q)
  | some i => privatePalette m q i
  | none => sharedPalette m q

@[simp] lemma mem_privatePalette (m : H → ℕ) (q : ℕ) (i : H) (c : Label m q) :
    c ∈ privatePalette m q i ↔ labelBlock c = some i := by
  cases c with
  | inl c =>
    rcases c with ⟨j, c⟩
    simp only [privatePalette, Finset.mem_image, Finset.mem_univ, true_and,
      Sum.inl.injEq, labelBlock, Option.some.injEq]
    constructor
    · rintro ⟨d, hd⟩
      exact (congrArg Sigma.fst hd).symm
    · intro h
      subst j
      exact ⟨c, rfl⟩
  | inr c => simp [privatePalette, labelBlock]

@[simp] lemma mem_sharedPalette (m : H → ℕ) (q : ℕ) (c : Label m q) :
    c ∈ sharedPalette m q ↔ labelBlock c = none := by
  cases c <;> simp [sharedPalette, labelBlock]

@[simp] lemma mem_palette (m : H → ℕ) (q : ℕ) (b : Option H) (c : Label m q) :
    c ∈ palette m q b ↔ labelBlock c = b := by
  cases b <;> simp [palette]

@[simp] lemma privatePalette_card (m : H → ℕ) (q : ℕ) (i : H) :
    (privatePalette m q i).card = 16 * m i := by
  rw [privatePalette, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2

@[simp] lemma sharedPalette_card (m : H → ℕ) (q : ℕ) : (sharedPalette m q).card = q := by
  rw [sharedPalette, Finset.card_image_of_injective _ Sum.inr_injective]
  simp

lemma palettes_disjoint (m : H → ℕ) (q : ℕ) :
    Pairwise fun b b' => Disjoint (palette m q b) (palette m q b') := by
  intro b b' hne
  apply Finset.disjoint_left.mpr
  intro c hc hc'
  exact hne ((mem_palette m q b c).mp hc |>.symm.trans ((mem_palette m q b' c).mp hc'))

/-- The exact global label count, not the eventual host-output bill. -/
lemma label_card (m : H → ℕ) (q : ℕ) : Fintype.card (Label m q) = 16 * (∑ i, m i) + q := by
  simp [Label, Fintype.card_sum, Fintype.card_sigma, ← Finset.mul_sum]

/-- Shared labels are active at every host; private labels only at their source. -/
def active (m : H → ℕ) (q : ℕ) (i : H) : Finset (Label m q) :=
  privatePalette m q i ∪ sharedPalette m q

@[simp] lemma private_active_iff (m : H → ℕ) (q : ℕ) (i j : H) (c : Fin (16 * m j)) :
    Sum.inl ⟨j, c⟩ ∈ active m q i ↔ j = i := by simp [active, labelBlock]

@[simp] lemma shared_active (m : H → ℕ) (q : ℕ) (i : H) (c : Fin q) :
    Sum.inr c ∈ active m q i := by simp [active, labelBlock]

lemma active_card (m : H → ℕ) (q : ℕ) (i : H) : (active m q i).card = 16 * m i + q := by
  rw [active, Finset.card_union_of_disjoint, privatePalette_card, sharedPalette_card]
  exact palettes_disjoint m q (show some i ≠ none by simp)

/-- All source-private palettes are billed once, at their own hosts. -/
lemma private_bill (m : H → ℕ) (q N : ℕ) (hm : (∑ i, m i) ≤ N) :
    (∑ i, (privatePalette m q i).card) = 16 * (∑ i, m i) ∧
      (∑ i, (privatePalette m q i).card) ≤ 16 * N := by
  simp only [privatePalette_card, ← Finset.mul_sum]
  exact ⟨trivial, Nat.mul_le_mul_left 16 hm⟩

/-- The full host-active count is `16*sum m_i + q*r`, NOT `(16N+q)*r`. -/
lemma active_bill (m : H → ℕ) (q : ℕ) :
    (∑ i, (active m q i).card) = 16 * (∑ i, m i) + q * Fintype.card H := by
  simp only [active_card, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  norm_cast
  ring

/-- The numeric private half-palette gate uses actual `m_i`, not a global order. -/
lemma private_half_gate {m : ℕ} (hm : 0 < m) : (5 : ℝ) * m < (16 * m) / 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  linarith

/-- The audited shared gate, with the corrected very small sampling probability. -/
lemma shared_half_gate {t B s p q : ℝ} (hq : 0 < q)
    (hp : p ≤ (2 : ℝ) ^ (-40 : ℤ))
    (hgate : (t + B + s) / q ≤ (2 : ℝ) ^ (-18 : ℤ)) :
    6 * (t + 2 * p * q + s + B) < q / 2 := by
  have hg := (div_le_iff₀ hq).mp hgate
  have hpq := mul_le_mul_of_nonneg_right hp hq.le
  norm_num at hg hpq
  nlinarith

namespace Prepared
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Ω P : Finset V} {h d t q a F : ℝ}
variable (Q : StarWindow.FullStarPreparation G Ω P h d t q a F)

/-- The core constructor discharges the entire source-private bill. -/
theorem private_bill_le (sharedSize : ℕ) :
    (∑ i : StarWindowAtom.Prepared.cores G Q,
      (privatePalette (fun j : StarWindowAtom.Prepared.cores G Q => j.val.card) sharedSize i).card) ≤
        16 * Ω.card := by
  apply (private_bill _ sharedSize Ω.card ?_).2
  simpa only [Finset.sum_coe_sort] using Q.sum_order
end Prepared
end StarWindowColor
