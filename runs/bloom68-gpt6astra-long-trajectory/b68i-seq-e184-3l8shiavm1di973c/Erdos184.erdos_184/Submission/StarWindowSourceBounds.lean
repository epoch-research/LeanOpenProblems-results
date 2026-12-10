import Submission.StarWindowReturnHistory

/-!
# Prospective source coefficients and complete endpoint tariffs

Prospective rows are filtered ONLY by deterministic size/geometry, before the
sample-dependent bad-row test. The coefficients are collected by the ORIGINAL
selected source, not by allegedly independent port requests. The complete
frozen private-plus-shared endpoint bill retains each helper's actual degree;
only returned good anchors use the `h/4` lower bound.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSource
open FiniteLaw StarWindowFiniteKernel StarWindowBernoulli
variable {V J : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]

/-- Fixed coefficient of ONE original selected source in a prospective load. -/
def coefficient (rows : J → Finset V) (ports : Finset J) (v : V) : ℝ :=
  ∑ x ∈ ports, if v ∈ rows x then 1 / (rows x).card else 0

def prospective (rows : J → Finset V) (ports : Finset J) (z : V → Bool) : ℝ :=
  ∑ x ∈ ports, count (rows x) z / (rows x).card

/-- Exact SOURCE collection. Port rows may share arbitrarily many sources. -/
lemma prospective_eq_weighted (rows : J → Finset V) (ports : Finset J) (z : V → Bool) :
    prospective rows ports z = weighted (coefficient rows ports) z := by
  unfold prospective weighted coefficient
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem, count, div_eq_mul_inv,
    ← Finset.sum_mul, one_mul]
  rw [Finset.univ_inter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  ring

lemma coefficient_nonneg (rows : J → Finset V) (ports : Finset J) (v : V) :
    0 ≤ coefficient rows ports v := by
  apply Finset.sum_nonneg
  intro x hx
  split_ifs <;> positivity

/-- At most `t` participating original external neighbors, each tariff at most `1/32`. -/
lemma coefficient_le (rows : J → Finset V) (ports : Finset J) (v : V) {t : ℝ}
    (hsize : ∀ x ∈ ports, 32 ≤ (rows x).card)
    (hcount : ((ports.filter fun x => v ∈ rows x).card : ℝ) ≤ t) :
    coefficient rows ports v ≤ t / 32 := by
  unfold coefficient
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _x ∈ ports.filter (fun x => v ∈ rows x), (1 / 32 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hsize x (Finset.mem_filter.mp hx).1
    _ = ((ports.filter fun x => v ∈ rows x).card : ℝ) / 32 := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right hcount (by norm_num)

/-- The receiver mean uses its OWN external exposure, with one common source
probability ceiling. Row cardinalities cancel before any `t` bound is used. -/
lemma prospective_mean_le (rows : J → Finset V) (ports : Finset J)
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    {p t : ℝ} (hp : 0 ≤ p) (hqp : ∀ v, q v ≤ p)
    (hsize : ∀ x ∈ ports, 0 < (rows x).card) (hports : (ports.card : ℝ) ≤ t) :
    (sample q hq0 hq1).expectation (prospective rows ports) ≤ p * t := by
  unfold prospective
  rw [expect_sum]
  calc
    _ ≤ ∑ _x ∈ ports, p := by
      apply Finset.sum_le_sum
      intro x hx
      have hk : (0 : ℝ) < (rows x).card := by exact_mod_cast hsize x hx
      have hm : (∑ v ∈ rows x, q v) ≤ p * (rows x).card := by
        calc _ ≤ ∑ _v ∈ rows x, p := Finset.sum_le_sum fun v _ => hqp v
             _ = _ := by simp [mul_comm]
      simp only [div_eq_mul_inv, mul_comm (count _ _) _, expect_mul, expectation_count]
      calc
        (rows x).card.cast⁻¹ * (∑ v ∈ rows x, q v) ≤ (rows x).card.cast⁻¹ * (p * (rows x).card) :=
          mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hk.le)
        _ = p := by field_simp
    _ = p * ports.card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hports hp

lemma coefficient_mean_le (rows : J → Finset V) (ports : Finset J)
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    {p t : ℝ} (hp : 0 ≤ p) (hqp : ∀ v, q v ≤ p)
    (hsize : ∀ x ∈ ports, 0 < (rows x).card) (hports : (ports.card : ℝ) ≤ t) :
    (∑ v, coefficient rows ports v * q v) ≤ p * t := by
  rw [← expectation_weighted q hq0 hq1]
  have he : weighted (coefficient rows ports) = prospective rows ports :=
    funext fun z => (prospective_eq_weighted rows ports z).symm
  rw [he]
  exact prospective_mean_le rows ports q hq0 hq1 hp hqp hsize hports

/-- The unchanged complete return-load threshold. -/
def Bret (p t s : ℝ) : ℝ := 16 * p * t + (t / 4) * s + s

lemma normal_return_load {p t s W Y : ℝ}
    (hW : W ≤ 2 * (p * t) + (t / 32) * s) (hY : Y ≤ 8 * W + s) :
    Y ≤ Bret p t s := by unfold Bret; linarith

lemma exceptional_return_load {p t s W Y : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hW : W ≤ 2 * (p * t) + (t / 32) * s) (hY : Y ≤ 4 * W + s) :
    Y ≤ Bret p t s := by
  unfold Bret
  have hpt := mul_nonneg hp ht
  have hts := mul_nonneg ht hs
  nlinarith

lemma Bret_nonneg {p t s : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hs : 0 ≤ s) : 0 ≤ Bret p t s := by
  unfold Bret
  positivity

/-- A returned anchor, not an arbitrary helper, has the `h/4` degree tariff. -/
lemma returned_anchor_degree {dH dR h t : ℝ} (ht : t ≤ h / 2)
    (hanchor : h - t ≤ dH) (hpuncture : dH / 2 ≤ dR) : h / 4 ≤ dR := by linarith

/-- Complete source bound for a helper with NO returned occurrences. -/
lemma endpoint_source_nonanchor {b dH dR d0 p s B h : ℝ}
    (hd0 : 0 < d0) (hdR : 0 < dR) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hB : 0 ≤ B) (hh : 0 < h)
    (hsource : b ≤ 2 * p * dH + s) (hhalf : dH ≤ 2 * dR) (hmin : d0 / 2 ≤ dR)
    (hgate : 2 * s / d0 + 8 * B / h ≤ p) : b / dR ≤ 5 * p := by
  have hmain : (2 * p * dH) / dR ≤ 4 * p := by
    apply (div_le_iff₀ hdR).mpr
    nlinarith
  have herr : s / dR ≤ 2 * s / d0 := by
    calc _ ≤ s / (d0 / 2) := div_le_div_of_nonneg_left hs (by positivity) hmin
         _ = _ := by ring
  have hret0 : 0 ≤ 8 * B / h := by positivity
  have hg : 2 * s / d0 ≤ p := by linarith
  calc b / dR ≤ (2 * p * dH + s) / dR := div_le_div_of_nonneg_right hsource hdR.le
       _ = (2 * p * dH) / dR + s / dR := add_div _ _ _
       _ ≤ 5 * p := by linarith

/-- Complete private PLUS shared endpoint source for a good returned anchor.
The low helper minimum `d0` is used only for `s`, never for returned loads. -/
lemma endpoint_source_anchor {b dH dR d0 p s B h : ℝ}
    (hd0 : 0 < d0) (hdR : 0 < dR) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hB : 0 ≤ B) (hh : 0 < h)
    (hsource : b ≤ 2 * p * dH + s + 2 * B) (hhalf : dH ≤ 2 * dR)
    (hmin : d0 / 2 ≤ dR) (hanchor : h / 4 ≤ dR)
    (hgate : 2 * s / d0 + 8 * B / h ≤ p) : b / dR ≤ 5 * p := by
  have hmain : (2 * p * dH) / dR ≤ 4 * p := by
    apply (div_le_iff₀ hdR).mpr
    nlinarith
  have herr : s / dR ≤ 2 * s / d0 := by
    calc _ ≤ s / (d0 / 2) := div_le_div_of_nonneg_left hs (by positivity) hmin
         _ = _ := by ring
  have hret : (2 * B) / dR ≤ 8 * B / h := by
    calc _ ≤ (2 * B) / (h / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hanchor
         _ = _ := by ring
  calc b / dR ≤ (2 * p * dH + s + 2 * B) / dR := div_le_div_of_nonneg_right hsource hdR.le
       _ = (2 * p * dH) / dR + s / dR + (2 * B) / dR := by ring
       _ ≤ 5 * p := by linarith

end StarWindowSource
