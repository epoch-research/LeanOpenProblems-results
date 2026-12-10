import FormalConjecturesUtil

/-!
# Clipped greedy approximation on a finite probability space

All weighted sums are over `s`. The dictionary may be infinite, and the weights may
vanish. Clipping pays for its discarded part in the same energy budget as the atoms.
-/

set_option warningAsError true

namespace Erdos773.Clip

open scoped BigOperators

noncomputable section

variable {X : Type*}

/-- Weighted correlation, without any implicit normalization. -/
def inner (s : Finset X) (w f g : X → ℝ) : ℝ := ∑ x ∈ s, w x * (f x * g x)

/-- Squared weighted `L²` norm. -/
def energy (s : Finset X) (w f : X → ℝ) : ℝ := ∑ x ∈ s, w x * f x ^ 2

/-- Weighted `L¹` norm. -/
def l1 (s : Finset X) (w f : X → ℝ) : ℝ := ∑ x ∈ s, w x * |f x|

variable {s : Finset X} {w : X → ℝ}

theorem energy_nonneg (hw : ∀ x ∈ s, 0 ≤ w x) (f : X → ℝ) : 0 ≤ energy s w f :=
  Finset.sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (sq_nonneg _)

theorem l1_nonneg (hw : ∀ x ∈ s, 0 ≤ w x) (f : X → ℝ) : 0 ≤ l1 s w f :=
  Finset.sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (abs_nonneg _)

theorem l1_add_le (hw : ∀ x ∈ s, 0 ≤ w x) (f g : X → ℝ) :
    l1 s w (fun x ↦ f x + g x) ≤ l1 s w f + l1 s w g := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw x hx)

/-- Truncate a real number to `[-T, T]` (for `0 ≤ T`). -/
def clip (T v : ℝ) : ℝ := max (-T) (min T v)

theorem abs_clip_le {T : ℝ} (hT : 0 ≤ T) (v : ℝ) : |clip T v| ≤ T :=
  abs_le.mpr ⟨le_max_left .., max_le (neg_le_self hT) (min_le_left ..)⟩

/-- In the tails, the loss of square is at least `2*T` times the clipping error. -/
theorem clip_energy_le {T : ℝ} (hT : 0 ≤ T) (v : ℝ) :
    clip T v ^ 2 + 2 * T * |v - clip T v| ≤ v ^ 2 := by
  unfold clip
  by_cases hlo : v < -T
  · rw [min_eq_right (by linarith : v ≤ T), max_eq_left hlo.le,
      abs_of_nonpos (sub_nonpos.mpr hlo.le)]
    nlinarith [sq_nonneg (v + T)]
  · by_cases hhi : v ≤ T
    · simp [min_eq_right hhi, max_eq_right (le_of_not_gt hlo)]
    · rw [min_eq_left (le_of_not_ge hhi), max_eq_right (neg_le_self hT),
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hhi))]
      nlinarith [sq_nonneg (v - T)]

theorem weighted_clip_energy_le (hw : ∀ x ∈ s, 0 ≤ w x) {T : ℝ} (hT : 0 ≤ T)
    (v : X → ℝ) :
    energy s w (fun x ↦ clip T (v x)) + 2 * T * l1 s w (fun x ↦ v x - clip T (v x)) ≤
      energy s w v := by
  unfold energy l1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  calc
    _ = w x * (clip T (v x) ^ 2 + 2 * T * |v x - clip T (v x)|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (clip_energy_le hT _) (hw x hx)

private theorem energy_sub_atom (s : Finset X) (w r φ : X → ℝ) (c : ℝ) :
    energy s w (fun x ↦ r x - c * φ x) =
      energy s w r - 2 * c * inner s w r φ + c ^ 2 * energy s w φ := by
  unfold energy inner
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

theorem energy_le_one (hw : ∀ x ∈ s, 0 ≤ w x) (hw₁ : ∑ x ∈ s, w x = 1)
    {φ : X → ℝ} (hφ : ∀ x ∈ s, |φ x| ≤ 1) : energy s w φ ≤ 1 := calc
  _ ≤ ∑ x ∈ s, w x := Finset.sum_le_sum fun x hx ↦
    mul_le_of_le_one_right (hw x hx) ((sq_le_one_iff_abs_le_one _).2 (hφ x hx))
  _ = 1 := hw₁

/-- One greedy step pays both for the squared correlation and for the clipping error. -/
theorem greedy_step_energy (hw : ∀ x ∈ s, 0 ≤ w x) (hw₁ : ∑ x ∈ s, w x = 1)
    (r : X → ℝ) {φ : X → ℝ} (hφ : ∀ x ∈ s, |φ x| ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    let c := inner s w r φ
    let v := fun x ↦ r x - c * φ x
    let r' := fun x ↦ clip T (v x)
    energy s w r' + 2 * T * l1 s w (fun x ↦ v x - r' x) + c ^ 2 ≤ energy s w r := by
  intro c v r'
  have hsub : energy s w v = energy s w r - 2 * c * c + c ^ 2 * energy s w φ :=
    energy_sub_atom s w r φ c
  have hunit := mul_le_of_le_one_right (sq_nonneg c) (energy_le_one hw hw₁ hφ)
  have hclip := weighted_clip_energy_le hw hT v
  change energy s w r' + 2 * T * l1 s w (fun x ↦ v x - r' x) ≤ energy s w v at hclip
  linarith only [hsub, hunit, hclip]

variable {D : Set (X → ℝ)}

/-- The linear combination specified by the list. Each atom is a member of `D` by type. -/
def synthesis (L : List (ℝ × D)) (x : X) : ℝ := (L.map fun p ↦ p.1 * p.2.val x).sum

/-- Sum of absolute values of the coefficients, counting repeated terms. -/
def coeffMass (L : List (ℝ × D)) : ℝ := (L.map fun p ↦ |p.1|).sum

/-- Pointwise decomposition, terminal residual, and a single joint energy budget. -/
structure IsClippedModel (s : Finset X) (w : X → ℝ) (D : Set (X → ℝ)) (T δ : ℝ)
    (f : X → ℝ) (L : List (ℝ × D)) (r e : X → ℝ) : Prop where
  decompose : ∀ x, f x = synthesis L x + r x + e x
  bounded : ∀ x, |r x| ≤ T
  uniform : ∀ φ ∈ D, |inner s w r φ| ≤ δ
  budget : δ * coeffMass L + 2 * T * l1 s w e + energy s w r ≤ energy s w f
  length_le : L.length ≤ ⌊energy s w f / δ ^ 2⌋₊

private theorem floor_drop {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (h : a + d ≤ b) :
    ⌊a / d⌋₊ < ⌊b / d⌋₊ := by
  apply Nat.lt_of_succ_le
  rw [Nat.succ_eq_add_one, ← Nat.floor_add_one (div_nonneg ha hd.le)]
  exact Nat.floor_mono (by simpa [add_div, hd.ne'] using div_le_div_of_nonneg_right h hd.le)

/-- Finite-support version: the initial function need only be bounded by `T`;
only the weights and dictionary bounds on `s` matter for the energy estimates. -/
theorem clipped_greedy_finset (hw : ∀ x ∈ s, 0 ≤ w x) (hw₁ : ∑ x ∈ s, w x = 1)
    (hD : ∀ φ ∈ D, ∀ x ∈ s, |φ x| ≤ 1) {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ T) :
    ∃ (L : List (ℝ × D)) (r e : X → ℝ), IsClippedModel s w D T δ f L r e := by
  classical
  by_cases hstop : ∀ φ ∈ D, |inner s w f φ| ≤ δ
  · exact ⟨[], f, fun _ ↦ 0, by simp [synthesis], hf, hstop, by simp [coeffMass, l1],
      Nat.zero_le _⟩
  · push Not at hstop
    obtain ⟨φ, hφ, hbad⟩ := hstop
    let c := inner s w f φ
    let v := fun x ↦ f x - c * φ x
    let g := fun x ↦ clip T (v x)
    let q := fun x ↦ v x - g x
    change δ < |c| at hbad
    have hstep : energy s w g + 2 * T * l1 s w q + c ^ 2 ≤ energy s w f :=
      greedy_step_energy hw hw₁ f (hD φ hφ) hT
    have h2T : 0 ≤ 2 * T := by positivity
    have hsq : δ ^ 2 < c ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hδ])
    have hfloor : ⌊energy s w g / δ ^ 2⌋₊ < ⌊energy s w f / δ ^ 2⌋₊ :=
      floor_drop (energy_nonneg hw g) (sq_pos_of_pos hδ) (by
        linarith only [hstep, hsq, mul_nonneg h2T (l1_nonneg hw q)])
    obtain ⟨L, r, e, hm⟩ :=
      clipped_greedy_finset hw hw₁ hD hT hδ g (fun x ↦ abs_clip_le hT (v x))
    refine ⟨(c, ⟨φ, hφ⟩) :: L, r, fun x ↦ q x + e x, ?_, hm.bounded, hm.uniform, ?_, ?_⟩
    · intro x
      change f x = (c * φ x + synthesis L x) + r x + ((f x - c * φ x - g x) + e x)
      linarith only [hm.decompose x]
    · change δ * (|c| + coeffMass L) + 2 * T * l1 s w (fun x ↦ q x + e x) + energy s w r ≤ _
      have hc : δ * |c| ≤ c ^ 2 := calc
        _ ≤ |c| * |c| := mul_le_mul_of_nonneg_right hbad.le (abs_nonneg c)
        _ = _ := by rw [abs_mul_abs_self, sq]
      have htri := mul_le_mul_of_nonneg_left (l1_add_le hw q e) h2T
      linarith only [hm.budget, hstep, hc, htri]
    · exact Nat.succ_le_of_lt (hm.length_le.trans_lt hfloor)
termination_by ⌊energy s w f / δ ^ 2⌋₊
decreasing_by exact hfloor

/-- Clipped greedy approximation for a probability weight on a finite type.
Normalization already rules out the empty type. No finiteness of `D` is required. -/
theorem clipped_greedy [Fintype X] {w f : X → ℝ} {D : Set (X → ℝ)} {T δ : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1) (hD : ∀ φ ∈ D, ∀ x, |φ x| ≤ 1)
    (hT : 1 ≤ T) (hδ : 0 < δ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ (L : List (ℝ × D)) (r e : X → ℝ), IsClippedModel Finset.univ w D T δ f L r e :=
  clipped_greedy_finset (fun x _ ↦ hw x) hw₁ (fun φ hφ x _ ↦ hD φ hφ x)
    (zero_le_one.trans hT) hδ f (fun x ↦ (hf x).trans hT)

/-- info: 'Erdos773.Clip.greedy_step_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms greedy_step_energy

/-- info: 'Erdos773.Clip.clipped_greedy_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clipped_greedy_finset

/-- info: 'Erdos773.Clip.clipped_greedy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clipped_greedy

end

end Erdos773.Clip
