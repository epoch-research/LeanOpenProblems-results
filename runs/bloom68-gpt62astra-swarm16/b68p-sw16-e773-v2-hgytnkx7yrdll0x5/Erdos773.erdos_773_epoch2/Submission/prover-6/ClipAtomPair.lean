import Submission.ClipPair
import Submission.ParityScore

/-!
# Two-stage replacement with atom correlations

A clipped model controls its residual against every dictionary atom. Its discarded
part has small weighted `L¹` norm, so the same model preserves all bounded atom
correlations, whether or not the constant word belongs to the dictionary.
-/

namespace Erdos773.Clip

open scoped BigOperators

noncomputable section

variable {X : Type*} {s : Finset X} {w : X → ℝ} {D : Set (X → ℝ)}

/-- Index the coefficient mass by list position, retaining repetitions. -/
theorem coeffMass_eq_fin_sum (L : List (ℝ × D)) :
    coeffMass L = ∑ j : Fin L.length, |(L.get j).1| :=
  (Fin.sum_univ_fun_getElem L (fun p ↦ |p.1|)).symm

/-- Index the synthesized profile by the same list positions. -/
theorem synthesis_eq_fin_sum (L : List (ℝ × D)) (x : X) :
    synthesis L x = ∑ j : Fin L.length, (L.get j).1 * (L.get j).2.val x :=
  (Fin.sum_univ_fun_getElem L (fun p ↦ p.1 * p.2.val x)).symm

private theorem IsClippedModel.cost_bounds {L : List (ℝ × D)} {r e f : X → ℝ} {T δ : ℝ}
    (h : IsClippedModel s w D T δ f L r e)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hT : 0 ≤ T) (hδ : 0 ≤ δ) :
    δ * coeffMass L ≤ energy s w f ∧ 2 * T * l1 s w e ≤ energy s w f := by
  have hm : 0 ≤ coeffMass L := by
    rw [coeffMass_eq_fin_sum]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have he := mul_nonneg (show 0 ≤ 2*T by positivity) (l1_nonneg hw e)
  constructor <;> linarith only [h.budget, energy_nonneg hw r, mul_nonneg hδ hm, he]

private theorem abs_inner_le_l1 {v φ : X → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    (hφ : ∀ x ∈ s, |φ x| ≤ 1) : |inner s w v φ| ≤ l1 s w v := by
  unfold inner l1
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x hx ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hw x hx), abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (hφ x hx)) (hw x hx)

/-- A model preserves the correlation with any dictionary atom bounded by one on `s`.
This needs neither normalization of `w` nor a constant atom. -/
theorem IsClippedModel.correlation_error {L : List (ℝ × D)} {r e f φ : X → ℝ} {T δ : ℝ}
    (h : IsClippedModel s w D T δ f L r e)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hT : 0 < T) (hδ : 0 ≤ δ) (hE : energy s w f ≤ 1)
    (hφ : φ ∈ D) (hφ₁ : ∀ x ∈ s, |φ x| ≤ 1) :
    |inner s w f φ - inner s w (synthesis L) φ| ≤ δ + 1/(2*T) := by
  have he : l1 s w e ≤ 1/(2*T) := by
    apply (le_div_iff₀ (show 0 < 2*T by positivity)).mpr
    rw [mul_comm]
    exact (h.cost_bounds hw hT.le hδ).2.trans hE
  have hdiff : inner s w f φ - inner s w (synthesis L) φ = inner s w r φ + inner s w e φ := by
    apply sub_eq_iff_eq_add.mpr
    unfold inner
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [h.decompose x]; ring
  rw [hdiff]
  exact (abs_add_le ..).trans (add_le_add (h.uniform φ hφ) ((abs_inner_le_l1 hw hφ₁).trans he))

private theorem abs_synthesis_le_corr (hD : ∀ φ ∈ D, ∀ x, |φ x| ≤ 1) (L : List (ℝ × D)) (x : X) :
    |synthesis L x| ≤ coeffMass L := by
  rw [synthesis_eq_fin_sum, coeffMass_eq_fin_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hD _ (L.get j).2.property x)

/-- Approximate all odd slots together and then all even slots. Each list also
preserves **every** atom correlation, for the very same witnesses used in the
four-form estimate. The constant word need not be a dictionary member. -/
theorem two_stage_atom_models (Q : FourForm X) (f : X → ℝ) {K σ₁ σ₂ T₁ T₂ δ₁ δ₂ : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (h1 : ∑ x ∈ s, w x = 1) (hK : 0 ≤ K)
    (hT₁ : 1 ≤ T₁) (hT₂ : 1 ≤ T₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hf : ∀ x, |f x| ≤ 1) (hD : ∀ φ ∈ D, ∀ x, |φ x| ≤ 1)
    (hodd : PairBound (oddPair Q f) s w D K σ₁ (δ₁/T₁))
    (heven : ∀ a : X → ℝ, (∀ x, |a x| ≤ 1) → PairBound (evenPair Q a) s w D K σ₂ (δ₂/T₂)) :
    ∃ L₁ L₂ : List (ℝ × D), coeffMass L₁ ≤ 1/δ₁ ∧ coeffMass L₂ ≤ 1/δ₂ ∧
      (∀ φ ∈ D, |inner s w f φ - inner s w (synthesis L₁) φ| ≤ δ₁+1/(2*T₁)) ∧
      (∀ φ ∈ D, |inner s w f φ - inner s w (synthesis L₂) φ| ≤ δ₂+1/(2*T₂)) ∧
      |Q f f f f - Q (synthesis L₁) (synthesis L₂) (synthesis L₁) (synthesis L₂)| ≤
        errBound K σ₁ T₁ + errBound K σ₂ T₂ / δ₁^2 := by
  have hE := energy_le_one hw h1 (fun x _ ↦ hf x)
  have stage {T δ : ℝ} (hT : 1 ≤ T) (hd : 0 < δ) :
      ∃ (L : List (ℝ × D)) (r e : X → ℝ), IsClippedModel s w D T δ f L r e ∧
        coeffMass L ≤ 1/δ ∧ ∀ φ ∈ D, |inner s w f φ - inner s w (synthesis L) φ| ≤ δ+1/(2*T) := by
    have hT' : 0 < T := zero_lt_one.trans_le hT
    obtain ⟨L, r, e, hm⟩ := clipped_greedy_finset hw h1 (fun φ hφ x _ ↦ hD φ hφ x)
      hT'.le hd f (fun x ↦ (hf x).trans hT)
    refine ⟨L, r, e, hm, ?_, fun φ hφ ↦ hm.correlation_error hw hT' hd.le hE hφ
      (fun x _ ↦ hD φ hφ x)⟩
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    exact (hm.cost_bounds hw hT'.le hd.le).1.trans hE
  obtain ⟨L₁, r₁, e₁, hm₁, hmass₁, hcorr₁⟩ := stage hT₁ hδ₁
  obtain ⟨L₂, r₂, e₂, hm₂, hmass₂, hcorr₂⟩ := stage hT₂ hδ₂
  refine ⟨L₁, L₂, hmass₁, hmass₂, hcorr₁, hcorr₂, ?_⟩
  let a := δ₁ • synthesis L₁
  have ha : ∀ x, |a x| ≤ 1 := fun x ↦ by
    dsimp [a]
    rw [abs_mul, abs_of_pos hδ₁]
    exact (mul_le_mul_of_nonneg_left ((abs_synthesis_le_corr hD L₁ x).trans hmass₁) hδ₁.le).trans_eq
      (by field_simp)
  have hodd' : |Q f f f f - Q (synthesis L₁) f (synthesis L₁) f| ≤ errBound K σ₁ T₁ :=
    pair_replace _ hw h1 hK hT₁ hδ₁ hodd.marginal hodd.inverse hf hm₁
  have hbound := heven a ha
  have heven' : |Q a f a f - Q a (synthesis L₂) a (synthesis L₂)| ≤ errBound K σ₂ T₂ :=
    pair_replace _ hw h1 hK hT₂ hδ₂ hbound.marginal hbound.inverse hf hm₂
  refine (abs_sub_le _ (Q (synthesis L₁) f (synthesis L₁) f) _).trans (add_le_add hodd' ?_)
  apply (le_div_iff₀ (sq_pos_of_pos hδ₁)).mpr
  dsimp only [a] at heven'
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← sq,
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg δ₁)] at heven'
  rwa [mul_comm]

/-- The real even chirps on positive roots; membership supplies parameters, not a
chosen parametrization. -/
abbrev terminalAtoms (n : ℕ) : Set (Fin n → ℝ) :=
  {φ | ∃ a b c : ℝ, φ = Terminal.atom a b c}

theorem terminalAtoms_bounded {n : ℕ} : ∀ φ ∈ terminalAtoms n, ∀ i, |φ i| ≤ 1 := by
  rintro _ ⟨a, b, c, rfl⟩ i
  rw [Terminal.atom, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)

/-- The weighted correlation specializes to the parity module's unsigned-root average. -/
theorem inner_uniform_atom {n : ℕ} (f : Fin n → ℝ) (a b c : ℝ) :
    inner Finset.univ (DenseRoots.uniformWeight n) f (Terminal.atom a b c) =
      Terminal.atomMean f a b c := by
  unfold inner DenseRoots.uniformWeight Terminal.atomMean
  rw [← Finset.mul_sum]
  ring

/-- Translate an all-atom correlation conclusion into the input of `Terminal.parityScore_lower`. -/
theorem terminal_correlation_iff {n : ℕ} (f g : Fin n → ℝ) (ε : ℝ) :
    (∀ φ ∈ terminalAtoms n, |inner Finset.univ (DenseRoots.uniformWeight n) f φ -
      inner Finset.univ (DenseRoots.uniformWeight n) g φ| ≤ ε) ↔
    ∀ a b c : ℝ, |Terminal.atomMean f a b c - Terminal.atomMean g a b c| ≤ ε := by
  constructor
  · intro h a b c
    simpa only [inner_uniform_atom] using h (Terminal.atom a b c) ⟨a, b, c, rfl⟩
  · rintro h _ ⟨a, b, c, rfl⟩
    simpa only [inner_uniform_atom] using h a b c

/-- Give one numerical chirp term for each list position, including repeated atoms.
For `ChirpWindow.profile n t`, take `t j := ⟨weight j, a j, b j, c j⟩`:
`Terminal.atom` is definitionally the positive-root `Bias.atom` used there. -/
theorem exists_chirp_arrays {n : ℕ} (L : List (ℝ × terminalAtoms n)) :
    ∃ weight a b c : Fin L.length → ℝ,
      coeffMass L = ∑ j, |weight j| ∧
      ∀ i, synthesis L i = ∑ j, weight j * Terminal.atom (a j) (b j) (c j) i := by
  choose a b c hatom using fun j : Fin L.length ↦
    (show ∃ a b c : ℝ, (L.get j).2.val = Terminal.atom a b c from (L.get j).2.property)
  refine ⟨fun j ↦ (L.get j).1, a, b, c, coeffMass_eq_fin_sum L, ?_⟩
  intro i
  rw [synthesis_eq_fin_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hatom j]

end

end Erdos773.Clip
