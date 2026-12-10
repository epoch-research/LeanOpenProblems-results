import Mathlib
import Submission.E101.Linear.GramBlocks
import Submission.E101.Linear.GramSites

/-!
# Nullity of the finite visible core

The hypotheses below concern labelled marks, times and velocities, not the
spectrum of the Jacobian. `site_overlap_le` counts at most two scalar rows per
shared mark. `site_energy_lower` charges an incident mark to just one of its
three nonzero coefficients on the wire. `visible_core_nullity` cancels the crop
side `R` and specializes the reuse cap to one shared mark per distinct pair.
-/

namespace E101.Gram

open Finset Matrix

noncomputable section

private lemma tripleWeights_diag (v : Fin 4 → ℝ) (a : Fin 4) : tripleWeights v a a = 0 := by
  fin_cases a <;> rfl

private lemma tripleWeights_abs_le (v : Fin 4 → ℝ) {V : ℝ} (hV : 0 ≤ V)
    (hv : ∀ i, |v i| ≤ V) (a b : Fin 4) : |tripleWeights v a b| ≤ 2 * V := by
  have h (i j) : |v i - v j| ≤ 2 * V := abs_le.mpr (by
    have := abs_le.mp (hv i); have := abs_le.mp (hv j); constructor <;> linarith)
  fin_cases a <;> fin_cases b <;> first | exact h _ _ | simpa [tripleWeights] using hV

private lemma tripleWeights_abs_ge (v : Fin 4 → ℝ) {Δ : ℝ}
    (hv : ∀ a b, a ≠ b → Δ ≤ |v a - v b|) {a b : Fin 4} (hab : a ≠ b) :
    Δ ≤ |tripleWeights v a b| := by
  fin_cases a <;> fin_cases b <;> first | contradiction | exact hv _ _ (by decide)

private lemma triple_overlap (v : Fin 4 → ℝ) {V : ℝ} (hV : 0 ≤ V)
    (hv : ∀ i, |v i| ≤ V) {i j : Fin 4} (hij : i ≠ j) :
    (∑ o, |tripleWeights v o i * tripleWeights v o j|) ≤ 2 * (2 * V) ^ 2 := by
  let f o := |tripleWeights v o i * tripleWeights v o j|
  let t := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := by simp [hij.symm]
  have hcard : t.card = 2 := by simp [t, card_erase_of_mem hj]
  calc
    _ = ∑ o ∈ t, f o := by
      apply (sum_subset (subset_univ _) ?_).symm
      intro o _ ho
      by_cases hi : o = i
      · subst o; simp [tripleWeights_diag]
      by_cases hj : o = j
      · subst o; simp [tripleWeights_diag]
      exact (ho (by simp [t, hi, hj])).elim
    _ ≤ ∑ _o ∈ t, (2 * V) ^ 2 := sum_le_sum fun o _ => by
      dsimp only [f]
      rw [abs_mul, sq]
      exact mul_le_mul (tripleWeights_abs_le v hV hv o i) (tripleWeights_abs_le v hV hv o j)
        (abs_nonneg _) (by positivity)
    _ = _ := by simp [hcard]

variable {σ ι : Type*} (L : σ → Fin 4 ↪ ι) (v : ι → ℝ)

/-- Marks using a given wire, counted by *site labels*. -/
def marks [Fintype σ] (i : ι) : Finset σ := by
  classical exact univ.filter fun s => i ∈ Set.range (L s)

@[simp] theorem mem_marks [Fintype σ] {s : σ} {i : ι} : s ∈ marks L i ↔ i ∈ Set.range (L s) := by
  classical simp [marks]

/-- Pair overlap is controlled by actual shared sites, not by the degrees. -/
theorem site_overlap_le [Fintype σ] [DecidableEq σ] {V : ℝ} (hV : 0 ≤ V) (hv : ∀ i, |v i| ≤ V)
    {i j : ι} (hij : i ≠ j) : (∑ r, |siteWeights L v r i * siteWeights L v r j|) ≤
    ((marks L i ∩ marks L j).card : ℝ) * (2 * (2 * V) ^ 2) := by
  classical
  let t := marks L i ∩ marks L j
  let f s := ∑ o, |siteWeights L v (s,o) i * siteWeights L v (s,o) j|
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ s ∈ t, f s := by
      apply (sum_subset (subset_univ _) ?_).symm
      intro s _ hs
      by_cases hi : i ∈ Set.range (L s)
      · have hj : j ∉ Set.range (L s) := fun h => hs (by simp [t, hi, h])
        simp [siteWeights_off L v s _ hj]
      · simp [siteWeights_off L v s _ hi]
    _ ≤ ∑ _s ∈ t, 2 * (2 * V) ^ 2 := by
      apply sum_le_sum
      intro s hs
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (show i ∈ Set.range (L s) ∧ j ∈ Set.range (L s) by
        simpa [t] using hs)
      have hab : a ≠ b := fun e => hij (ha.symm.trans ((congrArg (L s) e).trans hb))
      simp only [f, ← ha, ← hb, siteWeights_on]
      exact triple_overlap (v ∘ L s) hV (fun k => hv _) hab
    _ = _ := by simp [t]

private lemma mark_charge {Δ : ℝ} (hΔ : 0 ≤ Δ) (s : σ)
    (hv : ∀ a b, a ≠ b → Δ ≤ |v (L s a) - v (L s b)|) {i : ι}
    (hi : i ∈ Set.range (L s)) (z : ℝ) : Δ ^ 2 * z ^ 2 ≤ ∑ o, (siteWeights L v (s,o) i * z) ^ 2 := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨o, ho⟩ := exists_ne a
  have h := pow_le_pow_left₀ hΔ (tripleWeights_abs_ge (v ∘ L s) hv ho) 2
  calc
    _ ≤ (siteWeights L v (s,o) (L s a) * z) ^ 2 := by
      simpa only [mul_pow, siteWeights_on, sq_abs] using mul_le_mul_of_nonneg_right h (sq_nonneg z)
    _ ≤ _ := single_le_sum (fun o _ => sq_nonneg (siteWeights L v (s,o) (L s a) * z)) (mem_univ o)

/-- Coercivity of an actual diagonal wire block with degree `|(marks L i)|`. -/
theorem site_energy_lower [Fintype σ] (u : σ → ℝ) {d Δ : ℝ} (hd : 0 ≤ d) (hΔ : 0 ≤ Δ)
    (hu : ∀ s, |u s| ≤ 1) (hv : ∀ s a b, a ≠ b → Δ ≤ |v (L s a) - v (L s b)|)
    (i : ι) (h8 : 8 ≤ (marks L i).card)
    (hs : ∀ p ∈ marks L i, ∀ q ∈ marks L i, p ≠ q → d ≤ |u q - u p|) (a b : ℝ) :
    Δ ^ 2 * ((marks L i).card : ℝ) ^ 3 * d ^ 2 / 512 * (a ^ 2 + b ^ 2) ≤
      ∑ r : σ × Fin 4, (siteWeights L v r i * (a + u r.1 * b)) ^ 2 := by
  let S := marks L i
  have h := time_energy_lower_finset S u h8 hd (fun p _ => hu p) hs a b
  rw [Fintype.sum_prod_type]
  calc
    _ = Δ ^ 2 * ((S.card : ℝ) ^ 3 * d ^ 2 / 512 * (a ^ 2 + b ^ 2)) := by dsimp [S]; ring
    _ ≤ Δ ^ 2 * ∑ s ∈ S, (a + u s * b) ^ 2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = ∑ s ∈ S, Δ ^ 2 * (a + u s * b) ^ 2 := mul_sum ..
    _ ≤ ∑ s ∈ S, ∑ o, (siteWeights L v (s,o) i * (a + u s * b)) ^ 2 :=
      sum_le_sum fun s hs => mark_charge L v hΔ s (hv s) ((mem_marks L).mp hs) _
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun s => sum_nonneg fun o _ => sq_nonneg _

/-- A finite table with minimum degree `K ≥ 8` and at most `μ` shared sites
per distinct pair of labels. No rank, block energy or off-diagonal bound is assumed. -/
theorem fourJacobian_nullity_bound [Fintype σ] [DecidableEq σ] [Fintype ι] (u : σ → ℝ)
    {K d Δ V : ℝ} {μ : ℕ} (hK : 8 ≤ K) (hd : 0 ≤ d) (hΔ : 0 ≤ Δ) (hV : 0 ≤ V)
    (hu : ∀ s, |u s| ≤ 1) (hv : ∀ i, |v i| ≤ V)
    (hport : ∀ s a b, a ≠ b → Δ ≤ |v (L s a) - v (L s b)|)
    (hdeg : ∀ i, K ≤ ((marks L i).card : ℝ))
    (hsep : ∀ i, ∀ p ∈ marks L i, ∀ q ∈ marks L i, p ≠ q → d ≤ |u q - u p|)
    (hpair : ∀ i j, i ≠ j → (marks L i ∩ marks L j).card ≤ μ) :
    (nullity (fourJacobian L v u) : ℝ) * (Δ ^ 2 * K ^ 3 * d ^ 2 / 512) ^ 2 ≤
      (2 * Fintype.card ι : ℝ) ^ 2 * (2 * μ * (2 * V) ^ 2) ^ 2 := by
  have hK' : 0 ≤ K := by linarith
  apply nullity_affineRows (siteWeights L v) (fun r => u r.1) (by positivity) (by positivity)
    (fun r => hu r.1)
  · intro i a b
    have h8 : (8 : ℝ) ≤ (marks L i).card := hK.trans (hdeg i)
    apply le_trans _ (site_energy_lower L v u hd hΔ hu hport i (by exact_mod_cast h8) (hsep i) a b)
    gcongr; exact hdeg i
  · intro i j hij
    apply (site_overlap_le L v hV hv hij).trans
    have hcard : ((marks L i ∩ marks L j).card : ℝ) ≤ μ := by exact_mod_cast hpair i j hij
    apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * (2 * V) ^ 2)).trans_eq
    ring

/-- Single-crop core pass: pair-unique, minimum degree `θ R ≥ 8`, normalized
time spacing `g / R` along each wire. The real bound has **no** `R` in it. -/
theorem visible_core_nullity [Fintype σ] [DecidableEq σ] [Fintype ι] (u : σ → ℝ)
    {B θ R g Δ V : ℝ} (hR : 0 < R) (h8 : 8 ≤ θ * R) (hg : 0 < g) (hΔ : 0 < Δ) (hV : 0 ≤ V)
    (hn : (Fintype.card ι : ℝ) ≤ B * R) (hu : ∀ s, |u s| ≤ 1) (hv : ∀ i, |v i| ≤ V)
    (hport : ∀ s a b, a ≠ b → Δ ≤ |v (L s a) - v (L s b)|)
    (hdeg : ∀ i, θ * R ≤ ((marks L i).card : ℝ))
    (hsep : ∀ i, ∀ p ∈ marks L i, ∀ q ∈ marks L i, p ≠ q → g / R ≤ |u q - u p|)
    (hpair : ∀ i j, i ≠ j → (marks L i ∩ marks L j).card ≤ 1) :
    (nullity (fourJacobian L v u) : ℝ) ≤
      (2 * B * (2 * (2 * V) ^ 2) / (Δ ^ 2 * θ ^ 3 * g ^ 2 / 512)) ^ 2 := by
  let c := Δ ^ 2 * θ ^ 3 * g ^ 2 / 512
  have hθ : 0 < θ := pos_of_mul_pos_left (by linarith : 0 < θ * R) hR.le
  have hc : 0 < c := by dsimp [c]; positivity
  have h := fourJacobian_nullity_bound L v u h8 (div_nonneg hg.le hR.le) hΔ.le hV hu hv hport hdeg hsep hpair
  have he : Δ ^ 2 * (θ * R) ^ 3 * (g / R) ^ 2 / 512 = c * R := by dsimp [c]; field_simp
  rw [he] at h
  change _ ≤ (_ / c) ^ 2
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hc)]
  apply le_of_mul_le_mul_right (a := R ^ 2) _ (sq_pos_of_pos hR)
  calc
    _ = (nullity (fourJacobian L v u) : ℝ) * (c * R) ^ 2 := by ring
    _ ≤ (2 * Fintype.card ι : ℝ) ^ 2 * (2 * (2 * V) ^ 2) ^ 2 := by simpa using h
    _ ≤ (2 * (B * R)) ^ 2 * (2 * (2 * V) ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

end

end E101.Gram
