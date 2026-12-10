import Submission.ClipModel

/-! Paired replacement with a genuinely bounded inverse test and a marginal estimate. -/
namespace Erdos773.Clip

open scoped BigOperators

variable {X : Type*} {s : Finset X} {w : X → ℝ} {D : Set (X → ℝ)}

theorem l1_le_of_energy_le_one (hw : ∀ x ∈ s, 0 ≤ w x) (h1 : ∑ x ∈ s, w x = 1)
    {v : X → ℝ} (hv : energy s w v ≤ 1) : l1 s w v ≤ 1 := by
  have h : l1 s w v ≤ ((∑ x ∈ s, w x) + energy s w v) / 2 := calc
    _ ≤ ∑ x ∈ s, w x * ((1 + v x ^ 2)/2) := Finset.sum_le_sum fun x hx ↦ by
      apply mul_le_mul_of_nonneg_left _ (hw x hx)
      nlinarith [sq_nonneg (|v x| - 1), sq_abs (v x)]
    _ = _ := by unfold energy; rw [add_div, Finset.sum_div, Finset.sum_div,
                  ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  linarith

private theorem coeffMass_nonneg' (L : List (ℝ × D)) : 0 ≤ coeffMass L := by
  induction L with
  | nil => simp [coeffMass]
  | cons a L ih => change 0 ≤ |a.1| + coeffMass L; exact add_nonneg (abs_nonneg _) ih

abbrev Tests (s : Finset X) (w : X → ℝ) (D : Set (X → ℝ)) (u : ℝ) (f : X → ℝ) :=
  ∀ φ ∈ D, |inner s w f φ| ≤ u

/-- `r/T` meets a disk-bounded inverse correlation threshold when `r` is a clipped residual. -/
theorem tests_rescale {T δ : ℝ} (hT : 0 < T) {r : X → ℝ} (hr : Tests s w D δ r) :
    Tests s w D (δ/T) (T⁻¹ • r) := by
  intro φ hφ
  have h : inner s w (T⁻¹ • r) φ = inner s w r φ / T := by
    unfold inner
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x hx ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h,abs_div,abs_of_pos hT]
  exact div_le_div_of_nonneg_right (hr φ hφ) hT.le

/-- Replacing two *opposing* slots simultaneously avoids multiplying the test error by the
atom norm of its own approximant.  The other two slots have already been fixed in `P`. -/
theorem pair_replace (P : LinearMap.BilinForm ℝ (X → ℝ)) {K σ T δ : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (h1 : ∑ x ∈ s, w x = 1)
    (hK : 0 ≤ K) (hT : 1 ≤ T) (hδ : 0 < δ)
    (hmarg : ∀ a b, |P a b| ≤ K * l1 s w a * l1 s w b)
    (hinv : ∀ (a b : X → ℝ), (∀ x, |a x| ≤ 1) → (∀ x, |b x| ≤ 1) →
      Tests s w D (δ/T) a → |P a b| ≤ σ ∧ |P b a| ≤ σ)
    {f r e : X → ℝ} {L : List (ℝ × D)} (hf : ∀ x, |f x| ≤ 1)
    (h : IsClippedModel s w D T δ f L r e) :
    |P f f - P (synthesis L) (synthesis L)| ≤
      (2*T+T^2)*σ + K*(4/(2*T)+(1/(2*T))^2) := by
  have hT' : 0 < T := by linarith
  let E := 1/(2*T)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hfe := energy_le_one hw h1 (fun x _ ↦ hf x)
  have hnorm : energy s w r ≤ 1 := by
    linarith only [h.budget, hfe, mul_nonneg hδ.le (coeffMass_nonneg' L),
      mul_nonneg (show 0 ≤ 2*T by positivity) (l1_nonneg hw e)]
  have hl : l1 s w r ≤ 1 := l1_le_of_energy_le_one hw h1 hnorm
  have hl' : l1 s w f ≤ 1 := l1_le_of_energy_le_one hw h1 hfe
  have he : l1 s w e ≤ E := by
    apply (le_div_iff₀ (show 0 < 2*T by positivity)).2
    nlinarith only [h.budget, hfe, mul_nonneg hδ.le (coeffMass_nonneg' L), energy_nonneg hw r]
  let k := T⁻¹ • r
  have hk : ∀ x, |k x| ≤ 1 := fun x ↦ by
    dsimp only [k, Pi.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_inv, abs_of_pos hT']
    exact (inv_mul_le_iff₀ hT').2 (by simpa using h.bounded x)
  have hkr : T • k = r := by dsimp [k]; simp [smul_smul, hT'.ne']
  have ht : Tests s w D (δ/T) k := tests_rescale hT' h.uniform
  obtain ⟨ha,hb⟩ := hinv k f hk hf ht
  obtain ⟨hc,_⟩ := hinv k k hk hk ht
  have hA : |P r f| ≤ T*σ ∧ |P f r| ≤ T*σ ∧ |P r r| ≤ T^2*σ := by
    rw [← hkr]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hT']
    exact ⟨mul_le_mul_of_nonneg_left ha hT'.le, mul_le_mul_of_nonneg_left hb hT'.le,
      by rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hT'.le) hT'.le⟩
  have bnd (a b : X → ℝ) (A B : ℝ) (ha : l1 s w a ≤ A) (hb : l1 s w b ≤ B) :
      |P a b| ≤ K*A*B := calc
    |P a b| ≤ _ := hmarg a b
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ha hK) hb (l1_nonneg hw b)
      (mul_nonneg hK ((l1_nonneg hw a).trans ha))
  have he1 : |P e f| ≤ K*E := by simpa using bnd e f E 1 he hl'
  have he2 : |P f e| ≤ K*E := by simpa using bnd f e 1 E hl' he
  have he3 : |P e r| ≤ K*E := by simpa using bnd e r E 1 he hl
  have he4 : |P r e| ≤ K*E := by simpa using bnd r e 1 E hl he
  have he5 := bnd e e E E he he
  have hg : synthesis L = f-r-e := by ext x; simpa only [Pi.sub_apply] using
    (show synthesis L x = f x - r x - e x by linarith only [h.decompose x])
  rw [hg, map_sub, map_sub]
  simp only [LinearMap.sub_apply, map_sub]
  change _ ≤ (2*T+T^2)*σ + K*(4/(2*T)+E^2)
  rw [show 4/(2*T) = 4*E by dsimp only [E]; ring]
  rcases abs_le.mp hA.1 with ⟨a,b⟩
  rcases abs_le.mp hA.2.1 with ⟨c,d⟩
  rcases abs_le.mp hA.2.2 with ⟨e₁,e₂⟩
  rcases abs_le.mp he1 with ⟨u1,v1⟩
  rcases abs_le.mp he2 with ⟨u2,v2⟩
  rcases abs_le.mp he3 with ⟨u3,v3⟩
  rcases abs_le.mp he4 with ⟨u4,v4⟩
  rcases abs_le.mp he5 with ⟨u5,v5⟩
  apply abs_le.mpr
  constructor <;> linarith only [a,b,c,d,e₁,e₂,u1,u2,u3,u4,u5,v1,v2,v3,v4,v5]

#print axioms pair_replace
end Erdos773.Clip

namespace Erdos773.Clip

noncomputable section

variable {X : Type*} {s : Finset X} {w : X → ℝ} {D : Set (X → ℝ)}

abbrev FourForm (X : Type*) := (X → ℝ) →ₗ[ℝ] (X → ℝ) →ₗ[ℝ] LinearMap.BilinForm ℝ (X → ℝ)

def oddPair (Q : FourForm X) (b : X → ℝ) : LinearMap.BilinForm ℝ (X → ℝ) :=
  LinearMap.mk₂ ℝ (fun a c ↦ Q a b c b) (by intros; simp) (by intros; simp)
    (by intros; simp) (by intros; simp)

def evenPair (Q : FourForm X) (a : X → ℝ) : LinearMap.BilinForm ℝ (X → ℝ) :=
  LinearMap.mk₂ ℝ (fun b d ↦ Q a b a d) (by intros; simp) (by intros; simp)
    (by intros; simp) (by intros; simp)

/-- Finite hypotheses in a pair test with the other two slots fixed. Only a bounded-target
inverse is asked for, and all uncontrolled inputs in the inverse are also bounded. -/
structure PairBound (P : LinearMap.BilinForm ℝ (X → ℝ)) (s : Finset X) (w : X → ℝ)
    (D : Set (X → ℝ)) (K σ u : ℝ) : Prop where
  marginal : ∀ a b, |P a b| ≤ K * l1 s w a * l1 s w b
  inverse : ∀ a b, (∀ x, |a x| ≤ 1) → (∀ x, |b x| ≤ 1) → Tests s w D u a →
    |P a b| ≤ σ ∧ |P b a| ≤ σ

def errBound (K σ T : ℝ) := (2*T+T^2)*σ + K*(4/(2*T)+(1/(2*T))^2)

private theorem mass_le {L : List (ℝ × D)} {r e f : X → ℝ} {T δ : ℝ}
    (h : IsClippedModel s w D T δ f L r e)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hT : 0 < T) (hd : 0 < δ) (hE : energy s w f ≤ 1) :
    coeffMass L ≤ 1/δ := by
  apply (le_div_iff₀ hd).mpr
  nlinarith only [h.budget, hE, mul_nonneg (show 0 ≤ 2*T by positivity) (l1_nonneg hw e),
    energy_nonneg hw r]

private theorem abs_synthesis_le (hD : ∀ φ ∈ D, ∀ x, |φ x| ≤ 1) (L : List (ℝ × D)) (x : X) :
    |synthesis L x| ≤ coeffMass L := by
  induction L with
  | nil => simp [synthesis, coeffMass]
  | cons a L ih =>
    change |a.1 * a.2.val x + synthesis L x| ≤ |a.1| + coeffMass L
    apply le_trans (abs_add_le ..)
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hD _ a.2.property x)) ih

def mean (s : Finset X) (w v : X → ℝ) : ℝ := ∑ x ∈ s, w x * v x

theorem IsClippedModel.mean_error {L : List (ℝ × D)} {r e f : X → ℝ} {T δ : ℝ}
    (h : IsClippedModel s w D T δ f L r e)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hT : 0 < T) (hδ : 0 ≤ δ) (hE : energy s w f ≤ 1)
    (hD1 : (fun _ : X ↦ (1:ℝ)) ∈ D) :
    |mean s w f - mean s w (synthesis L)| ≤ δ+1/(2*T) := by
  have he : l1 s w e ≤ 1/(2*T) := by
    apply (le_div_iff₀ (show 0 < 2*T by positivity)).mpr
    nlinarith only [h.budget, hE, mul_nonneg hδ (coeffMass_nonneg' L), energy_nonneg hw r]
  have hmean : mean s w f = mean s w (synthesis L) + mean s w r + mean s w e := by
    unfold mean
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [h.decompose x]; ring
  have hr : |mean s w r| ≤ δ := by simpa [mean, inner] using h.uniform _ hD1
  rw [hmean, show mean s w (synthesis L)+mean s w r+mean s w e-mean s w (synthesis L) =
      mean s w r + mean s w e by ring]
  apply (abs_add_le ..).trans (add_le_add hr (_root_.le_trans ?_ he))
  unfold mean l1
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hw x hx)]

/-- First approximate the two odd slots together, then both even slots to a finer threshold.
All outputs are signed atom sums with explicit coefficient/mean bounds. -/
theorem two_stage_models (Q : FourForm X) (f : X → ℝ) {K σ₁ σ₂ T₁ T₂ δ₁ δ₂ : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (h1 : ∑ x ∈ s, w x = 1) (hK : 0 ≤ K)
    (hT₁ : 1 ≤ T₁) (hT₂ : 1 ≤ T₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hf : ∀ x, |f x| ≤ 1) (hD : ∀ φ ∈ D, ∀ x, |φ x| ≤ 1)
    (hconst : (fun _ : X ↦ (1:ℝ)) ∈ D)
    (hodd : PairBound (oddPair Q f) s w D K σ₁ (δ₁/T₁))
    (heven : ∀ a : X → ℝ, (∀ x, |a x| ≤ 1) → PairBound (evenPair Q a) s w D K σ₂ (δ₂/T₂)) :
    ∃ L₁ L₂ : List (ℝ × D), coeffMass L₁ ≤ 1/δ₁ ∧ coeffMass L₂ ≤ 1/δ₂ ∧
      |mean s w f - mean s w (synthesis L₁)| ≤ δ₁+1/(2*T₁) ∧
      |mean s w f - mean s w (synthesis L₂)| ≤ δ₂+1/(2*T₂) ∧
      |Q f f f f - Q (synthesis L₁) (synthesis L₂) (synthesis L₁) (synthesis L₂)| ≤
      errBound K σ₁ T₁ + errBound K σ₂ T₂ / δ₁^2 := by
  have hE := energy_le_one hw h1 (fun x _ ↦ hf x)
  have ht1 : 0 < T₁ := by linarith
  have ht2 : 0 < T₂ := by linarith
  obtain ⟨L₁,r₁,e₁,hm₁⟩ := clipped_greedy_finset hw h1 (fun φ hφ x _ ↦ hD φ hφ x)
    ht1.le hδ₁ f (fun x ↦ (hf x).trans hT₁)
  obtain ⟨L₂,r₂,e₂,hm₂⟩ := clipped_greedy_finset hw h1 (fun φ hφ x _ ↦ hD φ hφ x)
    ht2.le hδ₂ f (fun x ↦ (hf x).trans hT₂)
  have hmass := mass_le hm₁ hw ht1 hδ₁ hE
  refine ⟨L₁,L₂,hmass,mass_le hm₂ hw ht2 hδ₂ hE,
    hm₁.mean_error hw ht1 hδ₁.le hE hconst, hm₂.mean_error hw ht2 hδ₂.le hE hconst, ?_⟩
  let a := δ₁ • synthesis L₁
  have ha : ∀ x, |a x| ≤ 1 := fun x ↦ by
    dsimp [a]
    rw [abs_mul,abs_of_pos hδ₁]
    exact (mul_le_mul_of_nonneg_left ((abs_synthesis_le hD L₁ x).trans hmass) hδ₁.le).trans_eq
      (by field_simp)
  have h1' : |Q f f f f - Q (synthesis L₁) f (synthesis L₁) f| ≤ errBound K σ₁ T₁ :=
    pair_replace _ hw h1 hK hT₁ hδ₁ hodd.marginal hodd.inverse hf hm₁
  have h2' : |Q a f a f - Q a (synthesis L₂) a (synthesis L₂)| ≤ errBound K σ₂ T₂ :=
    pair_replace _ hw h1 hK hT₂ hδ₂ (heven _ ha).marginal (heven _ ha).inverse hf hm₂
  refine (abs_sub_le _ (Q (synthesis L₁) f (synthesis L₁) f) _).trans (add_le_add h1' ?_)
  apply (le_div_iff₀ (sq_pos_of_pos hδ₁)).mpr
  dsimp only [a] at h2'
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← sq,
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg δ₁)] at h2'
  rwa [mul_comm]

#print axioms two_stage_models
end
end Erdos773.Clip
