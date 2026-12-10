import Submission.LFCompose

/-! # Finite assembly of the three independent assignments

The geometry and catalog construction come in solely through the static-fiber
certificate and the cap/coverage properties of the selected secondary masks.
`pt j t` is the `t`-th site in the `j`-th progression. -/

namespace Erdos138.LF
open Finset

/-- Given the primary coloring and masks furnished by query-set sampling, one
global assignment on the actual sites splits every one of the listed windows.
The `/16`, `/20`, and `/8` constants are those in the stage budgets, including
the factor two for repeated secondary addresses. -/
theorem finite_merge_masks {ι X Z : Type*} [DecidableEq Z] {k : ℕ}
    (T : Finset ι) (pt : ι → Fin k → X) (ℓ : X → Z) (Y V : X → ℕ) (D : ι → Finset Z)
    (s J : ℕ) (σ δF δG : ℝ) (hk : 0 < k) (hs : 0 < s) (hJ : 0 < J)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hFpos : 0 < δF) (hF' : δF ≤ 1/2) (hGpos : 0 < δG)
    (hcard : ∀ j ∈ T, (D j).card ≤ J)
    (hstatic : ∀ j ∈ T, ∀ z ∈ D j, ∃ v : ℕ,
      ∀ t : Fin k, ℓ (pt j t) = z → Y (pt j t) = v)
    (hp : Z → Bool) (F G : Z × ℕ → Bool)
    (hprimary : ∀ j ∈ T, (∀ b : Bool, σ * k ≤ ((univ.filter (fun t => hp (ℓ (pt j t)) = b)).card : ℝ)) ∨
      (∃ H : Finset Z, H.card ≤ s ∧ 9 * (k : ℝ) ≤ 10 * ((univ.filter (fun t => ℓ (pt j t) ∈ H)).card : ℝ)))
    (hFcap : ∀ j ∈ T, (((univ.filter (fun t => ℓ (pt j t) ∉ D j)).filter
      (fun t => F (ℓ (pt j t),Y (pt j t)) = true)).card : ℝ) ≤ 2 * (σ * k / 16))
    (hFlo : ∀ j ∈ T, ∀ z ∉ D j,
      let I := univ.filter (fun t => ℓ (pt j t) = z)
      2 * ((k : ℝ) / (20 * s)) ≤ I.card → ∀ b : Bool,
        δF * I.card / 8 ≤ ((I.filter (fun t => F (ℓ (pt j t),Y (pt j t)) = b)).card : ℝ))
    (hGcap : ∀ j ∈ T, ((univ.filter (fun t => G (ℓ (pt j t),V (pt j t)) = true)).card : ℝ)
        ≤ 2 * ((δF/8) * σ * k / 16))
    (hGlo : ∀ j ∈ T, ∀ z ∈ D j,
      let I := univ.filter (fun t => ℓ (pt j t) = z)
      2 * (σ * k / (16 * J)) ≤ I.card → ∀ b : Bool,
        δG * I.card / 8 ≤ ((I.filter (fun t => G (ℓ (pt j t),V (pt j t)) = b)).card : ℝ)) :
    ∃ c : X → Bool, ∀ j ∈ T, ∀ b : Bool, ∃ t : Fin k, c (pt j t) = b := by
  classical
  let c (x : X) := (hp (ℓ x) ^^ F (ℓ x,Y x)) ^^ G (ℓ x,V x)
  refine ⟨c, fun j hj b => ?_⟩
  let w (t : Fin k) := ℓ (pt j t)
  let f (t : Fin k) := F (w t,Y (pt j t))
  let g (t : Fin k) := G (w t,V (pt j t))
  let A : Finset (Fin k) := univ
  have hcA : A.card = k := by simp [A]
  have hR : 0 < (s:ℝ) := by exact_mod_cast hs
  have hJR : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have h₀ : (∀ b, σ * A.card ≤ (wordMass A (fun t => hp (w t)) b : ℝ)) ∨
      (∃ H, H.card ≤ s ∧ 9 * (A.card : ℝ) ≤ 10 * (keyMass A w H : ℝ)) := by
    simpa [A, w, wordMass, keyMass] using hprimary j hj
  have h₁ : ∀ z ∈ D j, ∃ b : Bool, ∀ i ∈ wordFiber A w z, f i = b := by
    intro z hz
    obtain ⟨v,hv⟩ := hstatic j hj z hz
    refine ⟨F (z,v), fun t ht => ?_⟩
    have he : w t = z := (mem_filter.mp ht).2
    dsimp only [f]; rw [he,hv t he]
  have h₂ : 8 * (wordMass (A.filter (fun t => w t ∉ D j)) f true : ℝ) ≤ σ * A.card := by
    rw [hcA]
    have h : (wordMass (A.filter (fun t => w t ∉ D j)) f true : ℝ) ≤ 2 * (σ*k/16) := hFcap j hj
    linarith
  have h₃ : ∀ z ∉ D j, A.card ≤ 10 * s * (wordFiber A w z).card →
      ∀ b : Bool, (δF/8) * ((wordFiber A w z).card : ℝ) ≤ (wordMass (wordFiber A w z) f b : ℝ) := by
    intro z hz hl b
    let I := wordFiber A w z
    have hlr : (k:ℝ) ≤ 10 * (s:ℝ) * (I.card : ℝ) := by rw [hcA] at hl; exact_mod_cast hl
    have hh : 2 * ((k:ℝ) / (20*s)) ≤ I.card := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have h : δF * (I.card:ℝ) / 8 ≤ (wordMass I f b : ℝ) := hFlo j hj z hz hh b
    linarith
  have h₄ : 8 * (wordMass A g true : ℝ) ≤ (δF/8) * (σ*A.card) := by
    rw [hcA]
    have h : (wordMass A g true : ℝ) ≤ 2 * ((δF/8)*σ*k/16) := hGcap j hj
    linarith
  have h₅ : ∀ z ∈ D j, σ * A.card ≤ 8 * J * ((wordFiber A w z).card : ℝ) →
      ∀ b : Bool, ∃ t ∈ wordFiber A w z, g t = b := by
    intro z hz hl b
    let I := wordFiber A w z
    have h : σ * k ≤ 8 * J * (I.card : ℝ) := by rwa [hcA] at hl
    have hh : 2 * (σ * k / (16 * J)) ≤ I.card := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have hpI : I.Nonempty := by
      by_contra! he; rw [he] at h; simp only [card_empty,Nat.cast_zero,mul_zero] at h
      exact (mul_pos hσ hkr).not_ge h
    have hI : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hpI
    have hlow : δG * (I.card:ℝ) / 8 ≤ (wordMass I g b : ℝ) := hGlo j hj z hz hh b
    have hposR : 0 < (wordMass I g b : ℝ) := lt_of_lt_of_le (by positivity) hlow
    have hpos : 0 < wordMass I g b := by exact_mod_cast hposR
    obtain ⟨t,ht⟩ := card_pos.mp hpos
    exact ⟨t,(mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  have h := compose_split A w hp f g (D j) s J σ (δF/8) hσ hσ' (by positivity) (by linarith)
      (by rw [hcA]; exact hk) (hcard j hj) h₀ h₁ h₂ h₃ h₄ h₅ b
  obtain ⟨t,_,ht⟩ := h
  exact ⟨t,ht⟩

end Erdos138.LF
