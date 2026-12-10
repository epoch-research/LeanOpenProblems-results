import Submission.UniformExtras19
/-! # Rich-elimination wrapper for the binary-scale disproof endgame -/

open Filter SimpleGraph Asymptotics
open scoped Classical Topology

namespace Erdos713.Uniform

/-- The rich-elimination lemma required on maximum-degree-controlled graphs. -/
def LawDeletion {V : ℕ → Type*} (H : ∀ b, SimpleGraph (V b))
    (bookOK : (b n : ℕ) → SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ K : ℕ, 4 ≤ K → ∀ ε : ℝ, 0 < ε → ε ≤ 1/100 →
  ∀ᶠ b : ℕ in atTop, ∀ a c : ℝ, 3/2 ≤ a → a < 2 → 0 < c →
    (a = 3/2 → Real.sqrt b ≤ 2*c) →
    ((fun n : ℕ ↦ (extremalNumber n (H b) : ℝ)) ~[atTop] (fun n ↦ c*(n:ℝ)^a)) →
  ∀ᶠ n : ℕ in atTop, ∀ J : SimpleGraph (Fin n), (H b).Free J →
    (∀ v, (J.degree v : ℝ) ≤ 4*(K:ℝ)*c*(n:ℝ)^(a-1)) →
    (1-ε)*(c*(n:ℝ)^a) ≤ J.edgeFinset.card → (J.edgeFinset.card:ℝ) ≤ 2*c*(n:ℝ)^a →
    ∃ G : SimpleGraph (Fin n), G ≤ J ∧ bookOK b n G ∧
      (J.edgeFinset.card:ℝ) ≤ G.edgeFinset.card + ε*(c*(n:ℝ)^a)

/-- Verbatim analytic form of B in `BinaryEndgame.disproof_from_interfaces`, after unfolding
its harmless definitions `Law`, `ext`, `r₀`, `coeff`, `twiceE`, `scale`. -/
theorem stageB_of_lawDeletion {V : ℕ → Type*} [∀ b, Fintype (V b)]
    (H : ∀ b, SimpleGraph (V b)) (bookOK : (b n : ℕ) → SimpleGraph (Fin n) → Prop)
    (hA : ∀ᶠ b : ℕ in atTop, 2 ≤ (H b).edgeFinset.card) (hR : LawDeletion H bookOK) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ᶠ b : ℕ in atTop, ∀ a c : ℝ,
      a ∈ Set.Ico 1 2 → 3/2 ≤ a → 0 < c → (a = 3/2 → Real.sqrt b/2 ≤ c) →
      ((fun n : ℕ ↦ (extremalNumber n (H b) : ℝ)) ~[atTop] (fun n ↦ c*(n:ℝ)^a)) →
      ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), (H b).Free G ∧ bookOK b n G ∧
        (1-δ)*(Real.sqrt ((b:ℝ)*n) * n) ≤ 2*(G.edgeFinset.card:ℝ) := by
  intro δ hδ hδ'
  have hε : 0<δ/2 := by positivity
  obtain ⟨D, hD, ht⟩ := eventual_almost_extremal (δ/2) hε
  filter_upwards [hA,hR (D+4) (by omega) (δ/2) hε (by linarith)] with b hb hdel
  intro a c ha ha' hc hl he
  have hl' : a=3/2 → Real.sqrt b≤2*c := fun h ↦ by linarith [hl h]
  have hH : H b ≠ ⊥ := by
    intro h
    have hbot : (H b).edgeFinset.card = 0 := by simp [h]
    omega
  filter_upwards [ht hH hc ha' ha.2.le he, eventual_scale_lower hc ha' hl',
    hdel a c ha' ha.2 hc hl' he,eventually_ge_atTop 1] with n hJ hsc hred hn
  obtain ⟨J,hf,hdeg,heLo,heHi⟩ := hJ
  have hd' (v : Fin n) : (J.degree v : ℝ) ≤ 4*((D+4:ℕ):ℝ)*c*(n:ℝ)^(a-1) := by
    apply (hdeg v).trans
    gcongr; push_cast; linarith [Nat.cast_nonneg (α := ℝ) D]
  obtain ⟨G,hG,hbook,hret⟩ := hred J hf hd' heLo heHi
  refine ⟨G,fun h ↦ hf (h.trans (.of_le hG)),hbook,?_⟩
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hN : (n:ℝ)^(a-1)*(n:ℝ) = (n:ℝ)^a := by rw [Real.rpow_sub_one hn'.ne', div_mul_cancel₀ _ hn'.ne']
  have hh := mul_le_mul_of_nonneg_right hsc hn'.le
  rw [mul_assoc,hN] at hh
  have hh' : Real.sqrt ((b:ℝ)*n)*n ≤ 2*(c*(n:ℝ)^a) := by linarith
  linarith [mul_le_mul_of_nonneg_left hh' (show 0≤1-δ by linarith)]

end Erdos713.Uniform
