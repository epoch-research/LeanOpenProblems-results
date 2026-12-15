import Submission.Base
import Submission.HarmLawIdent

/-! Existence of the two positive, rapidly decreasing harmonic weights. -/

set_option autoImplicit false

namespace E970.Harm.LawAux

/-- Both terms of the Dickman representation are rapidly decreasing, since
`s/(s-1)` is bounded on the whole domain of the sum formula. -/
lemma fg_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 2 ≤ s → f s + g s ≤ C / s^k := by
  obtain ⟨C, hc, hD⟩ := D_decay k
  have hc0 : 0 < C := by linarith
  refine ⟨C + 2 * (C * 2^k), by positivity, ?_⟩
  intro s hs
  have hr : s / (s-1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < s-1)]
    linarith
  have hb : D (s-1) ≤ (C * 2^k) / s^k :=
    (hD _ (by linarith)).trans (shift_bound hc0.le hs k)
  rw [fg_sum hs]
  calc
    D s + s / (s-1) * D (s-1) ≤ C / s^k + 2 * ((C * 2^k) / s^k) :=
      add_le_add (hD s (by linarith)) (mul_le_mul hr hb (D_pos _).le (by norm_num))
    _ = (C + 2 * (C * 2^k)) / s^k := by ring

end E970.Harm.LawAux

namespace E970.Harm
open Real
noncomputable section
structure Law (f g : ℝ → ℝ) : Prop where
  fcont : ContinuousOn f (Set.Ici 2)
  gcont : ContinuousOn g (Set.Ici 1)
  fpos : ∀ s : ℝ, 2 ≤ s → 0 < f s
  gpos : ∀ s : ℝ, 1 ≤ s → 0 < g s
  fmono : AntitoneOn f (Set.Ici 2)
  gmono : AntitoneOn g (Set.Ici 1)
  f2 : f 2 = 2
  g3 : ∀ s : ℝ, 1 ≤ s → s ≤ 3 → g s = 1
  fint : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
    f a - f b = ∫ v in (a-1)..(b-1), ((v+1)/v^2) * g v
  gint : ∀ a b : ℝ, 3 ≤ a → a ≤ b →
    g a - g b = ∫ v in (a-1)..(b-1), ((v+1)/v^2) * f v
  decay : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 2 ≤ s → f s + g s ≤ C / s^k

theorem law_exists : ∃ f g : ℝ → ℝ, Law f g := by
  refine ⟨LawAux.f, LawAux.g, ?_⟩
  exact
    { fcont := LawAux.f_cont.continuousOn
      gcont := LawAux.g_cont.continuousOn
      fpos := fun s hs => (LawAux.fg_pos (show 1 ≤ s by linarith)).1
      gpos := fun _ hs => (LawAux.fg_pos hs).2
      fmono := LawAux.f_antitone.antitoneOn _
      gmono := LawAux.g_antitone.antitoneOn _
      f2 := LawAux.f_init le_rfl
      g3 := fun _ _ hs => LawAux.g_init hs
      fint := fun _ _ ha hab => LawAux.f_sub ha hab
      gint := fun _ _ ha hab => LawAux.g_sub ha hab
      decay := LawAux.fg_decay }

end
end E970.Harm
