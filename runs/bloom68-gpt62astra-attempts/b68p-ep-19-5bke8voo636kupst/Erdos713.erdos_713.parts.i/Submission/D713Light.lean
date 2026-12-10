import Submission.D713LightSelect
import Submission.D713LightDrawing

/-! Light first-diagonal branch of packed-book extraction. All roots, including
the eight lines, are right spines. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack
open SimpleGraph Finset Function Filter Route Light
open scoped Classical
noncomputable section

/-- The light construction always uses right roots. Tokens include their own
root explicitly, so this oriented result does not need `θ < 1`. -/
theorem Light.rightSite (c C θ : ℝ) (hc : 0<c) (hC : 0<C) (hθ : 0<θ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (D : Deck G), D.Regular c C →
      ¬D.books.card ≤ 2*D.heavy.card → Nonempty (Site D true θ) := by
  let q := quota c C θ
  filter_upwards [abundance c C θ hc hC hθ (limit q) (max 112 (q+7))] with n supply
  intro G D reg many
  obtain ⟨t,ht,num,pos,large,⟨R⟩⟩ := supply G D reg many
  have hn : 0 < Fintype.card (Fin n) := by simpa using pos
  have T : Tokens (token D θ) q := ⟨fun y ↦ by simp [token],fun y ↦ (Nat.le_succ _).trans (token_size D hθ y),
    fun z ↦ (Nat.le_succ _).trans (owners_size D reg hc hC hθ hn z)⟩
  obtain ⟨Q⟩ := template R.toBeds (token D θ) (by omega) (by omega : q+7 ≤ t) T (by simpa using num)
  obtain ⟨P⟩ := obtain_paths R Q (local_bound D reg hc hC hθ hn) T.size
  exact ⟨(drawing R Q P).site reg hθ (by simpa using large)⟩

set_option linter.unusedVariables false in
/-- Light branch, with the same threshold interface as the heavy branch. -/
theorem lightSite (c C θ : ℝ) (hc : 0<c) (hC : 0<C) (hθ : 0<θ) (hθ' : θ<1) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (D : Deck G), D.Regular c C →
      ¬D.books.card ≤ 2*D.heavy.card → HasSite D θ := by
  filter_upwards [Light.rightSite c C θ hc hC hθ] with n place
  exact fun G D reg many ↦ ⟨true,place G D reg many⟩
end
end D713.Pack
