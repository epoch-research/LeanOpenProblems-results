import Submission.Proof.RectRun17
import Submission.Proof.Scheme20

/-! The paid profile-plus-core bank on the actual shell schedule. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Scheme20.Bank
open Finset Brun18.DelMeso Brun18.DelMeso.Keys
open ShelfFiscal17 DivEnergy17 BookCost17 ActualHost17

noncomputable def standard (b : Scheme20.Bank) (H g : ℕ) : Scheme ℕ Scheme20.Index :=
  b.scheme (gridW g H) (band 5 H) ShellPrice17.radius Meso17.shell

/-- Fixed count exponent `e+1`, price coefficient four. The rarity input is
split on the physical test used and only concerns its active parent keys. -/
theorem standard_ok (b : Scheme20.Bank) (x : Run) (H g e : ℕ)
    (hm : b.masks.card ≤ (gridW g H)^e) (hw : b.words.card < gridW g H)
    (cover : ∀y∈x.B, b.Witness x (gridW g H) y)
    (tiny : ∀s∈band 5 H, ∀y∈x.active (b.standard H g) s none, ∀q∈Meso17.shell s,
      Few x b.plain (primorial (gridW g H)) y q ((gridW g H)^(2*(e+1+2)+8)))
    (sparse : ∀s∈band 5 H, ∀S∈b.masks, ∀r∈b.words, b.legal S r → Scheme20.Paid (gridW g H) S →
      ∀y∈x.active (b.standard H g) s (some (S,r)), ∀q∈Meso17.shell s,
        Few x (b.profile S r) (Scheme20.span (gridW g H) S) y q ((gridW g H)^(2*(e+1+2)+8))) :
    RectRun17.Tests x (b.standard H g) H g (e+1) 4 where
  bands := rfl
  probes := rfl
  levels := rfl
  count := b.count _ _ _ _ e hm hw
  prices s _ := b.prices _ _ _ _ s
  hit := b.hits x _ _ _ _ cover
  rare := b.rare x _ _ _ _ _ tiny sparse

end Erdos970.Scheme20.Bank
