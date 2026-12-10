import Submission.E571.LinkTools
import Submission.E571.SponsorCore

/-! Even padding in a single row, with the original row endpoint reserved throughout. -/
noncomputable section
open SimpleGraph Function
open scoped Classical BigOperators
namespace Erdos571.Upper
open PathTools

/-- Alternate between the two sides of a minimum-degree sponsor graph. Each step
reserves one more vertex in the threshold requested at the previous length. -/
theorem Link.even_in_core {V : Type*} {G : SimpleGraph V} {b : V} {q A L : ℕ}
    (hq : 0 < q) {X Y : Finset V} (hl : ∀ x ∈ X, L ≤ (Y.filter (G.Adj x)).card)
    (hr : ∀ y ∈ Y, L ≤ (X.filter (fun x => G.Adj x y)).card)
    (hy : ∀ y ∈ Y, y ≠ b) (hx : ∀ x ∈ X, Link G q A x b)
    (h P : ℕ) (hL : P + 2*h ≤ L) (hA : P + 2*h ≤ A) :
    ∀ x ∈ X, Link G (q+2*h) P x b := by
  classical
  induction h generalizing P with
  | zero => simpa using fun x hmem => (hx x hmem).mono_threshold (by simpa using hA : P ≤ A)
  | succ h ih =>
    have base := ih (P+2) (by omega) (by omega)
    have mid (y) (hmem : y ∈ Y) : Link G (q+2*h+1) (P+1) y b := by
      refine Link.of_neighbors (hy y hmem) (X.filter (fun x => G.Adj x y))
        ((show P+1 < L by omega).trans_le (hr y hmem)) ?_
      intro x hm
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
      exact ⟨he.symm,base x hm⟩
    intro x hmem
    rw [show q+2*(h+1) = (q+2*h+1)+1 by omega]
    apply Link.of_neighbors ((hx x hmem).ends_ne hq) (Y.filter (G.Adj x))
      ((show P < L by omega).trans_le (hl x hmem))
    intro y hm
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hm
    exact ⟨he,mid y hm⟩

namespace HostSeq
variable {β : ℝ} (H : HostSeq β)

/-- For one fixed end `b`, all the `r+1`-link endpoints except a set of size
at most `L Δ^r / J` are also padded-link endpoints, with *the same* `b`. -/
theorem padding_row (i r h P J L A : ℕ) (hr : 1 ≤ r) (hL : P + 2*h ≤ L) (hA : J+L ≤ A) (b : H.V i) :
    ∃ D : Finset (H.V i), J * D.card ≤ L * (H.K * H.d i)^r ∧
      ∀ x, Link (H.G i) (r+1) A x b → x ∉ D → Link (H.G i) ((r+1)+2*h) P x b := by
  classical
  let G := H.G i
  let X := Finset.univ.filter (fun x => Link G (r+1) A x b)
  let W := {f : Path r →g G // f (Fin.last r) = b}
  let : Fintype W := Fintype.ofFinite _
  let Y := (Finset.univ.image (fun f : W => f.val 0)).erase b
  have hY : Y.card ≤ (H.K * H.d i)^r := calc
    _ ≤ (Finset.univ.image (fun f : W => f.val 0)).card := Finset.card_le_card (Finset.erase_subset ..)
    _ ≤ (Finset.univ : Finset W).card := Finset.card_image_le
    _ ≤ _ := by simpa only [Finset.card_univ,← Nat.card_eq_fintype_card] using card_ends H i r b
  have hleft (x) (hx : x ∈ X) : J+L ≤ (Y.filter (G.Adj x)).card := by
    have ha := (Finset.mem_filter.mp hx).2
    by_contra! hdeg
    obtain ⟨f,hx',hb,avoid⟩ := ha (Y.filter (G.Adj x)) (hdeg.le.trans hA)
    let j := (0 : Fin (r+1)).succ
    have hj₀ : j ≠ 0 := Fin.succ_ne_zero _
    have hj₁ : j ≠ Fin.last (r+1) := fun e => by have : 1 = r+1 := congrArg Fin.val e; omega
    have hyb : f j ≠ b := fun e => hj₁ (f.injective (e.trans hb.symm))
    let p : W := ⟨f.toHom.comp (dropFirst r).toHom, by simpa using hb⟩
    have hy : f j ∈ Y := Finset.mem_erase.mpr ⟨hyb, Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩
    have he : G.Adj x (f j) := hx' ▸ adj_first f.toHom
    exact avoid j hj₀ hj₁ (Finset.mem_filter.mpr ⟨hy,he⟩)
  obtain ⟨X',hsX,Y',hsY,hl,hr',hd⟩ := SponsorCore.peel G.Adj X Y L J hleft
  refine ⟨X \ X',hd.trans (Nat.mul_le_mul_left _ hY),?_⟩
  intro x hx hn
  have hmem : x ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  have hm : x ∈ X' := by by_contra h; exact hn (Finset.mem_sdiff.mpr ⟨hmem,h⟩)
  exact Link.even_in_core (q := r+1) (A := A) (by omega) hl hr'
    (fun y hy => (Finset.mem_erase.mp (hsY hy)).1) (fun x hx => (Finset.mem_filter.mp (hsX hx)).2)
    h P hL (by omega) x hm
end HostSeq
end Erdos571.Upper
