import Submission.Routes
import Submission.PathCount
import Submission.TransferHost

namespace Apex571.RouteLift
open Finset SimpleGraph Function
open scoped Classical

variable {W : Type} {m : ℕ} {G : SimpleGraph W} {s t : W} (R : Routing m G s t)

noncomputable abbrev X : Finset W := R.P.image firstB
noncomputable abbrev Y : Finset W := R.P.image lastB
abbrev Site := ↥(X R) ⊕ ↥(Y R)

def Rel (x : X R) (y : Y R) : Prop := ∃ p ∈ R.P, firstB p = x.val ∧ lastB p = y.val
abbrev Q := BicliqueLower571.host (Rel R)
def side : Site R → Bool := Sum.elim (fun _ => false) (fun _ => true)
def label : Site R → W := Sum.elim Subtype.val Subtype.val

theorem proper : Proper (Q R) (side R) := by
  rintro (x | y) (x' | y') h
  · exact False.elim h
  · exact Bool.false_ne_true
  · exact Bool.false_ne_true.symm
  · exact False.elim h

theorem first_adj {p} (hp : p ∈ R.P) : G.Adj s (firstB p) := by
  obtain ⟨⟨_, hw⟩, hs, _⟩ := R.valid p hp
  rw [← hs]
  exact hw 0

theorem last_adj {p} (hp : p ∈ R.P) : G.Adj t (lastB p) := by
  obtain ⟨⟨_, hw⟩, _, ht⟩ := R.valid p hp
  have hi : lastB p = p (Fin.last (m+2)).castSucc := by
    apply congrArg p
    apply Fin.ext
    change 1 + (m+1) = m+2
    omega
  rw [← ht, hi]
  exact (hw (Fin.last (m+2))).symm

theorem order_le [Fintype W] {D : ℕ} (hD : ∀ v, deg G v ≤ D) :
    Fintype.card (Site R) ≤ 2 * D := by
  classical
  have hx : X R ⊆ G.neighborFinset s := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    exact (G.mem_neighborFinset _ _).mpr (first_adj R hp)
  have hy : Y R ⊆ G.neighborFinset t := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    exact (G.mem_neighborFinset _ _).mpr (last_adj R hp)
  have h₁ := (card_le_card hx).trans (hD s)
  have h₂ := (card_le_card hy).trans (hD t)
  simpa only [Site, Fintype.card_sum, Fintype.card_coe, two_mul] using Nat.add_le_add h₁ h₂

/-- The kept paths are in bijection with ordered incidences, hence with undirected edges. -/
theorem edge_count : ec (Q R) = R.P.card := by
  let T := {z : X R × Y R // Rel R z.1 z.2}
  let entry (p : R.P) : T :=
    ⟨(⟨firstB p.val, mem_image_of_mem _ p.property⟩,
      ⟨lastB p.val, mem_image_of_mem _ p.property⟩), p.val, p.property, rfl, rfl⟩
  have hi : Injective entry := by
    intro p q h
    exact Subtype.ext (R.pair _ p.property _ q.property
      (congrArg (fun z : T => z.val.1.val) h) (congrArg (fun z : T => z.val.2.val) h))
  have hs : Surjective entry := by
    rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨p, hp, hx, hy⟩ := h
    exact ⟨⟨p, hp⟩, Subtype.ext (Prod.ext (Subtype.ext hx) (Subtype.ext hy))⟩
  calc
    ec (Q R) = Nat.card T := BicliqueLower571.card_edgeFinset_host (Rel R)
    _ = Nat.card ↥R.P := (Nat.card_congr (Equiv.ofBijective entry ⟨hi, hs⟩)).symm
    _ = R.P.card := by simp

/-- The two stars and the connections, before restricting them to a pattern. -/
def root (s t : W) : Bool → W
  | false => s
  | true => t

def inside (pi : R.P × Fin m) : W := via pi.1.val pi.2

def routedLabel : Bool ⊕ (Site R ⊕ (R.P × Fin m)) → W :=
  Sum.elim (root s t) (Sum.elim (label R) (inside R))

theorem connection_path {p} (hp : p ∈ R.P) : IsPath G (connection p) :=
  PathCount.isPath_seg (R.valid _ hp).1 1 (m+1) (by omega)

theorem star_adj (z : Site R) : G.Adj (root s t (side R z)) (label R z) := by
  cases z with
  | inl x =>
    obtain ⟨p, hp, he⟩ := mem_image.mp x.property
    change G.Adj s x.val
    rw [← he]; exact first_adj R hp
  | inr y =>
    obtain ⟨p, hp, he⟩ := mem_image.mp y.property
    change G.Adj t y.val
    rw [← he]; exact last_adj R hp

theorem label_inj : Injective (label R) := by
  refine Subtype.val_injective.sumElim Subtype.val_injective ?_
  intro x y
  obtain ⟨p, hp, hx⟩ := mem_image.mp x.property
  obtain ⟨q, hq, hy⟩ := mem_image.mp y.property
  rw [← hx, ← hy]
  exact R.roles p hp q hq

private theorem label_cases (z : Site R) :
    (∃ p ∈ R.P, firstB p = label R z) ∨ (∃ p ∈ R.P, lastB p = label R z) := by
  cases z with
  | inl x => exact Or.inl (mem_image.mp x.property)
  | inr y => exact Or.inr (mem_image.mp y.property)

private theorem root_inj (hne : R.P.Nonempty) : Injective (root s t) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨⟨hi, _⟩, hs, ht⟩ := R.valid _ hp
  have hst : s ≠ t := by
    intro h
    have hij := congrArg Fin.val (hi (hs.trans (h.trans ht.symm)))
    change 0 = m+3 at hij
    omega
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (hst h).elim
  · exact (hst h.symm).elim
  · rfl

private theorem root_ne_connection {p} (hp : p ∈ R.P) (a : Bool) (i : Fin ((m+1)+1)) :
    root s t a ≠ connection p i := by
  obtain ⟨⟨hi, _⟩, hs, ht⟩ := R.valid _ hp
  cases a <;> intro h
  · have hij := congrArg Fin.val (hi (hs.trans h))
    change 0 = 1 + i.val at hij
    omega
  · have hij := congrArg Fin.val (hi (ht.trans h))
    change m+3 = 1 + i.val at hij
    omega

private theorem inside_inj : Injective (inside R) := by
  rintro ⟨p, i⟩ ⟨q, j⟩ h
  have hpq : p = q := by
    by_contra hne
    exact R.offOther _ p.property _ q.property (fun he => hne (Subtype.ext he)) i j h
  subst q
  have hij : i.succ.castSucc = j.succ.castSucc := (connection_path R p.property).1 h
  exact Prod.ext rfl (by simpa using hij)

/-- Injectivity of *all* the routed labels, with shared branch endpoints named only once. -/
theorem routed_inj (hne : R.P.Nonempty) : Injective (routedLabel R) := by
  have sep (z : Site R) (pi : R.P × Fin m) : label R z ≠ inside R pi := by
    rcases label_cases R z with ⟨q, hq, he⟩ | ⟨q, hq, he⟩ <;> rw [← he]
    · exact (R.offBranch _ pi.1.property pi.2 _ hq).1.symm
    · exact (R.offBranch _ pi.1.property pi.2 _ hq).2.symm
  apply (root_inj R hne).sumElim ((label_inj R).sumElim (inside_inj R) sep)
  rintro a (z | pi)
  · change root s t a ≠ label R z
    rcases label_cases R z with ⟨p, hp, he⟩ | ⟨p, hp, he⟩ <;> rw [← he]
    · exact root_ne_connection R hp a 0
    · exact root_ne_connection R hp a (Fin.last (m+1))
  · exact root_ne_connection R pi.1.property a pi.2.succ.castSucc

end Apex571.RouteLift
