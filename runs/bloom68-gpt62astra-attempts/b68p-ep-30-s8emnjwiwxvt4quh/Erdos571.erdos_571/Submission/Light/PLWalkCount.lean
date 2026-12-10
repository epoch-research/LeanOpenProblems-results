import Submission.Light.PLRegion

/-! # Ordered walk windows and pinned walk keys -/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance walkCountFunDecEq {α β : Type} : DecidableEq (α→β) := fun _ _ => propDecidable _

private def step (i j : ℕ) := i+1=j ∨ j+1=i
private lemma linked_range (j : ℕ) : Linked (range (j+1)) step := by
  induction j with
  | zero => simp [Linked]
  | succ j ih => rw [range_add_one]; exact linked_insert ih (mem_range.mpr (Nat.lt_succ_self j)) (Or.inr rfl) (Or.inl rfl)

variable {V X Y : Type} [Fintype V] {G : SimpleGraph V} {Δ j : ℕ} (deg : ∀ v, G.degree v≤Δ)

include deg
lemma walk_pinned (S : Finset X) (p : X→ℕ→V) (edge : ∀ r∈S, ∀ i < j, G.Adj (p r i) (p r (i+1)))
    (det : ∀ r∈S, ∀ s∈S, (∀ i≤j, p r i=p s i) → r=s) {i : ℕ} (hi : i≤j) (v : V) :
    (slice S (fun r => p r i) v).card ≤ Δ^j := by
  have H := pin_upper deg (linked_range j) S p (by
    intro r hr x hx y hy h; rw [mem_range] at hx hy; rcases h with e|e
    · subst y; exact edge r hr x (by omega)
    · subst x; exact (edge r hr y (by omega)).symm) (fun r hr s hs h => det _ hr _ hs (fun i hi => h i (mem_range.mpr (by omega)))) (mem_range.mpr (by omega : i<j+1)) v
  simpa only [card_range,Nat.add_sub_cancel] using H

/-- If a key can be recovered from a length-j walk (the walk need not be
recoverable from the key), the same upper applies to its distinct values. -/
lemma walk_keys (S : Finset X) (key : X→Y) (p : X→ℕ→V) (edge : ∀ r∈S, ∀ i < j, G.Adj (p r i) (p r (i+1)))
    (det : ∀ r∈S, ∀ s∈S, (∀ i≤j, p r i=p s i) → key r=key s) : (S.image key).card ≤ Fintype.card V*Δ^j := by
  let A := S.image key
  have pick (x : A) := mem_image.mp x.prop
  let f (x : A) := (pick x).choose
  have hf (x : A) : f x∈S ∧ key (f x)=x.val := (pick x).choose_spec
  let q (x : A) (i : ℕ) := p (f x) i
  let B := (univ : Finset A)
  have h v := walk_pinned deg B q (fun x _ => edge _ (hf x).1) (fun x _ y _ eq => Subtype.ext ((hf x).2.symm.trans ((det _ (hf x).1 _ (hf y).1 eq).trans (hf y).2))) (i := 0) (Nat.zero_le j) v
  have hh := (card_le_fibres B (fun x => q x 0) (fun v _ => h v)).trans (Nat.mul_le_mul_right _ (card_le_univ _))
  simpa only [B,card_univ,Fintype.card_coe] using hh

end
end PP.PL
