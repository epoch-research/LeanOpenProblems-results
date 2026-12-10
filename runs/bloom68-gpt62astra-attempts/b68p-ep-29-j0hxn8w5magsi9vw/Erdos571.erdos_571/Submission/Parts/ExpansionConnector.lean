import Submission.Parts.ExpansionPattern
import Submission.Parts.ExpansionLink

/-! Reading a link connector from either end, with its host colors. -/
namespace ET
namespace Expansion

theorem adj_atPos {α : Type*} {R : α → α → Prop} {k : ℕ} {x y : α} {m : Fin k → α}
    (h : (x :: (List.ofFn m ++ [y])).IsChain R) {n : ℕ} (hn : n ≤ k) :
    R (atPos x y m n) (atPos x y m (n+1)) := by
  let p (i : Fin (k+2)) := atPos x y m i
  have he : List.ofFn p = x :: (List.ofFn m ++ [y]) := by
    rw [List.ofFn_succ, List.ofFn_succ_last (f := fun i => p i.succ)]
    have hm : (fun i : Fin k => p i.castSucc.succ) = m := funext fun i => atPos_mid x y m i
    rw [hm]
    change x :: (List.ofFn m ++ [atPos x y m (k+1)]) = _
    rw [atPos_last]
  exact List.isChain_ofFn.mp (he ▸ h : (List.ofFn p).IsChain R) n (by omega)

theorem atPos_rev {α : Type*} {k : ℕ} (x y : α) (m : Fin k → α) {n : ℕ} (hn : n ≤ k+1) :
    atPos y x (fun j => m j.rev) n = atPos x y m (k+1-n) := by
  rcases cases_pos hn with rfl | ⟨j,rfl⟩ | rfl
  · simp
  · rw [show k+1-(j.val+1) = j.rev.val+1 by simp only [Fin.val_rev]; omega, atPos_mid, atPos_mid]
  · simp

/-- Optional reversal of the internal labels, an injection even on `Fin 0`. -/
def midIndex (k : ℕ) : Bool → (Fin k ↪ Fin k)
  | false => Function.Embedding.refl _
  | true => Fin.revPerm.toEmbedding

end Expansion
namespace Link
open Expansion

variable {V : Type} {G : SimpleGraph V} {c : V → Bool} {k : ℕ} (L : Link G c k)

def branch : L.X ⊕ L.Y → V := Sum.elim L.left L.right

theorem spoke (u : L.X ⊕ L.Y) : G.Adj (L.apex (L.side u)) (L.branch u) := by
  cases u with
  | inl x => exact L.spokeL x
  | inr y => exact L.spokeR y

@[simp] theorem side_endpoint (p : L.edges) (s : Bool) : L.side (L.endpoint p s) = s := by cases s <;> rfl

/-- Position `n` on the connector, starting on side `b`. -/
def connector (p : L.edges) (b : Bool) :=
  atPos (L.branch (L.endpoint p b)) (L.branch (L.endpoint p (!b))) (fun j => L.mid p (midIndex k b j))

@[simp] theorem connector_zero (p : L.edges) (b : Bool) :
    L.connector p b 0 = L.branch (L.endpoint p b) := rfl
@[simp] theorem connector_mid (p : L.edges) (b : Bool) (j : Fin k) :
    L.connector p b (j.val+1) = L.mid p (midIndex k b j) := atPos_mid ..
@[simp] theorem connector_last (p : L.edges) (b : Bool) :
    L.connector p b (k+1) = L.branch (L.endpoint p (!b)) := atPos_last ..

theorem connector_adj (p : L.edges) (b : Bool) {n : ℕ} (hn : n ≤ k) :
    G.Adj (L.connector p b n) (L.connector p b (n+1)) := by
  cases b
  · exact adj_atPos (L.path p) hn
  · let x := L.left p.val.1
    let y := L.right p.val.2
    change G.Adj (atPos y x (fun j => L.mid p j.rev) n) (atPos y x (fun j => L.mid p j.rev) (n+1))
    rw [atPos_rev _ _ _ (by omega), atPos_rev _ _ _ (by omega), show k+1-n = (k+1-(n+1))+1 by omega]
    exact (adj_atPos (L.path p) (by omega)).symm

/-- Color forced on branch vertices on side `s`, defined even if that side is empty. -/
def branchHue (s : Bool) : Bool := !(c (L.apex s))

variable (proper : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
include proper

theorem color_branch (u : L.X ⊕ L.Y) : c (L.branch u) = L.branchHue (L.side u) :=
  Bool.eq_not_of_ne (proper (L.spoke u)).symm

theorem color_connector (p : L.edges) (b : Bool) {n : ℕ} (hn : n ≤ k+1) :
    c (L.connector p b n) = (parity n ^^ L.branchHue b) := by
  induction n with
  | zero => simp [L.color_branch proper]
  | succ n ih =>
    have h := Bool.eq_not_of_ne (proper (L.connector_adj p b (show n ≤ k by omega))).symm
    rw [h, ih (by omega), parity_succ, Bool.not_xor]

/-- A single branch pair synchronizes both apex colors. This also determines
the right color for an apex that will have no spokes in the lifted pattern. -/
theorem branchHue_xor (hne : L.edges.Nonempty) (s b : Bool) :
    L.branchHue (s ^^ b) = ((s && parity (k+1)) ^^ L.branchHue b) := by
  cases s
  · simp
  · obtain ⟨p,hp⟩ := hne
    simpa [L.color_branch proper] using L.color_connector proper ⟨p,hp⟩ b (n := k+1) (le_refl _)

end Link
end ET
