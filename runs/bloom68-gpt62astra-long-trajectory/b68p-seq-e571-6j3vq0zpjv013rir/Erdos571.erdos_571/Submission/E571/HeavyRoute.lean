import Submission.E571.HeavyPath
import Submission.E571.HeavyBush

/-! Pad from a bushy old vertex to a leaf, and join that leaf to the opposite
old vertex by alternating rich links. Reservations grow at each splice. -/

namespace E571.Heavy
open Finset Function SimpleGraph
variable {V : Type} {G : SimpleGraph V}

private def still (G : SimpleGraph V) (x : V) : PathN G 0 where
  v _ := x
  inj := by intro s t _; exact Fin.ext (by have := s.isLt; have := t.isLt; omega)
  adj j := Fin.elim0 j

private def step {x y : V} (h : G.Adj x y) : PathN G 1 where
  v j := if j.val = 0 then x else y
  inj := by
    intro s t he
    have hne : x ≠ y := h.ne
    fin_cases s <;> fin_cases t <;> simp_all
  adj t := by fin_cases t; exact h

section Padding
variable [Fintype V] [DecidableRel G.Adj]

/-- A fresh leg of length `r` with a leaf in `Y`; validity persists for repeated
requests from the same root, with a larger reservation. -/
lemma pad {Y : Finset V} {L r : ℕ} {x : V} (hx : Bush G Y L r x) (Z : Finset V)
    (hb : Z.card + 2*r ≤ L) : ∃ p : PathN G r, p.start = x ∧ p.finish ∈ Y ∧ After p Z := by
  classical
  induction r generalizing x Z with
  | zero => exact ⟨still G x,rfl,hx,fun j hj => by have := j.isLt; omega⟩
  | succ r ih =>
    obtain ⟨y,hy,hxy,hyb⟩ := bush_child hx (show Z.card ≤ L by omega)
    let p := step hxy
    have hp : After p Z := by
      intro j hj; change (if j.val = 0 then x else y) ∉ Z; rwa [if_neg (Nat.ne_of_gt hj)]
    have hb' : (Z ∪ verts p).card + 2*r ≤ L := by
      have := card_union_le Z (verts p); have := card_verts p; omega
    obtain ⟨q,hq,hleaf,haf⟩ := ih hyb (Z ∪ verts p) hb'
    have hj : p.finish = q.start := hq.symm
    have hd := haf.mono subset_union_right
    have main : ∃ s : PathN G (1+r), s.start = x ∧ s.finish ∈ Y ∧ After s Z :=
      ⟨join p q hj hd, by rw [start_join]; rfl, by simpa using hleaf,
        after_join p q hj hd hp (haf.mono subset_union_left)⟩
    rw [Nat.add_comm 1 r] at main; exact main

end Padding

/-- Looking backwards from the Y end, the banks alternate with the parity of the number of links. -/
def bank (X Y : Finset V) (h : ℕ) := if h % 2 = 0 then Y else X

section Chains
variable {X Y : Finset V} {L i : ℕ}

/-- Route in either orientation, using simplicity and symmetry, not symmetry of the input family. -/
private lemma bank_step (one : ∀ x ∈ X, ∀ y ∈ Y, ∀ Z : Finset V, Z.card ≤ L → Link G i x y Z)
    (h : ℕ) (x : V) (hx : x ∈ bank X Y (h+1)) (z : V) (hz : z ∈ bank X Y h)
    (Z : Finset V) (hb : Z.card ≤ L) : Link G i x z Z := by
  by_cases hh : h%2=0
  · simp [bank,hh, show (h+1)%2 ≠ 0 by omega] at hx hz; exact one x hx z hz Z hb
  · simp [bank,hh, show (h+1)%2 = 0 by omega] at hx hz; exact (one z hz x hx Z hb).flip

lemma chain (mx : L < X.card) (my : L < Y.card)
    (one : ∀ x ∈ X, ∀ y ∈ Y, ∀ Z : Finset V, Z.card ≤ L → Link G i x y Z)
    (h : ℕ) (hh : 0 < h) (x : V) (hx : x ∈ bank X Y h) (y : V) (hy : y ∈ Y) (hne : x ≠ y)
    (Z : Finset V) (hyz : y ∈ Z) (hb : Z.card + h*(i+1) ≤ L) : Link G (h*i) x y Z := by
  classical
  induction h generalizing x Z with
  | zero => omega
  | succ h ih =>
    have hZ : Z.card ≤ L := by omega
    by_cases h0 : h = 0
    · subst h; simp [bank] at hx; simpa using one x hx y hy Z hZ
    have hn : L < (bank X Y h).card := by simp only [bank]; split <;> assumption
    obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (hZ.trans_lt hn)
    obtain ⟨p,⟨hs,he⟩,hp⟩ := bank_step one h x hx z hz Z hZ
    have he' : After p Z := after_of_finish hp (he ▸ hz')
    have hb' : (Z ∪ verts p).card + h*(i+1) ≤ L := by
      rw [Nat.succ_mul] at hb; have := card_union_le Z (verts p); have := card_verts p; omega
    have hzy : z ≠ y := fun h => hz' (h ▸ hyz)
    have hq := ih (by omega) z hz hzy (Z ∪ verts p) (mem_union_left _ hyz) hb'
    have hjoin := extendLink p hs he' hyz hne (he ▸ hq)
    simpa only [Nat.succ_mul, Nat.add_comm i] using hjoin

end Chains

variable [Fintype V] [DecidableRel G.Adj]

/-- Finish one replacement path, including the residue tail. The zero residue uses
an empty tail (and thus uses the old vertex itself as the Y endpoint). -/
lemma connector {X Y : Finset V} {L i h r : ℕ} (mx : L < X.card) (my : L < Y.card)
    (one : ∀ x ∈ X, ∀ y ∈ Y, ∀ Z : Finset V, Z.card ≤ L → Link G i x y Z)
    (hh : 0 < h) (a b : V) (ha : a ∈ bank X Y h) (hb : Bush G Y L r b) (hne : b ≠ a)
    (Z : Finset V) (haz : a ∈ Z) (hz : Z.card + 2*r + (r+1) + h*(i+1) ≤ L) :
    Link G (r+h*i) a b Z := by
  classical
  obtain ⟨p,hp,hleaf,haf⟩ := pad hb Z (by omega)
  have hn := notMem_verts_of_after haf haz (hp ▸ hne)
  have hz' : (Z ∪ verts p).card + h*(i+1) ≤ L := by
    have := card_union_le Z (verts p); have := card_verts p; omega
  have hmem : p.finish ∈ verts p := mem_verts p _
  have hq := chain mx my one h hh a ha p.finish hleaf (Ne.symm (ne_of_mem_of_not_mem hmem hn))
    (Z ∪ verts p) (mem_union_right _ hmem) hz'
  exact (extendLink p hp haf haz hne hq.flip).flip

end E571.Heavy
