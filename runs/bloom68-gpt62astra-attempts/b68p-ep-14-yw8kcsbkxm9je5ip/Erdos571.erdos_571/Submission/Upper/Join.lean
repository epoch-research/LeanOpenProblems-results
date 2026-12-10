import Submission.Upper.JoinBase
import Submission.Upper.JoinBlocks

/-! # Joining individual old certificates on a through-flower -/

namespace Erdos571.Hub.Mark
open Finset SimpleGraph Batch

variable {h k : ℕ} {a : Hubs h → ℕ} {M C : Finset (Hubs h)}

/-- Both endpoints of a required edge are active in the same certificate.
In particular, even an unmarked hub at the end of a hot link is named. -/
theorem Need.used {x y : Role a k} (he : Need M x y) : Used M x ∧ Used M y := by
  have atHub (i : Hubs h) : Used M (hub (a:=a) (k:=k) i) := by
    by_cases hi : i ∈ M
    · exact Or.inr hi
    · exact Or.inl hi
  have pos (l : Link a) (hh : hot M l) (n : ℕ) : Used M (atPos (k:=k) l n) := by
    unfold atPos
    split
    · exact atHub _
    · split
      · exact Or.inr hh
      · cases l with
        | inl e => exact atHub _
        | inr t => exact Or.inl hh
  rcases he with ⟨i,hi,rfl,rfl⟩ | ⟨l,hl,j,rfl,rfl⟩
  · exact ⟨Or.inr hi,Or.inl hi⟩
  · exact ⟨pos l hl _,pos l hl _⟩

theorem Used.priv_or_base {r : Role a k} (hu : Used (M ∪ C) r) : Priv M r ∨ Base M C r := by
  by_cases hp : Priv M r
  · exact Or.inl hp
  · exact Or.inr (hu.elim Or.inl (fun h ↦ Or.inr ⟨h,hp⟩))

/-- Realize a move on any host. The drawing uses the selected old block only
at old private positions; on old anchors the petal already has the right value. -/
theorem Move.joinCert {hk : 2 ≤ k} {B : Interval h} {lab : Root a → Role a k}
    (mv : Move M C B hk lab) {V : Type} {G : SimpleGraph V} {O : Finset (Interval.Row a k G)}
    {f : Interval.Row a k G} {P t old : ℕ} (typed : TypedOn O (fun g ↦ ⇑g))
    (p : Petals B hk C O f P) (ht : t ≤ P) (room : (2*t+1)*Fintype.card (Role a k) < old)
    (cert : ∀ g ∈ O, Cert G M lab g old) : Cert G (M ∪ C) mv.newLab f t := by
  classical
  obtain ⟨rows,memR,fixed,clean⟩ := p.base_rows mv typed ht
  let base (z : Fin t) (r : Role a k) := rows z (mv.coord r)
  obtain ⟨d,anchor,edges,sep,avoid⟩ := Cert.reserve (row := fun z ↦ ⇑(rows z))
    (fun z ↦ cert _ (memR z)) base room
  let draw (z : Fin t) (r : Role a k) := if Priv M r then d z r else base z r
  have onBase (z r) (hb : Base M C r) : draw z r = base z r := if_neg hb.not_priv
  have onOld (z r) (hu : Used M r) : draw z r = d z r := by
    by_cases hp : Priv M r
    · exact if_pos hp
    · have ha : Anchor M r := hu.resolve_right hp
      simp only [draw,if_neg hp,base,mv.old r ha,anchor z r ha]
  refine ⟨draw,?_,?_,?_⟩
  · intro z r ha
    rw [onBase z r (Or.inl ha)]
    exact fixed z r ha
  · intro z w x y ux uy he
    rcases ux.priv_or_base with hx | hx <;> rcases uy.priv_or_base with hy | hy
    · rw [onOld z x (Or.inr hx),onOld w y (Or.inr hy)] at he
      obtain ⟨eq,sw⟩ := sep z w x y hx hy he
      exact ⟨eq,Or.inr sw⟩
    · rw [onOld z x (Or.inr hx),onBase w y hy] at he
      exact False.elim (avoid z x hx w y he)
    · rw [onBase z x hx,onOld w y (Or.inr hy)] at he
      exact False.elim (avoid w y hy z x he.symm)
    · rw [onBase z x hx,onBase w y hy] at he
      exact clean z w x y hx hy he
  · intro z x y he
    rcases mv.edges x y he with oldEdge | ⟨hx,hy,physical⟩
    · obtain ⟨ux,uy⟩ := oldEdge.used
      rw [onOld z x ux,onOld z y uy]
      exact edges z x y oldEdge
    · rw [onBase z x hx,onBase z y hy]
      exact (rows z).toHom.map_adj (B.physical hk physical)

/-- Every move in the marking interface admits the required certificate join. -/
theorem joins (a : Hubs h → ℕ) (hk : 2 ≤ k) : Joins a hk := by
  intro M C B lab mv n G O f P t old typed p ht room cert
  exact mv.joinCert typed p ht room cert

end Erdos571.Hub.Mark
