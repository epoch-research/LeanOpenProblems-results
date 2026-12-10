import Submission.D713HeavyWire

/-! An odd route on each flag, read as even-indexed states, odd-indexed
switches, and a last thin edge to the common terminal. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Heavy.Wire
open SimpleGraph Finset Function D713.Route
open scoped Classical
noncomputable section

abbrev run (L : ℕ) := 2*L+1
abbrev State (L : ℕ) := (x : Fin 7) × Gadget.Slot L x
abbrev stateAt {L : ℕ} (f : Gadget.Flag) (i : Fin (L+1)) : State L :=
  ⟨f.1,Fin.cases none (fun j ↦ some (f.2,j)) i⟩

variable {L : ℕ}

def statePos : State L → Pos (run L)
  | ⟨x,none⟩ => .point x
  | ⟨x,some (y,k)⟩ => .inner x y.1 ⟨2*(k.1+1),by omega,by have := k.isLt; unfold run; omega⟩

def rootPos : Gadget.BookID L → Pos (run L)
  | .inl y => .terminal y
  | .inr (⟨x,y⟩, k) => .inner x y.1 ⟨2*k.1+1,by omega,by have := k.isLt; unfold run; omega⟩

theorem statePos_inj : Injective (statePos (L := L)) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ e
  rcases s with _|⟨b,k⟩ <;> rcases t with _|⟨d,u⟩
  · obtain rfl : x = y := Pos.point.inj e; rfl
  · cases e
  · cases e
  · obtain ⟨rfl,eb,ek⟩ := Pos.inner.inj e
    obtain rfl : b = d := Subtype.ext eb
    have he : 2*(k.val+1) = 2*(u.val+1) := congrArg Subtype.val ek
    obtain rfl : k = u := Fin.ext (by omega); rfl

theorem rootPos_inj : Injective (rootPos (L := L)) := by
  rintro (y|⟨⟨x,b⟩,k⟩) (d|⟨⟨z,a⟩,u⟩) e
  · exact congrArg Sum.inl (Pos.terminal.inj e)
  · cases e
  · cases e
  · obtain ⟨rfl,eb,ek⟩ := Pos.inner.inj e
    obtain rfl : b = a := Subtype.ext eb
    have he : 2*k.val+1 = 2*u.val+1 := congrArg Subtype.val ek
    obtain rfl : k = u := Fin.ext (by omega); rfl

variable {V Z : Type*} {J : SimpleGraph V} {l : Labels V Z} {T : Finset V}
variable (net : Grid J l T (run L) 7 8)

def states : State L ↪ V := ⟨place net ∘ statePos,(place_inj net (Nat.succ_pos _)).comp statePos_inj⟩
def roots : Gadget.BookID L ↪ V := ⟨place net ∘ rootPos,(place_inj net (Nat.succ_pos _)).comp rootPos_inj⟩

theorem at_state (f : Gadget.Flag) (i : Fin (L+1)) :
    states net (stateAt f i) = vertex net f.1 f.2.val (2*i.val) := by
  cases i using Fin.cases with
  | zero => exact (start net _ _).symm
  | succ k => rfl

theorem at_root (j : Gadget.Link L) : roots net (.inr j) = vertex net j.1.1 j.1.2.val (2*j.2.val+1) := rfl

theorem odd_mem (cross : Cross J T) (i j) {k : ℕ} (hk : k ≤ L) : vertex net i j (2*k+1) ∈ T := by
  classical
  have same (s : ℕ) (hs : s ≤ L) : vertex net i j 1 ∈ T ↔ vertex net i j (2*s+1) ∈ T := by
    induction s with
    | zero => simp
    | succ s ih =>
      apply (ih (by omega)).trans
      have h := cross _ _ (consecutive net i j (k := 2*s+1) (by unfold run; omega))
      have h' := cross _ _ (consecutive net i j (k := 2*s+1+1) (by unfold run; omega))
      rw [show 2*(s+1)+1 = 2*s+1+1+1 by omega]; tauto
  exact (same k hk).mp ((same L le_rfl).mpr ((finish net i j).symm ▸ net.terminal j))

/-- Only the placement information needed to open up the chosen switches.
The extra incidence for every state certifies its `B` role, even at routers. -/
structure Arms (J : SimpleGraph V) (T : Finset V) (L : ℕ) where
  state : State L ↪ V
  root : Gadget.BookID L ↪ V
  inside : ∀ r, root r ∈ T
  incident : ∀ s, ∃ a ∈ T, J.Adj a (state s)
  before : ∀ j : Gadget.Link L, J.Adj (root (.inr j)) (state (stateAt j.1 j.2.castSucc))
  afterEdge : ∀ j : Gadget.Link L, J.Adj (root (.inr j)) (state (stateAt j.1 j.2.succ))
  thin : ∀ f : Gadget.Flag, J.Adj (root (.inl f.2.val)) (state (stateAt f (Fin.last L)))

def arms (cross : Cross J T) : Arms J T L := by
  refine ⟨states net,roots net,?_,?_,?_,?_,?_⟩
  · rintro (y|j); exact net.terminal y; exact odd_mem net cross _ _ j.2.isLt.le
  · have inc (x y) {i : ℕ} (hi : i ≤ L) : ∃ a ∈ T, J.Adj a (vertex net x y (2*i)) :=
      ⟨_,odd_mem net cross x y hi,(consecutive net x y (k := 2*i) (by unfold run; omega)).symm⟩
    rintro ⟨x,_|⟨y,k⟩⟩
    · exact inc x 0 (Nat.zero_le L) |>.imp fun a h ↦ ⟨h.1,by change J.Adj a (net.router x); simpa only [Nat.mul_zero,start] using h.2⟩
    · exact inc x y.val (Nat.succ_le_of_lt k.isLt)
  · intro j; rw [at_state,at_root]; exact (consecutive net _ _ (k := 2*j.2.val) (by have := j.2.isLt; unfold run; omega)).symm
  · intro j; rw [at_state,at_root,Fin.val_succ,show 2*(j.2.val+1) = 2*j.2.val+1+1 by omega]
    exact consecutive net _ _ (by have := j.2.isLt; unfold run; omega)
  · intro f; rw [at_state,Fin.val_last]
    have h := (consecutive net f.1 f.2.val (k := 2*L) (by unfold run; omega)).symm
    rw [show 2*L+1 = run L from rfl,finish] at h; exact h

end
end D713.Pack.Heavy.Wire
