import FormalConjecturesUtil

/-! The indexed positions in a walk through both anchors and the subdivided middle edge. -/
namespace Erdos571.CK.Port
open Finset SimpleGraph Function
open scoped Classical

/-- Position 0 is the left anchor and the last position is the right anchor. -/
abbrev Word (l : ℕ) (V : Type*) := Fin (l+4) → V

def L (l : ℕ) : Fin (l+4) := ⟨1, by omega⟩
def R (l : ℕ) : Fin (l+4) := ⟨l+2, by omega⟩
def mid {l : ℕ} (i : Fin l) : Fin (l+4) := ⟨i.val+2, by omega⟩

def pair {l : ℕ} {V : Type*} (w : Word l V) : V × V := (w (L l),w (R l))
noncomputable def foot {l : ℕ} {V : Type*} (w : Word l V) : Finset V := univ.image (w ∘ mid)

/-- `k+2=l+3` successive edges in the ambient simple graph. -/
def Steps {l : ℕ} {V : Type*} (G : SimpleGraph V) (w : Word l V) :=
  ∀ i : Fin (l+3), G.Adj (w i.castSucc) (w i.succ)

@[simp] theorem L_val (l : ℕ) : (L l).val = 1 := rfl
@[simp] theorem R_val (l : ℕ) : (R l).val = l+2 := rfl
@[simp] theorem mid_val {l : ℕ} (i : Fin l) : (mid i).val = i.val+2 := rfl

@[simp] theorem mid_inj {l : ℕ} {i j : Fin l} : mid i = mid j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h),congrArg mid⟩

theorem card_foot_le {l : ℕ} {V : Type*} (w : Word l V) : (foot w).card ≤ l := by
  simpa [foot] using (card_image_le (s := univ) (f := w ∘ mid))

theorem mem_foot {l : ℕ} {V : Type*} {w : Word l V} {z : V} : z ∈ foot w ↔ ∃ i : Fin l,w (mid i) = z := by simp [foot]

theorem steps_left {l : ℕ} {V : Type*} {G : SimpleGraph V} {w : Word l V} (h : Steps G w) : G.Adj (w 0) (w (L l)) := h 0

theorem steps_right {l : ℕ} {V : Type*} {G : SimpleGraph V} {w : Word l V} (h : Steps G w) :
    G.Adj (w (R l)) (w (Fin.last (l+3))) := h (Fin.last (l+2))

end Erdos571.CK.Port
