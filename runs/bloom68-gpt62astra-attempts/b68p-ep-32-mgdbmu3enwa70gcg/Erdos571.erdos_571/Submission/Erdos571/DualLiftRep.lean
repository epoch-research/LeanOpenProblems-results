import Submission.Erdos571.DualLiftSlots

/-! One canonical central witness per ordered terminal pair. -/
namespace E571Work.Dual.Lift
open Finset Function
noncomputable section
open scoped Classical
variable {V M : Type} {s b B L : ℕ} {H : Host V M} {P Q : V} {X Y : Finset (Window V s)}

def terminals (p : Window V s) : V × V := (Window.left p, Window.right p)

/-- The multiplicity loss is at most the given cut threshold, not a bound
on all paths with the same ends in the original host. -/
theorem representatives (hX : Cut H P Q L X) : ∃ Y ⊆ X,
    Set.InjOn (terminals (s := s) (V := V)) (Y : Set (Window V s)) ∧ X.card ≤ L * Y.card := by
  let t := X.image (terminals (s := s))
  obtain ⟨Y,hs,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := terminals (s := s)) (X : Set (Window V s)) t
    (surjOn_iff_subset_image.mpr (Subset.rfl : t ⊆ t))
  refine ⟨Y,hs,hi,?_⟩
  have hc : X.card ≤ L * t.card := by
    apply card_le_mul_card_image; rintro ⟨x,y⟩ _
    simpa only [terminals,Prod.mk.injEq] using hX.mult x y
  rwa [← he,card_image_of_injOn hi] at hc

/-- Uniform factor from vertex slots, mark/owner slots and the representative
step. The spare one makes the factor positive also for the empty cut at `L=0`. -/
def loss (s b B L : ℕ) := (L+1) * slotCost s b B

lemma loss_pos (s b B L : ℕ) : 0 < loss s b B L := by unfold loss slotCost; positivity

theorem prepare [Fintype V] [Fintype M] (hb : Bounded H b B) (hX : Cut H P Q L X) :
    ∃ Y ⊆ X, X.card ≤ loss s b B L * Y.card ∧ Set.InjOn (terminals (s := s) (V := V)) (Y : Set (Window V s)) ∧ Nonempty (Slots H P Q Y) := by
  obtain ⟨Z,hZ,hi,hc⟩ := representatives hX
  obtain ⟨Y,hY,hc',hslots⟩ := slot_windows hb (cut_mono hX hZ)
  refine ⟨Y,hY.trans hZ,?_,hi.mono hY,hslots⟩
  calc X.card ≤ L * Z.card := hc
       _ ≤ (L+1)*(slotCost s b B * Y.card) := Nat.mul_le_mul (by omega) hc'
       _ = _ := by rw [loss, mul_assoc]

end
end E571Work.Dual.Lift
