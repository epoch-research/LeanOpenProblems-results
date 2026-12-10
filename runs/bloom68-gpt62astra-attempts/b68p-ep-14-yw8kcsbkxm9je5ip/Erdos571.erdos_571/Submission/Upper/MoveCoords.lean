import Submission.Upper.MoveNames
import Submission.Upper.MoveLinks

/-! The coordinate map uses the original `Role` type throughout. A nominal
terminal mid moves along with its own terminal's wire, and every hub stays put. -/

namespace Erdos571.Hub.Mark.Transition
open Finset
variable {h k : ℕ} {a : Hubs h → ℕ} {M C : Finset (Hubs h)} {B : Interval h}
variable {lab : Root a → Role a k} {hk : 2 ≤ k}

def coord (B : Interval h) (hk : 2 ≤ k) (C : Finset (Hubs h)) (lab : Root a → Role a k) : Role a k → Role a k
  | .inl r => updateLab B hk C lab r
  | .inr (.inl i) => hub i
  | .inr (.inr (l,j)) => mid (relink B C l) j

private theorem root_ne_hub (g : Gap M B) (L : Legal M lab) (r : Root a) {i : Hubs h}
    (hb : Base M C (hub (a:=a) (k:=k) i)) : updateLab B hk C lab r ≠ hub i :=
  fun he ↦ (base_hub i).mp hb (update_hit_hub g L he)

/-- No base leaf hits a new private mid: old leaves are in caps, new ones are
physical roots, and neither can be on the interior of a represented wire. -/
private theorem root_ne_mid (g : Gap M B) (sub : C ⊆ B.inside) (L : Legal M lab) {r : Root a}
    {l : Link a} {j : Fin (k-1)} (hr : Base M C (.inl r : Role a k)) (hm : Base M C (mid l j)) :
    updateLab B hk C lab r ≠ mid (relink B C l) j := by
  obtain ⟨hn,ho⟩ := (base_mid l j).mp hm
  obtain ⟨w,_,hw,_⟩ := new_link (k:=k) g sub l hn ho
  rw [hw]; intro he
  have hf := update_frozen (hk:=hk) g sub L ((base_root r).mp hr)
  rw [he] at hf
  rcases (B.mem_frozen hk).mp hf with hroot|hl|hr'
  · obtain ⟨p,eq⟩ := (B.mem_roots hk).mp hroot
    exact B.label_ne_mid hk p w j eq
  · exact (B.wire_mid_not_caps w j).1 hl
  · exact (B.wire_mid_not_caps w j).2 hr'

private theorem mid_eq_mid (g : Gap M B) (sub : C ⊆ B.inside) {l d : Link a} {j b : Fin (k-1)}
    (hl : Base M C (mid l j)) (hd : Base M C (mid d b))
    (he : mid (relink B C l) j = mid (relink B C d) b) (hk : 2 ≤ k) : mid l j = mid d b := by
  obtain ⟨hn,ho⟩ := (base_mid l j).mp hl
  obtain ⟨hn',ho'⟩ := (base_mid d b).mp hd
  obtain ⟨w,hlw,hw,_⟩ := new_link (k:=k) g sub l hn ho
  obtain ⟨z,hdz,hz,_⟩ := new_link (k:=k) g sub d hn' ho'
  rw [hw,hz] at he
  have eq : (.inr (.inr (w,j)) : B.Pos a k) = .inr (.inr (z,b)) := B.place_injective hk he
  have ep := Sum.inr.inj (Sum.inr.inj eq)
  obtain rfl := congrArg Prod.fst ep
  obtain rfl := congrArg Prod.snd ep
  rw [← hlw, ← hdz]

theorem coord_inj (g : Gap M B) (sub : C ⊆ B.inside) (L : Legal M lab) :
    Set.InjOn (coord B hk C lab) {r | Base M C r} := by
  intro x hx y hy he
  change Base M C x at hx; change Base M C y at hy
  rcases x with r|i|⟨l,j⟩ <;> rcases y with s|u|⟨d,b⟩
  · exact congrArg Sum.inl (update_injective g sub L he)
  · exact False.elim (root_ne_hub g L r hy he)
  · exact False.elim (root_ne_mid g sub L hx hy he)
  · exact False.elim (root_ne_hub g L s hx he.symm)
  · exact he
  · cases Sum.inr.inj he
  · exact False.elim (root_ne_mid g sub L hy hx he.symm)
  · cases Sum.inr.inj he
  · exact mid_eq_mid g sub hx hy he hk

end Erdos571.Hub.Mark.Transition
