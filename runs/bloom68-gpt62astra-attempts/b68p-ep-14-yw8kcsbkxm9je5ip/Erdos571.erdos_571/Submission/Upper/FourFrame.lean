import Submission.Upper.FourWalk
import Submission.Upper.FourMenu
import Submission.Upper.FourWeight

/-! # Alternating placement on the entire hub path

In block `i`, its sink has simultaneous hub menu the intersection for the
incoming and outgoing sources. Terminals use the sink's own mark list. At
its outgoing source these roles are reversed. Take the first `h+1` centers
of the doubled sequence; the end blocks need no special leaf convention. -/

namespace Erdos571.Local.Four
open Finset SimpleGraph Batch Hub

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {h D g Q t : ℕ}

private def ix (i : Hubs h) : Hubs h := ⟨i.val/2,by omega⟩
private def odd (i : Hubs h) : Bool := decide (i.val%2 = 1)

private lemma pos_inj : Function.Injective (fun i : Hubs h ↦ (ix i,odd i)) := by
  intro i j eq; apply Fin.ext
  have fst : i.val/2 = j.val/2 := congrArg (fun p : Hubs h × Bool ↦ p.1.val) eq
  have snd : (i.val%2 = 1) ↔ (j.val%2 = 1) := by simpa [odd] using congrArg Prod.snd eq
  omega

theorem menu_of_firm (Z : Rays G D g Q) {T : Finset (V × V)} (sub : T ⊆ Z.centers ×ˢ Z.centers)
    (C : Firm Z.rays g T) (pos : T.Nonempty) (room : (h+1)*2+1 < g) : Nonempty (Menu G h g Q) := by
  classical
  obtain ⟨f,ok,link,inj⟩ := alternating_blocks C pos h room
  let X (b : Block V) (s : Bool) := if s then Z.marks b.src else Z.rays b.sink b.back ∩ Z.rays b.sink b.src
  let Y (b : Block V) (s : Bool) := if s then Z.rays b.sink b.src else Z.marks b.sink
  let site : Hubs h ↪ V := ⟨fun i ↦ (f (ix i)).value (odd i), inj.comp pos_inj⟩
  have sizes (i : Hubs h) (s : Bool) : g ≤ (X (f i) s).card ∧ g ≤ (Y (f i) s).card := by
    have live := ok i
    have inc := mem_product.mp (sub live.2.1)
    cases s
    · exact ⟨live.2.2,Z.wide _ inc.1⟩
    · exact ⟨Z.wide _ inc.2,live.2.2.trans (card_le_card inter_subset_right)⟩
  have ordinary (b : Block V) (s : Bool) (v : V) (hv : v ∈ X b s) : G.Adj v (b.value s) := by
    cases s
    · exact ((G.mem_neighborFinset ..).mp (Z.ray_adj _ _ (mem_inter.mp hv).2)).symm
    · exact ((G.mem_neighborFinset ..).mp (Z.mark_adj _ hv)).symm
  have arm (b : Block V) (s : Bool) (v : V) (hv : v ∈ X b s) (u : V) (hu : u ∈ Y b s) (ne : v ≠ u) : RichEnds G 4 Q v u := by
    cases s
    · exact Middle.rich_reverse (Z.both b.sink b.src v (mem_inter.mp hv).2 u (Or.inl hu) ne.symm)
    · exact Z.both b.sink b.src u hu v (Or.inr hv) ne
  refine ⟨⟨site,(fun i ↦ X (f (ix i)) (odd i)),(fun i ↦ Y (f (ix i)) (odd i)),fun i ↦ sizes _ _,
    fun i ↦ ordinary _ _,?_,fun i ↦ arm _ _⟩⟩
  intro i v hv u hu ne
  change v ∈ X (f (ix i.castSucc)) (odd i.castSucc) at hv
  change u ∈ X (f (ix i.succ)) (odd i.succ) at hu
  by_cases even : i.val%2 = 0
  · have same : ix i.succ = ix i.castSucc := Fin.ext (by change (i.val+1)/2=i.val/2; omega)
    have a : odd i.castSucc = false := by simp [odd,even]
    have b : odd i.succ = true := by simp only [odd,decide_eq_true_eq,Fin.val_succ]; omega
    rw [a] at hv; rw [b,same] at hu
    exact Middle.rich_reverse (Z.both _ _ v (mem_inter.mp hv).2 u (Or.inr hu) ne.symm)
  · let j : Fin h := ⟨i.val/2,by omega⟩
    have first : ix i.castSucc = j.castSucc := rfl
    have second : ix i.succ = j.succ := Fin.ext (by change (i.val+1)/2=i.val/2+1; omega)
    have a : odd i.castSucc = true := by simp only [odd,decide_eq_true_eq,Fin.val_castSucc]; omega
    have b : odd i.succ = false := by simp only [odd,decide_eq_false_iff_not,Fin.val_succ]; omega
    rw [a,first] at hv; rw [b,second] at hu
    have hu' := (mem_inter.mp (show u ∈ Z.rays _ _ ∩ Z.rays _ _ from hu)).1
    apply Z.both (f j.succ).sink (f j.succ).back u hu' v _ ne
    rw [link j]; exact Or.inr hv

/-- One simultaneous slack budget for all path centers and all list slots. -/
def width (a : Hubs h → ℕ) (t : ℕ) := ((h+1)*2+2) + (Fintype.card (Extra a t)+(h+1))

/-- From square mass to the actual single clean power. -/
theorem realize_mass (a : Hubs h → ℕ) (Z : Rays G D (width a t) Q) (deg : ∀ v, G.degree v ≤ D)
    (mass : budget (width a t)*D^3 < squareMass Z.centers Z.rays) (room : liftSize a 4 t < Q) :
    Alg.cleanPower (template a 4) t ⊑ G := by
  obtain ⟨T,sub,pos,firm⟩ := firm_of_mass Z deg mass
  obtain ⟨M⟩ := menu_of_firm (h := h) Z sub firm pos (by dsimp [width]; omega)
  obtain ⟨F⟩ := M.frame (a := a) (t := t) (by dsimp [width]; omega)
  exact F.realize (by decide) room

end Erdos571.Local.Four
