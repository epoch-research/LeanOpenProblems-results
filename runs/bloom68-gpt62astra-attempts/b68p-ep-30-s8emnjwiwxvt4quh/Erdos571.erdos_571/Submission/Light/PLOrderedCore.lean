import Submission.Light.PLOrder
import Submission.Light.PLMovable
import Submission.Light.PLMoves

/-! # Convert mobile core rows on ordered slots into a lengthening pool -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T : Page} {P : Pin T} {W : Foot T P} (L : OrderedWitness W)

def OrderedWitness.poles : Finset W.dom := {L.ord 0,L.ord (Fin.last W.f)}
def OrderedWitness.Pinned := ∀ x : W.dom, x.val∈W.leaves ↔ x∈L.poles

def OrderedWitness.slot (rev : Bool) (s : ℕ) := L.ord (idx W.f rev s)
lemma OrderedWitness.extent (rev : Bool) (x : W.dom) : ∃ s≤W.f, L.slot rev s=x := by
  obtain ⟨s,hs,h⟩ := idx_cover W.f rev (L.ord.symm x); exact ⟨s,hs,by simp [OrderedWitness.slot,h]⟩
lemma OrderedWitness.dist {rev : Bool} {i j : ℕ} (hi : i≤W.f) (hj : j≤W.f) (he : L.slot rev i=L.slot rev j) : i=j := idx_inj hi hj (L.ord.injective he)
lemma OrderedWitness.atPole (rev : Bool) : L.slot rev 0∈L.poles ∧ L.slot rev W.f∈L.poles := by
  have ez : idx W.f false 0=0 := Fin.ext (by simp [idx]); have ef : idx W.f false W.f=Fin.last W.f := Fin.ext (by simp [idx])
  have ez' : idx W.f true W.f=0 := Fin.ext (by simp [idx]); have ef' : idx W.f true 0=Fin.last W.f := Fin.ext (by simp [idx])
  cases rev <;> simp [OrderedWitness.poles,OrderedWitness.slot,ez,ef,ez',ef']
lemma OrderedWitness.noPole {rev : Bool} {s : ℕ} (hs : 0<s) (ht : s<W.f) : L.slot rev s∉L.poles := by
  have hd := L.short; simp only [OrderedWitness.slot,OrderedWitness.poles,mem_insert,mem_singleton,L.ord.injective.eq_iff,Fin.ext_iff,idx,Fin.val_zero,Fin.val_last]
  cases rev <;> simp [min_eq_left ht.le] <;> omega

variable {K : ℕ} {w : Host K} {C : Finset (Restr W w)} (A : Backed W w C) (pin : L.Pinned) {J : ℕ} (fl : Flex W C J) (mo : Mobile W L.poles C J)

include L A pin fl mo
/-- Pure positional geometry: both inward neighbours are free and distinct.
Packing may change the interiors, mobility only its specified end. -/
def OrderedWitness.pool (rev : Bool) : Pool C w.G J := by
  let p := L.read (V := Fin w.n) rev
  have hj := L.short
  have neq {s i : ℕ} (hs : s≤W.f) (hi : i≤W.f) (n : s≠i) (r) (hr : r∈C) : p r s ≠ p r i := fun e => n (L.dist hs hi (A.inj _ hr e))
  have same (r q : Restr W w) (a i : ℕ) (ha : a≤W.f) (hi : i≤W.f) (ne : i≠a) (e : off (L.slot rev a) q=off (L.slot rev a) r) : p q i=p r i :=
    congrFun e ⟨L.slot rev i,fun h => ne (L.dist hi ha h)⟩
  refine { a := fun r => p r 0,b := fun r => p r W.f,u := fun r => p r 1,v := fun r => p r (W.f-1),
           edgeA := fun r hr => L.steps w A rev r hr 0 (by omega),edgeB := fun r hr => ?_,ab := neq (by omega) le_rfl (by omega),
           ub := neq (by omega) le_rfl (by omega),va := neq (Nat.sub_le ..) (by omega) (by omega),uv := neq (by omega) (Nat.sub_le ..) (by omega),
           plant := ?_,moveA := ?_,moveB := ?_ }
  · simpa only [Nat.sub_add_cancel (by omega : 1≤W.f)] using (L.steps w A rev r hr (W.f-1) (by omega)).symm
  · intro r hr F hF; obtain ⟨s,hs,hh,avoid⟩ := fl r hr F hF
    exact ⟨s,hs,hh _ ((pin _).mpr (L.atPole rev).1),hh _ ((pin _).mpr (L.atPole rev).2),
      avoid _ (fun h => L.noPole (by omega : 0<1) (by omega) ((pin _).mp h)),avoid _ (fun h => L.noPole (by omega : 0<W.f-1) (by omega) ((pin _).mp h))⟩
  · intro r hr F hF; obtain ⟨s,hs,eq,avoid⟩ := mo _ (L.atPole rev).1 r hr F hF
    exact ⟨s,hs,avoid,same _ _ _ _ (by omega) le_rfl (by omega) eq,same _ _ _ _ (by omega) (by omega) (by omega) eq,same _ _ _ _ (by omega) (Nat.sub_le ..) (by omega) eq⟩
  · intro r hr F hF; obtain ⟨s,hs,eq,avoid⟩ := mo _ (L.atPole rev).2 r hr F hF
    exact ⟨s,hs,avoid,same _ _ _ _ le_rfl (by omega) (by omega) eq,same _ _ _ _ le_rfl (Nat.sub_le ..) (by omega) eq,same _ _ _ _ le_rfl (by omega) (by omega) eq⟩

omit mo in
lemma OrderedWitness.startReach (rev : Bool) : Reach C w.G (fun r => L.read rev r 0) (fun r => L.read rev r W.f) J W.f := by
  intro p hp F hF; obtain ⟨s,hs,hh,avoid⟩ := fl p hp F (by omega)
  refine ⟨{ p := L.read rev s, start := hh _ ((pin _).mpr (L.atPole rev).1), stop := hh _ ((pin _).mpr (L.atPole rev).2),
            edge := L.steps w A rev _ hs, inj := fun i hi j hj eq => L.dist hi hj (A.inj _ hs eq),
            fresh := fun i hi hj => avoid _ (fun h => L.noPole hi hj ((pin _).mp h)) }⟩

/-- Exactly the restoration interface of the path core, at the reference
values specified by the two deficits. -/
lemma OrderedWitness.restore {U : Page} (D : Tail T U) (rev : Bool) (a : ℕ) (ha : a≤1) (fit : W.f+a≤D.l) :
    ∀ r∈C, ∀ F : Finset (Fin w.n), F.card+D.l+4≤J → Nonempty (Segment w.G D.l (L.read rev r a) (L.read rev r (W.f-((D.l-W.f-a)%2))) F) := by
  let B := L.pool A pin fl mo rev
  let b := D.l-W.f-a
  have H := B.realize (L.startReach A pin fl rev) a b
  have hl : W.f+a+b=D.l := by dsimp [b]; omega
  rw [hl] at H; intro r hr F hF; have e := H r hr F hF
  change Nonempty (Segment _ D.l ((if a%2=0 then (fun q => L.read rev q 0) else (fun q => L.read rev q 1)) r)
    ((if b%2=0 then (fun q => L.read rev q W.f) else (fun q => L.read rev q (W.f-1))) r) F) at e
  change Nonempty (Segment _ D.l (L.read rev r a) (L.read rev r (W.f-b%2)) F)
  rcases (by omega : a=0 ∨ a=1) with rfl|rfl <;> by_cases hb : b%2=0 <;> first | simpa [hb] using e | simpa [show b%2=1 by omega] using e

end
end PP.PL
