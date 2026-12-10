import Submission.CorridorLayout
import Submission.HeavyPacking

/-! The finite injective frame obtained from the two-sided interface and the
fresh rich paths. The frame retains all unused candidate leaves and stems. -/
namespace Erdos571.Corridor.HeavyPacking
open Finset Function SimpleGraph
variable {A B U V : Type*} {j k : ℕ}

/-- Order of construction: guards and leaves; stem vertices (excluding each leaf);
left centers; rich-path interiors (excluding both ends). -/
abbrev FrameVerts (A B U : Type*) (j k : ℕ) :=
  (((Bool ⊕ U) ⊕ ((A × U) × Fin (k-j))) ⊕ A) ⊕ ((A × B) × Fin (j-1))

namespace FrameVerts
abbrev hub (b : Bool) : FrameVerts A B U j k := .inl (.inl (.inl (.inl b)))
abbrev leaf (u : U) : FrameVerts A B U j k := .inl (.inl (.inl (.inr u)))
abbrev tail (au : A × U) (i : Fin (k-j)) : FrameVerts A B U j k := .inl (.inl (.inr (au,i)))
abbrev center (a : A) : FrameVerts A B U j k := .inl (.inr a)
abbrev inner (ab : A × B) (i : Fin (j-1)) : FrameVerts A B U j k := .inr (ab,i)
end FrameVerts

/-- Certificate before throwing away surplus leaves and concatenating paths. -/
structure Frame (A B U : Type*) (G : SimpleGraph V) (j k : ℕ) where
  pos : FrameVerts A B U j k ↪ V
  keep : B ↪ U
  front : A × B → Seq V j
  back : A × U → Seq V (k-j)
  adjL : ∀ a, G.Adj (pos (.hub false)) (pos (.center a))
  adjR : ∀ u, G.Adj (pos (.hub true)) (pos (.leaf u))
  fw : ∀ ab, IsWalk G (front ab)
  bw : ∀ au, IsWalk G (back au)
  start : ∀ ab, front ab 0 = pos (.center ab.1)
  meet : ∀ ab, front ab (Fin.last j) = back (ab.1, keep ab.2) 0
  finish : ∀ au, back au (Fin.last (k-j)) = pos (.leaf au.2)
  front_interior : ∀ ab i, pos (.inner ab i) = front ab (midIndex i)
  back_init : ∀ au i, pos (.tail au i) = back au i.castSucc

open Classical in
/-- Grow disjoint stems, retain the dense tuples, then pack all rich connectors
by avoiding successively larger finite footprints. -/
theorem frame_of_heavy [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s t j k D m : ℕ} {rich : V → V → Prop} {w : V} {X Y Z : Finset V}
    (hj : 2 ≤ j) (hjk : j ≤ k) (hD : 1 ≤ D) (hm : heavyLayoutM D s t k ≤ m)
    (hw : X ⊆ G.neighborFinset w) (hx : m ≤ X.card)
    (hden : ∀ y ∈ Y, X.card ≤ D*(X.filter (fun x => rich x y)).card)
    (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hZY : ∀ z ∈ Z, m ≤ (Y.filter (fun y => G.Adj z y)).card)
    (hYZ : ∀ y ∈ Y, m ≤ (Z.filter (fun z => G.Adj z y)).card)
    (hlink : ∀ x ∈ X, ∀ y ∈ Y, rich x y → ∀ S : Finset V, S.card ≤ m →
      ∃ p : Seq V j, p 0 = x ∧ p (Fin.last j) = y ∧ IsWalk G p ∧ Injective p ∧
        ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ S) :
    Nonempty (Frame (Fin s) (Fin t) (Fin (heavyLeaves D s t)) G j k) := by
  classical
  let N := heavyLeaves D s t
  let h := k-j
  let cost := heavyLayoutCost D s t k
  have hm' : (2*D+2)*(cost+1) ≤ m := hm
  have hcost : cost < m := by nlinarith only [hm', Nat.zero_le (D*(cost+1))]
  have hX : (2*D)*(cost+1) ≤ X.card :=
    (Nat.mul_le_mul_right (cost+1) (show 2*D ≤ 2*D+2 by omega)).trans (hm'.trans hx)
  have hc : cost = 2+N+s*N*k+s+s*t*k+k := rfl
  have hh : h ≤ k := Nat.sub_le ..
  have hsk := Nat.mul_le_mul_left (s*N) hh
  have hjk' := Nat.mul_le_mul_left (s*t) (show j-1 ≤ k by omega)
  obtain ⟨f, hf, hleaf⟩ := HeavyPacking.star (m:=m) (G:=G) w h N hY hZ hZY hYZ (by omega)
  let tailOK (au : Fin s × Fin N) (p : Seq V h) :=
    p 0 ∈ Y ∧ p (Fin.last h) = f (.inr au.2) ∧ IsWalk G p
  obtain ⟨back, hback, hinjb, hbfree⟩ := pack
    (fun (p : Seq V h) (i : Fin h) => p i.castSucc) tailOK (footprint f) (by
      intro au S hS
      simp only [card_footprint, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_prod] at hS
      obtain ⟨p, hy, he, hwalk, hi, hfree⟩ := stem (m:=m) (G:=G) hZY hYZ h _ (hleaf au.2).1 S (by omega)
      exact ⟨p, ⟨hy,he,hwalk⟩, hi.comp (Fin.castSucc_injective _), hfree⟩)
  let g := extend f ⟨_, hinjb⟩ (fun z => hbfree z.1 z.2)
  have cg : (footprint g).card = 2+N+s*N*h := by simp [g]
  let r (a : Fin s) (u : Fin N) (x : V) := rich x (back (a,u) 0)
  obtain ⟨left, hleft, T, _, hT, hrich⟩ := centers (I:=Fin N) X hD (Nat.succ_pos t) s r (footprint g) univ
    ((Nat.mul_le_mul_left _ (show (footprint g).card+s+1 ≤ cost+1 by omega)).trans hX)
    (show N ≤ (univ : Finset (Fin N)).card by rw [card_univ, Fintype.card_fin]) (fun a u _ => hden _ (hback (a,u)).1)
  obtain ⟨keep : Fin t ↪ Fin N, hkeep⟩ := pool_embedding (I := Fin t) T (by simpa using (Nat.le_succ t).trans hT)
  let e := extend g left (fun a => (mem_sdiff.mp (hleft a)).2)
  have ce : (footprint e).card = 2+N+s*N*h+s := by simp [e, g]
  let frontOK (ab : Fin s × Fin t) (p : Seq V j) :=
    p 0 = left ab.1 ∧ p (Fin.last j) = back (ab.1,keep ab.2) 0 ∧ IsWalk G p
  obtain ⟨front, hfront, hinjp, hpfree⟩ := pack
    (fun (p : Seq V j) (i : Fin (j-1)) => p (midIndex i)) frontOK (footprint e) (by
      intro ab S hS
      simp only [ce, Fintype.card_prod, Fintype.card_fin] at hS
      obtain ⟨p, hx, hy, hp, hi, hs⟩ := hlink _ (mem_sdiff.mp (hleft ab.1)).1 _
        (hback (ab.1,keep ab.2)).1 (hrich ab.1 _ (hkeep ab.2)) S (by omega)
      refine ⟨p, ⟨hx,hy,hp⟩, hi.comp (fun i i' h => Fin.ext ?_),
        fun i => hs (midIndex i) (Nat.succ_pos _) (by have := i.isLt; dsimp [midIndex]; omega)⟩
      exact Nat.succ.inj (congrArg Fin.val h))
  let z := extend e ⟨_,hinjp⟩ (fun q => hpfree q.1 q.2)
  refine ⟨⟨z, keep, front, back, ?_, fun u => (hleaf u).2, fun ab => (hfront ab).2.2,
    fun au => (hback au).2.2, fun ab => (hfront ab).1, fun ab => (hfront ab).2.1,
    fun au => (hback au).2.1, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  intro a
  change G.Adj (f (.inl false)) (left a)
  rw [hf]
  exact (G.mem_neighborFinset ..).mp (hw (mem_sdiff.mp (hleft a)).1)

end Erdos571.Corridor.HeavyPacking
