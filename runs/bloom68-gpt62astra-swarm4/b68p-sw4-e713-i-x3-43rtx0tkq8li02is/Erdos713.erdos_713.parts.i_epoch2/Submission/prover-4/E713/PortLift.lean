import Submission.E713.PortF
import Submission.E713.PortReady

/-! # A ready layout lifts to the four-fold blowup

Choose each flag's pin in the base graph outside all reference labels and all
previously used internals. Only the port origins are allowed to coincide in
the base. Within each hub fibre we separate these origins in slots 1–3.
-/

namespace E713.Port
open Finset SimpleGraph

/-- Greedy choice of one certificate per index. Each fresh component keeps its own
local specification; the marked labels of different components are distinct and
avoid the prescribed reference labels. No ordering or decidability of `V` is needed. -/
private theorem pack_labels {I S V : Type*} [Fintype I] [Fintype S]
    (refs : Finset V) (mark : S → Prop) (P : I → (S → V) → Prop) {budget : ℕ}
    (size : refs.card + Fintype.card I * Fintype.card S ≤ budget)
    (pick : ∀ i (W : Finset V), W.card ≤ budget →
      ∃ v : S → V, P i v ∧ ∀ s, mark s → v s ∉ W) :
    ∃ v : I → S → V, (∀ i, P i (v i)) ∧
      (∀ i s, mark s → v i s ∉ refs) ∧
      ∀ i k, i ≠ k → ∀ s t, mark s → mark t → v i s ≠ v k t := by
  classical
  have aux (T : Finset I) : ∃ v : I → S → V, (∀ i ∈ T, P i (v i)) ∧
      (∀ i ∈ T, ∀ s, mark s → v i s ∉ refs) ∧
      ∀ i ∈ T, ∀ k ∈ T, i ≠ k → ∀ s t, mark s → mark t → v i s ≠ v k t := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun i => (pick i ∅ (by simp)).choose, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨v,hv,hr,hd⟩ := ih
      let used := (T ×ˢ (univ : Finset S)).image (fun p : I × S => v p.1 p.2)
      have mem_used (k) (hk : k ∈ T) (t) : v k t ∈ used :=
        mem_image.mpr ⟨(k,t), mem_product.mpr ⟨hk, mem_univ t⟩, rfl⟩
      have cap : (refs ∪ used).card ≤ budget := calc
        _ ≤ refs.card + used.card := card_union_le _ _
        _ ≤ refs.card + (T ×ˢ (univ : Finset S)).card := Nat.add_le_add_left card_image_le _
        _ ≤ refs.card + Fintype.card I * Fintype.card S := by
          rw [card_product, card_univ]; gcongr; exact card_le_univ T
        _ ≤ _ := size
      obtain ⟨w,hw,hfresh⟩ := pick i (refs ∪ used) cap
      have apart (k) (hk : k ∈ T) (s) (hs : mark s) (t) : w s ≠ v k t :=
        fun e => hfresh s hs (e ▸ mem_union_right _ (mem_used k hk t))
      let q := Function.update v i w
      have qi : q i = w := Function.update_self ..
      have qk {k} (hk : k ∈ T) : q k = v k := Function.update_of_ne (ne_of_mem_of_not_mem hk hi) ..
      refine ⟨q, ?_, ?_, ?_⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · rwa [qi]
        · rw [qk hk]; exact hv _ hk
      · intro k hk s hs
        rcases mem_insert.mp hk with rfl | hk
        · rw [qi]; exact fun h => hfresh s hs (mem_union_left _ h)
        · rw [qk hk]; exact hr _ hk s hs
      · intro k hk l hl hkl s t hs ht
        rcases mem_insert.mp hk with rfl | hkT <;> rcases mem_insert.mp hl with rfl | hlT
        · exact (hkl rfl).elim
        · rw [qi, qk hlT]; exact apart _ hlT s hs t
        · rw [qk hkT, qi]; exact (apart _ hkT t ht s).symm
        · rw [qk hkT, qk hlT]; exact hd _ hkT _ hlT hkl s t hs ht
  simpa using aux univ

variable {V : Type*} {U : SimpleGraph V}

/-- One complete labelled copy of the rooted pin in the base graph. -/
private structure PinAt (U : SimpleGraph V) (y : V) (p : Pin → V) : Prop where
  origin : p .z = y
  inj : Function.Injective p
  za : U.Adj (p .z) (p .a)
  zb : U.Adj (p .z) (p .b)
  ac : U.Adj (p .a) (p .c)
  paths : ∀ t, U.Adj (p .b) (p (.i t)) ∧ U.Adj (p (.i t)) (p (.j t)) ∧
    U.Adj (p (.j t)) (p .c)

private theorem ready_pin {y : V} (h : Ready U y) (W : Finset V) (hW : W.card ≤ 1000) :
    ∃ p : Pin → V, PinAt U y p ∧ ∀ s, s ≠ .z → p s ∉ W := by
  obtain ⟨a,b,c,haW,hbW,hcW,hay,hby,hcy,hab,hac,hbc,hya,hyb,hac',f,g,hin,pack⟩ := h W hW
  let p : Pin → V
    | .z => y | .a => a | .b => b | .c => c | .i t => f t | .j t => g t
  have ⟨hff,hgg,hfg⟩ := Sum.elim_injective.mp hin
  have paths (t) := (pack t).2.2.2.2.2.2.2.2.2.2
  refine ⟨p, ⟨rfl, ?_, hya, hyb, hac', paths⟩, ?_⟩
  · intro s t e
    cases s <;> cases t <;> dsimp only [p] at e <;> first | rfl | grind [Function.Injective]
  · intro s hs
    cases s with
    | z => exact (hs rfl).elim
    | a => exact haW
    | b => exact hbW
    | c => exact hcW
    | i t => exact (pack t).1
    | j t => exact (pack t).2.1

/-- The reference set uses 15 labels and even all 22 whole pins use only 352 more.
This certificate bounds every taboo set, not just the one encountered at the last flag. -/
private theorem port_budget :
    Fintype.card (Hub ⊕ Root) + Fintype.card Flag * Fintype.card Pin ≤ 1000 := by decide

private theorem place_pins (j : JLayout U) (h : ∀ h, Ready U (j.lab (.inl h))) :
    ∃ v : Flag → Pin → V, (∀ f, PinAt U (j.lab (.inl f.val.1)) (v f)) ∧
      (∀ f s, s ≠ .z → ∀ k, v f s ≠ j.lab k) ∧
      ∀ f g, f ≠ g → ∀ s t, s ≠ .z → t ≠ .z → v f s ≠ v g t := by
  classical
  let refs := univ.image j.lab
  have cap : refs.card + Fintype.card Flag * Fintype.card Pin ≤ 1000 :=
    (Nat.add_le_add_right (card_image_le.trans_eq card_univ) _).trans port_budget
  obtain ⟨v,hv,hr,hd⟩ := pack_labels refs (fun s : Pin => s ≠ .z)
    (fun f : Flag => PinAt U (j.lab (.inl f.val.1))) cap
    (fun f W hW => ready_pin (h f.val.1) W hW)
  exact ⟨v,hv,fun f s hs k e => hr f s hs (e ▸ mem_image_of_mem _ (mem_univ k)),hd⟩

/-- A three-colouring of the flags *within each hub*. At a corner these are
row/column/diagonal; at `H` and `V` the reference line precedes the two sides. -/
private def localIndex : Hub → Root → Fin 3
  | .H, .r1 => 1
  | .H, .r2 | .V, .c2 => 2
  | _, .c1 | _, .c2 => 1
  | _, .u | _, .v => 2
  | _, _ => 0

private theorem localIndex_unique : ∀ (h : Hub) (r r' : Root), IsFlag h r → IsFlag h r' →
    localIndex h r = localIndex h r' → r = r' := by decide

private def pinSlot (f : Flag) (s : Pin) : Fin 4 :=
  if s = .z then (localIndex f.val.1 f.val.2).succ else 0

private theorem pinSlot_ne_zero (f : Flag) (s : Pin) : pinSlot f s ≠ 0 ↔ s = .z := by
  by_cases h : s = .z <;> simp [pinSlot,h]

private def liftLabel (j : JLayout U) (v : Flag → Pin → V) : PortV → V × Fin 4
  | .hub h => (j.lab (.inl h), 0)
  | .root r => (j.lab (.inr r), 0)
  | .pin f s => (v f s, pinSlot f s)

private theorem liftLabel_injective (j : JLayout U) (v : Flag → Pin → V)
    (hv : ∀ f, PinAt U (j.lab (.inl f.val.1)) (v f))
    (hr : ∀ f s, s ≠ .z → ∀ k, v f s ≠ j.lab k)
    (hd : ∀ f g, f ≠ g → ∀ s t, s ≠ .z → t ≠ .z → v f s ≠ v g t) :
    Function.Injective (liftLabel j v) := by
  have noRefPin (k : Hub ⊕ Root) (f : Flag) (s : Pin) :
      (j.lab k, (0 : Fin 4)) ≠ (v f s, pinSlot f s) := by
    intro e
    by_cases hs : s = .z
    · exact ((pinSlot_ne_zero f s).2 hs) (congrArg Prod.snd e).symm
    · exact hr f s hs k (congrArg Prod.fst e).symm
  have pinPin {f g : Flag} {s t : Pin} (e : (v f s, pinSlot f s) = (v g t, pinSlot g t)) :
      PortV.pin f s = PortV.pin g t := by
    have base : v f s = v g t := congrArg Prod.fst e
    have slot : pinSlot f s = pinSlot g t := congrArg Prod.snd e
    have hz : s = .z ↔ t = .z := by rw [← pinSlot_ne_zero f, ← pinSlot_ne_zero g, slot]
    by_cases hs : s = .z
    · have ht := hz.mp hs
      subst s t
      have hh : f.val.1 = g.val.1 :=
        Sum.inl.inj <| j.inj <| (hv f).origin.symm.trans (base.trans (hv g).origin)
      have hidx : localIndex f.val.1 f.val.2 = localIndex g.val.1 g.val.2 := by
        simpa [pinSlot] using slot
      have hroot := localIndex_unique _ _ _ (hh ▸ f.property) g.property (hh ▸ hidx)
      rw [show f = g from Subtype.ext (Prod.ext hh hroot)]
    · by_cases efg : f = g
      · subst g; rw [(hv f).inj base]
      · exact (hd f g efg s t hs (hs ∘ hz.mpr) base).elim
  intro x y e
  cases x with
  | hub h =>
    cases y with
    | hub h' => exact congrArg PortV.hub (Sum.inl.inj (j.inj (congrArg Prod.fst e)))
    | root _ => cases j.inj (congrArg Prod.fst e)
    | pin f s => exact (noRefPin (.inl h) f s e).elim
  | root r =>
    cases y with
    | hub _ => cases j.inj (congrArg Prod.fst e)
    | root r' => exact congrArg PortV.root (Sum.inr.inj (j.inj (congrArg Prod.fst e)))
    | pin f s => exact (noRefPin (.inr r) f s e).elim
  | pin f s =>
    cases y with
    | hub h => exact (noRefPin (.inl h) f s e.symm).elim
    | root r => exact (noRefPin (.inr r) f s e.symm).elim
    | pin _ _ => exact pinPin e

/-- Lift an injective `J` with eight ready hubs. The origin of a pin reuses the
base of its hub, but occupies a dedicated nonzero slot; all other labels use slot zero. -/
theorem lift_ready (j : JLayout U) (hready : ∀ h, Ready U (j.lab (.inl h))) : F ⊑ Blow4 U := by
  obtain ⟨v,hv,hr,hd⟩ := place_pins j hready
  refine ⟨⟨⟨liftLabel j v, ?_⟩, liftLabel_injective j v hv hr hd⟩⟩
  have origin (f : Flag) := (hv f).origin
  have rootHub (f : Flag) := (j.inc _ _ f.property).symm
  have hubA (f : Flag) : U.Adj (j.lab (.inl f.val.1)) (v f .a) := origin f ▸ (hv f).za
  have hubB (f : Flag) : U.Adj (j.lab (.inl f.val.1)) (v f .b) := origin f ▸ (hv f).zb
  have ac (f : Flag) := (hv f).ac
  have bi (f : Flag) (t) := ((hv f).paths t).1
  have ij (f : Flag) (t) := ((hv f).paths t).2.1
  have jc (f : Flag) (t) := ((hv f).paths t).2.2
  intro x y hxy
  dsimp only [F, SimpleGraph.fromRel] at hxy
  casesm* _ ∧ (_ ∨ _), _ ∨ _
  on_goal 2 => apply SimpleGraph.Adj.symm
  all_goals cases ‹(_ : PortV → PortV → Prop) _ _› <;> simp only [Blow4,liftLabel,origin] <;>
    solve_by_elim (maxDepth := 2) only [rootHub, hubA, hubB, ac, bi, ij, jc, SimpleGraph.Adj.symm]

end E713.Port
