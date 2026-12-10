import Submission.LightAPI

/-! # Routing a separating family of position-colored ribbons

Positions `0`, `1`, `k+1`, and `k+2` give the two stars. The positions from
`1` through `k+1`, inclusive, give a path of length `k` for each terminal pair.
-/

namespace E571

variable {V : Type*}

private theorem ribbon_seg_isSP {G : SimpleGraph V} {a l n : ℕ} {p : PFrame V n}
    (h : a + l ≤ n) (hp : IsSP G p) : IsSP G (seg a l h p) := by
  constructor
  · intro i j hij
    have hval := congrArg Fin.val (hp.1 hij)
    exact Fin.ext (Nat.add_left_cancel (show a + i.val = a + j.val from hval))
  · intro i
    exact hp.2 ⟨a + i.val, by omega⟩

private theorem ribbon_card_le_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (S : Finset V) (h : ∀ s : S, G.Adj x s.val) : S.card ≤ G.degree x := by
  apply Finset.card_le_card (t := G.neighborFinset x)
  exact fun v hv => (G.mem_neighborFinset x v).mpr (h ⟨v, hv⟩)

private def ribbonNode {S T : Finset V} (x y : V) : CenterLabel (↥S) (↥T) → V
  | .inl false => x
  | .inl true => y
  | .inr (.inl s) => s.val
  | .inr (.inr t) => t.val

private def ribbonTag {α β : Type*} (k : ℕ) : CenterLabel α β → ℕ
  | .inl false => 0
  | .inl true => k+2
  | .inr (.inl _) => 1
  | .inr (.inr _) => k+1

/-- Equal colors force equal kinds of node; within either terminal set we just use
injectivity of the inclusion into `V`. -/
private theorem ribbonNode_inj {k : ℕ} (hk : 0 < k) {x y : V} {S T : Finset V}
    (color : V → ℕ) (h : ∀ u : CenterLabel (↥S) (↥T), color (ribbonNode x y u) = ribbonTag k u) :
    Function.Injective (ribbonNode (S := S) (T := T) x y) := by
  intro u v he
  have ht := (h u).symm.trans ((congrArg color he).trans (h v))
  rcases u with ((_|_) | (s|t)) <;> rcases v with ((_|_) | (s'|t')) <;>
    simp only [ribbonTag] at ht <;> first
      | rfl
      | exact congrArg (fun a : S => Sum.inr (Sum.inl a)) (Subtype.ext he)
      | exact congrArg (fun b : T => Sum.inr (Sum.inr b)) (Subtype.ext he)
      | omega

open Classical in
/-- A separating family gives a routing between the terminal images, with at least
one distinct routed edge per ribbon and both terminal counts bounded by the degree. -/
theorem route_ribbons {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k D : ℕ) (hk : 0 < k) (hd : ∀ v, G.degree v ≤ D) (Q : Finset (PFrame V (k+2)))
    (hq : Q.Nonempty) (c : V → Fin (k+3)) (x y : V)
    (hpaths : ∀ p ∈ Q, IsSP G p ∧ PosColored c p ∧ p 0 = x ∧ p (Fin.last (k+2)) = y)
    (hsep : Separating Q) :
    ∃ S T : Finset V, ∃ B : ↥S → ↥T → Prop, S.card ≤ D ∧ T.card ≤ D ∧
      Nonempty (Routed G k B) ∧ Q.card ≤ Fintype.card {z : ↥S × ↥T // B z.1 z.2} := by
  classical
  let S := Q.image RBleft
  let T := Q.image RBright
  have hleft (s : S) : G.Adj x s.val ∧ (c s.val).val = 1 := by
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp s.property
    obtain ⟨hs, hc, hx, _⟩ := hpaths p hp
    rw [← he, ← hx]
    exact ⟨hs.2 0, congrArg Fin.val (hc ⟨1, by omega⟩)⟩
  have hright (t : T) : G.Adj y t.val ∧ (c t.val).val = k+1 := by
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp t.property
    obtain ⟨hs, hc, _, hy⟩ := hpaths p hp
    rw [← he, ← hy]
    exact ⟨(hs.2 (Fin.last (k+1))).symm, congrArg Fin.val (hc ⟨k+1, by omega⟩)⟩
  obtain ⟨p₀, hp₀⟩ := hq
  obtain ⟨_, hc₀, hx₀, hy₀⟩ := hpaths p₀ hp₀
  have nodeTag (u : CenterLabel (↥S) (↥T)) : (c (ribbonNode x y u)).val = ribbonTag k u := by
    rcases u with ((_|_) | (s|t))
    · simpa only [ribbonNode, ribbonTag, hx₀, Fin.val_zero] using congrArg Fin.val (hc₀ 0)
    · simpa only [ribbonNode, ribbonTag, hy₀, Fin.val_last] using congrArg Fin.val (hc₀ (Fin.last (k+2)))
    · exact (hleft s).2
    · exact (hright t).2
  let nodes : CenterLabel (↥S) (↥T) ↪ V :=
    ⟨ribbonNode x y, ribbonNode_inj hk (fun v => (c v).val) nodeTag⟩

  -- The edges are exactly the terminal pairs attained by `Q`.
  let ends (p : ↥Q) : ↥S × ↥T :=
    (⟨RBleft p.val, Finset.mem_image_of_mem _ p.property⟩,
     ⟨RBright p.val, Finset.mem_image_of_mem _ p.property⟩)
  let B (s : S) (t : T) : Prop := ∃ p : ↥Q, ends p = (s, t)
  let E := {z : ↥S × ↥T // B z.1 z.2}
  let edge (p : ↥Q) : E := ⟨ends p, p, rfl⟩
  have edge_inj : Function.Injective edge := by
    intro p q he
    exact Subtype.ext (hsep.1 p.val p.property q.val q.property
      (congrArg (fun e : E => e.val.1.val) he) (congrArg (fun e : E => e.val.2.val) he))
  have witness (e : E) : ∃ p : ↥Q, ends p = e.val := e.property
  choose src hsrc using witness
  have src_inj : Function.Injective src := by
    intro e f he
    exact Subtype.ext ((hsrc e).symm.trans ((congrArg ends he).trans (hsrc f)))

  -- Removing the apices shifts every path index up by one in the original frame.
  have hlen : 1 + k ≤ k+2 := by omega
  let path (e : E) := seg 1 k hlen (src e).val
  let shift (i : Fin (k+1)) : Fin (k+3) := ⟨1 + i.val, by omega⟩
  have shift_int (i : Fin (k+1)) (hi : Internal i) : RBint (shift i) := by
    obtain ⟨hlo, hhi⟩ := hi
    change 2 ≤ 1 + i.val ∧ 1 + i.val ≤ k
    omega
  refine ⟨S, T, B, (ribbon_card_le_degree G x S (fun s => (hleft s).1)).trans (hd x),
    (ribbon_card_le_degree G y T (fun t => (hright t).1)).trans (hd y), ⟨{
      nodes := nodes, leftAdj := fun s => (hleft s).1, rightAdj := fun t => (hright t).1,
      path := path, good := fun e => ribbon_seg_isSP hlen (hpaths _ (src e).property).1,
      start := fun e => congrArg (fun z : ↥S × ↥T => z.1.val) (hsrc e),
      finish := ?_, avoid := ?_, sep := ?_ }⟩, ?_⟩
  · intro e
    change seg 1 k hlen (src e).val (Fin.last k) = e.val.2.val
    simpa [seg, ends, RBright, Nat.add_comm] using congrArg (fun z : ↥S × ↥T => z.2.val) (hsrc e)
  · intro e i hi v hit
    have pos := congrArg Fin.val ((hpaths _ (src e).property).2.1 (shift i))
    have hv : (shift i).val = ribbonTag k v :=
      pos.symm.trans ((congrArg (fun u => (c u).val) hit).trans (nodeTag v))
    obtain ⟨hlo, hhi⟩ := shift_int i hi
    rcases v with ((_|_) | (s|t)) <;> simp only [ribbonTag] at hv <;> omega
  · intro e f hef i j hi hj
    exact hsep.2 _ (src e).property _ (src f).property (fun he => hef (src_inj (Subtype.ext he)))
      (shift i) (shift j) (shift_int i hi) (shift_int j hj)
  · rw [← Nat.card_eq_finsetCard Q, Fintype.card_eq_nat_card]
    exact Nat.card_le_card_of_injective edge edge_inj

end E571
