import Submission.ApexPaths
import Submission.ApexDefs

/-! # Lifting the link of a packed path family

Use only the vertices occurring in the two branch positions of the packed paths.
Each edge of this bipartite link has a unique path witness. Its two outer steps
realize spokes; its middle segment realizes a leg of the apex subdivision.
-/

open SimpleGraph Function

namespace Erdos571.ApexPaths

variable {V : Type*} {j : ℕ} {G : SimpleGraph V} {p q : V} {Q : Finset (Seq V (j+2))}

/-- Host vertices actually used at a given position. -/
private abbrev Occ (Q : Finset (Seq V (j+2))) (i : Fin (j+2+1)) :=
  {v : V // ∃ s : Q, s.val i = v}

private def atPos (s : Q) (i : Fin (j+2+1)) : Occ Q i := ⟨s.val i, s, rfl⟩

private abbrev rightPos (j : ℕ) : Fin (j+2+1) := ⟨j+1, by omega⟩

private abbrev LinkV (Q : Finset (Seq V (j+2))) := Occ Q 1 ⊕ Occ Q (rightPos j)

private def leftEnd (s : Q) : LinkV Q := .inl (atPos s 1)
private def rightEnd (s : Q) : LinkV Q := .inr (atPos s (rightPos j))

private def branchVal : LinkV Q → V := Sum.elim Subtype.val Subtype.val

/-- A link edge is precisely one of the occurring pairs, in either order. -/
private def linkGraph (Q : Finset (Seq V (j+2))) : SimpleGraph (LinkV Q) where
  Adj x y := (∃ s : Q, x = leftEnd s ∧ y = rightEnd s) ∨
             (∃ s : Q, y = leftEnd s ∧ x = rightEnd s)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by
    intro x h
    obtain ⟨s, hl, hr⟩ := h.elim id id
    exact Sum.inl_ne_inr (hl.symm.trans hr)⟩

private lemma linkProper : ∀ {u v : LinkV Q}, (linkGraph Q).Adj u v → u.isRight ≠ v.isRight := by
  rintro u v (⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩)
  · exact Bool.false_ne_true
  · exact Ne.symm Bool.false_ne_true

private def edgeOf (s : Q) : OE (linkGraph Q) Sum.isRight :=
  ⟨(leftEnd s, rightEnd s), rfl, rfl, Or.inl ⟨s, rfl, rfl⟩⟩

/-- In the forward orientation, recording the branch pair is a bijection. -/
private noncomputable def linkEquiv (pack : Packed G j p q Q) : Q ≃ OE (linkGraph Q) Sum.isRight :=
  Equiv.ofBijective edgeOf (by
    constructor
    · intro s t h
      apply Subtype.ext
      apply pack.pair _ s.prop _ t.prop
      · exact congrArg (fun e : OE (linkGraph Q) Sum.isRight ↦ branchVal e.val.1) h
      · exact congrArg (fun e : OE (linkGraph Q) Sum.isRight ↦ branchVal e.val.2) h
    · intro e
      rcases e.prop.2.2 with ⟨s, hl, hr⟩ | ⟨s, hl, hr⟩
      · exact ⟨s, Subtype.ext (Prod.ext hl.symm hr.symm)⟩
      · exact (Bool.false_ne_true (e.prop.1.symm.trans (congrArg Sum.isRight hr))).elim)

open scoped Classical in
private lemma link_card_edges [Fintype V] (pack : Packed G j p q Q) :
    Q.card = (linkGraph Q).edgeFinset.card := by
  classical
  calc
    Q.card = Fintype.card Q := (Fintype.card_coe Q).symm
    _ = Fintype.card (linkGraph Q).edgeSet := Fintype.card_congr
          ((linkEquiv pack).trans (oeEquivEdgeSet _ _ linkProper))
    _ = _ := card_edgeSet

private lemma left_adj (pack : Packed G j p q Q) (x : Occ Q 1) : G.Adj p x.val := by
  obtain ⟨_, s, rfl⟩ := x
  rw [← pack.head _ s.prop]
  exact (pack.valid _ s.prop).2 0

private lemma right_adj (pack : Packed G j p q Q) (x : Occ Q (rightPos j)) : G.Adj q x.val := by
  obtain ⟨_, s, rfl⟩ := x
  rw [← pack.tail _ s.prop]
  exact ((pack.valid _ s.prop).2 (Fin.last (j+1))).symm

open scoped Classical in
private lemma link_card_verts [Fintype V] [DecidableRel G.Adj] (pack : Packed G j p q Q) :
    Fintype.card (LinkV Q) ≤ G.degree p + G.degree q := by
  classical
  have side (i : Fin (j+2+1)) (a : V) (ha : ∀ x : Occ Q i, G.Adj a x.val) :
      Fintype.card (Occ Q i) ≤ G.degree a := by
    rw [← G.card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective (fun x : Occ Q i ↦ (⟨x.val, ha x⟩ : G.neighborSet a))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun y : G.neighborSet a ↦ y.val) h))
  rw [Fintype.card_sum]
  exact Nat.add_le_add (side _ p (left_adj pack)) (side _ q (right_adj pack))

/-- Distinct roles have disjoint sets of host vertices, even across different paths. -/
private lemma occ_ne (pack : Packed G j p q Q) {i k : Fin (j+2+1)}
    (x : Occ Q i) (y : Occ Q k) (hik : i.val ≠ k.val) : x.val ≠ y.val := by
  obtain ⟨_, s, rfl⟩ := x
  obtain ⟨_, t, rfl⟩ := y
  exact fun h ↦ hik (congrArg Fin.val (pack.roles _ s.prop _ t.prop i k h))

private def apexPos (j : ℕ) : Bool → Fin (j+2+1)
  | false => 0
  | true => Fin.last (j+2)

/-- Use one witness for both apices; their positions are distinct. -/
private def apexEmb (pack : Packed G j p q Q) (s : Q) : Bool ↪ V where
  toFun b := s.val (apexPos j b)
  inj' := by
    intro b d h
    have he := congrArg Fin.val (pack.roles _ s.prop _ s.prop _ _ h)
    cases b <;> cases d <;> simp_all [apexPos]

private def branchEmb (hj : 1 ≤ j) (pack : Packed G j p q Q) : LinkV Q ↪ V :=
  ⟨branchVal, Subtype.coe_injective.sumElim Subtype.coe_injective
    (fun x y ↦ occ_ne pack x y (by change 1 ≠ j+1; omega))⟩

/-- A private index `k` of a middle leg has position `k + 2` in the full path. -/
private abbrev midPos (k : Fin (j-1)) : Fin (j+2+1) := ⟨k.val+2, by have := k.isLt; omega⟩

private lemma mid_bounds (k : Fin (j-1)) : 2 ≤ (midPos k).val ∧ (midPos k).val ≤ j := by
  change 2 ≤ k.val + 2 ∧ k.val + 2 ≤ j
  have := k.isLt
  omega

private lemma link_lifts (hj : 1 ≤ j) (pack : Packed G j p q Q) (s₀ : Q) :
    apexGraph (linkGraph Q) Sum.isRight j ⊑ G := by
  let E := OE (linkGraph Q) Sum.isRight
  let w : E ≃ Q := (linkEquiv pack).symm
  let leg (e : E) (k : Fin (j+1)) := (w e).val ⟨k.val+1, by omega⟩
  refine ⟨apexCopyOfPaths _ _ j (apexEmb pack s₀) (branchEmb hj pack) leg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · -- Equal private vertices determine first their position, then their whole path.
    rintro ⟨e,i⟩ ⟨d,k⟩ h
    change (w e).val (midPos i) = (w d).val (midPos k) at h
    have pos := congrArg Fin.val (pack.roles _ (w e).prop _ (w d).prop _ _ h)
    obtain rfl : i = k := Fin.ext (Nat.add_right_cancel pos)
    refine Prod.ext ?_ rfl
    apply w.injective
    exact Subtype.ext (pack.privateMid _ (w e).prop _ (w d).prop _
      (mid_bounds i).1 (mid_bounds i).2 h)
  · -- Apices versus branch vertices.
    rintro b (x | y)
    · apply occ_ne pack (atPos s₀ (apexPos j b)) x
      cases b <;> simp [apexPos]
    · apply occ_ne pack (atPos s₀ (apexPos j b)) y
      cases b <;> simp [apexPos]
  · -- Apices versus leg interiors.
    rintro b ⟨e,k⟩
    apply occ_ne pack (atPos s₀ (apexPos j b)) (atPos (w e) (midPos k))
    have hb := mid_bounds k
    cases b <;> simp only [apexPos, Fin.val_zero, Fin.val_last] <;> omega
  · -- Branch vertices versus leg interiors.
    rintro (x | y) ⟨e,k⟩
    · apply occ_ne pack x (atPos (w e) (midPos k))
      have hb := mid_bounds k
      simp only [Fin.val_one]
      omega
    · apply occ_ne pack y (atPos (w e) (midPos k))
      have hb := mid_bounds k
      change j+1 ≠ (midPos k).val
      omega
  · intro e
    exact congrArg (fun d : E ↦ branchVal d.val.1) ((linkEquiv pack).apply_symm_apply e)
  · intro e
    exact congrArg (fun d : E ↦ branchVal d.val.2) ((linkEquiv pack).apply_symm_apply e)
  · rintro (x | y)
    · change G.Adj (s₀.val 0) x.val
      rw [pack.head _ s₀.prop]
      exact left_adj pack x
    · change G.Adj (s₀.val (Fin.last (j+2))) y.val
      rw [pack.tail _ s₀.prop]
      exact right_adj pack y
  · intro e k
    exact (pack.valid _ (w e).prop).2 ⟨k.val+1, by omega⟩

/-- In an apex-free host of degree at most `Δ`, a packed family is no larger than
the ordinary extremal number of the connected base at some order `m ≤ 2 * Δ`. -/
theorem packed_card_le_ex {U : Type*} (B : SimpleGraph U) (c : U → Bool) (j : ℕ)
    (hB : B.Connected) (hc : ∀ {u v}, B.Adj u v → c u ≠ c v) (hj : 1 ≤ j)
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hfree : (apexGraph B c j).Free G) {p q : V} {Q : Finset (Seq V (j+2))}
    (pack : Packed G j p q Q) : ∃ m ≤ 2*Δ, Q.card ≤ extremalNumber m B := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | ⟨s,hs⟩
  · exact ⟨0, Nat.zero_le _, Nat.zero_le _⟩
  have hlink : B.Free (linkGraph Q) := fun h ↦ hfree
    ((apexGraph_mono_of_connected h hB hc linkProper j).trans (link_lifts hj pack ⟨s,hs⟩))
  refine ⟨Fintype.card (LinkV Q), ?_, ?_⟩
  · have hn := link_card_verts pack
    have hp := hdeg p
    have hq := hdeg q
    omega
  · rw [link_card_edges pack]
    exact card_edgeFinset_le_extremalNumber hlink

end Erdos571.ApexPaths
