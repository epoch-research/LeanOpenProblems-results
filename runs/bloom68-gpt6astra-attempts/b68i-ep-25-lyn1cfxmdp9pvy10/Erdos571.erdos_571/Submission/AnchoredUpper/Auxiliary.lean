import Submission.AnchoredUpper.Basic
import Submission.AnchoredUpper.Packing
import Submission.ExtremalBounds

/-! # The auxiliary graph and lifting an ordinary copy through private paths -/

namespace Erdos571Proof
namespace AnchoredUpper

open SimpleGraph
open scoped BigOperators

variable {A V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Reversing a middle path just reverses its private-role indices. -/
theorem middle_reverse_inner (p : Path G (k + 2)) (i : Fin (k - 1)) :
    (middle p).reverse ⟨i.val + 1, by omega⟩ = p (privateRole k i.rev) := by
  simp only [Path.reverse_apply, middle, Path.subpath_apply, privateRole]
  apply congrArg p
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

def orientedMiddle (p : Path G (k + 2)) (b : Bool) : Path G k :=
  if b then (middle p).reverse else middle p

theorem orientedMiddle_initial (p : Path G (k + 2)) (b : Bool) :
    (orientedMiddle p b).initial = if b then p (rightRole k) else p (leftRole k) := by
  cases b
  · exact middle_initial p
  · exact (Path.initial_reverse (middle p)).trans (middle_terminal p)

theorem orientedMiddle_terminal (p : Path G (k + 2)) (b : Bool) :
    (orientedMiddle p b).terminal = if b then p (leftRole k) else p (rightRole k) := by
  cases b
  · exact middle_terminal p
  · exact (Path.terminal_reverse (middle p)).trans (middle_initial p)

theorem orientedMiddle_inner (p : Path G (k + 2)) (b : Bool) (i : Fin (k - 1)) :
    ∃ j : Fin (k - 1), orientedMiddle p b ⟨i.val + 1, by omega⟩ = p (privateRole k j) := by
  cases b
  · exact ⟨i, middle_inner p i⟩
  · exact ⟨i.rev, middle_reverse_inner p i⟩

/-- The lightweight Boolean-coloring uniqueness lemma. This is kept here because
`AlgebraicGraph` and `AnchoredGraph.Basic` currently declare identically named
oriented-edge instances and cannot be imported together. -/
theorem color_eq_of_reachable {J : SimpleGraph A} (c d : J.Coloring Bool)
    {a b : A} (h : J.Reachable a b) (ha : c a = d a) : c b = d b := by
  obtain ⟨p⟩ := h
  revert ha
  induction p with
  | nil => exact id
  | @cons u v w h p ih =>
    intro hu
    apply ih
    have h₁ := c.valid h
    have h₂ := d.valid h
    cases hc : c u <;> cases hv : c v <;> cases hv' : d v <;> simp_all

/-- Uniqueness of a connected bipartition, used in the form needed to place
both anchors consistently. -/
theorem compatible_anchors (J : SimpleGraph A) (c d : J.Coloring Bool)
    (hconn : J.Connected) (x y : V) (hxy : x ≠ y) :
    ∃ anchor : Bool → V, Function.Injective anchor ∧
      (∀ a, anchor (c a) = if d a then y else x) ∧
      (∀ b, anchor b = x ∨ anchor b = y) := by
  obtain ⟨a₀⟩ := hconn.nonempty
  by_cases h : c a₀ = d a₀
  · have he (a : A) : c a = d a := color_eq_of_reachable c d (hconn a₀ a) h
    refine ⟨fun b => if b then y else x, ?_, ?_, ?_⟩
    · intro a b hab
      cases a <;> cases b <;> simp_all
    · intro a
      rw [he]
    · intro b
      cases b <;> simp
  · let d' : J.Coloring Bool := Coloring.mk (fun a => !(d a))
      (fun hab he => d.valid hab (Bool.not_inj he))
    have he₀ : c a₀ = d' a₀ := by
      change c a₀ = !(d a₀)
      cases hc : c a₀ <;> cases hd : d a₀ <;> simp_all
    have he (a : A) : c a = !(d a) := color_eq_of_reachable c d' (hconn a₀ a) he₀
    refine ⟨fun b => if b then x else y, ?_, ?_, ?_⟩
    · intro a b hab
      cases a <;> cases b <;> simp_all [Ne.symm hxy]
    · intro a
      rw [he]
      cases d a <;> rfl
    · intro b
      cases b <;> simp

abbrev LeftSide (G : SimpleGraph V) (color : V → Fin (k + 3)) (x : V) :=
  {v : V // G.Adj x v ∧ color v = leftRole k}
abbrev RightSide (G : SimpleGraph V) (color : V → Fin (k + 3)) (y : V) :=
  {v : V // G.Adj y v ∧ color v = rightRole k}
abbrev AuxVertex (G : SimpleGraph V) (color : V → Fin (k + 3)) (x y : V) :=
  LeftSide G color x ⊕ RightSide G color y

def auxBranch (color : V → Fin (k + 3)) (x y : V) : AuxVertex G color x y → V :=
  Sum.elim Subtype.val Subtype.val

theorem auxBranch_injective (hk : 0 < k) (color : V → Fin (k + 3)) (x y : V) :
    Function.Injective (auxBranch (G := G) color x y) := by
  rintro (a | b) (a' | b') h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have hh : leftRole k = rightRole k := a.2.2.symm.trans ((congrArg color h).trans b'.2.2)
    have := congrArg Fin.val hh
    change 1 = k + 1 at this
    omega
  · have hh : rightRole k = leftRole k := b.2.2.symm.trans ((congrArg color h).trans a'.2.2)
    have := congrArg Fin.val hh
    change k + 1 = 1 at this
    omega
  · exact congrArg Sum.inr (Subtype.ext h)

def auxiliary (color : V → Fin (k + 3)) (x y : V) (T : Finset (Path G (k + 2))) :
    SimpleGraph (AuxVertex G color x y) where
  Adj
    | .inl u, .inr v => ∃ p ∈ T, p (leftRole k) = u.val ∧ p (rightRole k) = v.val
    | .inr v, .inl u => ∃ p ∈ T, p (leftRole k) = u.val ∧ p (rightRole k) = v.val
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

def auxiliaryColor (color : V → Fin (k + 3)) (x y : V) (T : Finset (Path G (k + 2))) :
    (auxiliary color x y T).Coloring Bool :=
  Coloring.mk Sum.isRight (by
    rintro (a | b) (a' | b') h <;> simp_all [auxiliary])

theorem auxBranch_color (color : V → Fin (k + 3)) (x y : V)
    (a : AuxVertex G color x y) :
    color (auxBranch color x y a) = if a.isRight then rightRole k else leftRole k := by
  cases a with
  | inl a => exact a.2.2
  | inr b => exact b.2.2

theorem auxBranch_adj (color : V → Fin (k + 3)) (x y : V)
    (a : AuxVertex G color x y) :
    G.Adj (if a.isRight then y else x) (auxBranch color x y a) := by
  cases a with
  | inl a => exact a.2.1
  | inr b => exact b.2.1

/-- Each auxiliary edge is represented by a selected path, with its orientation
recorded separately. -/
theorem auxiliary_edge_path (color : V → Fin (k + 3)) (x y : V)
    (T : Finset (Path G (k + 2))) {a b : AuxVertex G color x y}
    (hab : (auxiliary color x y T).Adj a b) :
    ∃ (p : T) (rev : Bool),
      (orientedMiddle p.1 rev).initial = auxBranch color x y a ∧
      (orientedMiddle p.1 rev).terminal = auxBranch color x y b := by
  rcases a with a | a <;> rcases b with b | b
  · exact hab.elim
  · obtain ⟨p, hp, hx, hy⟩ := hab
    exact ⟨⟨p, hp⟩, false, (orientedMiddle_initial p false).trans hx,
      (orientedMiddle_terminal p false).trans hy⟩
  · obtain ⟨p, hp, hx, hy⟩ := hab
    exact ⟨⟨p, hp⟩, true, (orientedMiddle_initial p true).trans hy,
      (orientedMiddle_terminal p true).trans hx⟩
  · exact hab.elim

variable [Fintype V] [DecidableRel G.Adj]

open Classical in
theorem aux_order_le (color : V → Fin (k + 3)) (x y : V) (D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) :
    Fintype.card (AuxVertex G color x y) ≤ 2 * D := by
  have hL : Fintype.card (LeftSide G color x) ≤ G.degree x := by
    calc
      _ ≤ Fintype.card (G.neighborSet x) := Fintype.card_le_of_injective
        (fun v : LeftSide G color x => (⟨v.1, v.2.1⟩ : G.neighborSet x))
        (fun _ _ h => Subtype.ext (congrArg (fun a : G.neighborSet x => a.val) h))
      _ = _ := G.card_neighborSet_eq_degree x
  have hR : Fintype.card (RightSide G color y) ≤ G.degree y := by
    calc
      _ ≤ Fintype.card (G.neighborSet y) := Fintype.card_le_of_injective
        (fun v : RightSide G color y => (⟨v.1, v.2.1⟩ : G.neighborSet y))
        (fun _ _ h => Subtype.ext (congrArg (fun a : G.neighborSet y => a.val) h))
      _ = _ := G.card_neighborSet_eq_degree y
  rw [Fintype.card_sum]
  have := hD x
  have := hD y
  omega

open Classical in
/-- Distinct branch pairs give distinct ordinary auxiliary edges. -/
theorem packed_card_le_aux_edges (color : V → Fin (k + 3)) (x y : V)
    (T : Finset (Path G (k + 2)))
    (hx : ∀ p ∈ T, p.initial = x) (hy : ∀ p ∈ T, p.terminal = y)
    (hcolor : ∀ p ∈ T, ∀ i, color (p i) = i)
    (hpair : (T : Set (Path G (k + 2))).Pairwise Compatible) :
    T.card ≤ (auxiliary color x y T).edgeFinset.card := by
  classical
  let l (p : T) : LeftSide G color x := ⟨p.1 (leftRole k), by
    constructor
    · rw [← hx p.1 p.2]
      exact p.1.adj 0
    · exact hcolor p.1 p.2 _⟩
  let r (p : T) : RightSide G color y := ⟨p.1 (rightRole k), by
    constructor
    · rw [← hy p.1 p.2]
      exact (p.1.adj ⟨k + 1, by omega⟩).symm
    · exact hcolor p.1 p.2 _⟩
  let E : T → (auxiliary color x y T).edgeSet := fun p =>
    ⟨s(Sum.inl (l p), Sum.inr (r p)), ⟨p.1, p.2, rfl, rfl⟩⟩
  have hE : Function.Injective E := by
    intro p q he
    have hh := Sym2.eq_iff.mp (congrArg Subtype.val he)
    rcases hh with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · apply Subtype.ext
      by_contra hpq
      apply (hpair p.2 q.2 hpq).1
      exact Prod.ext (congrArg Subtype.val (Sum.inl.inj hl))
        (congrArg Subtype.val (Sum.inr.inj hr))
    · cases hl
  have hh := Nat.card_le_card_of_injective E hE
  simpa only [Nat.card_eq_finsetCard, Nat.card_eq_fintype_card,
    card_edgeSet, Fintype.card_coe] using hh

omit [Fintype V] [DecidableRel G.Adj] in
/-- A copy in the auxiliary graph lifts through the globally private labels.
Connectedness is used only to orient the two anchor classes. -/
theorem q_of_auxiliary_copy (J : SimpleGraph A) (c : J.Coloring Bool)
    (hconn : J.Connected) (hk : 0 < k) (color : V → Fin (k + 3)) (x y : V)
    (T : Finset (Path G (k + 2))) (hT : T.Nonempty)
    (hx : ∀ p ∈ T, p.initial = x) (hy : ∀ p ∈ T, p.terminal = y)
    (hcolor : ∀ p ∈ T, ∀ i, color (p i) = i)
    (hpair : (T : Set (Path G (k + 2))).Pairwise Compatible)
    (copy : Copy J (auxiliary color x y T)) : AnchoredGraph.Q J c k ⊑ G := by
  classical
  obtain ⟨p₀, hp₀⟩ := hT
  have hcx : color x = 0 := (congrArg color (hx p₀ hp₀)).symm.trans (hcolor p₀ hp₀ 0)
  have hcy : color y = Fin.last (k + 2) :=
    (congrArg color (hy p₀ hp₀)).symm.trans (hcolor p₀ hp₀ (Fin.last (k + 2)))
  have hxy : x ≠ y := by
    intro he
    have hh := congrArg Fin.val (hcx.symm.trans ((congrArg color he).trans hcy))
    change 0 = k + 2 at hh
    omega
  let d : J.Coloring Bool := Coloring.mk (fun a => (copy a).isRight)
    (fun h => (auxiliaryColor color x y T).valid (copy.toHom.map_adj h))
  obtain ⟨anchor, ha, hae, harange⟩ := compatible_anchors J c d hconn x y hxy
  let branch : A → V := fun a => auxBranch color x y (copy a)
  have hb : Function.Injective branch := (auxBranch_injective hk color x y).comp copy.injective
  have haRoles (b : Bool) : color (anchor b) = 0 ∨ color (anchor b) = Fin.last (k + 2) := by
    rcases harange b with h | h
    · exact Or.inl (by rw [h, hcx])
    · exact Or.inr (by rw [h, hcy])
  have hbRoles (a : A) : color (branch a) = leftRole k ∨ color (branch a) = rightRole k := by
    have hh := auxBranch_color color x y (copy a)
    cases h : (copy a).isRight
    · exact Or.inl (by simpa only [h, Bool.false_eq_true, if_false] using hh)
    · exact Or.inr (by simpa only [h, if_true] using hh)
  have hab (a : Bool) (b : A) : anchor a ≠ branch b := by
    intro he
    rcases haRoles a with h₁ | h₁ <;> rcases hbRoles b with h₂ | h₂ <;>
      have hh := congrArg Fin.val (h₁.symm.trans ((congrArg color he).trans h₂)) <;>
      simp only [leftRole, rightRole, Fin.val_zero, Fin.val_last] at hh <;> omega
  have hex (e : Subdivision.OrientedEdge J c) :=
    auxiliary_edge_path color x y T (copy.toHom.map_adj e.2.1)
  choose selected rev hfirst hlast using hex
  have hs : Function.Injective selected := by
    intro e e' he
    by_cases hr : rev e = rev e'
    · have hp : orientedMiddle (selected e).1 (rev e) =
          orientedMiddle (selected e').1 (rev e') := by rw [he, hr]
      apply Subtype.ext
      apply Prod.ext
      · apply hb
        exact (hfirst e).symm.trans ((congrArg Path.initial hp).trans (hfirst e'))
      · apply hb
        exact (hlast e).symm.trans ((congrArg Path.terminal hp).trans (hlast e'))
    · have hp : (orientedMiddle (selected e).1 (rev e)).initial =
          (orientedMiddle (selected e').1 (rev e')).terminal := by
        rw [he, orientedMiddle_initial, orientedMiddle_terminal]
        cases h₁ : rev e <;> cases h₂ : rev e' <;> simp_all
      have hverts : e.val.1 = e'.val.2 := hb ((hfirst e).symm.trans (hp.trans (hlast e')))
      have hc := e.2.2.1
      rw [hverts, e'.2.2.2] at hc
      contradiction
  apply q_of_private_paths J c hk G anchor branch
    (fun e => orientedMiddle (selected e).1 (rev e)) ha hb hab
  · intro a
    rw [hae]
    exact auxBranch_adj color x y (copy a)
  · exact hfirst
  · exact hlast
  · intro e i a
    obtain ⟨j, hj⟩ := orientedMiddle_inner (selected e).1 (rev e) i
    rw [hj]
    intro he
    have hi := hcolor (selected e).1 (selected e).2 (privateRole k j)
    rcases haRoles a with h | h <;>
      have hh := congrArg Fin.val (hi.symm.trans ((congrArg color he).trans h)) <;>
      simp only [privateRole, Fin.val_zero, Fin.val_last] at hh <;> omega
  · intro e i a
    obtain ⟨j, hj⟩ := orientedMiddle_inner (selected e).1 (rev e) i
    rw [hj]
    intro he
    have hi := hcolor (selected e).1 (selected e).2 (privateRole k j)
    rcases hbRoles a with h | h <;>
      have hh := congrArg Fin.val (hi.symm.trans ((congrArg color he).trans h)) <;>
      simp only [privateRole, leftRole, rightRole] at hh <;> omega
  · intro e e' he i j
    obtain ⟨a, ha⟩ := orientedMiddle_inner (selected e).1 (rev e) i
    obtain ⟨b, hb⟩ := orientedMiddle_inner (selected e').1 (rev e') j
    rw [ha, hb]
    exact (hpair (selected e).2 (selected e').2
      (fun h => he (hs (Subtype.ext h)))).2 a b

open Classical in
/-- The extremal hypothesis bounds the entire selected family, on at most `2D`
auxiliary vertices. This also covers an empty packed family. -/
theorem packed_card_bound (J : SimpleGraph A) (c : J.Coloring Bool)
    (hconn : J.Connected) (hk : 0 < k) {γ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hupper : ∀ n : ℕ, (extremalNumber n J : ℝ) ≤ C * (n : ℝ) ^ γ)
    (color : V → Fin (k + 3)) (x y : V) (T : Finset (Path G (k + 2)))
    (hx : ∀ p ∈ T, p.initial = x) (hy : ∀ p ∈ T, p.terminal = y)
    (hcolor : ∀ p ∈ T, ∀ i, color (p i) = i)
    (hpair : (T : Set (Path G (k + 2))).Pairwise Compatible)
    (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (hfree : ¬ AnchoredGraph.Q J c k ⊑ G) :
    (T.card : ℝ) ≤ C * (2 * (D : ℝ)) ^ γ := by
  classical
  by_cases hT : T.Nonempty
  · have hfree' : J.Free (auxiliary color x y T) := by
      rintro ⟨copy⟩
      exact hfree (q_of_auxiliary_copy J c hconn hk color x y T hT hx hy hcolor hpair copy)
    calc
      _ ≤ ((auxiliary color x y T).edgeFinset.card : ℝ) :=
        Nat.cast_le.mpr (packed_card_le_aux_edges color x y T hx hy hcolor hpair)
      _ ≤ (extremalNumber (Fintype.card (AuxVertex G color x y)) J : ℝ) :=
        Nat.cast_le.mpr (card_edgeFinset_le_extremalNumber hfree')
      _ ≤ C * (Fintype.card (AuxVertex G color x y) : ℝ) ^ γ := hupper _
      _ ≤ C * (2 * (D : ℝ)) ^ γ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast aux_order_le color x y D hD) hγ) hC
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    rw [he, Finset.card_empty, Nat.cast_zero]
    positivity

end AnchoredUpper
end Erdos571Proof
