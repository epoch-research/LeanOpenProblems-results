import Submission.RootedPower.AsymptoticLower
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Balance and exponent arithmetic for the short-apex transform

The parameter `k` counts the private interior vertices per old edge, so that
`L = k + 1` is the length of each replacement path. There is one new root per
old side with a nonroot, and every old nonroot sees its own side's new root.
No upper bound for the transformed powers is assumed.
-/

namespace Apex

open Function SimpleGraph Erdos571Rooted
open scoped BigOperators

noncomputable section

set_option autoImplicit false

section Complement

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Retained nonroots for the complementary test for rooted balance. -/
abbrev BalanceKeptNonroots (R : Finset V) (P : V → Prop) := {v : Nonroot R // P v.val}

/-- Edges whose two endpoints are retained for the complementary test. -/
abbrev BalanceKeptEdges (G : SimpleGraph V) (P : V → Prop) :=
  {e : G.edgeSet // ∀ v ∈ e.val, P v}

private theorem Balance_natCard_nonroot (R : Finset V) : Nat.card (Nonroot R) = nonrootCount R :=
  Nat.card_eq_fintype_card

private def BalanceRemoved (P : V → Prop) : Finset V :=
  Finset.univ.filter (fun v ↦ ¬ P v)

private theorem Balance_complement_count (R : Finset V) (G : SimpleGraph V)
    (P : V → Prop) (hP : ∀ v ∈ R, P v) :
    let S := BalanceRemoved P
    Disjoint S R ∧
      Nat.card (BalanceKeptNonroots R P) + S.card = nonrootCount R ∧
      Nat.card (BalanceKeptEdges G P) +
        Nat.card {e : G.edgeSet // ∃ v ∈ S, v ∈ e.val} = Nat.card G.edgeSet := by
  classical
  dsimp only
  set S := BalanceRemoved P
  have hS (v : V) : v ∈ S ↔ ¬ P v := by simp [S, BalanceRemoved]
  have hd : Disjoint S R := Finset.disjoint_left.mpr (fun v h₁ h₂ ↦ (hS v).mp h₁ (hP v h₂))
  refine ⟨hd, ?_, ?_⟩
  · let e : {v : Nonroot R // ¬ P v.val} ≃ S :=
      { toFun := fun v ↦ ⟨v.val.val, (hS _).mpr v.property⟩
        invFun := fun v ↦ ⟨⟨v.val, fun h ↦ (hS _).mp v.property (hP _ h)⟩, (hS _).mp v.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hc := Nat.card_congr (Equiv.sumCompl (fun v : Nonroot R ↦ P v.val))
    rw [Nat.card_sum, Nat.card_congr e, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe,
      Nat.card_eq_fintype_card (α := Nonroot R)] at hc
    exact hc
  · let e : {e : G.edgeSet // ¬ ∀ v ∈ e.val, P v} ≃
        {e : G.edgeSet // ∃ v ∈ S, v ∈ e.val} :=
      Equiv.subtypeEquivRight (fun e ↦ by simp only [not_forall, hS]; aesop)
    have hc := Nat.card_congr (Equiv.sumCompl (fun e : G.edgeSet ↦ ∀ v ∈ e.val, P v))
    rwa [Nat.card_sum, Nat.card_congr e] at hc

/-- `GraphBalanced` can be tested by retaining all the roots and counting induced edges,
rather than by counting the incident edges of a removed subset. -/
theorem Balance_iff_kept (R : Finset V) (G : SimpleGraph V) :
    GraphBalanced R G ↔ ∀ (P : V → Prop), (∀ v ∈ R, P v) →
      nonrootCount R * Nat.card (BalanceKeptEdges G P) ≤
        Nat.card G.edgeSet * Nat.card (BalanceKeptNonroots R P) := by
  classical
  constructor
  · intro h P hP
    obtain ⟨hd, hv, he⟩ := Balance_complement_count R G P hP
    have hl := h _ hd
    nlinarith only [hl, congrArg (Nat.card G.edgeSet * ·) hv, congrArg (nonrootCount R * ·) he]
  · intro h S hd
    let P : V → Prop := (· ∉ S)
    have hP : ∀ v ∈ R, P v := fun v hv hS ↦ Finset.disjoint_left.mp hd hS hv
    obtain ⟨_, hv, he⟩ := Balance_complement_count R G P hP
    have hs : BalanceRemoved P = S := by ext v; simp [P, BalanceRemoved]
    rw [hs] at hv he
    have hl := h P hP
    nlinarith only [hl, congrArg (Nat.card G.edgeSet * ·) hv, congrArg (nonrootCount R * ·) he]

end Complement

section Transform

variable {V : Type*} [Fintype V]
variable (R : Finset V) (J : SimpleGraph V) (χ : ProperColoring J) (k : ℕ)

/-- The edge label contains the unique orientation from old side `false` to old side `true`. -/
abbrev BalanceOldEdge := ↥(orientedEdges J χ.val)

/-- An apex exists exactly on a side with an original nonroot. -/
abbrev BalanceApex (R : Finset V) (χ : V → Bool) :=
  {s : Bool // ∃ v : Nonroot R, χ v.val = s}

noncomputable instance : Fintype (BalanceApex R χ.val) := Fintype.ofFinite _

/-- Original vertices, private subdivision interiors, and the nonempty side apices. -/
abbrev BalanceVertex := V ⊕ ((BalanceOldEdge J χ × Fin k) ⊕ BalanceApex R χ.val)

/-- Every old edge gives `k+1` segments; every old nonroot gives one short apex edge. -/
abbrev BalanceEdgeLabel := (BalanceOldEdge J χ × Fin (k+1)) ⊕ Nonroot R

/-- The successive positions of the replacement path of an old edge. -/
def BalancePosition (e : BalanceOldEdge J χ) : Fin (k+2) → BalanceVertex R J χ k :=
  Fin.cases (.inl e.val.1)
    (Fin.lastCases (.inl e.val.2) (fun i : Fin k ↦ .inr (.inl (e, i))))

variable {R J χ k}

@[simp] theorem Balance_position_zero (e : BalanceOldEdge J χ) :
    BalancePosition R J χ k e 0 = .inl e.val.1 := by simp [BalancePosition]

@[simp] theorem Balance_position_last (e : BalanceOldEdge J χ) :
    BalancePosition R J χ k e (Fin.last (k+1)) = .inl e.val.2 := by
  change BalancePosition R J χ k e (Fin.last k).succ = _
  simp only [BalancePosition, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem Balance_position_inside (e : BalanceOldEdge J χ) (i : Fin k) :
    BalancePosition R J χ k e i.castSucc.succ = .inr (.inl (e, i)) := by
  simp [BalancePosition]

private theorem Balance_position_cases (e : BalanceOldEdge J χ) (i : Fin (k+2)) :
    (i = 0 ∧ BalancePosition R J χ k e i = .inl e.val.1) ∨
    (i = Fin.last (k+1) ∧ BalancePosition R J χ k e i = .inl e.val.2) ∨
    ∃ j : Fin k, i = j.castSucc.succ ∧ BalancePosition R J χ k e i = .inr (.inl (e, j)) := by
  refine Fin.cases (Or.inl ⟨rfl, Balance_position_zero e⟩) (Fin.lastCases ?_ ?_) i
  · exact Or.inr (Or.inl ⟨Fin.succ_last k, by simp⟩)
  · intro j
    exact Or.inr (Or.inr ⟨j, rfl, Balance_position_inside e j⟩)

private theorem Balance_position_injective (e : BalanceOldEdge J χ) :
    Injective (BalancePosition R J χ k e) := by
  have hn : e.val.1 ≠ e.val.2 := (mem_orientedEdges.mp e.property).1.ne
  intro i j h
  rcases Balance_position_cases (R := R) e i with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨i, rfl, _⟩ <;>
    rcases Balance_position_cases (R := R) e j with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨j, rfl, _⟩ <;>
    simp_all

private theorem Balance_position_ne_apex (e : BalanceOldEdge J χ) (i : Fin (k+2))
    (a : BalanceApex R χ.val) : BalancePosition R J χ k e i ≠ .inr (.inr a) := by
  rcases Balance_position_cases (R := R) e i with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp

private theorem Balance_row_of_inside {e f : BalanceOldEdge J χ} {i : Fin (k+2)} {j : Fin k}
    (h : BalancePosition R J χ k e i = .inr (.inl (f,j))) : e = f := by
  rcases Balance_position_cases (R := R) e i with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp_all

/-- The original labels of the two endpoints of a short edge determine its apex. -/
def BalanceOwnApex (v : Nonroot R) : BalanceApex R χ.val := ⟨χ.val v.val, ⟨v, rfl⟩⟩

/-- Endpoint pair of a new edge. The order here follows the old orientation
on the replacement paths, not necessarily the new bipartition. -/
def BalanceEnds (p : BalanceEdgeLabel R J χ k) : BalanceVertex R J χ k × BalanceVertex R J χ k :=
  match p with
  | .inl (e, i) => (BalancePosition R J χ k e i.castSucc, BalancePosition R J χ k e i.succ)
  | .inr v => (.inl v.val, .inr (.inr (BalanceOwnApex (χ := χ) v)))

/-- Unordered edge of the new graph. -/
def BalanceEdge (p : BalanceEdgeLabel R J χ k) : Sym2 (BalanceVertex R J χ k) :=
  s((BalanceEnds p).1, (BalanceEnds p).2)

private theorem Balance_ends_ne (p : BalanceEdgeLabel R J χ k) :
    (BalanceEnds p).1 ≠ (BalanceEnds p).2 := by
  rcases p with ⟨e,i⟩ | v
  · exact fun h ↦ (ne_of_lt Fin.castSucc_lt_succ) (Balance_position_injective e h)
  · simp [BalanceEnds]

private theorem Balance_same_row_of_segment_eq
    {e f : BalanceOldEdge J χ} {i j : Fin (k+1)}
    (h : BalanceEdge (.inl (e,i) : BalanceEdgeLabel R J χ k) = BalanceEdge (.inl (f,j))) :
    e = f := by
  cases k with
  | zero =>
    have h1 (i : Fin 1) : i.castSucc = 0 := by apply Fin.ext; have := i.isLt; simp only [Fin.val_castSucc, Fin.val_zero]; omega
    have h2 (i : Fin 1) : i.succ = Fin.last 1 := by apply Fin.ext; have := i.isLt; simp only [Fin.val_succ, Fin.val_last]; omega
    simp only [BalanceEdge, BalanceEnds, h1, h2, Balance_position_zero, Balance_position_last, Sym2.eq_iff,
      Sum.inl.injEq] at h
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · exact Subtype.ext (Prod.ext h₁ h₂)
    · have he := (mem_orientedEdges.mp e.property).2.1
      rw [h₁, (mem_orientedEdges.mp f.property).2.2] at he
      contradiction
  | succ k =>
    simp only [BalanceEdge, BalanceEnds, Sym2.eq_iff] at h
    refine Fin.cases ?_ (fun l ↦ ?_) i h
    · have hi : (0 : Fin (k+2)).succ = (0 : Fin (k+1)).castSucc.succ := rfl
      simp only [hi, Balance_position_inside]
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      all_goals exact (Balance_row_of_inside h.symm).symm
    · intro h
      have hl : l.succ.castSucc = l.castSucc.succ := Fin.castSucc_succ _
      rw [hl, Balance_position_inside] at h
      rcases h with ⟨h,_⟩ | ⟨h,_⟩
      all_goals exact (Balance_row_of_inside h.symm).symm

private theorem Balance_edge_injective : Injective (@BalanceEdge V _ R J χ k) := by
  intro p q h
  rcases p with ⟨e,i⟩ | u <;> rcases q with ⟨f,j⟩ | v
  · have hrow := Balance_same_row_of_segment_eq h
    subst f
    simp only [BalanceEdge, BalanceEnds, Sym2.eq_iff] at h
    rcases h with ⟨h,_⟩ | ⟨h₁,h₂⟩
    · have h' := Balance_position_injective e h
      exact congrArg (fun x ↦ Sum.inl (e,x))
        (Fin.ext (congrArg (fun x : Fin (k+2) ↦ x.val) h'))
    · have h₁' := congrArg Fin.val (Balance_position_injective e h₁)
      have h₂' := congrArg Fin.val (Balance_position_injective e h₂)
      simp only [Fin.val_castSucc, Fin.val_succ] at h₁' h₂'
      omega
  · simp only [BalanceEdge, BalanceEnds, Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    all_goals exact False.elim (Balance_position_ne_apex _ _ _ h)
  · simp only [BalanceEdge, BalanceEnds, Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    all_goals exact False.elim (Balance_position_ne_apex _ _ _ h.symm)
  · simp only [BalanceEdge, BalanceEnds, Sym2.eq_iff, Sum.inl.injEq, reduceCtorEq, false_and, or_false] at h
    exact congrArg Sum.inr (Subtype.ext h.1)

variable (R J χ k)

/-- Subdivide every old edge to length `k+1` and add the occupied short apices. -/
def BalanceTransform : SimpleGraph (BalanceVertex R J χ k) :=
  fromEdgeSet (Set.range (@BalanceEdge V _ R J χ k))

@[simp] theorem Balance_edgeSet_transform : (BalanceTransform R J χ k).edgeSet =
    Set.range (@BalanceEdge V _ R J χ k) := by
  rw [BalanceTransform, edgeSet_fromEdgeSet]
  ext e
  change (e ∈ Set.range BalanceEdge ∧ ¬e.IsDiag) ↔ e ∈ Set.range BalanceEdge
  refine ⟨And.left, ?_⟩
  rintro ⟨p,rfl⟩
  exact ⟨⟨p,rfl⟩, fun hd ↦ Balance_ends_ne p (Sym2.mk_isDiag_iff.mp hd)⟩

/-- Every transformed edge has a unique subdivision segment or nonroot label. -/
def BalanceEdgeEquiv : BalanceEdgeLabel R J χ k ≃ (BalanceTransform R J χ k).edgeSet := by
  refine Equiv.ofBijective (fun p ↦ ⟨BalanceEdge p, ?_⟩) ⟨?_, ?_⟩
  · rw [Balance_edgeSet_transform]
    exact ⟨p,rfl⟩
  · intro x y h
    exact Balance_edge_injective (congrArg Subtype.val h)
  · rintro ⟨e, he⟩
    rw [Balance_edgeSet_transform] at he
    obtain ⟨p,rfl⟩ := he
    exact ⟨p,rfl⟩

/-- All old roots and all the new apices are roots; all interior vertices are nonroots. -/
def BalanceRoots : Finset (BalanceVertex R J χ k) := by
  classical
  exact Finset.univ.filter (fun v ↦ match v with
    | .inl x => x ∈ R
    | .inr (.inl _) => False
    | .inr (.inr _) => True)

variable {R J χ k}

@[simp] theorem Balance_mem_roots_old (v : V) :
    (Sum.inl v : BalanceVertex R J χ k) ∈ BalanceRoots R J χ k ↔ v ∈ R := by
  classical simp [BalanceRoots]

@[simp] theorem Balance_inside_not_mem_roots (p : BalanceOldEdge J χ × Fin k) :
    (Sum.inr (.inl p) : BalanceVertex R J χ k) ∉ BalanceRoots R J χ k := by
  classical simp [BalanceRoots]

@[simp] theorem Balance_apex_mem_roots (p : BalanceApex R χ.val) :
    (Sum.inr (.inr p) : BalanceVertex R J χ k) ∈ BalanceRoots R J χ k := by
  classical simp [BalanceRoots]

variable (R J χ k)

/-- Nonroots in the transform are just old nonroots and private interiors. -/
def BalanceNonrootEquiv : Nonroot (BalanceRoots R J χ k) ≃
    Nonroot R ⊕ (BalanceOldEdge J χ × Fin k) where
  toFun := fun v ↦ match v with
    | ⟨.inl x,h⟩ => .inl ⟨x, fun hx ↦ h ((Balance_mem_roots_old _).mpr hx)⟩
    | ⟨.inr (.inl p),_⟩ => .inr p
    | ⟨.inr (.inr p),h⟩ => False.elim (h (Balance_apex_mem_roots p))
  invFun := fun v ↦ match v with
    | .inl x => ⟨.inl x.val, fun h ↦ x.property ((Balance_mem_roots_old _).mp h)⟩
    | .inr p => ⟨.inr (.inl p), Balance_inside_not_mem_roots p⟩
  left_inv := by
    rintro ⟨x | (p | a), h⟩
    · rfl
    · rfl
    · exact False.elim (h (Balance_apex_mem_roots a))
  right_inv := by rintro (x | p) <;> rfl

variable [DecidableEq V]

@[simp] theorem Balance_nonroot_count :
    nonrootCount (BalanceRoots R J χ k) = k * Nat.card J.edgeSet + nonrootCount R := by
  rw [← Balance_natCard_nonroot (BalanceRoots R J χ k), Nat.card_congr (BalanceNonrootEquiv R J χ k), Nat.card_sum,
    Nat.card_prod, Nat.card_fin, Nat.card_congr (orientedEdgeEquiv J χ), Balance_natCard_nonroot R]
  ac_rfl

@[simp] theorem Balance_edge_count :
    Nat.card (BalanceTransform R J χ k).edgeSet = (k+1) * Nat.card J.edgeSet + nonrootCount R := by
  rw [← Nat.card_congr (BalanceEdgeEquiv R J χ k), Nat.card_sum, Nat.card_prod, Nat.card_fin,
    Nat.card_congr (orientedEdgeEquiv J χ), Nat.card_eq_fintype_card (α := Nonroot R),
    mul_comm (Nat.card J.edgeSet)]

end Transform

section KeptCounts

variable {k : ℕ}

private abbrev BalanceLineEdges (P : Fin (k+2) → Prop) :=
  {i : Fin (k+1) // P i.castSucc ∧ P i.succ}

private abbrev BalanceLineInside (P : Fin (k+2) → Prop) := {i : Fin k // P i.castSucc.succ}

/-- A removed position is a cut. Map every retained edge on the left to its right
endpoint, and every retained edge on the right to its left endpoint. This gives
an injection into the retained interiors (including when `k = 0`). -/
private theorem Balance_partial_line (P : Fin (k+2) → Prop) (c : Fin (k+2)) (hc : ¬P c) :
    Nat.card (BalanceLineEdges P) ≤ Nat.card (BalanceLineInside P) := by
  classical
  have hl (i : BalanceLineEdges P) : i.val.val + 1 ≠ c.val :=
    fun h ↦ hc ((show i.val.succ = c from Fin.ext h) ▸ i.property.2)
  have hr (i : BalanceLineEdges P) : i.val.val ≠ c.val :=
    fun h ↦ hc ((show i.val.castSucc = c from Fin.ext h) ▸ i.property.1)
  let f (i : BalanceLineEdges P) : BalanceLineInside P :=
    if hi : i.val.val < c.val then
      ⟨⟨i.val.val, by have := i.val.isLt; have := c.isLt; have := hl i; omega⟩,
        by simpa only [show (⟨i.val.val, _⟩ : Fin k).castSucc = i.val from rfl] using i.property.2⟩
    else
      let j : Fin k := ⟨i.val.val - 1, by have := i.val.isLt; have := hr i; omega⟩
      ⟨j, by
        have hh : j.castSucc.succ = i.val.castSucc := by
          apply Fin.ext
          simp only [j, Fin.val_succ, Fin.val_castSucc]
          have := hr i
          omega
        rw [hh]
        exact i.property.1⟩
  apply Nat.card_le_card_of_injective f
  intro i j hij
  have hval := congrArg (fun v : BalanceLineInside P ↦ v.val.val) hij
  apply Subtype.ext
  apply Fin.ext
  by_cases hi : i.val.val < c.val <;> by_cases hj : j.val.val < c.val <;>
    simp only [f, hi, hj, dite_true, dite_false] at hval <;>
    have := hl i <;> have := hr i <;> have := hl j <;> have := hr j <;> omega

private theorem Balance_scaled_line (a b : ℕ) (P : Fin (k+2) → Prop) [Decidable (∀ i, P i)] :
    (k*b+a) * Nat.card (BalanceLineEdges P) ≤
      ((k+1)*b+a) * Nat.card (BalanceLineInside P) + (if ∀ i, P i then a else 0) := by
  by_cases h : ∀ i, P i
  · rw [if_pos h, Nat.card_congr (Equiv.subtypeUnivEquiv (fun i : Fin (k+1) ↦
      show P i.castSucc ∧ P i.succ from ⟨h _,h _⟩)),
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun i : Fin k ↦ show P i.castSucc.succ from h _)),
      Nat.card_fin, Nat.card_fin]
    exact le_of_eq (by ring)
  · obtain ⟨c,hc⟩ := not_forall.mp h
    rw [if_neg h, add_zero]
    have hk : k*b+a ≤ (k+1)*b+a := by rw [Nat.succ_mul]; omega
    exact (Nat.mul_le_mul_left _ (Balance_partial_line P c hc)).trans (Nat.mul_le_mul_right _ hk)

variable {V : Type*} [Fintype V]
variable {R : Finset V} {J : SimpleGraph V} {χ : ProperColoring J}

private abbrev BalanceOnRow (P : BalanceVertex R J χ k → Prop) (e : BalanceOldEdge J χ) :=
  P ∘ BalancePosition R J χ k e

private theorem Balance_kept_nonroot_sum (P : BalanceVertex R J χ k → Prop) :
    Nat.card (BalanceKeptNonroots (BalanceRoots R J χ k) P) =
      Nat.card (BalanceKeptNonroots R (P ∘ Sum.inl)) +
        ∑ e : BalanceOldEdge J χ, Nat.card (BalanceLineInside (BalanceOnRow P e)) := by
  let E := BalanceNonrootEquiv R J χ k
  let E₁ : BalanceKeptNonroots (BalanceRoots R J χ k) P ≃
      {u : Nonroot R ⊕ (BalanceOldEdge J χ × Fin k) // P (E.symm u).val} :=
    Equiv.subtypeEquiv E (fun _ ↦ by rw [Equiv.symm_apply_apply])
  rw [Nat.card_congr (E₁.trans Equiv.subtypeSum), Nat.card_sum]
  change _ + Nat.card {p : BalanceOldEdge J χ × Fin k // P (.inr (.inl p))} = _
  congr 1
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun e i ↦ P (.inr (.inl (e,i))))),
    Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro e _
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun i ↦ by simp [BalanceOnRow]))

private theorem Balance_kept_edge_sum (P : BalanceVertex R J χ k → Prop)
    (hP : ∀ v ∈ BalanceRoots R J χ k, P v) :
    Nat.card (BalanceKeptEdges (BalanceTransform R J χ k) P) =
      (∑ e : BalanceOldEdge J χ, Nat.card (BalanceLineEdges (BalanceOnRow P e))) +
        Nat.card (BalanceKeptNonroots R (P ∘ Sum.inl)) := by
  let E := BalanceEdgeEquiv R J χ k
  let E₁ : {p : BalanceEdgeLabel R J χ k // P (BalanceEnds p).1 ∧ P (BalanceEnds p).2} ≃
      BalanceKeptEdges (BalanceTransform R J χ k) P :=
    Equiv.subtypeEquiv E (fun p ↦ by
      change _ ↔ ∀ v ∈ BalanceEdge p, P v
      simp [BalanceEdge, Sym2.mem_iff, forall_eq_or_imp])
  rw [← Nat.card_congr E₁, Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  congr 1
  · change Nat.card {p : BalanceOldEdge J χ × Fin (k+1) //
        BalanceOnRow P p.1 p.2.castSucc ∧ BalanceOnRow P p.1 p.2.succ} = _
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun e (i : Fin (k+1)) ↦
        BalanceOnRow P e i.castSucc ∧ BalanceOnRow P e i.succ)), Nat.card_sigma]
  · exact Nat.card_congr (Equiv.subtypeEquivRight (fun v ↦
      and_iff_left (hP _ (Balance_apex_mem_roots (BalanceOwnApex (χ := χ) v)))))

private theorem Balance_full_line_le (P : BalanceVertex R J χ k → Prop) :
    Nat.card {e : BalanceOldEdge J χ // ∀ i, BalanceOnRow P e i} ≤
      Nat.card (BalanceKeptEdges J (P ∘ Sum.inl)) := by
  let E := orientedEdgeEquiv J χ
  let f (e : {e : BalanceOldEdge J χ // ∀ i, BalanceOnRow P e i}) :
      BalanceKeptEdges J (P ∘ Sum.inl) :=
    ⟨E e.val, by
      have h₀ := e.property 0
      have h₁ := e.property (Fin.last (k+1))
      change ∀ v ∈ s(e.val.val.1,e.val.val.2), P (.inl v)
      simp only [BalanceOnRow, Function.comp_apply, Balance_position_zero, Balance_position_last] at h₀ h₁
      intro v hv
      rcases Sym2.mem_iff.mp hv with hh | hh
      · rwa [hh]
      · rwa [hh]⟩
  exact Nat.card_le_card_of_injective f
    (fun _ _ h ↦ Subtype.ext (E.injective (congrArg Subtype.val h)))

private theorem Balance_sum_indicator {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (a : ℕ) : (∑ e : ι, if p e then a else 0) = a * Nat.card {e : ι // p e} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : p e <;> simp [he]

variable [DecidableEq V]

/-- The two short apices preserve balance at every subdivision length `k+1`.
The proof actually needs neither `a ≤ b` nor connectedness. -/
theorem Balance_balanced_transform (h : GraphBalanced R J) :
    GraphBalanced (BalanceRoots R J χ k) (BalanceTransform R J χ k) := by
  classical
  rw [Balance_iff_kept]
  intro P hP
  let a := nonrootCount R
  let b := Nat.card J.edgeSet
  let O := Nat.card (BalanceKeptNonroots R (P ∘ Sum.inl))
  let E := ∑ e : BalanceOldEdge J χ, Nat.card (BalanceLineEdges (BalanceOnRow P e))
  let I := ∑ e : BalanceOldEdge J χ, Nat.card (BalanceLineInside (BalanceOnRow P e))
  let T := Nat.card {e : BalanceOldEdge J χ // ∀ i, BalanceOnRow P e i}
  have hsum : (k*b+a)*E ≤ ((k+1)*b+a)*I+a*T := by
    dsimp only [E,I,T]
    rw [Finset.mul_sum, Finset.mul_sum,
      ← Balance_sum_indicator (fun e : BalanceOldEdge J χ ↦ ∀ i, BalanceOnRow P e i) a,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun e _ ↦ Balance_scaled_line a b (BalanceOnRow P e))
  have hP₀ : ∀ v ∈ R, (P ∘ Sum.inl) v := fun v hv ↦ hP _ ((Balance_mem_roots_old v).mpr hv)
  have hfull : a*T ≤ b*O :=
    (Nat.mul_le_mul_left a (Balance_full_line_le P)).trans ((Balance_iff_kept R J).mp h _ hP₀)
  rw [Balance_nonroot_count, Balance_edge_count, Balance_kept_nonroot_sum P, Balance_kept_edge_sum P hP]
  change (k*b+a)*(E+O) ≤ ((k+1)*b+a)*(O+I)
  rw [Nat.mul_add, Nat.mul_add, Nat.succ_mul]
  nlinarith only [hsum, hfull]

end KeptCounts

section Structure

variable {V : Type*} [Fintype V]
variable {R : Finset V} {J : SimpleGraph V} {χ : ProperColoring J} {k : ℕ}

/-- The segments and short edges describe every adjacency of the transform. -/
theorem Balance_adj_iff {x y : BalanceVertex R J χ k} :
    (BalanceTransform R J χ k).Adj x y ↔ ∃ p : BalanceEdgeLabel R J χ k,
      ((BalanceEnds p).1 = x ∧ (BalanceEnds p).2 = y) ∨
      ((BalanceEnds p).1 = y ∧ (BalanceEnds p).2 = x) := by
  rw [← mem_edgeSet, Balance_edgeSet_transform]
  change (∃ p, BalanceEdge p = s(x,y)) ↔ _
  simp only [BalanceEdge, Sym2.eq_iff]

/-- Each consecutive pair of positions along a replacement path is adjacent. -/
theorem Balance_adj_segment (e : BalanceOldEdge J χ) (i : Fin (k+1)) :
    (BalanceTransform R J χ k).Adj
      (BalancePosition R J χ k e i.castSucc) (BalancePosition R J χ k e i.succ) :=
  Balance_adj_iff.mpr ⟨.inl (e,i), Or.inl ⟨rfl,rfl⟩⟩

/-- Every old nonroot has its one short edge to the appropriate apex. -/
theorem Balance_adj_short (v : Nonroot R) :
    (BalanceTransform R J χ k).Adj (.inl v.val) (.inr (.inr (BalanceOwnApex (χ := χ) v))) :=
  Balance_adj_iff.mpr ⟨.inr v, Or.inl ⟨rfl,rfl⟩⟩

/-- All old roots remain roots, so the induction preserves nonempty roots. -/
theorem Balance_roots_nonempty (hR : R.Nonempty) : (BalanceRoots R J χ k).Nonempty := by
  obtain ⟨v,hv⟩ := hR
  exact ⟨.inl v, (Balance_mem_roots_old _).mpr hv⟩

/-- The transform preserves independence of the roots also at length one. -/
theorem Balance_independent_roots (hR : J.IsIndepSet (R : Set V)) :
    (BalanceTransform R J χ k).IsIndepSet (BalanceRoots R J χ k : Set (BalanceVertex R J χ k)) := by
  have hh (p : BalanceEdgeLabel R J χ k) : ¬((BalanceEnds p).1 ∈ BalanceRoots R J χ k ∧
      (BalanceEnds p).2 ∈ BalanceRoots R J χ k) := by
    rintro ⟨h₁,h₂⟩
    rcases p with ⟨e,i⟩ | v
    · change BalancePosition R J χ k e i.castSucc ∈ _ at h₁
      change BalancePosition R J χ k e i.succ ∈ _ at h₂
      have h₁' : e.val.1 ∈ R := by
        rcases Balance_position_cases (R := R) e i.castSucc with ⟨_, he⟩ | ⟨hi,_⟩ | ⟨l,_,he⟩
        · simpa only [he, Balance_mem_roots_old] using h₁
        · have := congrArg Fin.val hi
          simp only [Fin.val_castSucc, Fin.val_last] at this
          have := i.isLt
          omega
        · exact ((Balance_inside_not_mem_roots (e,l)) (he ▸ h₁)).elim
      have h₂' : e.val.2 ∈ R := by
        rcases Balance_position_cases (R := R) e i.succ with ⟨hi,_⟩ | ⟨_,he⟩ | ⟨l,_,he⟩
        · have := congrArg Fin.val hi
          simp only [Fin.val_succ, Fin.val_zero] at this
          omega
        · simpa only [he, Balance_mem_roots_old] using h₂
        · exact ((Balance_inside_not_mem_roots (e,l)) (he ▸ h₂)).elim
      have he := (mem_orientedEdges.mp e.property).1
      exact ((isIndepSet_iff (G := J)).mp hR h₁' h₂' he.ne) he
    · exact v.property ((Balance_mem_roots_old v.val).mp h₁)
  rw [isIndepSet_iff]
  intro x hx y hy _ ha
  obtain ⟨p,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ := Balance_adj_iff.mp ha
  · exact hh p ⟨h₁ ▸ hx, h₂ ▸ hy⟩
  · exact hh p ⟨h₁ ▸ hy, h₂ ▸ hx⟩

private def BalanceParity (i : ℕ) : Bool := decide (i % 2 = 1)

private theorem Balance_parity_succ (i : ℕ) : BalanceParity i ≠ BalanceParity (i+1) := by
  by_cases h : i % 2 = 1
  · have h' : (i+1) % 2 ≠ 1 := by omega
    simp [BalanceParity, h, h']
  · have h' : (i+1) % 2 = 1 := by omega
    simp [BalanceParity, h, h']

/-- Old vertices have the original colours at odd length and a common colour
at even length. Each short apex is opposite to all its neighbours. -/
def BalanceColor : BalanceVertex R J χ k → Bool
  | .inl x => χ.val x && BalanceParity (k+1)
  | .inr (.inl (_,i)) => BalanceParity (i.val+1)
  | .inr (.inr a) => !(a.val && BalanceParity (k+1))

private theorem Balance_color_position (e : BalanceOldEdge J χ) (i : Fin (k+2)) :
    BalanceColor (BalancePosition R J χ k e i) = BalanceParity i.val := by
  rcases Balance_position_cases (R := R) e i with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨l, rfl, _⟩
  · simp [BalanceColor, BalanceParity, (mem_orientedEdges.mp e.property).2.1]
  · simp [BalanceColor, (mem_orientedEdges.mp e.property).2.2]
  · simp [BalanceColor, Fin.val_succ]

/-- A specified proper colouring of the transform, for iteration. -/
def BalanceTransformColoring : ProperColoring (BalanceTransform R J χ k) := by
  refine ⟨BalanceColor, ?_⟩
  intro x y h
  have h' (p : BalanceEdgeLabel R J χ k) : BalanceColor (BalanceEnds p).1 ≠ BalanceColor (BalanceEnds p).2 := by
    rcases p with ⟨e,i⟩ | v
    · change BalanceColor (BalancePosition R J χ k e i.castSucc) ≠
          BalanceColor (BalancePosition R J χ k e i.succ)
      simpa only [Balance_color_position, Fin.val_castSucc, Fin.val_succ] using Balance_parity_succ i.val
    · change (χ.val v.val && BalanceParity (k+1)) ≠ !(χ.val v.val && BalanceParity (k+1))
      exact Ne.symm (Bool.not_ne_self _)
  obtain ⟨p,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ := Balance_adj_iff.mp h
  · simpa only [h₁,h₂] using h' p
  · simpa only [h₁,h₂] using (h' p).symm

theorem Balance_bipartite_transform : (BalanceTransform R J χ k).IsBipartite := by
  let C : (BalanceTransform R J χ k).Coloring Bool :=
    Coloring.mk BalanceTransformColoring.val (fun h ↦ BalanceTransformColoring.property h)
  simpa using C.colorable

private theorem Balance_position_reachable (e : BalanceOldEdge J χ) (i : Fin (k+2)) :
    (BalanceTransform R J χ k).Reachable (.inl e.val.1) (BalancePosition R J χ k e i) := by
  refine Fin.induction ?_ (fun j h ↦ h.trans (Balance_adj_segment e j).reachable) i
  simp

private theorem Balance_old_adj_reachable {x y : V} (h : J.Adj x y) :
    (BalanceTransform R J χ k).Reachable (.inl x) (.inl y) := by
  have h' (x y : V) (h : J.Adj x y) (hx : χ.val x = false) (hy : χ.val y = true) :
      (BalanceTransform R J χ k).Reachable (.inl x) (.inl y) := by
    let e : BalanceOldEdge J χ := ⟨(x,y), mem_orientedEdges.mpr ⟨h,hx,hy⟩⟩
    simpa only [Balance_position_last, e] using
      Balance_position_reachable (R := R) e (Fin.last (k+1))
  have hn := χ.property h
  cases hx : χ.val x <;> cases hy : χ.val y
  · exact (hn (hx.trans hy.symm)).elim
  · exact h' x y h hx hy
  · exact (h' y x h.symm hy hx).symm
  · exact (hn (hx.trans hy.symm)).elim

/-- Subdividing edges and adding only occupied apices preserve connectivity. -/
theorem Balance_connected_transform (hJ : J.Connected) : (BalanceTransform R J χ k).Connected := by
  have h₀ (x y : V) : (BalanceTransform R J χ k).Reachable (.inl x) (.inl y) := by
    obtain ⟨p⟩ := hJ.preconnected x y
    induction p with
    | nil => exact Reachable.rfl
    | cons h _ ih => exact (Balance_old_adj_reachable h).trans ih
  have h₁ (v : BalanceVertex R J χ k) : ∃ x : V, (BalanceTransform R J χ k).Reachable (.inl x) v := by
    rcases v with x | (⟨e,i⟩ | a)
    · exact ⟨x, Reachable.rfl⟩
    · exact ⟨e.val.1, by simpa using Balance_position_reachable (R := R) e i.castSucc.succ⟩
    · obtain ⟨x,hx⟩ := a.property
      have ha : BalanceOwnApex (χ := χ) x = a := Subtype.ext hx
      exact ⟨x.val, ha ▸ (Balance_adj_short x).reachable⟩
  rw [connected_iff]
  refine ⟨?_, hJ.nonempty.map Sum.inl⟩
  intro u v
  obtain ⟨x,hx⟩ := h₁ u
  obtain ⟨y,hy⟩ := h₁ v
  exact hx.symm.trans ((h₀ x y).trans hy)

end Structure

section Powers

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {R : Finset V} {J : SimpleGraph V} {χ : ProperColoring J} {k t : ℕ}

omit [Fintype V] in
@[simp] theorem Balance_occurrence_root (i : Fin t) (v : R) :
    occurrence R i v.val = Sum.inl v := dif_pos v.property

omit [Fintype V] in
@[simp] theorem Balance_occurrence_nonroot (i : Fin t) (v : Nonroot R) :
    occurrence R i v.val = Sum.inr (i,v) := dif_neg v.property

omit [Fintype V] in
private theorem Balance_occurrence_label {i j : Fin t} {v : V} (hv : v ∉ R)
    (h : occurrence R i v = occurrence R j v) : i = j := by
  let w : Nonroot R := ⟨v, hv⟩
  change occurrence R i w.val = occurrence R j w.val at h
  rw [Balance_occurrence_nonroot, Balance_occurrence_nonroot] at h
  exact congrArg Prod.fst (Sum.inr.inj h)

/-- The source colouring induces the old-side labels on its disjoint power. -/
def BalancePowerColoring : ProperColoring (Erdos571Rooted.rootedPower R J t) :=
  ⟨χ.val ∘ occurrenceVertex, by
    rintro _ _ ⟨i,x,y,h,rfl,rfl⟩
    simpa only [Function.comp_apply, occurrenceVertex_occurrence] using χ.property h⟩

/-- In a disjoint power with independent roots, each edge has a unique
constituent index and an old-edge label. -/
def BalancePowerEdgeEquiv (hR : J.IsIndepSet (R : Set V)) :
    (Fin t × BalanceOldEdge J χ) ≃
      BalanceOldEdge (Erdos571Rooted.rootedPower R J t) (BalancePowerColoring (χ := χ)) := by
  let f (p : Fin t × BalanceOldEdge J χ) :
      BalanceOldEdge (Erdos571Rooted.rootedPower R J t) (BalancePowerColoring (χ := χ)) :=
    ⟨(occurrence R p.1 p.2.val.1, occurrence R p.1 p.2.val.2), by
      have h := mem_orientedEdges.mp p.2.property
      exact mem_orientedEdges.mpr ⟨⟨p.1,_,_,h.1,rfl,rfl⟩,
        by simpa only [BalancePowerColoring, Function.comp_apply, occurrenceVertex_occurrence] using h.2.1,
        by simpa only [BalancePowerColoring, Function.comp_apply, occurrenceVertex_occurrence] using h.2.2⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨i,e⟩ ⟨j,e'⟩ h
    have h₀ := congrArg (fun p ↦ p.val.1) h
    have h₁ := congrArg (fun p ↦ p.val.2) h
    have h₀' := congrArg occurrenceVertex h₀
    have h₁' := congrArg occurrenceVertex h₁
    simp only [f, occurrenceVertex_occurrence] at h₀' h₁'
    have he : e = e' := Subtype.ext (Prod.ext h₀' h₁')
    subst e'
    have hadj := (mem_orientedEdges.mp e.property).1
    have hij : i = j := by
      by_cases hroot : e.val.1 ∈ R
      · have hnr : e.val.2 ∉ R := fun hr₂ ↦ ((isIndepSet_iff (G := J)).mp hR hroot hr₂ hadj.ne) hadj
        exact Balance_occurrence_label hnr h₁
      · exact Balance_occurrence_label hroot h₀
    simp [hij]
  · rintro ⟨⟨u,v⟩,he⟩
    obtain ⟨⟨i,x,y,hxy,rfl,rfl⟩,hu,hv⟩ := mem_orientedEdges.mp he
    let e : BalanceOldEdge J χ := ⟨(x,y), mem_orientedEdges.mpr ⟨hxy,
      by simpa only [BalancePowerColoring, Function.comp_apply, occurrenceVertex_occurrence] using hu,
      by simpa only [BalancePowerColoring, Function.comp_apply, occurrenceVertex_occurrence] using hv⟩⟩
    exact ⟨(i,e), Subtype.ext rfl⟩

@[simp] theorem Balance_powerEdge_first (hR : J.IsIndepSet (R : Set V)) (i : Fin t) (e : BalanceOldEdge J χ) :
    (BalancePowerEdgeEquiv hR (χ := χ) (i,e)).val.1 = occurrence R i e.val.1 := rfl

@[simp] theorem Balance_powerEdge_second (hR : J.IsIndepSet (R : Set V)) (i : Fin t) (e : BalanceOldEdge J χ) :
    (BalancePowerEdgeEquiv hR (χ := χ) (i,e)).val.2 = occurrence R i e.val.2 := rfl

omit [Fintype V] in
/-- Connectedness of a positive power of a connected graph uses a shared old root. -/
theorem Balance_power_connected (hR : R.Nonempty) (hJ : J.Connected) (ht : 0 < t) :
    (Erdos571Rooted.rootedPower R J t).Connected := by
  obtain ⟨r,hr⟩ := hR
  let root : Occurrence R t := .inl ⟨r,hr⟩
  have h (v : Occurrence R t) : (Erdos571Rooted.rootedPower R J t).Reachable root v := by
    have he (i : Fin t) (x : V) : (Erdos571Rooted.rootedPower R J t).Reachable root (occurrence R i x) := by
      have hh := (hJ.preconnected r x).map (powerCopy R J i).val.toHom
      change (Erdos571Rooted.rootedPower R J t).Reachable (occurrence R i r) (occurrence R i x) at hh
      simpa only [root, occurrence, dif_pos hr] using hh
    rcases v with v | ⟨i,v⟩
    · simpa only [Balance_occurrence_root] using he ⟨0,ht⟩ v.val
    · simpa only [Balance_occurrence_nonroot] using he i v.val
  rw [connected_iff]
  exact ⟨fun x y ↦ (h x).symm.trans (h y), ⟨root⟩⟩

/-- A smaller disjoint power embeds in a larger one. -/
def BalancePowerCopyOfLE {s t : ℕ} (hst : s ≤ t) :
    (Erdos571Rooted.rootedPower R J s).Copy (Erdos571Rooted.rootedPower R J t) := by
  let f : Occurrence R s ↪ Occurrence R t :=
    (Function.Embedding.refl _).sumMap ((Fin.castLEEmb hst).prodMap (Function.Embedding.refl _))
  have hf (i : Fin s) (x : V) : f (occurrence R i x) = occurrence R (Fin.castLEEmb hst i) x := by
    by_cases hx : x ∈ R <;> simp [f, occurrence, hx]
  refine ⟨⟨f,?_⟩,f.injective⟩
  rintro _ _ ⟨i,x,y,h,rfl,rfl⟩
  exact ⟨Fin.castLEEmb hst i,x,y,h,(hf i x).symm,(hf i y).symm⟩

/-- With no excluded vertices, the short apices see all originals on their
respective sides. On a graph with an edge both apices are present. -/
abbrev BalanceEnlarged (J : SimpleGraph V) (χ : ProperColoring J) (k : ℕ) :=
  BalanceTransform ∅ J χ k

/-- Reorder the labels of the transformed power into old occurrences, private
interior slots and common new apices. -/
private def BalancePowerLayout : Occurrence (BalanceRoots R J χ k) t ≃
    Occurrence R t ⊕ (((Fin t × BalanceOldEdge J χ) × Fin k) ⊕ BalanceApex R χ.val) where
  toFun := fun v ↦ match v with
    | .inl ⟨.inl x,h⟩ => .inl (.inl ⟨x, (Balance_mem_roots_old _).mp h⟩)
    | .inl ⟨.inr (.inl p),h⟩ => False.elim (Balance_inside_not_mem_roots p h)
    | .inl ⟨.inr (.inr a),_⟩ => .inr (.inr a)
    | .inr (i,⟨.inl x,h⟩) => .inl (.inr (i,⟨x, fun hx ↦ h ((Balance_mem_roots_old _).mpr hx)⟩))
    | .inr (i,⟨.inr (.inl (e,j)),_⟩) => .inr (.inl ((i,e),j))
    | .inr (_,⟨.inr (.inr a),h⟩) => False.elim (h (Balance_apex_mem_roots a))
  invFun := fun v ↦ match v with
    | .inl (.inl x) => .inl ⟨.inl x.val, (Balance_mem_roots_old _).mpr x.property⟩
    | .inl (.inr (i,x)) => .inr (i,⟨.inl x.val, fun h ↦ x.property ((Balance_mem_roots_old _).mp h)⟩)
    | .inr (.inl ((i,e),j)) => .inr (i,⟨.inr (.inl (e,j)), Balance_inside_not_mem_roots _⟩)
    | .inr (.inr a) => .inl ⟨.inr (.inr a), Balance_apex_mem_roots a⟩
  left_inv := by
    rintro (⟨x | (p | a),h⟩ | ⟨i,⟨x | (⟨e,j⟩ | a),h⟩⟩)
    · rfl
    · exact False.elim (Balance_inside_not_mem_roots p h)
    · rfl
    · rfl
    · rfl
    · exact False.elim (h (Balance_apex_mem_roots a))
  right_inv := by rintro ((x | ⟨i,x⟩) | (⟨⟨i,e⟩,j⟩ | a)) <;> rfl

private def BalanceApexToFull (ht : 0 < t) : BalanceApex R χ.val ↪
    BalanceApex (∅ : Finset (Occurrence R t)) (BalancePowerColoring (χ := χ)).val where
  toFun a := ⟨a.val, by
    obtain ⟨v,hv⟩ := a.property
    refine ⟨⟨occurrence R ⟨0, ht⟩ v.val, by simp⟩,?_⟩
    simpa only [BalancePowerColoring, Function.comp_apply, occurrenceVertex_occurrence] using hv⟩
  inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun a : BalanceApex (∅ : Finset (Occurrence R t))
    (BalancePowerColoring (χ := χ)).val ↦ a.val) h)

private def BalancePowerEmbedding (hR : J.IsIndepSet (R : Set V)) (ht : 0 < t) :
    Occurrence (BalanceRoots R J χ k) t ↪
      BalanceVertex ∅ (Erdos571Rooted.rootedPower R J t) (BalancePowerColoring (χ := χ)) k :=
  BalancePowerLayout.toEmbedding.trans ((Function.Embedding.refl _).sumMap
    (((BalancePowerEdgeEquiv hR).toEmbedding.prodMap (Function.Embedding.refl _)).sumMap (BalanceApexToFull ht)))

private theorem Balance_powerEmbedding_old (hR : J.IsIndepSet (R : Set V)) (ht : 0 < t)
    (i : Fin t) (x : V) :
    BalancePowerEmbedding (χ := χ) hR ht (occurrence (BalanceRoots R J χ k) i (.inl x)) =
      .inl (occurrence R i x) := by
  by_cases hx : x ∈ R
  · let v : R := ⟨x,hx⟩
    let w : BalanceRoots R J χ k := ⟨.inl x,(Balance_mem_roots_old _).mpr hx⟩
    change BalancePowerEmbedding (χ := χ) hR ht (occurrence _ i w.val) = .inl (occurrence _ i v.val)
    rw [Balance_occurrence_root, Balance_occurrence_root]
    rfl
  · let v : Nonroot R := ⟨x,hx⟩
    let w : Nonroot (BalanceRoots R J χ k) := ⟨.inl x, fun h ↦ hx ((Balance_mem_roots_old _).mp h)⟩
    change BalancePowerEmbedding (χ := χ) hR ht (occurrence _ i w.val) = .inl (occurrence _ i v.val)
    rw [Balance_occurrence_nonroot, Balance_occurrence_nonroot]
    rfl

private theorem Balance_powerEmbedding_pos (hR : J.IsIndepSet (R : Set V)) (ht : 0 < t)
    (i : Fin t) (e : BalanceOldEdge J χ) (j : Fin (k+2)) :
    BalancePowerEmbedding hR ht (occurrence (BalanceRoots R J χ k) i (BalancePosition R J χ k e j)) =
      BalancePosition ∅ _ (BalancePowerColoring (χ := χ)) k (BalancePowerEdgeEquiv hR (i,e)) j := by
  rcases Balance_position_cases (R := R) e j with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨l,rfl,_⟩
  · simpa only [Balance_position_zero, Balance_powerEdge_first] using
      Balance_powerEmbedding_old (χ := χ) (k := k) hR ht i e.val.1
  · simpa only [Balance_position_last, Balance_powerEdge_second] using
      Balance_powerEmbedding_old (χ := χ) (k := k) hR ht i e.val.2
  · simp only [Balance_position_inside]
    let w : Nonroot (BalanceRoots R J χ k) := ⟨.inr (.inl (e,l)), Balance_inside_not_mem_roots _⟩
    change BalancePowerEmbedding hR ht (occurrence _ i w.val) = _
    rw [Balance_occurrence_nonroot]
    rfl

private theorem Balance_powerEmbedding_apex (hR : J.IsIndepSet (R : Set V)) (ht : 0 < t)
    (i : Fin t) (a : BalanceApex R χ.val) :
    BalancePowerEmbedding (χ := χ) hR ht (occurrence (BalanceRoots R J χ k) i (.inr (.inr a))) =
      .inr (.inr (BalanceApexToFull ht a)) := by
  let w : BalanceRoots R J χ k := ⟨.inr (.inr a), Balance_apex_mem_roots _⟩
  change BalancePowerEmbedding hR ht (occurrence _ i w.val) = _
  rw [Balance_occurrence_root]
  rfl

/-- The actual forbidden power is a subgraph of the subdivision of the source
power with full side stars. The old roots need not be adjacent to the apices in
the actual power, so one should not assert graph equality. -/
def BalancePowerCopyEnlarged (hR : J.IsIndepSet (R : Set V)) (ht : 0 < t) :
    (Erdos571Rooted.rootedPower (BalanceRoots R J χ k) (BalanceTransform R J χ k) t).Copy
      (BalanceEnlarged (Erdos571Rooted.rootedPower R J t) (BalancePowerColoring (χ := χ)) k) := by
  let f := BalancePowerEmbedding (χ := χ) (k := k) hR ht
  refine ⟨⟨f,?_⟩,f.injective⟩
  rintro _ _ ⟨i,u,v,h,rfl,rfl⟩
  have hp (p : BalanceEdgeLabel R J χ k) :
      (BalanceEnlarged (Erdos571Rooted.rootedPower R J t) (BalancePowerColoring (χ := χ)) k).Adj
        (f (occurrence (BalanceRoots R J χ k) i (BalanceEnds p).1))
        (f (occurrence (BalanceRoots R J χ k) i (BalanceEnds p).2)) := by
    rcases p with ⟨e,j⟩ | x
    · simpa only [f, BalanceEnds, Balance_powerEmbedding_pos] using
        Balance_adj_segment (R := ∅) (BalancePowerEdgeEquiv hR (i,e)) j
    · let x' : Nonroot (∅ : Finset (Occurrence R t)) := ⟨occurrence R i x.val, by simp⟩
      have ha : BalanceApexToFull (χ := χ) ht (BalanceOwnApex (χ := χ) x) =
          BalanceOwnApex (χ := BalancePowerColoring (χ := χ)) x' := by
        apply Subtype.ext
        change χ.val x.val = χ.val (occurrenceVertex (occurrence R i x.val))
        rw [occurrenceVertex_occurrence]
      simpa only [f, BalanceEnds, Balance_powerEmbedding_old, Balance_powerEmbedding_apex, ha] using
        Balance_adj_short (χ := BalancePowerColoring (χ := χ)) (k := k) x'
  obtain ⟨p,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ := Balance_adj_iff.mp h
  · simpa only [h₁,h₂] using hp p
  · simpa only [h₁,h₂] using (hp p).symm

end Powers

section Arithmetic

/-- Exact increment transformation with `L = k + 1`. -/
theorem Balance_increment_transform (a b k : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    (1 : ℚ) - ((k*b+a : ℕ) : ℚ) / (((k+1)*b+a : ℕ) : ℚ) =
      1 / ((k : ℚ) + 2 - (1 - (a : ℚ) / b)) := by
  have hb : 0 < (b : ℚ) := by exact_mod_cast ha.trans_le hab
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have hden : 0 < ((k : ℚ)+1)*b+a := by positivity
  push_cast
  have h : (k : ℚ) + 2 - (1 - (a : ℚ)/b) = (((k : ℚ)+1)*b+a) / b := by
    field_simp; ring
  rw [h, one_div_div]
  field_simp; ring

/-- The increment of a balanced witness with `0 < a ≤ b` is in `[0,1)`. -/
theorem Balance_increment_range (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ (1 : ℚ) - (a : ℚ)/b ∧ (1 : ℚ) - (a : ℚ)/b < 1 := by
  have hb : 0 < (b : ℚ) := by exact_mod_cast ha.trans_le hab
  have hle : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hpos : 0 < (a : ℚ) := by exact_mod_cast ha
  exact ⟨sub_nonneg.mpr ((div_le_one hb).mpr hle), by linarith [div_pos hpos hb]⟩

/-- Invert the increment transformation with strictly smaller denominator.
Using `(q-1)/p` handles exact divisibility without an exceptional case. -/
theorem Balance_denominator_step {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    ∃ k p' : ℕ, p' < p ∧ (p : ℚ)/q = 1 / ((k : ℚ) + 2 - (p' : ℚ)/p) := by
  let L := (q-1)/p
  let D := (q-1)%p + 1
  let k := L-1
  have hL : 0 < L := Nat.div_pos (by omega) hp
  have hk : k+1 = L := by dsimp [k]; omega
  have hD : 0 < D := Nat.succ_pos _
  have hDp : D ≤ p := Nat.succ_le_of_lt (Nat.mod_lt _ hp)
  have hq : (k+1)*p+D = q := by
    have h := Nat.div_add_mod (q-1) p
    change p*L + (q-1)%p = q-1 at h
    rw [hk, mul_comm L]
    dsimp only [D]
    omega
  refine ⟨k,p-D,by omega,?_⟩
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hp
  have heq : (k : ℚ)+2 - ((p-D : ℕ) : ℚ)/p = (q : ℚ)/p := calc
    _ = (((k : ℚ)+1)*p+D)/p := by
      rw [Nat.cast_sub hDp]
      field_simp; ring
    _ = _ := by congr 1; exact_mod_cast hq
  rw [heq, one_div_div]

/-- A property propagated by the short-apex recurrence and holding at `0`
holds for every rational increment in `[0,1)`. -/
theorem Balance_rational_closure (Q : ℚ → Prop) (hz : Q 0)
    (hstep : ∀ (x : ℚ) (k : ℕ), 0 ≤ x → x < 1 → Q x → Q (1 / ((k : ℚ)+2-x))) :
    ∀ x : ℚ, 0 ≤ x → x < 1 → Q x := by
  have hn (q : ℕ) : ∀ p < q, Q ((p : ℚ)/q) := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro p hpq
      by_cases hp : p = 0
      · simpa [hp] using hz
      have hp₀ : 0 < p := Nat.pos_of_ne_zero hp
      obtain ⟨k,p',hp',heq⟩ := Balance_denominator_step hp₀ hpq
      rw [heq]
      have hpq' : (p' : ℚ) < p := by exact_mod_cast hp'
      have hp₁ : 0 < (p : ℚ) := by exact_mod_cast hp₀
      exact hstep _ k (by positivity) ((div_lt_one hp₁).mpr hpq') (ih p hpq p' hp')
  intro x hx hx₁
  let p := x.num.toNat
  let q := x.den
  have hq : 0 < (q : ℚ) := by exact_mod_cast x.den_pos
  have hp : (p : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  have heq : (p : ℚ)/q = x := calc
    _ = ((p : ℤ) : ℚ)/q := by push_cast; rfl
    _ = x := by rw [hp]; exact Rat.num_div_den x
  have hlt : (p : ℚ) < q := (div_lt_one hq).mp (heq ▸ hx₁ : (p : ℚ)/q < 1)
  exact heq ▸ hn q p (by exact_mod_cast hlt)

end Arithmetic

section Integration

open Filter

/-- The extremal upper bound at a fixed rational increment (constant allowed to depend on the graph). -/
def BalanceUpper {V : Type*} (F : SimpleGraph V) (x : ℚ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (extremalNumber n F : ℝ) ≤ C * (n : ℝ) ^ ((1+x : ℚ) : ℝ)

/-- The upper-transfer input; it concerns the enlarged graph, not a particular
rooted-power presentation. It is an explicit premise of the closure theorem below. -/
def BalanceSharpTransfer : Prop :=
  ∀ {V : Type} [Fintype V] (F : SimpleGraph V) (χ : ProperColoring F) (k : ℕ) (x : ℚ),
    F.Connected → 0 < Nat.card F.edgeSet → 0 ≤ x → x < 1 → BalanceUpper F x →
      BalanceUpper (BalanceEnlarged F χ k) (1 / ((k : ℚ)+2-x))

/-- Invariant of the induction on the denominator. The upper bound need not
have a constant independent of the finite power parameter. -/
def BalanceWitness (x : ℚ) : Prop :=
  ∃ (V : Type) (fV : Fintype V) (dV : DecidableEq V),
    letI := fV
    letI := dV
    ∃ (R : Finset V) (J : SimpleGraph V) (_χ : ProperColoring J),
      J.Connected ∧ R.Nonempty ∧ J.IsIndepSet (R : Set V) ∧ GraphBalanced R J ∧
      0 < nonrootCount R ∧ nonrootCount R ≤ Nat.card J.edgeSet ∧
      x = 1 - (nonrootCount R : ℚ) / Nat.card J.edgeSet ∧
      ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t ≥ t₀, BalanceUpper (Erdos571Rooted.rootedPower R J t) x

private def BalanceSeedGraph : SimpleGraph Bool := ⊤

private def BalanceSeedRoots : Finset Bool := {false}

private def BalanceSeedColoring : ProperColoring BalanceSeedGraph :=
  ⟨id, fun {_ _} h ↦ h⟩

private theorem Balance_seed_nonroot_count : nonrootCount BalanceSeedRoots = 1 := by decide

private theorem Balance_seed_edge_count : Nat.card BalanceSeedGraph.edgeSet = 1 := by
  rw [← card_orientedEdges BalanceSeedGraph BalanceSeedColoring]
  have h : orientedEdges BalanceSeedGraph BalanceSeedColoring.val = {(false,true)} := by
    ext ⟨a,b⟩
    cases a <;> cases b <;> simp [BalanceSeedGraph, BalanceSeedColoring]
  rw [h, Finset.card_singleton]

private theorem Balance_seed_balanced : GraphBalanced BalanceSeedRoots BalanceSeedGraph := by
  intro S hS
  have hf : false ∉ S := fun hf ↦ Finset.disjoint_left.mp hS hf (by simp [BalanceSeedRoots])
  rw [Balance_seed_nonroot_count, Balance_seed_edge_count, one_mul, one_mul]
  by_cases ht : true ∈ S
  · have h : S = {true} := by ext x; cases x <;> simp [hf,ht]
    have hi : Nonempty {e : BalanceSeedGraph.edgeSet // ∃ v ∈ S, v ∈ e.val} :=
      ⟨⟨⟨s(false,true), by simp [BalanceSeedGraph]⟩, ⟨true,ht,by simp⟩⟩⟩
    have hc : 0 < Nat.card {e : BalanceSeedGraph.edgeSet // ∃ v ∈ S, v ∈ e.val} := Nat.card_pos
    rw [h, Finset.card_singleton]
    rwa [h] at hc
  · have h : S = ∅ := by ext x; cases x <;> simp [hf,ht]
    simp [h]

private theorem Balance_seed_root_is_false (v : BalanceSeedRoots) : v.val = false := by
  simpa [BalanceSeedRoots] using v.property

private theorem Balance_seed_nonroot_is_true (v : Nonroot BalanceSeedRoots) : v.val = true := by
  cases hv : v.val
  · exact (v.property (by simp [hv, BalanceSeedRoots])).elim
  · rfl

private def BalanceSeedCopy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {t : ℕ} (ht : t ≤ G.degree v) :
    (Erdos571Rooted.rootedPower BalanceSeedRoots BalanceSeedGraph t).Copy G := by
  have hn : Fintype.card (Fin t) ≤ Fintype.card (G.neighborFinset v) := by
    rw [Fintype.card_fin, Fintype.card_coe, G.card_neighborFinset_eq_degree]
    exact ht
  let emb : Fin t ↪ G.neighborFinset v := (Function.Embedding.nonempty_of_card_le hn).some
  have he (i : Fin t) : G.Adj v (emb i).val := (G.mem_neighborFinset v _).mp (emb i).property
  let f : Occurrence BalanceSeedRoots t → V := fun x ↦ match x with
    | .inl _ => v
    | .inr (i,_) => (emb i).val
  refine ⟨⟨f,?_⟩,?_⟩
  · rintro _ _ ⟨i,a,b,hab,rfl,rfl⟩
    have hfalse : occurrence BalanceSeedRoots i false = Sum.inl ⟨false, by simp [BalanceSeedRoots]⟩ :=
      Balance_occurrence_root i (⟨false, by simp [BalanceSeedRoots]⟩ : BalanceSeedRoots)
    have htrue : occurrence BalanceSeedRoots i true = Sum.inr (i,⟨true, by simp [BalanceSeedRoots]⟩) :=
      Balance_occurrence_nonroot i (⟨true, by simp [BalanceSeedRoots]⟩ : Nonroot BalanceSeedRoots)
    cases a <;> cases b
    · exact (hab.ne rfl).elim
    · simpa only [hfalse,htrue,f] using he i
    · simpa only [hfalse,htrue,f] using (he i).symm
    · exact (hab.ne rfl).elim
  · rintro (x | ⟨i,x⟩) (y | ⟨j,y⟩) h
    · rw [show x = y from Subtype.ext ((Balance_seed_root_is_false x).trans (Balance_seed_root_is_false y).symm)]
    · exact ((he j).ne h).elim
    · exact ((he i).ne h.symm).elim
    · have hij : i = j := emb.injective (Subtype.ext h)
      have hxy : x = y := Subtype.ext ((Balance_seed_nonroot_is_true x).trans (Balance_seed_nonroot_is_true y).symm)
      rw [hij,hxy]

private theorem Balance_seed_upper (t : ℕ) :
    BalanceUpper (Erdos571Rooted.rootedPower BalanceSeedRoots BalanceSeedGraph t) 0 := by
  classical
  refine ⟨(t : ℝ)+1, by positivity, fun n ↦ ?_⟩
  have h : extremalNumber n (Erdos571Rooted.rootedPower BalanceSeedRoots BalanceSeedGraph t) ≤ n*t := by
    rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hfree
    have hdeg (v : Fin n) : G.degree v ≤ t := by
      by_contra! hh
      exact hfree ⟨BalanceSeedCopy G v hh.le⟩
    have hsum : ∑ v : Fin n, G.degree v ≤ n*t := calc
      _ ≤ ∑ _ : Fin n, t := Finset.sum_le_sum (fun v _ ↦ hdeg v)
      _ = _ := by simp
    rw [G.sum_degrees_eq_twice_card_edges] at hsum
    simpa only [Fintype.card_fin] using (show G.edgeFinset.card ≤ n*t by omega)
  push_cast
  rw [add_zero, Real.rpow_one]
  have h' : (extremalNumber n (Erdos571Rooted.rootedPower BalanceSeedRoots BalanceSeedGraph t) : ℝ) ≤
      (n : ℝ)*t := by exact_mod_cast h
  nlinarith

/-- The increment-zero seed is one edge with one endpoint rooted. Its powers
are stars, so the upper bound is linear. -/
theorem Balance_witness_zero : BalanceWitness 0 := by
  refine ⟨Bool, inferInstance, inferInstance, BalanceSeedRoots, BalanceSeedGraph, BalanceSeedColoring,
    ?_, ?_, ?_, Balance_seed_balanced, ?_, ?_, ?_, 1, by decide, fun t _ ↦ Balance_seed_upper t⟩
  · rw [connected_iff]
    refine ⟨?_, ⟨false⟩⟩
    intro a b
    by_cases h : a = b
    · subst b
      exact Reachable.rfl
    · exact (show BalanceSeedGraph.Adj a b by simpa [BalanceSeedGraph] using h).reachable
  · exact ⟨false, by simp [BalanceSeedRoots]⟩
  · intro a ha b hb hne _
    exact hne ((Balance_seed_root_is_false ⟨a,ha⟩).trans (Balance_seed_root_is_false ⟨b,hb⟩).symm)
  · rw [Balance_seed_nonroot_count]
    decide
  · rw [Balance_seed_nonroot_count, Balance_seed_edge_count]
  · rw [Balance_seed_nonroot_count, Balance_seed_edge_count]
    norm_num

/-- The upper-transfer input propagates the whole rooted witness invariant. -/
theorem Balance_witness_step (hupper : BalanceSharpTransfer) (x : ℚ) (k : ℕ)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hw : BalanceWitness x) :
    BalanceWitness (1 / ((k : ℚ)+2-x)) := by
  obtain ⟨V,fV,dV,R,J,χ,hJ,hR,hInd,hBal,ha,hab,hx,t₀,ht₀,hbound⟩ := hw
  let _ := fV
  let _ := dV
  let K := BalanceTransform R J χ k
  let R' := BalanceRoots R J χ k
  have hb : 0 < Nat.card J.edgeSet := ha.trans_le hab
  refine ⟨BalanceVertex R J χ k, inferInstance, inferInstance, R', K, BalanceTransformColoring,
    Balance_connected_transform hJ, Balance_roots_nonempty hR,
    Balance_independent_roots hInd, Balance_balanced_transform hBal, ?_, ?_, ?_, t₀, ht₀, ?_⟩
  · dsimp only [R']
    rw [Balance_nonroot_count]
    omega
  · dsimp only [R',K]
    rw [Balance_nonroot_count, Balance_edge_count, Nat.succ_mul]
    omega
  · dsimp only [R',K]
    rw [Balance_nonroot_count, Balance_edge_count]
    conv_lhs => rw [hx]
    exact (Balance_increment_transform _ _ _ ha hab).symm
  · intro t ht
    have ht' := ht₀.trans_le ht
    let F := Erdos571Rooted.rootedPower R J t
    let χ' := BalancePowerColoring (R := R) (χ := χ) (t := t)
    have hbF : 0 < Nat.card F.edgeSet := by
      change 0 < Nat.card (Erdos571Rooted.rootedPower R J t).edgeSet
      rw [← Nat.card_congr (orientedEdgeEquiv F χ'), ← Nat.card_congr (BalancePowerEdgeEquiv hInd),
        Nat.card_prod, Nat.card_fin, Nat.card_congr (orientedEdgeEquiv J χ)]
      exact Nat.mul_pos ht' hb
    obtain ⟨C,hC,h⟩ := hupper F χ' k x (Balance_power_connected hR hJ ht') hbF hx₀ hx₁ (hbound t ht)
    refine ⟨C,hC,fun n ↦ ?_⟩
    have hmono : extremalNumber n (Erdos571Rooted.rootedPower R' K t) ≤
        extremalNumber n (BalanceEnlarged F χ' k) :=
      IsContained.extremalNumber_le ⟨BalancePowerCopyEnlarged (χ := χ) (k := k) hInd ht'⟩
    exact (Nat.cast_le.mpr hmono).trans (h n)

/-- Pair a witness's upper bound with the general algebraic lower bound. -/
theorem Balance_witness_isTheta {x : ℚ} (hw : BalanceWitness x) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ ((1+x : ℚ) : ℝ)) := by
  obtain ⟨V,fV,dV,R,J,χ,_,_,_,hBal,ha,hab,hx,t₀,_,hbound⟩ := hw
  let _ := fV
  let _ := dV
  have hJ : J.IsBipartite := by
    simpa using (Coloring.mk χ.val (fun h ↦ χ.property h)).colorable
  obtain ⟨s,_,_,c,hc,N,hlo⟩ := balanced_bipartite_rooted_power_lower R J hJ hBal ha (ha.trans_le hab)
  let t := max s t₀
  let F := Erdos571Rooted.rootedPower R J t
  have hbi : F.IsBipartite := rootedPower_bipartite R J t hJ
  obtain ⟨C,_,hup⟩ := hbound t (le_max_right _ _)
  have hexp : (2 : ℝ) - (nonrootCount R : ℝ)/(Nat.card J.edgeSet : ℝ) = ((1+x : ℚ) : ℝ) := by
    rw [hx]
    push_cast
    ring
  have hlo' (n : ℕ) (hn : N ≤ n) : c * (n : ℝ)^((1+x : ℚ) : ℝ) ≤ (extremalNumber n F : ℝ) := by
    have hmono := IsContained.extremalNumber_le (n := n)
      ⟨BalancePowerCopyOfLE (R := R) (J := J) (le_max_left s t₀)⟩
    rw [← hexp]
    exact (hlo n hn).trans (by exact_mod_cast hmono)
  have hTheta : Asymptotics.IsTheta atTop (fun n : ℕ ↦ (extremalNumber n F : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ ((1+x : ℚ) : ℝ)) := by
    apply Asymptotics.IsBigO.antisymm
    · refine Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun n ↦ ?_⟩
      simpa only [Real.norm_natCast,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hup n
    · refine Asymptotics.isBigO_iff.mpr ⟨c⁻¹, ?_⟩
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using hlo' n hn)
  obtain ⟨G,_,hBG,hG⟩ := exists_fin_relabel F
  exact ⟨_, G, hBG.mp hbi, by simpa only [hG] using hTheta⟩

/-- Conditional integration in the exact form of the rational Turán exponent
statement. Only the explicit upper-transfer premise is left to supply. -/
theorem Balance_erdos_571_of_upper_transfer (hupper : BalanceSharpTransfer) :
    ∀ α : ℚ, 1 ≤ α → α < 2 → ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ (α : ℝ)) := by
  intro α h₁ h₂
  let x := α-1
  have hx₀ : 0 ≤ x := by dsimp [x]; linarith
  have hx₁ : x < 1 := by dsimp [x]; linarith
  have hx : 1+x = α := by dsimp [x]; ring
  obtain ⟨q,G,hG,hth⟩ := Balance_witness_isTheta
    (Balance_rational_closure BalanceWitness Balance_witness_zero (Balance_witness_step hupper) x hx₀ hx₁)
  exact ⟨q,G,hG,by simpa only [hx] using hth⟩

end Integration

end

end Apex
