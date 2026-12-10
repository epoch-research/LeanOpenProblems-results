import FormalConjecturesUtil

/-!
# Heavy endpoint fibers and forbidden-vertex avoidance

Internally disjoint paths in each endpoint fiber lose at most one member per
forbidden vertex.  Distinct endpoints make the fibers disjoint, so their
surviving cardinalities can be summed without any multiplicity loss.
-/

open Finset Function SimpleGraph

namespace Erdos571.HeavyPathFamily30

variable {V τ : Type*} [DecidableEq V] [DecidableEq τ] {j : ℕ}

/-- All vertices of a finite-vector path. -/
def support (p : Fin (j + 1) → V) : Finset V := univ.image p

/-- Vertices occurring at an internal coordinate of a finite-vector path. -/
def interior (p : Fin (j + 1) → V) : Finset V :=
  (univ.filter fun i : Fin (j + 1) => 0 < i.val ∧ i.val < j).image p

@[simp] theorem mem_support {p : Fin (j + 1) → V} {v : V} :
    v ∈ support p ↔ ∃ i, p i = v := by simp [support]


/-- Full-support avoidance is the pointwise vertex predicate used by prefix adapters. -/
@[simp] theorem disjoint_support_iff {p : Fin (j + 1) → V} {Z : Finset V} :
    Disjoint (support p) Z ↔ ∀ i, p i ∉ Z := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i
    exact h (mem_support.mpr ⟨i, rfl⟩)
  · intro h v hv hz
    obtain ⟨i, rfl⟩ := mem_support.mp hv
    exact h i hz

@[simp] theorem mem_interior {p : Fin (j + 1) → V} {v : V} :
    v ∈ interior p ↔ ∃ i, 0 < i.val ∧ i.val < j ∧ p i = v := by
  simp only [interior, mem_image, mem_filter, mem_univ, true_and]
  tauto

/-- An occurrence other than either endpoint is necessarily internal. -/
theorem mem_interior_of_mem_support {p : Fin (j + 1) → V} {v : V}
    (hv : v ∈ support p) (hfirst : v ≠ p 0) (hlast : v ≠ p (Fin.last j)) :
    v ∈ interior p := by
  obtain ⟨i, hi⟩ := mem_support.mp hv
  apply mem_interior.mpr
  refine ⟨i, ?_, ?_, hi⟩
  · by_contra! hz
    have hiz : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact hfirst (hi.symm.trans (congrArg p hiz))
  · by_contra! ht
    have hil : i = Fin.last j := Fin.ext (by simp only [Fin.val_last]; omega)
    exact hlast (hi.symm.trans (congrArg p hil))

/-- A finite forbidden set hits at most its cardinality many objects when every
forbidden point belongs to at most one support. -/
theorem card_filter_avoiding_ge
    (P : Finset τ) (s : τ → Finset V) (Z : Finset V)
    (hdeg : ∀ z ∈ Z, (P.filter fun p => z ∈ s p).card ≤ 1) :
    P.card - Z.card ≤ (P.filter fun p => Disjoint (s p) Z).card := by
  classical
  let bad := P.filter fun p => ¬Disjoint (s p) Z
  have hcover : bad ⊆ Z.biUnion (fun z => P.filter fun p => z ∈ s p) := by
    intro p hp
    obtain ⟨hpP, hpbad⟩ := mem_filter.mp hp
    rw [Finset.disjoint_left] at hpbad
    push Not at hpbad
    obtain ⟨z, hzp, hzZ⟩ := hpbad
    exact mem_biUnion.mpr ⟨z, hzZ, mem_filter.mpr ⟨hpP, hzp⟩⟩
  have hbad : bad.card ≤ Z.card := by
    calc
      bad.card ≤ (Z.biUnion (fun z => P.filter fun p => z ∈ s p)).card :=
        card_le_card hcover
      _ ≤ Z.card * 1 := card_biUnion_le_card_mul _ _ 1 hdeg
      _ = Z.card := Nat.mul_one _
  have hsplit := card_filter_add_card_filter_not (s := P) (fun p => Disjoint (s p) Z)
  change (P.filter fun p => Disjoint (s p) Z).card + bad.card = P.card at hsplit
  omega

/-- Internally disjoint paths with endpoints outside `Z` lose at most `|Z|`
paths when every vertex of each surviving path must avoid `Z`. -/
theorem card_paths_avoiding_ge
    (P : Finset (Fin (j + 1) → V)) (x b : V) (Z : Finset V)
    (hx : x ∉ Z) (hb : b ∉ Z)
    (hstart : ∀ p ∈ P, p 0 = x)
    (hend : ∀ p ∈ P, p (Fin.last j) = b)
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (interior p) (interior q)) :
    P.card - Z.card ≤ (P.filter fun p => Disjoint (support p) Z).card := by
  classical
  apply card_filter_avoiding_ge
  intro z hz
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
  obtain ⟨hqP, hzq⟩ := mem_filter.mp hq
  by_contra hpq
  have hpint : z ∈ interior p := mem_interior_of_mem_support hzp
    (by rw [hstart p hpP]; exact fun h => hx (h ▸ hz))
    (by rw [hend p hpP]; exact fun h => hb (h ▸ hz))
  have hqint : z ∈ interior q := mem_interior_of_mem_support hzq
    (by rw [hstart q hqP]; exact fun h => hx (h ▸ hz))
    (by rw [hend q hqP]; exact fun h => hb (h ▸ hz))
  exact (Finset.disjoint_left.mp (hdisj p hpP q hqP hpq)) hpint hqint

/-- Surviving path fibers, united over their distinct terminal vertices. -/
def avoidingUnion (B : Finset V) (paths : V → Finset (Fin (j + 1) → V))
    (Z : Finset V) : Finset (Fin (j + 1) → V) :=
  B.biUnion fun b => (paths b).filter fun p => Disjoint (support p) Z

@[simp] theorem mem_avoidingUnion
    {B : Finset V} {paths : V → Finset (Fin (j + 1) → V)} {Z : Finset V}
    {p : Fin (j + 1) → V} :
    p ∈ avoidingUnion B paths Z ↔
      ∃ b ∈ B, p ∈ paths b ∧ Disjoint (support p) Z := by
  simp [avoidingUnion]

/-- No multiplicity loss occurs when endpoint fibers are united. -/
theorem card_avoidingUnion
    (B : Finset V) (paths : V → Finset (Fin (j + 1) → V)) (Z : Finset V)
    (hend : ∀ b ∈ B, ∀ p ∈ paths b, p (Fin.last j) = b) :
    (avoidingUnion B paths Z).card =
      ∑ b ∈ B, ((paths b).filter fun p => Disjoint (support p) Z).card := by
  classical
  apply card_biUnion
  intro b hb c hc hbc
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hp' := (mem_filter.mp hp).1
  have hq' := (mem_filter.mp hq).1
  exact hbc ((hend b hb p hp').symm.trans (hend c hc p hq'))

/-- The quantitative heavy-fiber union bound used before prefix averaging. -/
theorem card_avoidingUnion_ge
    (B : Finset V) (paths : V → Finset (Fin (j + 1) → V)) (x : V)
    (Z : Finset V) (M : ℕ) (hx : x ∉ Z) (hBZ : Disjoint B Z)
    (hcard : ∀ b ∈ B, M ≤ (paths b).card)
    (hstart : ∀ b ∈ B, ∀ p ∈ paths b, p 0 = x)
    (hend : ∀ b ∈ B, ∀ p ∈ paths b, p (Fin.last j) = b)
    (hdisj : ∀ b ∈ B, ∀ p ∈ paths b, ∀ q ∈ paths b, p ≠ q →
      Disjoint (interior p) (interior q)) :
    (M - Z.card) * B.card ≤ (avoidingUnion B paths Z).card := by
  classical
  rw [card_avoidingUnion B paths Z hend]
  calc
    (M - Z.card) * B.card = ∑ _b ∈ B, (M - Z.card) := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro b hb
      exact (Nat.sub_le_sub_right (hcard b hb) _).trans
        (card_paths_avoiding_ge (paths b) x b Z hx (Finset.disjoint_left.mp hBZ hb)
          (hstart b hb) (hend b hb) (hdisj b hb))

/-- A ready-to-use geometric version: the union retains every path condition,
avoids the forbidden vertices, and has the full endpoint-summed lower bound. -/
theorem exists_avoiding_path_family
    (G : SimpleGraph V) (B : Finset V)
    (paths : V → Finset (Fin (j + 1) → V)) (x : V) (Z : Finset V) (M : ℕ)
    (hx : x ∉ Z) (hBZ : Disjoint B Z)
    (hcard : ∀ b ∈ B, M ≤ (paths b).card)
    (hstart : ∀ b ∈ B, ∀ p ∈ paths b, p 0 = x)
    (hend : ∀ b ∈ B, ∀ p ∈ paths b, p (Fin.last j) = b)
    (hadj : ∀ b ∈ B, ∀ p ∈ paths b, ∀ i : Fin j,
      G.Adj (p i.castSucc) (p i.succ))
    (hinj : ∀ b ∈ B, ∀ p ∈ paths b, Function.Injective p)
    (hdisj : ∀ b ∈ B, ∀ p ∈ paths b, ∀ q ∈ paths b, p ≠ q →
      Disjoint (interior p) (interior q)) :
    ∃ P : Finset (Fin (j + 1) → V),
      (M - Z.card) * B.card ≤ P.card ∧
      (∀ p ∈ P, p 0 = x) ∧
      (∀ p ∈ P, p (Fin.last j) ∈ B) ∧
      (∀ p ∈ P, ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ p ∈ P, Function.Injective p) ∧
      (∀ p ∈ P, Disjoint (support p) Z) ∧
      (∀ p ∈ P, ∃ b ∈ B, p ∈ paths b) := by
  classical
  refine ⟨avoidingUnion B paths Z,
    card_avoidingUnion_ge B paths x Z M hx hBZ hcard hstart hend hdisj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro p hp
    obtain ⟨b, hb, hpb, hpZ⟩ := mem_avoidingUnion.mp hp
  · exact hstart b hb p hpb
  · simpa only [hend b hb p hpb] using hb
  · exact hadj b hb p hpb
  · exact hinj b hb p hpb
  · exact hpZ
  · exact ⟨b, hb, hpb⟩

/-- Pairwise disjoint interiors lose at most one member for each forbidden vertex,
even when the endpoints themselves lie in the forbidden set. -/
theorem card_interior_avoiding_ge
    (P : Finset (Fin (j + 1) → V)) (S : Finset V)
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (interior p) (interior q)) :
    P.card - S.card ≤ (P.filter fun p => Disjoint (interior p) S).card := by
  classical
  apply card_filter_avoiding_ge
  intro z hz
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpP, hzp⟩ := mem_filter.mp hp
  obtain ⟨hqP, hzq⟩ := mem_filter.mp hq
  by_contra hpq
  exact (Finset.disjoint_left.mp (hdisj p hpP q hqP hpq)) hzp hzq

/-- A packing larger than the forbidden set contains an interior-avoiding path.
No endpoint exclusion is required. -/
theorem exists_interior_avoiding
    (P : Finset (Fin (j + 1) → V)) (S : Finset V)
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (interior p) (interior q))
    (hcard : S.card < P.card) :
    ∃ p ∈ P, Disjoint (interior p) S := by
  have hpos := (Nat.sub_pos_of_lt hcard).trans_le (card_interior_avoiding_ge P S hdisj)
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

section Reverse

omit [DecidableEq V]

/-- Reverse the coordinates of a finite-vector path. -/
def reverse (p : Fin (j + 1) → V) : Fin (j + 1) → V := fun i => p i.rev

@[simp] theorem reverse_apply (p : Fin (j + 1) → V) (i : Fin (j + 1)) :
    reverse p i = p i.rev := rfl

@[simp] theorem reverse_reverse (p : Fin (j + 1) → V) : reverse (reverse p) = p := by
  ext i
  simp [reverse]

theorem reverse_involutive : Function.Involutive (reverse : (Fin (j + 1) → V) → _) :=
  reverse_reverse

theorem reverse_injective : Function.Injective (reverse : (Fin (j + 1) → V) → _) :=
  reverse_involutive.injective

@[simp] theorem reverse_zero (p : Fin (j + 1) → V) :
    reverse p 0 = p (Fin.last j) := by simp [reverse]

@[simp] theorem reverse_last (p : Fin (j + 1) → V) :
    reverse p (Fin.last j) = p 0 := by simp [reverse]

@[simp] theorem injective_reverse_iff {p : Fin (j + 1) → V} :
    Function.Injective (reverse p) ↔ Function.Injective p := by
  constructor
  · intro h i k hik
    have hrev : i.rev = k.rev := h (by simpa using hik)
    exact Fin.rev_injective hrev
  · intro h
    exact h.comp Fin.rev_injective

/-- Reversal preserves consecutive adjacency in an undirected graph. -/
theorem reverse_adjacent (G : SimpleGraph V) {p : Fin (j + 1) → V}
    (h : ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)) :
    ∀ i : Fin j, G.Adj (reverse p i.castSucc) (reverse p i.succ) := by
  intro i
  simpa only [reverse_apply, Fin.rev_castSucc, Fin.rev_succ] using (h i.rev).symm

end Reverse

@[simp] theorem support_reverse (p : Fin (j + 1) → V) : support (reverse p) = support p := by
  ext v
  simp only [mem_support, reverse_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.rev, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.rev, by simpa only [Fin.rev_rev] using hi⟩

theorem rev_internal_iff (i : Fin (j + 1)) :
    (0 < i.rev.val ∧ i.rev.val < j) ↔ (0 < i.val ∧ i.val < j) := by
  simp only [Fin.val_rev]
  omega

@[simp] theorem interior_reverse (p : Fin (j + 1) → V) :
    interior (reverse p) = interior p := by
  ext v
  simp only [mem_interior, reverse_apply]
  constructor
  · rintro ⟨i, hi0, hij, hiv⟩
    exact ⟨i.rev, (rev_internal_iff i).mpr ⟨hi0, hij⟩ |>.1,
      (rev_internal_iff i).mpr ⟨hi0, hij⟩ |>.2, hiv⟩
  · rintro ⟨i, hi0, hij, hiv⟩
    refine ⟨i.rev, (rev_internal_iff i).mpr ⟨hi0, hij⟩ |>.1,
      (rev_internal_iff i).mpr ⟨hi0, hij⟩ |>.2, ?_⟩
    simpa only [Fin.rev_rev] using hiv

/-- Reverse every path of a family, without any cardinality loss. -/
def reverseFamily (P : Finset (Fin (j + 1) → V)) : Finset (Fin (j + 1) → V) :=
  P.image reverse

@[simp] theorem mem_reverseFamily {P : Finset (Fin (j + 1) → V)}
    {p : Fin (j + 1) → V} : p ∈ reverseFamily P ↔ reverse p ∈ P := by
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    simpa using hq
  · intro hp
    exact mem_image.mpr ⟨reverse p, hp, reverse_reverse p⟩

@[simp] theorem card_reverseFamily (P : Finset (Fin (j + 1) → V)) :
    (reverseFamily P).card = P.card :=
  card_image_of_injective _ reverse_injective

@[simp] theorem reverseFamily_reverseFamily (P : Finset (Fin (j + 1) → V)) :
    reverseFamily (reverseFamily P) = P := by
  ext p
  simp

/-- Reversing a family preserves its internally disjoint packing property. -/
theorem reverseFamily_disjoint
    {P : Finset (Fin (j + 1) → V)}
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (interior p) (interior q)) :
    ∀ p ∈ reverseFamily P, ∀ q ∈ reverseFamily P, p ≠ q →
      Disjoint (interior p) (interior q) := by
  intro p hp q hq hpq
  have hne : reverse p ≠ reverse q := fun h => hpq (reverse_injective h)
  simpa using hdisj (reverse p) (mem_reverseFamily.mp hp)
    (reverse q) (mem_reverseFamily.mp hq) hne

/-- A ready-to-use reversed packing: endpoints are swapped, while size,
simplicity, adjacency, and pairwise interior disjointness are preserved. -/
theorem exists_reversed_path_family
    (G : SimpleGraph V) (P : Finset (Fin (j + 1) → V)) (a b : V)
    (hstart : ∀ p ∈ P, p 0 = a)
    (hend : ∀ p ∈ P, p (Fin.last j) = b)
    (hadj : ∀ p ∈ P, ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ))
    (hinj : ∀ p ∈ P, Function.Injective p)
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (interior p) (interior q)) :
    ∃ Q : Finset (Fin (j + 1) → V), Q.card = P.card ∧
      (∀ q ∈ Q, q 0 = b) ∧
      (∀ q ∈ Q, q (Fin.last j) = a) ∧
      (∀ q ∈ Q, ∀ i : Fin j, G.Adj (q i.castSucc) (q i.succ)) ∧
      (∀ q ∈ Q, Function.Injective q) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (interior p) (interior q)) ∧
      (∀ q ∈ Q, reverse q ∈ P) := by
  refine ⟨reverseFamily P, card_reverseFamily P, ?_, ?_, ?_, ?_,
    reverseFamily_disjoint hdisj, fun _ hq => mem_reverseFamily.mp hq⟩
  · intro q hq
    simpa using hend (reverse q) (mem_reverseFamily.mp hq)
  · intro q hq
    simpa using hstart (reverse q) (mem_reverseFamily.mp hq)
  · intro q hq
    simpa using reverse_adjacent G (hadj (reverse q) (mem_reverseFamily.mp hq))
  · intro q hq
    simpa using hinj (reverse q) (mem_reverseFamily.mp hq)

end Erdos571.HeavyPathFamily30
