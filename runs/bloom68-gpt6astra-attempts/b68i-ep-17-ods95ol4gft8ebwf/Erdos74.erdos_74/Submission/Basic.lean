import FormalConjecturesUtil

namespace Erdos74Proof
open SimpleGraph
universe u
variable {V : Type u}

/-- The edges left monochromatic by a numerical coloring. -/
def badEdges (G : SimpleGraph V) (c : V → ℕ) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ (e.map c).IsDiag}

@[simp] theorem mem_badEdges {G : SimpleGraph V} {c : V → ℕ} {x y : V} :
    s(x,y) ∈ badEdges G c ↔ G.Adj x y ∧ c x = c y := by
  simp [badEdges]

theorem badEdges_finite [Finite V] (G : SimpleGraph V) (c : V → ℕ) :
    (badEdges G c).Finite := Set.toFinite _

noncomputable def cutCost (G : SimpleGraph V) (c : V → ℕ) : ℕ :=
  (badEdges G c).ncard

def IsBit (c : V → ℕ) : Prop := ∀ v, c v ≤ 1

/-- Finite edge bipartization, expressed using cuts. -/
noncomputable def tau (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ c : V → ℕ, IsBit c ∧ cutCost G c = n}

theorem exists_optimal (G : SimpleGraph V) :
    ∃ c : V → ℕ, IsBit c ∧ cutCost G c = tau G := by
  exact Nat.sInf_mem (s := {n | ∃ c : V → ℕ, IsBit c ∧ cutCost G c = n})
    ⟨_, (fun _ => 0), (by intro v; exact Nat.zero_le _), rfl⟩

theorem tau_le_cutCost (G : SimpleGraph V) {c : V → ℕ} (hc : IsBit c) :
    tau G ≤ cutCost G c := Nat.sInf_le ⟨c, hc, rfl⟩

theorem badEdges_mono {G H : SimpleGraph V} (h : G ≤ H) (c : V → ℕ) :
    badEdges G c ⊆ badEdges H c := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    rw [mem_badEdges] at he ⊢
    exact ⟨h he.1, he.2⟩

theorem cutCost_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) (c : V → ℕ) :
    cutCost G c ≤ cutCost H c :=
  Set.ncard_le_ncard (badEdges_mono h c) (badEdges_finite H c)

theorem tau_mono [Finite V] {G H : SimpleGraph V} (h : G ≤ H) : tau G ≤ tau H := by
  obtain ⟨c, hc, he⟩ := exists_optimal H
  calc tau G ≤ cutCost G c := tau_le_cutCost G hc
       _ ≤ cutCost H c := cutCost_mono h c
       _ = tau H := he

/-- Induction on graphs will use spanning restrictions, so the vertex type is fixed. -/
def restrict (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨by intro x y h; exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by intro x h; exact G.loopless.irrefl x h.1⟩

@[simp] theorem restrict_adj {G : SimpleGraph V} {S : Set V} {x y : V} :
    (restrict G S).Adj x y ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := Iff.rfl

theorem restrict_le (G : SimpleGraph V) (S : Set V) : restrict G S ≤ G := by
  intro x y h; exact h.1

theorem restrict_mono (G : SimpleGraph V) {S T : Set V} (h : S ⊆ T) :
    restrict G S ≤ restrict G T := by
  intro x y hxy; exact ⟨hxy.1, h hxy.2.1, h hxy.2.2⟩

@[simp] theorem restrict_univ (G : SimpleGraph V) : restrict G Set.univ = G := by
  ext; simp

@[simp] theorem restrict_restrict (G : SimpleGraph V) (S T : Set V) :
    restrict (restrict G S) T = restrict G (S ∩ T) := by
  ext; simp [and_assoc, and_left_comm, and_comm]

/-- Endpoints of the monochromatic edges. -/
def defects (G : SimpleGraph V) (c : V → ℕ) : Set V :=
  {v | ∃ w, G.Adj v w ∧ c v = c w}

@[simp] theorem mem_defects {G : SimpleGraph V} {c : V → ℕ} {v : V} :
    v ∈ defects G c ↔ ∃ w, G.Adj v w ∧ c v = c w := Iff.rfl

theorem no_error_off_defects {G : SimpleGraph V} {c : V → ℕ}
    {x y : V} (h : G.Adj x y) (hx : x ∉ defects G c) : c x ≠ c y := by
  intro he; exact hx ⟨y, h, he⟩

/-- A closed graph-distance neighborhood, using extended distances for disconnected graphs. -/
def near (G : SimpleGraph V) (S : Set V) (r : ℕ) : Set V :=
  {v | ∃ w ∈ S, G.edist w v ≤ (r : ℕ∞)}

/-- A radius bound for the indicated finite vertex set, measured in its spanning restriction. -/
def HasRadius (G : SimpleGraph V) (S : Set V) (r : ℕ) : Prop :=
  ∃ z ∈ S, ∀ v ∈ S, (restrict G S).edist z v ≤ (r : ℕ∞)

/-- Three colors, in the numerical form convenient for the collar repair. -/
def ThreeColorable (G : SimpleGraph V) : Prop :=
  ∃ c : V → ℕ, (∀ v, c v ≤ 2) ∧ ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

theorem threeColorable_iff (G : SimpleGraph V) : ThreeColorable G ↔ G.Colorable 3 := by
  constructor
  · rintro ⟨c, hc, hp⟩
    refine ⟨⟨(fun v => ⟨c v, by have := hc v; omega⟩), ?_⟩⟩
    intro x y hxy
    change (⟨c x, _⟩ : Fin 3) ≠ ⟨c y, _⟩
    intro h; exact hp hxy (congrArg Fin.val h)
  · rintro ⟨c⟩
    refine ⟨fun v => (c v).val, ?_, ?_⟩
    · intro v; change (c v).val ≤ 2; have := (c v).isLt; omega
    · intro x y hxy he
      exact c.valid hxy (Fin.ext he)

theorem cutCost_eq_zero_iff [Finite V] (G : SimpleGraph V) (c : V → ℕ) :
    cutCost G c = 0 ↔ ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y := by
  rw [cutCost, Set.ncard_eq_zero (badEdges_finite G c)]
  constructor
  · intro h x y hxy he
    have : s(x,y) ∈ badEdges G c := mem_badEdges.mpr ⟨hxy,he⟩
    simpa [h] using this
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_badEdges] at he
      exact h he.1 he.2

/-- The finite obstruction interface used to refute the original quantified statement. -/
def BoundedWitnessProperty (B : ℕ → ℕ) : Prop :=
  ∀ (W : Type u) [Finite W] (G : SimpleGraph W), ¬ ThreeColorable G →
    ∃ (J : SimpleGraph W) (S : Set W), J ≤ G ∧ S.Finite ∧
      (∀ ⦃x y⦄, J.Adj x y → x ∈ S ∧ y ∈ S) ∧
      0 < tau J ∧ S.ncard ≤ B (tau J)

end Erdos74Proof
