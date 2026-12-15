import Submission.SymplecticPolarity
import Submission.PartialLatinSquare

/-!
# Upper Bound on `ex(2 * 4^k; G15)` via 3-Claw Partial Latin Squares
-/

open SimpleGraph Finset

namespace Erdos713

section GoodQuad

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `w` is the unique common neighbor of `u` and `v` in `H`. -/
def UniqueCommon (H : SimpleGraph V) (u v w : V) : Prop :=
  H.Adj u w ∧ H.Adj v w ∧ ∀ z : V, H.Adj u z → H.Adj v z → z = w

instance (H : SimpleGraph V) [DecidableRel H.Adj] (u v w : V) :
    Decidable (UniqueCommon H u v w) :=
  inferInstanceAs (Decidable (H.Adj u w ∧ H.Adj v w ∧ ∀ z : V, H.Adj u z → H.Adj v z → z = w))

omit [Fintype V] [DecidableEq V] in
theorem UniqueCommon.symm {H : SimpleGraph V} {u v w : V} (h : UniqueCommon H u v w) :
    UniqueCommon H v u w :=
  ⟨h.2.1, h.1, fun z h1 h2 => h.2.2 z h2 h1⟩

omit [Fintype V] [DecidableEq V] in
theorem UniqueCommon.eq {H : SimpleGraph V} {u v w₁ w₂ : V}
    (h1 : UniqueCommon H u v w₁) (h2 : UniqueCommon H u v w₂) : w₁ = w₂ :=
  h2.2.2 w₁ h1.1 h1.2.1

/-- The branch of vertices at distance 2 from `d₂` via a unique common neighbor `ℓ`. -/
def Branch (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ ℓ : V) : Finset V :=
  Finset.univ.filter (fun x : V => x ≠ d₂ ∧ UniqueCommon H x d₂ ℓ)

theorem mem_branch {H : SimpleGraph V} [DecidableRel H.Adj] {d₂ ℓ x : V} :
    x ∈ Branch H d₂ ℓ ↔ x ≠ d₂ ∧ UniqueCommon H x d₂ ℓ := by
  simp [Branch]

theorem branch_adj {H : SimpleGraph V} [DecidableRel H.Adj] {d₂ ℓ x : V}
    (hx : x ∈ Branch H d₂ ℓ) : H.Adj x ℓ :=
  (mem_branch.mp hx).2.1

theorem branch_d2_adj {H : SimpleGraph V} [DecidableRel H.Adj] {d₂ ℓ x : V}
    (hx : x ∈ Branch H d₂ ℓ) : H.Adj d₂ ℓ :=
  (mem_branch.mp hx).2.2.1

theorem branch_disjoint {H : SimpleGraph V} [DecidableRel H.Adj] {d₂ ℓ₁ ℓ₂ x : V}
    (h1 : x ∈ Branch H d₂ ℓ₁) (h2 : x ∈ Branch H d₂ ℓ₂) : ℓ₁ = ℓ₂ :=
  (mem_branch.mp h1).2.eq (mem_branch.mp h2).2

/-- A 1-codegree quadruple `(a, b, c, ℓ)` on the 3-claw `(d₂; ℓ₁, ℓ₂, ℓ₃)`. -/
def GoodQuad (H : SimpleGraph V) (ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V) : Prop :=
  ¬H.Adj ℓ ℓ₁ ∧ ¬H.Adj ℓ ℓ₂ ∧ ¬H.Adj ℓ ℓ₃ ∧
  UniqueCommon H a b ℓ ∧ UniqueCommon H a c ℓ ∧ UniqueCommon H b c ℓ ∧
  UniqueCommon H ℓ ℓ₁ a ∧ UniqueCommon H ℓ ℓ₂ b ∧ UniqueCommon H ℓ ℓ₃ c

instance (H : SimpleGraph V) [DecidableRel H.Adj] (ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V) :
    Decidable (GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ) := by
  unfold GoodQuad
  infer_instance

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.not_adj_l1 {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V}
    (h : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ) : ¬H.Adj ℓ ℓ₁ := h.1

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.not_adj_l2 {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V}
    (h : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ) : ¬H.Adj ℓ ℓ₂ := h.2.1

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.not_adj_l3 {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V}
    (h : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ) : ¬H.Adj ℓ ℓ₃ := h.2.2.1

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.uc_ab {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V}
    (h : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ) : UniqueCommon H a b ℓ := h.2.2.2.1

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.uc_ac {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V}
    (h : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ) : UniqueCommon H a c ℓ := h.2.2.2.2.1

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.uc_bc {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V}
    (h : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ) : UniqueCommon H b c ℓ := h.2.2.2.2.2.1

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.uc_l1 {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V}
    (h : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ) : UniqueCommon H ℓ ℓ₁ a := h.2.2.2.2.2.2.1

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.uc_l2 {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V}
    (h : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ) : UniqueCommon H ℓ ℓ₂ b := h.2.2.2.2.2.2.2.1

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.uc_l3 {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V}
    (h : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ) : UniqueCommon H ℓ ℓ₃ c := h.2.2.2.2.2.2.2.2

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.eq_l {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c₁ c₂ l₁ l₂ : V}
    (h1 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c₁ l₁) (h2 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c₂ l₂) : l₁ = l₂ :=
  h1.uc_ab.eq h2.uc_ab

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.eq_c {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c₁ c₂ l₁ l₂ : V}
    (h1 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c₁ l₁) (h2 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c₂ l₂) : c₁ = c₂ := by
  have hl : l₁ = l₂ := h1.eq_l h2
  subst hl
  exact h1.uc_l3.eq h2.uc_l3

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.row_inj {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b₁ b₂ c l₁ l₂ : V}
    (h1 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b₁ c l₁) (h2 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b₂ c l₂) : b₁ = b₂ := by
  have hl : l₁ = l₂ := h1.uc_ac.eq h2.uc_ac
  subst hl
  exact h1.uc_l2.eq h2.uc_l2

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.col_inj {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a₁ a₂ b c l₁ l₂ : V}
    (h1 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b c l₁) (h2 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b c l₂) : a₁ = a₂ := by
  have hl : l₁ = l₂ := h1.uc_bc.eq h2.uc_bc
  subst hl
  exact h1.uc_l1.eq h2.uc_l1

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.eq_a_of_eq_l {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a₁ a₂ b₁ b₂ c₁ c₂ l : V}
    (h1 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₁ c₁ l) (h2 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₂ c₂ l) : a₁ = a₂ :=
  h1.uc_l1.eq h2.uc_l1

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.eq_b_of_eq_l {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a₁ a₂ b₁ b₂ c₁ c₂ l : V}
    (h1 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₁ c₁ l) (h2 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₂ c₂ l) : b₁ = b₂ :=
  h1.uc_l2.eq h2.uc_l2

/-- A quad center `x` is non-adjacent to and distinct from `ℓ₁, ℓ₂, ℓ₃`. -/
def IsQuadCenter (H : SimpleGraph V) (ℓ₁ ℓ₂ ℓ₃ x : V) : Prop :=
  ¬H.Adj x ℓ₁ ∧ ¬H.Adj x ℓ₂ ∧ ¬H.Adj x ℓ₃ ∧ x ≠ ℓ₁ ∧ x ≠ ℓ₂ ∧ x ≠ ℓ₃

theorem GoodQuad.isQuadCenter {H : SimpleGraph V} [DecidableRel H.Adj]
    {d₂ ℓ₁ ℓ₂ ℓ₃ a b c ℓ : V}
    (hq : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ)
    (ha : a ∈ Branch H d₂ ℓ₁) (hb : b ∈ Branch H d₂ ℓ₂) (hc : c ∈ Branch H d₂ ℓ₃)
    (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) :
    IsQuadCenter H ℓ₁ ℓ₂ ℓ₃ ℓ := by
  refine ⟨hq.not_adj_l1, hq.not_adj_l2, hq.not_adj_l3, ?_, ?_, ?_⟩
  · intro heq
    subst heq
    exact h12 ((mem_branch.mp hb).2.2.2 ℓ hq.uc_ab.2.1 (branch_d2_adj ha))
  · intro heq
    subst heq
    exact h12 ((mem_branch.mp ha).2.2.2 ℓ hq.uc_ab.1 (branch_d2_adj hb)).symm
  · intro heq
    subst heq
    exact h13 ((mem_branch.mp ha).2.2.2 ℓ hq.uc_ab.1 (branch_d2_adj hc)).symm

omit [Fintype V] [DecidableEq V] in
theorem GoodQuad.ne_claw_of_adj {H : SimpleGraph V} {ℓ₁ ℓ₂ ℓ₃ a b c ℓ x : V}
    (hq : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a b c ℓ) (hx : H.Adj x ℓ) :
    x ≠ ℓ₁ ∧ x ≠ ℓ₂ ∧ x ≠ ℓ₃ :=
  ⟨fun h => hq.not_adj_l1 (h ▸ hx.symm),
   fun h => hq.not_adj_l2 (h ▸ hx.symm),
   fun h => hq.not_adj_l3 (h ▸ hx.symm)⟩

/-- The dual `G15` vertex map on `Fin 15`. -/
def dualG15Map (d₂ ℓ₁ ℓ₂ ℓ₃ a₁ a₂ b₁ b₂ c₁ c₂ c'₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃ : V) : Fin 15 → V
  | ⟨0, _⟩ => ℓ₁
  | ⟨1, _⟩ => ℓ₁₂
  | ⟨2, _⟩ => ℓ₂
  | ⟨3, _⟩ => ℓ₃₄
  | ⟨4, _⟩ => ℓ₁₄
  | ⟨5, _⟩ => ℓ₃
  | ⟨6, _⟩ => ℓ₂₃
  | ⟨7, _⟩ => a₁
  | ⟨8, _⟩ => b₂
  | ⟨9, _⟩ => d₂
  | ⟨10, _⟩ => c₁
  | ⟨11, _⟩ => a₂
  | ⟨12, _⟩ => b₁
  | ⟨13, _⟩ => c₂
  | ⟨14, _⟩ => c'₂

/-- Partition of `Fin 15` into 6 vertex groups for `dualG15Map`. -/
def dualG15Grp : Fin 15 → Fin 6
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 5
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 3
  | ⟨9, _⟩ => 0
  | ⟨10, _⟩ => 4
  | ⟨11, _⟩ => 2
  | ⟨12, _⟩ => 3
  | ⟨13, _⟩ => 4
  | ⟨14, _⟩ => 4

/-- **The Dual `G15` Rectangle Commutation Theorem**:
    On any 3-claw `(d₂; ℓ₁, ℓ₂, ℓ₃)` in a `G15`-free graph `H`, any `2 × 2` rectangle of
    `GoodQuad`s where `(a₁, b₁)` and `(a₂, b₂)` share `c₁` forces `(a₁, b₂)` and `(a₂, b₁)`
    to share `c₂ = c'₂`. -/
theorem goodQuad_rect_of_free_G15 {H : SimpleGraph V} [DecidableRel H.Adj]
    (hfree : G15.Free H)
    {d₂ ℓ₁ ℓ₂ ℓ₃ : V}
    (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃)
    {a₁ a₂ b₁ b₂ c₁ c₂ c'₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃ : V}
    (ha₁ : a₁ ∈ Branch H d₂ ℓ₁) (ha₂ : a₂ ∈ Branch H d₂ ℓ₁)
    (hb₁ : b₁ ∈ Branch H d₂ ℓ₂) (hb₂ : b₂ ∈ Branch H d₂ ℓ₂)
    (hc₁ : c₁ ∈ Branch H d₂ ℓ₃) (hc₂ : c₂ ∈ Branch H d₂ ℓ₃) (hc'₂ : c'₂ ∈ Branch H d₂ ℓ₃)
    (hq11 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₁ c₁ ℓ₁₂)
    (hq22 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₂ c₁ ℓ₃₄)
    (hq12 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₁ b₂ c₂ ℓ₁₄)
    (hq21 : GoodQuad H ℓ₁ ℓ₂ ℓ₃ a₂ b₁ c'₂ ℓ₂₃) :
    c₂ = c'₂ := by
  by_cases ha : a₁ = a₂
  · subst ha
    have hb : b₁ = b₂ := hq11.row_inj hq22
    subst hb
    exact hq12.eq_c hq21
  by_cases hb : b₁ = b₂
  · subst hb
    have ha' : a₁ = a₂ := hq11.col_inj hq22
    exact (ha ha').elim
  by_contra hc
  apply hfree
  let f := dualG15Map d₂ ℓ₁ ℓ₂ ℓ₃ a₁ a₂ b₁ b₂ c₁ c₂ c'₂ ℓ₁₂ ℓ₃₄ ℓ₁₄ ℓ₂₃
  have hadj_d2_l1 : H.Adj d₂ ℓ₁ := branch_d2_adj ha₁
  have hadj_d2_l2 : H.Adj d₂ ℓ₂ := branch_d2_adj hb₁
  have hadj_d2_l3 : H.Adj d₂ ℓ₃ := branch_d2_adj hc₁
  have hadj_dir : ∀ u v : Fin 15, (u, v) ∈ g15Edges → H.Adj (f u) (f v) := by
    intro u v h
    simp only [g15Edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (branch_adj ha₁).symm
    · exact hq11.uc_ab.1.symm
    · exact (branch_adj hb₂).symm
    · exact hq22.uc_ab.2.1.symm
    · exact hadj_d2_l1.symm
    · exact hadj_d2_l2.symm
    · exact hq11.uc_ac.2.1.symm
    · exact hq22.uc_ac.2.1.symm
    · exact (branch_adj ha₂).symm
    · exact hq22.uc_ab.1.symm
    · exact hq11.uc_ab.2.1.symm
    · exact (branch_adj hb₁).symm
    · exact hq12.uc_ab.1.symm
    · exact hq12.uc_ab.2.1.symm
    · exact hadj_d2_l3.symm
    · exact (branch_adj hc₁).symm
    · exact hq21.uc_ab.1.symm
    · exact hq21.uc_ab.2.1.symm
    · exact hq12.uc_ac.2.1.symm
    · exact (branch_adj hc₂).symm
    · exact (branch_adj hc'₂).symm
    · exact hq21.uc_ac.2.1.symm
  have hadj : ∀ u v : Fin 15, G15.Adj u v → H.Adj (f u) (f v) := by
    intro u v huv
    change ((u, v) ∈ g15Edges || (v, u) ∈ g15Edges) = true at huv
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at huv
    rcases huv with h | h
    · exact hadj_dir u v h
    · exact (hadj_dir v u h).symm
  let P : Fin 6 → V → Prop
    | ⟨0, _⟩, x => x = d₂
    | ⟨1, _⟩, x => x = ℓ₁ ∨ x = ℓ₂ ∨ x = ℓ₃
    | ⟨2, _⟩, x => x ∈ Branch H d₂ ℓ₁ ∧ (x ≠ ℓ₁ ∧ x ≠ ℓ₂ ∧ x ≠ ℓ₃)
    | ⟨3, _⟩, x => x ∈ Branch H d₂ ℓ₂ ∧ (x ≠ ℓ₁ ∧ x ≠ ℓ₂ ∧ x ≠ ℓ₃)
    | ⟨4, _⟩, x => x ∈ Branch H d₂ ℓ₃ ∧ (x ≠ ℓ₁ ∧ x ≠ ℓ₂ ∧ x ≠ ℓ₃)
    | ⟨5, _⟩, x => IsQuadCenter H ℓ₁ ℓ₂ ℓ₃ x
  have hP_lt : ∀ i j : Fin 6, i < j → ∀ x : V, P i x → P j x → False := by
    intro i j hij x hi hj
    fin_cases i <;> fin_cases j <;> try ( revert hij; decide )
    · -- 0 vs 1
      rcases hj with rfl | rfl | rfl
      · exact H.ne_of_adj hadj_d2_l1 hi.symm
      · exact H.ne_of_adj hadj_d2_l2 hi.symm
      · exact H.ne_of_adj hadj_d2_l3 hi.symm
    · -- 0 vs 2
      exact (mem_branch.mp hj.1).1 hi
    · -- 0 vs 3
      exact (mem_branch.mp hj.1).1 hi
    · -- 0 vs 4
      exact (mem_branch.mp hj.1).1 hi
    · -- 0 vs 5
      exact hj.1 (hi.symm ▸ hadj_d2_l1)
    · -- 1 vs 2
      rcases hi with rfl | rfl | rfl
      · exact hj.2.1 rfl
      · exact hj.2.2.1 rfl
      · exact hj.2.2.2 rfl
    · -- 1 vs 3
      rcases hi with rfl | rfl | rfl
      · exact hj.2.1 rfl
      · exact hj.2.2.1 rfl
      · exact hj.2.2.2 rfl
    · -- 1 vs 4
      rcases hi with rfl | rfl | rfl
      · exact hj.2.1 rfl
      · exact hj.2.2.1 rfl
      · exact hj.2.2.2 rfl
    · -- 1 vs 5
      rcases hi with rfl | rfl | rfl
      · exact hj.2.2.2.1 rfl
      · exact hj.2.2.2.2.1 rfl
      · exact hj.2.2.2.2.2 rfl
    · -- 2 vs 3
      exact h12 (branch_disjoint hi.1 hj.1)
    · -- 2 vs 4
      exact h13 (branch_disjoint hi.1 hj.1)
    · -- 2 vs 5
      exact hj.1 (branch_adj hi.1)
    · -- 3 vs 4
      exact h23 (branch_disjoint hi.1 hj.1)
    · -- 3 vs 5
      exact hj.2.1 (branch_adj hi.1)
    · -- 4 vs 5
      exact hj.2.2.1 (branch_adj hi.1)
  have hP_eq : ∀ i j : Fin 6, ∀ x : V, P i x → P j x → i = j := by
    intro i j x hi hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hP_lt i j hij x hi hj).elim
    · rfl
    · exact (hP_lt j i hji x hj hi).elim
  have hfP : ∀ u : Fin 15, P (dualG15Grp u) (f u) := by
    intro u
    fin_cases u
    · exact Or.inl rfl
    · exact hq11.isQuadCenter ha₁ hb₁ hc₁ h12 h13
    · exact Or.inr (Or.inl rfl)
    · exact hq22.isQuadCenter ha₂ hb₂ hc₁ h12 h13
    · exact hq12.isQuadCenter ha₁ hb₂ hc₂ h12 h13
    · exact Or.inr (Or.inr rfl)
    · exact hq21.isQuadCenter ha₂ hb₁ hc'₂ h12 h13
    · exact ⟨ha₁, hq11.ne_claw_of_adj hq11.uc_ab.1⟩
    · exact ⟨hb₂, hq22.ne_claw_of_adj hq22.uc_ab.2.1⟩
    · rfl
    · exact ⟨hc₁, hq11.ne_claw_of_adj hq11.uc_ac.2.1⟩
    · exact ⟨ha₂, hq22.ne_claw_of_adj hq22.uc_ab.1⟩
    · exact ⟨hb₁, hq11.ne_claw_of_adj hq11.uc_ab.2.1⟩
    · exact ⟨hc₂, hq12.ne_claw_of_adj hq12.uc_ac.2.1⟩
    · exact ⟨hc'₂, hq21.ne_claw_of_adj hq21.uc_ac.2.1⟩
  have hc1_c2 : c₁ ≠ c₂ := by
    intro hcc
    subst hcc
    exact hb (hq11.row_inj hq12)
  have hc1_c'2 : c₁ ≠ c'₂ := by
    intro hcc
    subst hcc
    exact hb (hq22.row_inj hq21).symm
  have hl12_l34 : ℓ₁₂ ≠ ℓ₃₄ := fun h => ha (hq11.eq_a_of_eq_l (h ▸ hq22))
  have hl12_l14 : ℓ₁₂ ≠ ℓ₁₄ := fun h => hb (hq11.eq_b_of_eq_l (h ▸ hq12))
  have hl12_l23 : ℓ₁₂ ≠ ℓ₂₃ := fun h => ha (hq11.eq_a_of_eq_l (h ▸ hq21))
  have hl34_l14 : ℓ₃₄ ≠ ℓ₁₄ := fun h => ha (hq22.eq_a_of_eq_l (h ▸ hq12)).symm
  have hl34_l23 : ℓ₃₄ ≠ ℓ₂₃ := fun h => hb (hq22.eq_b_of_eq_l (h ▸ hq21)).symm
  have hl14_l23 : ℓ₁₄ ≠ ℓ₂₃ := fun h => ha (hq12.eq_a_of_eq_l (h ▸ hq21))
  have hinj_lt : ∀ u v : Fin 15, u < v → f u ≠ f v := by
    intro u v huv heq
    have hgrp : dualG15Grp u = dualG15Grp v :=
      hP_eq (dualG15Grp u) (dualG15Grp v) (f u) (hfP u) (heq ▸ hfP v)
    fin_cases u <;> fin_cases v <;> try ( revert huv hgrp; decide )
    · exact h12 heq
    · exact h13 heq
    · exact hl12_l34 heq
    · exact hl12_l14 heq
    · exact hl12_l23 heq
    · exact h23 heq
    · exact hl34_l14 heq
    · exact hl34_l23 heq
    · exact hl14_l23 heq
    · exact ha heq
    · exact hb heq.symm
    · exact hc1_c2 heq
    · exact hc1_c'2 heq
    · exact hc heq
  have hinj : Function.Injective f := by
    intro u v heq
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact (hinj_lt u v huv heq).elim
    · rfl
    · exact (hinj_lt v u hvu heq.symm).elim
  exact ⟨⟨f, @hadj⟩, hinj⟩

/-- The partial binary operation `A → B → Option C` induced by `GoodQuad` on a 3-claw `(d₂; ℓ₁, ℓ₂, ℓ₃)`. -/
noncomputable def op3Claw (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ ℓ₁ ℓ₂ ℓ₃ : V)
    (a : Branch H d₂ ℓ₁) (b : Branch H d₂ ℓ₂) : Option (Branch H d₂ ℓ₃) :=
  if h : ∃ (c : Branch H d₂ ℓ₃) (ℓ : V), GoodQuad H ℓ₁ ℓ₂ ℓ₃ a.1 b.1 c.1 ℓ then
    some (Classical.choose h)
  else
    none

theorem op3Claw_eq_some_iff {H : SimpleGraph V} [DecidableRel H.Adj]
    {d₂ ℓ₁ ℓ₂ ℓ₃ : V} {a : Branch H d₂ ℓ₁} {b : Branch H d₂ ℓ₂} {c : Branch H d₂ ℓ₃} :
    op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ a b = some c ↔
      ∃ ℓ : V, GoodQuad H ℓ₁ ℓ₂ ℓ₃ a.1 b.1 c.1 ℓ := by
  unfold op3Claw
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact Classical.choose_spec h
    · rintro ⟨ℓ, hq⟩
      obtain ⟨ℓ', hq'⟩ := Classical.choose_spec h
      exact Subtype.ext (hq'.eq_c hq)
  · simp only [false_iff]
    intro ⟨ℓ, hq⟩
    exact h ⟨c, ℓ, hq⟩

theorem op3Claw_eq_none_iff {H : SimpleGraph V} [DecidableRel H.Adj]
    {d₂ ℓ₁ ℓ₂ ℓ₃ : V} {a : Branch H d₂ ℓ₁} {b : Branch H d₂ ℓ₂} :
    op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ a b = none ↔
      ¬∃ (c : Branch H d₂ ℓ₃) (ℓ : V), GoodQuad H ℓ₁ ℓ₂ ℓ₃ a.1 b.1 c.1 ℓ := by
  unfold op3Claw
  split_ifs with h <;> simp [h]

theorem op3Claw_row_inj {H : SimpleGraph V} [DecidableRel H.Adj]
    {d₂ ℓ₁ ℓ₂ ℓ₃ : V} (a : Branch H d₂ ℓ₁) (b₁ b₂ : Branch H d₂ ℓ₂) (c : Branch H d₂ ℓ₃)
    (h1 : op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ a b₁ = some c)
    (h2 : op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ a b₂ = some c) : b₁ = b₂ := by
  obtain ⟨l₁, hq1⟩ := op3Claw_eq_some_iff.mp h1
  obtain ⟨l₂, hq2⟩ := op3Claw_eq_some_iff.mp h2
  exact Subtype.ext (hq1.row_inj hq2)

theorem op3Claw_col_inj {H : SimpleGraph V} [DecidableRel H.Adj]
    {d₂ ℓ₁ ℓ₂ ℓ₃ : V} (a₁ a₂ : Branch H d₂ ℓ₁) (b : Branch H d₂ ℓ₂) (c : Branch H d₂ ℓ₃)
    (h1 : op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ a₁ b = some c)
    (h2 : op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ a₂ b = some c) : a₁ = a₂ := by
  obtain ⟨l₁, hq1⟩ := op3Claw_eq_some_iff.mp h1
  obtain ⟨l₂, hq2⟩ := op3Claw_eq_some_iff.mp h2
  exact Subtype.ext (hq1.col_inj hq2)

theorem op3Claw_rect {H : SimpleGraph V} [DecidableRel H.Adj]
    (hfree : G15.Free H) {d₂ ℓ₁ ℓ₂ ℓ₃ : V}
    (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃)
    (a₁ a₂ : Branch H d₂ ℓ₁) (b₁ b₂ : Branch H d₂ ℓ₂) (c₁ c₂ c'₂ : Branch H d₂ ℓ₃)
    (h11 : op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ a₁ b₁ = some c₁)
    (h22 : op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ a₂ b₂ = some c₁)
    (h12' : op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ a₁ b₂ = some c₂)
    (h21' : op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ a₂ b₁ = some c'₂) : c₂ = c'₂ := by
  obtain ⟨l12, hq11⟩ := op3Claw_eq_some_iff.mp h11
  obtain ⟨l34, hq22⟩ := op3Claw_eq_some_iff.mp h22
  obtain ⟨l14, hq12⟩ := op3Claw_eq_some_iff.mp h12'
  obtain ⟨l23, hq21⟩ := op3Claw_eq_some_iff.mp h21'
  exact Subtype.ext (goodQuad_rect_of_free_G15 hfree h12 h13 h23
    a₁.2 a₂.2 b₁.2 b₂.2 c₁.2 c₂.2 c'₂.2 hq11 hq22 hq12 hq21)

/-
## The 3-Line Finset Bijection (`BadPairs`, `Good2Paths`, `Multi2Paths`) and 3-Claw Pullback
-/

/-- All labeled 2-paths `(x, u, v)` in `H` with midpoint `x` and distinct endpoints `u ≠ v`. -/
def All2Paths (H : SimpleGraph V) [DecidableRel H.Adj] : Finset (V × V × V) :=
  Finset.univ.filter (fun t : V × V × V => t.2.1 ≠ t.2.2 ∧ H.Adj t.1 t.2.1 ∧ H.Adj t.1 t.2.2)

/-- Labeled 2-paths `(x, u, v)` where `x` is the unique common neighbor of `u` and `v`. -/
def Good2Paths (H : SimpleGraph V) [DecidableRel H.Adj] : Finset (V × V × V) :=
  Finset.univ.filter (fun t : V × V × V => t.2.1 ≠ t.2.2 ∧ UniqueCommon H t.2.1 t.2.2 t.1)

/-- Labeled 2-paths `(x, u, v)` where `u` and `v` have at least two common neighbors. -/
def Multi2Paths (H : SimpleGraph V) [DecidableRel H.Adj] : Finset (V × V × V) :=
  Finset.univ.filter (fun t : V × V × V =>
    t.2.1 ≠ t.2.2 ∧ H.Adj t.1 t.2.1 ∧ H.Adj t.1 t.2.2 ∧ ¬UniqueCommon H t.2.1 t.2.2 t.1)

/-- Ordered pairs of distinct vertices `(u, v)` having a unique common neighbor. -/
def GoodPairs (H : SimpleGraph V) [DecidableRel H.Adj] : Finset (V × V) :=
  Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ∃ x : V, UniqueCommon H p.1 p.2 x)

/-- Ordered pairs of distinct vertices `(u, v)` NOT having a unique common neighbor. -/
def BadPairs (H : SimpleGraph V) [DecidableRel H.Adj] : Finset (V × V) :=
  Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬∃ x : V, UniqueCommon H p.1 p.2 x)

/-- Slice of `Multi2Paths H` at fixed midpoint `x` and second endpoint `v`. -/
def Multi2Slice (H : SimpleGraph V) [DecidableRel H.Adj] (x v : V) : Finset V :=
  Finset.univ.filter (fun u : V => u ≠ v ∧ H.Adj x u ∧ H.Adj x v ∧ ¬UniqueCommon H u v x)

/-- Slice of `BadPairs H` at fixed second vertex `v`. -/
def BadPairSlice (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u : V => u ≠ v ∧ ¬∃ x : V, UniqueCommon H u v x)

theorem card_good2Paths_add_card_multi2Paths (H : SimpleGraph V) [DecidableRel H.Adj] :
    (Good2Paths H).card + (Multi2Paths H).card = (All2Paths H).card := by
  have h1 : Good2Paths H = (All2Paths H).filter (fun t => UniqueCommon H t.2.1 t.2.2 t.1) := by
    ext t
    simp only [Good2Paths, All2Paths, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, huc⟩ => ⟨⟨hne, huc.1.symm, huc.2.1.symm⟩, huc⟩, fun ⟨⟨hne, _⟩, huc⟩ => ⟨hne, huc⟩⟩
  have h2 : Multi2Paths H = (All2Paths H).filter (fun t => ¬UniqueCommon H t.2.1 t.2.2 t.1) := by
    ext t
    simp only [Multi2Paths, All2Paths, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [h1, h2]
  exact Finset.card_filter_add_card_filter_not _

theorem card_all2Paths (H : SimpleGraph V) [DecidableRel H.Adj] :
    (All2Paths H).card = ∑ x : V, H.degree x * (H.degree x - 1) := by
  have hslice : ∀ x : V,
      ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ H.Adj x p.1 ∧ H.Adj x p.2)) =
        (H.neighborFinset x).offDiag := by
    intro x
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag,
      mem_neighborFinset]
    tauto
  have hcard : ∀ x : V,
      ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ H.Adj x p.1 ∧ H.Adj x p.2)).card =
        H.degree x * (H.degree x - 1) := by
    intro x
    rw [hslice x, Finset.offDiag_card, card_neighborFinset_eq_degree, Nat.mul_sub_left_distrib, mul_one]
  calc (All2Paths H).card
      = ∑ x : V, ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ H.Adj x p.1 ∧ H.Adj x p.2)).card := by
        simp only [All2Paths, Finset.card_filter, Fintype.sum_prod_type]
    _ = ∑ x : V, H.degree x * (H.degree x - 1) :=
        Finset.sum_congr rfl (fun x _ => hcard x)

theorem card_good2Paths_eq_card_goodPairs (H : SimpleGraph V) [DecidableRel H.Adj] :
    (Good2Paths H).card = (GoodPairs H).card := by
  have himg : (Good2Paths H).image Prod.snd = GoodPairs H := by
    ext p
    simp only [Good2Paths, GoodPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists]
    constructor
    · rintro ⟨x, u, v, ⟨hne, huc⟩, rfl⟩
      exact ⟨hne, x, huc⟩
    · rintro ⟨hne, x, huc⟩
      exact ⟨x, p.1, p.2, ⟨hne, huc⟩, rfl⟩
  rw [← himg]
  symm
  apply Finset.card_image_of_injOn
  intro t₁ ht₁ t₂ ht₂ heq
  have ht₁' := Finset.mem_coe.mp ht₁
  have ht₂' := Finset.mem_coe.mp ht₂
  simp only [Good2Paths, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁' ht₂'
  have hp1 : t₁.2.1 = t₂.2.1 := congrArg Prod.fst heq
  have hp2 : t₁.2.2 = t₂.2.2 := congrArg Prod.snd heq
  have hx : t₁.1 = t₂.1 := ht₁'.2.eq (hp1 ▸ hp2 ▸ ht₂'.2)
  exact Prod.ext hx heq

theorem card_goodPairs_add_card_badPairs (H : SimpleGraph V) [DecidableRel H.Adj] :
    (GoodPairs H).card + (BadPairs H).card = Fintype.card V * (Fintype.card V - 1) := by
  let S := (Finset.univ : Finset V).offDiag
  have h1 : GoodPairs H = S.filter (fun p => ∃ x : V, UniqueCommon H p.1 p.2 x) := by
    ext p
    simp [GoodPairs, S, Finset.mem_offDiag]
  have h2 : BadPairs H = S.filter (fun p => ¬∃ x : V, UniqueCommon H p.1 p.2 x) := by
    ext p
    simp [BadPairs, S, Finset.mem_offDiag]
  rw [h1, h2, Finset.card_filter_add_card_filter_not]
  simp only [S, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one]

/-- **The 3-Line Finset Bijection Identity**:
    `#BadPairs(H) + ∑_x deg(x)(deg(x) - 1) = n(n - 1) + #Multi2Paths(H)`. -/
theorem card_badPairs_add_sum_deg_sq (H : SimpleGraph V) [DecidableRel H.Adj] :
    (BadPairs H).card + ∑ x : V, H.degree x * (H.degree x - 1) =
      Fintype.card V * (Fintype.card V - 1) + (Multi2Paths H).card := by
  have h1 := card_good2Paths_add_card_multi2Paths H
  have h2 := card_all2Paths H
  have h3 := card_good2Paths_eq_card_goodPairs H
  have h4 := card_goodPairs_add_card_badPairs H
  omega

theorem sum_card_multi2Slice (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ x : V, ∑ v : V, (Multi2Slice H x v).card = (Multi2Paths H).card := by
  have hcomm : ∀ x : V,
      ∑ v : V, (Multi2Slice H x v).card =
        ∑ u : V, ∑ v : V, if u ≠ v ∧ H.Adj x u ∧ H.Adj x v ∧ ¬UniqueCommon H u v x then 1 else 0 := by
    intro x
    simp only [Multi2Slice, Finset.card_filter]
    exact Finset.sum_comm
  simp only [hcomm, Multi2Paths, Finset.card_filter, Fintype.sum_prod_type]

theorem sum_card_badPairSlice (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ v : V, (BadPairSlice H v).card = (BadPairs H).card := by
  simp only [BadPairSlice, BadPairs, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem card_branch_add_card_multi2Slice {H : SimpleGraph V} [DecidableRel H.Adj]
    {d₂ ℓ : V} (hadj : H.Adj d₂ ℓ) :
    (Branch H d₂ ℓ).card + (Multi2Slice H ℓ d₂).card + 1 = H.degree ℓ := by
  let S := H.neighborFinset ℓ \ {d₂}
  have h1 : Branch H d₂ ℓ = S.filter (fun x => UniqueCommon H x d₂ ℓ) := by
    ext x
    simp only [Branch, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun ⟨hne, huc⟩ => ⟨⟨huc.1.symm, hne⟩, huc⟩, fun ⟨⟨_, hne⟩, huc⟩ => ⟨hne, huc⟩⟩
  have h2 : Multi2Slice H ℓ d₂ = S.filter (fun x => ¬UniqueCommon H x d₂ ℓ) := by
    ext x
    simp only [Multi2Slice, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hne, hxl, _, hnc⟩ => ⟨⟨hxl, hne⟩, hnc⟩,
            fun ⟨⟨hxl, hne⟩, hnc⟩ => ⟨hne, hxl, hadj.symm, hnc⟩⟩
  have hS : S.card + 1 = H.degree ℓ := by
    have hd2 : d₂ ∈ H.neighborFinset ℓ := (H.mem_neighborFinset ℓ d₂).mpr hadj.symm
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hd2)
    simpa [S, card_neighborFinset_eq_degree] using hcard
  rw [h1, h2, Finset.card_filter_add_card_filter_not, hS]

/-- Whether `ℓ` has a unique common neighbor with `ℓᵢ` lying in `Branch H d₂ ℓᵢ` and is non-adjacent to `ℓᵢ`. -/
def HasBranchMid (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ ℓᵢ ℓ : V) : Prop :=
  ¬H.Adj ℓ ℓᵢ ∧ ∃ x ∈ Branch H d₂ ℓᵢ, UniqueCommon H ℓ ℓᵢ x

instance (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ ℓᵢ ℓ : V) :
    Decidable (HasBranchMid H d₂ ℓᵢ ℓ) := by
  unfold HasBranchMid; infer_instance

/-- Vertices `ℓ` failing `HasBranchMid H d₂ ℓᵢ ℓ`. -/
def BadMid (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ ℓᵢ : V) : Finset V :=
  Finset.univ.filter (fun ℓ : V => ¬HasBranchMid H d₂ ℓᵢ ℓ)

/-- Triples `(ℓ, a, b) ∈ Multi2Paths H` with `a ∈ Branch H d₂ ℓ₁` and `b ∈ Branch H d₂ ℓ₂`. -/
def Multi2Branch (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ ℓ₁ ℓ₂ : V) : Finset (V × V × V) :=
  (Multi2Paths H).filter (fun t => t.2.1 ∈ Branch H d₂ ℓ₁ ∧ t.2.2 ∈ Branch H d₂ ℓ₂)

theorem card_badMid_le {H : SimpleGraph V} [DecidableRel H.Adj] {d₂ ℓᵢ : V}
    (hadj : H.Adj d₂ ℓᵢ) :
    (BadMid H d₂ ℓᵢ).card ≤
      1 + H.degree ℓᵢ + H.degree d₂ + (BadPairSlice H ℓᵢ).card +
        ∑ x ∈ Multi2Slice H ℓᵢ d₂, H.degree x := by
  let S := ({ℓᵢ} : Finset V) ∪ H.neighborFinset ℓᵢ ∪ H.neighborFinset d₂ ∪
    BadPairSlice H ℓᵢ ∪ (Multi2Slice H ℓᵢ d₂).biUnion (fun x => H.neighborFinset x)
  have hsub : BadMid H d₂ ℓᵢ ⊆ S := by
    intro ℓ hℓ
    simp only [BadMid, HasBranchMid, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and_or, not_not] at hℓ
    simp only [S, Finset.mem_union, Finset.mem_singleton, mem_neighborFinset,
      BadPairSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rcases hℓ with hadj_l | hno_branch
    · exact Or.inl (Or.inl (Or.inl (Or.inr hadj_l.symm)))
    by_cases heq : ℓ = ℓᵢ
    · exact Or.inl (Or.inl (Or.inl (Or.inl heq)))
    by_cases hex : ∃ x : V, UniqueCommon H ℓ ℓᵢ x
    · rcases hex with ⟨x, huc⟩
      have hx_not : x ∉ Branch H d₂ ℓᵢ := fun hx => hno_branch ⟨x, hx, huc⟩
      by_cases hxd2 : x = d₂
      · subst hxd2
        exact Or.inl (Or.inl (Or.inr huc.1.symm))
      · right
        refine ⟨x, ?_, huc.1.symm⟩
        simp only [Multi2Slice, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hxd2, huc.2.1, hadj.symm, ?_⟩
        intro huc_xd2
        exact hx_not (mem_branch.mpr ⟨hxd2, huc_xd2⟩)
    · exact Or.inl (Or.inr ⟨heq, hex⟩)
  have h1 := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (({ℓᵢ} : Finset V) ∪ H.neighborFinset ℓᵢ ∪ H.neighborFinset d₂ ∪ BadPairSlice H ℓᵢ)
    ((Multi2Slice H ℓᵢ d₂).biUnion (fun x => H.neighborFinset x))
  have u2 := Finset.card_union_le (({ℓᵢ} : Finset V) ∪ H.neighborFinset ℓᵢ ∪ H.neighborFinset d₂) (BadPairSlice H ℓᵢ)
  have u3 := Finset.card_union_le (({ℓᵢ} : Finset V) ∪ H.neighborFinset ℓᵢ) (H.neighborFinset d₂)
  have u4 := Finset.card_union_le ({ℓᵢ} : Finset V) (H.neighborFinset ℓᵢ)
  have u5 : ((Multi2Slice H ℓᵢ d₂).biUnion (fun x => H.neighborFinset x)).card ≤
      ∑ x ∈ Multi2Slice H ℓᵢ d₂, H.degree x := by
    simpa [card_neighborFinset_eq_degree] using
      Finset.card_biUnion_le (s := Multi2Slice H ℓᵢ d₂) (t := fun x => H.neighborFinset x)
  simp only [Finset.card_singleton, card_neighborFinset_eq_degree] at u1 u2 u3 u4
  change (BadMid H d₂ ℓᵢ).card ≤ S.card at h1
  change S.card ≤ _ at u1
  omega

theorem card_filter_mem_branch_le_one (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ u : V) :
    ((Finset.univ : Finset V).filter (fun ℓ => u ∈ Branch H d₂ ℓ)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro ℓ₁ ℓ₂ h₁ h₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  exact branch_disjoint h₁ h₂

theorem sum_card_filter_branch_single_le (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ : V)
    (M : Finset (V × V × V)) (f : V × V × V → V) :
    ∑ ℓ : V, (M.filter (fun t => f t ∈ Branch H d₂ ℓ)).card ≤ M.card := by
  calc ∑ ℓ : V, (M.filter (fun t => f t ∈ Branch H d₂ ℓ)).card
      = ∑ t ∈ M, ((Finset.univ : Finset V).filter (fun ℓ => f t ∈ Branch H d₂ ℓ)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _t ∈ M, 1 :=
        Finset.sum_le_sum (fun t _ => card_filter_mem_branch_le_one H d₂ (f t))
    _ = M.card := by simp

theorem sum_card_filter_branch_le (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ : V)
    (M : Finset (V × V × V)) :
    ∑ ℓ₁ : V, ∑ ℓ₂ : V,
      (M.filter (fun t => t.2.1 ∈ Branch H d₂ ℓ₁ ∧ t.2.2 ∈ Branch H d₂ ℓ₂)).card ≤ M.card := by
  have hfilt : ∀ ℓ₁ ℓ₂ : V,
      M.filter (fun t => t.2.1 ∈ Branch H d₂ ℓ₁ ∧ t.2.2 ∈ Branch H d₂ ℓ₂) =
        (M.filter (fun t => t.2.1 ∈ Branch H d₂ ℓ₁)).filter (fun t => t.2.2 ∈ Branch H d₂ ℓ₂) := by
    intro ℓ₁ ℓ₂; ext t; simp only [Finset.mem_filter]; tauto
  calc ∑ ℓ₁ : V, ∑ ℓ₂ : V,
        (M.filter (fun t => t.2.1 ∈ Branch H d₂ ℓ₁ ∧ t.2.2 ∈ Branch H d₂ ℓ₂)).card
      = ∑ ℓ₁ : V, ∑ ℓ₂ : V,
        ((M.filter (fun t => t.2.1 ∈ Branch H d₂ ℓ₁)).filter (fun t => t.2.2 ∈ Branch H d₂ ℓ₂)).card := by
        simp_rw [hfilt]
    _ ≤ ∑ ℓ₁ : V, (M.filter (fun t => t.2.1 ∈ Branch H d₂ ℓ₁)).card :=
        Finset.sum_le_sum (fun ℓ₁ _ =>
          sum_card_filter_branch_single_le H d₂ (M.filter (fun t => t.2.1 ∈ Branch H d₂ ℓ₁)) (fun t => t.2.2))
    _ ≤ M.card := sum_card_filter_branch_single_le H d₂ M (fun t => t.2.1)

theorem sum_card_multi2Branch_le (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ : V) :
    ∑ ℓ₁ : V, ∑ ℓ₂ : V, (Multi2Branch H d₂ ℓ₁ ℓ₂).card ≤ (Multi2Paths H).card :=
  sum_card_filter_branch_le H d₂ (Multi2Paths H)

/-- **The 3-Claw Pullback Lower Bound on `Def`**:
    Every vertex `ℓ ∈ V` outside the 3 single-branch bad sets `BadMid` and the 3 pair-branch
    multi-2-path sets `Multi2Branch` injects into the defined pairs of `op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃`. -/
theorem card_univ_le_def_op3Claw_add {H : SimpleGraph V} [DecidableRel H.Adj]
    {d₂ ℓ₁ ℓ₂ ℓ₃ : V} (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃) :
    Fintype.card V ≤
      ((Finset.univ : Finset (Branch H d₂ ℓ₁ × Branch H d₂ ℓ₂)).filter
        (fun p => op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ p.1 p.2 ≠ none)).card +
      (BadMid H d₂ ℓ₁).card + (BadMid H d₂ ℓ₂).card + (BadMid H d₂ ℓ₃).card +
      (Multi2Branch H d₂ ℓ₁ ℓ₂).card + (Multi2Branch H d₂ ℓ₁ ℓ₃).card +
      (Multi2Branch H d₂ ℓ₂ ℓ₃).card := by
  classical
  let G := Finset.univ.filter (fun ℓ : V =>
    ∃ (a : Branch H d₂ ℓ₁) (b : Branch H d₂ ℓ₂) (c : Branch H d₂ ℓ₃),
      GoodQuad H ℓ₁ ℓ₂ ℓ₃ a.1 b.1 c.1 ℓ)
  let B₁ := BadMid H d₂ ℓ₁
  let B₂ := BadMid H d₂ ℓ₂
  let B₃ := BadMid H d₂ ℓ₃
  let M₁₂ := (Multi2Branch H d₂ ℓ₁ ℓ₂).image Prod.fst
  let M₁₃ := (Multi2Branch H d₂ ℓ₁ ℓ₃).image Prod.fst
  let M₂₃ := (Multi2Branch H d₂ ℓ₂ ℓ₃).image Prod.fst
  have huniv : (Finset.univ : Finset V) ⊆ G ∪ B₁ ∪ B₂ ∪ B₃ ∪ M₁₂ ∪ M₁₃ ∪ M₂₃ := by
    intro ℓ _
    simp only [Finset.mem_union]
    by_cases hb1 : ℓ ∈ B₁
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb1)))))
    by_cases hb2 : ℓ ∈ B₂
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb2))))
    by_cases hb3 : ℓ ∈ B₃
    · exact Or.inl (Or.inl (Or.inl (Or.inr hb3)))
    by_cases hm12 : ℓ ∈ M₁₂
    · exact Or.inl (Or.inl (Or.inr hm12))
    by_cases hm13 : ℓ ∈ M₁₃
    · exact Or.inl (Or.inr hm13)
    by_cases hm23 : ℓ ∈ M₂₃
    · exact Or.inr hm23
    left; left; left; left; left; left
    have hb1' : HasBranchMid H d₂ ℓ₁ ℓ := by
      by_contra h; exact hb1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hb2' : HasBranchMid H d₂ ℓ₂ ℓ := by
      by_contra h; exact hb2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hb3' : HasBranchMid H d₂ ℓ₃ ℓ := by
      by_contra h; exact hb3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rcases hb1' with ⟨hna1, a, ha, huca⟩
    rcases hb2' with ⟨hna2, b, hb, hucb⟩
    rcases hb3' with ⟨hna3, c, hc, hucc⟩
    have hab_ne : a ≠ b := fun h => h12 (branch_disjoint ha (h ▸ hb))
    have hac_ne : a ≠ c := fun h => h13 (branch_disjoint ha (h ▸ hc))
    have hbc_ne : b ≠ c := fun h => h23 (branch_disjoint hb (h ▸ hc))
    have huc_ab : UniqueCommon H a b ℓ := by
      by_contra hnc
      apply hm12
      simp only [M₁₂, Multi2Branch, Multi2Paths, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.exists]
      exact ⟨ℓ, a, b, ⟨⟨hab_ne, huca.1, hucb.1, hnc⟩, ha, hb⟩, rfl⟩
    have huc_ac : UniqueCommon H a c ℓ := by
      by_contra hnc
      apply hm13
      simp only [M₁₃, Multi2Branch, Multi2Paths, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.exists]
      exact ⟨ℓ, a, c, ⟨⟨hac_ne, huca.1, hucc.1, hnc⟩, ha, hc⟩, rfl⟩
    have huc_bc : UniqueCommon H b c ℓ := by
      by_contra hnc
      apply hm23
      simp only [M₂₃, Multi2Branch, Multi2Paths, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.exists]
      exact ⟨ℓ, b, c, ⟨⟨hbc_ne, hucb.1, hucc.1, hnc⟩, hb, hc⟩, rfl⟩
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩,
      ⟨hna1, hna2, hna3, huc_ab, huc_ac, huc_bc, huca, hucb, hucc⟩⟩
  have hG_le : G.card ≤
      ((Finset.univ : Finset (Branch H d₂ ℓ₁ × Branch H d₂ ℓ₂)).filter
        (fun p => op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ p.1 p.2 ≠ none)).card := by
    let D := (Finset.univ : Finset (Branch H d₂ ℓ₁ × Branch H d₂ ℓ₂)).filter
      (fun p => op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ p.1 p.2 ≠ none)
    have hsubD : G ⊆ D.biUnion (fun p =>
        Finset.univ.filter (fun ℓ : V => ∃ c : Branch H d₂ ℓ₃, GoodQuad H ℓ₁ ℓ₂ ℓ₃ p.1.1 p.2.1 c.1 ℓ)) := by
      intro ℓ hℓ
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
      rcases hℓ with ⟨a, b, c, hq⟩
      rw [Finset.mem_biUnion]
      refine ⟨(a, b), ?_, ?_⟩
      · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsome : op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ a b = some c := op3Claw_eq_some_iff.mpr ⟨ℓ, hq⟩
        rw [hsome]
        exact Option.some_ne_none c
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨c, hq⟩
    have hfib : ∀ p ∈ D,
        (Finset.univ.filter (fun ℓ : V => ∃ c : Branch H d₂ ℓ₃, GoodQuad H ℓ₁ ℓ₂ ℓ₃ p.1.1 p.2.1 c.1 ℓ)).card ≤ 1 := by
      intro p _
      rw [Finset.card_le_one_iff]
      intro l₁ l₂ hl₁ hl₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
      rcases hl₁ with ⟨c₁, hq₁⟩
      rcases hl₂ with ⟨c₂, hq₂⟩
      exact hq₁.eq_l hq₂
    calc G.card
        ≤ (D.biUnion (fun p =>
            Finset.univ.filter (fun ℓ : V => ∃ c : Branch H d₂ ℓ₃, GoodQuad H ℓ₁ ℓ₂ ℓ₃ p.1.1 p.2.1 c.1 ℓ))).card :=
          Finset.card_le_card hsubD
      _ ≤ ∑ p ∈ D, (Finset.univ.filter (fun ℓ : V => ∃ c : Branch H d₂ ℓ₃, GoodQuad H ℓ₁ ℓ₂ ℓ₃ p.1.1 p.2.1 c.1 ℓ)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ D, 1 := Finset.sum_le_sum hfib
      _ = D.card := by simp
  have hM12 : M₁₂.card ≤ (Multi2Branch H d₂ ℓ₁ ℓ₂).card := Finset.card_image_le
  have hM13 : M₁₃.card ≤ (Multi2Branch H d₂ ℓ₁ ℓ₃).card := Finset.card_image_le
  have hM23 : M₂₃.card ≤ (Multi2Branch H d₂ ℓ₂ ℓ₃).card := Finset.card_image_le
  have u1 := Finset.card_le_card huniv
  have u2 := Finset.card_union_le (G ∪ B₁ ∪ B₂ ∪ B₃ ∪ M₁₂ ∪ M₁₃) M₂₃
  have u3 := Finset.card_union_le (G ∪ B₁ ∪ B₂ ∪ B₃ ∪ M₁₂) M₁₃
  have u4 := Finset.card_union_le (G ∪ B₁ ∪ B₂ ∪ B₃) M₁₂
  have u5 := Finset.card_union_le (G ∪ B₁ ∪ B₂) B₃
  have u6 := Finset.card_union_le (G ∪ B₁) B₂
  have u7 := Finset.card_union_le G B₁
  have hB1 : B₁.card = (BadMid H d₂ ℓ₁).card := rfl
  have hB2 : B₂.card = (BadMid H d₂ ℓ₂).card := rfl
  have hB3 : B₃.card = (BadMid H d₂ ℓ₃).card := rfl
  rw [Finset.card_univ] at u1
  omega

/-- No natural number `a` within `d₀` of `3 * 2 ^ k` (for `100 * d₀ < 2 ^ k`) can satisfy the
    power-of-2 sandwich inequality `a ≤ 2 ^ r + 2 * d₀ ∧ (a - 11 * d₀) * 2 ^ r ≤ a ^ 2`. -/
theorem not_two_pow_sandwich_of_three_mul {k a d₀ : ℕ}
    (ha_lo : 3 * 2 ^ k ≤ a + d₀)
    (ha_hi : a ≤ 3 * 2 ^ k + d₀)
    (hd₀ : 100 * d₀ < 2 ^ k) :
    ¬ ∃ r : ℕ, a ≤ 2 ^ r + 2 * d₀ ∧ (a - 11 * d₀) * 2 ^ r ≤ a ^ 2 := by
  rintro ⟨r, hr1, hr2⟩
  have hm : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  by_cases hr : r ≤ k + 1
  · have hpow : 2 ^ r ≤ 2 * 2 ^ k := by
      calc 2 ^ r ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) hr
        _ = 2 * 2 ^ k := by ring
    omega
  · have hkr : k + 2 ≤ r := by omega
    have hpow : 4 * 2 ^ k ≤ 2 ^ r := by
      calc 4 * 2 ^ k = 2 ^ (k + 2) := by ring
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hkr
    have hsub : 3 * 2 ^ k - 12 * d₀ ≤ a - 11 * d₀ := by omega
    have h1 : 3 * 2 ^ k - 12 * d₀ + 12 * d₀ = 3 * 2 ^ k := by omega
    have hmul1 : (3 * 2 ^ k - 12 * d₀) * (4 * 2 ^ k) ≤ (a - 11 * d₀) * 2 ^ r :=
      Nat.mul_le_mul hsub hpow
    have hmul2 : a ^ 2 ≤ (3 * 2 ^ k + d₀) ^ 2 := Nat.pow_le_pow_left ha_hi 2
    nlinarith

/-- If a `G15`-free graph `H` on `(3 * 2 ^ k) ^ 2` vertices has a 3-claw `(d₂; ℓ₁, ℓ₂, ℓ₃)`
    whose branch sizes are within `e` of `3 * 2 ^ k` and whose bad sets are bounded, we get a contradiction. -/
theorem claw_contradiction_of_free_G15 {H : SimpleGraph V} [DecidableRel H.Adj]
    (hfree : G15.Free H) {k d₀ e : ℕ}
    (hcardV : Fintype.card V = (3 * 2 ^ k) ^ 2)
    {d₂ ℓ₁ ℓ₂ ℓ₃ : V} (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃)
    (hd₀ : 1000 * d₀ < 2 ^ k)
    (he : 2 * e ≤ d₀)
    (hA_lo : 3 * 2 ^ k ≤ (Branch H d₂ ℓ₁).card + e)
    (hA_hi : (Branch H d₂ ℓ₁).card ≤ 3 * 2 ^ k + e)
    (hB_lo : 3 * 2 ^ k ≤ (Branch H d₂ ℓ₂).card + e)
    (hB_hi : (Branch H d₂ ℓ₂).card ≤ 3 * 2 ^ k + e)
    (hC_hi : (Branch H d₂ ℓ₃).card ≤ 3 * 2 ^ k + e)
    (hbad : 6 * 2 ^ k * e + e ^ 2 +
      (BadMid H d₂ ℓ₁).card + (BadMid H d₂ ℓ₂).card + (BadMid H d₂ ℓ₃).card +
      (Multi2Branch H d₂ ℓ₁ ℓ₂).card + (Multi2Branch H d₂ ℓ₁ ℓ₃).card +
      (Multi2Branch H d₂ ℓ₂ ℓ₃).card ≤ d₀ * (d₀ + 1)) :
    False := by
  have hpul := card_univ_le_def_op3Claw_add (H := H) (d₂ := d₂) h12 h13 h23
  rw [hcardV] at hpul
  let Def := ((Finset.univ : Finset (Branch H d₂ ℓ₁ × Branch H d₂ ℓ₂)).filter
    (fun p => op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃ p.1 p.2 ≠ none)).card
  change (3 * 2 ^ k) ^ 2 ≤ Def + _ + _ + _ + _ + _ + _ at hpul
  have hAB : Fintype.card (Branch H d₂ ℓ₁) * Fintype.card (Branch H d₂ ℓ₂) ≤
      Def + d₀ * (d₀ + 1) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    have hmul : (Branch H d₂ ℓ₁).card * (Branch H d₂ ℓ₂).card ≤ (3 * 2 ^ k + e) ^ 2 := by
      calc (Branch H d₂ ℓ₁).card * (Branch H d₂ ℓ₂).card
          ≤ (3 * 2 ^ k + e) * (3 * 2 ^ k + e) := Nat.mul_le_mul hA_hi hB_hi
        _ = (3 * 2 ^ k + e) ^ 2 := (sq _).symm
    have hexp : (3 * 2 ^ k + e) ^ 2 = (3 * 2 ^ k) ^ 2 + 6 * 2 ^ k * e + e ^ 2 := by ring
    omega
  have hAC : Fintype.card (Branch H d₂ ℓ₁) * Fintype.card (Branch H d₂ ℓ₃) ≤
      Def + d₀ * (d₀ + 1) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    have hmul : (Branch H d₂ ℓ₁).card * (Branch H d₂ ℓ₃).card ≤ (3 * 2 ^ k + e) ^ 2 := by
      calc (Branch H d₂ ℓ₁).card * (Branch H d₂ ℓ₃).card
          ≤ (3 * 2 ^ k + e) * (3 * 2 ^ k + e) := Nat.mul_le_mul hA_hi hC_hi
        _ = (3 * 2 ^ k + e) ^ 2 := (sq _).symm
    have hexp : (3 * 2 ^ k + e) ^ 2 = (3 * 2 ^ k) ^ 2 + 6 * 2 ^ k * e + e ^ 2 := by ring
    omega
  have hsand := partial_latin_square_two_pow_sandwich_of_total_defect
    (op₀ := op3Claw H d₂ ℓ₁ ℓ₂ ℓ₃) (d₀ := d₀)
    op3Claw_row_inj
    op3Claw_col_inj
    (op3Claw_rect hfree h12 h13 h23)
    hAB hAC
    (by rw [Fintype.card_coe, Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe, Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe, Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe]; omega)
  rw [Fintype.card_coe] at hsand
  exact not_two_pow_sandwich_of_three_mul (k := k) (by omega) (by omega) (by omega) hsand

/-- Unsigned squared distance `(a - D)^2 + (D - a)^2` on `ℕ`. -/
def sqDist (a D : ℕ) : ℕ := (a - D) ^ 2 + (D - a) ^ 2

theorem sub_sq_le_sqDist (a D : ℕ) : (a - D) ^ 2 ≤ sqDist a D := by
  unfold sqDist; omega

theorem sub_sq_le_sqDist' (a D : ℕ) : (D - a) ^ 2 ≤ sqDist a D := by
  unfold sqDist; omega

/-- Exact `ℕ` square-distance identity: `sqDist a D + 2 * D * a = a * (a - 1) + a + D^2`. -/
theorem sqDist_add_two_mul (a D : ℕ) :
    sqDist a D + 2 * D * a = a * (a - 1) + a + D ^ 2 := by
  unfold sqDist
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases h : a ≤ D
    · have h1 : a - D = 0 := by omega
      rw [h1]
      zify [h, show 1 ≤ a by omega]
      ring
    · have h1 : D - a = 0 := by omega
      rw [h1]
      zify [show D ≤ a by omega, show 1 ≤ a by omega]
      ring

/-- Pure `ℕ` linear-vs-quadratic bound: `D * a ≤ 2 * D ^ 2 + sqDist a D`. -/
theorem mul_le_two_mul_sq_add_sqDist (a D : ℕ) :
    D * a ≤ 2 * D ^ 2 + sqDist a D := by
  have h0 := sub_sq_le_sqDist a D
  suffices h : D * a ≤ 2 * D ^ 2 + (a - D) ^ 2 by omega
  by_cases h : a ≤ 2 * D
  · nlinarith
  · have hle : D ≤ a := by omega
    have h1 : D * a ≤ 2 * D ^ 2 + (a - D) ^ 2 ↔ (D : ℤ) * a ≤ 2 * (D : ℤ) ^ 2 + ((a : ℤ) - D) ^ 2 := by
      zify [hle]
    rw [h1]
    nlinarith [sq_nonneg ((a : ℤ) - 2 * D)]

/-- **Global `ℕ` Variance + `BadPairs` Bound**:
    Both `(BadPairs H).card` and the `ℕ` degree variance `∑_x sqDist (H.degree x) D` are
    simultaneously bounded by `(Multi2Paths H).card + 2 * D * (D^3 - ∑_x deg x) + D^3`. -/
theorem card_badPairs_add_sum_sqDist_le (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : 1 ≤ D) (hcardV : Fintype.card V = D ^ 2) :
    (BadPairs H).card + ∑ x : V, sqDist (H.degree x) D ≤
      (Multi2Paths H).card + 2 * D * (D ^ 3 - ∑ x : V, H.degree x) + D ^ 3 := by
  have hbij := card_badPairs_add_sum_deg_sq H
  rw [hcardV] at hbij
  have hsum : (∑ x : V, sqDist (H.degree x) D) + 2 * D * ∑ x : V, H.degree x =
      (∑ x : V, H.degree x * (H.degree x - 1)) + (∑ x : V, H.degree x) + D ^ 4 := by
    have hpt : ∀ x : V,
        sqDist (H.degree x) D + 2 * D * H.degree x =
          H.degree x * (H.degree x - 1) + H.degree x + D ^ 2 :=
      fun x => sqDist_add_two_mul (H.degree x) D
    have h2 := Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) => hpt x)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      hcardV, smul_eq_mul] at h2
    have hD4 : D ^ 2 * D ^ 2 = D ^ 4 := by ring
    omega
  have hD2 : D ^ 2 * (D ^ 2 - 1) ≤ D ^ 4 := by
    calc D ^ 2 * (D ^ 2 - 1) ≤ D ^ 2 * D ^ 2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = D ^ 4 := by ring
  by_cases hdeg : ∑ x : V, H.degree x ≤ D ^ 3
  · have hsub : D ^ 3 - ∑ x : V, H.degree x + ∑ x : V, H.degree x = D ^ 3 := Nat.sub_add_cancel hdeg
    have hmul : 2 * D * (D ^ 3 - ∑ x : V, H.degree x) + 2 * D * ∑ x : V, H.degree x = 2 * D ^ 4 := by
      calc 2 * D * (D ^ 3 - ∑ x : V, H.degree x) + 2 * D * ∑ x : V, H.degree x
          = 2 * D * (D ^ 3 - ∑ x : V, H.degree x + ∑ x : V, H.degree x) := by ring
        _ = 2 * D * D ^ 3 := by rw [hsub]
        _ = 2 * D ^ 4 := by ring
    omega
  · have hdeg' : D ^ 3 ≤ ∑ x : V, H.degree x := by omega
    have hle : (2 * D - 1) * D ^ 3 ≤ (2 * D - 1) * ∑ x : V, H.degree x :=
      Nat.mul_le_mul_left _ hdeg'
    have h2D : 1 ≤ 2 * D := by omega
    have hlhs : (2 * D - 1) * D ^ 3 + D ^ 3 = 2 * D ^ 4 := by
      zify [h2D]; ring
    have hrhs : (2 * D - 1) * ∑ x : V, H.degree x + ∑ x : V, H.degree x =
        2 * D * ∑ x : V, H.degree x := by
      zify [h2D]; ring
    omega

theorem le_two_mul_add_sub_two_mul (a D : ℕ) : a ≤ 2 * D + (a - 2 * D) := by
  omega

theorem mul_sub_two_mul_le_two_mul_sqDist (a D : ℕ) :
    a * (a - 2 * D) ≤ 2 * sqDist a D := by
  have h0 := sub_sq_le_sqDist a D
  by_cases h : a ≤ 2 * D
  · have h1 : a - 2 * D = 0 := by omega
    rw [h1, mul_zero]
    omega
  · have h1 : a ≤ 2 * (a - D) := by omega
    have h2 : a - 2 * D ≤ a - D := by omega
    have h3 : a * (a - 2 * D) ≤ (2 * (a - D)) * (a - D) := Nat.mul_le_mul h1 h2
    have h4 : (2 * (a - D)) * (a - D) = 2 * (a - D) ^ 2 := by ring
    omega

/-- Excess degree above `2 * D` summed over neighbors of `ℓ`. -/
def ExcessDeg (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) (ℓ : V) : ℕ :=
  ∑ x ∈ H.neighborFinset ℓ, (H.degree x - 2 * D)

theorem multi2Slice_subset_neighborFinset (H : SimpleGraph V) [DecidableRel H.Adj] (ℓ d₂ : V) :
    Multi2Slice H ℓ d₂ ⊆ H.neighborFinset ℓ := by
  intro x hx
  simp only [Multi2Slice, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact (H.mem_neighborFinset ℓ x).mpr hx.2.1

theorem sum_deg_multi2Slice_le (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) (ℓ d₂ : V) :
    ∑ x ∈ Multi2Slice H ℓ d₂, H.degree x ≤
      2 * D * (Multi2Slice H ℓ d₂).card + ExcessDeg H D ℓ := by
  calc ∑ x ∈ Multi2Slice H ℓ d₂, H.degree x
      ≤ ∑ x ∈ Multi2Slice H ℓ d₂, (2 * D + (H.degree x - 2 * D)) :=
        Finset.sum_le_sum (fun x _ => le_two_mul_add_sub_two_mul (H.degree x) D)
    _ = 2 * D * (Multi2Slice H ℓ d₂).card + ∑ x ∈ Multi2Slice H ℓ d₂, (H.degree x - 2 * D) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * D * (Multi2Slice H ℓ d₂).card + ExcessDeg H D ℓ :=
        Nat.add_le_add_left
          (Finset.sum_le_sum_of_subset (multi2Slice_subset_neighborFinset H ℓ d₂)) _

omit [DecidableEq V] in
theorem sum_excessDeg_le (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) :
    ∑ ℓ : V, ExcessDeg H D ℓ ≤ 2 * ∑ x : V, sqDist (H.degree x) D := by
  classical
  have h1 : ∀ ℓ : V, ExcessDeg H D ℓ =
      ∑ x : V, if H.Adj x ℓ then H.degree x - 2 * D else 0 := by
    intro ℓ
    unfold ExcessDeg
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset, H.adj_comm]
  have h2 : ∀ x : V,
      (∑ ℓ : V, if H.Adj x ℓ then H.degree x - 2 * D else 0) =
        H.degree x * (H.degree x - 2 * D) := by
    intro x
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter (fun ℓ : V => H.Adj x ℓ)) = H.neighborFinset x := by
      ext ℓ; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
  calc ∑ ℓ : V, ExcessDeg H D ℓ
      = ∑ ℓ : V, ∑ x : V, if H.Adj x ℓ then H.degree x - 2 * D else 0 :=
        Finset.sum_congr rfl (fun ℓ _ => h1 ℓ)
    _ = ∑ x : V, ∑ ℓ : V, if H.Adj x ℓ then H.degree x - 2 * D else 0 := Finset.sum_comm
    _ = ∑ x : V, H.degree x * (H.degree x - 2 * D) :=
        Finset.sum_congr rfl (fun x _ => h2 x)
    _ ≤ ∑ x : V, 2 * sqDist (H.degree x) D :=
        Finset.sum_le_sum (fun x _ => mul_sub_two_mul_le_two_mul_sqDist (H.degree x) D)
    _ = 2 * ∑ x : V, sqDist (H.degree x) D := by rw [← Finset.mul_sum]

/-- Unary slice of `Multi2Branch` summing over the second branch neighbor `ℓ'`. -/
def MBranchUnary (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ ℓ : V) : ℕ :=
  ∑ ℓ' : V, (Multi2Branch H d₂ ℓ ℓ').card

theorem card_multi2Branch_le_mBranchUnary (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ ℓ₁ ℓ₂ : V) :
    (Multi2Branch H d₂ ℓ₁ ℓ₂).card ≤ MBranchUnary H d₂ ℓ₁ := by
  unfold MBranchUnary
  exact Finset.single_le_sum (f := fun ℓ' => (Multi2Branch H d₂ ℓ₁ ℓ').card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ₂)

theorem sum_mBranchUnary_le (H : SimpleGraph V) [DecidableRel H.Adj] (d₂ : V) :
    ∑ ℓ : V, MBranchUnary H d₂ ℓ ≤ (Multi2Paths H).card :=
  sum_card_multi2Branch_le H d₂

/-- Markov's inequality on `Finset`: `(s.filter (fun x => T ≤ f x)).card * T ≤ ∑ x ∈ s, f x`. -/
theorem card_filter_mul_le_sum {α : Type*} (s : Finset α) (f : α → ℕ) (T : ℕ) :
    (s.filter (fun x => T ≤ f x)).card * T ≤ ∑ x ∈ s, f x := by
  calc (s.filter (fun x => T ≤ f x)).card * T
      = ∑ _x ∈ s.filter (fun x => T ≤ f x), T := by simp
    _ ≤ ∑ x ∈ s.filter (fun x => T ≤ f x), f x :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ s, f x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem le_add_of_sqDist_le_sq {a D e₁ : ℕ} (h : sqDist a D ≤ e₁ ^ 2) :
    D ≤ a + e₁ ∧ a ≤ D + e₁ := by
  have h1 := sub_sq_le_sqDist a D
  have h2 := sub_sq_le_sqDist' a D
  constructor
  · by_contra hc
    have hlt : e₁ + 1 ≤ D - a := by omega
    nlinarith
  · by_contra hc
    have hlt : e₁ + 1 ≤ a - D := by omega
    nlinarith

theorem le_two_mul_add_sqDist (a D : ℕ) : a ≤ 2 * D + sqDist a D := by
  have h1 := sub_sq_le_sqDist a D
  by_cases h : a ≤ 2 * D
  · omega
  · have h2 : a - D ≤ (a - D) ^ 2 := by nlinarith
    omega

/-- Combined unary vertex defect at `v`. -/
def VertDefect (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) (v : V) : ℕ :=
  sqDist (H.degree v) D + (BadPairSlice H v).card + ExcessDeg H D v

theorem sum_vertDefect_le (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) :
    ∑ v : V, VertDefect H D v ≤
      (BadPairs H).card + 3 * ∑ v : V, sqDist (H.degree v) D := by
  have h1 : ∑ v : V, VertDefect H D v =
      (∑ v : V, sqDist (H.degree v) D) + (∑ v : V, (BadPairSlice H v).card) +
        ∑ v : V, ExcessDeg H D v := by
    simp only [VertDefect, Finset.sum_add_distrib]
  have h2 := sum_card_badPairSlice H
  have h3 := sum_excessDeg_le H D
  omega

theorem sum_card_neighborFinset_inter_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (S : Finset V) :
    D * ∑ d₂ : V, (H.neighborFinset d₂ ∩ S).card ≤
      2 * D ^ 2 * S.card + ∑ v : V, sqDist (H.degree v) D := by
  have h1 : ∀ d₂ : V, (H.neighborFinset d₂ ∩ S).card =
      ∑ v ∈ S, if H.Adj v d₂ then 1 else 0 := by
    intro d₂
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext v
    simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, H.adj_comm, and_comm]
  have h2 : ∀ v ∈ S, (∑ d₂ : V, if H.Adj v d₂ then 1 else 0) = H.degree v := by
    intro v _
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter (fun d₂ : V => H.Adj v d₂)) = H.neighborFinset v := by
      ext d₂; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul, mul_one]
  have hsum : ∑ d₂ : V, (H.neighborFinset d₂ ∩ S).card = ∑ v ∈ S, H.degree v := by
    calc ∑ d₂ : V, (H.neighborFinset d₂ ∩ S).card
        = ∑ d₂ : V, ∑ v ∈ S, if H.Adj v d₂ then 1 else 0 :=
          Finset.sum_congr rfl (fun d₂ _ => h1 d₂)
      _ = ∑ v ∈ S, ∑ d₂ : V, if H.Adj v d₂ then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ S, H.degree v := Finset.sum_congr rfl h2
  calc D * ∑ d₂ : V, (H.neighborFinset d₂ ∩ S).card
      = ∑ v ∈ S, D * H.degree v := by rw [hsum, Finset.mul_sum]
    _ ≤ ∑ v ∈ S, (2 * D ^ 2 + sqDist (H.degree v) D) :=
        Finset.sum_le_sum (fun v _ => mul_le_two_mul_sq_add_sqDist (H.degree v) D)
    _ = 2 * D ^ 2 * S.card + ∑ v ∈ S, sqDist (H.degree v) D := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * D ^ 2 * S.card + ∑ v : V, sqDist (H.degree v) D :=
        Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ S)) _

theorem le_of_mul_le_mul_right' {a b c : ℕ} (h : a * (c + 1) ≤ b * c) : a ≤ b := by
  by_contra hc
  have : b + 1 ≤ a := by omega
  nlinarith

theorem mul_lt_of_mul_le_sq {k d₀ e₁ : ℕ}
    (hd₀ : 1000 * d₀ < 2 ^ k) (he₁_pos : 1 ≤ e₁) (he₁ : 100 * (3 * 2 ^ k) * e₁ ≤ d₀ ^ 2) :
    300 * e₁ < d₀ := by
  nlinarith

theorem claw_bad_arith {k d₀ e₁ : ℕ}
    (hd₀ : 1000 * d₀ < 2 ^ k) (he₁_pos : 1 ≤ e₁)
    (he₁_d₀ : 100 * (3 * 2 ^ k) * e₁ ≤ d₀ ^ 2) :
    6 * 2 ^ k * (2 * e₁ + 1) + (2 * e₁ + 1) ^ 2 +
      3 * (1 + 2 * (3 * 2 ^ k) + 2 * e₁ + e₁ ^ 2 + 2 * (3 * 2 ^ k) * e₁) +
      3 * e₁ ^ 2 ≤ d₀ * (d₀ + 1) := by
  have he₁_lt : 300 * e₁ < d₀ := mul_lt_of_mul_le_sq hd₀ he₁_pos he₁_d₀
  nlinarith

theorem sqDist_le_vertDefect (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) (v : V) :
    sqDist (H.degree v) D ≤ VertDefect H D v := by
  unfold VertDefect; omega

theorem badPair_add_excess_le_vertDefect (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) (v : V) :
    (BadPairSlice H v).card + ExcessDeg H D v ≤ VertDefect H D v := by
  unfold VertDefect; omega

theorem claw_contradiction_of_vertDefect {H : SimpleGraph V} [DecidableRel H.Adj]
    (hfree : G15.Free H) {k d₀ e₁ : ℕ}
    (hcardV : Fintype.card V = (3 * 2 ^ k) ^ 2)
    {d₂ ℓ₁ ℓ₂ ℓ₃ : V} (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃)
    (hadj1 : H.Adj d₂ ℓ₁) (hadj2 : H.Adj d₂ ℓ₂) (hadj3 : H.Adj d₂ ℓ₃)
    (hd₀ : 1000 * d₀ < 2 ^ k)
    (he₁_pos : 1 ≤ e₁)
    (he₁_d₀ : 100 * (3 * 2 ^ k) * e₁ ≤ d₀ ^ 2)
    (hd₂ : VertDefect H (3 * 2 ^ k) d₂ ≤ e₁ ^ 2)
    (hℓ₁_def : VertDefect H (3 * 2 ^ k) ℓ₁ ≤ e₁ ^ 2)
    (hℓ₂_def : VertDefect H (3 * 2 ^ k) ℓ₂ ≤ e₁ ^ 2)
    (hℓ₃_def : VertDefect H (3 * 2 ^ k) ℓ₃ ≤ e₁ ^ 2)
    (hℓ₁_sl : (Multi2Slice H ℓ₁ d₂).card ≤ e₁)
    (hℓ₂_sl : (Multi2Slice H ℓ₂ d₂).card ≤ e₁)
    (hℓ₃_sl : (Multi2Slice H ℓ₃ d₂).card ≤ e₁)
    (h12_mb : (Multi2Branch H d₂ ℓ₁ ℓ₂).card ≤ e₁ ^ 2)
    (h13_mb : (Multi2Branch H d₂ ℓ₁ ℓ₃).card ≤ e₁ ^ 2)
    (h23_mb : (Multi2Branch H d₂ ℓ₂ ℓ₃).card ≤ e₁ ^ 2) :
    False := by
  have hdeg_d2 := le_add_of_sqDist_le_sq ((sqDist_le_vertDefect H (3 * 2 ^ k) d₂).trans hd₂)
  have hdeg_1 := le_add_of_sqDist_le_sq ((sqDist_le_vertDefect H (3 * 2 ^ k) ℓ₁).trans hℓ₁_def)
  have hdeg_2 := le_add_of_sqDist_le_sq ((sqDist_le_vertDefect H (3 * 2 ^ k) ℓ₂).trans hℓ₂_def)
  have hdeg_3 := le_add_of_sqDist_le_sq ((sqDist_le_vertDefect H (3 * 2 ^ k) ℓ₃).trans hℓ₃_def)
  have hbr1 := card_branch_add_card_multi2Slice hadj1
  have hbr2 := card_branch_add_card_multi2Slice hadj2
  have hbr3 := card_branch_add_card_multi2Slice hadj3
  have hbm1 := card_badMid_le hadj1
  have hbm2 := card_badMid_le hadj2
  have hbm3 := card_badMid_le hadj3
  have hms1 := sum_deg_multi2Slice_le H (3 * 2 ^ k) ℓ₁ d₂
  have hms2 := sum_deg_multi2Slice_le H (3 * 2 ^ k) ℓ₂ d₂
  have hms3 := sum_deg_multi2Slice_le H (3 * 2 ^ k) ℓ₃ d₂
  have hvd1 := (badPair_add_excess_le_vertDefect H (3 * 2 ^ k) ℓ₁).trans hℓ₁_def
  have hvd2 := (badPair_add_excess_le_vertDefect H (3 * 2 ^ k) ℓ₂).trans hℓ₂_def
  have hvd3 := (badPair_add_excess_le_vertDefect H (3 * 2 ^ k) ℓ₃).trans hℓ₃_def
  have he₁_lt : 300 * e₁ < d₀ := mul_lt_of_mul_le_sq hd₀ he₁_pos he₁_d₀
  have harith := claw_bad_arith hd₀ he₁_pos he₁_d₀
  have hmul1 : 2 * (3 * 2 ^ k) * (Multi2Slice H ℓ₁ d₂).card ≤ 2 * (3 * 2 ^ k) * e₁ :=
    Nat.mul_le_mul_left _ hℓ₁_sl
  have hmul2 : 2 * (3 * 2 ^ k) * (Multi2Slice H ℓ₂ d₂).card ≤ 2 * (3 * 2 ^ k) * e₁ :=
    Nat.mul_le_mul_left _ hℓ₂_sl
  have hmul3 : 2 * (3 * 2 ^ k) * (Multi2Slice H ℓ₃ d₂).card ≤ 2 * (3 * 2 ^ k) * e₁ :=
    Nat.mul_le_mul_left _ hℓ₃_sl
  apply claw_contradiction_of_free_G15 hfree hcardV (d₂ := d₂) h12 h13 h23 hd₀ (e := 2 * e₁ + 1)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- Whether `ℓ` is a good claw neighbor of `d₂` with respect to unary defect and slice bounds. -/
def IsGoodClawNeighbor (H : SimpleGraph V) [DecidableRel H.Adj] (k e₁ : ℕ) (d₂ ℓ : V) : Prop :=
  H.Adj d₂ ℓ ∧ VertDefect H (3 * 2 ^ k) ℓ ≤ e₁ ^ 2 ∧
    (Multi2Slice H ℓ d₂).card ≤ e₁ ∧ MBranchUnary H d₂ ℓ ≤ ((3 * 2 ^ k) / 8) * e₁ ^ 2

theorem false_of_good_claw_finset {H : SimpleGraph V} [DecidableRel H.Adj]
    (hfree : G15.Free H) {k d₀ e₁ : ℕ}
    (hcardV : Fintype.card V = (3 * 2 ^ k) ^ 2)
    (hd₀ : 1000 * d₀ < 2 ^ k)
    (he₁_pos : 1 ≤ e₁)
    (he₁_d₀ : 100 * (3 * 2 ^ k) * e₁ ≤ d₀ ^ 2)
    {d₂ : V} (hd₂_vd : VertDefect H (3 * 2 ^ k) d₂ ≤ e₁ ^ 2)
    {GoodN : Finset V} (hGoodN_card : (3 * 2 ^ k) / 4 + 3 ≤ GoodN.card)
    (hGoodN : ∀ ℓ ∈ GoodN, IsGoodClawNeighbor H k e₁ d₂ ℓ) :
    False := by
  obtain ⟨ℓ₁, hℓ₁⟩ := Finset.card_pos.mp (by omega : 0 < GoodN.card)
  have hℓ₁_prop := hGoodN ℓ₁ hℓ₁
  let Bad₁ := (Finset.univ : Finset V).filter (fun ℓ' => e₁ ^ 2 + 1 ≤ (Multi2Branch H d₂ ℓ₁ ℓ').card)
  have hBad₁_mul : Bad₁.card * (e₁ ^ 2 + 1) ≤ ((3 * 2 ^ k) / 8) * e₁ ^ 2 :=
    (card_filter_mul_le_sum Finset.univ (fun ℓ' => (Multi2Branch H d₂ ℓ₁ ℓ').card) (e₁ ^ 2 + 1)).trans hℓ₁_prop.2.2.2
  have hBad₁_card : Bad₁.card ≤ (3 * 2 ^ k) / 8 := le_of_mul_le_mul_right' hBad₁_mul
  let GoodN₂ := GoodN \ ({ℓ₁} ∪ Bad₁)
  have hGoodN₂_card : (3 * 2 ^ k) / 8 + 2 ≤ GoodN₂.card := by
    have h1 := Finset.le_card_sdiff ({ℓ₁} ∪ Bad₁) GoodN
    have h2 := Finset.card_union_le ({ℓ₁} : Finset V) Bad₁
    rw [Finset.card_singleton] at h2
    dsimp only [GoodN₂]
    omega
  obtain ⟨ℓ₂, hℓ₂⟩ := Finset.card_pos.mp (by omega : 0 < GoodN₂.card)
  have hℓ₂_sdiff : ℓ₂ ∈ GoodN ∧ ℓ₂ ≠ ℓ₁ ∧ ℓ₂ ∉ Bad₁ := by
    have := Finset.mem_sdiff.mp hℓ₂
    rw [Finset.mem_union, Finset.mem_singleton, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hℓ₂_prop := hGoodN ℓ₂ hℓ₂_sdiff.1
  let Bad₂ := (Finset.univ : Finset V).filter (fun ℓ' => e₁ ^ 2 + 1 ≤ (Multi2Branch H d₂ ℓ₂ ℓ').card)
  have hBad₂_mul : Bad₂.card * (e₁ ^ 2 + 1) ≤ ((3 * 2 ^ k) / 8) * e₁ ^ 2 :=
    (card_filter_mul_le_sum Finset.univ (fun ℓ' => (Multi2Branch H d₂ ℓ₂ ℓ').card) (e₁ ^ 2 + 1)).trans hℓ₂_prop.2.2.2
  have hBad₂_card : Bad₂.card ≤ (3 * 2 ^ k) / 8 := le_of_mul_le_mul_right' hBad₂_mul
  let GoodN₃ := GoodN₂ \ ({ℓ₂} ∪ Bad₂)
  have hGoodN₃_card : 1 ≤ GoodN₃.card := by
    have h1 := Finset.le_card_sdiff ({ℓ₂} ∪ Bad₂) GoodN₂
    have h2 := Finset.card_union_le ({ℓ₂} : Finset V) Bad₂
    rw [Finset.card_singleton] at h2
    dsimp only [GoodN₃]
    omega
  obtain ⟨ℓ₃, hℓ₃⟩ := Finset.card_pos.mp (by omega : 0 < GoodN₃.card)
  have hℓ₃_sdiff2 : ℓ₃ ∈ GoodN₂ ∧ ℓ₃ ≠ ℓ₂ ∧ ℓ₃ ∉ Bad₂ := by
    have := Finset.mem_sdiff.mp hℓ₃
    rw [Finset.mem_union, Finset.mem_singleton, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hℓ₃_sdiff1 : ℓ₃ ∈ GoodN ∧ ℓ₃ ≠ ℓ₁ ∧ ℓ₃ ∉ Bad₁ := by
    have := Finset.mem_sdiff.mp hℓ₃_sdiff2.1
    rw [Finset.mem_union, Finset.mem_singleton, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hℓ₃_prop := hGoodN ℓ₃ hℓ₃_sdiff1.1
  have hmb12 : (Multi2Branch H d₂ ℓ₁ ℓ₂).card ≤ e₁ ^ 2 := by
    have := hℓ₂_sdiff.2.2
    simp only [Bad₁, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
    omega
  have hmb13 : (Multi2Branch H d₂ ℓ₁ ℓ₃).card ≤ e₁ ^ 2 := by
    have := hℓ₃_sdiff1.2.2
    simp only [Bad₁, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
    omega
  have hmb23 : (Multi2Branch H d₂ ℓ₂ ℓ₃).card ≤ e₁ ^ 2 := by
    have := hℓ₃_sdiff2.2.2
    simp only [Bad₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
    omega
  exact claw_contradiction_of_vertDefect hfree hcardV
    hℓ₂_sdiff.2.1.symm hℓ₃_sdiff1.2.1.symm hℓ₃_sdiff2.2.1.symm
    hℓ₁_prop.1 hℓ₂_prop.1 hℓ₃_prop.1 hd₀ he₁_pos he₁_d₀ hd₂_vd
    hℓ₁_prop.2.1 hℓ₂_prop.2.1 hℓ₃_prop.2.1
    hℓ₁_prop.2.2.1 hℓ₂_prop.2.2.1 hℓ₃_prop.2.2.1
    hmb12 hmb13 hmb23

theorem false_of_free_G15_of_multi2Paths_le {H : SimpleGraph V} [DecidableRel H.Adj]
    (hfree : G15.Free H) {k d₀ e₁ : ℕ}
    (hcardV : Fintype.card V = (3 * 2 ^ k) ^ 2)
    (hd₀ : 1000 * d₀ < 2 ^ k)
    (he₁_pos : 100 ≤ e₁)
    (he₁_d₀ : 100 * (3 * 2 ^ k) * e₁ ≤ d₀ ^ 2)
    (hB : 200 * ((Multi2Paths H).card +
        2 * (3 * 2 ^ k) * ((3 * 2 ^ k) ^ 3 - ∑ x : V, H.degree x) + (3 * 2 ^ k) ^ 3) ≤
      (3 * 2 ^ k) ^ 2 * e₁ ^ 2) :
    False := by
  let D := 3 * 2 ^ k
  let B := (Multi2Paths H).card + 2 * D * (D ^ 3 - ∑ x : V, H.degree x) + D ^ 3
  change 200 * B ≤ D ^ 2 * e₁ ^ 2 at hB
  change 100 * D * e₁ ≤ d₀ ^ 2 at he₁_d₀
  have hD_def : D = 3 * 2 ^ k := rfl
  have hB_def : B = (Multi2Paths H).card + 2 * D * (D ^ 3 - ∑ x : V, H.degree x) + D ^ 3 := rfl
  have hD_pos : 1 ≤ D := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have he₁_lt_d₀ : 300 * e₁ < d₀ := mul_lt_of_mul_le_sq hd₀ (by omega) he₁_d₀
  have hd₀_lt_D : 3000 * d₀ < D := by omega
  have he₁_le_D : e₁ ≤ D := by omega
  have hB_le_D4 : 200 * B ≤ D ^ 4 := by
    calc 200 * B ≤ D ^ 2 * e₁ ^ 2 := hB
      _ ≤ D ^ 2 * D ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he₁_le_D 2)
      _ = D ^ 4 := by ring
  have hvar := card_badPairs_add_sum_sqDist_le H hD_pos hcardV
  have hsq_le_B : ∑ v : V, sqDist (H.degree v) D ≤ B := by omega
  have hM_le_B : (Multi2Paths H).card ≤ B := by omega
  have hsum_vd : ∑ v : V, VertDefect H D v ≤ 3 * B := by
    have := sum_vertDefect_le H D
    omega
  let BadVert := (Finset.univ : Finset V).filter (fun v => e₁ ^ 2 + 1 ≤ VertDefect H D v)
  have hBadVert_mul : BadVert.card * (e₁ ^ 2 + 1) ≤ 3 * B :=
    (card_filter_mul_le_sum Finset.univ (VertDefect H D) (e₁ ^ 2 + 1)).trans hsum_vd
  have hBadVert_card : 200 * BadVert.card ≤ 3 * D ^ 2 := by
    apply le_of_mul_le_mul_right' (c := e₁ ^ 2)
    calc (200 * BadVert.card) * (e₁ ^ 2 + 1)
        = 200 * (BadVert.card * (e₁ ^ 2 + 1)) := by ring
      _ ≤ 200 * (3 * B) := Nat.mul_le_mul_left _ hBadVert_mul
      _ = 3 * (200 * B) := by ring
      _ ≤ 3 * (D ^ 2 * e₁ ^ 2) := Nat.mul_le_mul_left _ hB
      _ = (3 * D ^ 2) * e₁ ^ 2 := by ring
  let B₁ (d₂ : V) : ℕ := (H.neighborFinset d₂ ∩ BadVert).card
  let B₂ (d₂ : V) : ℕ := ((Finset.univ : Finset V).filter (fun ℓ => e₁ + 1 ≤ (Multi2Slice H ℓ d₂).card)).card
  have hsum_B₁ : D * ∑ d₂ : V, B₁ d₂ ≤ 2 * D ^ 2 * BadVert.card + B :=
    (sum_card_neighborFinset_inter_le H D BadVert).trans (Nat.add_le_add_left hsq_le_B _)
  have hsum_B₁' : 200 * ∑ d₂ : V, B₁ d₂ ≤ 7 * D ^ 3 := by
    have hmul : D * (200 * ∑ d₂ : V, B₁ d₂) ≤ D * (7 * D ^ 3) := by
      calc D * (200 * ∑ d₂ : V, B₁ d₂)
          = 200 * (D * ∑ d₂ : V, B₁ d₂) := by ring
        _ ≤ 200 * (2 * D ^ 2 * BadVert.card + B) := Nat.mul_le_mul_left _ hsum_B₁
        _ = 2 * D ^ 2 * (200 * BadVert.card) + 200 * B := by ring
        _ ≤ 2 * D ^ 2 * (3 * D ^ 2) + D ^ 4 := Nat.add_le_add (Nat.mul_le_mul_left _ hBadVert_card) hB_le_D4
        _ = D * (7 * D ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hD_pos
  have hsum_B₂ : (∑ d₂ : V, B₂ d₂) * (e₁ + 1) ≤ (Multi2Paths H).card := by
    calc (∑ d₂ : V, B₂ d₂) * (e₁ + 1)
        = ∑ d₂ : V, B₂ d₂ * (e₁ + 1) := Finset.sum_mul _ _ _
      _ ≤ ∑ d₂ : V, ∑ ℓ : V, (Multi2Slice H ℓ d₂).card :=
          Finset.sum_le_sum (fun d₂ _ => card_filter_mul_le_sum Finset.univ (fun ℓ => (Multi2Slice H ℓ d₂).card) (e₁ + 1))
      _ = ∑ ℓ : V, ∑ d₂ : V, (Multi2Slice H ℓ d₂).card := Finset.sum_comm
      _ = (Multi2Paths H).card := sum_card_multi2Slice H
  have hsum_B₂' : 200 * ∑ d₂ : V, B₂ d₂ ≤ D ^ 3 := by
    have h1 : 200 * ∑ d₂ : V, B₂ d₂ ≤ D ^ 2 * e₁ := by
      apply le_of_mul_le_mul_right' (c := e₁)
      calc (200 * ∑ d₂ : V, B₂ d₂) * (e₁ + 1)
          = 200 * ((∑ d₂ : V, B₂ d₂) * (e₁ + 1)) := by ring
        _ ≤ 200 * B := Nat.mul_le_mul_left _ (hsum_B₂.trans hM_le_B)
        _ ≤ D ^ 2 * e₁ ^ 2 := hB
        _ = (D ^ 2 * e₁) * e₁ := by ring
    calc 200 * ∑ d₂ : V, B₂ d₂ ≤ D ^ 2 * e₁ := h1
      _ ≤ D ^ 2 * D := Nat.mul_le_mul_left _ he₁_le_D
      _ = D ^ 3 := by ring
  let BadD2 := (Finset.univ : Finset V).filter (fun d₂ => D / 4 ≤ B₁ d₂ + B₂ d₂)
  have hBadD2_mul : BadD2.card * (D / 4) ≤ ∑ d₂ : V, B₁ d₂ + ∑ d₂ : V, B₂ d₂ := by
    rw [← Finset.sum_add_distrib]
    exact card_filter_mul_le_sum Finset.univ (fun d₂ => B₁ d₂ + B₂ d₂) (D / 4)
  have hBadD2_card : 40 * BadD2.card ≤ 8 * D ^ 2 := by
    have h1 : 200 * (BadD2.card * (D / 4)) ≤ 8 * D ^ 3 := by
      have := Nat.mul_le_mul_left 200 hBadD2_mul
      omega
    have h2 : D ≤ 5 * (D / 4) := by omega
    have h3 : (40 * BadD2.card) * D ≤ (8 * D ^ 2) * D := by
      calc (40 * BadD2.card) * D ≤ 40 * BadD2.card * (5 * (D / 4)) := Nat.mul_le_mul_left _ h2
        _ = 200 * (BadD2.card * (D / 4)) := by ring
        _ ≤ 8 * D ^ 3 := h1
        _ = (8 * D ^ 2) * D := by ring
    exact Nat.le_of_mul_le_mul_right h3 hD_pos
  have hD2_pos : 1 ≤ D ^ 2 := by
    have : 1 ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hD_pos 2
    omega
  have hex_d2 : ∃ d₂ : V, d₂ ∉ BadVert ∧ d₂ ∉ BadD2 := by
    have hlt : (BadVert ∪ BadD2).card < (Finset.univ : Finset V).card := by
      have hu := Finset.card_union_le BadVert BadD2
      rw [Finset.card_univ, hcardV, ← hD_def]
      omega
    obtain ⟨d₂, _, hd₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_union, not_or] at hd₂
    exact ⟨d₂, hd₂.1, hd₂.2⟩
  rcases hex_d2 with ⟨d₂, hd₂_vert, hd₂_bad⟩
  have hd₂_vd : VertDefect H D d₂ ≤ e₁ ^ 2 := by
    simp only [BadVert, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hd₂_vert
    omega
  have hd₂_B12 : B₁ d₂ + B₂ d₂ < D / 4 := by
    simp only [BadD2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hd₂_bad
    exact hd₂_bad
  have hdeg_d2 := le_add_of_sqDist_le_sq ((sqDist_le_vertDefect H D d₂).trans hd₂_vd)
  let BadSlice := (Finset.univ : Finset V).filter (fun ℓ => e₁ + 1 ≤ (Multi2Slice H ℓ d₂).card)
  let BadMBranch := (Finset.univ : Finset V).filter (fun ℓ => (D / 8) * e₁ ^ 2 + 1 ≤ MBranchUnary H d₂ ℓ)
  have hBadMB_mul : BadMBranch.card * ((D / 8) * e₁ ^ 2 + 1) ≤ (Multi2Paths H).card :=
    (card_filter_mul_le_sum Finset.univ (MBranchUnary H d₂) ((D / 8) * e₁ ^ 2 + 1)).trans
      (sum_mBranchUnary_le H d₂)
  have hBadMB_card : BadMBranch.card ≤ D / 8 := by
    have h1 : D ≤ 9 * (D / 8) := by omega
    have h2 : D ^ 2 ≤ (9 * D) * (D / 8) := by
      calc D ^ 2 = D * D := sq D
        _ ≤ D * (9 * (D / 8)) := Nat.mul_le_mul_left _ h1
        _ = (9 * D) * (D / 8) := by ring
    have h3 : 200 * BadMBranch.card ≤ 9 * D := by
      apply le_of_mul_le_mul_right' (c := (D / 8) * e₁ ^ 2)
      calc (200 * BadMBranch.card) * ((D / 8) * e₁ ^ 2 + 1)
          = 200 * (BadMBranch.card * ((D / 8) * e₁ ^ 2 + 1)) := by ring
        _ ≤ 200 * B := Nat.mul_le_mul_left _ (hBadMB_mul.trans hM_le_B)
        _ ≤ D ^ 2 * e₁ ^ 2 := hB
        _ ≤ ((9 * D) * (D / 8)) * e₁ ^ 2 := Nat.mul_le_mul_right _ h2
        _ = (9 * D) * ((D / 8) * e₁ ^ 2) := by ring
    omega
  let GoodN := H.neighborFinset d₂ \ ((H.neighborFinset d₂ ∩ BadVert) ∪ BadSlice ∪ BadMBranch)
  have hGoodN_card : D / 4 + 3 ≤ GoodN.card := by
    have h1 := Finset.le_card_sdiff ((H.neighborFinset d₂ ∩ BadVert) ∪ BadSlice ∪ BadMBranch) (H.neighborFinset d₂)
    have h2 := Finset.card_union_le ((H.neighborFinset d₂ ∩ BadVert) ∪ BadSlice) BadMBranch
    have h3 := Finset.card_union_le (H.neighborFinset d₂ ∩ BadVert) BadSlice
    rw [card_neighborFinset_eq_degree] at h1
    have hB1_eq : (H.neighborFinset d₂ ∩ BadVert).card = B₁ d₂ := rfl
    have hB2_eq : BadSlice.card = B₂ d₂ := rfl
    dsimp only [GoodN]
    omega
  have hGoodN_prop : ∀ ℓ ∈ GoodN, IsGoodClawNeighbor H k e₁ d₂ ℓ := by
    intro ℓ hℓ
    have hmem := Finset.mem_sdiff.mp hℓ
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_inter, not_or, not_or] at hmem
    have hadj : H.Adj d₂ ℓ := (H.mem_neighborFinset d₂ ℓ).mp hmem.1
    have hnot_bv : ℓ ∉ BadVert := fun h => hmem.2.1.1 ⟨hmem.1, h⟩
    have hnot_bs : ℓ ∉ BadSlice := hmem.2.1.2
    have hnot_bmb : ℓ ∉ BadMBranch := hmem.2.2
    simp only [BadVert, BadSlice, BadMBranch, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_bv hnot_bs hnot_bmb
    dsimp only [D] at hnot_bv hnot_bmb
    exact ⟨hadj, by omega, by omega, by omega⟩
  exact false_of_good_claw_finset hfree hcardV hd₀ (by omega) he₁_d₀ hd₂_vd hGoodN_card hGoodN_prop

end GoodQuad

end Erdos713
