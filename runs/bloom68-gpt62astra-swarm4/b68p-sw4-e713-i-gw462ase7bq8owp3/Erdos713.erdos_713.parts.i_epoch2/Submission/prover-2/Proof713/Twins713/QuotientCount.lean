import Submission.Proof713.Twins713.QuotientCore

/-!
# Counting the flags lost by the full-block quotient

An asymmetric flag `(x,y)` is an edge for which `(f x,y)` is missing. A flag
in an incomplete block gives an asymmetric flag at one of three explicitly
specified positions. In particular, flags *within* a paired orbit need not be
paid for separately. The other losses are covered by the rows and columns of
the fixed vertices.
-/

namespace Erdos713.Twins
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- A finite set of pairs specified by its rows. -/
private def rows {α β : Type*} (s : Finset α) (r : α → Finset β) : Finset (α × β) :=
  (s.sigma r).map (Equiv.sigmaEquivProd α β).toEmbedding

private theorem mem_rows {α β : Type*} {s : Finset α} {r : α → Finset β} {x : α} {y : β} :
    (x,y) ∈ rows s r ↔ x ∈ s ∧ y ∈ r x := mem_map_equiv.trans mem_sigma

private theorem card_rows {α β : Type*} (s : Finset α) (r : α → Finset β) :
    #(rows s r) = ∑ x ∈ s, #(r x) := by rw [rows, card_map, card_sigma]

private theorem card_le_three {α : Type*} [DecidableEq α] {s a b c : Finset α}
    (h : s ⊆ a ∪ b ∪ c) : #s ≤ #a + #b + #c :=
  (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

variable {V : Type*} [Fintype V]

/-- Neighbors of `x` which are missing from the row of its partner. -/
def asymmetricNeighbors (G : SimpleGraph V) (f : V → V) (x : V) : Finset V :=
  univ.filter fun y ↦ G.Adj x y ∧ ¬ G.Adj (f x) y

@[simp] theorem mem_asymmetricNeighbors {G : SimpleGraph V} {f : V → V} {x y : V} :
    y ∈ asymmetricNeighbors G f x ↔ G.Adj x y ∧ ¬ G.Adj (f x) y := by
  simp [asymmetricNeighbors]

theorem card_asymmetricNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V) (x : V) :
    #(asymmetricNeighbors G f x) = G.degree x - cg G x (f x) := by
  classical
  have hs : cn G x (f x) ⊆ G.neighborFinset x := fun y hy ↦
    (G.mem_neighborFinset x y).mpr (mem_cn.mp hy).1
  have heq : asymmetricNeighbors G f x = G.neighborFinset x \ cn G x (f x) := by
    ext y
    simp only [mem_asymmetricNeighbors, mem_sdiff, mem_neighborFinset, mem_cn]
    tauto
  rw [heq, card_sdiff_of_subset hs, card_neighborFinset_eq_degree, cg]

/-- Per-vertex deficiency. At fixed vertices it is zero, even when `t > D`. -/
theorem card_asymmetricNeighbors_le (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V)
    (t D : ℕ) (ht : ∀ x, f x ≠ x → t ≤ cg G x (f x)) (hd : ∀ x, G.degree x ≤ D) (x : V) :
    #(asymmetricNeighbors G f x) ≤ D - t := by
  rw [card_asymmetricNeighbors]
  by_cases h : f x = x
  · rw [h, cg_self_eq_degree, Nat.sub_self]; exact Nat.zero_le _
  · have hcg := ht x h
    have hdeg := hd x
    omega

/-- All ordered asymmetric flags, indexed by their first vertex. -/
def asymmetricFlags (G : SimpleGraph V) (f : V → V) : Finset (V × V) :=
  rows univ (asymmetricNeighbors G f)

@[simp] theorem mem_asymmetricFlags {G : SimpleGraph V} {f : V → V} {x y : V} :
    (x,y) ∈ asymmetricFlags G f ↔ G.Adj x y ∧ ¬ G.Adj (f x) y := by
  simp [asymmetricFlags, mem_rows]

theorem card_asymmetricFlags (G : SimpleGraph V) (f : V → V) :
    #(asymmetricFlags G f) = ∑ x, #(asymmetricNeighbors G f x) := card_rows _ _

theorem card_asymmetricFlags_le (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V)
    (t D : ℕ) (ht : ∀ x, f x ≠ x → t ≤ cg G x (f x)) (hd : ∀ x, G.degree x ≤ D) :
    #(asymmetricFlags G f) ≤ Fintype.card V * (D - t) := by
  calc
    _ = ∑ x, #(asymmetricNeighbors G f x) := card_asymmetricFlags G f
    _ ≤ ∑ _x : V, (D - t) := sum_le_sum fun x _ ↦ card_asymmetricNeighbors_le G f t D ht hd x
    _ = _ := by simp

/-- Flags going to the other vertex of the same pair. -/
def partnerFlags (G : SimpleGraph V) (f : V → V) : Finset (V × V) :=
  (flags G).filter fun p ↦ p.2 = f p.1

theorem card_partnerFlags_le (G : SimpleGraph V) (f : V → V) :
    #(partnerFlags G f) ≤ Fintype.card V := by
  classical
  have hs : partnerFlags G f ⊆ univ.image (fun x ↦ (x, f x)) := by
    rintro ⟨x,y⟩ h
    exact mem_image.mpr ⟨x, mem_univ _, Prod.ext rfl (mem_filter.mp h).2.symm⟩
  exact (card_le_card hs).trans (card_image_le.trans card_univ.le)

/-- An edge within a pair is already asymmetric: the missing corner is a loop. -/
theorem partnerFlags_subset_asymmetricFlags (G : SimpleGraph V) (f : V → V) :
    partnerFlags G f ⊆ asymmetricFlags G f := by
  rintro ⟨x,y⟩ h
  obtain ⟨hxy, hy⟩ := mem_filter.mp h
  change y = f x at hy
  exact mem_asymmetricFlags.mpr ⟨mem_flags.mp hxy, hy ▸ G.loopless.irrefl _⟩

/-- Flags which do not belong to a complete partner block. -/
def incompleteFlags (G : SimpleGraph V) (f : V → V) : Finset (V × V) :=
  (flags G).filter fun p ↦ ¬ (G.Adj (f p.1) p.2 ∧ G.Adj p.1 (f p.2) ∧ G.Adj (f p.1) (f p.2))

@[simp] theorem mem_incompleteFlags {G : SimpleGraph V} {f : V → V} {x y : V} :
    (x,y) ∈ incompleteFlags G f ↔ G.Adj x y ∧
      ¬ (G.Adj (f x) y ∧ G.Adj x (f y) ∧ G.Adj (f x) (f y)) := by
  simp only [incompleteFlags, mem_filter, mem_flags]

/-- A missing first or second corner gives an immediate charge. If only the
opposite corner is missing, use the edge `(y, f x)` for the charge instead. -/
theorem incompleteFlag_asymmetric {G : SimpleGraph V} {f : V → V} {x y : V}
    (h : (x,y) ∈ incompleteFlags G f) : (x,y) ∈ asymmetricFlags G f ∨
      (y,x) ∈ asymmetricFlags G f ∨ (y,f x) ∈ asymmetricFlags G f := by
  obtain ⟨hxy, hbad⟩ := mem_incompleteFlags.mp h
  by_cases h₁ : G.Adj (f x) y
  · by_cases h₂ : G.Adj x (f y)
    · exact Or.inr (Or.inr (mem_asymmetricFlags.mpr ⟨h₁.symm, fun h₃ ↦ hbad ⟨h₁,h₂,h₃.symm⟩⟩))
    · exact Or.inr (Or.inl (mem_asymmetricFlags.mpr ⟨hxy.symm, fun h ↦ h₂ h.symm⟩))
  · exact Or.inl (mem_asymmetricFlags.mpr ⟨hxy, h₁⟩)

/-- Three possible inverse charges per asymmetric flag suffice for *all*
flag losses from incomplete blocks. -/
theorem card_incompleteFlags_le (G : SimpleGraph V) (f : V → V) (hf : Function.Involutive f) :
    #(incompleteFlags G f) ≤ 3 * #(asymmetricFlags G f) := by
  classical
  let A := asymmetricFlags G f
  let turn (p : V × V) := (f p.2, p.1)
  have hc : incompleteFlags G f ⊆ A ∪ A.image Prod.swap ∪ A.image turn := by
    rintro ⟨x,y⟩ h
    simp only [mem_union]
    rcases incompleteFlag_asymmetric h with h₀ | h₁ | h₂
    · exact Or.inl (Or.inl h₀)
    · exact Or.inl (Or.inr (mem_image.mpr ⟨(y,x), h₁, rfl⟩))
    · exact Or.inr (mem_image.mpr ⟨(y,f x), h₂, Prod.ext (hf x) rfl⟩)
  have h₀ := card_le_three hc
  have h₁ : #(A.image Prod.swap) ≤ #A := card_image_le
  have h₂ : #(A.image turn) ≤ #A := card_image_le
  change _ ≤ 3 * #A
  omega

variable [LinearOrder V]

private def liftFlag (f : V → V) (p : (Rep f × Rep f) × (Fin 2 × Fin 2)) : V × V :=
  (lift f (p.1.1,p.2.1), lift f (p.1.2,p.2.2))

omit [Fintype V] in
private theorem liftFlag_injective (f : V → V) (hf : Function.Involutive f) :
    Function.Injective (liftFlag f) := by
  rintro ⟨⟨a,b⟩,⟨i,j⟩⟩ ⟨⟨c,d⟩,⟨k,l⟩⟩ h
  have h₁ : (a,i) = (c,k) := lift_injective f hf (congrArg Prod.fst h)
  have h₂ : (b,j) = (d,l) := lift_injective f hf (congrArg Prod.snd h)
  cases h₁; cases h₂; rfl

/-- The lifted quotient flags, as a finset of actual flags upstairs. -/
def liftedFlags (G : SimpleGraph V) (f : V → V) : Finset (V × V) :=
  ((flags (quotientGraph G f)) ×ˢ (univ : Finset (Fin 2 × Fin 2))).image (liftFlag f)

theorem card_liftedFlags (G : SimpleGraph V) (f : V → V) (hf : Function.Involutive f) :
    #(liftedFlags G f) = 4 * #(flags (quotientGraph G f)) := by
  rw [liftedFlags, card_image_of_injective _ (liftFlag_injective f hf), card_product]
  simp [Nat.mul_comm]

theorem liftedFlags_subset_flags (G : SimpleGraph V) (f : V → V) : liftedFlags G f ⊆ flags G := by
  rintro _ hp
  obtain ⟨⟨⟨a,b⟩,⟨i,j⟩⟩, h, rfl⟩ := mem_image.mp hp
  exact mem_flags.mpr ((mem_flags.mp (mem_product.mp h).1).2 i j)

/-- A complete block with nonfixed endpoints is one of the lifted quotient
blocks. Its representatives are necessarily different, since `G` is loopless. -/
theorem mem_liftedFlags_of_full {G : SimpleGraph V} {f : V → V} (hf : Function.Involutive f)
    {x y : V} (hx : f x ≠ x) (hy : f y ≠ y) (hxy : G.Adj x y) (h₁ : G.Adj (f x) y)
    (h₂ : G.Adj x (f y)) (h₃ : G.Adj (f x) (f y)) : (x,y) ∈ liftedFlags G f := by
  obtain ⟨⟨a,i⟩, ha⟩ := (exists_lift_iff f hf x).mpr hx
  obtain ⟨⟨b,j⟩, hb⟩ := (exists_lift_iff f hf y).mpr hy
  have hall (k l : Fin 2) : G.Adj (lift f (a,k)) (lift f (b,l)) := by
    have hak := lift_eq_or_partner f hf a i k
    have hbl := lift_eq_or_partner f hf b j l
    rw [ha] at hak
    rw [hb] at hbl
    rcases hak with e | e <;> rcases hbl with e' | e' <;> rw [e,e'] <;> assumption
  have hne : a ≠ b := by
    rintro rfl
    exact G.loopless.irrefl _ (hall 0 0)
  exact mem_image.mpr ⟨((a,b),(i,j)), mk_mem_product (mem_flags.mpr ⟨hne,hall⟩) (mem_univ _),
    Prod.ext ha hb⟩

/-- Flag loss before substituting any degree or codegree estimates. The two
fixed-point terms account for both orientations of a flag. -/
theorem quotient_flags_le_errors (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V)
    (hf : Function.Involutive f) :
    #(flags G) ≤ 4 * #(flags (quotientGraph G f)) + 2 * (∑ x ∈ fixedPoints f, G.degree x) +
      3 * #(asymmetricFlags G f) := by
  classical
  let F := rows (fixedPoints f) (fun x ↦ G.neighborFinset x)
  have hF {x y : V} (hx : f x = x) (hxy : G.Adj x y) : (x,y) ∈ F :=
    mem_rows.mpr ⟨by simpa [fixedPoints] using hx, (G.mem_neighborFinset x y).mpr hxy⟩
  have cover : flags G ⊆ F ∪ F.image Prod.swap ∪ liftedFlags G f ∪ incompleteFlags G f := by
    rintro ⟨x,y⟩ hp
    have hxy := mem_flags.mp hp
    simp only [mem_union]
    by_cases hx : f x = x
    · exact Or.inl (Or.inl (Or.inl (hF hx hxy)))
    by_cases hy : f y = y
    · exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨(y,x), hF hy hxy.symm, rfl⟩)))
    by_cases hc : G.Adj (f x) y ∧ G.Adj x (f y) ∧ G.Adj (f x) (f y)
    · exact Or.inl (Or.inr (mem_liftedFlags_of_full hf hx hy hxy hc.1 hc.2.1 hc.2.2))
    · exact Or.inr (mem_incompleteFlags.mpr ⟨hxy,hc⟩)
  have hcover := card_le_three cover
  have hu := card_union_le F (F.image Prod.swap)
  have hswap : #(F.image Prod.swap) ≤ #F := card_image_le
  have hrows : #F = ∑ x ∈ fixedPoints f, G.degree x := by
    simp only [F, card_rows, card_neighborFinset_eq_degree]
  have hlift := card_liftedFlags G f hf
  have hbad := card_incompleteFlags_le G f hf
  omega

/-- The explicit error bound. Within-pair flags are already included in the
asymmetric charge, so there is no need for an additional `+ Fintype.card V`. -/
theorem quotient_flags_le (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V)
    (hf : Function.Involutive f) (t D : ℕ) (ht : ∀ x, f x ≠ x → t ≤ cg G x (f x))
    (hd : ∀ x, G.degree x ≤ D) :
    #(flags G) ≤ 4 * #(flags (quotientGraph G f)) + 2 * (#(fixedPoints f) * D) +
      3 * (Fintype.card V * (D - t)) := by
  have hfixed : (∑ x ∈ fixedPoints f, G.degree x) ≤ #(fixedPoints f) * D := by
    calc
      _ ≤ ∑ _x ∈ fixedPoints f, D := sum_le_sum fun x _ ↦ hd x
      _ = _ := by simp
  have hbad := card_asymmetricFlags_le G f t D ht hd
  have h := quotient_flags_le_errors G f hf
  omega

end
end Erdos713.Twins
