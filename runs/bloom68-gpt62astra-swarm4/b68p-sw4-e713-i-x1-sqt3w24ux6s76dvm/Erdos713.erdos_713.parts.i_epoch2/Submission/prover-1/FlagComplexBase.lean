import Submission.FlagWalkDefs

/-! # Counting and normalization for finite square pruning

All graphs here are ordinary (not necessarily bipartite). Both coordinates of an
oriented edge are labels from the same type. Both diagonals in `lowSquares` are
ordered: there are eight tuples for each ordinary contributing square.
-/

namespace FlagComplex
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- All directed edges, viewed as (point,line) flags. -/
noncomputable def flags (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter (fun x => G.Adj x.1 x.2)

@[simp] theorem mem_flags {G : SimpleGraph V} {x : V × V} : x ∈ flags G ↔ G.Adj x.1 x.2 := by
  simp [flags]

noncomputable def nb (G : SimpleGraph V) (x : V) : Finset V := G.neighborFinset x
noncomputable def co (G : SimpleGraph V) (x z : V) : Finset V := nb G x ∩ nb G z
noncomputable def cd (G : SimpleGraph V) (x z : V) : ℕ := (co G x z).card
noncomputable def mass (G : SimpleGraph V) : ℕ := ∑ x, (nb G x).card

@[simp] theorem mem_co {G : SimpleGraph V} {x z v : V} :
    v ∈ co G x z ↔ G.Adj x v ∧ G.Adj z v := by simp [co, nb]

theorem cd_comm (G : SimpleGraph V) (x z : V) : cd G x z = cd G z x := by
  simp [cd, co, inter_comm]

theorem card_flags (G : SimpleGraph V) : (flags G).card = mass G := by
  have he (x : V) : nb G x = univ.filter (G.Adj x) := by ext y; simp [nb]
  simp only [flags, mass, he, card_filter, Fintype.sum_prod_type]

theorem mass_eq_twice_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    mass G = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [nb]

/-- Surviving common line labels of two point labels in a slice of oriented flags. -/
noncomputable def supporters (S : Finset (V × V)) (x z : V) : Finset V :=
  univ.filter (fun v => (x,v) ∈ S ∧ (z,v) ∈ S)

@[simp] theorem mem_supporters {S : Finset (V × V)} {x z v : V} :
    v ∈ supporters S x z ↔ (x,v) ∈ S ∧ (z,v) ∈ S := by simp [supporters]

theorem supporters_comm (S : Finset (V × V)) (x z : V) :
    supporters S x z = supporters S z x := by ext v; simp [and_comm]

@[simp] theorem supporters_flags (G : SimpleGraph V) (x z : V) :
    supporters (flags G) x z = co G x z := by ext v; simp

/-- Sum of codegrees over *ordered distinct* high point pairs. -/
noncomputable def heavySum (G : SimpleGraph V) (L : ℕ) : ℕ :=
  ∑ x, ∑ z, if x ≠ z ∧ L ≤ cd G x z then cd G x z else 0

/-- Ordered squares with both diagonals distinct and of codegree strictly below `L`. -/
noncomputable def lowSquares (G : SimpleGraph V) (L : ℕ) : ℕ :=
  ∑ x, ∑ z, if x ≠ z ∧ cd G x z < L then
    ∑ v ∈ co G x z, ((co G x z).filter (fun w => w ≠ v ∧ cd G v w < L)).card else 0

/-- A deletion potential. Losing a bad flag costs at most `budget` in `P`.
A strict initial surplus forces a nonempty slice where every flag is good. -/
theorem exists_pruned {α : Type*} [DecidableEq α] (S₀ : Finset α) (P : Finset α → ℕ)
    (good : Finset α → α → Prop) (budget : ℕ) (empty : P ∅ = 0)
    (loss : ∀ S ⊆ S₀, ∀ x ∈ S, ¬good S x → P S ≤ P (S.erase x) + budget)
    (surplus : S₀.card * budget < P S₀) :
    ∃ S ⊆ S₀, S.Nonempty ∧ ∀ x ∈ S, good S x := by
  suffices aux : ∀ S ⊆ S₀, S.card * budget < P S →
      ∃ T ⊆ S, T.Nonempty ∧ ∀ x ∈ T, good T x by exact aux S₀ Subset.rfl surplus
  intro S
  induction S using Finset.strongInductionOn
  case _ S ih =>
    intro hS hP
    by_cases hall : ∀ x ∈ S, good S x
    · refine ⟨S, Subset.rfl, ?_, hall⟩
      by_contra! he
      simp [he, empty] at hP
    · push Not at hall
      obtain ⟨x,hx,hbad⟩ := hall
      have hcost := loss S hS x hx hbad
      have hcard := congrArg (· * budget) (card_erase_add_one hx)
      rw [Nat.add_mul, Nat.one_mul] at hcard
      obtain ⟨T,hT,ht,hg⟩ := ih _ (erase_ssubset hx) ((erase_subset ..).trans hS) (by omega)
      exact ⟨T, hT.trans (erase_subset ..), ht, hg⟩

/-- Abstract normalization of a symmetric square flux. The two target-coordinate marginals
are allowed to overlap (the ambient graph need not have specified shores). -/
theorem exists_diffuse_of_flux (G : SimpleGraph V) (S : Finset (V × V))
    (hS : S ⊆ flags G) (hne : S.Nonempty) (w : (V × V) → (V × V) → ℝ)
    (d : (V × V) → ℝ) (p : ℝ) (hn : ∀ x y, 0 ≤ w x y)
    (hsym : ∀ x y, w x y = w y x) (hpos : ∀ x ∈ S, 0 < d x)
    (hd : ∀ x ∈ S, ∑ y, w x y = d x)
    (hsupp : ∀ x ∈ S, ∀ y, 0 < w x y →
      y ∈ S ∧ (x.1,y.2) ∈ S ∧ (y.1,x.2) ∈ S)
    (hhit : ∀ x ∈ S, ∀ z, (∑ u, w x (z,u)) + (∑ a, w x (a,z)) ≤ p * d x) :
    ∃ C : FlagWalk.Complex G, C.flags = S ∧ C.diffuse p := by
  let total := ∑ x ∈ S, d x
  have ht : 0 < total := sum_pos hpos hne
  have hsum (x : ↥S) : ∑ y : ↥S, w x.val y.val = d x.val := by
    rw [sum_coe_sort]
    exact (sum_subset (subset_univ S) fun y _ hy => le_antisymm
      (not_lt.mp fun h => hy (hsupp _ x.2 _ h).1) (hn _ _)).trans (hd _ x.2)
  let C : FlagWalk.Complex G := {
    flags := S
    inc := fun _ hx => mem_flags.mp (hS hx)
    K := fun x y => w x.val y.val / d x.val
    pi := fun x => d x.val / total
    K_nonneg := fun x y => div_nonneg (hn _ _) (hpos _ x.2).le
    pi_nonneg := fun x => div_nonneg (hpos _ x.2).le ht.le
    row_sum := fun x => by rw [← sum_div, hsum, div_self (hpos _ x.2).ne']
    pi_sum := by rw [← sum_div, sum_coe_sort]; exact div_self ht.ne'
    balance := fun x y => by
      rw [hsym x.val y.val]
      field_simp [ht.ne', (hpos _ x.2).ne', (hpos _ y.2).ne']
    cross := fun x y h => (hsupp _ x.2 _ ((div_pos_iff_of_pos_right (hpos _ x.2)).mp h)).2 }
  refine ⟨C, rfl, ?_⟩
  intro x z
  change (∑ y ∈ univ.filter (fun y : ↥S => y.val.1 = z ∨ y.val.2 = z), w x.val y.val / d x.val) ≤ p
  rw [← sum_div, div_le_iff₀ (hpos _ x.2), sum_filter]
  let f (y : V × V) := if y.1 = z ∨ y.2 = z then w x.val y else 0
  change ∑ y : ↥S, f y.val ≤ _
  rw [sum_coe_sort]
  calc
    _ ≤ ∑ y, f y := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
      dsimp [f]; split <;> simp [hn]
    _ ≤ ∑ y : V × V, ((if y.1 = z then w x.val y else 0) +
        (if y.2 = z then w x.val y else 0)) := sum_le_sum fun y _ => by
      by_cases h : y.1 = z <;> by_cases h' : y.2 = z <;> simp [f,h,h',hn]
    _ = _ := by
      rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_comm (f := fun a b => if a = z then w x.val (a,b) else 0)]
      simp
    _ ≤ p * d x.val := hhit _ x.2 z

end FlagComplex
