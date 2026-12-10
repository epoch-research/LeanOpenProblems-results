import Submission.HeavyBase713
import Submission.HeavyCount713
import Submission.HeavyQuotientFlags713
import Mathlib.Data.Finset.SymmDiff

/-! Finite sums on rectangles of ordered pairs, including within a single class.
No assumption that the parts exhaust the host. -/
namespace HeavyTag713.Rounding
open SimpleGraph Finset
open scoped Classical symmDiff
variable {V C : Type*}

/-- An ordered rectangular sum. -/
def box {X Y : Type*} (A : Finset X) (B : Finset Y) (f : X → Y → ℝ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, f x y

theorem box_mono {X Y : Type*} (A : Finset X) (B : Finset Y) {f g : X → Y → ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ B, f x y ≤ g x y) : box A B f ≤ box A B g :=
  sum_le_sum fun x hx => sum_le_sum (h x hx)

theorem box_nonneg {X Y : Type*} (A : Finset X) (B : Finset Y) {f : X → Y → ℝ}
    (h : ∀ x y, 0 ≤ f x y) : 0 ≤ box A B f := sum_nonneg fun x _ => sum_nonneg fun y _ => h x y

theorem box_add {X Y : Type*} (A : Finset X) (B : Finset Y) (f g : X → Y → ℝ) :
    box A B (fun x y => f x y + g x y) = box A B f + box A B g := by simp only [box,sum_add_distrib]

theorem box_sub {X Y : Type*} (A : Finset X) (B : Finset Y) (f g : X → Y → ℝ) :
    box A B (fun x y => f x y - g x y) = box A B f - box A B g := by simp only [box,sum_sub_distrib]

theorem box_mul_left {X Y : Type*} (A : Finset X) (B : Finset Y) (a : ℝ) (f : X → Y → ℝ) :
    box A B (fun x y => a*f x y) = a*box A B f := by simp only [box,mul_sum]

theorem box_mul_right {X Y : Type*} (A : Finset X) (B : Finset Y) (f : X → Y → ℝ) (a : ℝ) :
    box A B (fun x y => f x y*a) = box A B f*a := by simp only [box,sum_mul]

theorem box_const {X Y : Type*} (A : Finset X) (B : Finset Y) (a : ℝ) :
    box A B (fun _ _ => a) = A.card*(B.card:ℝ)*a := by simp [box,mul_assoc]

theorem box_swap {X Y : Type*} (A : Finset X) (B : Finset Y) (f : X → Y → ℝ) :
    box A B f = box B A (fun y x => f x y) := sum_comm

/-- Real 0/1 adjacency and the ordered present-flag mass. -/
noncomputable def flag (G : SimpleGraph V) (x y : V) : ℝ := Core.bit (G.Adj x y)
noncomputable def block (G : SimpleGraph V) (A B : Finset V) := box A B (flag G)

theorem flag_comm (G : SimpleGraph V) (x y : V) : flag G x y = flag G y x := by
  simp only [flag,G.adj_comm (u := x) (v := y)]

theorem flag_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ flag G x y := Nat.cast_nonneg _
theorem flag_le_one (G : SimpleGraph V) (x y : V) : flag G x y ≤ 1 := by
  by_cases h : G.Adj x y <;> simp [flag,Core.bit,h]

theorem block_nonneg (G : SimpleGraph V) (A B : Finset V) : 0 ≤ block G A B :=
  box_nonneg A B (flag_nonneg G)

theorem block_le (G : SimpleGraph V) (A B : Finset V) : block G A B ≤ A.card*(B.card:ℝ) :=
  (box_mono A B (g := fun _ _ => 1) (fun x _ y _ => flag_le_one G x y)).trans_eq
    (by simp [box_const])

theorem block_comm (G : SimpleGraph V) (A B : Finset V) : block G A B = block G B A := by
  rw [block,box_swap]; unfold block; congr 1; funext x y; exact flag_comm G y x

theorem block_eq_interedges (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    block G A B = ((G.interedges A B).card : ℝ) := by
  classical
  rw [G.interedges_def,card_filter,sum_product]
  simp [block,box,flag,Core.bit]

theorem sum_flag_degree [Fintype V] (G : SimpleGraph V) (x : V) :
    (∑ y, flag G x y) = (G.degree x : ℝ) := by
  simp only [flag,← Nat.cast_sum,Core.bit_degree]

theorem block_univ [Fintype V] (G : SimpleGraph V) :
    block G univ univ = 2*(G.edgeFinset.card : ℝ) := by
  simp only [block,box,sum_flag_degree,← Nat.cast_sum,sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]

/-- The class graph excludes the diagonal even in a complete within-class block. -/
noncomputable def denseQuotient (G : SimpleGraph V) (part : C → Finset V) (τ : ℝ) : SimpleGraph C where
  Adj i j := i ≠ j ∧ (1-τ)*(part i).card*(part j).card ≤ block G (part i) (part j)
  symm := ⟨fun i j h => ⟨h.1.symm,by rw [mul_right_comm,block_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem denseQuotient_adj (G : SimpleGraph V) (part : C → Finset V) (τ : ℝ) (i j : C) :
    (denseQuotient G part τ).Adj i j ↔ i ≠ j ∧ (1-τ)*(part i).card*(part j).card ≤ block G (part i) (part j) := Iff.rfl

theorem denseQuotient_missing (G : SimpleGraph V) (part : C → Finset V) {τ : ℝ} {i j : C}
    (e : (denseQuotient G part τ).Adj i j) :
    (missingFlags G (part i) (part j) : ℝ) ≤ τ*(part i).card*(part j).card := by
  apply (missingFlags_le_iff ..).mpr
  rw [← block_eq_interedges]; exact e.2

/-- In nonempty parts the cleared integer threshold is exactly the usual
mathlib rational edge density (with any supplied adjacency decider). -/
theorem denseQuotient_adj_iff_density (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : C → Finset V) (τ : ℝ) (i j : C) (hi : (part i).Nonempty) (hj : (part j).Nonempty) :
    (denseQuotient G part τ).Adj i j ↔ i ≠ j ∧ 1-τ ≤ (G.edgeDensity (part i) (part j) : ℝ) := by
  have hpos : 0 < ((part i).card:ℝ)*(part j).card :=
    mul_pos (by exact_mod_cast hi.card_pos) (by exact_mod_cast hj.card_pos)
  rw [denseQuotient_adj,block_eq_interedges,G.edgeDensity_def]
  push_cast
  rw [le_div_iff₀ hpos,mul_assoc]

section Parts
variable [Fintype C] (part : C → Finset V)
variable (hd : ∀ i j, i ≠ j → Disjoint (part i) (part j))
include hd

theorem sum_parts (f : V → ℝ) : (∑ i, ∑ x ∈ part i, f x) = ∑ x ∈ univ.biUnion part, f x :=
  (sum_biUnion (fun i _ j _ hij => hd i j hij)).symm

theorem sum_sizes : (∑ i, ((part i).card : ℝ)) = ((univ.biUnion part).card : ℝ) := by
  rw [card_biUnion (fun i _ j _ hij => hd i j hij), Nat.cast_sum]

theorem sum_parts_le [Fintype V] (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i, ∑ x ∈ part i, f x) ≤ ∑ x, f x := by
  rw [sum_parts part hd]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hf x

theorem box_parts (f : V → V → ℝ) :
    (∑ i, ∑ j, box (part i) (part j) f) = box (univ.biUnion part) (univ.biUnion part) f := by
  unfold box
  calc
    _ = ∑ i, ∑ x ∈ part i, ∑ j, ∑ y ∈ part j, f x y := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [sum_parts part hd]

theorem box_parts_le [Fintype V] (f : V → V → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    (∑ i, ∑ j, box (part i) (part j) f) ≤ box univ univ f := by
  rw [box_parts part hd]
  dsimp only [box]
  exact (sum_le_sum (fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hf x y))).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sum_nonneg fun y _ => hf x y)
end Parts
end HeavyTag713.Rounding
