import Submission.Count

/-! Real-valued finite sums on arbitrary ordered blocks (also on the diagonal). -/
namespace E713.Quotient
open Finset Gate SimpleGraph
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]

def entry (G : SimpleGraph X) (x y : X) : ℝ := if G.Adj x y then 1 else 0

theorem entry_symm (G : SimpleGraph X) (x y : X) : entry G x y = entry G y x := by simp [entry,G.adj_comm]
@[simp] theorem entry_nonneg (G : SimpleGraph X) (x y : X) : 0 ≤ entry G x y := by dsimp [entry]; split <;> norm_num
@[simp] theorem entry_le_one (G : SimpleGraph X) (x y : X) : entry G x y ≤ 1 := by dsimp [entry]; split <;> norm_num

def mass (A B : Finset X) (f : X → X → ℝ) := ∑ x ∈ A, ∑ y ∈ B, f x y

theorem mass_swap (A B : Finset X) (f : X → X → ℝ) : mass A B f = mass B A (fun y x => f x y) := sum_comm

theorem mass_mono (A B : Finset X) {f g : X → X → ℝ} (h : ∀ x ∈ A, ∀ y ∈ B, f x y ≤ g x y) :
    mass A B f ≤ mass A B g := sum_le_sum fun x hx => sum_le_sum (h x hx)

theorem mass_nonneg (A B : Finset X) {f : X → X → ℝ} (h : ∀ x y, 0 ≤ f x y) : 0 ≤ mass A B f :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => h x y

theorem mass_const (A B : Finset X) (c : ℝ) : mass A B (fun _ _ => c) = A.card * B.card * c := by simp [mass]; ring

theorem edges_nb (G : SimpleGraph X) (x : X) : ∑ y, entry G x y = (nb G x).card := by
  simp [entry,nb]

theorem all_edges (G : SimpleGraph X) : mass univ univ (entry G) = arcs G := by simp [mass,arcs,edges_nb]

def miss (G : SimpleGraph X) (A B : Finset X) := mass A B (fun x y => 1 - entry G x y)

theorem miss_symm (G : SimpleGraph X) (A B : Finset X) : miss G A B = miss G B A := by
  unfold miss; rw [mass_swap]; simp only [entry_symm G _ _]

def Dense (G : SimpleGraph X) (A B : Finset X) := 1000000 * miss G A B ≤ A.card * (B.card : ℝ)

theorem dense_comm (G : SimpleGraph X) (A B : Finset X) : Dense G A B ↔ Dense G B A := by
  unfold Dense; rw [miss_symm, mul_comm (A.card : ℝ)]

def blockGraph (G : SimpleGraph X) (C : I → Finset X) : SimpleGraph I where
  Adj i j := i ≠ j ∧ Dense G (C i) (C j)
  symm := ⟨fun i j h => ⟨h.1.symm, (dense_comm G _ _).mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def joint (G : SimpleGraph X) (A : Finset X) := univ.filter (fun y => ∀ x ∈ A, G.Adj x y)

def cover (C : I → Finset X) := univ.biUnion C

theorem sum_cover (C : I → Finset X) (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (f : X → ℝ) : ∑ x ∈ cover C, f x = ∑ i, ∑ x ∈ C i, f x :=
  sum_biUnion (fun i _ j _ hij => dis i j hij)

theorem card_cover (C : I → Finset X) (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    ∑ i, ((C i).card : ℝ) = (cover C).card := by simpa using (sum_cover C dis (fun _ => 1)).symm

theorem blocks_cover (C : I → Finset X) (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (f : X → X → ℝ) : ∑ i, ∑ j, mass (C i) (C j) f = mass (cover C) (cover C) f := by
  unfold mass; rw [sum_cover C dis]; apply sum_congr rfl; intro i _
  rw [sum_comm]; exact sum_congr rfl fun x _ => (sum_cover C dis _).symm

def d0 (k n : ℕ) := Real.sqrt ((r k : ℝ)*n)

/-- Inputs are on the original graph; sizes and degrees are not rounded. The uncovered
set is measured by its actual cardinality. No quotient density assumption is an input. -/
structure Input {k n N : ℕ} (G : SimpleGraph (Fin n)) (C : Fin N → Finset (Fin n)) (η : ℝ) : Prop where
  free : ¬ graph k ⊑ G
  dis : ∀ i j, i ≠ j → Disjoint (C i) (C j)
  lo : ∀ i, (1-η)*r k ≤ ((C i).card : ℝ)
  hi : ∀ i, ((C i).card : ℝ) ≤ (1+η)*r k
  outside : ((univ \ cover C).card : ℝ) ≤ η*n
  close : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ((symmDiff (nb G x) (nb G y)).card : ℝ) ≤ η*d0 k n
  degree : ∀ x, ((nb G x).card : ℝ) ≤ (1+η)*d0 k n
  many : (1-η)*n*d0 k n ≤ arcs G
  supply : ∀ i, h k < (joint G (C i)).card
  light : (tail G (cap k) : ℝ) ≤ η*(n:ℝ)^2

end
end E713.Quotient
