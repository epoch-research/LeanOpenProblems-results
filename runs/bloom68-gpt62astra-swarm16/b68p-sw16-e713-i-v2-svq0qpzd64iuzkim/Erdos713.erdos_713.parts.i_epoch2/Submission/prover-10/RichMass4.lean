import FormalConjecturesUtil

/-! # Mass of five-walks with two common neighbors on each arm
At each end `a` of an oriented pivot edge, choose a leader `A` different from `a`
and one of at least two common neighbors. The total weight at `a` is `mass J a`.
Valid five-walk mass sums the products of the two endpoint masses over pivots.
All counts concern walks, not paths: no bipartition or arm disjointness is assumed.
-/
namespace E713.RichMass
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj]

/-- All common neighbors of `A,a`. -/
noncomputable def raw (A a : V) : Finset V := (J.neighborFinset a).filter (J.Adj A)

@[simp] theorem mem_raw {A a x : V} : x ∈ raw J A a ↔ J.Adj A x ∧ J.Adj a x := by
  simp [raw, and_comm]

/-- Valid witnesses on an arm. -/
noncomputable def bag (A a : V) : Finset V :=
  if A ≠ a ∧ 2 ≤ (raw J A a).card then raw J A a else ∅

/-- Valid witness count on one arm. -/
noncomputable def sigma (A a : V) : ℕ := (bag J A a).card

/-- Valid rooted arms at `a`. -/
noncomputable def mass (a : V) : ℕ := ∑ A, sigma J A a

theorem bag_subset_raw (A a : V) : bag J A a ⊆ raw J A a := by
  unfold bag; split <;> simp

theorem mem_bag_iff {A a x : V} : x ∈ bag J A a ↔
    A ≠ a ∧ 2 ≤ (raw J A a).card ∧ J.Adj A x ∧ J.Adj a x := by
  unfold bag; split <;> simp_all

theorem adj_of_mem_bag {A a x : V} (hx : x ∈ bag J A a) : J.Adj A x ∧ J.Adj a x :=
  (mem_raw J).1 (bag_subset_raw J _ _ hx)

theorem two_le_of_mem_bag {A a x : V} (hx : x ∈ bag J A a) : 2 ≤ (bag J A a).card := by
  unfold bag at hx ⊢; split at hx <;> simp_all

theorem sigma_pos_support {A a : V} (h : 0 < sigma J A a) : A ∈ J.support := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact (adj_of_mem_bag J hx).1.mem_support_left

theorem sigma_le_maxDegree (A a : V) : sigma J A a ≤ J.maxDegree :=
  ((card_le_card (bag_subset_raw J A a)).trans
    (show (raw J A a).card ≤ J.degree a from card_filter_le ..)).trans (J.degree_le_maxDegree a)

/-- Count all two-walks by middle vertex. -/
theorem sum_raw (a : V) : (∑ A, (raw J A a).card) = ∑ x ∈ J.neighborFinset a, J.degree x := by
  simp only [raw, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  simp [adj_comm (G := J) _ x, sum_boole, ←neighborFinset_eq_filter]

/-- Discarding the diagonal and codegree-one arms costs at most `N + degree a`. -/
theorem all_arms_le (a : V) :
    (∑ x ∈ J.neighborFinset a, J.degree x) ≤ mass J a + Fintype.card V + J.degree a := by
  rw [← sum_raw]
  calc
    _ ≤ ∑ A, ((sigma J A a + 1) + (if A = a then J.degree a else 0)) := by
      refine sum_le_sum fun A _ ↦ ?_
      by_cases h : A = a
      · rw [if_pos h]; exact (show (raw J A a).card ≤ J.degree a from card_filter_le ..).trans (by omega)
      · by_cases h' : 2 ≤ (raw J A a).card
        · simp [sigma, bag, h, h']
        · rw [if_neg h]; omega
    _ = _ := by simp [sum_add_distrib, mass]

theorem mass_upper (a : V) : mass J a ≤ J.maxDegree ^ 2 := by
  calc
    _ ≤ ∑ A, (raw J A a).card := sum_le_sum fun _ _ ↦ card_le_card (bag_subset_raw J _ _)
    _ = _ := sum_raw J a
    _ ≤ ∑ _x ∈ J.neighborFinset a, J.maxDegree := sum_le_sum fun x _ ↦ J.degree_le_maxDegree x
    _ ≤ _ := by simp [sq, Nat.mul_le_mul_right _ (J.degree_le_maxDegree a)]

/-- Lower bound depending only on minimum degree on the support. -/
theorem minDegree_sq_le_mass {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ v ∈ J.support, δ ≤ J.degree v) {a : V} (ha : a ∈ J.support) :
    δ ^ 2 ≤ (mass J a : ℝ) + Fintype.card V + J.degree a := by
  have hsum : (J.degree a : ℝ) * δ ≤ ∑ x ∈ J.neighborFinset a, (J.degree x : ℝ) := by
    calc
      _ = ∑ _x ∈ J.neighborFinset a, δ := by simp
      _ ≤ _ := sum_le_sum fun x hx ↦ hd x ((J.mem_neighborFinset a x).1 hx).symm.mem_support_left
  calc
    _ ≤ (J.degree a : ℝ) * δ := by simpa only [sq] using mul_le_mul_of_nonneg_right (hd a ha) hδ
    _ ≤ _ := hsum.trans (by exact_mod_cast all_arms_le J a)

/-- At the `2 sqrt(n)` minimum degree threshold the row mass is at least `2n`. -/
theorem two_mul_order_le_mass {n : ℕ} (hn : Fintype.card V ≤ n)
    (hd : ∀ v ∈ J.support, 2 * Real.sqrt n ≤ J.degree v) {a : V} (ha : a ∈ J.support) :
    2 * n ≤ mass J a := by
  have h := minDegree_sq_le_mass J (by positivity) hd ha
  have had : (J.degree a : ℝ) ≤ n := by exact_mod_cast (J.degree_lt_card_verts a).le.trans hn
  have hN : (Fintype.card V : ℝ) ≤ n := by exact_mod_cast hn
  have : 2 * (n:ℝ) ≤ mass J a := by nlinarith only [h, had, hN, Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast this

/-- Pair mass of valid five-walks, summed over oriented pivots. -/
noncomputable def walks (A B : V) : ℕ := ∑ t : J.Dart, sigma J A t.fst * sigma J B t.snd

/-- Eliminate a dart sum into an adjacency-guarded rectangular sum. -/
theorem sum_dart_eq {M : Type*} [AddCommMonoid M] (f : V → V → M) :
    (∑ t : J.Dart, f t.fst t.snd) = ∑ a, ∑ b, if J.Adj a b then f a b else 0 := by
  let e : J.Dart ≃ {p : V × V // J.Adj p.1 p.2} :=
    ⟨fun t ↦ ⟨t.toProd,t.adj⟩, fun p ↦ ⟨p.1,p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  calc
    _ = ∑ p : {p : V × V // J.Adj p.1 p.2}, f p.1.1 p.1.2 := Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = ∑ p ∈ univ.filter (fun p : V × V ↦ J.Adj p.1 p.2), f p.1 p.2 :=
      (sum_subtype _ (fun x ↦ by simp) (fun p : V × V ↦ f p.1 p.2)).symm
    _ = _ := by rw [sum_filter, Fintype.sum_prod_type]

theorem walks_eq (A B : V) : walks J A B = ∑ a, ∑ b, if J.Adj a b then
    (bag J A a).card * (bag J B b).card else 0 := sum_dart_eq J (fun a b ↦ sigma J A a * sigma J B b)

theorem total_walks : (∑ A, ∑ B, walks J A B) = ∑ t : J.Dart, mass J t.fst * mass J t.snd := by
  simp only [walks, mass, Fintype.sum_mul_sum]
  calc
    _ = ∑ A, ∑ t : J.Dart, ∑ B, sigma J A t.fst * sigma J B t.snd := sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := sum_comm

theorem total_walks_lower {n : ℕ} (hn : Fintype.card V ≤ n)
    (hd : ∀ v ∈ J.support, 2 * Real.sqrt n ≤ J.degree v) :
    8 * J.edgeFinset.card * n^2 ≤ ∑ A, ∑ B, walks J A B := by
  rw [total_walks]
  calc
    _ = ∑ _t : J.Dart, ((2*n) * (2*n)) := by simp [J.dart_card_eq_twice_card_edges]; ring
    _ ≤ _ := sum_le_sum fun t _ ↦ Nat.mul_le_mul
      (two_mul_order_le_mass J hn hd t.adj.mem_support_left)
      (two_mul_order_le_mass J hn hd t.adj.symm.mem_support_left)

end E713.RichMass
