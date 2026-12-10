import FormalConjecturesUtil

/-!
# Polynomial coordinates for unordered pairs of vertices

Read the two vertices as coefficient vectors of univariate polynomials `P` and `Q`.
The coefficients of `P + Q` and `P * Q` are symmetric polynomial coordinates.
Over a domain they determine the unordered pair, even in characteristic two.
-/

namespace Erdos571.LowerPairs

open Polynomial

variable {b : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- The `b` coefficients of the sum, followed by `2*b` coefficients of the product. -/
noncomputable def pair (x y : Fin b → R) : Fin (b + 2 * b) → R := by
  classical
  exact Fin.append (x + y) (fun j : Fin (2 * b) ↦ (ofFn b x * ofFn b y).coeff j)

@[simp] theorem pair_castAdd (x y : Fin b → R) (i : Fin b) :
    pair x y (Fin.castAdd (2 * b) i) = x i + y i := by simp [pair]

open scoped Classical in
@[simp] theorem pair_natAdd (x y : Fin b → R) (j : Fin (2 * b)) :
    pair x y (Fin.natAdd b j) = (ofFn b x * ofFn b y).coeff j := by simp [pair]

theorem pair_comm (x y : Fin b → R) : pair x y = pair y x := by
  classical rw [pair, pair, add_comm x y, mul_comm (ofFn b x) (ofFn b y)]

private theorem map_ofFn [DecidableEq R] [DecidableEq S] (f : R →+* S) (x : Fin b → R) :
    (ofFn b x).map f = ofFn b (fun i ↦ f (x i)) := by
  ext n
  by_cases h : n < b
  · simp [h]
  · simp [Nat.le_of_not_gt h]

/-- The encoding commutes with ring maps, with the coordinate index explicit. -/
@[simp] theorem map_pair (f : R →+* S) (x y : Fin b → R) (j : Fin (b + 2 * b)) :
    f (pair x y j) = pair (fun i ↦ f (x i)) (fun i ↦ f (y i)) j := by
  classical
  induction j using Fin.addCases with
  | left i => simp
  | right i => rw [pair_natAdd, pair_natAdd, ← coeff_map, Polynomial.map_mul, map_ofFn, map_ofFn]

theorem map_pair_fun (f : R →+* S) (x y : Fin b → R) :
    (fun j ↦ f (pair x y j)) = pair (fun i ↦ f (x i)) (fun i ↦ f (y i)) :=
  funext (map_pair f x y)

/-- In particular, a symbolic vertex pair specializes to the pair of specialized vertices. -/
@[simp] theorem aeval_pair {V : Type*} [Algebra R S] (v : V → S)
    (x y : Fin b → MvPolynomial V R) (j : Fin (b + 2 * b)) :
    MvPolynomial.aeval v (pair x y j) =
      pair (fun i ↦ MvPolynomial.aeval v (x i)) (fun i ↦ MvPolynomial.aeval v (y i)) j :=
  map_pair (MvPolynomial.aeval v).toRingHom x y j

/-- Universal coordinate polynomials, with a separate block of variables for each vertex. -/
noncomputable def pairPoly (b : ℕ) (R : Type*) [CommRing R] :
    Fin (b + 2 * b) → MvPolynomial (Fin b ⊕ Fin b) R :=
  pair (fun i ↦ MvPolynomial.X (Sum.inl i)) (fun i ↦ MvPolynomial.X (Sum.inr i))

@[simp] theorem aeval_pairPoly [Algebra R S] (x y : Fin b → S) (j : Fin (b + 2 * b)) :
    MvPolynomial.aeval (Sum.elim x y) (pairPoly b R j) = pair x y j := by
  simp [pairPoly]

/-- No product coefficient beyond the second block can be nonzero. This also covers `b = 0`. -/
private theorem coeff_mul_ofFn_eq_zero [DecidableEq R] (x y : Fin b → R) {n : ℕ}
    (hn : 2 * b ≤ n) : (ofFn b x * ofFn b y).coeff n = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨j, k⟩ hjk
  have hsum : j + k = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
  by_cases hj : b ≤ j
  · simp [hj]
  · have hk : b ≤ k := by omega
    simp [hk]

private theorem eq_or_swap_of_sum_prod [IsDomain R] {p q p' q' : R}
    (hs : p + q = p' + q') (hp : p * q = p' * q') :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  have h : (p - p') * (p - q') = 0 := by linear_combination p * hs - hp
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩
  · exact Or.inr ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩

/-- Over any integral domain, the coordinates distinguish pairs up to a single global swap. -/
theorem pair_eq_pair_iff [IsDomain R] {x y x' y' : Fin b → R} :
    pair x y = pair x' y' ↔ (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  classical
  constructor
  · intro he
    have hs : x + y = x' + y' := funext fun i ↦ by
      simpa only [pair_castAdd, Pi.add_apply] using congrFun he (Fin.castAdd (2 * b) i)
    have hp : ofFn b x * ofFn b y = ofFn b x' * ofFn b y' := by
      ext n
      by_cases hn : n < 2 * b
      · simpa only [pair_natAdd] using congrFun he (Fin.natAdd b ⟨n, hn⟩)
      · simp only [coeff_mul_ofFn_eq_zero _ _ (Nat.le_of_not_gt hn)]
    have h := eq_or_swap_of_sum_prod (p := ofFn b x) (q := ofFn b y)
      (p' := ofFn b x') (q' := ofFn b y') (by simpa only [← map_add] using congrArg (ofFn b) hs) hp
    simpa only [(injective_ofFn b).eq_iff] using h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm _ _

/-- The symmetric encoding descended to all unordered pairs (including the diagonal). -/
noncomputable def symPair : Sym2 (Fin b → R) → Fin (b + 2 * b) → R :=
  Sym2.lift ⟨pair, pair_comm⟩

@[simp] theorem symPair_mk (x y : Fin b → R) : symPair s(x, y) = pair x y := rfl

theorem symPair_injective [IsDomain R] : Function.Injective (symPair (b := b) (R := R)) :=
  fun u v ↦ Sym2.inductionOn₂ u v fun _ _ _ _ h ↦ Sym2.eq_iff.mpr (pair_eq_pair_iff.mp h)

/-- Potential edges on `K^b`: unordered pairs of distinct vertices. -/
def offdiag (b : ℕ) (K : Type*) := {e : Sym2 (Fin b → K) // ¬e.IsDiag}

/-- The off-diagonal index associated to two distinct vertices. -/
def offdiag.mk {K : Type*} {x y : Fin b → K} (h : x ≠ y) : offdiag b K :=
  ⟨s(x, y), fun hd ↦ h (Sym2.mk_isDiag_iff.mp hd)⟩

noncomputable instance instFintypeOffdiag (b : ℕ) (K : Type*) [Fintype K] :
    Fintype (offdiag b K) := by
  classical unfold offdiag; infer_instance

/-- The sample point in `K^(b+2*b)` for the given potential edge. -/
noncomputable def encode (e : offdiag b R) : Fin (b + 2 * b) → R := symPair e.1

@[simp] theorem encode_mk {x y : Fin b → R} (h : x ≠ y) :
    encode (offdiag.mk h) = pair x y := rfl

theorem encode_injective [IsDomain R] : Function.Injective (encode (b := b) (R := R)) :=
  fun _ _ h ↦ Subtype.ext (symPair_injective h)

theorem card_offdiag (b : ℕ) (K : Type*) [Fintype K] [Fintype (offdiag b K)] :
    Fintype.card (offdiag b K) = (Fintype.card (Fin b → K)).choose 2 := by
  classical
  rw [← Sym2.card_subtype_not_diag (α := Fin b → K)]
  exact Fintype.card_congr (Equiv.refl _)

theorem card_offdiag_pow (b : ℕ) (K : Type*) [Fintype K] [Fintype (offdiag b K)] :
    Fintype.card (offdiag b K) = ((Fintype.card K) ^ b).choose 2 := by simp [card_offdiag]

section Graph

variable (E : (Fin (b + 2 * b) → R) → Prop)

/-- Join distinct vertices exactly when the event holds at their encoded pair. -/
def graph : SimpleGraph (Fin b → R) where
  Adj x y := x ≠ y ∧ E (pair x y)
  symm := ⟨fun x y h ↦ ⟨h.1.symm, pair_comm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem graph_adj (x y : Fin b → R) : (graph E).Adj x y ↔ x ≠ y ∧ E (pair x y) :=
  Iff.rfl

theorem mem_edgeSet_graph (e : Sym2 (Fin b → R)) :
    e ∈ (graph E).edgeSet ↔ ¬e.IsDiag ∧ E (symPair e) :=
  Sym2.inductionOn e fun _ _ ↦ Iff.rfl

/-- Edges are in bijection with successful off-diagonal events; no factor of two is needed. -/
def edgeEquiv : (graph E).edgeSet ≃ {e : offdiag b R // E (encode e)} :=
  (Equiv.subtypeEquivRight (mem_edgeSet_graph E)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm

variable [Fintype (offdiag b R)] [DecidablePred (fun e : offdiag b R ↦ E (encode e))]

/-- Number of undirected edges = count of true events in the sampling index. -/
theorem card_edgeFinset_eq_count [Fintype (graph E).edgeSet] :
    (graph E).edgeFinset.card = (Finset.univ.filter (fun e : offdiag b R ↦ E (encode e))).card :=
  ((graph E).edgeFinset_card.trans (Fintype.card_congr (edgeEquiv E))).trans (Fintype.card_subtype _)

/-- The same count for the graph relabeled onto `Fin n`, for any proof of its vertex count. -/
theorem card_overFin_edgeFinset_eq_count [Fintype R] {n : ℕ} (hn : Fintype.card (Fin b → R) = n)
    [Fintype ((graph E).overFin hn).edgeSet] :
    ((graph E).overFin hn).edgeFinset.card =
      (Finset.univ.filter (fun e : offdiag b R ↦ E (encode e))).card := by
  classical
  exact ((graph E).overFinIso hn).card_edgeFinset_eq.symm.trans (card_edgeFinset_eq_count E)

end Graph

end Erdos571.LowerPairs
