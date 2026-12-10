import Submission.AlgebraicLower.ColorOrientation
import Submission.AlgebraicLower.PolynomialGraph

/-! A tagged version of the polynomial bipartite host, with exact edge counts. -/
noncomputable section
open MvPolynomial Finset
namespace Erdos571Lower
namespace PolynomialHost
variable {K : Type*} [Field K] (a b d : ℕ)
abbrev Coeff := EmbeddingFamily.Coeff a b d
abbrev Vector := Fin b → K

abbrev Edge (f : Coeff a b d → K) :=
  {e : Vector b (K := K) × Vector b (K := K) //
    ∀ c, eval (Sum.elim e.1 e.2) (polynomialFromCoefficients d (fun m ↦ f (c, m))) = 0}

noncomputable instance [Fintype K] (f : Coeff a b d → K) : Fintype (Edge a b d f) :=
  by
    classical
    unfold Edge
    infer_instance

def net (f : Coeff a b d → K) : RootedGraph.EdgeGraph (TaggedPoint b K) (Edge a b d f) where
  src e := (0, e.val.1)
  dst e := (1, e.val.2)
  ne e h := by have := congrArg Prod.fst h; exact (by decide : (0 : Fin 2) ≠ 1) this
  unique e e' h := by
    rcases h with h | h
    · apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun p : TaggedPoint b K ↦ p.2) h.1
      · exact congrArg (fun p : TaggedPoint b K ↦ p.2) h.2
    · have := congrArg Prod.fst h.1
      exact ((by decide : (0 : Fin 2) ≠ 1) this).elim

abbrev graph (f : Coeff a b d → K) : SimpleGraph (TaggedPoint b K) := (net a b d f).graph

@[simp] theorem adj_iff (f : Coeff a b d → K) (u v : Vector b (K := K)) :
    (graph a b d f).Adj (0, u) (1, v) ↔
      ∀ c, eval (Sum.elim u v) (polynomialFromCoefficients d (fun m ↦ f (c, m))) = 0 := by
  constructor
  · rintro ⟨e, h | h⟩
    · have hu := congrArg (fun p : TaggedPoint b K ↦ p.2) h.1
      have hv := congrArg (fun p : TaggedPoint b K ↦ p.2) h.2
      change u = e.val.1 at hu
      change v = e.val.2 at hv
      simpa only [hu, hv] using e.property
    · have := congrArg Prod.fst h.1
      exact ((by decide : (0 : Fin 2) ≠ 1) this).elim
  · intro h
    exact ⟨⟨(u, v), h⟩, Or.inl ⟨rfl, rfl⟩⟩

theorem color_ne (f : Coeff a b d → K) {u v : TaggedPoint b K}
    (h : (graph a b d f).Adj u v) : u.1 ≠ v.1 := by
  rcases h with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> norm_num [net]

def coloring (f : Coeff a b d → K) : (graph a b d f).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk Prod.fst (color_ne a b d f)

theorem equations_of_adj (f : Coeff a b d → K) {u v : TaggedPoint b K}
    (hu : u.1 = 0) (hv : v.1 = 1) (h : (graph a b d f).Adj u v) :
    ∀ c, eval (Sum.elim u.2 v.2) (polynomialFromCoefficients d (fun m ↦ f (c, m))) = 0 := by
  obtain ⟨i, u⟩ := u
  obtain ⟨j, v⟩ := v
  dsimp at hu hv
  subst i; subst j
  exact (adj_iff a b d f u v).mp h

/-- Coefficient evaluation at one ordered potential edge. -/
def evaluation (z : (Fin b ⊕ Fin b) → K) : (Coeff a b d → K) →ₗ[K] (Fin a → K) where
  toFun f c := ∑ m, eval z (monomial m.val (1 : K)) * f (c, m)
  map_add' f g := by ext c; simp [mul_add, sum_add_distrib]
  map_smul' r f := by ext c; simp [mul_left_comm, ← mul_sum]

@[simp] theorem evaluation_apply (z : (Fin b ⊕ Fin b) → K) (f : Coeff a b d → K) (c : Fin a) :
    evaluation a b d z f c = eval z (polynomialFromCoefficients d (fun m ↦ f (c, m))) := by
  simp [evaluation]

theorem evaluation_surjective (z : (Fin b ⊕ Fin b) → K) :
    Function.Surjective (evaluation a b d z) := by
  intro y
  have hs := monomialEvaluationMatrix_surjective d (fun _ : Unit ↦ z)
    (fun _ _ _ ↦ Subsingleton.elim _ _) (by simp)
  choose f hf using fun c ↦ hs (fun _ ↦ y c)
  refine ⟨fun p ↦ f p.1 p.2, ?_⟩
  funext c
  exact congrFun (hf c) ()

/-- The integer, division-free one-edge sampling law in coefficient coordinates. -/
theorem card_edge_event [Fintype K] (e : Vector b (K := K) × Vector b (K := K)) :
    Nat.card {f : Coeff a b d → K //
      ∀ c, eval (Sum.elim e.1 e.2) (polynomialFromCoefficients d (fun m ↦ f (c, m))) = 0} *
      Fintype.card K ^ a = Fintype.card K ^ Fintype.card (Coeff a b d) := by
  have hh := card_fiber_mul_card (evaluation a b d (Sum.elim e.1 e.2))
    (evaluation_surjective a b d _) 0
  let eqv : {f : Coeff a b d → K //
      ∀ c, eval (Sum.elim e.1 e.2) (polynomialFromCoefficients d (fun m ↦ f (c, m))) = 0} ≃
      {f : Coeff a b d → K // evaluation a b d (Sum.elim e.1 e.2) f = 0} :=
    Equiv.subtypeEquivRight (fun f ↦ by simp [funext_iff])
  simpa only [← Nat.card_congr eqv, Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin] using hh


/-- Exact first moment, in integers and without division. -/
theorem sum_edges_mul [Fintype K] :
    (∑ f : Coeff a b d → K, Nat.card (graph a b d f).edgeSet) * Fintype.card K ^ a =
      Fintype.card K ^ Fintype.card (Coeff a b d) * Fintype.card K ^ (2 * b) := by
  classical
  have hswap : (∑ f : Coeff a b d → K, Fintype.card (Edge a b d f)) =
      ∑ e : Vector b (K := K) × Vector b (K := K),
        Nat.card {f : Coeff a b d → K // ∀ c,
          eval (Sum.elim e.1 e.2) (polynomialFromCoefficients d (fun m ↦ f (c, m))) = 0} := by
    simp only [Edge, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  simp only [(net a b d _).card_edges, hswap, Finset.sum_mul, card_edge_event]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_id]
  rw [two_mul, pow_add]
  ring

/-- The expected edge count is exactly q^(2b-a). -/
theorem sum_edges [Fintype K] (hab : a ≤ 2 * b) :
    (∑ f : Coeff a b d → K, Nat.card (graph a b d f).edgeSet) =
      Fintype.card K ^ Fintype.card (Coeff a b d) * Fintype.card K ^ (2 * b - a) := by
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fintype.card_pos (α := K)) a)
  rw [sum_edges_mul, mul_assoc, ← pow_add _ (2 * b - a) a, Nat.sub_add_cancel hab]

end PolynomialHost
end Erdos571Lower
