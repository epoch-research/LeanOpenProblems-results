import Submission.Grid29.Piece17.Chart

/-! Isolate the exact (square-grid) contradiction on bounded pieces from a closed hue cover. -/
namespace Piece17
open Set SimpleGraph Function
open scoped Topology ComplexOrder

def squareRad (z : ℂ) : ℝ := max |z.re| |z.im|

def closedSquare (R : ℝ) : Set ℂ := {z | squareRad z ≤ R}

def openSquare (R : ℝ) : Set ℂ := {z | squareRad z < R}

theorem continuous_squareRad : Continuous squareRad := Complex.continuous_re.abs.max Complex.continuous_im.abs

@[simp] theorem mem_closedSquare {R : ℝ} {z : ℂ} :
    z ∈ closedSquare R ↔ |z.re| ≤ R ∧ |z.im| ≤ R := by
  change max |z.re| |z.im| ≤ R ↔ _
  exact max_le_iff

@[simp] theorem mem_openSquare {R : ℝ} {z : ℂ} :
    z ∈ openSquare R ↔ |z.re| < R ∧ |z.im| < R := by
  change max |z.re| |z.im| < R ↔ _
  exact max_lt_iff

theorem closedSquare_compact (R : ℝ) : IsCompact (closedSquare R) := by
  have heq : closedSquare R = Icc (-R) R ×ℂ Icc (-R) R := by
    ext z
    rw [mem_closedSquare]
    change _ ↔ ((-R ≤ z.re ∧ z.re ≤ R) ∧ -R ≤ z.im ∧ z.im ≤ R)
    rw [abs_le,abs_le]
  rw [heq]
  exact isCompact_Icc.reProdIm isCompact_Icc

lemma openSquare_open (R : ℝ) : IsOpen (openSquare R) := isOpen_lt continuous_squareRad continuous_const

lemma openSquare_subset_interior (R : ℝ) : openSquare R ⊆ interior (closedSquare R) :=
  interior_maximal (fun x h ↦ (show squareRad x ≤ R from (h : squareRad x < R).le)) (openSquare_open R)

/-- Choose a good square radius. A finite exceptional set on just the fixed outer square
already suffices; there is no local finiteness requirement elsewhere in this lemma. -/
lemma good_square {S : Set ℂ} {a b : ℝ} (hab : a < b) (hS : (closedSquare b ∩ S).Finite) :
    ∃ R ∈ Ioo a b, (closedSquare R ∩ S).Finite ∧ closedSquare R ∩ S ⊆ openSquare R := by
  obtain ⟨R,hR,hnot⟩ := (Ioo_infinite hab).exists_notMem_finite (hS.image squareRad)
  have hsub : closedSquare R ∩ S ⊆ closedSquare b ∩ S := fun x hx ↦ ⟨(hx.1 : _ ≤ R).trans hR.2.le,hx.2⟩
  refine ⟨R,hR,hS.subset hsub,fun x hx ↦ ?_⟩
  change squareRad x < R
  exact lt_of_le_of_ne hx.1 fun e ↦ hnot ⟨x,hsub hx,e⟩

/-- The hypotheses of the global grid argument, including the contradiction-producing
condition that every edge-component graph is a forest. -/
structure OnSquare (R : ℝ) (J : Type*) (F : J → Set ℂ) (G : ℂ → SimpleGraph J) : Prop where
  compact : ∀ v, IsCompact (F v)
  nonempty : ∀ v, (F v).Nonempty
  small : ∀ v, ∀ x ∈ F v, ∀ y ∈ F v, dist x y < 2
  covers : ∀ z ∈ closedSquare R, ∃ v, z ∈ F v
  reaches : ∀ z ∈ closedSquare R, ∀ ⦃a b⦄, z ∈ F a → z ∈ F b → (G z).Reachable a b
  edgesClosed : ∀ a b, IsClosed {z | (G z).Adj a b}
  endpoints : ∀ z ⦃a b⦄, (G z).Adj a b → z ∈ F a ∧ z ∈ F b
  fincyc : (closedSquare R ∩ {z | ¬(G z).IsAcyclic}).Finite
  safe : closedSquare R ∩ {z | ¬(G z).IsAcyclic} ⊆ openSquare R
  armcut : ∀ z ∈ closedSquare R, (armGraph (closedSquare R) G z).IsAcyclic

/-- All non-grid data can be derived at once from global hue graphs, their arm forests,
and a pointwise finite decomposition of each individual hue on each compact chart.
`split` needs exactly the conclusions of `Arms19.color_chart_pieces` with `ε=1`.
The type of pieces is a finite dependent sum of `Fin` types. -/
theorem obtain_onSquare {I : Type} [Fintype I] (K : I → Set ℂ) (G : ℂ → SimpleGraph I)
    (hcov : ∀ x, ∃ i, x ∈ K i)
    (hc : ∀ i j, IsClosed {z | (G z).Adj i j})
    (hconn : ∀ p, ((G p).induce {i | p ∈ K i}).Preconnected)
    (hcyc : ∀ Q : Set ℂ, IsCompact Q → (Q ∩ {p | ¬(G p).IsAcyclic}).Finite)
    (hforest : ∀ p, (armGraph Set.univ G p).IsAcyclic)
    (split : ∀ (Q : Set ℂ), IsCompact Q → ∀ i, ∃ (n : ℕ) (part : Fin n → Set ℂ),
      (∀ j, IsCompact (part j) ∧ (part j).Nonempty ∧ ∀ x ∈ part j, ∀ y ∈ part j, dist x y < 2) ∧
      (⋃ j, part j) = Q ∩ K i ∧ Pairwise (Disjoint on part)) :
    ∃ R ∈ Ioo (4 : ℝ) 5, ∃ (J : Type) (_ : Fintype J) (F : J → Set ℂ) (H : ℂ → SimpleGraph J), OnSquare R J F H := by
  obtain ⟨R,hR,hfin,hsafe⟩ := good_square (by norm_num : (4 : ℝ) < 5) (hcyc _ (closedSquare_compact 5))
  choose n part hpiece hpart hd using split _ (closedSquare_compact R)
  let P : WindowPieces (closedSquare R) K 2 :=
    { n := n, part := part, compact := fun i j ↦ (hpiece i j).1,
      nonempty := fun i j ↦ (hpiece i j).2.1, disjoint := hd, unions := hpart,
      small := fun i j ↦ (hpiece i j).2.2 }
  refine ⟨R,hR,P.V,inferInstance,P.F,P.link G,?_⟩
  refine ⟨fun v ↦ P.compact _ _, fun v ↦ P.nonempty _ _, fun v ↦ P.small _ _,
    P.covered (fun x _ ↦ hcov x), fun p hp _ _ ha hb => P.activeReach G p hp (hconn p) ha hb,
    P.edge_closed hc, fun z _ _ h ↦ ⟨h.1,h.2.1⟩, P.finite_cyclic hfin, ?_,
    fun p _ ↦ P.arms_forest p (hforest p)⟩
  exact fun p hp ↦ hsafe ⟨hp.1, fun h ↦ hp.2 (P.link_forest p h)⟩

end Piece17
