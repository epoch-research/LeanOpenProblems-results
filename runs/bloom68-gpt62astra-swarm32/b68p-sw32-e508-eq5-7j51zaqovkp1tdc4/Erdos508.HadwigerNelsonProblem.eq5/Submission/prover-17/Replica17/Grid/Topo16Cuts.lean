import Submission.Replica17.Grid.Topo16API
import Submission.Replica17.Grid.Cut19

/-! # Finite localization of a graph on the square

The sites are the non-acyclic points of the closed square. For each ordered
vertex pair, the compact wall is its closed adjacency locus restricted to that
square. Its component at a site is contained in the singleton site precisely
when the pair is absent from the arm link.
-/

namespace Topo16

open Set Metric Filter
open scoped Topology

theorem isClosed_sq (R : ℝ) : IsClosed (sq R) :=
  (isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const)

theorem isOpen_sqo (R : ℝ) : IsOpen (sqo R) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem sq_subset_closedBall (R : ℝ) : sq R ⊆ closedBall (0 : ℂ) (R + R) := by
  rintro z ⟨hre, him⟩
  simpa only [mem_closedBall, dist_zero_right] using
    (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre him)

theorem isCompact_sq (R : ℝ) : IsCompact (sq R) :=
  (isCompact_closedBall (0 : ℂ) (R + R)).of_isClosed_subset (isClosed_sq R) (sq_subset_closedBall R)

/-- For a finite graph with closed edge loci, nearby graphs are subgraphs of
that at the center. This is an ambient, not a relative, neighborhood. -/
theorem eventually_graph_le {V : Type*} [Finite V] (G : ℂ → SimpleGraph V)
    (hclosed : ∀ a b, IsClosed {x | (G x).Adj a b}) (x : ℂ) :
    ∀ᶠ y in 𝓝 x, G y ≤ G x := by
  simp only [SimpleGraph.le_iff_adj, eventually_all]
  intro a b
  by_cases h : (G x).Adj a b
  · exact Eventually.of_forall fun _ _ => h
  · filter_upwards [(hclosed a b).isOpen_compl.mem_nhds h] with y hy
    exact fun e => False.elim (hy e)

/-- Common neighborhoods and edge-specific masks for all non-acyclic sites.
Outside the common neighborhoods there is an acyclic comparison on the entire
ambient ball, including points outside the square. -/
theorem exists_masks {V : Type*} [Fintype V] (R : ℝ) (G : ℂ → SimpleGraph V)
    (hclosed : ∀ a b, IsClosed {x | (G x).Adj a b})
    (hfinite : (sq R ∩ {x | ¬ (G x).IsAcyclic}).Finite)
    (hInter : sq R ∩ {x | ¬ (G x).IsAcyclic} ⊆ sqo R) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℂ) (δ : ℝ) (W : I → Set ℂ)
      (M : I → V → V → Set ℂ),
      0 < δ ∧ (∀ i, p i ∈ sq R) ∧ (∀ i a b, W i ⊆ M i a b) ∧
      (∀ i j, i ≠ j → ∀ a b, Disjoint (M i a b) (W j)) ∧
      (∀ i a b, ∀ x ∈ M i a b, Metric.closedBall x δ ⊆ sqo R) ∧
      (∀ i a b, ¬ (armLink (sq R) G (p i)).Adj a b → ∀ x ∈ M i a b,
        ∀ y, y ∉ M i a b → ∀ z ∈ sq R, (G z).Adj a b → dist x z ≤ δ → dist y z ≤ δ → False) ∧
      (∀ x ∈ sq R, (∀ i, x ∉ W i) → ∃ y ∈ sq R, (G y).IsAcyclic ∧
        ∀ z ∈ Metric.ball x δ, G z ≤ G y) := by
  classical
  let S := sq R ∩ {x | ¬ (G x).IsAcyclic}
  let : Fintype S := hfinite.fintype
  let p : S → ℂ := Subtype.val
  let F (e : V × V) := sq R ∩ {z | (G z).Adj e.1 e.2}
  let keep (i : S) (e : V × V) := (armLink (sq R) G (p i)).Adj e.1 e.2
  have hreg : ∀ x ∈ sq R, (∀ i, x ≠ p i) → (G x).IsAcyclic := by
    intro x hx hoff
    by_contra hn
    exact hoff ⟨x, hx, hn⟩ rfl
  have hcomp : ∀ i e, ¬keep i e → connectedComponentIn (F e) (p i) ⊆ {p i} := by
    intro i e h x hx
    apply mem_singleton_iff.mpr
    by_contra hne
    exact h ⟨x, hx, hne⟩
  obtain ⟨δ, W, M, hδ, _, hWM, hdis, hball, hcut, hchart⟩ :=
    Cut19.localization (isCompact_sq R) p Subtype.val_injective G (fun H => H.IsAcyclic)
      (fun x _ => eventually_graph_le G hclosed x) hreg F keep
      (fun e => (isCompact_sq R).inter_right (hclosed e.1 e.2)) hcomp
      (isOpen_sqo R) (fun i => hInter i.property)
  exact ⟨S, inferInstance, p, δ, W, (fun i a b => M i (a,b)), hδ, (fun i => i.property.1),
    (fun i a b => hWM i (a,b)), (fun i j hij a b => hdis i j hij (a,b)),
    (fun i a b => hball i (a,b)),
    (fun i a b hn x hx y hy z hz he => hcut i (a,b) hn x hx y hy z ⟨hz, he⟩), hchart⟩

/-- The strict square is the actual topological interior, even at degenerate radii. -/
theorem interior_sq (R : ℝ) : interior (sq R) = sqo R := by
  have h : sq R = Complex.reProdIm (Icc (-R) R) (Icc (-R) R) := by
    ext z
    simp only [sq, mem_ofPred_eq, Complex.mem_reProdIm, mem_Icc, abs_le]
  rw [h, Complex.interior_reProdIm, interior_Icc]
  ext z
  simp only [sqo, mem_ofPred_eq, Complex.mem_reProdIm, mem_Ioo, abs_lt]

theorem frontier_sq (R : ℝ) : frontier (sq R) = sq R \ sqo R := by
  rw [(isClosed_sq R).frontier_eq, interior_sq]

/-- Finiteness in the one square `sq 6` suffices for choosing a radius. The
first two conclusions give precisely the geometric hypotheses for `exists_masks`. -/
theorem exists_radius_of_finite_sq (S : Set ℂ) (hS : (sq 6 ∩ S).Finite) :
    ∃ R ∈ Ioo (4 : ℝ) 6, (sq R ∩ S).Finite ∧ sq R ∩ S ⊆ sqo R ∧
      Disjoint S (frontier (sq R)) := by
  let B := sq 6 ∩ S
  have hf : (((fun z : ℂ => |z.re|) '' B) ∪ ((fun z : ℂ => |z.im|) '' B)).Finite :=
    (hS.image _).union (hS.image _)
  obtain ⟨R, hR, hav⟩ := (Ioo_infinite (by norm_num : (4 : ℝ) < 6)).exists_notMem_finite hf
  have hsub : sq R ∩ S ⊆ B := fun _ hz =>
    ⟨⟨hz.1.1.trans hR.2.le, hz.1.2.trans hR.2.le⟩, hz.2⟩
  have hin : sq R ∩ S ⊆ sqo R := fun z hz =>
    ⟨lt_of_le_of_ne hz.1.1 (fun he => hav (.inl ⟨z, hsub hz, he⟩)),
      lt_of_le_of_ne hz.1.2 (fun he => hav (.inr ⟨z, hsub hz, he⟩))⟩
  refine ⟨R, hR, hS.subset hsub, hin, ?_⟩
  rw [frontier_sq]
  exact Set.disjoint_left.mpr fun _ hs hz => hz.2 (hin ⟨hz.1, hs⟩)

/-- A set finite on closed balls misses the boundary of some square of radius
strictly between four and six. Only the ball centered at zero of radius 12 is needed. -/
theorem exists_radius (S : Set ℂ) (hS : ∀ r : ℝ, (closedBall (0 : ℂ) r ∩ S).Finite) :
    ∃ R ∈ Ioo (4 : ℝ) 6, Disjoint S (frontier (sq R)) := by
  obtain ⟨R, hR, _, _, hd⟩ := exists_radius_of_finite_sq S
    ((hS (6 + 6)).subset (inter_subset_inter_left S (sq_subset_closedBall 6)))
  exact ⟨R, hR, hd⟩

/-- Closed discreteness also suffices; separate local finiteness is not necessary. -/
theorem exists_radius_of_closed_discrete (S : Set ℂ) (hc : IsClosed S) (hd : IsDiscrete S) :
    ∃ R ∈ Ioo (4 : ℝ) 6, Disjoint S (frontier (sq R)) :=
  exists_radius S fun _ => ((isCompact_closedBall _ _).inter_right hc).finite (hd.mono inter_subset_right)

end Topo16
