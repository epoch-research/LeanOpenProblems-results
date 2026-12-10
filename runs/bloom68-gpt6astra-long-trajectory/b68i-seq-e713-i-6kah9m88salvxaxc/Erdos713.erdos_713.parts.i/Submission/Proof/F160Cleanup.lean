import Submission.Proof.F160StarMask
import Submission.Proof.R10Density

/-! Source-specific paid H-ball cleanup. No initial rank or clean-patch
hypothesis is assumed. Every support is a frozen ORIGINAL radius-two H-ball
or singleton; the cut and post-cut moments live on the same vertex carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset Cleanup MaskCleanup ActualContext Mask28.Patch
namespace Density160
noncomputable section
open scoped Classical

/-- The four certificates all belong to the literal SAME F160 graph. -/
def maskFamily : Fin 4 → CertifiedMask F160.graph :=
  ![F160.Masks.Star.certified0,F160.Masks.Star.certified1,
    F160.Masks.Broom.certified0,F160.Masks.Broom.certified1]

variable {V : Type*} [Fintype V]

/-- Freeze the same classical decision instances when the graph is a syntactic
edge-deletion expression. These are the actual Context API quantities, not new
statistics; the wrappers prevent Lean from switching decision implementations. -/
def RankTen (K H : SimpleGraph V) : Prop := RankBound K H 10
def lightSquares (K H : SimpleGraph V) : ℕ := lightCount K H
def positiveMoment (K H : SimpleGraph V) : ℕ := P3 K H

theorem occurs_widen {k : ℕ} {M : LabeledMask k} {J : SimpleGraph V}
    {A B A' B' : Finset V} (hA : A ⊆ A') (hB : B ⊆ B')
    (ho : Occurs J M A B) : Occurs J M A' B' := by
  obtain ⟨r,c,h⟩ := ho
  refine ⟨⟨fun a => ⟨(r a).val,hA (r a).property⟩,?_⟩,
    ⟨fun b => ⟨(c b).val,hB (c b).property⟩,?_⟩,h⟩
  · intro a b he; exact r.injective (Subtype.ext (congrArg (fun t : A' => t.val) he))
  · intro a b he; exact c.injective (Subtype.ext (congrArg (fun t : B' => t.val) he))

theorem clustered_mono {K J H : SimpleGraph V} (hle : K ≤ J)
    (hcl : LocallyClustered J H) : LocallyClustered K H := by
  intro x a b c ha hb hc hab hbc
  exact hcl x a b c (hle ha) (hle hb) (hle hc) hab hbc

theorem light_mono {K J H : SimpleGraph V} (hle : K ≤ J) :
    lightCount K H ≤ lightCount J H := by
  apply Nat.div_le_div_right
  unfold orderedLight
  apply sum_le_sum; intro u _
  apply sum_le_sum; intro v _
  apply sum_le_sum; intro a _
  apply sum_le_sum; intro b _
  by_cases h : u ≠ v ∧ a ≠ b ∧ CrossLight K H u v a b
  · have h' : u ≠ v ∧ a ≠ b ∧ CrossLight J H u v a b :=
      ⟨h.1,h.2.1,hle h.2.2.1,hle h.2.2.2.1,hle h.2.2.2.2.1,
        hle h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
    simp only [h,h',ite_true]; exact le_rfl
  · simp only [h,ite_false]; exact Nat.zero_le _

/-- Paid radius-two ball separation is stronger than separation of patch shores. -/
def BallSeparated (K H : SimpleGraph V) : Prop :=
  ∀ x y, K.Adj x y → Disjoint (closedHBall H 2 x) (closedHBall H 2 y)

theorem separated_of_empty_intersections (K H : SimpleGraph V)
    (hempty : ∀ i j, ¬ Disjoint (ballSupports H 2 i) (ballSupports H 2 j) →
      ∀ x ∈ ballSupports H 2 i, ∀ y ∈ ballSupports H 2 j, ¬ K.Adj x y) :
    BallSeparated K H := by
  intro x y hxy
  by_contra hd
  exact hempty (.inl x) (.inl y) hd x (closedHBall_self H 2 x) y (closedHBall_self H 2 y) hxy

theorem whole_part_ball (K H : SimpleGraph V) (hcl : LocallyClustered K H)
    {x : V} {D : Finset V} (hD : D ∈ parts K H x) {y : V} (hy : y ∈ D) :
    D ⊆ closedHBall H 2 y := by
  intro v hv
  rw [part_eq_cell hcl hD hy] at hv
  have hp := related_ball_one H ((mem_cell K H x y v).mp hv).2
  obtain ⟨p,hp⟩ := (mem_closedHBall H 1 y v).mp hp
  exact (mem_closedHBall H 2 y v).mpr ⟨p,by omega⟩

theorem large_part_star11 (K H : SimpleGraph V) (hcl : LocallyClustered K H)
    {x : V} {D : Finset V} (hD : D ∈ parts K H x) (h11 : 11 ≤ D.card)
    {y : V} (hy : y ∈ D) :
    Occurs K F160.Masks.Star.mask1 {x} (closedHBall H 2 y) := by
  obtain ⟨c⟩ : Nonempty (Fin 11 ↪ D) := Function.Embedding.nonempty_of_card_le (by simpa using h11)
  let row : F160.Masks.Star.mask1.1 ↪ ({x} : Finset V) := {
    toFun := fun _ => ⟨x,mem_singleton_self _⟩
    inj' := by
      intro a b he
      apply Subtype.ext
      have ha : a.val = 0 := mem_singleton.mp a.property
      have hb : b.val = 0 := mem_singleton.mp b.property
      exact ha.trans hb.symm }
  let col : F160.Masks.Star.mask1.2.1 ↪ closedHBall H 2 y := {
    toFun := fun b => ⟨(c b.val).val,whole_part_ball K H hcl hD hy (c b.val).property⟩
    inj' := by
      intro a b he
      apply Subtype.ext
      apply c.injective
      exact Subtype.ext (congrArg (fun t : closedHBall H 2 y => t.val) he) }
  refine ⟨row,col,?_⟩
  intro a b hab
  exact (K.mem_neighborFinset x (c b.val).val).mp (parts_subset_neighbors hD (c b.val).property)

theorem rank_of_ball_star_cleanup (K H : SimpleGraph V) (hcl : LocallyClustered K H)
    (hclean : ∀ i j, ¬ Occurs K F160.Masks.Star.mask1 (ballSupports H 2 i) (ballSupports H 2 j)) :
    RankBound K H 10 := by
  intro x D hD
  by_contra h10
  have h11 : 11 ≤ D.card := by omega
  obtain ⟨y,hy⟩ := parts_nonempty hD
  exact hclean (.inr x) (.inl y) (large_part_star11 K H hcl hD h11 hy)

theorem clean_of_ball_cleanup (K H : SimpleGraph V) (hcl : LocallyClustered K H)
    (hsep : BallSeparated K H)
    (hc0 : ∀ i j, ¬ Occurs K F160.Masks.Broom.mask0 (ballSupports H 2 i) (ballSupports H 2 j))
    (hc1 : ∀ i j, ¬ Occurs K F160.Masks.Broom.mask1 (ballSupports H 2 i) (ballSupports H 2 j)) :
    Clean K H := by
  intro x D hD
  obtain ⟨y,hy⟩ := parts_nonempty hD
  have hxy := (K.mem_neighborFinset x y).mp (parts_subset_neighbors hD hy)
  have hs : (x,D) ∈ stars K H := (mem_stars K H (x,D)).mpr hD
  have hr := rows_ball_two K H (x,D)
  have hcols := cols_ball_two K H hcl (x,D) hs y hy
  refine ⟨(hsep x y hxy).mono hr hcols,?_,?_⟩
  · intro ho
    exact hc0 (.inl x) (.inl y) (occurs_widen hr hcols (occurs_mono (graph_le K H (x,D)) ho))
  · intro ho
    exact hc1 (.inl x) (.inl y) (occurs_widen hr hcols (occurs_mono (graph_le K H (x,D)) ho))

/-- One small physical cut. Initial local clustering is assumed, but initial
rank, separation and cleanliness are all DERIVED. B,D,epsilon precede the host. -/
theorem paid_cleanup (B : ℕ) (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (J H : SimpleGraph V),
      N ≤ Fintype.card V → H.maxDegree ≤ B →
      (J.maxDegree : ℝ) ≤ D*Real.sqrt (Fintype.card V) → F160.graph.Free J →
      LocallyClustered J H →
      ∃ C : Finset (Sym2 V), C ⊆ J.edgeFinset ∧
        (C.card : ℝ) ≤ ε*(Fintype.card V : ℝ)^(3/2 : ℝ) ∧
        J.deleteEdges C ≤ J ∧ (J.deleteEdges C).maxDegree ≤ J.maxDegree ∧
        (∀ x, J.degree x=0 → (J.deleteEdges C).degree x=0) ∧
        LocallyClustered (J.deleteEdges C) H ∧ BallSeparated (J.deleteEdges C) H ∧
        RankTen (J.deleteEdges C) H ∧ Clean (J.deleteEdges C) H ∧
        lightSquares (J.deleteEdges C) H ≤ lightSquares J H := by
  obtain ⟨N,hN⟩ := bounded_ball_mask_cleanup F160.graph maskFamily B 2 D ε hD hε
  refine ⟨N,?_⟩
  intro V _ J H hn hB hd hf hcl
  obtain ⟨C,hsub,hcost,hle,hdeg,hiso,hclean,hempty⟩ := hN V J H hn hB hd hf
  have hc : LocallyClustered (J.deleteEdges C) H := clustered_mono hle hcl
  have hsep := separated_of_empty_intersections (J.deleteEdges C) H hempty
  refine ⟨C,hsub,hcost,hle,hdeg,hiso,hc,hsep,?_,?_,light_mono (K := J.deleteEdges C) (J := J) (H := H) hle⟩
  · apply rank_of_ball_star_cleanup (J.deleteEdges C) H hc
    intro i j
    simpa only [maskFamily,Matrix.cons_val_one,Matrix.cons_val_zero,F160.Masks.Star.certified1] using hclean (1 : Fin 4) i j
  · apply clean_of_ball_cleanup (J.deleteEdges C) H hc hsep
    · intro i j
      simpa only [maskFamily,Matrix.cons_val,Matrix.head_cons,Matrix.tail_cons,F160.Masks.Broom.certified0] using hclean (2 : Fin 4) i j
    · intro i j
      simpa only [maskFamily,Matrix.cons_val,Matrix.head_cons,Matrix.tail_cons,F160.Masks.Broom.certified1] using hclean (3 : Fin 4) i j

end
end Density160
