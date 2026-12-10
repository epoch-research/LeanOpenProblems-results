import Submission.Graph.Cluster
import Submission.Graph.DenseScales
import Submission.Graph.Exceptional
import Submission.Graph.Expander
import Submission.Graph.FoldLift
import Submission.Graph.FoldMake
import Submission.Graph.Resilience

/-!
# Linear cycle-and-edge partitions

In the dense step, `Q` is the strong part, `W` its comparable-order parent.
The two sets of connector edges used in `Q` account for the exceptional arms
and for lifting the quotient, respectively. No other edges of `W` are spent.
The remainder in `W` still expands and can be finished for a linear cost in
`|W|`. This is paid for by the order saved in the quotient.
-/

namespace CyclePartition

open Finset

private theorem transferred {E I B J F U V : Edges} (hs : Splits E [I,B,J,F])
    (hu : U ⊆ I) (hv : V ⊆ I) (hd : Disjoint U V) :
    Splits E [I \ (U ∪ V), B, J ∪ U, F ∪ V] := by
  classical
  have pw (a b c d : Edges) : [a,b,c,d].Pairwise Disjoint ↔
      (Disjoint a b ∧ Disjoint a c ∧ Disjoint a d) ∧ (Disjoint b c ∧ Disjoint b d) ∧
        Disjoint c d := by simp [List.pairwise_cons]
  obtain ⟨⟨ib,ij,jf⟩,⟨bj,bf⟩,j_f⟩ := (pw ..).mp hs.1
  have dd : Disjoint (I \ (U ∪ V)) (U ∪ V) := sdiff_disjoint
  refine ⟨(pw ..).mpr ⟨⟨ib.mono_left sdiff_subset,
    disjoint_union_right.mpr ⟨ij.mono_left sdiff_subset, dd.mono_right subset_union_left⟩,
    disjoint_union_right.mpr ⟨jf.mono_left sdiff_subset, dd.mono_right subset_union_right⟩⟩,
    ⟨disjoint_union_right.mpr ⟨bj, ib.symm.mono_right hu⟩,
     disjoint_union_right.mpr ⟨bf, ib.symm.mono_right hv⟩⟩,
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨j_f, ij.symm.mono_right hv⟩,
      disjoint_union_right.mpr ⟨jf.mono_left hu, hd⟩⟩⟩, ?_⟩
  intro e
  rw [hs.2 e]
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false,
    mem_sdiff, mem_union]
  have u : e ∈ U → e ∈ I := fun he => hu he
  have v : e ∈ V → e ∈ I := fun he => hv he
  tauto

private theorem pay_for_fold {S Q W E t b T L h K j} (c : FoldCert S Q W E t b)
    (he : On S E) (hw : W ⊆ S) (bud : DenseScales.Budget S.card Q c.A h t b T L)
    (exQ : Expands Q E (S.card/h)) (exW : Expands W E (S.card/h^120))
    (box : ∀ (P : Vertices) (F : Edges), On P F → Expands P F ((P.card:ℝ)^(0.995:ℝ)) →
      Bound F (K*P.card))
    (hyp : Bound (c.F.image (Sym2.map c.f)) j) :
    Bound E (K*W.card + c.A.card/(t+1) + 6*(Q.card+c.Z.card) + j) := by
  classical
  let R := ins Q E
  have hr : On Q R := he.ins Q
  have hi : R ⊆ ins W E := by
    intro e h
    obtain ⟨he,hx⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨he,fun x hh => c.part (hx x hh)⟩
  have hex : Expands Q R (S.card/h) := (Resilience.expands_ins_iff Subset.rfl).mpr exQ
  have load := bud.for_z c.Z_le
  obtain ⟨U,hU,pU,dU⟩ := exceptional_boundary_exact c.sides_disjoint c.J_eq.subset hr hex
    (card_le_card sdiff_subset) load.exceptional
  have hi' : R \ U ⊆ ins W E := sdiff_subset.trans hi
  obtain ⟨V,hV,pV,dV⟩ := fold_lift c.fold (hr.sdiff U) (c.disjoint_inside.mono_left hi')
    (load.after_exceptional hex dU) c.touching_le c.ports_le load.lift hyp
  have sub : U ∪ V ⊆ ins Q E := union_subset hU (hV.trans sdiff_subset)
  have dUV (x) : (Routes.incident (U ∪ V) x).card ≤ 4*T+c.Z.card+2*b :=
    (Resilience.incident_union_le dU dV x).trans (by omega)
  have half : ((4*T+c.Z.card+2*b:ℕ):ℝ) ≤ S.card/h/2 := by
    convert load.degree using 1; ring
  have res := (Resilience.expands_after_internal_deletion c.part exQ exW sub dUV half).1
  have scale : (W.card:ℝ)^(0.995:ℝ) ≤ S.card/h^120/2 := calc
    _ ≤ (S.card:ℝ)^(0.995:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (card_le_card hw)) (by norm_num)
    _ ≤ _ := by convert bud.final_scale using 1; ring
  have endgame := box W (ins W E \ (U ∪ V)) ((he.ins W).sdiff _) (fun B hB =>
    (mul_le_mul_of_nonneg_right scale (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
    (res B hB))
  have splits := transferred c.splits (hU.trans hi) (hV.trans hi')
    (disjoint_sdiff.mono_right hV)
  have bounds : List.Forall₂ Bound _ [K*W.card,c.A.card/(t+1),6*(Q.card+c.Z.card),j] :=
    .cons endgame (.cons c.strip (.cons pU (.cons pV .nil)))
  simpa only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc] using
    sparse_bound_of_splits splits bounds

/-- A large, nonsparse instance reduces to a simple instance of smaller order.
The additive cost is proportional to the number of vertices saved, regardless
of the average degree. -/
theorem dense_reduction : ∃ N D : ℕ, ∀ (S : Vertices) (E : Edges),
    N ≤ S.card → On S E → sparseCutoff S.card < E.card →
    ∃ (P : Vertices) (F : Edges) (k : ℕ), 0 < k ∧ 2*P.card+k ≤ 2*S.card ∧
      On P F ∧ ∀ j : ℕ, Bound F j → Bound E (j + D*k) := by
  classical
  obtain ⟨N₁,hc⟩ := Cluster.dense_cluster_sharp
  obtain ⟨N₂,hbud⟩ := DenseScales.exists_threshold
  obtain ⟨K,box⟩ := expander_linear
  let B : ℕ := ⌈Cluster.orderFactor⌉₊
  refine ⟨max N₁ N₂,K*B+13,?_⟩
  intro S E hn he hd
  obtain ⟨Q,W,h,hQW,hWS,hw,hlo,hhi,_,hq,exQ,exW,hA⟩ :=
    hc S E ((le_max_left ..).trans hn) he hd
  have hkS := card_le_card (hQW.trans hWS)
  have boundary : cross Q (S \ W) E ⊆ cross W (S \ W) E := by
    intro e hem
    obtain ⟨hE,x,hx,y,hy,eql⟩ := mem_filter.mp hem
    exact mem_filter.mpr ⟨hE,x,hQW hx,y,hy,eql⟩
  have setup := hbud ((le_max_right ..).trans hn) hkS hlo hhi hq
    ((Nat.cast_le.mpr (card_le_card boundary)).trans hA)
  obtain ⟨c⟩ := fold_make (t := DenseScales.time S.card h) hQW hWS he setup.width_pos
  rw [← c.A_eq] at setup
  have sv := (setup.for_z c.Z_le).save
  have ord := c.order_le
  refine ⟨S.image c.f,c.F.image (Sym2.map c.f),Q.card,setup.card_pos,by omega,c.image_on,?_⟩
  intro j hj
  have bill := pay_for_fold c he hWS setup exQ exW box hj
  have hw' : W.card ≤ B * Q.card := by
    exact_mod_cast hw.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  have kw := Nat.mul_le_mul_left K hw'
  rw [← Nat.mul_assoc] at kw
  apply sparse_bound_mono bill
  rw [Nat.add_mul]
  have := setup.strip
  omega

private theorem edge_card_le_sq {S : Vertices} {E : Edges} (hon : On S E) : E.card ≤ S.card*S.card := by
  have hsub : E ⊆ S.sym2 := by
    rintro ⟨x,y⟩ hxy
    exact mk_mem_sym2_iff.mpr (hon hxy).2
  exact (card_le_card hsub).trans (by rw [sym2_eq_image, ← card_product]; exact card_image_le)

/-- Absolute linear bound in the finite labelled representation. -/
theorem uniform_bound : ∃ K : ℕ, ∀ (S : Vertices) (E : Edges), On S E → Bound E (K*S.card) := by
  obtain ⟨N₁,D,red⟩ := dense_reduction
  obtain ⟨N₂,sp⟩ := sparse_step_large (by norm_num) sparse_separator_input
  let N := max N₁ N₂
  let C := 4*(N+D+1)
  have hC : (1:ℝ) ≤ C := by dsimp [C]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) D]
  have hind : ∀ n : ℕ, ∀ (S : Vertices) (E : Edges), S.card = n → On S E →
      Bound E ⌊(C:ℝ)*sparseF S.card⌋₊ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S E hn hon
      subst n
      by_cases hlarge : N ≤ S.card
      · by_cases hsparse : (E.card:ℝ) ≤ sparseCutoff S.card
        · exact sp S E C ((le_max_right N₁ N₂).trans hlarge) hon hC hsparse
            fun P F _ _ hPF hlt => ih _ hlt P F rfl hPF
        · obtain ⟨P,F,k,hk,hdec,hPF,hred⟩ := red S E ((le_max_left N₁ N₂).trans hlarge) hon
              (lt_of_not_ge hsparse)
          have small : P.card < S.card := by omega
          have bud := ih _ small P F rfl hPF
          apply sparse_bound_mono (hred _ bud) (Nat.le_floor ?_)
          have hf := Nat.floor_le (show 0 ≤ (C:ℝ)*sparseF P.card from mul_nonneg (Nat.cast_nonneg _) <|
            (by positivity : (0:ℝ) ≤ 3/4*P.card).trans (sparse_budget_bounds P.card).1)
          have hs := DenseScales.sparseF_gap small.le
          have sav : (2:ℝ)*P.card+k ≤ 2*S.card := by exact_mod_cast hdec
          have pay : (D:ℝ)*k ≤ C * (sparseF S.card - sparseF P.card) := calc
            (D:ℝ)*k ≤ ((C:ℝ)*(3/8))*k := by
              apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
              dsimp [C]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) D,Nat.cast_nonneg (α := ℝ) N]
            _ ≤ _ := by
              rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
              linarith only [hs,sav]
          push_cast
          linarith only [hf,pay]
      · apply sparse_bound_mono (sparse_bound_edges E) (Nat.le_floor ?_)
        have hm := (edge_card_le_sq hon).trans (Nat.mul_le_mul_right S.card (show S.card ≤ N by omega))
        calc (E.card:ℝ) ≤ (N:ℝ)*S.card := by exact_mod_cast hm
             _ ≤ ((C:ℝ)*(3/4))*S.card := by
               apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
               dsimp [C]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) D,Nat.cast_nonneg (α := ℝ) N]
             _ = (C:ℝ)*(3/4*S.card) := mul_assoc ..
             _ ≤ _ := mul_le_mul_of_nonneg_left (sparse_budget_bounds S.card).1 (Nat.cast_nonneg _)
  refine ⟨C, fun S E hon => sparse_bound_mono (hind S.card S E rfl hon) ?_⟩
  calc ⌊(C:ℝ)*sparseF S.card⌋₊ ≤ ⌊(C:ℝ)*S.card⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left (sparse_budget_bounds S.card).2 (Nat.cast_nonneg _))
       _ = _ := by rw [← Nat.cast_mul, Nat.floor_natCast]

end CyclePartition
