import Submission.CrossBatch
import Submission.Lift
import Submission.Routing

/-! Joint routing of the crossing-batch connectors and the connectors of a lifted packing. -/

namespace Erdos184.CrossReduction

open SimpleGraph CutDense Routing
open scoped BigOperators

universe u

/-- The numerical hypotheses shared by all cluster routings. -/
structure Budget (ports : ℕ) (α Λ : ℝ) (L D T b M : ℕ) : Prop where
  alpha_pos : 0 < α
  length : 8 ≤ α * (L : ℝ)
  batch_pos : 0 < b
  internal_pos : 0 < T
  degree : (D : ℝ) + 2 * T ≤ Λ / 8
  size : (ports : ℝ) + 2 * b + (b : ℝ) * ((L : ℝ) + 1) + (M : ℝ) * L / T ≤ Λ / 8

variable {V : Type u} {F H X : SimpleGraph V} {s W B : Finset V}

private theorem disjoint_of_no_common_adj {G J : SimpleGraph V}
    (h : ∀ ⦃x y⦄, G.Adj x y → J.Adj x y → False) : Disjoint G J := by
  rw [← disjoint_edgeSet]
  exact Set.disjoint_left.mpr fun e ↦ e.inductionOn fun _ _ hG hJ ↦ h hG hJ

private theorem endpointLoad_sum {I J : Type*} [DecidableEq V] [Fintype I] [Fintype J]
    (x y : I → V) (x' y' : J → V) (v : V) :
    endpointLoad Finset.univ (Sum.elim x x') (Sum.elim y y') v =
      endpointLoad Finset.univ x y v + endpointLoad Finset.univ x' y' v := by
  simp only [endpointLoad, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- Route both families with a single degree and request budget. Edges of `X` are fixed
by the contraction at this cluster and do not take part in either endpoint budget. -/
theorem route_and_pack [Fintype V] [DecidableEq V] {w : V} {k α Λ : ℝ} {L D T b M : ℕ}
    (p : CrossBatch.Plan F (W \ B) W b)
    (q : Lift.Plan (p.residual ⊔ X) (W \ B) w k)
    (hF : On F s) (hX : On X (Finset.univ \ W))
    (hdeg : ∀ v ∈ W \ B, degreeIn F s v ≤ D)
    (hdense : IsCutDense H α W) (hΛ : Λ ≤ α * (W.card : ℝ))
    (hM : crossEdges F W (s \ W) ≤ M) (budget : Budget B.card α Λ L D T b M) :
    ∃ U ≤ H, On U (W \ B) ∧ (∀ t v, degreeIn U t v ≤ D + 2 * T) ∧
      Packed ((F ⊔ X) ⊔ U) (k + ((W.card : ℝ) + (M : ℝ) / b)) := by
  classical
  have hx_out ⦃v z⦄ (h : X.Adj v z) : v ∉ W ∧ z ∉ W :=
    ⟨(Finset.mem_sdiff.mp (hX h).1).2, (Finset.mem_sdiff.mp (hX h).2).2⟩
  have hind ⦃v z⦄ (hv : v ∈ W) (hz : z ∈ W) : ¬ (p.residual ⊔ X).Adj v z := by
    rintro (h | h)
    · exact p.pairing.residual_independent hv hz h
    · exact (hx_out h).1 hv
  have hcut : edgeCount (Lift.crossGraph F W) ≤ M := by
    rwa [Lift.edgeCount_crossGraph_eq_crossEdges hF]
  have hcut' : Lift.crossGraph (p.residual ⊔ X) W ≤ Lift.crossGraph F W := by
    rintro v z ⟨h | h, hz⟩
    · exact ⟨p.pairing.residual_le h, hz⟩
    · exact (hz.elim (fun hv ↦ (hx_out h).1 hv.1) (fun hv ↦ (hx_out h).2 hv.1)).elim
  have hc : 2 * Fintype.card p.Request ≤ M := by
    simpa only [Fintype.card_fin] using (p.pairing.two_mul_size_le_cluster hF).trans hcut
  have hl : 2 * Fintype.card q.Request ≤ M :=
    (q.two_mul_card_request_le_edgeCount_of_subset Finset.sdiff_subset hind).trans
      ((Set.ncard_le_ncard (edgeSet_subset_edgeSet.mpr hcut') (Set.toFinite _)).trans hcut)
  let I := p.Request ⊕ q.Request
  -- Keep the original `Fin` order on crossing requests; lift requests can be in any order.
  let orderQ : LinearOrder q.Request :=
    LinearOrder.lift' (Fintype.equivFin q.Request) (Fintype.equivFin q.Request).injective
  let : LinearOrder q.Request := orderQ
  let : LT q.Request := orderQ.toLT
  let orderI : LinearOrder I := LinearOrder.lift' (@toLex I) (@toLex I).injective
  let : LinearOrder I := orderI
  let : LT I := orderI.toLT
  have inl_lt {i j : p.Request} : (Sum.inl i : I) < Sum.inl j ↔ i < j :=
    Sum.Lex.inl_lt_inl_iff (β := q.Request)
  let x : I → V := Sum.elim p.src q.src
  let y : I → V := Sum.elim p.dst q.dst
  let f : I → Finset V := Sum.elim (fun i ↦ (B ∩ W) ∪ p.forbidden i) (fun _ ↦ B ∩ W)
  let inc : I → I → Prop := fun i j ↦ match i, j with
    | .inl i, .inl j => p.batch i = p.batch j
    | _, _ => False
  have hcard : Fintype.card I ≤ M := by
    change Fintype.card (p.Request ⊕ q.Request) ≤ M
    rw [Fintype.card_sum]
    omega
  have hends (i : I) : x i ∈ W \ B ∧ y i ∈ W \ B := by
    cases i with
    | inl i => exact ⟨p.src_mem i, p.dst_mem i⟩
    | inr i => exact q.ends_mem i
  have hload (v : V) : endpointLoad Finset.univ x y v ≤ D := by
    by_cases hv : v ∈ W \ B
    · have hdeg_eq : degreeIn (p.residual ⊔ X) Finset.univ v = degreeIn p.residual s v := by
        unfold degreeIn
        congr 1
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sup_adj]
        constructor
        · rintro (h | h)
          · exact ⟨(hF (p.pairing.residual_le h)).2, h⟩
          · exact ((hx_out h).1 (Finset.mem_sdiff.mp hv).1).elim
        · exact fun h ↦ Or.inl h.2
      have hq := q.endpointLoad_le_degreeIn (S := Finset.univ) (by simp [On]) v
      rw [hdeg_eq] at hq
      exact (endpointLoad_sum p.src p.dst q.src q.dst v).le.trans
        ((p.endpointLoad_add_le hF v hq).trans (hdeg v hv))
    · suffices hz : endpointLoad Finset.univ x y v = 0 by simp [hz]
      apply Finset.sum_eq_zero
      intro i _
      have hx : v ≠ x i := fun e ↦ hv (e ▸ (hends i).1)
      have hy : v ≠ y i := fun e ↦ hv (e ▸ (hends i).2)
      simp [hx, hy]
  have hf (i : I) : (f i).card ≤ B.card + 2 * b ∧ x i ∉ f i ∧ y i ∉ f i := by
    have not_port {a : V} (ha : a ∈ W \ B) : a ∉ B ∩ W :=
      fun ha' ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp ha').1
    have hports : (B ∩ W).card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
    cases i with
    | inl i =>
      obtain ⟨hi, hx, hy⟩ := p.forbidden_bounds i
      exact ⟨(Finset.card_union_le _ _).trans
        (add_le_add hports (hi.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))),
        Finset.notMem_union.mpr ⟨not_port (p.src_mem i), hx⟩,
        Finset.notMem_union.mpr ⟨not_port (p.dst_mem i), hy⟩⟩
    | inr i => exact ⟨hports.trans (Nat.le_add_right ..),
        not_port (q.ends_mem i).1, not_port (q.ends_mem i).2⟩
  have hearlier (i : I) : (earlierIncompatible inc i).card ≤ b := by
    cases i with
    | inl i =>
      let J := Finset.univ.filter fun j : p.Request ↦ j < i ∧ p.batch j = p.batch i
      calc
        _ ≤ (J.image (Sum.inl : p.Request → I)).card := by
          apply Finset.card_le_card
          intro j hj
          obtain ⟨hlt, hinc⟩ := mem_earlierIncompatible.mp hj
          cases j with
          | inl j => exact Finset.mem_image.mpr ⟨j,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, inl_lt.mp hlt, hinc⟩, rfl⟩
          | inr j => exact hinc.elim
        _ ≤ J.card := Finset.card_image_le
        _ ≤ b := (p.card_earlier_same_batch_le i).trans (Nat.sub_le _ _)
    | inr i =>
      have hz : earlierIncompatible inc (Sum.inr i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have hh := (mem_earlierIncompatible.mp hj).2
        cases j <;> exact hh
      simp [hz]
  have hprotect ⦃j i⦄ (hlt : j < i) (hinc : inc j i) : x i ∈ f j ∧ y i ∈ f j := by
    cases j <;> cases i <;> try exact hinc.elim
    rename_i j i
    obtain ⟨hx, hy⟩ := p.protect (inl_lt.mp hlt).ne hinc
    exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hy⟩
  have hsize : ((B.card + 2 * b : ℕ) : ℝ) + (b : ℝ) * ((L : ℝ) + 1) +
      (M : ℝ) * (L : ℝ) / (T : ℝ) ≤ Λ / 8 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using budget.size
  have hdegree : ((D + 2 * T : ℕ) : ℝ) ≤ Λ / 8 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using budget.degree
  obtain ⟨routes, hr⟩ := exists_routing x y f inc (H := H) (W := W) hdense budget.alpha_pos hΛ
    budget.length budget.internal_pos hcard
    (fun i ↦ ⟨Finset.sdiff_subset (hends i).1, Finset.sdiff_subset (hends i).2⟩)
    hload hf hearlier hprotect hdegree hsize
  have hsupport (i : I) : (routes i).support.toFinset ⊆ W \ B := by
    intro v hv
    have hvW := hr.support_subset i hv
    refine Finset.mem_sdiff.mpr ⟨hvW, fun hvB ↦ Finset.disjoint_left.mp (hr.avoids i) hv ?_⟩
    have hvBW := Finset.mem_inter.mpr ⟨hvB, hvW⟩
    cases i with
    | inl i => exact Finset.mem_union_left _ hvBW
    | inr i => exact hvBW
  have hsym : Std.Symm inc := ⟨by
    intro i j h
    cases i <;> cases j <;> try exact h.elim
    exact Eq.symm h⟩
  let crossRoute (i : p.Request) : H.Walk (p.src i) (p.dst i) := routes (.inl i)
  let liftRoute (i : q.Request) : H.Walk (q.src i) (q.dst i) := routes (.inr i)
  have hcross : p.ValidRoutes crossRoute :=
    p.validRoutes_of_finset crossRoute (fun i ↦ hr.isPath (.inl i)) (fun i ↦ hsupport (.inl i))
      (fun {_ _} hn hb ↦ hr.support_disjoint_of_incompatible hsym (Sum.inl_injective.ne hn) hb)
      (fun _ _ hn ↦ hr.edge_disjoint (Sum.inl_injective.ne hn))
  have hlift := q.lift liftRoute (fun i ↦ hr.isPath (.inr i)) (fun i ↦ hsupport (.inr i))
    (fun _ _ hn ↦ hr.edge_disjoint (Sum.inr_injective.ne hn))
  let Uc := p.usedConnectors crossRoute
  let Ul := q.usedConnectors liftRoute
  let U := usedGraph Finset.univ routes
  have hUc : On Uc (W \ B) := usedGraph_on fun i _ ↦ hsupport (.inl i)
  have hUl : On Ul (W \ B) := usedGraph_on fun i _ ↦ hsupport (.inr i)
  have hU : Uc ⊔ Ul = U := by
    apply edgeSet_inj.mp
    ext e
    simp only [Uc, Ul, U, edgeSet_sup, Set.mem_union, CrossBatch.Plan.mem_edgeSet_usedConnectors,
      Lift.Plan.usedConnectors, mem_edgeSet_usedGraph, Finset.mem_univ, true_and]
    exact (Sum.exists (p := fun i : I ↦ e ∈ (routes i).edgeSet)).symm
  have hsep : Disjoint Uc Ul := by
    rw [← disjoint_edgeSet]
    refine Set.disjoint_left.mpr fun e hc hl ↦ ?_
    obtain ⟨i, hi⟩ := (p.mem_edgeSet_usedConnectors crossRoute).mp hc
    obtain ⟨j, _, hj⟩ := mem_edgeSet_usedGraph.mp hl
    exact Set.disjoint_left.mp (hr.edge_disjoint (Sum.inl_ne_inr)) hi hj
  have hf_sep {G : SimpleGraph V} (hG : On G (W \ B)) : Disjoint F G :=
    disjoint_of_no_common_adj fun {_ _} h h' ↦ p.pairing.independent
      (Finset.sdiff_subset (hG h').1) (Finset.sdiff_subset (hG h').2) h
  have hx_sep {G : SimpleGraph V} (hG : On G (W \ B)) : Disjoint X G :=
    disjoint_of_no_common_adj fun {_ _} h h' ↦ (hx_out h).1 (Finset.sdiff_subset (hG h').1)
  have hpX : Disjoint p.paired X := by
    apply disjoint_of_no_common_adj
    intro v z hp hx
    rcases (p.pairing.paired_le_crossGraph hp).2 with hv | hz
    · exact (hx_out hx).1 (Finset.sdiff_subset hv.1)
    · exact (hx_out hx).2 (Finset.sdiff_subset hz.1)
  have hpieces : Disjoint (p.paired ⊔ Uc) ((p.residual ⊔ X) ⊔ Ul) :=
    disjoint_sup_left.mpr ⟨
      disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
        ⟨disjoint_edgeSet.mp p.pairing.paired_residual_disjoint, hpX⟩,
        (hf_sep hUl).mono_left p.pairing.paired_le⟩,
      disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr
        ⟨(hf_sep hUc).symm.mono_right p.pairing.residual_le, (hx_sep hUc).symm⟩, hsep⟩⟩
  have hpack : Packed (p.paired ⊔ Uc) ((W.card : ℝ) + (M : ℝ) / b) := by
    refine (p.pack_le_cluster crossRoute hF hcross).mono (add_le_add_right ?_ _)
    calc
      _ ≤ (edgeCount (Lift.crossGraph F W) : ℝ) / (b : ℝ) := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right (div_le_self (by positivity) (by norm_num)) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcut) (by positivity)
  have hcombined : ((p.residual ⊔ X) ⊔ Ul) ⊔ (p.paired ⊔ Uc) = (F ⊔ X) ⊔ U := by
    calc
      _ = (p.paired ⊔ p.residual) ⊔ X ⊔ (Uc ⊔ Ul) := by ac_rfl
      _ = _ := by rw [p.pairing.paired_sup_residual, hU]
  exact ⟨U, usedGraph_le _ _, usedGraph_on fun i _ ↦ hsupport i, hr.degree_le,
    hcombined ▸ hlift.sup hpack hpieces.symm⟩

end Erdos184.CrossReduction
