import FormalConjecturesUtil

/-! # Almost regular witnesses for superlinear extremal upper bounds

This is the usual density-increment regularization: discard exceptional degrees when they
contribute few edges, and otherwise a much smaller induced subgraph has larger normalized density.
-/

open SimpleGraph Finset Fintype Filter Asymptotics
noncomputable section
open scoped Classical
namespace Erdos571.Regularize

/-- Cover every edge by the block outside `U` or by a block `U ∪ T` with `T` a partition class. -/
private theorem edge_cover {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (P : Finpartition (univ : Finset V)) :
    #G.edgeFinset ≤ #(G.induce (↑(Uᶜ) : Set V)).edgeFinset +
      ∑ T ∈ P.parts, #(G.induce (↑(U ∪ T) : Set V)).edgeFinset := by
  let inside (T : Finset V) := G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ T)
  have hpart (v : V) : ∃ T ∈ P.parts, v ∈ T := by
    have h : v ∈ P.parts.biUnion id := by rw [P.biUnion_parts]; simp
    exact mem_biUnion.mp h
  have hcover : G.edgeFinset ⊆ inside Uᶜ ∪ P.parts.biUnion (fun T ↦ inside (U∪T)) := by
    intro e he
    have haux (x y : V) (he : s(x,y) ∈ G.edgeFinset) : s(x,y) ∈ inside Uᶜ ∪ P.parts.biUnion (fun T ↦ inside (U∪T)) := by
      by_cases hx : x ∈ U
      · obtain ⟨T,hT,hy⟩ := hpart y
        exact mem_union_right _ (mem_biUnion.mpr ⟨T,hT,mem_filter.mpr ⟨he,by simp [Sym2.toFinset_mk_eq,Finset.insert_subset_iff,hx,hy]⟩⟩)
      by_cases hy : y ∈ U
      · obtain ⟨T,hT,hx'⟩ := hpart x
        exact mem_union_right _ (mem_biUnion.mpr ⟨T,hT,mem_filter.mpr ⟨he,by simp [Sym2.toFinset_mk_eq,Finset.insert_subset_iff,hx',hy]⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨he,by simp [Sym2.toFinset_mk_eq,Finset.insert_subset_iff,hx,hy]⟩)
    exact Sym2.ind haux e he
  have hcard (T : Finset V) : #(inside T) = #(G.induce (T : Set V)).edgeFinset := G.card_filter_edgeFinset_toFinset_subset T
  simpa only [hcard] using (Finset.card_le_card hcover).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le ..) _))

/-- After a high-degree cutoff, failure of an almost-regular subgraph forces a small edge count. -/
private theorem discard_low {A : Type*} (H : SimpleGraph A) (K : ℕ) (D : ℝ) (C : ℝ)
    (β : ℝ) (hβ : 0 ≤ β) (hC : 0 ≤ C) (N : ℕ) (hND : C * (N:ℝ)^β ≤ D)
    (bound : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), H.Free G → 0<n →
      (∀v, G.degree v ≤ K * G.minDegree) → (G.minDegree : ℝ) ≤ C*(n:ℝ)^β)
    {V : Type} [Fintype V] (G : SimpleGraph V) (hn : Fintype.card V ≤ N) (hG : H.Free G)
    (hmax : ∀v, (G.degree v : ℝ) ≤ K*D) : (#G.edgeFinset : ℝ) ≤ Fintype.card V * D := by
  generalize hc : Fintype.card V = n at hn ⊢
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    rcases isEmpty_or_nonempty V with he | he
    · have : n = 0 := by simp [← hc]
      subst n; simp [show G = ⊥ by exact Subsingleton.elim _ _]
    have hex : ∃ v, (G.degree v : ℝ) ≤ D := by
      by_contra! h
      obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
      have hd : D < (G.minDegree : ℝ) := hv ▸ h v
      letI : DecidableRel (G.map (Fintype.equivFin V)).Adj := fun _ _ ↦ Classical.propDecidable _
      let iso := Iso.map (Fintype.equivFin V) G
      have hf : H.Free _ := (fun h' ↦ hG (h'.trans ⟨iso.symm.toCopy⟩) : H.Free (G.map (Fintype.equivFin V)))
      have hreg : ∀ w, (G.map (Fintype.equivFin V)).degree w ≤ K * (G.map (Fintype.equivFin V)).minDegree := by
        intro w
        obtain ⟨v,rfl⟩ := iso.surjective w
        rw [← iso.minDegree_eq, iso.degree_eq]
        exact_mod_cast ((hmax v).trans (mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg _)))
      have hmin := bound _ _ hf Fintype.card_pos hreg
      rw [← iso.minDegree_eq] at hmin
      have : C * (Fintype.card V : ℝ)^β ≤ C *(N:ℝ)^β := by gcongr; exact_mod_cast hc ▸ hn
      linarith
    obtain ⟨v,hv⟩ := hex
    let W : Set V := {v}ᶜ
    let J := G.induce W
    have hW : Fintype.card W + 1 = n := by
      rw [← hc, Fintype.card_compl_set]; simp [Nat.sub_add_cancel (Fintype.card_pos_iff.mpr he)]
    have hsmaller : Fintype.card W < n := by omega
    have hJ : H.Free J := fun hh ↦ hG (hh.trans ⟨Copy.induce G W⟩)
    have hJmax (y : W) : (J.degree y : ℝ) ≤ K * D := by
      exact (Nat.cast_le.mpr ((Copy.induce G W).degree_le y)).trans (hmax _)
    have hj := ih _ hsmaller J hJ hJmax rfl (by omega)
    have hh : #J.edgeFinset + G.degree v = #G.edgeFinset := by
      rw [show #J.edgeFinset = #G.edgeFinset - G.degree v by
        exact (G.card_edgeFinset_induce_compl_singleton v).trans (G.card_edgeFinset_deleteIncidenceSet v)]
      exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)
    have hs : ((Fintype.card W : ℕ) : ℝ) + 1 = n := by exact_mod_cast hW
    rw [← hh, Nat.cast_add, ← hs, add_mul, one_mul]; exact add_le_add hj hv

end Erdos571.Regularize

namespace Erdos571

/-- It is sufficient to prove a superlinear extremal estimate in almost-regular graphs. -/
theorem upper_of_almost_regular {A : Type*} (H : SimpleGraph A) {β : ℝ} (hβ : 0<β)
    (bound : ∀ K : ℕ, ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), H.Free G → 0<n →
      (∀v, G.degree v ≤ K * G.minDegree) → (G.minDegree : ℝ) ≤ C*(n:ℝ)^β) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ ↦ (n:ℝ) ^ (1+β)) := by
  have hr : ∃ R : ℕ, 3 < R ∧ 2 * (3:ℝ)^(1+β) ≤ (R:ℝ)^β := by
    have h := (tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (Filter.Eventually.and (eventually_gt_atTop 3)
      (h.eventually_ge_atTop (2 * (3:ℝ)^(1+β)))).exists
  obtain ⟨R,hR,hRpow⟩ := hr
  let K := 8 * R
  obtain ⟨C0,hC0⟩ := bound K
  let C := max C0 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let B := (R:ℝ) + 4*C
  have hB : 0 < B := by dsimp [B]; positivity
  have hrpos : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hK : (K:ℝ) = 8 * (R:ℝ) := by dsimp [K]; push_cast; rfl
  have hV : ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = n → ∀ G : SimpleGraph V,
      H.Free G → (#G.edgeFinset : ℝ) ≤ B * (n:ℝ) ^ (1+β) := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V inst hn G hG
      rcases isEmpty_or_nonempty V with he | he
      · have h0 : n = 0 := hn ▸ Fintype.card_eq_zero
        have hbot : G = ⊥ := Subsingleton.elim _ _
        simp [h0,hbot,Real.zero_rpow (show (1:ℝ)+β≠0 by linarith)]
      have hnp : (0:ℝ) < n := Nat.cast_pos.mpr (hn ▸ Fintype.card_pos)
      have hβ1 : 0 ≤ (1:ℝ)+β := by linarith
      have hscale : (n:ℝ)^(1+β) = n * (n:ℝ)^β := by rw [Real.rpow_add hnp,Real.rpow_one]
      by_cases hRn : R ≤ n
      · by_contra! bad
        let E := (#G.edgeFinset : ℝ)
        let D := E / (4*n)
        have hE : 0<E := lt_trans (by positivity : 0 < B*(n:ℝ)^(1+β)) bad
        have hD : 0<D := by dsimp [D]; positivity
        have hEeq : E = 4*(n:ℝ)*D := by dsimp [D]; field_simp
        have hND : C*(n:ℝ)^β ≤ D := by
          apply le_of_lt; dsimp [D]; apply (lt_div_iff₀ (by positivity)).mpr
          dsimp [E]; dsimp [B] at bad; rw [hscale] at bad
          nlinarith [(Nat.cast_nonneg (α := ℝ) R), mul_nonneg (Nat.cast_nonneg (α := ℝ) R)
              (mul_nonneg hnp.le (Real.rpow_nonneg hnp.le β))]
        let U := univ.filter fun v : V ↦ K*D < (G.degree v : ℝ)
        have hU : (#U:ℝ) ≤ n / (R:ℝ) := by
          have main : (#U:ℝ) * (K*D) ≤ 2*E := calc
            _ = ∑ _ ∈ U, (K*D) := by simp
            _ ≤ ∑ x ∈ U, (G.degree x:ℝ) := sum_le_sum fun _ h ↦ (mem_filter.mp h).2.le
            _ ≤ ∑ x, (G.degree x:ℝ) := sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
            _ = _ := by dsimp [E]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
          rw [le_div_iff₀ hrpos]
          by_contra! hh; rw [hEeq,hK] at main; nlinarith [mul_lt_mul_of_pos_right hh hD]
        obtain ⟨P,hP,hPn⟩ := Finpartition.exists_equipartition_card_eq (univ:Finset V) (n:=R)
           (by omega) (by simpa [hn] using hRn)
        let W (T : Finset V) := U∪T
        have hTW (T) (hT:T∈P.parts) : (#(W T):ℝ) ≤ (3*n)/R := by
          have := hP.card_part_le_average_add_one hT
          rw [card_univ,hn,hPn] at this
          have hT1 : (#T : ℝ) ≤ (n:ℝ)/(R:ℝ) + 1 := by
            exact (by exact_mod_cast this : (#T:ℝ) ≤ (n/R:ℕ)+1).trans (add_le_add_left (Nat.cast_div_le (α := ℝ)) 1)
          have hrn : (1:ℝ) ≤ (n:ℝ)/R := (le_div_iff₀ hrpos).mpr (by simpa using (Nat.cast_le.mpr hRn : (R:ℝ) ≤ n))
          have hw : (#(W T):ℝ) ≤ #U + (#T:ℝ) := by exact_mod_cast card_union_le U T
          rw [mul_div_assoc]; linarith
        have hstep (T) (hT:T∈P.parts) : (#(G.induce (W T : Set V)).edgeFinset:ℝ) ≤
               B * ((3*n:ℝ)/R)^(1+β) := by
          have hsize : #(W T)<n := by
            apply Nat.cast_lt (α:=ℝ).mp
            exact lt_of_le_of_lt (hTW T hT) ((div_lt_iff₀ hrpos).mpr (by
              have h3 : (3:ℝ) < R := by exact_mod_cast hR
              nlinarith [mul_lt_mul_of_pos_left h3 hnp]))
          have hfree : H.Free (G.induce (W T : Set V)) := fun hh ↦ hG (hh.trans ⟨Copy.induce G _⟩)
          refine (ih (#(W T)) hsize (W T : Set V) (by simp) _ hfree).trans ?_
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (hTW T hT) hβ1) hB.le
        have hout : (#(G.induce (↑(Uᶜ) : Set V)).edgeFinset : ℝ) ≤ n*D := by
          let J := G.induce (↑(Uᶜ) : Set V)
          have hcard : Fintype.card (↑(Uᶜ) : Set V) ≤ n := by exact (Fintype.card_subtype_le _).trans_eq hn
          refine (Regularize.discard_low H K D C β hβ.le hC.le n hND (fun m J' hf hp hreg ↦ (hC0 m J' hf hp hreg).trans
            (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (Nat.cast_nonneg m) _)))
            J hcard (fun hh ↦ hG (hh.trans ⟨Copy.induce G _⟩)) ?_).trans ?_
          · intro v
            have hv : ¬ (K:ℝ)*D < G.degree v.val := by simpa [U] using v.property
            exact (Nat.cast_le.mpr ((Copy.induce G (↑(Uᶜ) : Set V)).degree_le v)).trans (le_of_not_gt hv)
          · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hD.le
        have hcover : E ≤ n*D + R * (B * ((3*n:ℝ)/R)^(1+β)) := by
          have hc : E ≤ (#(G.induce (↑(Uᶜ) : Set V)).edgeFinset : ℝ) +
              ∑ T ∈ P.parts, (#(G.induce (↑(W T) : Set V)).edgeFinset : ℝ) := by
            dsimp [E, W]; exact_mod_cast Regularize.edge_cover G U P
          apply hc.trans (add_le_add hout ?_)
          simpa [hPn] using (sum_le_sum (s := P.parts) (g := fun _ ↦ B * ((3*n:ℝ)/R)^(1+β)) hstep)
        have hcalc : R * (B * ((3*n:ℝ)/R)^(1+β)) ≤ B*(n:ℝ)^(1+β)/2 := by
          rw [Real.div_rpow (by positivity) hrpos.le, Real.mul_rpow (by positivity) hnp.le,
            Real.rpow_add hrpos, Real.rpow_one]
          have hRp : 0 < (R:ℝ)^β := by positivity
          field_simp; nlinarith [mul_nonneg (by positivity : 0 ≤ ↑R*B*(n:ℝ)^(1+β)) (sub_nonneg.mpr hRpow)]
        change B * (n:ℝ) ^ (1+β) < E at bad; linarith
      · have he2 : (#G.edgeFinset:ℝ) ≤ (n:ℝ)^2 := by
          exact_mod_cast G.card_edgeFinset_le_card_choose_two.trans (by rw [hn]; exact Nat.choose_le_pow n 2)
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn ▸ Fintype.card_pos)
        have hb1 := Real.one_le_rpow hn1 hβ.le
        have hnr : (n:ℝ) ≤ R := by exact_mod_cast Nat.le_of_not_ge hRn
        rw [hscale]; dsimp [B]; nlinarith [mul_le_mul_of_nonneg_right hnr hnp.le,
          mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) hnp.le) (sub_nonneg.mpr hb1),
          mul_nonneg (mul_nonneg hC.le hnp.le) (Real.rpow_nonneg hnp.le β)]
  apply Asymptotics.isBigO_iff.mpr; refine ⟨B, Filter.Eventually.of_forall fun n ↦ ?_⟩
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro G inst hG
  cases Subsingleton.elim inst (fun x y ↦ Classical.propDecidable (G.Adj x y))
  exact hV _ _ rfl G hG

end Erdos571
