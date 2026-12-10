import Submission.RegularMin
import Submission.RegularPart

/-!
# Almost-regularization for power-law edge bounds

Maximize the power-normalized edge count of an induced subgraph. The vertices
with unusually high degree contribute few edges, by averaging over small
subsets of the remaining vertices. After deleting them, minimum-degree pruning
leaves an almost regular induced subgraph of the requisite minimum degree.
-/

open Filter Finset Fintype SimpleGraph
open scoped Asymptotics

namespace Erdos571.Regular

private lemma exists_factor {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ m : ℝ, 0 ≤ m →
      (B : ℝ) * (3 * m / B) ^ (1+ε) ≤ m ^ (1+ε) / 4 := by
  obtain ⟨B, hB⟩ := exists_nat_gt ((4 * (3:ℝ)^(1+ε))^ε⁻¹)
  have hBp : (0 : ℝ) < B := (Real.rpow_pos_of_pos (by positivity) _).trans hB
  have hc : 4 * (3:ℝ)^(1+ε) ≤ (B:ℝ)^ε := by
    simpa only [Real.rpow_inv_rpow (by positivity : 0 ≤ 4 * (3:ℝ)^(1+ε)) hε.ne'] using
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hB.le hε.le
  refine ⟨B, by exact_mod_cast hBp, fun m hm ↦ ?_⟩
  rw [Real.div_rpow (by positivity) hBp.le, Real.mul_rpow (by norm_num) hm,
    Real.rpow_add hBp, Real.rpow_one]
  have hBp' := Real.rpow_pos_of_pos hBp ε
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hm (1+ε)),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hm (1+ε))) hBp.le]

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma split_count (S H : Finset V) (hH : H ⊆ S) :
    (G.interedges S S).card ≤ (G.interedges (S \ H) (S \ H)).card +
      2 * (G.interedges H S).card := by
  let A := S \ H
  have split (T : Finset V) : (G.interedges A T).card + (G.interedges H T).card =
      (G.interedges S T).card := by simpa only [← sum_filter_adj] using
        (sum_sdiff (f := fun x ↦ (T.filter (G.Adj x)).card) hH)
  have swap (s t : Finset V) : (G.interedges s t).card = (G.interedges t s).card := by
    have := G.symm
    exact Rel.card_interedges_comm (r := G.Adj) _ _
  have hmono : (G.interedges H A).card ≤ (G.interedges H S).card :=
    card_le_card (G.interedges_mono (by rfl) sdiff_subset)
  have h₁ := split S
  have h₂ := split A
  rw [swap S A] at h₂
  change _ ≤ (G.interedges A A).card + _
  omega

private lemma choose_dense_subset [Fintype V] [Nonempty V] (ε : ℝ) (D₀ : ℝ)
    (hD₀ : 0 < D₀) (hdense : D₀ * (Fintype.card V : ℝ)^(1+ε) < (G.edgeFinset.card : ℝ)) :
    ∃ S : Finset V, S.Nonempty ∧ ∃ c : ℝ, D₀ < c ∧
      (G.interedges S S).card = c * (S.card:ℝ)^(1+ε) ∧
      ∀ U : Finset V, ((G.interedges U U).card:ℝ) ≤ c * (U.card:ℝ)^(1+ε) := by
  let normed (S : Finset V) := ((G.interedges S S).card : ℝ) / (S.card:ℝ)^(1+ε)
  obtain ⟨S, _, hS⟩ := (univ : Finset (Finset V)).exists_max_image normed univ_nonempty
  have hub (U : Finset V) := hS U (mem_univ _)
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hd : D₀ < normed univ := by
    unfold normed
    rw [univ_interedges_card_eq, card_univ, lt_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
    push_cast
    linarith [Nat.cast_nonneg G.edgeFinset.card (α:=ℝ)]
  have hSc := hd.trans_le (hub univ)
  have hSe : S.Nonempty := by
    by_contra! hn
    rw [hn] at hSc
    simp [normed] at hSc
    linarith
  refine ⟨S,hSe,normed S,hSc,?_, fun U ↦ ?_⟩
  · exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hSe.card_pos) _).ne').symm
  by_cases hn : U.Nonempty
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn.card_pos) _)).mp (hub U)
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp only [SimpleGraph.interedges, Rel.interedges_empty_left, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (hD₀.trans hSc).le (Real.rpow_nonneg (by norm_num) _)

private lemma remove_high_degree (S : Finset V) (hn : S.Nonempty) (e c ε : ℝ) (he : 0 < e)
    (hse : ((G.interedges S S).card : ℝ) = e) (hc : 0 ≤ c)
    (hscale : e = c * (S.card:ℝ)^(1+ε))
    (hmax : ∀ U : Finset V, ((G.interedges U U).card:ℝ) ≤ c * (U.card:ℝ)^(1+ε))
    (B : ℕ) (hB : 0 < B) (hε : 0 < ε)
    (hfac : ∀ m : ℝ, 0 ≤ m → (B : ℝ) * (3*m/B)^(1+ε) ≤ m^(1+ε)/4) :
    ∃ A ⊆ S, e / 2 ≤ ((G.interedges A A).card : ℝ) ∧
      ∀ x ∈ A, ((S.filter (G.Adj x)).card : ℝ) ≤ B*(e/S.card) := by
  classical
  let H := S.filter fun x ↦ B*(e/S.card) < ((S.filter (G.Adj x)).card:ℝ)
  have hH : H ⊆ S := filter_subset ..
  have hm : (0:ℝ) < S.card := Nat.cast_pos.mpr hn.card_pos
  have hBp : (0:ℝ) < B := Nat.cast_pos.mpr hB
  have hdeg (x) (hx : x ∈ H) : B*(e/S.card) ≤ ((S.filter (G.Adj x)).card:ℝ) :=
    (mem_filter.mp hx).2.le
  have est : (H.card:ℝ) * (B*(e/S.card)) ≤ e := calc
    _ ≤ ∑ x ∈ H, ((S.filter (G.Adj x)).card:ℝ) := by
      simpa only [nsmul_eq_mul] using card_nsmul_le_sum H _ _ hdeg
    _ ≤ ∑ x ∈ S, ((S.filter (G.Adj x)).card:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hH (fun _ _ _ ↦ by positivity)
    _ = e := by rw [← Nat.cast_sum, sum_filter_adj, hse]
  have hcH : (H.card:ℝ) ≤ (S.card:ℝ)/B := by
    apply (le_div_iff₀ hBp).mpr
    have hs : (H.card:ℝ) * B * e ≤ e*(S.card:ℝ) := by
      rw [← div_le_iff₀ hm]; simpa only [mul_div_assoc,mul_assoc] using est
    exact (le_of_mul_le_mul_right (by simpa only [mul_comm e] using hs) he)
  have hHsmall : ((G.interedges H S).card : ℝ) ≤ e/4 := by
    by_cases hBS : B ≤ S.card
    · obtain ⟨U,_,hcard,hcnt⟩ := choose_small_set G S H hH B hB hBS hcH
      calc
        _ ≤ (B:ℝ) * _ := hcnt
        _ ≤ B * (c * (U.card:ℝ)^(1+ε)) := mul_le_mul_of_nonneg_left (hmax U) hBp.le
        _ ≤ B * (c * (3*S.card/B:ℝ)^(1+ε)) := by gcongr
        _ = c * (B*(3*S.card/B:ℝ)^(1+ε)) := by ring
        _ ≤ c * ((S.card:ℝ)^(1+ε)/4) := mul_le_mul_of_nonneg_left (hfac _ hm.le) hc
        _ = e/4 := by rw [hscale]; ring
    · have hBS' : (S.card:ℝ) < B := by exact_mod_cast Nat.lt_of_not_ge hBS
      have hh := hcH.trans_lt ((div_lt_one hBp).mpr hBS')
      have hhl : H.card < 1 := by exact_mod_cast hh
      have hz : H.card = 0 := by omega
      rw [card_eq_zero.mp hz]
      simp only [SimpleGraph.interedges, Rel.interedges_empty_left, Finset.card_empty, Nat.cast_zero]
      positivity
  refine ⟨S \ H, sdiff_subset, ?_, fun x hx ↦ ?_⟩
  · have hs : e ≤ ((G.interedges (S \ H) (S \ H)).card:ℝ) + 2*((G.interedges H S).card:ℝ) := by
      rw [← hse]; exact_mod_cast split_count G S H hH
    linarith
  · exact le_of_not_gt fun bad ↦ (mem_sdiff.mp hx).2 <| mem_filter.mpr ⟨(mem_sdiff.mp hx).1,bad⟩

/-- Reduction for proving an upper Turán bound: it is enough to force the forbidden
pattern in a host with degree range `[d,K*d]` and `d` at least a large constant
times the desired power of its order. -/
theorem isBigO_extremal_of_regNat {W : Type*} (F : SimpleGraph W)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ K : ℕ, 0 < K → ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), 0 < d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
        C * (Fintype.card V:ℝ)^ε ≤ d → F ⊑ G) :
    (fun n : ℕ ↦ (extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n:ℝ)^(1+ε)) := by
  obtain ⟨B,hB,hfac⟩ := exists_factor hε
  obtain ⟨C,hC,hC_reg⟩ := h (8*B) (by positivity)
  apply Asymptotics.IsBigO.of_bound (8*C)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have : NeZero n := ⟨by omega⟩
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg F (by positivity)]
  intro G _ hfree
  by_contra! hlarge
  classical
  obtain ⟨S,hS,c,hbig,hs_eq,hs_max⟩ := choose_dense_subset G ε (8*C) (by positivity) hlarge
  let e : ℝ := (G.interedges S S).card
  have hscale : e = c*(S.card:ℝ)^(1+ε) := hs_eq
  have hm : (0:ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hcpos : 0 < c := (by positivity : (0:ℝ)<8*C).trans hbig
  have he : 0 < e := hscale ▸ mul_pos hcpos (Real.rpow_pos_of_pos hm _)
  obtain ⟨A,hAS,hden,hAhigh⟩ := remove_high_degree G S hS e c ε he rfl hcpos.le hscale
    hs_max B hB hε hfac
  have hwork : e / (4*S.card) * A.card < ((G.interedges A A).card:ℝ) := calc
    _ ≤ e/(4*S.card)*S.card := by gcongr
    _ = e/4 := by field_simp
    _ < e/2 := by linarith
    _ ≤ _ := hden
  obtain ⟨T,hTA,hT,hlo⟩ := choose_min_degree G A (e/(4*S.card)) hwork
  have : Nonempty T := hT.to_subtype
  let J := G.induce (T : Set (Fin n))
  let d : ℕ := J.minDegree
  have lower (x : T) : e/(4*S.card)/2 ≤ (J.degree x:ℝ) := by
    simpa only [J, induce_degree] using hlo x x.2
  have hsmall : e/(4*S.card)/2 ≤ (d : ℝ) := by
    obtain ⟨x,hx⟩ := J.exists_minimal_degree_vertex
    simpa only [d,hx] using lower x
  have hd : 0 < d := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < e/(4*S.card)/2) hsmall)
  have hd_big : C * (Fintype.card T:ℝ)^ε ≤ d := by
    calc
      _ ≤ C * (S.card:ℝ)^ε := by
        rw [Fintype.card_coe]; gcongr; exact hTA.trans hAS
      _ ≤ (c/8)*(S.card:ℝ)^ε := by gcongr; linarith
      _ = e/(4*S.card)/2 := by rw [hscale, Real.rpow_add hm, Real.rpow_one]; field_simp; ring
      _ ≤ _ := hsmall
  have hd_high (x : T) : J.degree x ≤ (8*B)*d := by
    have hm2 : (J.degree x:ℝ) ≤ B*(e/S.card) := calc
      _ ≤ ((S.filter (G.Adj x.val)).card:ℝ) := by
        rw [show J.degree x = _ from induce_degree G T x]
        exact_mod_cast card_le_card (filter_subset_filter _ (hTA.trans hAS))
      _ ≤ _ := hAhigh x (hTA x.2)
    have heq : e/(4*S.card)/2 = (e/S.card)/8 := by ring
    rw [heq] at hsmall
    have h8 : e/S.card ≤ 8*(d:ℝ) := by linarith
    have hfin : (J.degree x : ℝ) ≤ (8*(B:ℝ))*d := by
      calc
        _ ≤ _ := hm2
        _ ≤ (B:ℝ) * (8*(d:ℝ)) := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg B)
        _ = _ := by ring
    exact_mod_cast hfin
  exact hfree ((hC_reg J d hd (fun v ↦ ⟨J.minDegree_le_degree v,hd_high v⟩) hd_big).trans
    (SimpleGraph.Embedding.induce (G:=G) (T:Set (Fin n))).isContained)

end Erdos571.Regular
