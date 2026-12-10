import Submission.FlagLower

/-! A power asymptotic propagates the lower bound on the field orders to *all* large
orders. Discarding edges on the midpoint orders, it suffices to apply the inverse
theorem exactly at the critical density. -/
noncomputable section
namespace FlagEndpoint
open SimpleGraph FlagGraph713 FlagLower FamilyPhase713 Filter Asymptotics Finset Topology
open scoped Classical

def order (k j : ℕ) : ℕ := cap k * mid j
def peak (k : ℕ) : ℝ := Real.sqrt (cap k) / 2

theorem peak_pos (k : ℕ) : 0 < peak k :=
  div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (cap_pos k))) (by norm_num)

theorem tendsto_orders (k : ℕ) : Tendsto (order k) atTop atTop :=
  tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_left (mid j) (cap_pos k)) tendsto_mid

theorem propagate (k : ℕ) {a c : ℝ} (hc : 0 < c)
    (he : (fun n : ℕ ↦ (extremalNumber n (HFin k) : ℝ)) ~[atTop] (fun n ↦ c*(n:ℝ)^a)) :
    ∀ b < peak k, ∀ᶠ n : ℕ in atTop, b < norm k n := by
  have hpow : norm k ~[atTop] fun n : ℕ ↦ c*(n:ℝ)^(a-3/2) := Fano713.normalize_power he
  rcases lt_trichotomy a (3/2:ℝ) with hlt | h | hgt
  · have hz := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have h0 : Tendsto (norm k) atTop (𝓝 0) := hpow.tendsto_nhds_iff.mpr (by
      simpa [Function.comp_def,neg_sub] using hz.const_mul c)
    exact False.elim (not_le_of_gt (peak_pos k) (peak_le_of_tendsto k (h0.comp (tendsto_peak_orders k))))
  · subst a
    have hlim : Tendsto (norm k) atTop (𝓝 c) := hpow.tendsto_nhds_iff.mpr (by simp)
    have hpc : peak k ≤ c := peak_le_of_tendsto k (hlim.comp (tendsto_peak_orders k))
    exact fun _ hb ↦ hlim.eventually_const_lt (hb.trans_le hpc)
  · have ht := hpow.tendsto_atTop_iff.mpr <| Tendsto.const_mul_atTop hc <|
      (tendsto_rpow_atTop (sub_pos.mpr hgt)).comp tendsto_natCast_atTop_atTop
    exact fun b _ ↦ ht.eventually_gt_atTop b

/-- Every smaller edge count can be achieved without introducing a forbidden subgraph. -/
theorem realize_count {W : Type*} {H : SimpleGraph W} (hnon : H ≠ ⊥)
    {n t : ℕ} (ht : t ≤ extremalNumber n H) :
    ∃ G : SimpleGraph (Fin n), H.Free G ∧ #G.edgeFinset = t := by
  obtain ⟨G, hdec, hG⟩ := exists_isExtremal_free (V := Fin n) hnon
  let _ := hdec
  obtain ⟨hfree, hcard⟩ := isExtremal_free_iff.mp hG
  rw [Fintype.card_fin] at hcard
  have hle : t ≤ #G.edgeFinset := by omega
  obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hle
  let D := G.deleteEdges (↑(G.edgeFinset \ s) : Set _)
  refine ⟨D, fun h ↦ hfree (h.mono_right (deleteEdges_le ..)), ?_⟩
  have hh : D.edgeFinset = s := by
    dsimp only [D]; rw [edgeFinset_deleteEdges]; exact Finset.sdiff_sdiff_eq_self hs
  convert! hh ▸ hsc

theorem realize_mid (k : ℕ) {a c : ℝ} (hc : 0 < c)
    (he : (fun n : ℕ ↦ (extremalNumber n (HFin k) : ℝ)) ~[atTop] (fun n ↦ c*(n:ℝ)^a)) :
    ∃ G : (j : ℕ) → SimpleGraph (Fin (order k j)), (∀ j, (H k).Free (G j)) ∧
      Tendsto (fun j ↦ ((G j).edgeFinset.card:ℝ) / (order k j : ℝ)^(3/2:ℝ)) atTop (𝓝 (peak k)) := by
  let p := peak k
  let w (j : ℕ) : ℝ := (order k j : ℝ)^(3/2:ℝ)
  have wpos (j) : 0 < w j := by
    have ho : 0 < order k j := Nat.mul_pos (cap_pos k) (by dsimp [mid,Fano713.nVerts]; positivity)
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr ho) _
  let m (j : ℕ) := min (extremalNumber (order k j) (HFin k)) ⌊p * w j⌋₊
  have hnon : HFin k ≠ ⊥ := by
    intro hh; have h := HFin_two_edges k; have heq : (HFin k).edgeFinset = ∅ := by rw [edgeFinset_eq_empty]; exact hh
    rw [heq, card_empty] at h; omega
  choose G hG hcard using fun j ↦ realize_count hnon (show m j ≤ _ from min_le_left ..)
  refine ⟨G,fun j ↦ (hG j).congr_left (HIso k), ?_⟩
  simp_rw [hcard]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let b' := (b+p)/2
    have hbb : b < b' := by dsimp [b', p]; linarith
    have hbp : b' < p := by dsimp [b',p]; linarith
    have hl := (tendsto_orders k).eventually (propagate k hc he b' hbp)
    have hw : Tendsto w atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_orders k))
    have hgap := (hw.const_div_atTop (1:ℝ)).eventually_lt_const (sub_pos.mpr (hbb.trans hbp))
    filter_upwards [hl,hgap] with j hj hδ
    change b < ((m j : ℕ):ℝ) / w j
    rw [lt_div_iff₀ (wpos j)]
    change b * w j < ((min _ _ : ℕ):ℝ)
    rw [Nat.cast_min, lt_min_iff]
    refine ⟨(lt_div_iff₀ (wpos j)).mp (hbb.trans hj),?_⟩
    have h1 := (div_lt_iff₀ (wpos j)).mp hδ
    have h2 := Nat.lt_floor_add_one (p * w j)
    linarith
  · intro b hb
    filter_upwards with j
    apply lt_of_le_of_lt _ hb
    change ((m j:ℕ):ℝ) / w j ≤ p
    rw [div_le_iff₀ (wpos j)]
    exact (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (mul_nonneg (peak_pos k).le (wpos j).le))

theorem disproof_of_no_mid (k : ℕ)
    (hno : ¬ ∃ G : (j : ℕ) → SimpleGraph (Fin (order k j)), (∀ j, (H k).Free (G j)) ∧
      Tendsto (fun j ↦ ((G j).edgeFinset.card:ℝ)/(order k j:ℝ)^(3/2:ℝ)) atTop (𝓝 (peak k))) :
    ¬ ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ a c : ℝ, a ∈ Set.Ico 1 2 ∧ 0 < c ∧
        (fun n : ℕ ↦ (extremalNumber n G:ℝ)) ~[atTop] (fun n ↦ c*(n:ℝ)^a) := by
  intro h
  obtain ⟨a,c,_,hc,he⟩ := h (q k) (HFin k) (HFin_isBipartite k) (HFin_two_edges k)
  exact hno (realize_mid k hc he)

end FlagEndpoint
