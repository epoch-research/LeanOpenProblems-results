import Submission.FamilyPhase713
/-! # The two-forbidden-graph extremal sequence has no pure-power asymptotic

This result concerns the family `{cycleGraph 4, Fano713.J}` and does not
claim the same behavior for either forbidden graph on its own.
-/
noncomputable section
namespace Family713
open Filter SimpleGraph Finset Asymptotics Topology
open Fano713 FamilyPhase713 DesignTrim713 QuadrangleLatin713
open scoped Classical

/-- Graphs avoiding both obstructions simultaneously, by ordinary subgraph containment. -/
def allowed (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  univ.filter (fun G ↦ (cycleGraph 4).Free G ∧ J.Free G)
/-- Extremal number on `Fin n` for the specified two-member family. -/
def g (n : ℕ) : ℕ := (allowed n).sup (#·.edgeFinset)

theorem extrema (n : ℕ) : ∃ G : SimpleGraph (Fin n), (cycleGraph 4).Free G ∧ J.Free G ∧ #G.edgeFinset = g n := by
  have hJ : J ≠ ⊥ := by
    intro h; have hadj : J.Adj 0 7 := by decide
    simp [h] at hadj
  have hC : cycleGraph 4 ≠ ⊥ := by
    intro h; have hed : (cycleGraph 4).Adj 0 1 := by decide
    simp [h] at hed
  have hne : (allowed n).Nonempty := ⟨⊥,by simpa [allowed] using And.intro (free_bot hC (β:=Fin n)) (free_bot hJ)⟩
  obtain ⟨G,hG,he⟩ := (allowed n).exists_mem_eq_sup hne (#·.edgeFinset)
  have ⟨hc,hj⟩ : (cycleGraph 4).Free G ∧ J.Free G := by simpa [allowed] using hG
  exact ⟨G,hc,hj,he.symm⟩

theorem bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hC : (cycleGraph 4).Free G) (hJ : J.Free G) : #G.edgeFinset ≤ g (Fintype.card V) := by
  let e := Fintype.equivFin V
  let G' := G.map e.toEmbedding
  have i : G ≃g G' := Iso.map e G
  have hh : G' ∈ allowed _ := by simpa [allowed] using And.intro (hC.congr_right i.symm) (hJ.congr_right i.symm)
  rw [i.card_edgeFinset_eq]; convert! le_sup (f:= (#·.edgeFinset)) hh

theorem polarity_linear (K : Type*) [Field K] : Linear (polarity K) := by
  rintro ⟨a,r⟩ ⟨b,s⟩ ⟨c,t⟩ ⟨d,u⟩ hab h₁ h₂ h₃ h₄
  obtain ⟨_,h₁⟩ := polarity_adj.mp h₁; obtain ⟨_,h₂⟩ := polarity_adj.mp h₂
  obtain ⟨_,h₃⟩ := polarity_adj.mp h₃; obtain ⟨_,h₄⟩ := polarity_adj.mp h₄
  dsimp only at h₁ h₂ h₃ h₄
  have hz : (a-b)*(c-d) = 0 := by linear_combination h₂-h₁+h₃-h₄
  rcases mul_eq_zero.mp hz with h | h
  · apply (hab _).elim; apply Prod.ext (sub_eq_zero.mp h)
    rw [sub_eq_zero.mp h] at h₁; linear_combination h₁-h₂
  · apply Prod.ext (sub_eq_zero.mp h); rw [sub_eq_zero.mp h] at h₁
    linear_combination h₁-h₃

theorem pbound (k : ℕ) : (2^k)^3 ≤ 2*g (nVerts k) + 2^k := by
  by_cases hk : k=0
  · simp [hk]
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2^k := by simpa [K, Nat.card_eq_fintype_card] using GaloisField.card 2 k hk
  have h₁ := polarity_edge_count K
  have h₂ := bound ((free_cycleGraph_four_iff_linear _).mpr (polarity_linear K)) (J_free_polarity K)
  rw [Fintype.card_prod, hcard, ← pow_two] at h₂
  rw [hcard] at h₁; dsimp only [nVerts]; omega

/-- Normalization at the candidate exponent. -/
def r (n : ℕ) : ℝ := (g n:ℝ) / (n:ℝ)^(3/2:ℝ)

theorem r_lower (k : ℕ) : 1/2 - 1 / (2 * (nVerts k:ℝ)) ≤ r (nVerts k) := by
  have h := pbound k
  let q := 2^k
  have hq : 0 < (q:ℝ) := by dsimp [q]; positivity
  have hh : (q:ℝ)^3 ≤ 2 * (g (nVerts k) : ℝ) + q := by exact_mod_cast h
  rw [r, le_div_iff₀ (by dsimp [nVerts]; positivity)]
  have hpow : (nVerts k:ℝ)^(3/2:ℝ)=(q:ℝ)^3 := by
    rw [nVerts,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _)]; norm_num [q]
  rw [hpow]; change (1/2 - 1/(2*↑(q^2))) * (q:ℝ)^3 ≤ _
  rw [Nat.cast_pow]
  have he : (1 / 2 - 1 / (2 * (q : ℝ) ^ 2)) * (q : ℝ) ^ 3 = ((q : ℝ) ^ 3 - q) / 2 := by field_simp [hq.ne']
  rw [he]; linarith only [hh]

theorem r_upper {n : ℕ} (hn : 0 < n) : r n ≤ 1/2 + (1/2) / Real.sqrt n := by
  obtain ⟨G, hc, _, he⟩ := extrema n
  have hs := c4free_edge_bound G hc
  rw [he] at hs; simp only [orderR,scale,Fintype.card_fin] at hs
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hp
  have : (n:ℝ)^(3/2:ℝ) = n * Real.sqrt n := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [r, this, div_le_iff₀ (by positivity), add_mul]; field_simp at *; nlinarith

/-- A half times the reciprocal square root vanishes at infinity. -/
lemma t_upper {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun k ↦ 1/2+(1/2)/Real.sqrt (φ k)) atTop (𝓝 (1/2)) := by
  have hh : Tendsto (fun k ↦ Real.sqrt (φ k)) atTop atTop := Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hφ)
  simpa only [add_zero] using (tendsto_const_nhds (x:=(1/2:ℝ))).add (hh.const_div_atTop (1/2))

/-- The maximal coefficient is reached along characteristic-two field orders. -/
theorem good_peak : Tendsto (fun k ↦ r (nVerts k)) atTop (𝓝 (1/2)) := by
  have hh : Tendsto (fun k ↦ ((nVerts k):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_nVerts
  have hlow : Tendsto (fun k ↦ 1/2 - 1 / (2 * (nVerts k:ℝ))) atTop (𝓝 (1/2)) := by
    simpa only [sub_zero,div_div] using (tendsto_const_nhds (x:=(1/2:ℝ))).sub (hh.const_div_atTop (1/2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (t_upper tendsto_nVerts)
    (.of_forall r_lower) (.of_forall fun k ↦ r_upper (by dsimp [nVerts]; positivity))

/-- A fixed positive coefficient gap on a second geometric progression. -/
theorem bad_phase_gap : ∃ η : ℝ, 0 < η ∧ ∀ᶠ k : ℕ in atTop, r (mid k) ≤ 1/2-η := by
  by_contra! h
  have hex (i : ℕ) : ∃ k : ℕ, i ≤ k ∧ 1/2-1/((i:ℝ)+1) < r (mid k) := by
    have hh := h (1/((i:ℝ)+1)) (by positivity)
    exact frequently_atTop.mp hh i
  choose φ hφ hval using hex
  have htφ : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hlim1 : Tendsto (fun i : ℕ ↦ 1/2 - 1/((i:ℝ)+1)) atTop (𝓝 (1/2)) := by
    have hi : Tendsto (fun i:ℕ ↦ (i:ℝ)+1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1/2:ℝ))).sub (hi.const_div_atTop 1)
  have ht : Tendsto (fun i ↦ r (mid (φ i))) atTop (𝓝 (1/2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 (t_upper (tendsto_mid.comp htφ))
      (.of_forall fun i ↦ (hval i).le) (.of_forall fun i ↦ r_upper (by dsimp [mid,nVerts]; positivity))
  choose G hc hj he using (fun i ↦ extrema (mid (φ i)))
  apply no_peak_at_mid htφ G (fun i ↦ (free_cycleGraph_four_iff_linear _).mp (hc i)) hj
  simpa only [DesignTrim713.edgeDensity,he,orderR,Fintype.card_fin,r] using ht

/-- The sharp subsequential coefficient and the gap rule out **all** positive
real constants and real power exponents for this two-member forbidden family. -/
theorem family_no_pure_power : ¬ ∃ a c : ℝ, 0 < c ∧
    (fun n : ℕ ↦ (g n:ℝ)) ~[atTop] (fun n ↦ c*(n:ℝ)^a) := by
  rintro ⟨a,c,hc,he⟩
  have hh : r ~[atTop] fun n : ℕ ↦ c*(n:ℝ)^(a-3/2) := normalize_power he
  rcases lt_trichotomy a (3/2:ℝ) with hlt | heq | hgt
  · have hz := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have h0 : Tendsto r atTop (𝓝 0) := hh.tendsto_nhds_iff.mpr (by
      simpa [Function.comp_def,neg_sub] using hz.const_mul c)
    have := tendsto_nhds_unique (h0.comp tendsto_nVerts) good_peak; norm_num at this
  · subst a
    have h1 : Tendsto r atTop (𝓝 c) := hh.tendsto_nhds_iff.mpr (by simp)
    have heqc : c=1/2 := tendsto_nhds_unique (h1.comp tendsto_nVerts) good_peak
    obtain ⟨η, hη, hg⟩ := bad_phase_gap
    have hsup := le_of_tendsto (h1.comp tendsto_mid) hg; linarith
  · have hinfty : Tendsto r atTop atTop := hh.tendsto_atTop_iff.mpr <| Tendsto.const_mul_atTop hc <|
      (tendsto_rpow_atTop (sub_pos.mpr hgt)).comp tendsto_natCast_atTop_atTop
    obtain ⟨k,hl,hu⟩ := (((hinfty.comp tendsto_nVerts).eventually_gt_atTop 2).and
      (good_peak.eventually_lt_const (by norm_num : (1/2:ℝ)<2))).exists
    exact hl.asymm hu
end Family713
#print axioms Family713.good_peak
#print axioms Family713.bad_phase_gap
#print axioms Family713.family_no_pure_power
