import Submission.RegCounting

/-! # From almost-regular bipartite hosts to the ordinary extremal number

The regularization is finite and uniform in the density coefficient. We maximize the number
of ordered edges divided by `|S|^(1+β)`. Sampling `|T|` vertices opposite a set `T ⊆ S`
bounds the number of edges incident to `T` in terms of `|T|^β`. Consequently we can discard
all vertices of excessive degree at a constant cost, then prune to a positive minimum degree.
Only at the very end do we use the forbidden graph or the forcing hypothesis. -/

namespace E571
open SimpleGraph Finset Fintype
noncomputable section

/-- An almost-regularity ratio depending only on the exponent, not the density. -/
def regularityRatio (β : ℝ) : ℕ := 8 * ⌈(16 : ℝ) ^ β⁻¹⌉₊

namespace Reg
variable {V : Type*} (G : SimpleGraph V)

/-- In a density maximizer, even a *one-sided* edge count is controlled by a power
of the size of the smaller set. Sample a matching number of vertices on the other side. -/
private lemma incident_bound {β D : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) (hD : 0 ≤ D)
    {s : Finset V} (hs : 0 < (#s : ℝ))
    (bound : ∀ u ⊆ s, mass G u u ≤ D * (#u : ℝ) ^ (1 + β)) {t : Finset V} (ht : t ⊆ s) :
    mass G t s ≤ 4 * D * #s * (#t : ℝ) ^ β := by
  classical
  obtain rfl | htne := t.eq_empty_or_nonempty
  · simp [mass, Real.zero_rpow hβ.ne']
  have htpos : 0 < (#t : ℝ) := by exact_mod_cast card_pos.mpr htne
  obtain ⟨u, hus, hu, hsample⟩ := sample (row G t) (mass G s t / #s) s #t
    (card_le_card ht) (by change _ ≤ mass G s t; rw [div_mul_cancel₀ _ hs.ne'])
  change mass G s t / #s * #t ≤ mass G u t at hsample
  have hcard : (#(u ∪ t) : ℝ) ≤ 2 * #t := by
    have h := card_union_le u t
    rw [hu, ← two_mul] at h
    exact_mod_cast h
  have htwo : (2 : ℝ) ^ β ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hβ'
  have hsmall : mass G u t ≤ (4 * D * (#t : ℝ) ^ β) * #t := calc
    _ ≤ mass G (u ∪ t) (u ∪ t) := mass_mono G subset_union_left subset_union_right
    _ ≤ D * (#(u ∪ t) : ℝ) ^ (1 + β) := bound _ (union_subset hus ht)
    _ ≤ D * (2 * (#t : ℝ)) ^ (1 + β) := by gcongr
    _ = D * (2 * #t) * ((2 : ℝ) ^ β * (#t : ℝ) ^ β) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, Real.mul_rpow (by norm_num) (by positivity)]
      ring
    _ ≤ D * (2 * #t) * (2 * (#t : ℝ) ^ β) := by gcongr
    _ = _ := by ring
  have hav := (div_le_iff₀ hs).mp ((mul_le_mul_iff_left₀ htpos).mp (hsample.trans hsmall))
  rw [mass_symm G s t] at hav
  linarith only [hav]

/-- Maximize `mass(u,u) - 2*b*|u|` inside `s`. Positivity rules out the empty set,
and comparison with each single-vertex deletion gives the minimum degree. -/
private lemma prune {s : Finset V} {b : ℝ} (h : 2 * b * #s < mass G s s) :
    ∃ u ⊆ s, u.Nonempty ∧ ∀ x ∈ u, b ≤ row G u x := by
  classical
  let val (u : Finset V) := mass G u u - 2 * b * #u
  obtain ⟨u, hus, hmax⟩ := exists_max_image s.powerset val s.powerset_nonempty
  have hsub := mem_powerset.mp hus
  have hpos : 0 < val u := (sub_pos.mpr h).trans_le (hmax s (mem_powerset.mpr Subset.rfl))
  refine ⟨u, hsub, ?_, ?_⟩
  · apply nonempty_iff_ne_empty.mpr
    rintro rfl; simp [val, mass] at hpos
  · intro x hx
    have hdel := hmax (u.erase x) (mem_powerset.mpr ((erase_subset ..).trans hsub))
    dsimp only [val] at hdel
    have hc : (#(u.erase x) : ℝ) + 1 = #u := by exact_mod_cast card_erase_add_one hx
    rw [← hc] at hdel
    linarith [mass_erase G hx]

/-- The extraction on vertex sets. The input need not be bipartite. -/
private lemma regular_set {β c : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) (hc : 0 ≤ c)
    (v : Finset V) (hd : c * (#v : ℝ) ^ (1 + β) < mass G v v) :
    ∃ u ⊆ v, u.Nonempty ∧ ∃ a : ℝ, c * (#u : ℝ) ^ β < a ∧
      ∀ x ∈ u, a / 8 ≤ row G u x ∧ row G u x ≤ ⌈(16 : ℝ) ^ β⁻¹⌉₊ * a := by
  classical
  have he : 1 + β ≠ 0 := by linarith
  obtain rfl | hv := v.eq_empty_or_nonempty
  · simp [mass, Real.zero_rpow he] at hd
  have hvpos : 0 < (#v : ℝ) := by exact_mod_cast card_pos.mpr hv
  let score (s : Finset V) := mass G s s / (#s : ℝ) ^ (1 + β)
  obtain ⟨s, hsv, hmax⟩ := exists_max_image v.powerset score v.powerset_nonempty
  have hsv' := mem_powerset.mp hsv
  let D := score s
  have hDc : c < D := ((lt_div_iff₀ (Real.rpow_pos_of_pos hvpos _)).mpr hd).trans_le
    (hmax v (mem_powerset.mpr Subset.rfl))
  have hD : 0 < D := hc.trans_lt hDc
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp [D, score, mass] at hD
  have hspos : 0 < (#s : ℝ) := by exact_mod_cast card_pos.mpr hs
  let a := D * (#s : ℝ) ^ β
  have ha : 0 < a := mul_pos hD (Real.rpow_pos_of_pos hspos _)
  have htotal : mass G s s = #s * a := by
    have h : mass G s s = D * (#s : ℝ) ^ (1 + β) :=
      (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hspos _).ne').symm
    rw [Real.rpow_add hspos, Real.rpow_one] at h
    dsimp only [a]; linarith only [h]
  have bound (u : Finset V) (hus : u ⊆ s) : mass G u u ≤ D * (#u : ℝ) ^ (1 + β) := by
    obtain rfl | hu := u.eq_empty_or_nonempty
    · simp [mass, Real.zero_rpow he]
    have hu' : 0 < (#u : ℝ) := by exact_mod_cast card_pos.mpr hu
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hu' _)).mp
      (hmax u (mem_powerset.mpr (hus.trans hsv')))
  let M : ℕ := ⌈(16 : ℝ) ^ β⁻¹⌉₊
  have hM : 16 ≤ (M : ℝ) ^ β :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) (by positivity) hβ).mp (Nat.le_ceil _)
  let t := s.filter fun x => (M : ℝ) * a < row G s x
  have ht : t ⊆ s := filter_subset ..
  have htsize : M * (#t : ℝ) ≤ #s := by
    apply (mul_le_mul_iff_left₀ ha).mp
    calc ((M : ℝ) * #t) * a = (#t : ℝ) * ((M : ℝ) * a) := by ring
         _ ≤ mass G t s := by
           simpa only [nsmul_eq_mul, mass] using t.card_nsmul_le_sum (row G s) ((M : ℝ) * a)
             (fun x hx => (mem_filter.mp hx).2.le)
         _ ≤ mass G s s := mass_mono G ht Subset.rfl
         _ = _ := htotal
  have htβ : 16 * (#t : ℝ) ^ β ≤ (#s : ℝ) ^ β := calc
    _ ≤ (M : ℝ) ^ β * (#t : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = ((M : ℝ) * #t) ^ β := (Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg #t)).symm
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) htsize hβ.le
  have hinc : mass G t s ≤ #s * a / 4 := by
    have hi := incident_bound G hβ hβ' hD.le hspos bound ht
    have hh := mul_le_mul_of_nonneg_left htβ (mul_nonneg hD.le hspos.le)
    dsimp only [a]; linarith only [hh, hi]
  have hlow : 2 * (a / 8) * #(s \ t) < mass G (s \ t) (s \ t) := by
    have hcard : (#(s \ t) : ℝ) ≤ #s := by exact_mod_cast card_le_card sdiff_subset
    have hle := mul_le_mul_of_nonneg_right hcard ha.le
    linarith [mass_sdiff_loss G ht, mul_pos hspos ha]
  obtain ⟨u, hulow, hu, hmin⟩ := prune G hlow
  have hus := hulow.trans (sdiff_subset : s \ t ⊆ s)
  refine ⟨u, hus.trans hsv', hu, a, ?_, fun x hx => ⟨hmin x hx, ?_⟩⟩
  · calc c * (#u : ℝ) ^ β ≤ c * (#s : ℝ) ^ β := 
           mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hus) hβ.le) hc
         _ < D * (#s : ℝ) ^ β := mul_lt_mul_of_pos_right hDc (Real.rpow_pos_of_pos hspos _)
  · apply (row_mono G hus x).trans
    exact le_of_not_gt fun h => (mem_sdiff.mp (hulow hx)).2 (mem_filter.mpr ⟨hus hx, h⟩)

end Reg

/-- Finite bipartite almost-regularization, independent of the forbidden graph. The
subgraph is an actual injective copy, and its minimum degree retains the input density
coefficient up to the absolute factor `8`, measured at its *own* order. -/
theorem exists_regular_host {β c : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) (hc : 0 ≤ c)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : c * (n : ℝ) ^ (1 + β) < #G.edgeFinset) :
    ∃ m d : ℕ, ∃ H : Host m, 0 < m ∧ H.G ⊑ G ∧ H.Regular d (regularityRatio β) ∧
      c * (m : ℝ) ^ β < 8 * (d : ℝ) := by
  classical
  obtain ⟨L, hLG, hcut⟩ := exists_large_bipartite G
  have hd' : c * (#(univ : Finset (Fin n)) : ℝ) ^ (1 + β) < Reg.mass L.G univ univ := by
    rw [Reg.mass_univ]; simp only [card_univ, Fintype.card_fin]
    exact hd.trans_le (by exact_mod_cast hcut)
  obtain ⟨u, _, hu, a, ha, hdeg⟩ := Reg.regular_set L.G hβ hβ' hc univ hd'
  let J := L.G.induce (u : Set (Fin n))
  let e : Fin #u ≃ u := (Fintype.equivFinOfCardEq (Fintype.card_coe u)).symm
  let H : Host #u := ⟨J.comap e, fun x => L.side (e x), fun h => L.apart h⟩
  let iso := SimpleGraph.Iso.comap e J
  refine ⟨#u, ⌈a / 8⌉₊, H, card_pos.mpr hu, ?_, ?_, ?_⟩
  · exact ((show H.G ⊑ J from ⟨iso.toCopy⟩).trans ⟨Copy.induce L.G _⟩).mono_right hLG
  · intro x
    have hr : Reg.row L.G u (e x) = (H.G.degree x : ℝ) :=
      (Reg.row_induce _ _ _).trans (congrArg Nat.cast (iso.degree_eq x))
    obtain ⟨hl, hh⟩ := hdeg (e x) (e x).property
    rw [hr] at hl hh
    refine ⟨Nat.ceil_le.mpr hl, ?_⟩
    have hc' := Nat.le_ceil (a / 8)
    have hupper := mul_le_mul_of_nonneg_left hc' (show (0 : ℝ) ≤ ⌈(16 : ℝ) ^ β⁻¹⌉₊ by positivity)
    unfold regularityRatio
    exact_mod_cast (show (H.G.degree x : ℝ) ≤ 8 * (⌈(16 : ℝ) ^ β⁻¹⌉₊ : ℝ) * ⌈a / 8⌉₊ by linarith)
  · linarith [Nat.le_ceil (a / 8)]

/-- A uniform, pointwise upper bound for the ordinary extremal number. A single application
of `Forces` (at the exponent-dependent ratio `regularityRatio`) suffices for every `n`. -/
theorem extremalNumber_le_of_forces {P B : ℕ} (hP : 0 < P) (hPB : P < B)
    {W : Type*} (F : SimpleGraph W) (force : Forces P B (fun H => F ⊑ H.G)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      (extremalNumber n F : ℝ) ≤ A * (n : ℝ) ^ (1 + (P : ℝ) / B) := by
  classical
  let β := (P : ℝ) / B
  have hB := hP.trans hPB
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hβ : 0 < β := div_pos (by exact_mod_cast hP) hB'
  have hβ' : β ≤ 1 := (div_le_iff₀ hB').mpr (by simpa using (Nat.cast_le.mpr hPB.le : (P : ℝ) ≤ B))
  obtain ⟨C, hC⟩ := force (regularityRatio β)
  let k := (C : ℝ) ^ (B : ℝ)⁻¹
  have hk : 0 ≤ k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA : 0 ≤ 8 * k := mul_nonneg (by norm_num) hk
  refine ⟨8 * k, hA, fun n => ?_⟩
  change (extremalNumber n F : ℝ) ≤ 8 * k * (n : ℝ) ^ (1 + β)
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg F (mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg n) _))).mpr
  intro G _ hfree
  by_contra! hG
  obtain ⟨m, d, H, hm, hHG, hreg, hscaled⟩ := exists_regular_host hβ hβ' hA G hG
  have hd : k * (m : ℝ) ^ β < d := by linarith only [hscaled]
  have ht := pow_lt_pow_left₀ hd (mul_nonneg hk (Real.rpow_nonneg (Nat.cast_nonneg m) _)) hB.ne'
  have hcancel : β * B = P := div_mul_cancel₀ _ hB'.ne'
  have hroot : k ^ B = C := Real.rpow_inv_natCast_pow (Nat.cast_nonneg C) hB.ne'
  rw [mul_pow, hroot, ← Real.rpow_mul_natCast (Nat.cast_nonneg m), hcancel, Real.rpow_natCast] at ht
  exact free_pullback hfree hHG (hC m d H hm hreg (by exact_mod_cast ht))

/-- Almost-regular bipartite forcing implies the ordinary `O(n^(1+P/B))` upper bound. -/
theorem extremalNumber_isBigO_of_forces {P B : ℕ} (hP : 0 < P) (hPB : P < B)
    {W : Type*} (F : SimpleGraph W) (force : Forces P B (fun H => F ⊑ H.G)) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + (P : ℝ) / B)) := by
  obtain ⟨A, _, h⟩ := extremalNumber_le_of_forces hP hPB F force
  refine Asymptotics.IsBigO.of_bound A (.of_forall fun n => ?_)
  rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact h n

end
end E571
