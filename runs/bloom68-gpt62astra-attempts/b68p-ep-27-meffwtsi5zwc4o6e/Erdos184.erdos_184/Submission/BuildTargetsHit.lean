import Submission.Stage

/-! Choose middles globally on the footprint, charging their body incidences *after*
`J` has been fixed. The demands only use genuine reserve neighbors. -/

namespace EG.TargetsProof

variable {S : VS} {E : ES} {q A : ℝ}

/-- Only the crossing and retained work edges can meet the footprint in the body. -/
def exposed {W : Window S E q} (st : Stage W A) : ES := W.cross ∪ st.J

def weight (F : ES) (z : ℕ) : ℝ := 1 + deg F z

lemma weight_sum (F : ES) (Z : VS) :
    ∑ z ∈ Z, weight F z = (Z.card : ℝ) + (∑ z ∈ Z, deg F z : ℕ) := by
  simp [weight, Finset.sum_add_distrib]

lemma exposed_small {W : Window S E q} (st : Stage W A) (hq : 1 ≤ q) :
    ((exposed st).card : ℝ) ≤ 2 * W.T.card * q^3 := by
  have hc := W.cross_small.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hq (by decide : 2 ≤ 3)) (Nat.cast_nonneg _))
  calc
    _ ≤ (W.cross.card : ℝ) + st.J.card := by exact_mod_cast Finset.card_union_le W.cross st.J
    _ ≤ _ := by linarith only [hc, st.sizeJ]

private lemma total_weight {W : Window S E q} (st : Stage W A) (hq : 1 ≤ q) :
    ∑ z ∈ W.T, weight (exposed st) z ≤ 5 * W.T.card * q^3 := by
  rw [weight_sum]
  have hd : ((∑ z ∈ W.T, deg (exposed st) z : ℕ) : ℝ) ≤ 2 * (exposed st).card := by
    exact_mod_cast Thin.degree_sum W.T (exposed st)
  have hs := le_mul_of_one_le_right (Nat.cast_nonneg W.T.card : (0 : ℝ) ≤ _) (one_le_pow₀ hq (n := 3))
  linarith only [hd, exposed_small st hq, hs]

/-- The band vertices whose work stars are large enough for the reserve guarantee. -/
noncomputable def demands (W : Window S E q) : VS := by
  classical exact (W.B \ overlapVerts W.bags).filter fun x ↦ (deg W.cross x : ℝ) ≤ q^1000/2

private lemma reserve_valid {W : Window S E q} (st : Stage W A) : Valid W.T st.R := by
  have locate {e} (he : e ∈ st.R) : ∃ b ∈ W.bags, e ∈ b.2 :=
    mem_bagEdges.mp (W.div.edge_cover ▸ st.subR he)
  constructor
  · apply Finset.biUnion_subset.mpr
    intro e he
    obtain ⟨b, hb, hed⟩ := locate he
    exact (Thin.ends (W.div.valid b hb) hed).trans (W.div.vertex_subset hb)
  · intro e he
    obtain ⟨b, hb, hed⟩ := locate he
    exact (W.div.valid b hb).2 e hed

private lemma demand_degree {W : Window S E q} (st : Stage W A) {x : ℕ} (hx : x ∈ demands W) :
    q^990/10 ≤ ((Thin.nb st.R x W.T).card : ℝ) := by
  obtain ⟨hxo, hc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxb, ho⟩ := Finset.mem_sdiff.mp hxo
  have hb : (deg E x : ℝ) ≤ (deg W.work x : ℝ) + deg W.cross x := by exact_mod_cast W.band_deg x hxb
  have hr := st.degree x (Finset.mem_sdiff.mpr ⟨W.b_sub hxb, ho⟩) (by linarith only [W.high_deg x hxb, hb, hc])
  apply hr.trans (Nat.cast_le.mpr ?_)
  rw [deg, Thin.star_eq (reserve_valid st)]; exact Finset.card_image_le

/-- Rounding leaves more than enough denominator to absorb weights, logarithm,
and a further factor `q²`. -/
private lemma hit_scales (hq : 1000 ≤ q) :
    let t := ⌈q^980⌉₊
    let M := ⌊q^990 / 10⌋₊
    t ≤ M ∧ (t : ℝ) ≤ 2*q^980 ∧ 10*q^986 ≤ ((M-t+1 : ℕ) : ℝ) := by
  intro t M
  have h₁ : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 1000).trans hq
  have h₀ := zero_le_one.trans h₁
  have ht : (t : ℝ) < q^980 + 1 := Nat.ceil_lt_add_one (pow_nonneg h₀ _)
  have hm : q^990/10 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht' : (t : ℝ) ≤ 2*q^980 := by linarith only [ht, one_le_pow₀ h₁ (n := 980)]
  have hh : 1000*q^986 ≤ q^990 := (mul_le_mul_of_nonneg_right
    (hq.trans (le_self_pow₀ h₁ (by decide : 4 ≠ 0))) (pow_nonneg h₀ _)).trans_eq ((pow_add q 4 986).symm)
  have hgap : (t : ℝ) + 10*q^986 ≤ M := by
    linarith only [hm, hh, ht', pow_le_pow_right₀ h₁ (by decide : 980 ≤ 986), one_le_pow₀ h₁ (n := 986)]
  have htm : t ≤ M := Nat.cast_le.mp ((le_add_of_nonneg_right (by positivity)).trans hgap)
  refine ⟨htm, ht', ?_⟩
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub htm]; linarith only [hgap]

private lemma hit_bill {s w L : ℝ} {t M : ℕ} (hq : 0 ≤ q) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (ht : (t : ℝ) ≤ 2*q^980) (hW : w ≤ 5*s*q^3) (hL : L ≤ q)
    (hD : 10*q^986 ≤ ((M-t+1 : ℕ) : ℝ)) :
    ((t : ℝ) * w / (M-t+1 : ℕ) * L) * q^2 ≤ s := by
  have hd₀ : (0 : ℝ) < (M-t+1 : ℕ) := by exact_mod_cast Nat.succ_pos (M-t)
  calc
    _ ≤ ((t : ℝ) * w / (M-t+1 : ℕ) * q) * q^2 := by gcongr
    _ = ((t : ℝ) * w * q * q^2) / (M-t+1 : ℕ) := by ring
    _ ≤ _ := (div_le_iff₀ hd₀).mpr <| calc
      (t : ℝ) * w * q * q^2 ≤ (2*q^980) * (5*s*q^3) * q * q^2 := by gcongr
      _ = s * (10*q^986) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD hs

/-- A single set of actual vertices hits every demanded reserve star. Its full
weight, hence both its cardinality and the body incidences to clear, is small. -/
theorem choose_middles {W : Window S E q} (st : Stage W A) (hq : 1000 ≤ q) :
    ∃ Z ⊆ W.T, (∀ x ∈ demands W, q^980 ≤ ((Thin.nb st.R x Z).card : ℝ)) ∧
      (∑ z ∈ Z, weight (exposed st) z) * q^2 ≤ W.T.card := by
  classical
  let I := demands W
  let N := fun x ↦ Thin.nb st.R x W.T
  let w := weight (exposed st)
  let t := ⌈q^980⌉₊
  let M := ⌊q^990/10⌋₊
  have h₁ : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 1000).trans hq
  have h₀ := zero_le_one.trans h₁
  obtain ⟨htm, ht, hD⟩ := hit_scales hq
  have hn (x) (hx : x ∈ I) : M ≤ (W.T ∩ N x).card := by
    rw [Finset.inter_eq_right.mpr (show N x ⊆ W.T from Finset.filter_subset ..)]
    exact Nat.cast_le.mp ((Nat.floor_le (by positivity : 0 ≤ q^990/10)).trans (demand_degree st hx))
  have hw (z : ℕ) : 0 ≤ w z := by dsimp [w, weight]; positivity
  obtain ⟨Z, hZ, hit, bill⟩ := weighted_multiple_hitting_log I W.T N w htm (fun z _ ↦ hw z) hn
  refine ⟨Z, hZ, ?_, ?_⟩
  · intro x hx
    have he : Z ∩ N x = Thin.nb st.R x Z := by
      ext z
      simp only [N, Thin.nb, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨hz, _, he⟩ ↦ ⟨hz, he⟩, fun ⟨hz, he⟩ ↦ ⟨hz, hZ hz, he⟩⟩
    rw [← he]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hit x hx))
  · have hL : 1 + Real.log I.card ≤ q := by
      by_cases hi : I.Nonempty
      · have hIS : I ⊆ S := (Finset.filter_subset ..).trans (Finset.sdiff_subset.trans (W.b_sub.trans W.t_sub))
        have hp : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr hi
        exact (add_le_add_right (Real.log_le_log hp (Nat.cast_le.mpr (Finset.card_le_card hIS))) 1).trans W.log_small
      · simpa [Finset.not_nonempty_iff_eq_empty.mp hi] using h₁
    exact (mul_le_mul_of_nonneg_right bill (sq_nonneg q)).trans (hit_bill h₀ (Nat.cast_nonneg _)
      (Finset.sum_nonneg (fun z _ ↦ hw z)) ht (total_weight st h₁) hL hD)

end EG.TargetsProof
