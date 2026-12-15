import Submission.FIInterfaces

/-! # Selecting simultaneous Fourier witnesses on a dense set -/
noncomputable section
open Filter Finset
namespace E773.FI

/-- If every nonmoderate threshold works, uniformly bound all failing
thresholds by a moderate sequence and take its successor. -/
private theorem mild_threshold [Scale] {P : ℕ → ℕ → Prop}
    (hp : ∀ J : ℕ → ℕ, ¬Mild (vn J) → ∀ᶠ i in U, P i (J i)) :
    ∃ J : ℕ → ℕ, Mild (vn J) ∧ ∀ᶠ i in U, P i (J i) := by
  obtain ⟨b,hb,hmax⟩ : ∃ b : ℕ → ℕ, Mild (vn b) ∧
      ∀ᶠ i in U, ∀ j : ℕ, ∃ t ≤ b i, (¬P i j → j ≤ t) := by
    apply uniform_forall
    intro J
    by_cases hJ : Mild (vn J)
    · exact ⟨J,hJ,.of_forall fun _ _ => le_rfl⟩
    exact ⟨fun _ => 0, mild_const (↑(0 : ℕ)), (hp J hJ).mono fun _ h hn => (hn h).elim⟩
  refine ⟨fun i => b i + 1, ?_, ?_⟩
  · rw [vn_add]; exact hb.add (mild_const (↑(1 : ℕ)))
  filter_upwards [hmax] with i hi
  obtain ⟨t,ht,h⟩ := hi (b i + 1)
  exact by_contra fun hn => (Nat.not_succ_le_self _) ((h hn).trans ht)

/-- The alias cutoff can be nonmoderate while still much smaller than `J`. -/
private theorem sqrt_threshold [Scale] {J : ℕ → ℕ} (hJ : ¬Mild (vn J)) :
    ∃ T : ℕ → ℕ, ¬Mild (vn T) ∧ Tiny ((vn T + 1) / vn J) := by
  let T i := Nat.sqrt (J i)
  have hT : ¬Mild (vn T) := by
    intro h
    have hs : Mild (vn fun i => T i + 1) := by
      rw [vn_add]; exact h.add (mild_const (↑(1 : ℕ)))
    apply hJ
    apply (hs.mul hs).mono (vn_nonneg _)
    rw [← vn_mul]
    exact vn_le.mpr (.of_forall fun i => (Nat.lt_succ_sqrt (J i)).le)
  have hle : vn T * vn T ≤ vn J := by
    rw [← vn_mul]
    exact vn_le.mpr (.of_forall fun i => Nat.sqrt_le (J i))
  have ht : 0 < vn T := lt_of_le_of_ne (vn_nonneg _) fun e => hT (e ▸ mild_zero)
  have hj := (mul_pos ht ht).trans_le hle
  refine ⟨T,hT,?_⟩
  rw [add_div, one_div]
  refine Tiny.add ((Tiny.of_big hT).mono (div_nonneg ht.le hj.le) ?_) (Tiny.of_big hJ)
  rwa [← one_div, div_le_div_iff₀ hj ht, one_mul]

private theorem half_dense [Scale] {α : Type*} {S A : ℕ → Finset α} (hd : nH ≪ₛ sz S)
    (h : ∀ᶠ i in U, (S i).card ≤ 2 * (A i).card) : nH ≪ₛ sz A := by
  apply hd.trans
  apply SLe.intro (mild_num 2) (sz_nonneg _)
  to_ev
  filter_upwards [h] with i hi
  exact_mod_cast hi

/-- Minimize the sum to make all three nonnegative costs tiny at the same point. -/
private theorem select_three [Scale] {α : Type*} [Nonempty α] {S : ℕ → Finset α}
    {a b c : ℕ → α → ℝ} (hd : nH ≪ₛ sz S)
    (ha : Tiny ((val fun i => ∑ x ∈ S i, a i x) / nH))
    (hb : Tiny ((val fun i => ∑ x ∈ S i, b i x) / nH))
    (hc : Tiny ((val fun i => ∑ x ∈ S i, c i x) / nH))
    (ha₀ : ∀ i x, 0 ≤ a i x) (hb₀ : ∀ i x, 0 ≤ b i x) (hc₀ : ∀ i x, 0 ≤ c i x) :
    ∃ s : ℕ → α, (∀ᶠ i in U, s i ∈ S i) ∧ Tiny (val fun i => a i (s i)) ∧
      Tiny (val fun i => b i (s i)) ∧ Tiny (val fun i => c i (s i)) := by
  let w i x := a i x + b i x + c i x
  have hpos : 0 < sz S := lt_of_le_of_ne (sz_nonneg _) fun e =>
    hd.not_tiny not_tiny_nH (e ▸ tiny_zero)
  have hne : ∀ᶠ i in U, (S i).Nonempty :=
    (vlt.mp hpos).mono fun _ hi => card_pos.mp (Nat.cast_pos.mp hi)
  obtain ⟨s,hs⟩ := ev_ex.mp (show ∀ᶠ i in U, ∃ x ∈ S i, ∀ y ∈ S i, w i x ≤ w i y from
    hne.mono fun i hi => (S i).exists_min_image (w i) hi)
  have havg : Tiny ((val fun i => ∑ x ∈ S i, w i x) / sz S) := by
    apply ((SLe.refl _).div hd nH_pos.ne').tiny
    have ht := (ha.add hb).add hc
    rw [← add_div, ← add_div] at ht
    simp only [w, sum_add_distrib]
    exact ht
  have hmin : Tiny (val fun i => w i (s i)) := by
    apply havg.mono (val_nonneg fun i => add_nonneg (add_nonneg (ha₀ i _) (hb₀ i _)) (hc₀ i _))
    rw [le_div_iff₀ hpos, mul_comm]
    to_ev
    filter_upwards [hs] with i hi
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hi.2
  have ha' := val_nonneg fun i => ha₀ i (s i)
  have hb' := val_nonneg fun i => hb₀ i (s i)
  have hc' := val_nonneg fun i => hc₀ i (s i)
  change Tiny ((val fun i => a i (s i)) + (val fun i => b i (s i)) + (val fun i => c i (s i))) at hmin
  exact ⟨s, hs.mono fun _ hi => hi.1,
    hmin.mono ha' ((le_add_of_nonneg_right hb').trans (le_add_of_nonneg_right hc')),
    hmin.mono hb' ((le_add_of_nonneg_left ha').trans (le_add_of_nonneg_right hc')),
    hmin.mono hc' (le_add_of_nonneg_left (add_nonneg ha' hb'))⟩

private theorem tail_nonneg [Scale] {f : Fam} {T : ℕ → ℕ} {u : ZZ → ℤ} {m : ZZ → ℕ}
    (i : ℕ) (s : ZZ × ℤ) : 0 ≤ tail f T u m i s := by
  unfold tail aliasTail corr
  positivity

/-- On at least half the large triples there is a simultaneous witness at
one common moderate threshold. -/
theorem matched [Scale] (ha : Aliases pyU m1 ∧ Aliases pyV m2 ∧ Aliases pyW m3)
    (hw : GetWitness) {f g h : Fam} (hf : Bdd f) (hg : Bdd g) (hh : Bdd h)
    (ht : TriHot f g h) : Matched f g h := by
  classical
  obtain ⟨S,K,hK,hd,hS⟩ := ht
  let W (i j : ℕ) (s : ZZ × ℤ) := Witness (N i) j s.1 s.2 (f i) (g i) (h i)
  let P (i j : ℕ) := K i ≤ j ∧ (S i).card ≤ 2 * ((S i).filter (W i j)).card
  obtain ⟨J,hJ,hW⟩ : ∃ J : ℕ → ℕ, Mild (vn J) ∧ ∀ᶠ i in U, P i (J i) := by
    apply mild_threshold (P := P)
    intro J hJ
    have hKJ := hK.lt_of_big hJ
    rw [abs_of_nonneg (vn_nonneg _), abs_of_nonneg (vn_nonneg _)] at hKJ
    refine (vn_le.mp hKJ.le).and ?_
    by_contra hn
    -- Otherwise the triples with no witness are dense.
    let F i := (S i).filter fun s => ¬W i (J i) s
    have hF : nH ≪ₛ sz F := by
      apply half_dense hd
      filter_upwards [ev_not.mpr hn] with i hi
      have he := card_filter_add_card_filter_not (s := S i) (W i (J i))
      dsimp only [F]
      omega
    have hgood : ∀ᶠ i in U, ∀ s ∈ F i, Good (R i) (K i) s.1 ∧ s.2 ∈ bM i := by
      filter_upwards [hS] with i hi
      intro s hs
      obtain ⟨hg',hb,_⟩ := hi s (mem_filter.mp hs).1
      exact ⟨hg',hb⟩
    obtain ⟨T,hT,hTJ⟩ := sqrt_threshold hJ
    obtain ⟨s,hs,h1,h2,h3⟩ := select_three hF
      (ha.1 f hf T K hT hK F hgood) (ha.2.1 g hg T K hT hK F hgood)
      (ha.2.2 h hh T K hT hK F hgood) tail_nonneg tail_nonneg tail_nonneg
    apply ev_not.mp (hs.mono fun _ hi => (mem_filter.mp hi).2)
    apply hw f g h K T J s hf hg hh hK hJ hTJ h1 h2 h3
    filter_upwards [hs,hS] with i hi hsi
    obtain ⟨hg',_,_,htri⟩ := hsi (s i) (mem_filter.mp hi).1
    exact ⟨hg',htri⟩
  refine ⟨fun i => (S i).filter (W i (J i)), J, hJ, half_dense hd (hW.mono fun _ hi => hi.2), ?_⟩
  filter_upwards [hS,hW] with i hsi hi
  intro s hs
  obtain ⟨hs',hw'⟩ := mem_filter.mp hs
  obtain ⟨⟨hrow,hgcd,hv,hu⟩,hb,hne,_⟩ := hsi s hs'
  have hle : (K i : ℤ) ≤ J i := Int.ofNat_le.mpr hi.1
  exact ⟨⟨hrow, hgcd.trans hi.1, hv.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _)),
    hu.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))⟩, hb, hne, hw'⟩

end E773.FI
