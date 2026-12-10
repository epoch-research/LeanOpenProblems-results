import Submission.Interfaces

/-! Almost-regularization by maximizing induced edge density. We count oriented
edges so that all the counting arguments work with ordinary vertex sums. -/

namespace E571
open Finset SimpleGraph
noncomputable section

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbors of `x` in `s`, as a real number. -/
private def row (s : Finset V) (x : V) : ℝ :=
  ∑ y ∈ s, if G.Adj x y then 1 else 0

/-- Oriented edges from `s` to `t`; the sets need not be disjoint. -/
private def mass (s t : Finset V) : ℝ := ∑ x ∈ s, row G t x

private lemma row_nonneg (s : Finset V) (x : V) : 0 ≤ row G s x := by
  exact sum_nonneg fun y _ ↦ by split <;> norm_num

private lemma row_mono {s t : Finset V} (h : s ⊆ t) (x : V) : row G s x ≤ row G t x := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro y _ _
  split <;> norm_num

private lemma mass_comm (s t : Finset V) : mass G s t = mass G t s := by
  unfold mass row
  rw [sum_comm]
  simp_rw [G.adj_comm]

private lemma mass_mono_left {s t : Finset V} (h : s ⊆ t) (u : Finset V) :
    mass G s u ≤ mass G t u :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ ↦ row_nonneg G u x

private lemma mass_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' :=
  (mass_mono_left G hs t).trans (sum_le_sum fun x _ ↦ row_mono G ht x)

/-- Removing `a` loses at most twice the oriented edge mass out of `a`. -/
private lemma mass_remove [DecidableEq V] {a s : Finset V} (h : a ⊆ s) :
    mass G s s ≤ mass G (s \ a) (s \ a) + 2 * mass G a s := by
  have split₁ : mass G (s \ a) s + mass G a s = mass G s s := sum_sdiff h
  have split₂ : mass G (s \ a) (s \ a) + mass G a (s \ a) = mass G s (s \ a) := sum_sdiff h
  rw [mass_comm G s (s \ a)] at split₂
  have bound := mass_mono G (Subset.rfl : a ⊆ a) (sdiff_subset : s \ a ⊆ s)
  linarith

private lemma row_univ [Fintype V] (x : V) : row G univ x = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  push_cast
  rfl

private lemma mass_univ [Fintype V] : mass G univ univ = 2 * G.edgeFinset.card := by
  unfold mass
  simp_rw [row_univ]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Deterministic fixed-size sampling: a lower bound for the average can be
preserved at any smaller prescribed size. Remove subaverage points while possible. -/
private lemma sample_average {α : Type} (w : α → ℝ) (c : ℝ) (s : Finset α) (k : ℕ)
    (hk : k ≤ s.card) (h : (s.card : ℝ) * c ≤ ∑ x ∈ s, w x) :
    ∃ b ⊆ s, b.card = k ∧ (k : ℝ) * c ≤ ∑ x ∈ b, w x := by
  classical
  by_cases he : k = s.card
  · exact ⟨s, Subset.rfl, he.symm, he ▸ h⟩
  by_cases hall : ∀ x ∈ s, c ≤ w x
  · obtain ⟨b, hb, hbcard⟩ := exists_subset_card_eq hk
    refine ⟨b, hb, hbcard, ?_⟩
    simpa [hbcard, nsmul_eq_mul] using (sum_le_sum (s := b) fun x hx ↦ hall x (hb hx))
  push Not at hall
  obtain ⟨x, hx, hxw⟩ := hall
  have hn := card_erase_add_one hx
  have hn' : ((s.erase x).card : ℝ) + 1 = s.card := by exact_mod_cast hn
  have hs := sum_erase_add s w hx
  have hav : ((s.erase x).card : ℝ) * c ≤ ∑ y ∈ s.erase x, w y := by
    rw [← hn'] at h
    linarith
  obtain ⟨b, hb, hbcard, hbav⟩ := sample_average w c (s.erase x) k (by omega) hav
  exact ⟨b, hb.trans (erase_subset ..), hbcard, hbav⟩
termination_by s.card

/-- Maximize the edge mass divided by the order to the power `1 + σ`. -/
private lemma dense_maximizer [Fintype V] (σ B : ℝ) (hσ : 0 < σ) (hB : 0 < B)
    (hd : B * (Fintype.card V : ℝ) ^ (1 + σ) < G.edgeFinset.card) :
    ∃ (s : Finset V) (M : ℝ), s.Nonempty ∧ B < M ∧
      mass G s s = M * (s.card : ℝ) ^ σ * s.card ∧
      ∀ b : Finset V, mass G b b ≤ M * (b.card : ℝ) ^ σ * b.card := by
  classical
  let den (b : Finset V) : ℝ := (b.card : ℝ) ^ σ * b.card
  let score (b : Finset V) := mass G b b / den b
  have den_pos (b : Finset V) (hb : b.Nonempty) : 0 < den b := by
    have : (0 : ℝ) < b.card := by exact_mod_cast hb.card_pos
    dsimp [den]
    positivity
  have hd' : B * den univ < mass G univ univ := by
    rw [mass_univ]
    dsimp only [den]
    rw [card_univ]
    rw [Real.rpow_add_of_nonneg (by positivity) zero_le_one hσ.le, Real.rpow_one] at hd
    linarith [show (0 : ℝ) ≤ G.edgeFinset.card by positivity]
  have hu : (univ : Finset V).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hd'
    simp [mass, den] at hd'
  obtain ⟨s, _, hmax⟩ := (univ : Finset (Finset V)).exists_max_image score univ_nonempty
  have hM : B < score s := ((lt_div_iff₀ (den_pos univ hu)).2 hd').trans_le
    (hmax univ (mem_univ _))
  have hs : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hM
    simp [score, mass] at hM
    linarith
  refine ⟨s, score s, hs, hM, ?_, ?_⟩
  · rw [mul_assoc]
    exact (div_mul_cancel₀ _ (den_pos s hs).ne').symm
  · intro b
    by_cases hb : b.Nonempty
    · rw [mul_assoc]
      exact (div_le_iff₀ (den_pos b hb)).mp (hmax b (mem_univ _))
    · rw [not_nonempty_iff_eq_empty.mp hb]
      simp [mass]

/-- In a density maximizer, deleting vertices above `2 t` times the mean
leaves at least half of the mass. The fixed-size sample is allowed to overlap
the high-degree set, since we count ordered pairs. -/
private lemma strip_high {s : Finset V} {σ M : ℝ} {t : ℕ}
    (hs : s.Nonempty) (hσ : 0 < σ) (hM : 0 < M) (ht : 16 ≤ (t : ℝ) ^ σ)
    (heq : mass G s s = M * (s.card : ℝ) ^ σ * s.card)
    (hmax : ∀ b : Finset V, mass G b b ≤ M * (b.card : ℝ) ^ σ * b.card) :
    ∃ g ⊆ s, M * (s.card : ℝ) ^ σ * s.card / 2 ≤ mass G g g ∧
      ∀ x ∈ g, row G s x ≤ (2 * (t : ℝ)) * (M * (s.card : ℝ) ^ σ) := by
  classical
  let a := M * (s.card : ℝ) ^ σ
  have hu : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have ha : 0 < a := mul_pos hM (Real.rpow_pos_of_pos hu _)
  change mass G s s = a * s.card at heq
  let A := s.filter fun x ↦ (2 * (t : ℝ)) * a < row G s x
  have hA : A ⊆ s := filter_subset ..
  have hheavy : (A.card : ℝ) * ((2 * (t : ℝ)) * a) ≤ mass G A s := by
    simpa only [mass, sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := A) fun x hx ↦ (mem_filter.mp hx).2.le)
  have hsize : (2 * (A.card : ℝ)) * (t : ℝ) ≤ s.card := by
    apply le_of_mul_le_mul_right (a := a) _ ha
    calc
      2 * (A.card : ℝ) * t * a = A.card * ((2 * (t : ℝ)) * a) := by ring
      _ ≤ mass G A s := hheavy
      _ ≤ mass G s s := mass_mono_left G hA s
      _ = (s.card : ℝ) * a := by rw [heq, mul_comm]
  have hsmall : mass G A s ≤ a * s.card / 4 := by
    by_contra! hbad
    have hk : (0 : ℝ) < A.card := by
      by_contra! hz
      have h0 : A.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hz)
      rw [card_eq_zero.mp h0] at hbad
      simp [mass] at hbad
      nlinarith only [mul_pos ha hu, hbad]
    have hav : (s.card : ℝ) * (a / 4) ≤ ∑ x ∈ s, row G A x := by
      change _ ≤ mass G s A
      rw [mass_comm]
      linarith
    obtain ⟨b, _, hbcard, hsample⟩ := sample_average (row G A) (a / 4) s A.card
      (card_le_card hA) hav
    change (A.card : ℝ) * (a / 4) ≤ mass G b A at hsample
    let U := b ∪ A
    have hcU : (U.card : ℝ) ≤ 2 * (A.card : ℝ) := by
      exact_mod_cast (show U.card ≤ 2 * A.card by
        have hh := card_union_le b A
        change (b ∪ A).card ≤ _
        omega)
    have hUt : (U.card : ℝ) * (t : ℝ) ≤ s.card :=
      (mul_le_mul_of_nonneg_right hcU (Nat.cast_nonneg t)).trans hsize
    have hpU : (U.card : ℝ) ^ σ * 16 ≤ (s.card : ℝ) ^ σ := calc
      _ ≤ (U.card : ℝ) ^ σ * (t : ℝ) ^ σ :=
        mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (by positivity) _)
      _ = ((U.card : ℝ) * (t : ℝ)) ^ σ := (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hUt hσ.le
    have hfac : M * (U.card : ℝ) ^ σ ≤ a / 16 := by
      dsimp only [a]
      linarith only [mul_le_mul_of_nonneg_left hpU hM.le]
    have hub : mass G b A ≤ (a / 16) * (2 * (A.card : ℝ)) := calc
      _ ≤ mass G U U := mass_mono G subset_union_left subset_union_right
      _ ≤ _ := hmax U
      _ ≤ _ := mul_le_mul hfac hcU (by positivity) (by positivity)
    nlinarith only [hsample, hub, mul_pos hk ha]
  refine ⟨s \ A, sdiff_subset, ?_, ?_⟩
  · change a * s.card / 2 ≤ _
    linarith [mass_remove G hA]
  · intro x hx
    have ⟨hxS, hxA⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun h ↦ hxA (mem_filter.mpr ⟨hxS, h⟩)

/-- Low-degree pruning in one step: maximize the mass minus a penalty for
each retained vertex. The positive value prevents the maximizer from being empty. -/
private lemma prune_low {s g : Finset V} {a : ℝ} (hs : s.Nonempty) (hg : g ⊆ s)
    (ha : 0 < a) (hm : a * s.card / 2 ≤ mass G g g) :
    ∃ r ⊆ g, r.Nonempty ∧ ∀ x ∈ r, a / 8 ≤ row G r x := by
  classical
  let f (r : Finset V) := mass G r r - (a / 4) * r.card
  have hu : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hgcard : (g.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hg
  have hf : 0 < f g := by
    dsimp only [f]
    nlinarith only [hm, mul_le_mul_of_nonneg_left hgcard ha.le, mul_pos ha hu]
  obtain ⟨r, hr, hmax⟩ := g.powerset.exists_max_image f ⟨g, mem_powerset.mpr Subset.rfl⟩
  have hrg := mem_powerset.mp hr
  have hrpos := hf.trans_le (hmax g (mem_powerset.mpr Subset.rfl))
  have hrne : r.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hrpos
    simp [f, mass] at hrpos
  refine ⟨r, hrg, hrne, ?_⟩
  intro x hx
  have hm' := hmax (r.erase x) (mem_powerset.mpr ((erase_subset ..).trans hrg))
  have hd := mass_remove G (singleton_subset_iff.mpr hx)
  simp only [sdiff_singleton_eq_erase, mass, sum_singleton] at hd
  change mass G r r ≤ mass G (r.erase x) (r.erase x) + 2 * row G r x at hd
  dsimp only [f] at hm'
  have hc : ((r.erase x).card : ℝ) + 1 = r.card := by exact_mod_cast card_erase_add_one hx
  rw [← hc] at hm'
  linarith

/-- Enumerate the chosen set without repetitions. -/
private def listing (r : Finset V) : Fin r.card ↪ V :=
  r.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

private lemma listing_degree (r : Finset V) (i : Fin r.card) :
    ((G.comap (listing r)).degree i : ℝ) = row G r (listing r i) := by
  rw [← row_univ]
  let w (y : V) : ℝ := if G.Adj (listing r i) y then 1 else 0
  exact (r.equivFin.symm.sum_comp (fun z : r ↦ w z)).trans (sum_coe_sort r w)

/-- Every graph above the given power-law density threshold contains a dense
almost-regular graph. Its degree ratio is independent of the density coefficient. -/
theorem regularize : E571.RegStatement := by
  classical
  intro σ hσ _
  let t := ⌈(16 : ℝ) ^ σ⁻¹⌉₊
  have ht : 16 ≤ (t : ℝ) ^ σ :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) (by positivity) hσ).mp (Nat.le_ceil _)
  refine ⟨16 * t, ?_⟩
  intro C hC
  refine ⟨8 * C, by positivity, ?_⟩
  intro V _ G _ hd
  obtain ⟨s, M, hs, hM, heq, hmax⟩ := dense_maximizer G σ (8 * C) hσ (by positivity) hd
  have hMpos : 0 < M := lt_trans (by positivity : 0 < 8 * C) hM
  let a := M * (s.card : ℝ) ^ σ
  have hu : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hpowpos := Real.rpow_pos_of_pos hu σ
  have ha : 0 < a := mul_pos hMpos hpowpos
  obtain ⟨g, hgs, hm, hhigh⟩ := strip_high G hs hσ hMpos ht heq hmax
  obtain ⟨r, hrg, hr, hlow⟩ := prune_low G hs hgs ha hm
  let H := G.comap (listing r)
  let d := ⌈a / 8⌉₊
  have hdceil : a / 8 ≤ (d : ℝ) := Nat.le_ceil _
  refine ⟨r.card, d, H, inferInstance, hr.card_pos, ?_, ?_, ⟨(Embedding.comap (listing r) G).toCopy⟩⟩
  · have hcard : (r.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card (hrg.trans hgs)
    calc
      C * (r.card : ℝ) ^ σ ≤ C * (s.card : ℝ) ^ σ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcard hσ.le) hC.le
      _ < a / 8 := by
        dsimp only [a]
        linarith only [mul_lt_mul_of_pos_right hM hpowpos]
      _ ≤ _ := hdceil
  · intro i
    have hi : listing r i ∈ r := (r.equivFin.symm i).property
    have hdeg : (H.degree i : ℝ) = row G r (listing r i) := listing_degree G r i
    constructor
    · exact Nat.ceil_le.mpr (hdeg ▸ hlow _ hi)
    · have hub : (H.degree i : ℝ) ≤ (2 * (t : ℝ)) * a := calc
        _ = _ := hdeg
        _ ≤ row G s (listing r i) := row_mono G (hrg.trans hgs) _
        _ ≤ _ := hhigh _ (hrg hi)
      have hreal : (H.degree i : ℝ) ≤ (16 * (t : ℝ)) * d := by
        linarith only [hub, mul_le_mul_of_nonneg_left hdceil (Nat.cast_nonneg t)]
      exact_mod_cast hreal

end
end E571
