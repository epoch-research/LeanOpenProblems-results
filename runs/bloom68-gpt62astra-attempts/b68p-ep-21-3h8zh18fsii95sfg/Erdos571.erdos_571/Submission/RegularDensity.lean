import Submission.RegularCount

/-! A density maximizer, and the estimate on edges incident with a small set. -/
namespace TurEx.Regular
open Finset SimpleGraph
open scoped Classical

variable {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Maximize `2e / n^(1+x)` among all induced subgraphs, assigning the
empty graph density zero. A positive density hypothesis handles empty hosts too. -/
lemma maximizer [Fintype W] {x L : ℝ} (hL : 0 < L)
    (he : L * (Fintype.card W : ℝ)^(1+x) < G.edgeFinset.card) :
    ∃ (s : Finset W) (r : ℝ), s.Nonempty ∧ L < r ∧
      mass G s s = r * (s.card : ℝ)^(1+x) ∧
      ∀ t : Finset W, mass G t t ≤ r * (t.card : ℝ)^(1+x) := by
  classical
  let density (t : Finset W) := mass G t t / (t.card : ℝ)^(1+x)
  obtain ⟨s, _, hmax⟩ := (univ : Finset (Finset W)).exists_max_image density univ_nonempty
  have he' : L * ((univ : Finset W).card : ℝ)^(1+x) < mass G univ univ := by
    rw [mass_univ, card_univ]
    exact he.trans_le (by linarith only [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card])
  have hu : (univ : Finset W).Nonempty := by
    by_contra! h
    have hp : 0 < mass G univ univ := lt_of_le_of_lt
      (mul_nonneg hL.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) he'
    simp only [h, mass_empty, lt_self_iff_false] at hp
  have hsL : L < density s := by
    refine lt_of_lt_of_le ?_ (hmax univ (mem_univ _))
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hu.card_pos) _)).mpr he'
  have hs : s.Nonempty := by
    by_contra! h
    simp [density, h] at hsL
    linarith
  have eqn (t : Finset W) (ht : t.Nonempty) : mass G t t = density t * (t.card : ℝ)^(1+x) :=
    (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht.card_pos) _).ne').symm
  refine ⟨s, density s, hs, hsL, eqn s hs, fun t ↦ ?_⟩
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rw [mass_empty]
    exact mul_nonneg (hL.trans hsL).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [eqn t ht]
  exact mul_le_mul_of_nonneg_right (hmax t (mem_univ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Split `s` into `k` nearly equal parts. The edges from `b` to one part all lie
in a vertex set of size at most `3*|s|/k`. Maximality bounds each contribution;
summing gives at most a quarter of the mass at the density scale of `s`. -/
lemma small_mass {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) {k : ℕ} (hk : 0 < k)
    (scale : ∀ n : ℝ, 0 ≤ n → (k : ℝ) * (3*n/k)^(1+x) ≤ n^(1+x)/4)
    (s b : Finset W) (hkn : k ≤ s.card) (hb : (b.card : ℝ) ≤ (s.card : ℝ)/k)
    (bound : ∀ t : Finset W, mass G t t ≤ r * (t.card : ℝ)^(1+x)) :
    mass G b s ≤ r * ((s.card : ℝ)^(1+x)/4) := by
  classical
  obtain ⟨Q, hQ, hsize⟩ := Finpartition.exists_equipartition_card_eq s hk.ne' hkn
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hone : 1 ≤ (s.card : ℝ)/k := (one_le_div hkr).mpr (by exact_mod_cast hkn)
  have per (t : Finset W) (ht : t ∈ Q.parts) : mass G b t ≤ r * (3*(s.card : ℝ)/k)^(1+x) := by
    have hc := hQ.card_part_le_average_add_one ht
    rw [hsize] at hc
    have hc' : (t.card : ℝ) ≤ (s.card : ℝ)/k + 1 := calc
      _ ≤ ((s.card / k : ℕ) : ℝ) + 1 := by exact_mod_cast hc
      _ ≤ _ := add_le_add_left Nat.cast_div_le 1
    have hunion : ((b ∪ t).card : ℝ) ≤ 3*(s.card : ℝ)/k := calc
      _ ≤ (b.card : ℝ) + t.card := by exact_mod_cast card_union_le b t
      _ ≤ _ := by rw [mul_div_assoc]; linarith only [hb, hc', hone]
    calc mass G b t ≤ mass G (b ∪ t) (b ∪ t) := mass_mono G subset_union_left subset_union_right
         _ ≤ _ := (bound (b ∪ t)).trans <| mul_le_mul_of_nonneg_left
           (Real.rpow_le_rpow (by positivity) hunion (by linarith)) hr
  have hsum : mass G b s = ∑ t ∈ Q.parts, mass G b t := by
    unfold mass interedges
    exact_mod_cast Rel.card_interedges_finpartition_right G.Adj b Q
  calc mass G b s = _ := hsum
       _ ≤ (k : ℝ) * (r * (3*(s.card : ℝ)/k)^(1+x)) := by
         simpa only [nsmul_eq_mul, hsize] using sum_le_card_nsmul Q.parts _ _ per
       _ = r * ((k : ℝ) * (3*(s.card : ℝ)/k)^(1+x)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (scale _ (Nat.cast_nonneg _)) hr

/-- Vertices of degree greater than `k` times the average form a small set,
so deleting them preserves at least half of the directed edges. -/
lemma drop_high {x r u : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (hu : 0 < u) {k : ℕ} (hk : 0 < k)
    (scale : ∀ n : ℝ, 0 ≤ n → (k : ℝ) * (3*n/k)^(1+x) ≤ n^(1+x)/4)
    (s : Finset W) (havg : mass G s s = (s.card : ℝ) * u)
    (hfull : mass G s s = r * (s.card : ℝ)^(1+x))
    (bound : ∀ t : Finset W, mass G t t ≤ r * (t.card : ℝ)^(1+x)) :
    ∃ t ⊆ s, mass G s s / 2 ≤ mass G t t ∧
      ∀ v ∈ t, (degIn G s v : ℝ) ≤ k*u := by
  classical
  let b := s.filter fun v ↦ (k : ℝ)*u < degIn G s v
  have hbs : b ⊆ s := filter_subset _ _
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hbsize : (b.card : ℝ) ≤ (s.card : ℝ)/k := by
    apply (le_div_iff₀ hkr).mpr
    apply le_of_mul_le_mul_right _ hu
    calc (b.card : ℝ) * k * u = (b.card : ℝ) * ((k : ℝ)*u) := mul_assoc ..
         _ ≤ mass G b s := by
           rw [mass_sum, ← nsmul_eq_mul]
           exact card_nsmul_le_sum _ _ _ fun v hv ↦ (mem_filter.mp hv).2.le
         _ ≤ mass G s s := mass_mono G hbs Subset.rfl
         _ = _ := havg
  have hcost : mass G b s ≤ mass G s s / 4 := by
    rcases b.eq_empty_or_nonempty with hb | hb
    · rw [hb, mass_empty]; exact div_nonneg (mass_nonneg G _ _) (by norm_num)
    have h1 : (1 : ℝ) ≤ b.card := by exact_mod_cast hb.card_pos
    have hkn : k ≤ s.card := by exact_mod_cast (one_le_div hkr).mp (h1.trans hbsize)
    have hsmall := small_mass G hx hr hk scale s b hkn hbsize bound
    rw [hfull]
    linarith only [hsmall]
  refine ⟨s \ b, sdiff_subset, by linarith only [hcost, mass_delete G hbs], ?_⟩
  intro v hv
  obtain ⟨hvs, hvb⟩ := mem_sdiff.mp hv
  exact le_of_not_gt (fun h ↦ hvb (mem_filter.mpr ⟨hvs, h⟩))

end TurEx.Regular
