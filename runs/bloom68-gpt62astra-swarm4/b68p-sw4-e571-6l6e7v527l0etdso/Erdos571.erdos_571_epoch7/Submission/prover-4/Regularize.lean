import FormalConjecturesUtil

/-!
# Erdős–Simonovits almost-regularization

`E571.regularize` finds an induced almost-regular subgraph of a graph with more than
`C * n ^ (1 + τ)` edges. The degree ratio depends on `τ`, not on the requested
minimum-degree coefficient `c`.
-/

open Finset

namespace E571

section Counts

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbors of `x` in `t`, as a real number for the density estimates. -/
private noncomputable def row (t : Finset V) (x : V) : ℝ :=
  ∑ y ∈ t, if G.Adj x y then 1 else 0

/-- Ordered adjacency count. In particular, an internal edge of `s` contributes two
units to `mass G s s`. -/
private noncomputable def mass (s t : Finset V) : ℝ := ∑ x ∈ s, row G t x

private lemma row_nonneg (t : Finset V) (x : V) : 0 ≤ row G t x :=
  sum_nonneg fun _ _ => by split <;> norm_num

private lemma row_mono {t u : Finset V} (htu : t ⊆ u) (x : V) : row G t x ≤ row G u x :=
  sum_le_sum_of_subset_of_nonneg htu fun _ _ _ => by split <;> norm_num

private lemma mass_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' :=
  calc mass G s t ≤ mass G s' t :=
         sum_le_sum_of_subset_of_nonneg hs fun x _ _ => row_nonneg G t x
       _ ≤ mass G s' t' := sum_le_sum fun x _ => row_mono G ht x

private lemma mass_comm (s t : Finset V) : mass G s t = mass G t s := by
  unfold mass row
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [G.adj_comm x y]

private lemma mass_univ [Fintype V] : mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  simp only [mass, row, ← G.degree_eq_sum_if_adj]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma degree_induce_eq_row (s : Finset V) (x : s) :
    ((G.induce (s : Set V)).degree x : ℝ) = row G s x := by
  rw [(G.induce (s : Set V)).degree_eq_sum_if_adj]
  exact sum_attach s (fun y => if G.Adj x y then (1 : ℝ) else 0)

/-- Removing `a` loses at most two copies of the adjacency mass out of `a`. -/
private lemma mass_sdiff [DecidableEq V] {a s : Finset V} (ha : a ⊆ s) :
    mass G s s ≤ mass G (s \ a) (s \ a) + 2 * mass G a s := by
  have h₁ : mass G (s \ a) s + mass G a s = mass G s s := sum_sdiff ha
  have h₂ : mass G (s \ a) (s \ a) + mass G a (s \ a) = mass G s (s \ a) := sum_sdiff ha
  rw [mass_comm G s (s \ a)] at h₂
  linarith [mass_mono G (Subset.rfl : a ⊆ a) (sdiff_subset : s \ a ⊆ s)]

private lemma mass_erase [DecidableEq V] {r : Finset V} {x : V} (hx : x ∈ r) :
    mass G r r ≤ mass G (r.erase x) (r.erase x) + 2 * row G r x := by
  have h₁ : mass G (r.erase x) r + row G r x = mass G r r := sum_erase_add r _ hx
  have h₂ : mass G (r.erase x) (r.erase x) + row G (r.erase x) x = mass G r (r.erase x) :=
    sum_erase_add r _ hx
  rw [mass_comm G r (r.erase x)] at h₂
  linarith [row_mono G (erase_subset x r) x]

/-- Maximize ordered edge count minus a linear vertex cost. Positive potential
ensures that the maximizer is nonempty, and erasing one vertex tests its degree. -/
private lemma prune (t : Finset V) (b : ℝ) (h : 2 * b * #t < mass G t t) :
    ∃ r ⊆ t, r.Nonempty ∧ ∀ x ∈ r, b ≤ row G r x := by
  classical
  let F (u : Finset V) := mass G u u - 2 * b * #u
  obtain ⟨r, hr, hmax⟩ := exists_max_image t.powerset F t.powerset_nonempty
  have hrt := mem_powerset.mp hr
  have hpos : 0 < F r := (sub_pos.mpr h).trans_le (hmax t (mem_powerset.mpr Subset.rfl))
  refine ⟨r, hrt, nonempty_iff_ne_empty.mpr ?_, ?_⟩
  · rintro rfl
    simp [F, mass] at hpos
  · intro x hx
    have he := hmax (r.erase x) (mem_powerset.mpr ((erase_subset x r).trans hrt))
    change mass G (r.erase x) (r.erase x) - 2 * b * #(r.erase x) ≤ mass G r r - 2 * b * #r at he
    have hc : (#(r.erase x) : ℝ) + 1 = #r := by exact_mod_cast card_erase_add_one hx
    rw [← hc] at he
    linarith [mass_erase G hx]

end Counts

/-- Finite averaging, as in `Density.lean`: discard a minimum-weight element until
exactly `k` elements remain. -/
private lemma chooseAvg {X : Type*} (w : X → ℝ) (s : Finset X) {k : ℕ} (h : k ≤ #s) :
    ∃ v ⊆ s, #v = k ∧ (∑ x ∈ s, w x) * k ≤ (∑ x ∈ v, w x) * #s := by
  classical
  by_cases hk : k = 0
  · exact ⟨∅, empty_subset _, by simp [hk], by simp [hk]⟩
  induction s using strongInductionOn with
  | _ s ih =>
    rcases lt_or_eq_of_le h with h | h
    · have hs : 0 < #s := by omega
      obtain ⟨a, ha, hmin⟩ := exists_min_image s w (card_pos.mp hs)
      let t := s.erase a
      have hts : t ⊂ s := erase_ssubset ha
      have htc : #t + 1 = #s := by simpa [t] using card_erase_add_one ha
      obtain ⟨v, hv, hvc, hw⟩ := ih t hts (by omega)
      refine ⟨v, hv.trans hts.subset, hvc, ?_⟩
      have av : (#t : ℝ) * w a ≤ ∑ x ∈ t, w x := by
        simpa using card_nsmul_le_sum t w (w a) (fun x hx => hmin x (hts.subset hx))
      have hw' := sum_erase_add s w ha
      change ∑ x ∈ t, w x + w a = ∑ x ∈ s, w x at hw'
      rw [← hw', ← htc, Nat.cast_add, Nat.cast_one, add_mul, mul_add, mul_one]
      have hkT : 0 < (#t : ℝ) := by exact_mod_cast (show 0 < #t by omega)
      have he : w a * k ≤ ∑ x ∈ v, w x := by
        apply le_of_mul_le_mul_left ?_ hkT
        calc _ = (#t * w a) * k := by ring
             _ ≤ (∑ x ∈ t, w x) * k := by gcongr
             _ ≤ _ := hw.trans_eq (mul_comm ..)
      linarith
    · exact ⟨s, Subset.rfl, h.symm, by simp [h]⟩

section Density

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Maximize `mass(u,u) / |u|^(1+τ)`. The equality for the chosen set and the
inequality for all competitors are written without division, also for `u = ∅`. -/
private lemma maximize_density [Fintype V] (τ B : ℝ) (hB : 0 ≤ B)
    (hrich : B * (Fintype.card V : ℝ) ^ τ * Fintype.card V < mass G univ univ) :
    ∃ s : Finset V, s.Nonempty ∧ ∃ M : ℝ, B < M ∧
      mass G s s = M * (#s : ℝ) ^ τ * #s ∧
      ∀ u, mass G u u ≤ M * (#u : ℝ) ^ τ * #u := by
  classical
  let f (u : Finset V) := mass G u u / ((#u : ℝ) ^ τ * #u)
  have hid (u : Finset V) : mass G u u = f u * (#u : ℝ) ^ τ * #u := by
    rcases u.eq_empty_or_nonempty with rfl | hu
    · simp [mass]
    · have hpos : 0 < (#u : ℝ) := by exact_mod_cast hu.card_pos
      rw [mul_assoc]
      exact (div_mul_cancel₀ _ (by positivity : (#u : ℝ) ^ τ * #u ≠ 0)).symm
  obtain ⟨s, _, hmax⟩ := exists_max_image univ f (univ_nonempty (α := Finset V))
  have hbound (u : Finset V) : mass G u u ≤ f s * (#u : ℝ) ^ τ * #u :=
    (hid u).le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hmax u (mem_univ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) τ))
      (Nat.cast_nonneg _))
  have hfull := hbound univ
  simp only [card_univ] at hfull
  have hgt := lt_of_mul_lt_mul_right (hrich.trans_le hfull) (Nat.cast_nonneg _)
  have hgood := lt_of_mul_lt_mul_right hgt (Real.rpow_nonneg (Nat.cast_nonneg _) τ)
  refine ⟨s, nonempty_iff_ne_empty.mpr ?_, f s, hgood, hid s, hbound⟩
  rintro rfl
  simp [f, mass] at hgood
  linarith

/-- A small set cannot carry more than one quarter of the adjacency mass in a
maximal-density set: sample equally many opposite endpoints, and test their union
with the small set against the global density maximum. -/
private lemma small_mass {s a : Finset V} (has : a ⊆ s) {M p τ : ℝ}
    (hM : 0 ≤ M) (hp : 0 ≤ p) (hτ : 0 ≤ τ) (hpτ : 8 ≤ p ^ τ)
    (hsmall : 2 * (#a : ℝ) * p ≤ #s)
    (hbound : ∀ u, mass G u u ≤ M * (#u : ℝ) ^ τ * #u) :
    mass G a s ≤ M * (#s : ℝ) ^ τ * #s / 4 := by
  classical
  rcases a.eq_empty_or_nonempty with rfl | ha
  · simp only [mass, sum_empty]; positivity
  have hk : 0 < (#a : ℝ) := by exact_mod_cast ha.card_pos
  obtain ⟨b, _, hb, havg⟩ := chooseAvg (row G a) s (card_le_card has)
  have hu : (#(b ∪ a) : ℝ) ≤ 2 * #a := by
    exact_mod_cast (show #(b ∪ a) ≤ 2 * #a by have := card_union_le b a; omega)
  have hscale := Real.rpow_le_rpow (by positivity) hsmall hτ
  rw [Real.mul_rpow (by positivity) hp] at hscale
  have huτ : (#(b ∪ a) : ℝ) ^ τ ≤ (#s : ℝ) ^ τ / 8 := by
    have h₁ := Real.rpow_le_rpow (by positivity) hu hτ
    have h₂ := mul_le_mul_of_nonneg_left hpτ (Real.rpow_nonneg (by positivity : 0 ≤ 2 * (#a : ℝ)) τ)
    linarith
  have hba : mass G b a ≤ (M * (#s : ℝ) ^ τ / 4) * #a := calc
    mass G b a ≤ mass G (b ∪ a) (b ∪ a) := mass_mono G subset_union_left subset_union_right
    _ ≤ M * (#(b ∪ a) : ℝ) ^ τ * #(b ∪ a) := hbound _
    _ ≤ M * ((#s : ℝ) ^ τ / 8) * (2 * #a) := by gcongr
    _ = _ := by ring
  apply le_of_mul_le_mul_right ?_ hk
  calc mass G a s * #a = mass G s a * #a := by rw [mass_comm G a s]
       _ ≤ mass G b a * #s := havg
       _ ≤ (M * (#s : ℝ) ^ τ / 4 * #a) * #s := mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg _)
       _ = _ := by ring

end Density

universe u

/-- Erdős–Simonovits almost-regularization. The ratio `K` is uniform in `c` and the
graph, while `δ` is at least `c` times the `τ`-power of the **output** vertex count.
One can take `p = ⌈8^(τ⁻¹)⌉₊`, `K = 16*p`, and `C = 4*c`. -/
theorem regularize (τ : ℝ) (hτ : 0 < τ) (_hτ₁ : τ < 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        C * (Fintype.card V : ℝ) ^ (1 + τ) < (G.edgeFinset.card : ℝ) →
        ∃ s : Finset V, s.Nonempty ∧ ∃ δ : ℕ, c * (s.card : ℝ) ^ τ ≤ (δ : ℝ) ∧
          ∀ x : s, δ ≤ (G.induce (s : Set V)).degree x ∧
            (G.induce (s : Set V)).degree x ≤ K * δ := by
  classical
  let p : ℕ := ⌈(8 : ℝ) ^ τ⁻¹⌉₊
  have hp : 0 < p := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hpτ : 8 ≤ (p : ℝ) ^ τ :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) (Nat.cast_nonneg _) hτ).mp (Nat.le_ceil _)
  refine ⟨16 * p, by positivity, ?_⟩
  intro c hc
  refine ⟨4 * c, by linarith, ?_⟩
  intro V _ G _ hG
  obtain ⟨s, hs, M, hM, hmass, hmax⟩ := maximize_density G τ (8 * c) (by linarith) (by
    rw [mass_univ]
    rw [Real.rpow_add_of_nonneg (by positivity) (by norm_num) hτ.le, Real.rpow_one] at hG
    linarith)
  let d := M * (#s : ℝ) ^ τ
  change mass G s s = d * #s at hmass
  have hspos : 0 < (#s : ℝ) := by exact_mod_cast hs.card_pos
  have hMpos : 0 < M := by linarith
  have hd : 0 < d := mul_pos hMpos (Real.rpow_pos_of_pos hspos _)
  -- Markov's inequality for the degrees in `s` bounds the size of the high set.
  let a := s.filter (fun x => 2 * (p : ℝ) * d < row G s x)
  have has : a ⊆ s := filter_subset ..
  have hsmall : 2 * (#a : ℝ) * p ≤ #s := by
    apply le_of_mul_le_mul_right ?_ hd
    calc _ = (#a : ℝ) * (2 * p * d) := by ring
         _ ≤ mass G a s := by
           simpa only [nsmul_eq_mul, mass] using card_nsmul_le_sum a (row G s) (2 * p * d)
             (fun x hx => (mem_filter.mp hx).2.le)
         _ ≤ mass G s s := mass_mono G has Subset.rfl
         _ = _ := hmass.trans (mul_comm ..)
  have ha := small_mass G has hMpos.le (Nat.cast_nonneg _) hτ.le hpτ hsmall hmax
  change mass G a s ≤ d * #s / 4 at ha
  let t := s \ a
  have hts : t ⊆ s := sdiff_subset
  have htc : (#t : ℝ) ≤ #s := by exact_mod_cast card_le_card hts
  have hloss := mass_sdiff G has
  change mass G s s ≤ mass G t t + 2 * mass G a s at hloss
  have hpot : 2 * (d / 8) * #t < mass G t t := by
    linarith [mul_le_mul_of_nonneg_left htc hd.le, mul_pos hd hspos]
  obtain ⟨r, hrt, hr, hmin⟩ := prune G t _ hpot
  have hrs := hrt.trans hts
  refine ⟨r, hr, ⌈d / 8⌉₊, ?_, ?_⟩
  · have hrc : (#r : ℝ) ≤ #s := by exact_mod_cast card_le_card hrs
    calc c * (#r : ℝ) ^ τ ≤ c * (#s : ℝ) ^ τ := by
           exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrc hτ.le) (by linarith)
         _ ≤ d / 8 := by
           dsimp [d]
           linarith [mul_le_mul_of_nonneg_right hM.le (Real.rpow_nonneg (Nat.cast_nonneg s.card) τ)]
         _ ≤ _ := Nat.le_ceil _
  · intro x
    have hx := mem_sdiff.mp (hrt x.property)
    have hup : row G s x ≤ 2 * (p : ℝ) * d :=
      le_of_not_gt fun h => hx.2 (mem_filter.mpr ⟨hx.1, h⟩)
    constructor
    · apply Nat.ceil_le.mpr
      rw [degree_induce_eq_row]
      exact hmin x x.property
    · apply (Nat.cast_le (α := ℝ)).mp
      push_cast
      calc ((G.induce (r : Set V)).degree x : ℝ) = row G r x := degree_induce_eq_row G r x
           _ ≤ row G s x := row_mono G hrs x
           _ ≤ 2 * (p : ℝ) * d := hup
           _ = 16 * (p : ℝ) * (d / 8) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

/-- The nonempty output in `regularize` meets any fixed natural degree floor `D₀`
with `(D₀ : ℝ) ≤ c`; no second regularization or size hypothesis is needed. -/
lemma regularize.degree_floor {V : Type*} {s : Finset V} (hs : s.Nonempty)
    {τ c : ℝ} (hτ : 0 ≤ τ) {D₀ δ : ℕ} (hD : (D₀ : ℝ) ≤ c)
    (hδ : c * (s.card : ℝ) ^ τ ≤ (δ : ℝ)) : D₀ ≤ δ := by
  have hs' : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  exact_mod_cast hD.trans ((le_mul_of_one_le_right (le_trans (Nat.cast_nonneg _) hD)
    (Real.one_le_rpow hs' hτ)).trans hδ)

end E571
