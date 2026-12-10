import Mathlib

/-!
# Finite almost-regularization

A density-maximizing induced subgraph, a finite weighted selection argument,
and maximization of an edge-minus-vertex potential give almost-regularization
without a lower bound on the order of the retained graph. This is the form
needed for upper Turán bounds with an arbitrarily large density constant.

All auxiliary edge counts are ordered counts (twice the usual number of edges).
-/

namespace Erdos571Proof
namespace AlmostRegular

open Finset

variable {V : Type*}

/-- Sum of the weights on a fixed-size subset is at least its proportional share
of the total. The proof is deterministic: maximize the sum and exchange a pair. -/
theorem exists_subset_sum_ge (s : Finset V) (f : V → ℝ) {a : ℕ} (ha : a ≤ s.card) :
    ∃ t ⊆ s, t.card = a ∧
      (a : ℝ) * (∑ v ∈ s, f v) ≤ (s.card : ℝ) * (∑ v ∈ t, f v) := by
  classical
  obtain ⟨t, ht, hmax⟩ := (s.powersetCard a).exists_max_image
    (fun t => ∑ v ∈ t, f v) (Finset.powersetCard_nonempty.mpr ha)
  obtain ⟨hts, hta⟩ := Finset.mem_powersetCard.mp ht
  have hpair : ∀ x ∈ t, ∀ y ∈ s \ t, f y ≤ f x := by
    intro x hx y hy
    obtain ⟨hys, hyt⟩ := Finset.mem_sdiff.mp hy
    have hyerase : y ∉ t.erase x := fun h => hyt (Finset.mem_of_mem_erase h)
    have hex : insert y (t.erase x) ∈ s.powersetCard a := by
      apply Finset.mem_powersetCard.mpr
      constructor
      · exact Finset.insert_subset hys (Finset.Subset.trans (Finset.erase_subset _ _) hts)
      · rw [Finset.card_insert_of_notMem hyerase, Finset.card_erase_of_mem hx]
        have : 0 < t.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
    have hle := hmax _ hex
    rw [Finset.sum_insert hyerase] at hle
    have heq := Finset.sum_erase_add t f hx
    linarith
  have hsum : (t.card : ℝ) * (∑ y ∈ s \ t, f y) ≤
      ((s \ t).card : ℝ) * (∑ x ∈ t, f x) := by
    calc
      _ = ∑ x ∈ t, ∑ y ∈ s \ t, f y := by simp
      _ ≤ ∑ x ∈ t, ∑ y ∈ s \ t, f x :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair x hx y hy
      _ = _ := by simp [Finset.mul_sum]
  have hcard : ((s \ t).card : ℝ) + t.card = s.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hts
  have heq := Finset.sum_sdiff (f := f) hts
  refine ⟨t, hts, hta, ?_⟩
  rw [← hta]
  rw [← heq, ← hcard]
  nlinarith only [hsum]

noncomputable section

/-- Degree into a specified finite vertex set, as a real number. -/
def degreeOn (G : SimpleGraph V) (s : Finset V) (v : V) : ℝ := by
  classical
  exact ∑ w ∈ s, if G.Adj v w then 1 else 0

/-- Ordered edges from one specified finite vertex set into another. -/
def cut (G : SimpleGraph V) (s t : Finset V) : ℝ :=
  ∑ v ∈ s, degreeOn G t v

/-- Ordered edges within a finite vertex set. -/
def mass (G : SimpleGraph V) (s : Finset V) : ℝ := cut G s s

variable (G : SimpleGraph V)

@[simp] theorem degreeOn_empty (v : V) : degreeOn G ∅ v = 0 := by simp [degreeOn]
@[simp] theorem cut_empty_left (s : Finset V) : cut G ∅ s = 0 := by simp [cut]
@[simp] theorem cut_empty_right (s : Finset V) : cut G s ∅ = 0 := by simp [cut]
@[simp] theorem mass_empty : mass G ∅ = 0 := by simp [mass]

theorem degreeOn_nonneg (s : Finset V) (v : V) : 0 ≤ degreeOn G s v := by
  apply Finset.sum_nonneg
  intro w hw
  split_ifs <;> norm_num

theorem cut_nonneg (s t : Finset V) : 0 ≤ cut G s t :=
  Finset.sum_nonneg fun v _ => degreeOn_nonneg G t v

theorem mass_nonneg (s : Finset V) : 0 ≤ mass G s := cut_nonneg G s s

theorem cut_comm (s t : Finset V) : cut G s t = cut G t s := by
  classical
  simp only [cut, degreeOn]
  rw [Finset.sum_comm]
  simp_rw [G.adj_comm]

theorem degreeOn_mono {s t : Finset V} (hst : s ⊆ t) (v : V) :
    degreeOn G s v ≤ degreeOn G t v := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg hst
  intro w hw hn
  split_ifs <;> norm_num

theorem cut_mono {s₁ s₂ t₁ t₂ : Finset V} (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) :
    cut G s₁ t₁ ≤ cut G s₂ t₂ := by
  calc
    _ ≤ cut G s₁ t₂ := Finset.sum_le_sum fun v _ => degreeOn_mono G ht v
    _ ≤ cut G s₂ t₂ := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun v _ _ => degreeOn_nonneg G t₂ v)

variable [DecidableEq V]

theorem cut_union_left {s t : Finset V} (u : Finset V) (h : Disjoint s t) :
    cut G (s ∪ t) u = cut G s u + cut G t u := by
  classical
  exact Finset.sum_union h

theorem cut_union_right (s : Finset V) {t u : Finset V} (h : Disjoint t u) :
    cut G s (t ∪ u) = cut G s t + cut G s u := by
  rw [cut_comm G, cut_union_left G s h, cut_comm G t, cut_comm G u]

theorem mass_union {s t : Finset V} (h : Disjoint s t) :
    mass G (s ∪ t) = mass G s + 2 * cut G s t + mass G t := by
  rw [mass, cut_union_left G _ h, cut_union_right G _ h, cut_union_right G _ h,
    cut_comm G t s]
  simp only [mass]
  ring

/-- Deleting `a` loses at most twice the sum of degrees on `a`. -/
theorem mass_le_sdiff_add_cut {s a : Finset V} (ha : a ⊆ s) :
    mass G s ≤ mass G (s \ a) + 2 * cut G a s := by
  classical
  have hd : Disjoint a (s \ a) := Finset.disjoint_left.mpr
    (fun v hv hv' => (Finset.mem_sdiff.mp hv').2 hv)
  have hu : a ∪ (s \ a) = s := Finset.union_sdiff_of_subset ha
  have hm := mass_union G hd
  have hc := cut_union_right G a hd
  rw [hu] at hm hc
  have hn := mass_nonneg G a
  change 0 ≤ cut G a a at hn
  change cut G s s ≤ cut G (s \ a) (s \ a) + 2 * cut G a s
  simp only [mass] at hm
  linarith


/-- The exact ordered-edge change when one vertex is removed. -/
theorem mass_erase_add {s : Finset V} {v : V} (hv : v ∈ s) :
    mass G (s.erase v) + 2 * degreeOn G s v = mass G s := by
  classical
  have hdeg : degreeOn G (s.erase v) v = degreeOn G s v := by
    have h := Finset.sum_erase_add s (fun w => if G.Adj v w then (1 : ℝ) else 0) hv
    simpa [degreeOn] using h
  have hd : Disjoint (s.erase v) {v} := by simp
  have hu : s.erase v ∪ {v} = s := by ext w; simp; grind
  have h := mass_union G hd
  rw [hu, cut_comm G (s.erase v) {v}] at h
  have hsingle : mass G {v} = 0 := by
    simp only [mass, cut, degreeOn, Finset.sum_singleton, SimpleGraph.irrefl, ite_false]
  have hcut : cut G {v} (s.erase v) = degreeOn G s v := by
    simpa only [cut, Finset.sum_singleton] using hdeg
  rw [hcut, hsingle, add_zero] at h
  exact h.symm

/-- Maximizing the edge-minus-vertex potential performs all low-degree pruning
at once. No iteration or asymptotic threshold is involved. -/
theorem exists_pruned (s : Finset V) {d : ℝ} (hd : 0 ≤ d) :
    ∃ t ⊆ s, mass G s - 2 * d * s.card ≤ mass G t ∧
      ∀ v ∈ t, d ≤ degreeOn G t v := by
  classical
  obtain ⟨t, ht, hmax⟩ := s.powerset.exists_max_image
    (fun t => mass G t - 2 * d * t.card) s.powerset_nonempty
  have hts := Finset.mem_powerset.mp ht
  refine ⟨t, hts, ?_, ?_⟩
  · have h := hmax s (Finset.mem_powerset_self s)
    have hn : 0 ≤ (t.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro v hv
    have h := hmax (t.erase v) (Finset.mem_powerset.mpr
      ((Finset.erase_subset _ _).trans hts))
    have he := mass_erase_add G hv
    have hc : ((t.erase v).card : ℝ) + 1 = t.card := by
      exact_mod_cast Finset.card_erase_add_one hv
    nlinarith

/-- Density control on induced subsets bounds the degree mass on any small set.
The weighted selection is from all of `s`, so no disjoint-sampling proviso is needed. -/
theorem cut_le_of_density {γ c : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c)
    {s a : Finset V} (has : a ⊆ s)
    (hdens : ∀ t ⊆ s, mass G t ≤ c * (t.card : ℝ) ^ (1 + γ)) :
    cut G a s ≤ c * (2 : ℝ) ^ (1 + γ) * s.card * (a.card : ℝ) ^ γ := by
  classical
  by_cases ha : a.Nonempty
  · have hap : 0 < (a.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
    have hsp : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
    obtain ⟨t, hts, hta, hsum⟩ := exists_subset_sum_ge s
      (fun v => degreeOn G a v) (Finset.card_le_card has)
    change (a.card : ℝ) * cut G s a ≤ (s.card : ℝ) * cut G t a at hsum
    rw [cut_comm G s a, cut_comm G t a] at hsum
    have hsub : a ∪ t ⊆ s := Finset.union_subset has hts
    have hunion : ((a ∪ t).card : ℝ) ≤ 2 * (a.card : ℝ) := by
      have hh := Finset.card_union_le a t
      rw [hta] at hh
      exact_mod_cast (show (a ∪ t).card ≤ 2 * a.card by omega)
    have hbound : cut G a t ≤ c * (2 * (a.card : ℝ)) ^ (1 + γ) := by
      calc
        cut G a t ≤ mass G (a ∪ t) :=
          cut_mono G Finset.subset_union_left Finset.subset_union_right
        _ ≤ c * ((a ∪ t).card : ℝ) ^ (1 + γ) := hdens _ hsub
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hunion (by linarith)) hc
    have hp : (a.card : ℝ) ^ (1 + γ) = (a.card : ℝ) * (a.card : ℝ) ^ γ := by
      rw [Real.rpow_add hap, Real.rpow_one]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hap.le, hp] at hbound
    apply (mul_le_mul_iff_right₀ hap).mp
    calc
      (a.card : ℝ) * cut G a s ≤ (s.card : ℝ) * cut G a t := hsum
      _ ≤ (s.card : ℝ) * (c * ((2 : ℝ) ^ (1 + γ) *
            ((a.card : ℝ) * (a.card : ℝ) ^ γ))) :=
        mul_le_mul_of_nonneg_left hbound hsp
      _ = _ := by ring
  · have ha0 : a = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    subst a
    simp [Real.zero_rpow (ne_of_gt hγ)]


omit [DecidableEq V] in
/-- There is an induced subset maximizing normalized ordered-edge density. -/
theorem exists_density_maximizer (s₀ : Finset V) {γ : ℝ}
    (hm₀ : 0 < mass G s₀) :
    ∃ s ⊆ s₀, s.Nonempty ∧ ∃ c : ℝ, 0 < c ∧
      mass G s₀ / (s₀.card : ℝ) ^ (1 + γ) ≤ c ∧
      mass G s = c * (s.card : ℝ) ^ (1 + γ) ∧
      ∀ t ⊆ s, mass G t ≤ c * (t.card : ℝ) ^ (1 + γ) := by
  classical
  have hs₀ : s₀.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, mass_empty] at hm₀
    exact lt_irrefl _ hm₀
  have hn₀ : 0 < (s₀.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs₀
  obtain ⟨s, hs, hmax⟩ := s₀.powerset.exists_max_image
    (fun t => mass G t / (t.card : ℝ) ^ (1 + γ)) s₀.powerset_nonempty
  let c := mass G s / (s.card : ℝ) ^ (1 + γ)
  have hbase : mass G s₀ / (s₀.card : ℝ) ^ (1 + γ) ≤ c :=
    hmax s₀ (Finset.mem_powerset_self _)
  have hc : 0 < c := (div_pos hm₀ (Real.rpow_pos_of_pos hn₀ _)).trans_le hbase
  have hsne : s.Nonempty := by
    by_contra h
    have hz := Finset.not_nonempty_iff_eq_empty.mp h
    simp [c, hz] at hc
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hsne
  have hss₀ := Finset.mem_powerset.mp hs
  refine ⟨s, hss₀, hsne, c, hc, hbase, ?_, ?_⟩
  · dsimp [c]
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn _).ne']
  · intro t hts
    by_cases ht : t.Nonempty
    · have hnt : 0 < (t.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hnt _)).mp
        (hmax t (Finset.mem_powerset.mpr (hts.trans hss₀)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, mass_empty]
      exact mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The vertices with very high degree can be deleted at a bounded edge cost. -/
theorem exists_trimmed {γ η c : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hc : 0 < c)
    (hsmall : 8 * (2 : ℝ) ^ (1 + γ) * η ^ γ ≤ 1)
    {s : Finset V} (hs : s.Nonempty)
    (heq : mass G s = c * (s.card : ℝ) ^ (1 + γ))
    (hdens : ∀ t ⊆ s, mass G t ≤ c * (t.card : ℝ) ^ (1 + γ)) :
    ∃ b ⊆ s, 3 * mass G s / 4 ≤ mass G b ∧
      ∀ v ∈ b, degreeOn G s v ≤ mass G s / (η * s.card) := by
  classical
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hm : 0 < mass G s := by rw [heq]; exact mul_pos hc (Real.rpow_pos_of_pos hn _)
  have hηn : 0 < η * (s.card : ℝ) := mul_pos hη hn
  let a := s.filter (fun v => mass G s / (η * s.card) < degreeOn G s v)
  have has : a ⊆ s := Finset.filter_subset _ _
  have hsum : (a.card : ℝ) * (mass G s / (η * s.card)) ≤ mass G s := by
    calc
      _ = ∑ v ∈ a, mass G s / (η * s.card) := by simp
      _ ≤ cut G a s := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2.le
      _ ≤ mass G s := cut_mono G has Finset.Subset.rfl
  have ha : (a.card : ℝ) ≤ η * s.card := by
    apply (mul_le_mul_iff_left₀ hm).mp
    calc
      (a.card : ℝ) * mass G s =
          ((a.card : ℝ) * (mass G s / (η * s.card))) * (η * s.card) := by
        rw [mul_assoc, div_mul_cancel₀ _ hηn.ne']
      _ ≤ mass G s * (η * s.card) := mul_le_mul_of_nonneg_right hsum hηn.le
      _ = _ := mul_comm _ _
  have heq' : mass G s = c * s.card * (s.card : ℝ) ^ γ := by
    rw [heq, Real.rpow_add hn, Real.rpow_one]
    ring
  have hinc : cut G a s ≤ (2 : ℝ) ^ (1 + γ) * η ^ γ * mass G s := by
    calc
      cut G a s ≤ c * (2 : ℝ) ^ (1 + γ) * s.card * (a.card : ℝ) ^ γ :=
        cut_le_of_density G hγ hc.le has hdens
      _ ≤ c * (2 : ℝ) ^ (1 + γ) * s.card * (η * (s.card : ℝ)) ^ γ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) ha hγ.le)
          (by positivity)
      _ = _ := by rw [Real.mul_rpow hη.le hn.le, heq']; ring
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hm.le
  have hloss : 2 * cut G a s ≤ mass G s / 4 := by nlinarith [hinc]
  refine ⟨s \ a, Finset.sdiff_subset, ?_, ?_⟩
  · have hdel := mass_le_sdiff_add_cut G has
    linarith
  · intro v hv
    obtain ⟨hvs, hva⟩ := Finset.mem_sdiff.mp hv
    exact le_of_not_gt (fun h => hva (Finset.mem_filter.mpr ⟨hvs, h⟩))

/-- A positive cutoff, depending only on the exponent. -/
theorem exists_cutoff {γ : ℝ} (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ 8 * (2 : ℝ) ^ (1 + γ) * η ^ γ ≤ 1 := by
  let B : ℝ := 8 * (2 : ℝ) ^ (1 + γ)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(B⁻¹) ^ γ⁻¹, Real.rpow_pos_of_pos (inv_pos.mpr hB) _, ?_⟩
  rw [Real.rpow_inv_rpow (inv_nonneg.mpr hB.le) hγ.ne']
  exact (mul_inv_cancel₀ hB.ne').le

/-- Finite-set version of almost-regularization. `d` is a positive real lower
degree bound, while `8/η` is independent of the original density and order. -/
theorem exists_regular_subset {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hsmall : 8 * (2 : ℝ) ^ (1 + γ) * η ^ γ ≤ 1)
    (s₀ : Finset V) (hm₀ : 0 < mass G s₀) :
    ∃ t ⊆ s₀, t.Nonempty ∧ ∃ d : ℝ, 0 < d ∧
      (mass G s₀ / (s₀.card : ℝ) ^ (1 + γ)) * (t.card : ℝ) ^ γ / 8 ≤ d ∧
      (∀ v ∈ t, d ≤ degreeOn G t v) ∧
      (∀ v ∈ t, degreeOn G t v ≤ (8 / η) * d) := by
  classical
  obtain ⟨s, hss₀, hs, c, hc, hbase, heq, hdens⟩ :=
    exists_density_maximizer G s₀ hm₀
  obtain ⟨b, hbs, hbmass, hbdeg⟩ := exists_trimmed G hγ hη hc hsmall hs heq hdens
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hm : 0 < mass G s := by rw [heq]; exact mul_pos hc (Real.rpow_pos_of_pos hn _)
  let d : ℝ := mass G s / (8 * s.card)
  have hd : 0 < d := div_pos hm (mul_pos (by norm_num) hn)
  obtain ⟨t, htb, htmass, htdeg⟩ := exists_pruned G b hd.le
  have hts : t ⊆ s := htb.trans hbs
  have hbn : (b.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card hbs
  have hdn : 2 * d * (s.card : ℝ) = mass G s / 4 := by
    dsimp [d]
    field_simp
    ring
  have hmass : mass G s / 2 ≤ mass G t := by
    have hcost := mul_le_mul_of_nonneg_left hbn (show 0 ≤ 2 * d by positivity)
    linarith
  have ht : t.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh, mass_empty] at hmass
    linarith
  refine ⟨t, hts.trans hss₀, ht, d, hd, ?_, htdeg, ?_⟩
  · have htn : (t.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card hts
    have htpow := Real.rpow_le_rpow (Nat.cast_nonneg _) htn hγ.le
    have hdexpr : d = c * (s.card : ℝ) ^ γ / 8 := by
      dsimp [d]
      rw [heq, Real.rpow_add hn, Real.rpow_one]
      field_simp
    calc
      _ ≤ c * (t.card : ℝ) ^ γ / 8 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (by norm_num)
      _ ≤ c * (s.card : ℝ) ^ γ / 8 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htpow hc.le) (by norm_num)
      _ = d := hdexpr.symm
  · intro v hv
    calc
      degreeOn G t v ≤ degreeOn G s v := degreeOn_mono G hts v
      _ ≤ mass G s / (η * s.card) := hbdeg v (htb hv)
      _ = (8 / η) * d := by dsimp [d]; field_simp


omit [DecidableEq V]

/-- Agreement with the usual finite graph degree. -/
theorem degreeOn_univ [Fintype V] [DecidableRel G.Adj] (v : V) :
    degreeOn G Finset.univ v = (G.degree v : ℝ) := by
  classical
  calc
    degreeOn G Finset.univ v = ∑ w : V, if G.Adj v w then (1 : ℝ) else 0 := by
      unfold degreeOn
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : G.Adj v w <;> simp [h]
    _ = (G.degree v : ℝ) := by
      rw [Finset.sum_boole, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

/-- The auxiliary mass is exactly twice the ordinary edge count. -/
theorem mass_univ [Fintype V] [DecidableRel G.Adj] :
    mass G Finset.univ = 2 * (G.edgeFinset.card : ℝ) := by
  simp only [mass, cut, degreeOn_univ, ← Nat.cast_sum,
    G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

/-- Agreement with degree in the induced subgraph. -/
theorem degreeOn_induce [DecidableRel G.Adj] (s : Finset V) (v : (s : Set V)) :
    degreeOn G s v = ((G.induce (s : Set V)).degree v : ℝ) := by
  classical
  calc
    degreeOn G s v = ∑ w ∈ s, if G.Adj v w then (1 : ℝ) else 0 := by
      unfold degreeOn
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : G.Adj v w <;> simp [h]
    _ = ∑ w : (s : Set V), if G.Adj v w then (1 : ℝ) else 0 :=
      Finset.sum_subtype s (fun _ => Iff.rfl) _
    _ = degreeOn (G.induce (s : Set V)) Finset.univ v := by
      unfold degreeOn
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : G.Adj v w <;> simp [h]
    _ = _ := degreeOn_univ _ v

end
end AlmostRegular

universe u

/-- **All-finite almost-regularization.** The degree-ratio constant depends only
on `γ`, not on the order or density of the host. The induced graph on `s` is
nonempty and has minimum degree at least
`(1/4) (e(G) / |G|^(1+γ)) |s|^γ`.

The assertion holds for every positive exponent; the upper-Turán application
uses `0 < γ < 1`. No polynomial lower bound on `|s|` is needed. The canonical
copy into `G` is `SimpleGraph.Copy.induce G (s : Set V)`. -/
theorem exists_almost_regular {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], 0 < G.edgeFinset.card →
        ∃ s : Finset V, s.Nonempty ∧
          (G.induce (s : Set V)).maxDegree ≤ K * (G.induce (s : Set V)).minDegree ∧
          (G.edgeFinset.card : ℝ) / (4 * (Fintype.card V : ℝ) ^ (1 + γ)) *
            (s.card : ℝ) ^ γ ≤ ((G.induce (s : Set V)).minDegree : ℝ) := by
  classical
  obtain ⟨η, hη, hsmall⟩ := AlmostRegular.exists_cutoff hγ
  let K : ℕ := ⌈8 / η⌉₊ + 1
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hKreal : 8 / η ≤ (K : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right ⌈8 / η⌉₊ 1)
  refine ⟨K, hK, ?_⟩
  intro V _ _ G _ he
  have hm : 0 < AlmostRegular.mass G Finset.univ := by
    rw [AlmostRegular.mass_univ]
    exact mul_pos (by norm_num) (by exact_mod_cast he)
  obtain ⟨s, _, hs, d, hd, hdens, hlow, hupp⟩ :=
    AlmostRegular.exists_regular_subset G hγ hη hsmall Finset.univ hm
  let H := G.induce (s : Set V)
  let : Nonempty (s : Set V) := by
    obtain ⟨v, hv⟩ := hs
    exact ⟨⟨v, hv⟩⟩
  obtain ⟨vmin, hvmin⟩ := H.exists_minimal_degree_vertex
  obtain ⟨vmax, hvmax⟩ := H.exists_maximal_degree_vertex
  have hdmin : d ≤ (H.minDegree : ℝ) := by
    rw [hvmin]
    exact (hlow vmin vmin.property).trans_eq (AlmostRegular.degreeOn_induce G s vmin)
  have hmax : (H.maxDegree : ℝ) ≤ (K : ℝ) * (H.minDegree : ℝ) := by
    rw [hvmax]
    calc
      (H.degree vmax : ℝ) = AlmostRegular.degreeOn G s vmax :=
        (AlmostRegular.degreeOn_induce G s vmax).symm
      _ ≤ (8 / η) * d := hupp vmax vmax.property
      _ ≤ (K : ℝ) * (H.minDegree : ℝ) :=
        mul_le_mul hKreal hdmin hd.le (Nat.cast_nonneg _)
  refine ⟨s, hs, by exact_mod_cast hmax, ?_⟩
  apply le_trans _ hdmin
  simp only [AlmostRegular.mass_univ, Finset.card_univ] at hdens
  convert hdens using 1 <;> (first | rfl | ring_nf)


/-- Version with vertices indexed by `Fin m` and an explicit ordinary graph
copy into the host. The selected graph is isomorphic to an induced subgraph. -/
theorem exists_almost_regular_fin {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], 0 < G.edgeFinset.card →
        ∃ m : ℕ, 0 < m ∧ ∃ H : SimpleGraph (Fin m), ∃ _ : DecidableRel H.Adj,
          H.IsContained G ∧ H.maxDegree ≤ K * H.minDegree ∧
          (G.edgeFinset.card : ℝ) / (4 * (Fintype.card V : ℝ) ^ (1 + γ)) *
            (m : ℝ) ^ γ ≤ (H.minDegree : ℝ) := by
  classical
  obtain ⟨K, hK, hreg⟩ := exists_almost_regular.{u} hγ
  refine ⟨K, hK, ?_⟩
  intro V _ _ G _ he
  obtain ⟨s, hs, hratio, hdens⟩ := hreg G he
  let e := (Fintype.equivFin (s : Set V)).symm
  let H := (G.induce (s : Set V)).comap e
  let iso : H ≃g G.induce (s : Set V) := SimpleGraph.Iso.comap e _
  refine ⟨Fintype.card (s : Set V), ?_, H, inferInstance,
    ⟨(SimpleGraph.Copy.induce G (s : Set V)).comp iso.toCopy⟩, ?_, ?_⟩
  · simpa using Finset.card_pos.mpr hs
  · simpa only [iso.maxDegree_eq, iso.minDegree_eq] using hratio
  · simpa only [iso.minDegree_eq, Finset.coe_sort_coe, Fintype.card_coe] using hdens

/-- Almost-regular minimum-degree forcing implies an all-orders edge bound.
The constant supplied by forcing at the regularization ratio is enlarged only
by a factor of four. The forcing hypothesis needs only graphs on `Fin n`. -/
theorem edge_bound_of_almost_regular_forcing {W : Type*} (F : SimpleGraph W)
    {γ : ℝ} (hγ : 0 < γ)
    (hforce : ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → ∀ H : SimpleGraph (Fin n), ∀ _ : DecidableRel H.Adj,
        H.maxDegree ≤ K * H.minDegree →
        C * (n : ℝ) ^ γ ≤ (H.minDegree : ℝ) → F.IsContained H) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], F.Free G →
        (G.edgeFinset.card : ℝ) ≤ B * (Fintype.card V : ℝ) ^ (1 + γ) := by
  classical
  obtain ⟨K, hK, hreg⟩ := exists_almost_regular_fin.{u} hγ
  obtain ⟨C, hC, hforceC⟩ := hforce K hK
  refine ⟨4 * C, mul_pos (by norm_num) hC, ?_⟩
  intro V _ _ G _ hfree
  by_contra hbound
  have hlt : (4 * C) * (Fintype.card V : ℝ) ^ (1 + γ) < G.edgeFinset.card :=
    lt_of_not_ge hbound
  have he : 0 < G.edgeFinset.card := by
    have hn := Real.rpow_nonneg (show 0 ≤ (Fintype.card V : ℝ) by positivity) (1 + γ)
    have : 0 < (G.edgeFinset.card : ℝ) :=
      lt_of_le_of_lt (mul_nonneg (by positivity) hn) hlt
    exact_mod_cast this
  obtain ⟨m, hm, H, instH, hcopy, hratio, hdens⟩ := hreg G he
  let : DecidableRel H.Adj := instH
  have hV : Nonempty V := by
    obtain ⟨f⟩ := hcopy
    exact ⟨f ⟨0, hm⟩⟩
  have hn : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hV
  have hp : 0 < (Fintype.card V : ℝ) ^ (1 + γ) := Real.rpow_pos_of_pos hn _
  have hcoeff : C ≤ (G.edgeFinset.card : ℝ) /
      (4 * (Fintype.card V : ℝ) ^ (1 + γ)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hp)).mpr
    nlinarith
  have hmin : C * (m : ℝ) ^ γ ≤ (H.minDegree : ℝ) :=
    (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hdens
  exact hfree ((hforceC m hm H instH hratio hmin).trans hcopy)

/-- Upper-bound reduction in the exact asymptotic notation of the project.
A polynomial lower bound on the retained order is not an input. -/
theorem extremal_isBigO_of_almost_regular_forcing {W : Type*} (F : SimpleGraph W)
    {γ : ℝ} (hγ : 0 < γ)
    (hforce : ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → ∀ H : SimpleGraph (Fin n), ∀ _ : DecidableRel H.Adj,
        H.maxDegree ≤ K * H.minDegree →
        C * (n : ℝ) ^ γ ≤ (H.minDegree : ℝ) → F.IsContained H) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n F : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + γ)) := by
  classical
  obtain ⟨B, hB, hbound⟩ := edge_bound_of_almost_regular_forcing.{0, _} F hγ hforce
  apply Asymptotics.IsBigO.of_bound B
  apply Filter.Eventually.of_forall
  intro n
  have hn : 0 ≤ (n : ℝ) ^ (1 + γ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ SimpleGraph.extremalNumber n F by positivity),
    abs_of_nonneg hn]
  have h := (SimpleGraph.extremalNumber_le_iff_of_nonneg (V := Fin n) F
    (mul_nonneg hB.le hn)).mpr (fun {G} _ hfree => by
      simpa using hbound G hfree)
  simpa using h

end Erdos571Proof
