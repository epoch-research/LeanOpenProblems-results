import Submission.Router

/-!
Maximize the ordered edge count divided by `n^(1+γ)` over induced graphs.
If `b` vertices account for a large degree sum, one can detect it on at most
`2 * b` vertices: select another `b` vertices with at least the average number
of neighbors in the first set. Maximality thus bounds the mass lost when
trimming the high degrees. A final peeling step enforces the minimum degree.
-/

namespace Erdos571
open SimpleGraph
open scoped Classical

namespace Regularize
open Finset

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree into a specified set of vertices. -/
private def degIn (t : Finset V) (x : V) : ℕ := (t.filter (G.Adj x)).card

/-- Ordered edges from `s` to `t`; the two sets need not be disjoint. -/
private noncomputable def mass (s t : Finset V) : ℝ := ∑ x ∈ s, (degIn G t x : ℝ)

private theorem degIn_mono {s t : Finset V} (h : s ⊆ t) (x : V) :
    degIn G s x ≤ degIn G t x := card_le_card (filter_subset_filter _ h)

private theorem mass_comm (s t : Finset V) : mass G s t = mass G t s := by
  have h (u : Finset V) (x : V) : (degIn G u x : ℝ) =
      ∑ y ∈ u, if G.Adj x y then (1 : ℝ) else 0 := (sum_boole ..).symm
  simp only [mass, h]
  rw [sum_comm]
  simp_rw [G.adj_comm]

private theorem mass_mono {s t s' t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' := calc
  _ ≤ mass G s t' := sum_le_sum fun x _ => Nat.cast_le.mpr (degIn_mono G ht x)
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)

/-- Removing `b` loses at most twice its degree sum (ordered edges). -/
private theorem delete_le {s b : Finset V} (hb : b ⊆ s) :
    mass G s s ≤ mass G (s \ b) (s \ b) + 2 * mass G b s := by
  have split (t : Finset V) : mass G (s \ b) t + mass G b t = mass G s t :=
    sum_sdiff hb
  have h := split (s \ b)
  rw [mass_comm G s (s \ b)] at h
  linarith only [h, split s, mass_mono G (Subset.rfl : b ⊆ b) (sdiff_subset : s \ b ⊆ s)]

/-- Pick exactly `k` vertices without decreasing a lower bound on their average weight. -/
private theorem sample (s : Finset V) (f : V → ℝ) (a : ℝ) (k : ℕ) (hk : k ≤ s.card)
    (hs : s.card * a ≤ ∑ x ∈ s, f x) :
    ∃ t ⊆ s, t.card = k ∧ k * a ≤ ∑ x ∈ t, f x := by
  by_cases heq : s.card = k
  · exact ⟨s, Subset.rfl, heq, heq ▸ hs⟩
  by_cases hall : ∀ x ∈ s, a ≤ f x
  · obtain ⟨t, ht, htk⟩ := exists_subset_card_eq hk
    refine ⟨t, ht, htk, ?_⟩
    simpa only [sum_const, nsmul_eq_mul, htk] using
      (sum_le_sum (s := t) fun x hx => hall x (ht hx))
  push Not at hall
  obtain ⟨x, hx, hsmall⟩ := hall
  have hc := card_erase_add_one hx
  have hc' : ((s.erase x).card : ℝ) + 1 = s.card := by exact_mod_cast hc
  have havg : (s.erase x).card * a ≤ ∑ y ∈ s.erase x, f y := by
    nlinarith only [hs, hsmall, s.sum_erase_add f hx, congrArg (· * a) hc']
  obtain ⟨t, ht, ht'⟩ := sample (s.erase x) f a k (by omega) havg
  exact ⟨t, ht.trans (erase_subset ..), ht'⟩
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hx

/-- Peel vertices of degree less than `a`. The strict surplus pays for both
orientations of every deleted edge and rules out an empty final set. -/
private theorem peel (s : Finset V) (a : ℝ) (hs : 2 * s.card * a < mass G s s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v ∈ t, a ≤ (degIn G t v : ℝ) := by
  by_cases h : ∀ v ∈ s, a ≤ (degIn G s v : ℝ)
  · refine ⟨s, Subset.rfl, ?_, h⟩
    by_contra! he
    simp [he, mass] at hs
  push Not at h
  obtain ⟨v, hv, hlow⟩ := h
  have hloss := delete_le G (singleton_subset_iff.mpr hv)
  rw [sdiff_singleton_eq_erase] at hloss
  have hsingle : mass G {v} s = degIn G s v := by simp [mass]
  have hc : ((s.erase v).card : ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hv
  obtain ⟨t, ht, hgood⟩ := peel (s.erase v) a (by
    nlinarith only [hs, hloss, hsingle, hlow, congrArg (· * a) hc])
  exact ⟨t, ht.trans (erase_subset ..), hgood⟩
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hv

/-- At a maximum of the normalized mass, a set of size at most `n / (2 * m)`
accounts for at most a quarter of the total degree sum. -/
private theorem tail_le (γ : ℝ) (hg : 0 < γ) (m : ℕ) (hm : 8 ≤ (m : ℝ)^γ)
    (s b : Finset V) (hs : s.Nonempty) (hb : b ⊆ s) (q : ℝ) (hq : 0 ≤ q)
    (hmax : ∀ u : Finset V, mass G u u ≤ q * u.card * (u.card : ℝ)^γ)
    (hsmall : 2 * (b.card : ℝ) * m ≤ s.card) :
    4 * mass G b s ≤ s.card * (q * (s.card : ℝ)^γ) := by
  let n : ℝ := s.card
  let k : ℝ := b.card
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hs)
  by_cases he : b = ∅
  · simp [he, mass]; positivity
  have hk : 0 < k := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  let w := mass G s b / n
  have hw : n * w = mass G s b := by dsimp only [w]; field_simp
  obtain ⟨t, _, htk, ht⟩ := sample s (fun x => (degIn G b x : ℝ)) w b.card
    (card_le_card hb) hw.le
  change k * w ≤ mass G t b at ht
  have hcard : ((t ∪ b).card : ℝ) ≤ 2 * k := by
    have h := card_union_le t b
    rw [htk, ← two_mul] at h
    dsimp only [k]
    exact_mod_cast h
  have hbound : mass G (t ∪ b) (t ∪ b) ≤ q * (2 * k) * (2 * k)^γ := calc
    _ ≤ _ := hmax _
    _ ≤ _ := by gcongr
  have hwbound : w ≤ 2 * q * (2 * k)^γ := by
    apply le_of_mul_le_mul_left _ hk
    calc
      k * w ≤ mass G t b := ht
      _ ≤ mass G (t ∪ b) (t ∪ b) := mass_mono G subset_union_left subset_union_right
      _ ≤ _ := hbound
      _ = k * (2 * q * (2 * k)^γ) := by ring
  have hpow : (2 * k)^γ * (m : ℝ)^γ ≤ n^γ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hsmall hg.le
  have h8 : (2 * k)^γ * 8 ≤ n^γ := (mul_le_mul_of_nonneg_left hm (by positivity)).trans hpow
  have hw4 : 4 * w ≤ q * n^γ := by linarith only [hwbound, mul_le_mul_of_nonneg_left h8 hq]
  rw [mass_comm G b s, ← hw]
  linarith only [mul_le_mul_of_nonneg_left hw4 hn.le]

/-- Trim the high degrees and then peel the low ones, keeping a threshold
measured on the original maximizing set `s`. -/
private theorem trim (γ : ℝ) (hg : 0 < γ) (m : ℕ) (hm : 8 ≤ (m : ℝ)^γ)
    (s : Finset V) (hs : s.Nonempty) (q : ℝ) (hq : 0 < q)
    (hmax : ∀ u : Finset V, mass G u u ≤ q * u.card * (u.card : ℝ)^γ)
    (heq : mass G s s = s.card * (q * (s.card : ℝ)^γ)) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ x ∈ t,
      q * (s.card : ℝ)^γ / 8 ≤ degIn G t x ∧
      (degIn G t x : ℝ) ≤ 2 * m * (q * (s.card : ℝ)^γ) := by
  let n : ℝ := s.card
  let D := q * n^γ
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hD : 0 < D := mul_pos hq (Real.rpow_pos_of_pos hn _)
  change mass G s s = n * D at heq
  let b := s.filter fun x => 2 * (m : ℝ) * D < degIn G s x
  have hb : b ⊆ s := filter_subset ..
  have hdeg : (b.card : ℝ) * (2 * m * D) ≤ mass G b s := calc
    _ = ∑ _x ∈ b, 2 * (m : ℝ) * D := by simp
    _ ≤ _ := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
  have hsmall : 2 * (b.card : ℝ) * m ≤ n := by
    apply le_of_mul_le_mul_right _ hD
    calc
      _ = (b.card : ℝ) * (2 * m * D) := by ring
      _ ≤ mass G b s := hdeg
      _ ≤ mass G s s := mass_mono G hb Subset.rfl
      _ = n * D := heq
  have htail : 4 * mass G b s ≤ n * D := tail_le G γ hg m hm s b hs hb q hq.le hmax hsmall
  have hsize : ((s \ b).card : ℝ) ≤ n := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hrest : 2 * ((s \ b).card : ℝ) * (D / 8) < mass G (s \ b) (s \ b) := by
    linarith only [delete_le G hb, heq, htail, mul_le_mul_of_nonneg_right hsize hD.le, mul_pos hn hD]
  obtain ⟨t, ht, htne, hmin⟩ := peel G (s \ b) (D / 8) hrest
  have hts : t ⊆ s := ht.trans sdiff_subset
  refine ⟨t, hts, htne, fun x hx => ⟨hmin x hx, ?_⟩⟩
  have hmem := mem_sdiff.mp (ht hx)
  have hcap : ¬2 * (m : ℝ) * D < degIn G s x := fun h => hmem.2 (mem_filter.mpr ⟨hmem.1, h⟩)
  exact (Nat.cast_le.mpr (degIn_mono G hts x)).trans (le_of_not_gt hcap)

variable [Fintype V]

private theorem mass_univ : mass G univ univ = 2 * G.edgeFinset.card := by
  have h (x : V) : degIn G univ x = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]; rfl
  simp only [mass, h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem degree_induced (t : Finset V) (x : (t : Set V)) :
    (G.induce (t : Set V)).degree x = degIn G t x := by
  have h := congrArg Finset.card (G.map_neighborFinset_induce (s := (t : Set V)) x)
  rw [Finset.card_map, G.neighborFinset_eq_filter] at h
  simp [filter_inter] at h
  unfold degIn
  convert! h using 1
  congr 1
  exact Subsingleton.elim _ _

/-- Relabel the induced graph, preserving both degree bounds. -/
private theorem on_fin (t : Finset V) (d D : ℕ)
    (hd : ∀ x ∈ t, d ≤ degIn G t x ∧ degIn G t x ≤ D) :
    ∃ H : SimpleGraph (Fin t.card), H ⊑ G ∧ BetweenDegrees H d D := by
  let J := G.induce (t : Set V)
  have hc : Fintype.card (t : Set V) = t.card := Fintype.card_coe _
  let H := J.overFin hc
  let e : H ≃g J := (J.overFinIso hc).symm
  refine ⟨H, ⟨(Copy.induce G _).comp e.toCopy⟩, ?_⟩
  intro i
  have he : H.degree i = degIn G t (e i) :=
    (e.degree_eq i).symm.trans (degree_induced G t (e i))
  rw [he]
  exact hd _ (e i).property

/-- Maximize normalized ordered edge count over all vertex subsets, with
Lean's division by zero giving the empty set ratio zero. -/
private theorem maximizer (γ : ℝ) (hg : 0 < γ) (C : ℝ) (hC : 0 < C)
    (h : C * (Fintype.card V : ℝ)^(1+γ) < G.edgeFinset.card) :
    ∃ (s : Finset V) (q : ℝ), s.Nonempty ∧ C < q ∧
      (∀ u : Finset V, mass G u u ≤ q * u.card * (u.card : ℝ)^γ) ∧
      mass G s s = s.card * (q * (s.card : ℝ)^γ) := by
  let denom (u : Finset V) : ℝ := u.card * (u.card : ℝ)^γ
  let ratio (u : Finset V) := mass G u u / denom u
  have hpos (u : Finset V) (hu : u.Nonempty) : 0 < denom u := by
    have hcard : 0 < (u.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hu)
    exact mul_pos hcard (Real.rpow_pos_of_pos hcard _)
  have h0 : C * denom univ < mass G univ univ := by
    simp only [denom, card_univ, mass_univ]
    rw [Real.rpow_one_add' (Nat.cast_nonneg _) (by linarith : 1+γ ≠ 0)] at h
    linarith only [h, Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
  have hne : (univ : Finset V).Nonempty := by
    by_contra! he
    rw [he] at h0
    simp [mass, denom] at h0
  obtain ⟨s, _, hs⟩ := (univ : Finset (Finset V)).exists_max_image ratio univ_nonempty
  have hCq : C < ratio s := ((lt_div_iff₀ (hpos _ hne)).mpr h0).trans_le (hs univ (mem_univ _))
  have hsn : s.Nonempty := by
    by_contra! he
    have := hC.trans hCq
    simp [he, ratio, denom, mass] at this
  refine ⟨s, ratio s, hsn, hCq, ?_, ?_⟩
  · intro u
    by_cases hu : u.Nonempty
    · have hmax := (div_le_iff₀ (hpos u hu)).mp (hs u (mem_univ _))
      simpa only [denom, mul_assoc] using hmax
    · simp [not_nonempty_iff_eq_empty.mp hu, mass]
  · calc
      _ = ratio s * denom s := (div_mul_cancel₀ _ (hpos s hsn).ne').symm
      _ = _ := by dsimp only [denom]; ring

end Regularize

open Regularize Finset in
/-- An arbitrarily large normalized edge density yields an almost-regular subgraph
with arbitrarily large normalized minimum degree. -/
theorem regularize (γ : ℝ) (hg : 0 < γ) (hg' : γ < 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ A : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      C * (Fintype.card V : ℝ)^(1+γ) < G.edgeFinset.card →
        ∃ (n d : ℕ) (H : SimpleGraph (Fin n)),
          0 < n ∧ 0 < d ∧ H ⊑ G ∧ BetweenDegrees H d (K*d) ∧ A * (n:ℝ)^γ ≤ d := by
  let m := ⌈(8 : ℝ)^γ⁻¹⌉₊
  have hlarge : 8 ≤ (8 : ℝ)^γ⁻¹ :=
    Real.self_le_rpow_of_one_le (by norm_num) ((one_le_inv₀ hg).mpr hg'.le)
  have hm : 0 < m := Nat.one_le_ceil_iff.mpr ((by norm_num : (0 : ℝ) < 8).trans_le hlarge)
  have h8 : 8 ≤ (m : ℝ)^γ := calc
    (8 : ℝ) = ((8 : ℝ)^γ⁻¹)^γ := (Real.rpow_inv_rpow (by norm_num) hg.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hg.le
  refine ⟨16 * m, Nat.mul_pos (by decide) hm, ?_⟩
  intro A
  let C := 8 * (|A| + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro V _ G _ h
  obtain ⟨s, q, hs, hq, hmax, heq⟩ := maximizer G γ hg C hC h
  have hq0 := hC.trans hq
  obtain ⟨t, ht, htne, hdeg⟩ := trim G γ hg m h8 s hs q hq0 hmax heq
  let a := q * (s.card : ℝ)^γ / 8
  have ha : 0 < a := by
    have hs' : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
    dsimp only [a]; positivity
  let d := ⌈a⌉₊
  have had : a ≤ (d : ℝ) := Nat.le_ceil _
  have hd (v : V) (hv : v ∈ t) : d ≤ degIn G t v ∧ degIn G t v ≤ 16 * m * d := by
    refine ⟨Nat.ceil_le.mpr (hdeg v hv).1, ?_⟩
    have hb : (degIn G t v : ℝ) ≤ (16 * (m : ℝ)) * d := calc
      _ ≤ 2 * (m : ℝ) * (q * (s.card : ℝ)^γ) := (hdeg v hv).2
      _ = (16 * (m : ℝ)) * a := by dsimp only [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left had (by positivity)
    exact_mod_cast hb
  obtain ⟨H, hHG, hbetween⟩ := on_fin G t d (16 * m * d) hd
  refine ⟨t.card, d, H, card_pos.mpr htne, Nat.one_le_ceil_iff.mpr ha, hHG, hbetween, ?_⟩
  have hA : A ≤ q / 8 := by dsimp only [C] at hq; linarith only [hq, le_abs_self A]
  calc
    _ ≤ (q / 8) * (t.card : ℝ)^γ := mul_le_mul_of_nonneg_right hA (by positivity)
    _ ≤ (q / 8) * (s.card : ℝ)^γ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (card_le_card ht)) hg.le) (by positivity)
    _ = a := by dsimp only [a]; ring
    _ ≤ _ := had

end Erdos571
