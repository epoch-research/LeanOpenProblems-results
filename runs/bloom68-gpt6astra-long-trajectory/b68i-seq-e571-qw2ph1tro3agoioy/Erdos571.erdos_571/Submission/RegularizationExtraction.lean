import Submission.RegularizationBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Complete finite almost-regularization

We maximize the degree sum divided by a power of the order. A weighted
fixed-cardinality selection controls edges at high-degree vertices. Deleting
those vertices and pruning low degrees gives an almost-regular induced subgraph.

This is an exact finite-optimization variant of the Erdős–Simonovits /
Jiang–Seiver argument. See Conlon–Janzer–Lee, arXiv:1903.10631, §2, proof of
Lemma 2.2 (corpus TeX lines 244–266). No source theorem is assumed.
-/

open Finset SimpleGraph

namespace Erdos571.Regularization

variable {V : Type*}

/-- Maximal normalized density controls the degree sum of any small set. -/
lemma degree_sum_le_of_density_bound (G : SimpleGraph V) (s b : Finset V)
    {a ρ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hρ : 0 ≤ ρ) (hbs : b ⊆ s)
    (hmax : ∀ t ⊆ s, (mass G t : ℝ) ≤ ρ * (t.card : ℝ) ^ (1 + a)) :
    (∑ v ∈ b, (degreeIn G s v : ℝ)) ≤
      4 * ρ * (s.card : ℝ) * (b.card : ℝ) ^ a := by
  classical
  rcases b.eq_empty_or_nonempty with rfl | hb
  · simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow ha.ne', mul_zero, le_refl]
  have hbpos : (0 : ℝ) < b.card := by exact_mod_cast hb.card_pos
  obtain ⟨t, hts, htcard, havg⟩ := exists_subset_card_mul_sum_ge s
    (fun v ↦ (degreeIn G b v : ℝ)) (Finset.card_le_card hbs)
  have hcomm : (∑ v ∈ s, (degreeIn G b v : ℝ)) =
      ∑ v ∈ b, (degreeIn G s v : ℝ) := by exact_mod_cast sum_degreeIn_comm G s b
  rw [hcomm] at havg
  have hcross : (∑ v ∈ t, (degreeIn G b v : ℝ)) ≤ (mass G (b ∪ t) : ℝ) := by
    exact_mod_cast sum_degreeIn_le_mass_union G b t
  have hcard : ((b ∪ t).card : ℝ) ≤ 2 * b.card := by
    have h := Finset.card_union_le b t
    rw [htcard] at h
    exact_mod_cast (by omega : (b ∪ t).card ≤ 2 * b.card)
  have hpow : ((2 : ℝ) * b.card) ^ (1 + a) ≤
      4 * (b.card : ℝ) * (b.card : ℝ) ^ a := by
    have htwo : (2 : ℝ) ^ a ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha1
    calc
      _ = (2 * (b.card : ℝ)) * ((2 : ℝ) ^ a * (b.card : ℝ) ^ a) := by
        rw [Real.rpow_add (by positivity), Real.rpow_one,
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      _ ≤ (2 * (b.card : ℝ)) * (2 * (b.card : ℝ) ^ a) := by gcongr
      _ = _ := by ring
  have hmass : (mass G (b ∪ t) : ℝ) ≤
      ρ * (4 * (b.card : ℝ) * (b.card : ℝ) ^ a) := by
    calc
      _ ≤ ρ * ((b ∪ t).card : ℝ) ^ (1 + a) := hmax _ (Finset.union_subset hbs hts)
      _ ≤ ρ * ((2 : ℝ) * b.card) ^ (1 + a) := by
        apply mul_le_mul_of_nonneg_left _ hρ
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hρ
  apply (mul_le_mul_iff_left₀ hbpos).mp
  calc
    (∑ v ∈ b, (degreeIn G s v : ℝ)) * b.card =
        (b.card : ℝ) * (∑ v ∈ b, (degreeIn G s v : ℝ)) := mul_comm _ _
    _ ≤ (s.card : ℝ) * (∑ v ∈ t, (degreeIn G b v : ℝ)) := havg
    _ ≤ (s.card : ℝ) * (mass G (b ∪ t) : ℝ) :=
      mul_le_mul_of_nonneg_left hcross (Nat.cast_nonneg _)
    _ ≤ (s.card : ℝ) * (ρ * (4 * (b.card : ℝ) * (b.card : ℝ) ^ a)) :=
      mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)
    _ = (4 * ρ * (s.card : ℝ) * (b.card : ℝ) ^ a) * b.card := by ring

/-- A sufficiently small set meets at most a quarter of the total degree sum. -/
lemma degree_sum_le_quarter (G : SimpleGraph V) (s b : Finset V)
    {a ρ η : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hρ : 0 ≤ ρ)
    (hη : 0 ≤ η) (hηpow : η ^ a ≤ 1 / 16) (hs : s.Nonempty) (hbs : b ⊆ s)
    (hbcard : (b.card : ℝ) ≤ η * s.card)
    (hdensity : (mass G s : ℝ) = ρ * (s.card : ℝ) ^ (1 + a))
    (hmax : ∀ t ⊆ s, (mass G t : ℝ) ≤ ρ * (t.card : ℝ) ^ (1 + a)) :
    (∑ v ∈ b, (degreeIn G s v : ℝ)) ≤ (mass G s : ℝ) / 4 := by
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  calc
    _ ≤ 4 * ρ * (s.card : ℝ) * (b.card : ℝ) ^ a :=
      degree_sum_le_of_density_bound G s b ha ha1 hρ hbs hmax
    _ ≤ 4 * ρ * (s.card : ℝ) * (η * (s.card : ℝ)) ^ a := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hbcard ha.le
    _ = 4 * ρ * (s.card : ℝ) * (η ^ a * (s.card : ℝ) ^ a) := by
      rw [Real.mul_rpow hη (Nat.cast_nonneg _)]
    _ ≤ 4 * ρ * (s.card : ℝ) * ((1 / 16) * (s.card : ℝ) ^ a) := by gcongr
    _ = (mass G s : ℝ) / 4 := by
      rw [hdensity, Real.rpow_add hspos, Real.rpow_one]
      ring

/-- Density maximality yields a balanced induced subgraph. All inequalities are
finite, with no lower threshold on the original order and no rounding. -/
theorem exists_balanced_of_density_maximal (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V)
    {a ρ η : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hρ : 0 ≤ ρ)
    (hη : 0 < η) (hηpow : η ^ a ≤ 1 / 16) (hs : s.Nonempty)
    (hmass : 0 < mass G s)
    (hdensity : (mass G s : ℝ) = ρ * (s.card : ℝ) ^ (1 + a))
    (hmax : ∀ t ⊆ s, (mass G t : ℝ) ≤ ρ * (t.card : ℝ) ^ (1 + a)) :
    ∃ t ⊆ s, t.Nonempty ∧
      (G.induce (t : Set V)).IsBalanced (8 / η) ∧
      (mass G s : ℝ) / 4 ≤ mass G t ∧
      (mass G s : ℝ) / (8 * s.card) ≤ (G.induce (t : Set V)).minDegree := by
  classical
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hmasspos : (0 : ℝ) < mass G s := by exact_mod_cast hmass
  let D : ℝ := (mass G s : ℝ) / (η * s.card)
  let b := s.filter (fun v ↦ D < (degreeIn G s v : ℝ))
  have hbs : b ⊆ s := Finset.filter_subset _ _
  have hD : 0 < D := div_pos hmasspos (mul_pos hη hspos)
  have hsum : (∑ v ∈ b, (degreeIn G s v : ℝ)) ≤ mass G s := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v ↦ (degreeIn G s v : ℝ))
      hbs (by intros; positivity)
    simpa only [mass, Nat.cast_sum] using h
  have hbD : (b.card : ℝ) * D ≤ mass G s := by
    calc
      _ = ∑ _v ∈ b, D := by simp
      _ ≤ ∑ v ∈ b, (degreeIn G s v : ℝ) := Finset.sum_le_sum fun v hv ↦
        (Finset.mem_filter.mp hv).2.le
      _ ≤ _ := hsum
  have hbcard : (b.card : ℝ) ≤ η * s.card := by
    apply (mul_le_mul_iff_left₀ hD).mp
    calc
      (b.card : ℝ) * D ≤ mass G s := hbD
      _ = (η * (s.card : ℝ)) * D := by dsimp [D]; field_simp
  have hbsmall := degree_sum_le_quarter G s b ha ha1 hρ hη.le hηpow hs hbs
    hbcard hdensity hmax
  have hremain : (mass G s : ℝ) / 2 ≤ mass G (s \ b) := by
    have h : (mass G s : ℝ) ≤ mass G (s \ b) +
        2 * ∑ v ∈ b, (degreeIn G s v : ℝ) := by exact_mod_cast mass_le_sdiff_add G hbs
    linarith
  let d : ℝ := (mass G s : ℝ) / (8 * s.card)
  have hd : 0 < d := div_pos hmasspos (by positivity)
  obtain ⟨t, ht, hretain, hdeg⟩ := exists_pruned_subset G (s \ b) hd.le
  have hts : t ⊆ s := Finset.Subset.trans ht Finset.sdiff_subset
  have htretain : (mass G s : ℝ) / 4 ≤ mass G t := by
    have hcard : ((s \ b).card : ℝ) ≤ s.card := by
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : s \ b ⊆ s)
    have hmul : 2 * d * ((s \ b).card : ℝ) ≤ 2 * d * s.card := by gcongr
    have hdn : 2 * d * (s.card : ℝ) = (mass G s : ℝ) / 4 := by
      dsimp [d]
      field_simp
      ring
    linarith
  have htne : t.Nonempty := by
    by_contra h
    have hz := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hz, mass_empty, Nat.cast_zero] at htretain
    linarith
  have : Nonempty (t : Set V) := htne.to_set.to_subtype
  have hmin : d ≤ (G.induce (t : Set V)).minDegree := by
    obtain ⟨v, hv⟩ := (G.induce (t : Set V)).exists_minimal_degree_vertex
    rw [hv, ← degreeIn_eq_degree_induce]
    exact hdeg v v.prop
  have hmaxdeg : ((G.induce (t : Set V)).maxDegree : ℝ) ≤ D := by
    obtain ⟨v, hv⟩ := (G.induce (t : Set V)).exists_maximal_degree_vertex
    rw [hv, ← degreeIn_eq_degree_induce]
    have hvb := (Finset.mem_sdiff.mp (ht v.prop)).2
    have hlow : (degreeIn G s v : ℝ) ≤ D := by
      exact le_of_not_gt (fun h ↦ hvb (Finset.mem_filter.mpr ⟨hts v.prop, h⟩))
    exact (Nat.cast_le.mpr (degreeIn_mono G hts v)).trans hlow
  refine ⟨t, hts, htne, ?_, htretain, hmin⟩
  change ((G.induce (t : Set V)).maxDegree : ℝ) ≤
    (8 / η) * (G.induce (t : Set V)).minDegree
  calc
    _ ≤ D := hmaxdeg
    _ = (8 / η) * d := by dsimp [D, d]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)

/-- A positive lower bound on normalized density has a positive finite
maximizer. The empty set is harmless: its normalized density is zero. -/
lemma exists_density_maximal [Fintype V] (G : SimpleGraph V) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hn : 0 < Fintype.card V)
    (hbound : r * (Fintype.card V : ℝ) ^ (1 + a) ≤ mass G Finset.univ) :
    ∃ s : Finset V, s.Nonempty ∧ ∃ ρ : ℝ, r ≤ ρ ∧ 0 < mass G s ∧
      (mass G s : ℝ) = ρ * (s.card : ℝ) ^ (1 + a) ∧
      ∀ t ⊆ s, (mass G t : ℝ) ≤ ρ * (t.card : ℝ) ^ (1 + a) := by
  classical
  let f : Finset V → ℝ := fun s ↦ (mass G s : ℝ) / (s.card : ℝ) ^ (1 + a)
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V)) f
    ⟨Finset.univ, Finset.mem_univ _⟩
  have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hstart : r ≤ f Finset.univ := by
    dsimp [f]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hnpos _)).mpr hbound
  have hrs : r ≤ f s := hstart.trans (hmax _ (Finset.mem_univ _))
  have hs : s.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [he, f, mass_empty, Nat.cast_zero, zero_div] at hrs
    linarith
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have heq : (mass G s : ℝ) = f s * (s.card : ℝ) ^ (1 + a) := by
    dsimp [f]
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hspos _).ne']
  have hmasspos : (0 : ℝ) < mass G s := by
    rw [heq]
    exact mul_pos (hr.trans_le hrs) (Real.rpow_pos_of_pos hspos _)
  refine ⟨s, hs, f s, hrs, by exact_mod_cast hmasspos, heq, ?_⟩
  intro t _
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp only [mass_empty, Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow (by linarith : 1 + a ≠ 0), mul_zero, le_refl]
  · have htpos : (0 : ℝ) < t.card := by exact_mod_cast ht.card_pos
    exact (div_le_iff₀ (Real.rpow_pos_of_pos htpos _)).mp (hmax t (Finset.mem_univ _))

/-- The small-set proportion used by regularization. -/
noncomputable def regularizationProportion (β : ℝ) : ℝ :=
  (1 / 16 : ℝ) ^ (β / 2)⁻¹

/-- A fixed almost-regularity constant. For positive `β` this is
`8 * 16^(2/β)`; no attempt is made to optimize it. -/
noncomputable def regularizationConstant (β : ℝ) : ℝ :=
  8 / regularizationProportion β

lemma regularizationProportion_pos (β : ℝ) : 0 < regularizationProportion β :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma regularizationProportion_le_one {β : ℝ} (hβ : 0 < β) :
    regularizationProportion β ≤ 1 := by
  apply Real.rpow_le_one (by norm_num) (by norm_num)
  positivity

lemma regularizationProportion_rpow {β : ℝ} (hβ : 0 < β) :
    regularizationProportion β ^ (β / 2) = 1 / 16 := by
  exact Real.rpow_inv_rpow (by norm_num) (by positivity)

/-- Closed form of the fixed balance constant. -/
lemma regularizationConstant_eq (β : ℝ) :
    regularizationConstant β = 8 * (16 : ℝ) ^ (2 / β) := by
  rw [regularizationConstant, regularizationProportion, one_div,
    Real.inv_rpow (by norm_num), div_eq_mul_inv, inv_inv, inv_div]

lemma regularizationConstant_ge_one {β : ℝ} (hβ : 0 < β) :
    1 ≤ regularizationConstant β := by
  rw [regularizationConstant, le_div_iff₀ (regularizationProportion_pos β)]
  have h := regularizationProportion_le_one hβ
  linarith

/-- **Almost-regularization with explicit order growth.**

A finite graph with `C N^(1+β)` edges has an induced `K(β)`-almost-regular
subgraph on `m` vertices with minimum degree at least `(C/4)m^β`, at least
`(C/8)m^(1+β)` edges, and `m > (C/4)N^(β/2)`.

The vertex labels are arbitrary. The assumptions `C > 0` and `N > 0` exclude
only vacuous empty-host cases. In particular, no eventual-in-`N` hypothesis is
needed for this version, and the output order tends to infinity for fixed `C`.
-/
theorem exists_almost_regular_induced [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {β C : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hC : 0 < C)
    (hn : 0 < Fintype.card V)
    (hedges : C * (Fintype.card V : ℝ) ^ (1 + β) ≤ (G.edgeFinset.card : ℝ)) :
    ∃ t : Finset V, t.Nonempty ∧
      (G.induce (t : Set V)).IsBalanced (regularizationConstant β) ∧
      C / 4 * (t.card : ℝ) ^ β ≤ (G.induce (t : Set V)).minDegree ∧
      C / 4 * (Fintype.card V : ℝ) ^ (β / 2) < (t.card : ℝ) ∧
      C / 8 * (t.card : ℝ) ^ (1 + β) ≤
        ((G.induce (t : Set V)).edgeFinset.card : ℝ) := by
  classical
  let a : ℝ := β / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hβeq : β = a + a := by dsimp [a]; ring
  have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hbound : (2 * C * (Fintype.card V : ℝ) ^ a) *
      (Fintype.card V : ℝ) ^ (1 + a) ≤ mass G Finset.univ := by
    rw [mass_univ, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 2 * (C * (Fintype.card V : ℝ) ^ (1 + β)) := by
        have hp : (Fintype.card V : ℝ) ^ a * (Fintype.card V : ℝ) ^ (1 + a) =
            (Fintype.card V : ℝ) ^ (1 + β) := by
          rw [← Real.rpow_add hnpos]
          congr 1
          dsimp [a]
          ring
        calc
          _ = 2 * (C * ((Fintype.card V : ℝ) ^ a *
              (Fintype.card V : ℝ) ^ (1 + a))) := by ring
          _ = _ := by rw [hp]
      _ ≤ _ := by linarith
  obtain ⟨s, hs, ρ, hr, hmasspos, hdensity, hmax⟩ := exists_density_maximal G ha
    (by positivity : 0 < 2 * C * (Fintype.card V : ℝ) ^ a) hn hbound
  have hρ : 0 ≤ ρ := (by positivity : 0 < 2 * C * (Fintype.card V : ℝ) ^ a).le.trans hr
  obtain ⟨t, hts, ht, hbal, _, hmin⟩ := exists_balanced_of_density_maximal G s ha ha1 hρ
    (regularizationProportion_pos β) (le_of_eq (regularizationProportion_rpow hβ))
    hs hmasspos hdensity hmax
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsone : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hsn : (s.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ s
  have htscard : (t.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card hts
  have hdeq : (mass G s : ℝ) / (8 * s.card) = (ρ / 8) * (s.card : ℝ) ^ a := by
    rw [hdensity, Real.rpow_add hspos, Real.rpow_one]
    apply (div_eq_iff (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hspos.ne')).mpr
    ring
  have hcoef : C / 4 * (Fintype.card V : ℝ) ^ a ≤ ρ / 8 := by linarith
  have hsmall : C / 4 * (s.card : ℝ) ^ a ≤ ρ / 8 := by
    calc
      _ ≤ C / 4 * (Fintype.card V : ℝ) ^ a := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hsn ha.le
      _ ≤ _ := hcoef
  have hmindeg : C / 4 * (t.card : ℝ) ^ β ≤
      (G.induce (t : Set V)).minDegree := by
    calc
      _ ≤ C / 4 * (s.card : ℝ) ^ β := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) htscard hβ.le
      _ = (C / 4 * (s.card : ℝ) ^ a) * (s.card : ℝ) ^ a := by
        rw [hβeq, Real.rpow_add hspos]
        ring
      _ ≤ (ρ / 8) * (s.card : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (mass G s : ℝ) / (8 * s.card) := hdeq.symm
      _ ≤ _ := hmin
  have horder : C / 4 * (Fintype.card V : ℝ) ^ a < (t.card : ℝ) := by
    have : Nonempty (t : Set V) := ht.to_set.to_subtype
    have hp : (1 : ℝ) ≤ (s.card : ℝ) ^ a := Real.one_le_rpow hsone ha.le
    calc
      _ ≤ (ρ / 8) * (s.card : ℝ) ^ a := by
        calc
          _ ≤ ρ / 8 := hcoef
          _ ≤ (ρ / 8) * (s.card : ℝ) ^ a := le_mul_of_one_le_right (by positivity) hp
      _ = (mass G s : ℝ) / (8 * s.card) := hdeq.symm
      _ ≤ (G.induce (t : Set V)).minDegree := hmin
      _ < t.card := by exact_mod_cast (by simpa using
        (G.induce (t : Set V)).minDegree_lt_card)
  refine ⟨t, ht, hbal, hmindeg, horder, ?_⟩
  have havg := card_mul_minDegree_le_twice_edges (G.induce (t : Set V))
  have hcardt : Fintype.card (t : Set V) = t.card :=
    Fintype.card_ofFinset t (fun _ ↦ Iff.rfl)
  rw [hcardt] at havg
  have htpos : (0 : ℝ) < t.card := by exact_mod_cast ht.card_pos
  have hmul := mul_le_mul_of_nonneg_left hmindeg (Nat.cast_nonneg t.card)
  have hp : C / 8 * (t.card : ℝ) ^ (1 + β) =
      (t.card : ℝ) * (C / 4 * (t.card : ℝ) ^ β) / 2 := by
    rw [Real.rpow_add htpos, Real.rpow_one]
    ring
  rw [hp]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  simpa only [mul_comm] using hmul.trans havg

end Erdos571.Regularization
