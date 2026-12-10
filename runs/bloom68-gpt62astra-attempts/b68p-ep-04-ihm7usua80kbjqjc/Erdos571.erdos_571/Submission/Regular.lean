import Submission.Core

/-! # Almost regularization at a power density

This is the degree-bound form of Erdős–Simonovits / Jiang–Seiver regularization
(compare Conlon–Janzer–Lee, *More on the extremal number of subdivisions*, §2).
No lower bound on the order of the subgraph in terms of the host order is needed.

Work with oriented edge counts. In a set maximizing the normalized count, the edges
incident to a small exceptional set are controlled by testing its union with each
part of an equipartition. Once the high degrees have been removed, maximizing an
edge surplus gives the minimum-degree bound.
-/

open Finset SimpleGraph

namespace E571
namespace Regularization

variable {V : Type} (G : SimpleGraph V)

open scoped Classical in
/-- Degree into a set (whether or not the vertex itself belongs to the set). -/
private noncomputable def degIn (s : Finset V) (v : V) : ℕ := (s.filter (G.Adj v)).card

/-- The oriented edge count from `s` to `t`, viewed as a real number. -/
private noncomputable def mass (s t : Finset V) : ℝ := ∑ x ∈ s, (degIn G t x : ℝ)

private lemma mass_empty (t : Finset V) : mass G ∅ t = 0 := by simp [mass]

private lemma degIn_mono {s t : Finset V} (hst : s ⊆ t) (x : V) :
    degIn G s x ≤ degIn G t x := by
  classical
  exact card_le_card (filter_subset_filter _ hst)

private lemma mass_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' := by
  calc mass G s t ≤ mass G s t' := sum_le_sum fun x _ ↦ by exact_mod_cast degIn_mono G ht x
       _ ≤ mass G s' t' := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Nat.cast_nonneg _)

private lemma mass_comm (s t : Finset V) : mass G s t = mass G t s := by
  classical
  have h (a : Finset V) (x : V) : (degIn G a x : ℝ) =
      ∑ y ∈ a, if G.Adj x y then (1 : ℝ) else 0 := by
    rw [← sum_filter]; simp [degIn]
  simp only [mass, h]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [G.adj_comm x y]

private lemma mass_le_prod (s t : Finset V) : mass G s t ≤ (s.card : ℝ) * t.card := by
  classical
  calc mass G s t ≤ ∑ _ ∈ s, (t.card : ℝ) :=
        sum_le_sum fun x _ ↦ by exact_mod_cast card_filter_le t (G.Adj x)
       _ = _ := by simp

open scoped Classical in
private lemma mass_univ [Fintype V] : mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  have h (v : V) : degIn G univ v = G.degree v := by
    rw [degIn, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  simp only [mass, h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

open scoped Classical in
private lemma mass_sdiff {s b : Finset V} (hb : b ⊆ s) (t : Finset V) :
    mass G (s \ b) t + mass G b t = mass G s t := sum_sdiff hb

open scoped Classical in
/-- Removing a set costs at most twice its outgoing edge count. -/
private lemma mass_loss {s b : Finset V} (hb : b ⊆ s) :
    mass G s s ≤ mass G (s \ b) (s \ b) + 2 * mass G b s := by
  have h := mass_sdiff G hb s
  rw [mass_comm G (s \ b) s] at h
  have h' := mass_sdiff G hb (s \ b)
  have h'' : mass G b (s \ b) ≤ mass G b s := mass_mono G Subset.rfl sdiff_subset
  linarith

open scoped Classical in
private lemma mass_parts {s : Finset V} (P : Finpartition s) (t : Finset V) :
    mass G s t = ∑ b ∈ P.parts, mass G b t := by
  unfold mass
  simpa only [P.biUnion_parts, id_eq] using
    (sum_biUnion (f := fun x ↦ (degIn G t x : ℝ)) P.supIndep.pairwiseDisjoint)

open scoped Classical in
/-- Take a maximizer of the power-normalized density, including the empty set with
normalized density zero. All later tests of the density take place in the original graph. -/
private lemma exists_maximizer [Fintype V] {β A : ℝ} (hβ : 0 < β) (hA : 0 < A)
    (hG : A * (Fintype.card V : ℝ) ^ (1 + β) < G.edgeFinset.card) :
    ∃ (s : Finset V) (D : ℝ), s.Nonempty ∧ A < D ∧
      mass G s s = D * (s.card : ℝ) ^ (1 + β) ∧
      ∀ t : Finset V, mass G t t ≤ D * (t.card : ℝ) ^ (1 + β) := by
  let ρ (t : Finset V) := mass G t t / (t.card : ℝ) ^ (1 + β)
  obtain ⟨s, _, hs⟩ := univ.exists_max_image ρ univ_nonempty
  have hu : A * ((univ : Finset V).card : ℝ) ^ (1 + β) < mass G univ univ := by
    rw [mass_univ, card_univ]
    linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
  have hu' : (univ : Finset V).Nonempty := by
    by_contra! he
    rw [he, mass_empty] at hu
    have hn : (0 : ℝ) ≤ A * ((∅ : Finset V).card : ℝ) ^ (1 + β) := by positivity
    linarith
  have hAu : A < ρ (univ : Finset V) :=
    (lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hu'.card_pos) _)).2 hu
  have hD := hAu.trans_le (hs univ (mem_univ _))
  have hsne : s.Nonempty := by
    by_contra! he
    simp [he, ρ, mass_empty] at hD
    linarith
  refine ⟨s, ρ s, hsne, hD, ?_, ?_⟩
  · exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hsne.card_pos) _).ne').symm
  · intro t
    rcases t.eq_empty_or_nonempty with rfl | ht
    · rw [mass_empty, card_empty, Nat.cast_zero, Real.zero_rpow (by linarith : 1 + β ≠ 0), mul_zero]
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht.card_pos) _)).1
        (hs t (mem_univ _))

/-- The gain in the power of the scale pays for summing over all `p` pieces. -/
private lemma scale_estimate {β n p D : ℝ} (hβ : β < 1) (hn : 0 ≤ n) (hp : 0 < p)
    (hD : 0 ≤ D) (hpβ : 36 ≤ p ^ β) :
    p * (D * (3 * (n / p)) ^ (1 + β)) ≤ D * n ^ (1 + β) / 4 := by
  have h3 : (3 : ℝ) ^ (1 + β) ≤ 9 := calc
    (3 : ℝ) ^ (1 + β) ≤ (3 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 9 := by norm_num
  have hpβ' := Real.rpow_pos_of_pos hp β
  have hfrac : (3 : ℝ) ^ (1 + β) / p ^ β ≤ 1 / 4 :=
    (div_le_iff₀ hpβ').2 (by linarith)
  calc p * (D * (3 * (n / p)) ^ (1 + β)) =
        (D * n ^ (1 + β)) * (3 ^ (1 + β) / p ^ β) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (div_nonneg hn hp.le),
            Real.div_rpow hn hp.le, Real.rpow_add hp, Real.rpow_one]
          field_simp
        _ ≤ (D * n ^ (1 + β)) * (1 / 4) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = _ := by ring

/-- A set of at most `|s| / p` vertices carries at most a quarter of the oriented
edges of a power-density maximizer `s`. Test against all the parts, allowing a
rounding error of one vertex in each part. -/
private lemma small_mass {β D : ℝ} {s b : Finset V} {p : ℕ}
    (hβ : 0 < β) (hβ' : β < 1) (hD : 0 ≤ D) (hp : 0 < p) (hpβ : 36 ≤ (p : ℝ) ^ β)
    (hpn : p ≤ s.card) (hb : (b.card : ℝ) ≤ s.card / (p : ℝ))
    (hmax : ∀ t : Finset V, mass G t t ≤ D * (t.card : ℝ) ^ (1 + β)) :
    mass G b s ≤ D * (s.card : ℝ) ^ (1 + β) / 4 := by
  classical
  obtain ⟨P, hP, hparts⟩ := Finpartition.exists_equipartition_card_eq s hp.ne' hpn
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hav : 1 ≤ (s.card : ℝ) / p := (one_le_div hpr).2 (by exact_mod_cast hpn)
  have hpiece (t : Finset V) (ht : t ∈ P.parts) :
      mass G t b ≤ D * (3 * ((s.card : ℝ) / p)) ^ (1 + β) := by
    have htc := hP.card_part_le_average_add_one ht
    rw [hparts] at htc
    have htc' : (t.card : ℝ) ≤ ((s.card / p : ℕ) : ℝ) + 1 := by exact_mod_cast htc
    have hdiv : ((s.card / p : ℕ) : ℝ) ≤ (s.card : ℝ) / p := Nat.cast_div_le
    have hcard : ((t ∪ b).card : ℝ) ≤ (t.card : ℝ) + b.card := by
      exact_mod_cast card_union_le t b
    have hsize : ((t ∪ b).card : ℝ) ≤ 3 * ((s.card : ℝ) / p) := by linarith
    calc mass G t b ≤ mass G (t ∪ b) (t ∪ b) := mass_mono G subset_union_left subset_union_right
         _ ≤ _ := hmax _
         _ ≤ _ := mul_le_mul_of_nonneg_left
           (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize (by linarith)) hD
  calc mass G b s = mass G s b := mass_comm G _ _
       _ = ∑ t ∈ P.parts, mass G t b := mass_parts G P b
       _ ≤ ∑ _ ∈ P.parts, D * (3 * ((s.card : ℝ) / p)) ^ (1 + β) := sum_le_sum hpiece
       _ = (p : ℝ) * (D * (3 * ((s.card : ℝ) / p)) ^ (1 + β)) := by simp [hparts]
       _ ≤ _ := scale_estimate hβ' (Nat.cast_nonneg _) hpr hD hpβ

/-- Remove the vertices of degree more than `p` times the mean. At least half the
oriented edges survive. -/
private lemma remove_high {β D : ℝ} {s : Finset V} {p : ℕ}
    (hβ : 0 < β) (hβ' : β < 1) (hD : 0 < D) (hp : 0 < p) (hpβ : 36 ≤ (p : ℝ) ^ β)
    (hpn : p ≤ s.card) (hs : mass G s s = D * (s.card : ℝ) ^ (1 + β))
    (hmax : ∀ t : Finset V, mass G t t ≤ D * (t.card : ℝ) ^ (1 + β)) :
    ∃ l ⊆ s, mass G s s / 2 ≤ mass G l l ∧
      ∀ v ∈ l, (degIn G s v : ℝ) ≤ (p : ℝ) * (D * (s.card : ℝ) ^ β) := by
  classical
  let a := D * (s.card : ℝ) ^ β
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hp.trans_le hpn
  have ha : 0 < a := mul_pos hD (Real.rpow_pos_of_pos hn β)
  have hmean : mass G s s = (s.card : ℝ) * a := by
    rw [hs, Real.rpow_add hn, Real.rpow_one]; dsimp [a]; ring
  let b := s.filter fun x ↦ (p : ℝ) * a < degIn G s x
  have hbs : b ⊆ s := filter_subset _ _
  have hsum : (b.card : ℝ) * ((p : ℝ) * a) ≤ mass G b s := calc
    _ = ∑ _ ∈ b, (p : ℝ) * a := by simp
    _ ≤ _ := sum_le_sum fun x hx ↦ (mem_filter.1 hx).2.le
  have hbcard : (b.card : ℝ) ≤ (s.card : ℝ) / p := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hp)).2
    apply (mul_le_mul_iff_left₀ ha).1
    rw [mul_assoc, ← hmean]
    exact hsum.trans (mass_mono G hbs Subset.rfl)
  have hsmall := small_mass G hβ hβ' hD.le hp hpβ hpn hbcard hmax
  rw [← hs] at hsmall
  refine ⟨s \ b, sdiff_subset, ?_, ?_⟩
  · linarith [mass_loss G hbs]
  · intro v hv
    have ⟨hvs, hvb⟩ := mem_sdiff.1 hv
    exact le_of_not_gt (fun h ↦ hvb (mem_filter.2 ⟨hvs, h⟩))

/-- The deletion argument for low degrees, expressed by maximizing the edge surplus.
Its maximum is positive, so the maximizer is nonempty. -/
private lemma positive_core {l : Finset V} {k : ℝ} (hl : 2 * k * l.card < mass G l l) :
    ∃ t ⊆ l, t.Nonempty ∧ ∀ v ∈ t, k ≤ (degIn G t v : ℝ) := by
  classical
  let surplus (t : Finset V) := mass G t t - 2 * k * t.card
  obtain ⟨t, ht, hmax⟩ := l.powerset.exists_max_image surplus l.powerset_nonempty
  have htl := mem_powerset.1 ht
  have hpos : 0 < surplus t := (sub_pos.mpr hl).trans_le (hmax l (mem_powerset.2 Subset.rfl))
  have htne : t.Nonempty := by
    by_contra! he
    simp [he, surplus, mass_empty] at hpos
  refine ⟨t, htl, htne, ?_⟩
  intro v hv
  have herase := hmax (t.erase v) (mem_powerset.2 ((erase_subset v t).trans htl))
  have hloss := mass_loss G (singleton_subset_iff.mpr hv)
  rw [sdiff_singleton_eq_erase, show mass G {v} t = (degIn G t v : ℝ) by simp [mass]] at hloss
  have hc : ((t.erase v).card : ℝ) + 1 = t.card := by exact_mod_cast card_erase_add_one hv
  dsimp [surplus] at herase
  rw [← hc] at herase
  linarith

open scoped Classical in
/-- Relabel an induced graph on a finset, preserving the degrees used in the count. -/
private lemma fin_copy (t : Finset V) :
    ∃ J : SimpleGraph (Fin t.card), J ⊑ G ∧
      ∀ v, J.degree v = degIn G t (t.equivFin.symm v).1 := by
  let e := t.equivFin.symm
  let f := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ t))
  let J := G.comap f
  refine ⟨J, (Embedding.comap f G).isContained, ?_⟩
  intro v
  change (J.neighborFinset v).card = (t.filter (G.Adj (e v))).card
  refine card_bij (fun i _ ↦ (e i).1) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.2 ⟨(e i).2, (J.mem_neighborFinset v i).1 hi⟩
  · intro i _ j _ hij
    exact e.injective (Subtype.ext hij)
  · intro w hw
    have ⟨hwt, hadj⟩ := mem_filter.1 hw
    let u : t := ⟨w, hwt⟩
    refine ⟨e.symm u, (J.mem_neighborFinset v _).2 ?_, ?_⟩
    · change G.Adj (e v).1 (e (e.symm u)).1
      simpa only [e.apply_symm_apply] using hadj
    · simp [u]

end Regularization

open Regularization

open scoped Classical in
/-- Power-density almost regularization. The degree ratio depends only on the exponent;
the input density may also depend on the requested minimum scale and degree. -/
theorem dense_regular (β : ℝ) (h0 : 0 < β) (h1 : β < 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ C : ℝ, 0 < C → ∀ d0 : ℕ, ∃ C' : ℝ, 0 < C' ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        C' * (Fintype.card V : ℝ) ^ (1 + β) < G.edgeFinset.card →
        ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (d : ℕ), (J ⊑ G) ∧ d0 ≤ d ∧
          C * (m : ℝ) ^ β ≤ d ∧ (∀ v, d ≤ J.degree v ∧ J.degree v ≤ K * d) ∧ 0 < m := by
  obtain ⟨p, hpL⟩ := exists_nat_gt ((36 : ℝ) ^ β⁻¹)
  have hpr : 0 < (p : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).trans hpL
  have hp : 0 < p := by exact_mod_cast hpr
  have hpβ : 36 ≤ (p : ℝ) ^ β :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) hpr.le h0).1 hpL.le
  refine ⟨8 * p, by positivity, ?_⟩
  intro C hC d0
  let A : ℝ := p + 8 * (C + d0 + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro V _ G hG
  obtain ⟨s, D, hs, hAD, hself, hmax⟩ := exists_maximizer G h0 hA hG
  have hD := hA.trans hAD
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hn1 : (1 : ℝ) ≤ s.card := by exact_mod_cast (show 1 ≤ s.card from hs.card_pos)
  let a := D * (s.card : ℝ) ^ β
  have ha : 0 < a := mul_pos hD (Real.rpow_pos_of_pos hn β)
  have hDa : D ≤ a := le_mul_of_one_le_right hD.le (Real.one_le_rpow hn1 h0.le)
  have hmean : mass G s s = a * s.card := by
    rw [hself, Real.rpow_add hn, Real.rpow_one]; dsimp [a]; ring
  have han : a ≤ (s.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hn).1
    rw [← hmean]; exact mass_le_prod G s s
  have hpD : (p : ℝ) ≤ D := by dsimp [A] at hAD; linarith [Nat.cast_nonneg (α := ℝ) d0]
  have hpn : p ≤ s.card := by exact_mod_cast (hpD.trans (hDa.trans han))
  obtain ⟨l, hls, hmass, hlmax⟩ := remove_high G h0 h1 hD hp hpβ hpn hself hmax
  have hlr : (l.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hls
  have hsur : 2 * (a / 8) * l.card < mass G l l := calc
    2 * (a / 8) * l.card ≤ 2 * (a / 8) * s.card := mul_le_mul_of_nonneg_left hlr (by positivity)
    _ < mass G s s / 2 := by rw [hmean]; linarith [mul_pos ha hn]
    _ ≤ _ := hmass
  obtain ⟨t, htl, htne, htmin⟩ := positive_core G hsur
  obtain ⟨J, hJG, hdegrees⟩ := fin_copy G t
  let d := ⌈a / 8⌉₊
  have hceil : a / 8 ≤ (d : ℝ) := Nat.le_ceil _
  have hCd : 8 * C ≤ D := by dsimp [A] at hAD; linarith [Nat.cast_nonneg (α := ℝ) d0]
  have hd0 : 8 * (d0 : ℝ) ≤ D := by dsimp [A] at hAD; linarith
  have hts := htl.trans hls
  have htr : (t.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hts
  refine ⟨t.card, J, d, hJG, ?_, ?_, ?_, htne.card_pos⟩
  · exact_mod_cast (show (d0 : ℝ) ≤ d by linarith)
  · calc C * (t.card : ℝ) ^ β ≤ C * (s.card : ℝ) ^ β :=
           mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) htr h0.le) hC.le
         _ ≤ a / 8 := by
           dsimp [a]; linarith [mul_le_mul_of_nonneg_right hCd (Real.rpow_nonneg hn.le β)]
         _ ≤ _ := hceil
  · intro v
    rw [hdegrees v]
    let x := t.equivFin.symm v
    refine ⟨Nat.ceil_le.2 (htmin x x.2), ?_⟩
    have hdeg : (degIn G t x : ℝ) ≤ (p : ℝ) * a :=
      (Nat.cast_le.mpr (degIn_mono G hts x)).trans (hlmax x (htl x.2))
    have hu : (degIn G t x : ℝ) ≤ 8 * (p : ℝ) * d := calc
      _ ≤ (p : ℝ) * a := hdeg
      _ ≤ (p : ℝ) * (8 * d) := mul_le_mul_of_nonneg_left (by linarith) hpr.le
      _ = _ := by ring
    exact_mod_cast hu

end E571
