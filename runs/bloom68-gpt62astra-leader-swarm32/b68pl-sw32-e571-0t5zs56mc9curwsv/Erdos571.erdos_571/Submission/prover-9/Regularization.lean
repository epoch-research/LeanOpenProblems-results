import FormalConjecturesUtil

/-!
# A reduction to almost-regular graphs

Above a power law of exponent strictly greater than one, it suffices to find
a forbidden graph in graphs whose minimum and maximum degrees are comparable.
-/

open Finset SimpleGraph

namespace Erdos571.Regularization

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

private def arcs (s t : Finset V) : ℝ := #(G.interedges s t)

private def deg (s : Finset V) (v : V) : ℝ := #{w ∈ s | G.Adj v w}

private lemma arcs_sum (s t : Finset V) : arcs G s t = ∑ v ∈ s, deg G t v := by
  simp only [arcs, deg, interedges_def, card_filter, sum_product, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma arcs_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    arcs G s t ≤ arcs G s' t' := by
  unfold arcs
  exact_mod_cast card_le_card (G.interedges_mono hs ht)

private lemma arcs_sdiff [DecidableEq V] (s t : Finset V) :
    arcs G t t ≤ arcs G (t \ s) (t \ s) + 2 * arcs G s t := by
  have h : G.interedges t t ⊆ G.interedges (t \ s) (t \ s) ∪ G.interedges s t ∪ G.interedges t s := by
    intro p hp
    rw [mem_interedges_iff] at hp
    simp only [mem_union, mem_interedges_iff, mem_sdiff]
    tauto
  have h' := (card_le_card h).trans (card_union_le _ _)
  have h'' := card_union_le (G.interedges (t \ s) (t \ s)) (G.interedges s t)
  have := G.symm
  have hs : #(G.interedges t s) = #(G.interedges s t) := Rel.card_interedges_comm _ _
  unfold arcs
  exact_mod_cast (by omega : #(G.interedges t t) ≤ #(G.interedges (t \ s) (t \ s)) + 2 * #(G.interedges s t))

private lemma deg_mono {s t : Finset V} {v : V} (hst : s ⊆ t) : deg G s v ≤ deg G t v := by
  unfold deg
  exact_mod_cast card_le_card (filter_subset_filter (G.Adj v) hst)

private lemma core [DecidableEq V] (t : Finset V) (d : ℝ) (ht : 2 * d * #t < arcs G t t) :
    ∃ s ⊆ t, s.Nonempty ∧ ∀ v ∈ s, d ≤ deg G s v := by
  classical
  let f (s : Finset V) := arcs G s s - 2 * d * #s
  have hne : t.powerset.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨s, hs, hmax⟩ := exists_max_image _ f hne
  have hpos := (sub_pos.mpr ht).trans_le (hmax _ (mem_powerset.mpr (Subset.rfl : t ⊆ t)))
  have hsne : s.Nonempty := by
    by_contra! h
    simp [h, f, arcs] at hpos
  refine ⟨s, mem_powerset.mp hs, hsne, ?_⟩
  intro v hv
  have he := hmax (s.erase v) (mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hs)))
  have hlos := arcs_sdiff G {v} s
  rw [sdiff_singleton_eq_erase, arcs_sum G {v}, sum_singleton] at hlos
  simp only [f, card_erase_of_mem hv] at he
  rw [Nat.cast_sub (card_pos.mpr hsne), Nat.cast_one] at he
  linarith

private lemma induce_degree [Fintype V] (s : Finset V) (v : s) :
    ((G.induce (↑s : Set V)).degree v : ℝ) = deg G s v.1 := by
  classical
  have h := congrArg Finset.card (map_neighborFinset_induce (s := (↑s : Set V)) (G := G) v)
  simp only [card_map, card_neighborFinset_eq_degree, toFinset_coe] at h
  unfold deg
  trans (#(G.neighborFinset v.val ∩ s) : ℝ)
  · exact_mod_cast (by convert! h : (G.induce (↑s : Set V)).degree v = #(_ ∩ _))
  norm_cast
  congr 1
  ext w
  simp [and_comm]

private lemma univ_arcs [Fintype V] : arcs G univ univ = 2 * #G.edgeFinset := by
  classical
  rw [arcs_sum]
  convert congrArg ((↑) : ℕ → ℝ) G.sum_degrees_eq_twice_card_edges using 1
  · simp [deg, SimpleGraph.degree, neighborFinset_def]
  · push_cast; rfl

private lemma nonconcentration [DecidableEq V] {s t : Finset V} (ht : t ⊆ s) {x : ℝ} (hx : 0 ≤ x)
    {l : ℕ} (hl : 0 < l) (hl' : l ≤ #s) (ht' : (#t : ℝ) ≤ #s / (l : ℝ))
    (h : ∀ u ⊆ s, arcs G u u ≤ arcs G s s * ((#u : ℝ) / #s)^x) :
    arcs G t s ≤ (l : ℝ) * (arcs G s s * (3 / (l : ℝ))^x) := by
  classical
  obtain ⟨P, hP, hp⟩ := Finpartition.exists_equipartition_card_eq s hl.ne' hl'
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (l : ℝ) ≤ #s := by exact_mod_cast hl'
  have hs : (0 : ℝ) < #s := hl0.trans_le hl1
  have hcard (b : Finset V) (hb : b ∈ P.parts) : (#b : ℝ) ≤ #s / (l : ℝ) + 1 := by
    have he := hP.card_part_le_average_add_one hb
    rw [hp] at he
    calc (#b : ℝ) ≤ ((#s / l : ℕ) : ℝ) + 1 := by exact_mod_cast he
         _ ≤ _ := by gcongr; exact Nat.cast_div_le ..
  have hbound (b : Finset V) (hb : b ∈ P.parts) :
      arcs G t b ≤ arcs G s s * (3 / (l : ℝ))^x := by
    refine (arcs_mono G (subset_union_left (s₂ := b)) (subset_union_right (s₁ := t))).trans ?_
    refine (h _ (union_subset ht (P.le hb))).trans ?_
    have hss : (#(t ∪ b) : ℝ) ≤ 3 * (#s / (l : ℝ)) := by
      calc (#(t ∪ b) : ℝ) ≤ (#t : ℝ) + #b := by exact_mod_cast card_union_le _ _
           _ ≤ _ := by have hh : (1:ℝ) ≤ #s / l := (le_div_iff₀ hl0).mpr (by simpa using hl1)
                       linarith [hcard b hb]
    have ha : 0 ≤ arcs G s s := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_left _ ha
    apply Real.rpow_le_rpow (by positivity) _ hx
    rw [div_le_iff₀ hs]
    exact hss.trans_eq (by ring)
  have he : arcs G t s = ∑ b ∈ P.parts, arcs G t b := by
    unfold arcs
    exact_mod_cast Rel.card_interedges_finpartition_right G.Adj t P
  rw [he]
  refine (sum_le_sum hbound).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul, hp]

universe u

/-- Erdős-Simonovits almost-regular reduction: for `β > 0` and sufficiently
large `C`, from more than `C n^(1 + β)` edges we can extract an induced
subgraph of high minimum degree whose degrees differ by at most a constant
factor depending only on `β`. -/
theorem exists_induce_almost_regular (β : ℝ) (hβ : 0 < β) :
    ∃ K : ℕ, 0 < K ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {C : ℝ}, (K : ℝ) ≤ C → C * (Fintype.card V : ℝ)^(1 + β) < #G.edgeFinset →
      ∃ s : Finset V, s.Nonempty ∧ ∃ d : ℝ, C * (#s : ℝ)^β / 8 < d ∧
        ∀ v : s, d ≤ ((G.induce (↑s : Set V)).degree v : ℝ) ∧
          ((G.induce (↑s : Set V)).degree v : ℝ) ≤ K * d := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((4 * 3 ^ (1 + β) : ℝ)^β⁻¹)
  have hl0 : (0 : ℝ) < l := (Real.rpow_nonneg (by positivity) _).trans_lt hl
  have hlpos : 0 < l := by exact_mod_cast hl0
  have hl' := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 4 * 3^(1+β)) _) hl.le hβ.le
  rw [Real.rpow_inv_rpow (by positivity) hβ.ne'] at hl'
  have hfactor : (l : ℝ) * (3 / (l : ℝ))^(1+β) ≤ 1 / 4 := by
    rw [Real.div_rpow (by positivity) hl0.le, Real.rpow_add hl0, Real.rpow_one]
    have hpow : 0 < (l:ℝ)^β := Real.rpow_pos_of_pos hl0 _
    field_simp
    nlinarith
  refine ⟨8*l, by positivity, ?_⟩
  intro V _ G _ C hC hc
  classical
  have hCpos : 0 < C := by
    push_cast at hC
    linarith
  let x := 1 + β
  have hx : 0 < x := by dsimp [x]; linarith
  let f (s : Finset V) := arcs G s s / (#s : ℝ)^x
  obtain ⟨s, _, hs⟩ := exists_max_image (univ : Finset (Finset V)) f univ_nonempty
  have hV : 0 < Fintype.card V := by
    by_contra! hn
    have hz := Nat.eq_zero_of_le_zero hn
    have := Fintype.card_eq_zero_iff.mp hz
    simp [Real.zero_rpow hx.ne', x, Subsingleton.elim G ⊥] at hc
  have hd : C < f s := by
    apply lt_of_lt_of_le _ (hs univ (mem_univ _))
    unfold f
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast (card_univ (α := V)).symm ▸ hV) _), univ_arcs, card_univ]
    dsimp [x]
    linarith [Nat.cast_nonneg (#G.edgeFinset) (α := ℝ)]
  have hsne : s.Nonempty := by
    by_contra! h
    simp [f, arcs, h] at hd
    linarith
  have hn : 0 < (#s:ℝ) := by exact_mod_cast hsne.card_pos
  have he : C * (#s:ℝ)^x < arcs G s s := (lt_div_iff₀ (Real.rpow_pos_of_pos hn _)).mp hd
  have he0 : 0 < arcs G s s := (mul_pos hCpos (Real.rpow_pos_of_pos hn _)).trans he
  have hls : l ≤ #s := by
    have h1 : (1:ℝ) ≤ #s := by exact_mod_cast hsne.card_pos
    have h2 : (#s:ℝ) ≤ (#s:ℝ)^x := by dsimp [x]; rw [Real.rpow_add hn, Real.rpow_one]; nlinarith [Real.one_le_rpow h1 hβ.le]
    have h3 : arcs G s s ≤ (#s:ℝ)*#s := by unfold arcs; exact_mod_cast G.card_interedges_le_mul s s
    have h4 : C < (#s:ℝ) := lt_of_mul_lt_mul_right (by linarith [mul_le_mul_of_nonneg_left h2 hCpos.le]) hn.le
    push_cast at hC
    exact_mod_cast (by linarith : (l:ℝ) ≤ #s)
  let r := arcs G s s / #s
  have hr : 0 < r := div_pos he0 hn
  have hr' : r * #s = arcs G s s := div_mul_cancel₀ _ hn.ne'
  let t := {v ∈ s | l * r < deg G s v}
  have hts : t ⊆ s := filter_subset ..
  have htS : (#t : ℝ) ≤ #s / (l : ℝ) := by
    have hlt : (#t:ℝ) * ((l:ℝ)*r) ≤ arcs G t s := by
      rw [← nsmul_eq_mul, ← sum_const, arcs_sum]
      exact sum_le_sum (fun _ h ↦ (mem_filter.mp h).2.le)
    have hle := hlt.trans (arcs_mono G hts Subset.rfl)
    rw [← hr', ← mul_assoc] at hle
    exact (le_div_iff₀ hl0).mpr ((mul_le_mul_iff_left₀ hr).mp (hle.trans_eq (mul_comm _ _)))
  have hall (u : Finset V) (_ : u ⊆ s) : arcs G u u ≤ arcs G s s * ((#u : ℝ) / #s)^x := by
    rcases u.eq_empty_or_nonempty with rfl | hu
    · simp [arcs, Real.zero_rpow hx.ne']
    have hu' : (0:ℝ)<#u := by exact_mod_cast hu.card_pos
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hu' x)).mp (hs u (mem_univ _))
    rw [Real.div_rpow hu'.le hn.le]
    dsimp [f] at hh
    exact hh.trans_eq (by ring)
  have hbad := nonconcentration G hts hx.le hlpos hls htS hall
  have hbad' : arcs G t s ≤ arcs G s s / 4 := by nlinarith [mul_le_mul_of_nonneg_right hfactor he0.le]
  have hlos := arcs_sdiff G t s
  have hdrem : 2 * (r/8) * (#(s \ t):ℝ) < arcs G (s \ t) (s \ t) := by
    have hcard : (#(s \ t):ℝ) ≤ #s := by exact_mod_cast card_le_card (sdiff_subset : s \ t ⊆ s)
    nlinarith [mul_le_mul_of_nonneg_left hcard hr.le]
  obtain ⟨u, hu, hune, hdeg⟩ := core G (s \ t) _ hdrem
  have hus : u ⊆ s := hu.trans sdiff_subset
  refine ⟨u, hune, r / 8, ?_, ?_⟩
  · suffices C * (#u:ℝ)^β < r by linarith
    have hs1 : C * (#s:ℝ)^β < r := by
      dsimp [x] at he
      rw [Real.rpow_add hn, Real.rpow_one] at he
      apply (lt_div_iff₀ hn).mpr
      linarith
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card hus) hβ.le) hCpos.le).trans_lt hs1
  · intro v
    rw [induce_degree]
    refine ⟨hdeg _ v.2, ?_⟩
    have hnot := (mem_sdiff.mp (hu v.2)).2
    simp only [t, mem_filter, hus v.2, true_and, not_lt] at hnot
    refine (deg_mono G hus).trans (hnot.trans_eq ?_)
    push_cast
    ring

end Erdos571.Regularization
