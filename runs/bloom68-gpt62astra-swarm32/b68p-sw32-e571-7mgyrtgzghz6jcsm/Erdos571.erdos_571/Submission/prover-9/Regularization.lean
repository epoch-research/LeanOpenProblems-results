import FormalConjecturesUtil

/-!
# Extraction of almost-regular subgraphs

An elementary density maximization variant of the Erdős–Simonovits regularization lemma.
-/

open Finset SimpleGraph Filter
namespace Erdos571.Regularization

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev arcs (s t : Finset V) : ℝ := #(G.interedges s t)
private abbrev deg (s : Finset V) (v : V) : ℝ := #(s.filter (G.Adj v))

private lemma arcs_eq_sum (s t : Finset V) : arcs G s t = ∑ v ∈ s, deg G t v := by
  change (#(G.interedges s t) : ℝ) = ∑ v ∈ s, ↑(#(t.filter (G.Adj v)))
  rw [← Nat.cast_sum]
  norm_cast
  simp only [interedges_def, card_filter, sum_product]

private lemma arcs_comm (s t : Finset V) : arcs G s t = arcs G t s := by
  let := G.symm
  exact_mod_cast (Rel.card_interedges_comm (r := G.Adj) s t)

private lemma arcs_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    arcs G s t ≤ arcs G s' t' := by
  exact_mod_cast card_le_card (G.interedges_mono hs ht)

private lemma arcs_le {s t : Finset V} : arcs G s t ≤ (#s : ℝ) * #t := by
  exact_mod_cast G.card_interedges_le_mul s t

private lemma arcs_univ_eq [Fintype V] :
    arcs G univ univ = 2 * (#G.edgeFinset : ℝ) := by
  rw [arcs_eq_sum]
  simp only [deg, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree, ← Nat.cast_sum]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma deg_mono {s t : Finset V} (h : s ⊆ t) (v : V) : deg G s v ≤ deg G t v := by
  exact_mod_cast card_le_card (filter_subset_filter (G.Adj v) h)

variable [DecidableEq V]

private lemma arcs_cut (s a : Finset V) (h : a ⊆ s) :
    arcs G s s ≤ 2 * arcs G a s + arcs G (s \ a) (s \ a) := by
  have aux (t : Finset V) : arcs G (s \ a) t + arcs G a t = arcs G s t := by
    simpa [arcs_eq_sum] using Finset.sum_sdiff (f := deg G t) h
  have h₁ := aux s
  have h₂ := aux (s \ a)
  rw [arcs_comm G (s \ a) s] at h₁
  have h₃ := arcs_mono G (s := a) Subset.rfl (sdiff_subset (s := s) (t := a))
  linarith

/-- Prune vertices of small degree without increasing the maximum degree. -/
private lemma prune (s : Finset V) (d : ℝ) (hd : 2 * d * #s < arcs G s s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v ∈ t, d ≤ deg G t v := by
  classical
  let Φ (u : Finset V) := arcs G u u - 2 * d * #u
  obtain ⟨t, ht, hmax⟩ := s.powerset.exists_max_image Φ s.powerset_nonempty
  have hΦ : 0 < Φ t := lt_of_lt_of_le (sub_pos.mpr hd) (hmax s (mem_powerset_self _))
  refine ⟨t, mem_powerset.mp ht, ?_, ?_⟩
  · by_contra! hempty
    simp_all [Φ, arcs]
  · intro v hv
    have hs := arcs_cut G t {v} (singleton_subset_iff.mpr hv)
    have hm := hmax (t.erase v) (mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp ht)))
    have hcard : #(t.erase v) + 1 = #t := card_erase_add_one hv
    have hcard' : (#(t.erase v) : ℝ) + 1 = #t := by exact_mod_cast hcard
    rw [arcs_eq_sum G {v}, sum_singleton, sdiff_singleton_eq_erase] at hs
    dsimp [Φ] at hm
    rw [← hcard'] at hm
    linarith

private lemma choose_k {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) * (3 / k) ^ (1 + ε) ≤ 1 / 4 := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have he : ∀ᶠ k : ℕ in atTop, 4 * 3 ^ (1 + ε) ≤ (k : ℝ) ^ ε := h.eventually_ge_atTop _
  obtain ⟨k, hk, hval⟩ := ((eventually_gt_atTop (0 : ℕ)).and he).exists
  refine ⟨k, hk, ?_⟩
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.div_rpow (by positivity) hp.le, add_comm (1 : ℝ) ε, Real.rpow_add_one hp.ne']
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [add_comm (1 : ℝ) ε] at hval
  nlinarith [mul_le_mul_of_nonneg_right hval hp.le]


/-- In a maximizer for the normalized edge count, the vertices of high degree are incident
to only a small proportion of the edges. -/
private lemma trim {ε M : ℝ} {s : Finset V} {k : ℕ} (hk : 0 < k) (hks : k ≤ #s)
    (hr : 0 < 1 + ε) (hM : 0 < M)
    (hkε : (k : ℝ) * (3 / k) ^ (1 + ε) ≤ 1 / 4)
    (hmax : ∀ t : Finset V, arcs G t t ≤ M * (#t : ℝ) ^ (1 + ε))
    (heq : arcs G s s = M * (#s : ℝ) ^ (1 + ε)) :
    ∃ b ⊆ s, arcs G s s / 2 ≤ arcs G b b ∧
      ∀ v ∈ b, deg G s v ≤ (k : ℝ) * arcs G s s / #s := by
  classical
  let e := arcs G s s
  let m : ℝ := #s
  let q : ℝ := k
  have hm : 0 < m := by dsimp [m]; exact_mod_cast lt_of_lt_of_le hk hks
  have hq : 0 < q := by dsimp [q]; exact_mod_cast hk
  have he : 0 < e := by dsimp [e]; rw [heq]; exact mul_pos hM (Real.rpow_pos_of_pos hm _)
  have hqm : q ≤ m := by dsimp [q, m]; exact_mod_cast hks
  let a := s.filter fun v => q * e / m ≤ deg G s v
  have has : a ⊆ s := filter_subset _ _
  have hca : (#a : ℝ) ≤ m / q := by
    have h : (#a : ℝ) * (q * e / m) ≤ e := calc
      _ = ∑ _v ∈ a, q * e / m := by simp
      _ ≤ ∑ v ∈ a, deg G s v := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ = arcs G a s := (arcs_eq_sum ..).symm
      _ ≤ e := arcs_mono G has Subset.rfl
    rw [← mul_div_assoc, div_le_iff₀ hm] at h
    rw [le_div_iff₀ hq]
    exact le_of_mul_le_mul_right (show (#a : ℝ) * q * e ≤ m * e by nlinarith only [h]) he
  let b := s \ a
  refine ⟨b, sdiff_subset, ?_, ?_⟩
  · obtain ⟨P, hP, hPk⟩ := Finpartition.exists_equipartition_card_eq s hk.ne' hks
    have hpart (u : Finset V) (hu : u ∈ P.parts) : arcs G a u ≤ e * (3 / q) ^ (1 + ε) := by
      have h₁ : (#u : ℝ) ≤ m / q + 1 := calc
        (#u : ℝ) ≤ ↑(#s / k + 1) := by exact_mod_cast hPk ▸ hP.card_part_le_average_add_one hu
        _ ≤ _ := by push_cast; exact add_le_add (Nat.cast_div_le (α := ℝ)) le_rfl
      have hcu : (#(a ∪ u) : ℝ) ≤ m * (3 / q) := calc
        _ ≤ (#a : ℝ) + #u := by exact_mod_cast card_union_le a u
        _ ≤ (m / q) + (m / q + 1) := add_le_add hca h₁
        _ ≤ m * (3 / q) := by
          have hone := (one_le_div hq).mpr hqm
          calc
            _ ≤ m / q + (m / q + m / q) := by linarith
            _ = _ := by ring
      calc
        _ ≤ arcs G (a ∪ u) (a ∪ u) := arcs_mono G subset_union_left subset_union_right
        _ ≤ M * (#(a ∪ u) : ℝ) ^ (1 + ε) := hmax _
        _ ≤ M * (m * (3 / q)) ^ (1 + ε) := by
          gcongr
        _ = e * (3 / q) ^ (1 + ε) := by
          change _ = arcs G s s * _
          rw [heq, Real.mul_rpow hm.le (by positivity), mul_assoc]
    have ha : arcs G a s ≤ e / 4 := calc
      arcs G a s = ∑ u ∈ P.parts, arcs G a u := by
        exact_mod_cast Rel.card_interedges_finpartition_right G.Adj a P
      _ ≤ ∑ _u ∈ P.parts, e * (3 / q) ^ (1 + ε) := sum_le_sum hpart
      _ = e * (q * (3 / q) ^ (1 + ε)) := by simp only [sum_const, nsmul_eq_mul, hPk]; dsimp [q]; ring
      _ ≤ e * (1 / 4) := mul_le_mul_of_nonneg_left hkε he.le
      _ = e / 4 := by ring
    have h := arcs_cut G s a has
    change e ≤ 2 * arcs G a s + arcs G b b at h
    change e / 2 ≤ arcs G b b
    linarith
  · intro v hv
    have hv' := mem_sdiff.mp hv
    exact le_of_not_ge fun hvd => hv'.2 (mem_filter.mpr ⟨hv'.1, hvd⟩)

private lemma deg_induce [Fintype V] (s : Finset V) (v : s) :
    (((G.induce (s : Set V)).degree v : ℕ) : ℝ) = deg G s v := by
  have h := congr_arg Finset.card (SimpleGraph.map_neighborFinset_induce (G := G)
    (s := (s : Set V)) v)
  simp only [card_map, card_neighborFinset_eq_degree] at h
  have hh := h.trans <| congr_arg Finset.card (show _ = s.filter (G.Adj v) by
    ext; simp [and_comm])
  have H : (G.induce (s : Set V)).degree v = #(s.filter (G.Adj v)) := by
    convert! hh using 2
  exact_mod_cast H

/-- Extract a nonempty finite set of vertices inducing a graph of degree between
`d` and `K * d` with `d > C * (vertex count)^ε`.  The constant `K` only depends on
`ε`; for every `C`, a large enough input edge-count coefficient suffices. -/
lemma exists_induced_almostRegular {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ C : ℝ, 0 ≤ C → ∃ D : ℝ, 0 < D ∧
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      D * (Fintype.card V : ℝ) ^ (1 + ε) < #G.edgeFinset →
        ∃ t : Finset V, t.Nonempty ∧ ∃ d : ℝ, C * (#t : ℝ) ^ ε < d ∧
          ∀ v : t, d ≤ (G.induce (t : Set V)).degree v ∧
            ((G.induce (t : Set V)).degree v : ℝ) ≤ K * d := by
  obtain ⟨k, hk, hkε⟩ := choose_k hε
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨8 * k, by linarith, ?_⟩
  intro C hC
  let D : ℝ := k + 8*C
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨D, hD, ?_⟩
  intro V _ G _ hG
  classical
  let r := 1 + ε
  have hr : 0 < r := by dsimp [r]; linarith
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by
    rcases isEmpty_or_nonempty V with hV | hV
    · have hG₀ : #G.edgeFinset = 0 := by simp [Subsingleton.elim G ⊥]
      simp only [hG₀, Nat.cast_zero] at hG
      exact False.elim (not_lt_of_ge (mul_nonneg hD.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hG)
    · dsimp [N]; exact_mod_cast (Fintype.card_pos (α := V))
  let U : Finset V := univ
  let Φ (u : Finset V) := arcs G u u / (#u : ℝ) ^ r
  obtain ⟨s, -, hMax⟩ := (univ : Finset (Finset V)).exists_max_image Φ univ_nonempty
  let M := Φ s
  have hDΦ : D < Φ U := by
    dsimp [Φ, U, r]
    rw [arcs_univ_eq, lt_div_iff₀ (Real.rpow_pos_of_pos hN _)]
    linarith [(Nat.cast_nonneg #G.edgeFinset : (0 : ℝ) ≤ _)]
  have hDM : D < M := lt_of_lt_of_le hDΦ (hMax U (mem_univ U))
  have hM : 0 < M := hD.trans hDM
  have hs : s.Nonempty := by
    by_contra! hs
    simp [M, Φ, hs, Real.zero_rpow hr.ne'] at hM
  let m : ℝ := #s
  have hm : 0 < m := Nat.cast_pos.mpr hs.card_pos
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast hs.card_pos
  have hmax (u : Finset V) : arcs G u u ≤ M * (#u : ℝ) ^ r := by
    rcases u.eq_empty_or_nonempty with rfl | hu
    · simp [arcs, Real.zero_rpow hr.ne']
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hu.card_pos) r)).mp
        (hMax u (mem_univ u))
  let e := arcs G s s
  have heq : e = M * m ^ r := by
    exact ((div_eq_iff (Real.rpow_pos_of_pos hm r).ne').mp rfl)
  have hrpow : m ^ r = m * m ^ ε := by rw [show r = 1+ε from rfl, Real.rpow_add hm, Real.rpow_one]
  have hklen : k ≤ #s := by
    have hsm : M ≤ m := by
      have hmε := Real.one_le_rpow hm1 hε.le
      have hle : M * m ≤ M * m ^ r := by
        rw [hrpow, ← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg hM.le hm.le) hmε
      exact le_of_mul_le_mul_right (hle.trans (heq.ge.trans (arcs_le G))) hm
    dsimp [D] at hDM
    have : (k : ℝ) ≤ m := by linarith
    exact_mod_cast (show (k : ℝ) ≤ ↑(#s) from this)
  obtain ⟨b, hbs, hb, hdeg⟩ := trim G hk hklen hr hM hkε hmax heq
  let d := e / (8 * m)
  have hd : 0 < d := by
    change 0 < e / (8*m)
    exact div_pos (heq.symm ▸ mul_pos hM (Real.rpow_pos_of_pos hm _)) (mul_pos (by norm_num) hm)
  have hde : d * (8*m) = e := div_mul_cancel₀ _ (mul_pos (by norm_num) hm).ne'
  have hc_le : (#b : ℝ) ≤ m := Nat.cast_le.mpr (card_le_card hbs)
  have hbnd : 2 * d * #b < arcs G b b := by
    have hmul := mul_le_mul_of_nonneg_left hc_le hd.le
    change e / 2 ≤ arcs G b b at hb
    nlinarith [mul_pos hd hm]
  obtain ⟨t, htb, ht, hmin⟩ := prune G b d hbnd
  refine ⟨t, ht, d, ?_, ?_⟩
  · have : d * 8 = M * m ^ ε := by
      rw [heq, hrpow] at hde
      exact mul_right_cancel₀ hm.ne' <| show d * 8 * m = M * m ^ ε * m by linarith only [hde]
    have : C * m ^ ε < d := by
      have hMC : 8*C < M := by dsimp [D] at hDM; linarith
      nlinarith only [mul_lt_mul_of_pos_right hMC (Real.rpow_pos_of_pos hm ε), this]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg #t)
      (Nat.cast_le.mpr <| card_le_card (htb.trans hbs)) hε.le) hC) this
  · intro v
    rw [deg_induce G t v]
    refine ⟨hmin _ v.2, (deg_mono G (htb.trans hbs) v).trans ((hdeg _ (htb v.2)).trans ?_)⟩
    change (k : ℝ) * e / m ≤ 8 * k * d
    rw [div_le_iff₀ hm]
    linarith only [congr_arg ((k:ℝ) * ·) hde]

section MaxCut
variable [Fintype V]

private lemma stable_in (s : Finset V)
    (hmax : ∀ u : Finset V, arcs G u uᶜ ≤ arcs G s sᶜ) {v : V} (hv : v ∈ s) :
    deg G s v ≤ deg G sᶜ v := by
  have hm := hmax (s.erase v)
  rw [compl_erase, arcs_comm G (s.erase v), arcs_eq_sum G (insert v _),
      sum_insert (notMem_compl.mpr hv), ← arcs_eq_sum, arcs_comm G sᶜ] at hm
  have herase : deg G (s.erase v) v = deg G s v := by
    apply congrArg (fun u : Finset V => (u.card : ℝ))
    ext w
    simp only [mem_filter, mem_erase]
    constructor
    · tauto
    · rintro ⟨hw, hadj⟩; exact ⟨⟨hadj.ne.symm, hw⟩, hadj⟩
  rw [herase, arcs_eq_sum G (s.erase v), arcs_eq_sum G s] at hm
  linarith only [hm, sum_erase_add s (deg G sᶜ) hv]

/-- A maximal cut yields a spanning bipartite subgraph retaining at least half the degree
of *each* vertex, with respect to its original degree. -/
lemma exists_bipartite_half_degrees :
    ∃ B : SimpleGraph V, ∃ _ : DecidableRel B.Adj, B ≤ G ∧ B.IsBipartite ∧
      ∀ v, G.degree v ≤ 2 * B.degree v := by
  classical
  obtain ⟨s, -, h⟩ := (univ : Finset (Finset V)).exists_max_image
    (fun u => arcs G u uᶜ) univ_nonempty
  have hs (u : Finset V) : arcs G u uᶜ ≤ arcs G s sᶜ := h u (mem_univ u)
  have ht (u : Finset V) : arcs G u uᶜ ≤ arcs G sᶜ sᶜᶜ := by
    simpa only [compl_compl, arcs_comm G sᶜ] using hs u
  let B := G.between (s : Set V) (sᶜ : Finset V)
  refine ⟨B, inferInstanceAs (DecidableRel (G.between (s : Set V) (sᶜ : Finset V)).Adj),
    between_le, between_isBipartite (by simpa only [coe_compl] using (disjoint_compl_right (a := (s : Set V)))), ?_⟩
  intro v
  have htotal : (G.degree v : ℝ) = deg G s v + deg G sᶜ v := by
    have hunion : s.filter (G.Adj v) ∪ sᶜ.filter (G.Adj v) = G.neighborFinset v := by
      ext; simp; tauto
    have hdis : Disjoint (s.filter (G.Adj v)) (sᶜ.filter (G.Adj v)) :=
      disjoint_compl_right.mono (filter_subset _ _) (filter_subset _ _)
    simp only [← Nat.cast_add, deg, ← card_union_of_disjoint hdis, hunion,
      card_neighborFinset_eq_degree]
  by_cases hv : v ∈ s
  · have hdeg : (B.degree v : ℝ) = deg G sᶜ v := by
      have he : B.neighborFinset v = sᶜ.filter (G.Adj v) := by
        ext; simp [B, between_adj, hv, and_comm]
      exact_mod_cast (B.card_neighborFinset_eq_degree (v := v)).symm.trans (congr_arg card he)
    have ho := stable_in G _ hs hv
    have : (G.degree v : ℝ) ≤ 2 * (B.degree v : ℝ) := by linarith
    exact_mod_cast this
  · have hdeg : (B.degree v : ℝ) = deg G s v := by
      have he : B.neighborFinset v = s.filter (G.Adj v) := by
        ext; simp [B, between_adj, hv, and_comm]
      exact_mod_cast (B.card_neighborFinset_eq_degree (v := v)).symm.trans (congr_arg card he)
    have ho := stable_in G _ ht (mem_compl.mpr hv)
    rw [compl_compl] at ho
    have : (G.degree v : ℝ) ≤ 2 * (B.degree v : ℝ) := by linarith
    exact_mod_cast this

end MaxCut

open Asymptotics

/-- For extremal upper bounds with exponent `1 + ε`, it suffices to test bipartite
graphs of degree between `d` and `K*d`, where `K` is fixed. -/
theorem isBigO_of_bipartite_almostRegular {ε : ℝ} (hε : 0 < ε) {W : Type*} (H : SimpleGraph W)
    (h : ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Type} [Fintype U] [Nonempty U]
      (B : SimpleGraph U) [DecidableRel B.Adj], B.IsBipartite → H.Free B → ∀ d : ℝ,
      (∀ v, d ≤ B.degree v ∧ (B.degree v : ℝ) ≤ K * d) → d ≤ C * (Fintype.card U : ℝ) ^ ε) :
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  classical
  obtain ⟨K, hK, hreg⟩ := exists_induced_almostRegular hε
  obtain ⟨C, hC, hreg'⟩ := h (2*K) (by linarith)
  obtain ⟨D, hD, hgen⟩ := hreg (2*C) (by linarith)
  apply IsBigO.of_bound D <| .of_forall fun n => ?_
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg H
    (mul_nonneg hD.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
  intro G _ hfree
  by_contra! hbad
  obtain ⟨s, hs, d, hd, hdeg⟩ := hgen G hbad
  let A : SimpleGraph s := G.induce (s : Set (Fin n))
  let : Nonempty s := hs.to_subtype
  obtain ⟨B, iB, hsub, hbip, hhalf⟩ := exists_bipartite_half_degrees A
  have hf : H.Free B := fun hB => hfree (hB.trans <| (IsContained.of_le hsub).trans
    ⟨(SimpleGraph.Embedding.induce (s : Set (Fin n))).toCopy⟩)
  have hh := hreg' B hbip hf (d / 2) (fun v => by
    have hh₂ : (A.degree v : ℝ) ≤ 2 * (B.degree v : ℝ) := by exact_mod_cast hhalf v
    have hu : (B.degree v : ℝ) ≤ (A.degree v : ℝ) := by exact_mod_cast B.degree_le_of_le (v := v) hsub
    obtain ⟨hlo, hhi⟩ := hdeg v
    change d ≤ (A.degree v : ℝ) at hlo
    change (A.degree v : ℝ) ≤ K*d at hhi
    constructor <;> linarith)
  rw [Fintype.card_coe] at hh
  linarith

end Erdos571.Regularization
