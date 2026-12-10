import Mathlib

namespace Erdos571.Regular

open Finset Fintype SimpleGraph Filter Asymptotics
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def arcSet (s : Finset V) : Finset (V × V) :=
  (s ×ˢ s).filter fun z => G.Adj z.1 z.2

private abbrev arcs (s : Finset V) : ℕ := (arcSet G s).card

private def valence (s : Finset V) (v : V) : ℕ := (s.filter (G.Adj v)).card

private lemma arcs_eq (s : Finset V) : arcs G s = ∑ v ∈ s, valence G s v := by
  classical
  simp only [arcs, arcSet, valence, card_eq_sum_ones, sum_filter, sum_product]

private lemma valence_univ (v : V) : valence G univ v = G.degree v := by
  classical
  rw [valence, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

private lemma arcs_univ : arcs G univ = 2*G.edgeFinset.card := by
  simp only [arcs_eq, valence_univ, G.sum_degrees_eq_twice_card_edges]

private lemma arcs_le_square (s : Finset V) : arcs G s ≤ s.card^2 := by
  simpa [arcs, arcSet,pow_two] using card_filter_le (s ×ˢ s) (fun z => G.Adj z.1 z.2)

private lemma valence_mono {s t : Finset V} (hst : s ⊆ t) (v : V) : valence G s v ≤ valence G t v :=
  card_le_card (filter_subset_filter _ hst)

private lemma arcs_erase [DecidableEq V] {s : Finset V} {v : V} (hv : v ∈ s) :
    arcs G s = arcs G (s.erase v) + 2 * valence G s v := by
  classical
  let u := s.erase v
  have hv0 : v ∉ u := notMem_erase v s
  have hs : s = insert v u := (insert_erase hv).symm
  have hd (w : V) : valence G s w = valence G u w + if G.Adj v w then 1 else 0 := by
    rw [hs]
    by_cases h : G.Adj w v
    · simp [valence,filter_insert,h,h.symm,hv0,add_comm]
    · simp [valence,filter_insert,h,show ¬G.Adj v w from mt Adj.symm h]
  have hdv : valence G s v = valence G u v := by simp [hd]
  change arcs G s = arcs G u + 2*valence G s v
  rw [arcs_eq,arcs_eq]
  conv_lhs => arg 1; rw [hs]
  rw [sum_insert hv0]
  simp only [hd, sum_add_distrib, G.irrefl, if_false, add_zero, sum_boole, Nat.cast_id]
  have heq : (#(u.filter (fun x => G.Adj v x))) = valence G u v := by unfold valence; congr!
  rw [heq]; omega

private lemma valence_degree (s : Finset V) (v : ↥s) :
    (G.induce (s : Set V)).degree v = valence G s v.val := by
  classical
  rw [← (G.induce (s:Set V)).card_neighborSet_eq_degree, valence]
  -- Induced neighbors correspond to the ambient neighbors retained inside s.
  symm
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  refine ⟨fun w => ⟨⟨w.val,(mem_filter.mp w.property).1⟩,(mem_filter.mp w.property).2⟩,
    fun w => ⟨w.val.val,mem_filter.mpr ⟨w.val.property, w.property⟩⟩,fun _ => rfl,fun _ => rfl⟩

private lemma blocks (s : Finset V) {k : ℕ} (hk : 0<k) :
    ∃ B : Fin k → Finset V,
      (∀ i, (B i).card ≤ s.card/k+1) ∧ (∀ v ∈ s, ∃ i, v ∈ B i) := by
  classical
  let d := s.card/k+1
  obtain ⟨e⟩ : Nonempty (s ↪ Fin k × Fin d) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_coe, Fintype.card_prod,Fintype.card_fin]
    exact (Nat.lt_mul_div_succ s.card hk).le)
  let T (i : Fin k) := univ.filter fun v : ↥s => (e v).1 = i
  let B (i : Fin k) : Finset V := (T i).map (.subtype _)
  refine ⟨B,?_,?_⟩
  · intro i
    have inj : Function.Injective (fun u : ↥(T i) => (e u.val).2) := by
      intro u v h
      exact Subtype.ext (e.injective (Prod.ext (by simpa [T] using
          (show (e u.val).1 = i from (mem_filter.mp u.property).2).trans (mem_filter.mp v.property).2.symm) h))
    have := Fintype.card_le_of_injective _ inj
    simpa only [B,card_map,Fintype.card_coe,Fintype.card_fin] using this
  · intro v hv
    exact ⟨(e ⟨v,hv⟩).1, Finset.mem_map.mpr ⟨⟨v,hv⟩,by simp [T],rfl⟩⟩


private lemma bigBlock (s : Finset V) {k : ℕ} (hk : 0 < k) (hks : k ≤ s.card)
    {x M : ℝ} (hx : 0 < x) (hM : 0 ≤ M) (hkx : 2 * (3:ℝ) ^ (1+x) ≤ (k:ℝ)^x)
    (he : 0 < arcs G s) (htight : (arcs G s:ℝ) = M * (s.card:ℝ)^(1+x))
    (hbd : ∀ t : Finset V, (arcs G t:ℝ) ≤ M * (t.card:ℝ)^(1+x)) :
    ∃ U : Finset V, U ⊆ s ∧ arcs G s ≤ 2*arcs G U ∧
      ∀ v ∈ U, s.card * valence G s v ≤ k * arcs G s := by
  classical
  let A := s.filter (fun v => k*arcs G s < s.card * valence G s v)
  have hsmall : k * A.card ≤ s.card := by
    have hh : (k*A.card)*arcs G s ≤ s.card*arcs G s := calc
      _ = ∑ _ ∈ A, k*arcs G s := by simp; ring
      _ ≤ ∑ v ∈ A, s.card*valence G s v := sum_le_sum (fun v h => (mem_filter.mp h).2.le)
      _ ≤ _ := by rw [← mul_sum, arcs_eq]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
    exact Nat.le_of_mul_le_mul_right hh he
  obtain ⟨B,hsize,hcover⟩ := blocks s hk
  let V' (i : Fin k) := A ∪ B i
  let U := s \ A
  refine ⟨U,sdiff_subset,?_,fun v hv => ?_⟩
  · have covers : arcSet G s ⊆ arcSet G U ∪ univ.biUnion (fun i => arcSet G (V' i)) := by
      rintro ⟨v,w⟩ h
      obtain ⟨⟨hv,hw⟩,hadj⟩ := (show _ ∧ _ from by simpa only [arcSet,mem_filter,mem_product] using h)
      by_cases ha : v ∈ A
      · obtain ⟨i,hi⟩ := hcover w hw
        exact mem_union_right _ <| mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_union_left _ ha, mem_union_right _ hi⟩,hadj⟩⟩
      · by_cases hb : w ∈ A
        · obtain ⟨i,hi⟩ := hcover v hv
          exact mem_union_right _ <| mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
            ⟨mem_product.mpr ⟨mem_union_right _ hi,mem_union_left _ hb⟩,hadj⟩⟩
        · exact mem_union_left _ <| mem_filter.mpr
            ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hv,ha⟩,mem_sdiff.mpr ⟨hw,hb⟩⟩,hadj⟩
    have htot : arcs G s ≤ arcs G U + ∑ i, arcs G (V' i) :=
      (card_le_card covers).trans <| (card_union_le ..).trans
        (Nat.add_le_add_left card_biUnion_le _)
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    have hh : ∀ i : Fin k, k*(V' i).card ≤ 3*s.card := by
      intro i
      have h1 := Nat.mul_le_mul_left k (card_union_le A (B i))
      have h2 := Nat.mul_le_mul_left k (hsize i)
      have h3 := Nat.div_mul_le_self s.card k
      exact h1.trans (by nlinarith)
    have hi (i : Fin k) : (arcs G (V' i):ℝ) ≤ M * (3*(s.card:ℝ)/k)^(1+x) := by
      apply (hbd _).trans
      apply mul_le_mul_of_nonneg_left _ hM
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      exact (le_div_iff₀ hk').2 (by exact_mod_cast (show (V' i).card * k ≤ 3 * s.card by simpa [mul_comm] using hh i))
    have hsum : (∑ i, (arcs G (V' i):ℝ)) ≤ k * (M * (3*(s.card:ℝ)/k)^(1+x)) := by
      simpa using sum_le_sum (s := univ) (fun i _ => hi i)
    have hscale : 2*((k:ℝ) * (M * (3*(s.card:ℝ)/k)^(1+x))) ≤ M * (s.card:ℝ)^(1+x) := by
      rw [Real.div_rpow (by positivity) hk'.le, Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_add hk', Real.rpow_one]
      field_simp [hk'.ne', (Real.rpow_pos_of_pos hk' x).ne']
      nlinarith [mul_le_mul_of_nonneg_right hkx (mul_nonneg hM (by positivity : 0 ≤ (s.card:ℝ)^(1+x)))]
    have hreal : (arcs G s:ℝ) ≤ arcs G U + ∑ i, (arcs G (V' i):ℝ) := by exact_mod_cast htot
    exact_mod_cast (show (arcs G s:ℝ) ≤ 2*arcs G U by linarith)
  · obtain ⟨hs,hA⟩ := mem_sdiff.mp hv
    exact le_of_not_gt (fun hh => hA (mem_filter.mpr ⟨hs,hh⟩))


private lemma trim (U : Finset V) {d : ℕ} (hpos : 2*d*U.card < arcs G U) :
    ∃ t : Finset V, t.Nonempty ∧ t ⊆ U ∧ ∀ v ∈ t, d ≤ valence G t v := by
  classical
  let f (t : Finset V) : ℤ := arcs G t - 2*(d:ℤ)*t.card
  obtain ⟨t,ht,hmax⟩ := exists_max_image U.powerset f ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨t,?_, mem_powerset.mp ht, ?_⟩
  · have h := hmax U (mem_powerset.mpr (Subset.rfl))
    by_contra! he
    rw [he, show f ∅ = 0 by simp [f,arcs,arcSet]] at h
    unfold f at h
    zify at hpos
    linarith
  · intro v hv
    have hsub := (erase_subset v t).trans (mem_powerset.mp ht)
    have h := hmax (t.erase v) (mem_powerset.mpr hsub)
    have he := arcs_erase G hv
    have hc := card_erase_add_one hv
    change (arcs G (t.erase v):ℤ)-2*(d:ℤ)*(t.erase v).card ≤ _ at h
    dsimp [f] at h
    zify at he hc
    nlinarith

private lemma choose_k {x : ℝ} (hx : 0 < x) :
    ∃ k : ℕ, 0 < k ∧ 2 * (3:ℝ)^(1+x) ≤ (k:ℝ)^x := by
  have h := ((tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * (3:ℝ)^(1+x))
  exact ((eventually_gt_atTop 0).and h).exists

/-- A near-regular extremal estimate transfers to an estimate for arbitrary
hosts. The constant `K` in the near-regularity test may depend on `x`. -/
theorem bigO_of_regular {W : Type} (H : SimpleGraph W) {x : ℝ} (hx : 0 < x)
    (hreg : ∀ K : ℕ, 0 < K → ∃ C : ℝ,
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
        0 < D → (∀ v, D ≤ G.degree v) → (∀ v, G.degree v ≤ K*D) →
        H.Free G → (D:ℝ) ≤ C * (Fintype.card V:ℝ)^x) :
    (fun n : ℕ => (extremalNumber n H:ℝ)) =O[atTop] fun n : ℕ => (n:ℝ)^(1+x) := by
  classical
  obtain ⟨k,hk,hkx⟩ := choose_k hx
  obtain ⟨C,hC⟩ := hreg (16*k) (by positivity)
  let C' : ℝ := max 1 C
  have hc : C ≤ C' := le_max_right ..
  have hc1 : 1 ≤ C' := le_max_left ..
  let B : ℝ := max ((k:ℝ)^2) (16*C')
  have hBk : (k:ℝ)^2 ≤ B := le_max_left ..
  have hBc : 16*C' ≤ B := le_max_right ..
  have hB : 0 ≤ B := (sq_nonneg _).trans hBk
  apply IsBigO.of_bound B
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nth_rw 1 [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg H (by positivity)).mpr
  intro G _ hfree
  by_contra! hlarge
  let dens (t : Finset (Fin n)) : ℝ := (arcs G t:ℝ) / (t.card:ℝ)^(1+x)
  obtain ⟨s,_,hs⟩ := exists_max_image univ dens univ_nonempty
  let M := dens s
  let a := arcs G s
  let m := s.card
  have htM : ∀ t, dens t ≤ M := fun t => hs t (mem_univ _)
  have hMB : B < M := by
    apply lt_of_lt_of_le _ (htM univ)
    dsimp [dens]
    rw [arcs_univ,Fintype.card_fin]
    apply (lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n from hn)) _)).mpr
    push_cast
    linarith [show 0 ≤ (G.edgeFinset.card:ℝ) by positivity]
  have hM : 0 < M := hB.trans_lt hMB
  have hm : 0 < m := by
    by_contra! hh
    have : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
    simp [M,dens,this,arcs,arcSet] at hM
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hpow1 {u : ℕ} (hu : 0<u) : 1 ≤ (u:ℝ)^x :=
    Real.one_le_rpow (by exact_mod_cast hu) hx.le
  have htight : (a:ℝ) = M * (m:ℝ)^(1+x) := by
    exact (div_mul_cancel₀ (a:ℝ) (Real.rpow_pos_of_pos hm' _).ne').symm
  have hkSm : k ≤ m := by
    by_contra! hh
    have he : (a:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast arcs_le_square G s
    have h1 : 1 ≤ (m:ℝ)^(1+x) := Real.one_le_rpow (by exact_mod_cast hm) (by linarith)
    have h2 : (m:ℝ)^2 ≤ (k:ℝ)^2 := pow_le_pow_left₀ hm'.le (Nat.cast_le.mpr hh.le) _
    nlinarith [mul_le_mul_of_nonneg_left h1 hM.le]
  have hbnd (t : Finset (Fin n)) : (arcs G t:ℝ) ≤ M * (t.card:ℝ)^(1+x) := by
    rcases eq_empty_or_nonempty t with rfl|ht
    · simp [arcs,arcSet]; exact mul_nonneg hM.le (Real.rpow_nonneg (le_refl 0) _)
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast card_pos.mpr ht) _)).mp (htM t)
  have hsize : 16*m ≤ a := by
    rw [Real.rpow_add hm',Real.rpow_one] at htight
    exact_mod_cast (show (16:ℝ)*m ≤ a by
      nlinarith [mul_le_mul_of_nonneg_left (hpow1 hm) (mul_nonneg hM.le hm'.le),
        mul_le_mul_of_nonneg_right (show (16:ℝ) ≤ M by linarith) hm'.le])
  have ha : 0 < a := by omega
  obtain ⟨U,hUs,hU,hu⟩ := bigBlock G s hk hkSm hx hM.le hkx ha htight hbnd
  let d := a / (8*m)
  have hm8 : 0 < 8*m := by omega
  have hdpos : 0 < d := Nat.div_pos (by omega) hm8
  have hdlo : 8*m*d ≤ a := by simpa [d,mul_comm] using Nat.div_mul_le_self a (8*m)
  have hdhi : a ≤ 16*m*d := by
    have ha' := Nat.lt_mul_div_succ a hm8
    change a < 8*m*(d+1) at ha'
    nlinarith [Nat.one_le_iff_ne_zero.mpr hdpos.ne']
  have hUm : U.card ≤ m := card_le_card hUs
  have htrim : 2*d*U.card < arcs G U := by
    change a ≤ 2*arcs G U at hU
    nlinarith [Nat.mul_le_mul_left (2*d) hUm]
  obtain ⟨t,ht,htu,hmin⟩ := trim G U htrim
  have : Nonempty ↥t := ht.to_subtype
  let G' := G.induce (t : Set (Fin n))
  have hmin' (v : ↥t) : d ≤ G'.degree v := by rw [valence_degree]; exact hmin v v.property
  have hmax' (v : ↥t) : G'.degree v ≤ (16*k)*d := by
    rw [valence_degree]
    apply Nat.le_of_mul_le_mul_left (c := m) _ hm
    have h1 := hu v (htu v.property)
    change m * valence G s v.val ≤ k*a at h1
    have h2 := Nat.mul_le_mul_left m (valence_mono G (htu.trans hUs) v.val)
    nlinarith [Nat.mul_le_mul_left k hdhi]
  have hf' : H.Free G' := fun h => hfree (h.trans ⟨(Embedding.induce _).toCopy⟩)
  have hbound := hC ↥t G' d hdpos hmin' hmax' hf'
  rw [Fintype.card_coe] at hbound
  have htm : t.card ≤ m := card_le_card (htu.trans hUs)
  have hbound' : (d:ℝ) ≤ C'*(m:ℝ)^x := calc
    _ ≤ _ := hbound
    _ ≤ C'*(t.card:ℝ)^x := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr htm) hx.le) (zero_le_one.trans hc1)
  have hfinal : (a:ℝ) ≤ (16*m)*(d:ℝ) := by exact_mod_cast hdhi
  rw [Real.rpow_add hm', Real.rpow_one] at htight
  nlinarith [mul_le_mul_of_nonneg_left hbound' (mul_nonneg (by norm_num : 0≤(16:ℝ)) hm'.le),
    mul_lt_mul_of_pos_right (hBc.trans_lt hMB) (mul_pos hm' (Real.rpow_pos_of_pos hm' x))]

end Erdos571.Regular
