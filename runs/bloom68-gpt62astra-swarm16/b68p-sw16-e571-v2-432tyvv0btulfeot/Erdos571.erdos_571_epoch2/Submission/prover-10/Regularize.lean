import FormalConjecturesUtil

/-! An elementary almost-regular reduction for upper estimates on extremal numbers. -/

noncomputable section

open Finset SimpleGraph
open scoped BigOperators

namespace Erdos571.Reg

variable {V : Type*}

private lemma top_sum (s : Finset V) (k : ℕ) (hk : k ≤ s.card) (f : V → ℝ) :
    ∃ b ⊆ s, b.card = k ∧ (k : ℝ) * (∑ i ∈ s, f i) ≤
      (s.card : ℝ) * (∑ i ∈ b, f i) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : k = s.card
    · exact ⟨s, by rfl, he.symm, by rw [he]⟩
    have hlt : k < s.card := lt_of_le_of_ne hk he
    have hs : s.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
    obtain ⟨v, hvs, hmin⟩ := Finset.exists_min_image s f hs
    have hmin' : (s.card : ℝ) * f v ≤ ∑ i ∈ s, f i := by
      calc _ = ∑ _ ∈ s, f v := by simp
           _ ≤ _ := Finset.sum_le_sum fun i hi => hmin i hi
    have hcard := Finset.card_erase_add_one hvs
    have hcard' : ((s.erase v).card : ℝ) + 1 = (s.card : ℝ) := by exact_mod_cast hcard
    have hsum := Finset.sum_erase_add (f := f) s hvs
    have hks' : k ≤ (s.erase v).card := by omega
    obtain ⟨b, hbs, hbk, hb⟩ := ih (s.erase v) (Finset.erase_ssubset hvs) hks'
    refine ⟨b, hbs.trans (Finset.erase_subset _ _), hbk, ?_⟩
    by_cases hz : (s.erase v).card = 0
    · have : k = 0 := by omega
      simp_all
    have hpos : (0 : ℝ) < (s.erase v).card := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply le_of_mul_le_mul_left (a := ((s.erase v).card : ℝ)) _ hpos
    calc
      _ ≤ (s.card : ℝ) * ((k : ℝ) * ∑ i ∈ s.erase v, f i) := by
        have hsmall : ((s.erase v).card : ℝ) * (∑ i ∈ s, f i) ≤
            (s.card : ℝ) * (∑ i ∈ s.erase v, f i) := by
          rw [← hcard', ← hsum] at hmin' ⊢
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (k : ℝ) by positivity)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (s.card : ℝ) by positivity)]

private def wt (G : SimpleGraph V) (u v : V) : ℝ :=
  open Classical in if G.Adj u v then 1 else 0

private lemma wt_nonneg (G : SimpleGraph V) (u v : V) : 0 ≤ wt G u v := by
  classical
  unfold wt
  split <;> norm_num

private lemma wt_symm (G : SimpleGraph V) (u v : V) : wt G u v = wt G v u := by
  classical
  simp [wt, G.adj_comm u v]

private lemma wt_diag (G : SimpleGraph V) (u : V) : wt G u u = 0 := by simp [wt]

private def degS (G : SimpleGraph V) (u : V) (s : Finset V) : ℝ := ∑ v ∈ s, wt G u v

private def mass (G : SimpleGraph V) (s t : Finset V) : ℝ := ∑ u ∈ s, degS G u t

private lemma degS_nonneg (G : SimpleGraph V) (u : V) (s : Finset V) : 0 ≤ degS G u s :=
  Finset.sum_nonneg fun v _ => wt_nonneg G u v

private lemma mass_nonneg (G : SimpleGraph V) (s t : Finset V) : 0 ≤ mass G s t :=
  Finset.sum_nonneg fun u _ => degS_nonneg G u t

private lemma mass_symm (G : SimpleGraph V) (s t : Finset V) : mass G s t = mass G t s := by
  unfold mass degS
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  exact Finset.sum_congr rfl (fun u _ => wt_symm G u v)

private lemma degS_mono (G : SimpleGraph V) (u : V) {s t : Finset V} (h : s ⊆ t) :
    degS G u s ≤ degS G u t := Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => wt_nonneg ..)

private lemma mass_mono (G : SimpleGraph V) {s t a b : Finset V} (h : s ⊆ a) (h' : t ⊆ b) :
    mass G s t ≤ mass G a b :=
  (Finset.sum_le_sum fun u _ => degS_mono G u h').trans
    (Finset.sum_le_sum_of_subset_of_nonneg h fun u _ _ => degS_nonneg G u b)

private lemma mass_sdiff [DecidableEq V] (G : SimpleGraph V) {a s b : Finset V} (h : a ⊆ s) :
    mass G (s \ a) b + mass G a b = mass G s b := Finset.sum_sdiff h

private lemma mass_sdiff_diag [DecidableEq V] (G : SimpleGraph V) {a s : Finset V} (h : a ⊆ s) :
    mass G s s - 2 * mass G a s ≤ mass G (s \ a) (s \ a) := by
  have h1 := mass_sdiff (b := s) G h
  have h2 := mass_sdiff (b := s \ a) G h
  rw [mass_symm G s (s \ a)] at h2
  linarith [mass_mono G (show a ⊆ a from fun _ h => h) (Finset.sdiff_subset (t := a) (s := s))]

private lemma mass_erase [DecidableEq V] (G : SimpleGraph V) {t : Finset V} {u : V} (h : u ∈ t) :
    mass G (t.erase u) (t.erase u) = mass G t t - 2 * degS G u t := by
  have h1 : mass G (t.erase u) t + degS G u t = mass G t t := Finset.sum_erase_add _ _ h
  have h2 : mass G (t.erase u) (t.erase u) + degS G u (t.erase u) = mass G t (t.erase u) :=
    Finset.sum_erase_add _ _ h
  have h3 : degS G u (t.erase u) + wt G u u = degS G u t := Finset.sum_erase_add _ _ h
  rw [wt_diag] at h3
  rw [mass_symm G t (t.erase u)] at h2
  linarith


private def normalized (G : SimpleGraph V) (s : Finset V) (ε : ℝ) : ℝ :=
  mass G s s / (s.card : ℝ) ^ (1 + ε)

private lemma card_pos_of_mass (G : SimpleGraph V) {s t : Finset V} (h : 0 < mass G s t) :
    0 < s.card := by
  by_contra! hn
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)] at h
  simp [mass] at h

private lemma mass_pos_of_normalized (G : SimpleGraph V) {s : Finset V} {ε : ℝ}
    (h : 0 < normalized G s ε) : 0 < mass G s s := by
  by_contra! hn
  have := le_antisymm hn (mass_nonneg G s s)
  simp [normalized, this] at h

private lemma high_mass_small (G : SimpleGraph V) (s : Finset V) {ε μ : ℝ} (hε : 0 < ε)
    (hμ : 0 < μ) (hμ' : (2 * μ) ^ ε ≤ (8:ℝ)⁻¹)
    (hM : 0 < mass G s s) (hbest : ∀ t ⊆ s, normalized G t ε ≤ normalized G s ε) :
    (open Classical in
      mass G (s.filter (fun u => mass G s s / (s.card : ℝ) / μ < degS G u s)) s ≤ mass G s s / 4) := by
  classical
  let n := (s.card : ℝ)
  let M := mass G s s
  let D := M / n
  let a := s.filter (fun u => D / μ < degS G u s)
  change mass G a s ≤ M / 4
  have hn : 0 < n := by dsimp [n]; exact_mod_cast card_pos_of_mass G hM
  have hD : 0 < D := div_pos hM hn
  have hnD : n * D = M := by dsimp [D]; field_simp
  have ha : a ⊆ s := Finset.filter_subset ..
  have hbound : (a.card : ℝ) * (D / μ) ≤ M := calc
    _ = ∑ _ ∈ a, D / μ := by simp
    _ ≤ mass G a s := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)
    _ ≤ M := mass_mono G ha (fun _ h => h)
  have had : (a.card : ℝ) ≤ μ * n := by
    have h := (div_le_iff₀ hμ).mp (show (a.card : ℝ) * D / μ ≤ M by simpa [mul_div_assoc] using hbound)
    apply le_of_mul_le_mul_right (a := D) _ hD
    nlinarith [congrArg (μ * ·) hnD]
  by_contra! hbad
  have hA : 0 < mass G a s := lt_trans (by dsimp [M]; positivity) hbad
  have hapos : (0 : ℝ) < a.card := by exact_mod_cast card_pos_of_mass G hA
  obtain ⟨b, hb, hbcard, hB⟩ := top_sum s a.card (Finset.card_le_card ha) (fun u => degS G u a)
  change (a.card : ℝ) * mass G s a ≤ n * mass G b a at hB
  rw [mass_symm G s a, mass_symm G b a] at hB
  let t := a ∪ b
  have ht : t ⊆ s := Finset.union_subset ha hb
  have hta : a ⊆ t := Finset.subset_union_left
  have htb : b ⊆ t := Finset.subset_union_right
  have htpos : (0 : ℝ) < t.card := hapos.trans_le (by exact_mod_cast Finset.card_le_card hta)
  have htcardN : t.card ≤ 2 * a.card := by
    calc _ ≤ a.card + b.card := Finset.card_union_le ..
         _ = _ := by omega
  have htcard : (t.card : ℝ) ≤ 2 * a.card := by exact_mod_cast htcardN
  have htnonneg : 0 ≤ (t.card : ℝ) := by positivity
  have htbound : (t.card : ℝ) / n ≤ 2 * μ := by
    apply (div_le_iff₀ hn).2
    linarith
  have htpow := Real.rpow_le_rpow (div_nonneg htnonneg hn.le) htbound hε.le
  have htbest := hbest t ht
  change mass G t t / (t.card : ℝ)^(1+ε) ≤ M / n^(1+ε) at htbest
  have hM' : 0 ≤ M := hM.le
  have htbest' : mass G t t ≤ M * ((t.card : ℝ)/n)^(1+ε) := by
    rw [Real.div_rpow htnonneg hn.le]
    calc
      _ ≤ _ := (div_le_iff₀ (Real.rpow_pos_of_pos htpos _)).mp htbest
      _ = _ := by ring
  rw [Real.rpow_add (div_pos htpos hn), Real.rpow_one] at htbest'
  have htbest'' : mass G t t ≤ M * ((t.card : ℝ)/n) / 8 := by
    calc _ ≤ _ := htbest'
         _ ≤ M * ((t.card : ℝ)/n * (8:ℝ)⁻¹) :=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htpow.trans hμ') (by positivity)) hM'
         _ = _ := by ring
  have hineq := (le_div_iff₀ (show 0 < 8*n by positivity)).mp
    (show mass G t t ≤ M * (t.card : ℝ) / (8*n) by simpa only [div_mul_eq_div_div, div_mul_eq_mul_div, mul_div_assoc, mul_comm 8 n] using htbest'')
  have hAB := (mass_mono G hta htb)
  nlinarith [mul_le_mul_of_nonneg_left hAB hn.le, mul_le_mul_of_nonneg_left htcard hM',
    mul_lt_mul_of_pos_left hbad hapos]


private lemma regular_core (G : SimpleGraph V) {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hμ' : (2 * μ) ^ ε ≤ (8:ℝ)⁻¹) (s : Finset V) (hM : 0 < mass G s s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∃ d > (0 : ℝ),
      normalized G s ε * (t.card : ℝ)^ε ≤ 8 * d ∧
      ∀ u ∈ t, d ≤ degS G u t ∧ degS G u t ≤ (8 / μ) * d := by
  classical
  obtain ⟨a, hamem, hmax⟩ := Finset.exists_max_image s.powerset (fun a => normalized G a ε)
    ⟨∅, by simp⟩
  have ha : a ⊆ s := Finset.mem_powerset.mp hamem
  have hinit := hmax s (Finset.mem_powerset.mpr (by rfl))
  have hs : (0:ℝ) < s.card := by exact_mod_cast card_pos_of_mass G hM
  have hnorm : 0 < normalized G s ε := div_pos hM (Real.rpow_pos_of_pos hs _)
  have hA := mass_pos_of_normalized G (hnorm.trans_le hinit)
  have hapos : (0:ℝ) < a.card := by exact_mod_cast card_pos_of_mass G hA
  let n := (a.card : ℝ)
  let M := mass G a a
  let D := M / n
  let b := a.filter (fun u => D / μ < degS G u a)
  have hD : 0 < D := div_pos hA hapos
  have hnD : n * D = M := by dsimp [D]; field_simp [show n ≠ 0 from hapos.ne']
  have hb : b ⊆ a := Finset.filter_subset ..
  have hquarter : mass G b a ≤ M / 4 :=
    high_mass_small G a hε hμ hμ' hA (fun t ht => hmax t (Finset.mem_powerset.mpr (ht.trans ha)))
  obtain ⟨t, hmem, hbest⟩ := Finset.exists_max_image (a \ b).powerset
    (fun t => mass G t t - (D/4) * t.card) ⟨∅, by simp⟩
  have hts : t ⊆ a \ b := Finset.mem_powerset.mp hmem
  have hta := hts.trans (Finset.sdiff_subset (t := b) (s := a))
  have htcard : (t.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Finset.card_le_card hta
  have htc : (((a \ b).card : ℕ):ℝ) ≤ n := by
    dsimp [n]; exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (t := b) (s := a))
  have hgood := hbest (a \ b) (Finset.mem_powerset.mpr (by rfl))
  have htpos : 0 < mass G t t - (D/4) * t.card := by
    have hm := mass_sdiff_diag G hb
    change M - 2 * mass G b a ≤ _ at hm
    nlinarith [mul_le_mul_of_nonneg_left htc hD.le]
  have htn : t.Nonempty := by
    by_contra! ht
    simp [ht, mass] at htpos
  refine ⟨t, hta.trans ha, htn, D/8, by positivity, ?_, ?_⟩
  · have hnd : normalized G a ε * (n ^ ε) = D := by
      dsimp [normalized, D, M, n]
      rw [Real.rpow_add hapos, Real.rpow_one]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hapos ε), ne_of_gt hapos]
    have hbound := mul_le_mul hinit (Real.rpow_le_rpow (by positivity) htcard hε.le)
      (by positivity) (hnorm.le.trans hinit)
    linarith
  · intro u hut
    have hdel := hbest (t.erase u) (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hts))
    rw [mass_erase G hut] at hdel
    have hcN := Finset.card_erase_add_one hut
    have hc : ((t.erase u).card : ℝ) + 1 = (t.card : ℝ) := by exact_mod_cast hcN
    have hmu := Finset.mem_sdiff.mp (hts hut)
    have hdeg : degS G u a ≤ D / μ := by simpa [b, hmu.1] using hmu.2
    constructor
    · nlinarith [congrArg (D * ·) hc]
    · calc degS G u t ≤ _ := degS_mono G u hta
           _ ≤ _ := hdeg
           _ = _ := by ring


private def cut (G : SimpleGraph V) (c : V → Fin 2) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u ≠ c v
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

private theorem cut_deg [Fintype V] (G : SimpleGraph V) :
    ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartite ∧ ∀ u : V,
      degS G u univ ≤ 2 * degS B u univ ∧ degS B u univ ≤ degS G u univ := by
  classical
  let C := (univ : Finset (V → Fin 2))
  obtain ⟨c, _, hbest⟩ := Finset.exists_max_image C (fun c => mass (cut G c) univ univ)
    (by simp [C])
  refine ⟨cut G c, fun _ _ h => h.1, ⟨c, fun {_ _} h => h.2⟩, ?_⟩
  intro u
  let c' := Function.update c u (1 - c u)
  let S := (univ : Finset V).erase u
  have hsame : mass (cut G c) S S = mass (cut G c') S S := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hiu := (Finset.mem_erase.mp hi).1
    have hju := (Finset.mem_erase.mp hj).1
    have hc : (cut G c).Adj i j ↔ (cut G c').Adj i j := by
      simp [cut, c', Function.update_of_ne, hiu, hju]
    by_cases hij : (cut G c).Adj i j
    · simp [wt, hij, hc.mp hij]
    · simp [wt, hij, hc.not.mp hij]
  have hsum : degS (cut G c') u univ + degS (cut G c) u univ = degS G u univ := by
    unfold degS
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases huv : v = u
    · subst v; simp [wt_diag]
    · by_cases hadj : G.Adj u v
      · simp only [wt, cut, hadj, true_and, c', Function.update_self,
          Function.update_of_ne huv, if_true]
        generalize c u = i
        generalize c v = j
        fin_cases i <;> fin_cases j <;> norm_num
      · simp [wt, cut, hadj]
  have he := hbest c' (Finset.mem_univ _)
  change mass (cut G c) (univ.erase u) _ = mass (cut G c') (univ.erase u) _ at hsame
  rw [mass_erase _ (Finset.mem_univ u), mass_erase _ (Finset.mem_univ u)] at hsame
  exact ⟨by linarith, by linarith [degS_nonneg (cut G c') u univ]⟩

open Classical in
private lemma degS_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    degS G u univ = (G.degree u : ℝ) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  unfold degS
  calc _ = ∑ v, if G.Adj u v then (1:ℝ) else 0 := by
         apply Finset.sum_congr rfl; intro v _
         by_cases h : G.Adj u v <;> simp [wt,h]
       _ = _ := Finset.sum_boole _ _

open Classical in
private lemma mass_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  simp_rw [mass, degS_univ]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

open Classical in
private lemma degS_induce (G : SimpleGraph V) (t : Finset V) (u : t) :
    degS G u t = ((G.induce (t : Set V)).degree u : ℝ) := by
  rw [← degS_univ]
  symm
  change ∑ v : t, wt G u v = ∑ v ∈ t, wt G u v
  exact Finset.sum_coe_sort t (fun v => wt G u v)


open Classical in
/-- In any finite graph with a positive number of edges, for the prescribed power-law
normalization with exponent `1 + ε`, we can pass to an almost-regular bipartite subgraph
while losing at most a factor `8` in normalized average degree. -/
theorem almostRegularWitness {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ (1 : ℝ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      0 < G.edgeFinset.card → ∃ m > 0, ∃ B : SimpleGraph (Fin m),
      B ⊑ G ∧ B.IsBipartite ∧ ∃ d > (0:ℝ),
      (G.edgeFinset.card : ℝ) / (n : ℝ)^(1+ε) * (m : ℝ)^ε ≤ 8*d ∧
      ∀ v, d ≤ (B.degree v : ℝ) ∧ (B.degree v : ℝ) ≤ K*d := by
  let μ := (8⁻¹ : ℝ) ^ (1 / ε) / 2
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμ' : (2 * μ)^ε ≤ (8:ℝ)⁻¹ := by
    have h : 2 * μ = (8⁻¹ : ℝ) ^ (1 / ε) := by dsimp [μ]; ring
    rw [h, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hε.ne', Real.rpow_one]
  let K := max 1 (16/μ)
  refine ⟨K, le_max_left .., ?_⟩
  intro n G inst he
  have hmass := mass_univ G
  have hM : 0 < mass G univ univ := by rw [hmass]; positivity
  obtain ⟨t, _, hnt, d, hd, hscale, hdegs⟩ := regular_core G hε hμ hμ' univ hM
  set Q := G.induce (t : Set (Fin n))
  obtain ⟨S, hSQ, hbi, hcut⟩ := cut_deg Q
  let e : t ≃ Fin t.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let B := S.map e.toEmbedding
  let g : S ≃g B := SimpleGraph.Iso.map e S
  have hbip : B.IsBipartite := by
    obtain ⟨c⟩ := hbi
    exact ⟨c.comp g.symm.toHom⟩
  have hcp : B ⊑ G := ⟨((Copy.induce G _).comp ((Copy.ofLE S Q hSQ).comp g.symm.toCopy))⟩
  refine ⟨t.card, Finset.card_pos.mpr hnt, B, hcp, hbip, d/2, by positivity, ?_, ?_⟩
  · simp only [normalized, hmass, card_univ, Fintype.card_fin] at hscale
    ring_nf at hscale ⊢
    linarith
  · intro v
    obtain ⟨i, hi⟩ := g.surjective v
    subst v
    rw [g.degree_eq]
    have h1 := hdegs i.val i.property
    have h2 := hcut i
    have hqi : degS Q i univ = degS G i.val t :=
      Finset.sum_coe_sort t (fun v => wt G i v)
    rw [hqi, degS_univ S] at h2
    refine ⟨by linarith [h1.1, h2.1], ?_⟩
    calc (S.degree i : ℝ) ≤ _ := h2.2
         _ ≤ _ := h1.2
         _ = (16/μ) * (d/2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

open Classical Filter in
/-- It suffices to embed a forbidden graph in every sufficiently large-degree
almost-regular bipartite host to obtain the corresponding `IsBigO` estimate. -/
theorem isBigO_of_almostRegular {W : Type*} (H : SimpleGraph W) {ε : ℝ} (hε : 0 < ε)
    (hforce : ∀ K ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ (m : ℕ) (B : SimpleGraph (Fin m)),
      0 < m → B.IsBipartite → ∀ d : ℝ, C * (m : ℝ)^ε < d →
      (∀ v, d ≤ (B.degree v : ℝ) ∧ (B.degree v : ℝ) ≤ K*d) → H ⊑ B) :
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1+ε)) := by
  obtain ⟨K, hK, hreg⟩ := almostRegularWitness hε
  obtain ⟨C, hC, hforce'⟩ := hforce K hK
  apply Asymptotics.IsBigO.of_bound (8 * C)
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro G inst hfree
  by_contra! hbad
  have he : 0 < G.edgeFinset.card := by
    exact_mod_cast (lt_of_le_of_lt (show (0:ℝ) ≤ 8*C*(n : ℝ)^(1+ε) by positivity) hbad)
  obtain ⟨m, hm, B, hBG, hB, d, hd, hsc, hdeg⟩ := hreg n G he
  apply hfree
  refine (hforce' m B hm hB d ?_ hdeg).trans hBG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp := Real.rpow_pos_of_pos hm' ε
  have hlarge := (lt_div_iff₀ (Real.rpow_pos_of_pos hn' (1+ε))).2 hbad
  nlinarith [mul_lt_mul_of_pos_right hlarge hp]

end Erdos571.Reg
