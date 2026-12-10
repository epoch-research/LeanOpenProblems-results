import Submission.RegBasics
import Submission.Averaging
import Submission.RegTrim

/-! # A quantitative almost-regular bipartite host reduction -/

noncomputable section
open scoped Classical

namespace Erdos571.Regularization
open Finset SimpleGraph

private abbrev Bundle (n : ℕ) := Σ k : Fin (n+1), SimpleGraph (Fin k.val)

private def ed {V : Type} [Fintype V] (H : SimpleGraph V) : ℝ := H.edgeFinset.card
private def density {V : Type} [Fintype V] (H : SimpleGraph V) (p : ℝ) := ed H / (Fintype.card V : ℝ)^p

private lemma find_density_max {p : ℝ} (hp : 0 < p) {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), H ⊑ G ∧ density G p ≤ density H p ∧
      ∀ {V : Type} [Fintype V] (J : SimpleGraph V), J ⊑ G → ed J ≤ density H p * (Fintype.card V : ℝ)^p := by
  let F : Finset (Bundle n) := univ.filter fun z ↦ z.2 ⊑ G
  let z : Bundle n := ⟨⟨n,by omega⟩,G⟩
  have hz : z ∈ F := by simpa [F,z] using IsContained.refl G
  obtain ⟨t,ht,hm⟩ := exists_max_image F (fun w ↦ density w.2 p) ⟨z,hz⟩
  refine ⟨t.1,t.2,(mem_filter.mp ht).2,hm z hz,?_⟩
  intro V _ J hJG
  have hcard : Fintype.card V ≤ n := by
    obtain ⟨f⟩ := hJG
    simpa using Fintype.card_le_of_injective _ f.injective
  let e := J.overFinIso rfl
  let z' : Bundle n := ⟨⟨Fintype.card V,by omega⟩,J.overFin rfl⟩
  have hzg : z'.2 ⊑ G := (show z'.2 ⊑ J from ⟨e.symm.toCopy⟩).trans hJG
  have hx := hm z' (by simp [F,hzg])
  have he : ed J = ed z'.2 := by dsimp [ed,z']; exact_mod_cast e.card_edgeFinset_eq
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have hbot : J = ⊥ := Subsingleton.elim _ _
    simp [ed,hbot,Real.zero_rpow hp.ne']
  | inr hV =>
    have hpos : 0 < (Fintype.card V : ℝ)^p := by positivity
    apply (div_le_iff₀ hpos).mp
    rwa [he, ← (Fintype.card_fin (Fintype.card V))]

private lemma div_nat_div_le_twice (n t : ℕ) (ht : 1 ≤ t) (htn : t ≤ n) :
    (n : ℝ) / (n / t : ℕ) ≤ 2 * t := by
  have ht' : 0 < t := by omega
  have hk : 0 < n / t := Nat.div_pos htn ht'
  have h₁ := Nat.mod_lt n ht'
  have h₂ := Nat.mod_add_div n t
  have h₃ : t ≤ t * (n / t) := Nat.le_mul_of_pos_right t hk
  apply (div_le_iff₀ (show (0 : ℝ) < (n / t : ℕ) by exact_mod_cast hk)).2
  exact_mod_cast (show n ≤ 2 * t * (n / t) by nlinarith)

private lemma two_ed_div_le_sixteen (n t : ℕ) (ht : 1 ≤ t) (htn : t ≤ n) (ed : ℝ) (hed : 0 ≤ ed) :
    2 * ed / (n / t : ℕ) ≤ (16 * t) * (ed / (4 * n)) := by
  have hn : 0 < n := by omega
  have hk : 0 < n / t := Nat.div_pos htn (by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < (n / t : ℕ) := by exact_mod_cast hk
  have hl := (div_le_iff₀ hk').mp (div_nat_div_le_twice n t ht htn)
  field_simp
  nlinarith [mul_nonneg hed (sub_nonneg.mpr hl)]

/-- Truncation near a normalized-density maximum. -/
private lemma trim_sparse {m k : ℕ} (H : SimpleGraph (Fin m)) {p : ℝ} (hp : 0 ≤ p)
    (hk : 0 < k) (hkm : k ≤ m) (hs : 4*((m:ℝ)/k)*(2*k)^p ≤ (m:ℝ)^p)
    (hlocal : ∀ (s : Finset (Fin m)), ed (H.induce (s : Set (Fin m))) ≤ density H p * (#s : ℝ)^p)
    (htrim : ∃ S : Finset (Fin m), #S ≤ k ∧ ∀ x ∉ S, (H.degree x : ℝ) ≤ 2*ed H/k) :
    ∃ U : Finset (Fin m), ed H / 2 ≤ ed (H.induce (U : Set (Fin m))) ∧
      ∀ u : U, ((H.induce (U : Set (Fin m))).degree u : ℝ) ≤ 2*ed H/k := by
  have hq0 : 0 ≤ density H p := by unfold density ed; positivity
  have hm : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hk hkm)
  obtain ⟨S,hS,hdeg⟩ := htrim
  obtain ⟨T,hT,hw⟩ := Erdos571.exists_subset_capture_darts H S hk (by simpa using hkm)
  have hst : (#(S ∪ T) : ℝ) ≤ 2*k := by
    exact_mod_cast (Finset.card_union_le S T).trans (by omega)
  have hE := (hlocal (S ∪ T)).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hst hp) hq0
  rw [Fintype.card_fin] at hw
  have hsum : 2*(∑ v ∈ S, (H.degree v : ℝ)) ≤ ed H := by
    calc
      _ ≤ 2 * (((m:ℝ)/k) * 2 * (density H p * (2*k)^p)) := by
        gcongr; exact hw.trans (mul_le_mul_of_nonneg_left hE (by positivity))
      _ = density H p * (4*((m:ℝ)/k)*(2*k)^p) := by ring
      _ ≤ density H p * (m:ℝ)^p := mul_le_mul_of_nonneg_left hs hq0
      _ = _ := by simp [density,(Real.rpow_pos_of_pos hm p).ne']
  have hc : ed H ≤ ed (H.induce ((↑Sᶜ) : Set (Fin m))) + ∑ v ∈ S, (H.degree v : ℝ) := by
    unfold ed
    exact_mod_cast card_edges_le_induce_compl_add_degrees H S
  refine ⟨Sᶜ,by linarith,?_⟩
  intro u
  exact (show ((H.induce (↑Sᶜ : Set (Fin m))).degree u : ℝ) ≤ H.degree u.val by
    exact_mod_cast ((Copy.induce H (↑Sᶜ : Set (Fin m))).degree_le u)).trans
    (hdeg _ (Finset.mem_compl.mp u.prop))

private lemma reg_of_t {β : ℝ} (hβ : 0 < β) (t : ℕ) (ht : 1 ≤ t)
    (hs : ∀ m : ℕ, t ≤ m → 4*((m:ℝ)/(m/t : ℕ))*(2*(m/t : ℕ) : ℝ)^(1+β) ≤ (m:ℝ)^(1+β))
    (C : ℝ) (hC : 0 < C) (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : (2*(4*C+t)) * (n:ℝ)^(1+β) < (G.edgeFinset.card : ℝ)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), 0 < m ∧ H ⊑ G ∧ H.IsBipartite ∧
      (∀ u, C * (m : ℝ)^β ≤ (H.degree u : ℝ)) ∧
      ∀ u v, (H.degree u : ℝ) ≤ (16*t : ℝ) * H.degree v := by
  let p := 1+β
  have hp : 0 < p := by dsimp [p]; linarith
  obtain ⟨s,hb,hcut⟩ := exists_cut_half G
  let B := G.between (s : Set (Fin n)) (s : Set (Fin n))ᶜ
  have hbn : (4*C+t)*(n:ℝ)^p < ed B := by
    have : (G.edgeFinset.card : ℝ) ≤ 2 * ed B := by
      dsimp [ed,B]
      exact_mod_cast (by convert! hcut : _ ≤ 2 * _)
    change (2*(4*C+t))*(n:ℝ)^p < _ at hG; linarith
  have hn : 0 < n := by
    by_contra! h; have hn0 : n=0 := by omega
    have hcard : B.edgeFinset.card ≤ n ^ 2 := by
      simpa using B.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)
    have hnz : (n:ℝ)^p = 0 := by simp [hn0,Real.zero_rpow hp.ne']
    rw [hnz, mul_zero] at hbn
    have h0 : n^2 = 0 := by simp [hn0]
    have hc : #B.edgeFinset = 0 := by omega
    have he : ed B = 0 := by unfold ed; exact_mod_cast (by convert! hc : _ = 0)
    linarith
  have hbn' : 4*C+t < density B p := by dsimp [density]; simp only [Fintype.card_fin]; exact (lt_div_iff₀ (by positivity)).mpr hbn
  obtain ⟨m,H,hHB,hbest,hmax⟩ := find_density_max hp B
  have hden : 4*C + t < density H p := hbn'.trans_le hbest
  have hm : 0 < m := by
    by_contra! ht0; have hz : m=0 := by omega
    have hz' : (m:ℝ)^p = 0 := by simp [hz,Real.zero_rpow hp.ne']
    simp only [density,Fintype.card_fin,hz',div_zero] at hden
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ)^p := Real.rpow_pos_of_pos hm' _
  have hbound : (4*C + t) * (m:ℝ)^p < ed H := by
    simp only [density,Fintype.card_fin] at hden
    exact (lt_div_iff₀ hmp).mp hden
  have hed : 0 < ed H := by linarith [mul_pos (show (0:ℝ) < 4*C+t by positivity) hmp]
  have htm : t ≤ m := by
    have hle : ed H ≤ (m:ℝ)^2 := by
      dsimp [ed]; exact_mod_cast (by simpa using H.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _) : H.edgeFinset.card ≤ m^2)
    have hmp' : (m:ℝ) ≤ (m:ℝ)^p := Real.self_le_rpow_of_one_le (by exact_mod_cast hm) (by dsimp [p]; linarith)
    have h : (t:ℝ)*m < (m:ℝ)^2 := lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmp' (Nat.cast_nonneg t)) (by nlinarith [mul_pos hC hmp] : (t:ℝ)*m^p < ed H)) hle
    rw [sq, mul_lt_mul_iff_left₀ hm'] at h
    exact_mod_cast h.le
  let k := m/t
  have hk : 0 < k := Nat.div_pos htm (by omega)
  have hkm : k ≤ m := Nat.div_le_self _ _
  obtain ⟨U,hEU,hdu⟩ := trim_sparse H hp.le hk hkm (hs m htm) (fun S ↦ by
    simpa using hmax (H.induce (S : Set (Fin m))) (IsContained.trans ⟨Copy.induce H _⟩ hHB))
    (exists_finset_degree_le H k hk)
  let J := H.induce (U : Set (Fin m))
  let δ := ed H / (4*m)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hum : #U ≤ m := by simpa using U.card_le_univ
  have hδ : δ * Fintype.card U < ed J := by
    calc
      _ ≤ δ * m := mul_le_mul_of_nonneg_left (by exact_mod_cast (Fintype.card_coe U).trans_le hum) hδpos.le
      _ = ed H / 4 := by dsimp [δ]; field_simp
      _ < ed H / 2 := by linarith
      _ ≤ _ := hEU
  obtain ⟨T,hT,hdT⟩ := exists_nonempty_induce_all_degree_gt J δ hδ
  let J' := J.induce (T : Set U)
  let f := J'.overFinIso (n := #T) (Fintype.card_coe T)
  let R := J'.overFin (n := #T) (Fintype.card_coe T)
  have hRJ' : R ⊑ J' := ⟨f.symm.toCopy⟩
  have hRB : R ⊑ B := ((hRJ'.trans ⟨Copy.induce J _⟩).trans ⟨Copy.induce H _⟩).trans hHB
  have hR : R ⊑ G := hRB.trans (.of_le between_le)
  refine ⟨#T,R,Finset.card_pos.mpr hT,hR,Colorable.of_hom hRB.some.toHom hb,?_,?_⟩
  · intro u
    obtain ⟨w,rfl⟩ := f.surjective u
    have hdeg : R.degree (f w) = J'.degree w := f.degree_eq w
    rw [hdeg]
    apply le_trans _ (hdT w).le
    have htm' : #T ≤ m := (by simpa using T.card_le_univ : #T ≤ #U).trans hum
    have hCb : C*(m:ℝ)^β ≤ δ := by
      apply (le_div_iff₀ (by positivity : 0 < 4*(m:ℝ))).mpr
      dsimp [p] at hbound
      rw [Real.rpow_add hm',Real.rpow_one] at hbound
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (mul_nonneg hm'.le (Real.rpow_nonneg hm'.le β))]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast htm') hβ.le) hC.le).trans hCb
  · intro u v
    obtain ⟨w,rfl⟩ := f.surjective u; obtain ⟨z,rfl⟩ := f.surjective v
    change (R.degree (f w) : ℝ) ≤ _ * R.degree (f z)
    rw [f.degree_eq w, f.degree_eq z]
    have hle : (J'.degree w : ℝ) ≤ J.degree w.val := by exact_mod_cast ((Copy.induce J (T : Set U)).degree_le w)
    exact ((hle.trans (hdu _)).trans <| two_ed_div_le_sixteen m t ht htm _ hed.le).trans
      <| mul_le_mul_of_nonneg_left (hdT _).le (by positivity)

private lemma choose_t {β : ℝ} (hβ : 0 < β) : ∃ t : ℕ, 1 ≤ t ∧
    ∀ m : ℕ, t ≤ m → 4*((m:ℝ)/(m/t : ℕ))*(2*(m/t : ℕ) : ℝ)^(1+β) ≤ (m:ℝ)^(1+β) := by
  let c : ℝ := 8*(2:ℝ)^β
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨t,ht⟩ := exists_nat_gt (c^(1/β)+1)
  have ht1 : 1 ≤ t := by
    have ht0 : (0 : ℝ) < t := lt_trans (by positivity) ht
    exact_mod_cast ht0
  have htb : c ≤ (t:ℝ)^β := by
    calc
      c = (c^(1/β))^β := by rw [← Real.rpow_mul hc.le]; simp [hβ.ne']
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
  refine ⟨t,ht1,?_⟩
  intro m htm
  let k := m / t
  have hk : (0:ℝ) < k := by exact_mod_cast Nat.div_pos htm (lt_of_lt_of_le Nat.zero_lt_one ht1)
  have hm : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (show 0 < t by omega) htm)
  have htk : (t:ℝ)*k ≤ m := by exact_mod_cast (by rw [mul_comm]; exact Nat.div_mul_le_self _ _ : t*k ≤ m)
  have hkp : c*(k:ℝ)^β ≤ (m:ℝ)^β := by
    calc
      _ ≤ (t:ℝ)^β*k^β := by gcongr
      _ = ((t:ℝ)*k)^β := (Real.mul_rpow (by positivity) hk.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) htk hβ.le
  change 4*((m:ℝ)/k)*(2*(k : ℝ))^(1+β) ≤ _
  rw [Real.rpow_add (by positivity),Real.rpow_one,Real.mul_rpow (by norm_num) hk.le,
    Real.rpow_add hm,Real.rpow_one]
  calc
    _ = (m:ℝ)*(c*(k:ℝ)^β) := by dsimp [c]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkp hm.le

/-- For every positive excess exponent, counterexamples reduce to bipartite hosts
of polynomial minimum degree with bounded maximum/minimum degree ratio. -/
theorem regularize (β : ℝ) (hβ : 0 < β) (_hβ' : β < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ C : ℝ, 0 < C → ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), A * (n:ℝ)^(1+β) < (G.edgeFinset.card : ℝ) →
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)), 0 < m ∧ H ⊑ G ∧ H.IsBipartite ∧
          (∀ u, C * (m : ℝ)^β ≤ (H.degree u : ℝ)) ∧
          ∀ u v, (H.degree u : ℝ) ≤ K * H.degree v := by
  obtain ⟨t,ht,hs⟩ := choose_t hβ
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  exact ⟨16*t,by positivity,fun C hC ↦ ⟨2*(4*C+t),by positivity,reg_of_t hβ t ht hs C hC⟩⟩

end Erdos571.Regularization
