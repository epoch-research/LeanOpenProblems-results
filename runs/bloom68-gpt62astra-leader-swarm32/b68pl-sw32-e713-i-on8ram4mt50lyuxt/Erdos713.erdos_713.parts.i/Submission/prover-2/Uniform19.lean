import FormalConjecturesUtil
/-! # Uniform sparse control of high-degree vertices from an extremal power law -/

open Filter SimpleGraph Finset Asymptotics
open scoped Classical Topology

namespace Erdos713.Uniform

private lemma cut_block_bound {V A : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {H : SimpleGraph A} (hf : H.Free G) (U S : Finset V) {m : ℕ}
    (hc : (U ∪ S).card ≤ m) (hn : m ≤ Fintype.card V) :
    ∑ u ∈ U, (G.neighborFinset u ∩ S).card ≤ 2 * extremalNumber m H := by
  classical
  obtain ⟨W, hW, _, hcard⟩ := Finset.exists_subsuperset_card_eq
    (t := (univ : Finset V)) (subset_univ (U ∪ S)) hc (by simpa using hn)
  have hU : U ⊆ W := subset_union_left.trans hW
  have hS : S ⊆ W := subset_union_right.trans hW
  have hfW : H.Free (G.induce (W : Set V)) := fun h ↦ hf (h.trans ⟨Copy.induce G W⟩)
  have hbd := card_edgeFinset_le_extremalNumber hfW
  have hcW : Fintype.card (↑(W : Set V)) = m := by simpa using hcard
  rw [hcW] at hbd
  calc ∑ u ∈ U, (G.neighborFinset u ∩ S).card
      ≤ ∑ u ∈ W, (G.neighborFinset u ∩ S).card :=
        sum_le_sum_of_subset_of_nonneg hU (by intros; omega)
    _ ≤ ∑ u ∈ W, (G.neighborFinset u ∩ W).card :=
        sum_le_sum fun _ _ ↦ card_le_card (inter_subset_inter_left hS)
    _ = ∑ u : (W : Set V), (G.induce (W : Set V)).degree u := by
        rw [sum_subtype W (by exact fun _ ↦ Iff.rfl)]
        congr 1; funext u
        have := congrArg card (map_neighborFinset_induce (G := G) (s := (W : Set V)) u)
        simp only [Finset.card_map, Finset.toFinset_coe] at this
        convert! this.symm using 2
        simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
        congr 1; ext; simp
    _ = 2 * ((G.induce (W : Set V)).edgeFinset).card := sum_degrees_eq_twice_card_edges _
    _ ≤ _ := Nat.mul_le_mul_left _ hbd

/-- Decompose the ambient vertices into `K` slices. Every pair of a small test set
and a slice lives in an induced graph on at most `2 (n/K+1)` vertices. -/
theorem degree_mass_partition {A : Type*} {H : SimpleGraph A} {n K : ℕ}
    (hK : 0 < K) (hn : 2*(n/K + 1) ≤ n) {G : SimpleGraph (Fin n)} (hf : H.Free G)
    (U : Finset (Fin n)) (hu : U.card ≤ n/K + 1) :
    ∑ v ∈ U, G.degree v ≤ (2*K)*extremalNumber (2*(n/K+1)) H := by
  classical
  let lab (v : Fin n) : Fin K := ⟨v.val % K, Nat.mod_lt _ hK⟩
  let block (i : Fin K) : Finset (Fin n) := univ.filter (fun v ↦ lab v = i)
  have hsz (i : Fin K) : (block i).card ≤ n/K + 1 := by
    rw [← Fintype.card_coe, ← Fintype.card_fin (n/K+1)]
    let f (x : ↥(block i)) : Fin (n/K+1) :=
      ⟨x.val.val / K, by have := Nat.div_le_div_right (c := K) x.val.isLt.le; omega⟩
    apply Fintype.card_le_of_injective f
    intro a b hab
    have h₁ : lab a.val = i := (mem_filter.mp a.property).2
    have h₂ : lab b.val = i := (mem_filter.mp b.property).2
    have hmod : a.val.val % K = b.val.val % K := congrArg Fin.val (h₁.trans h₂.symm)
    have hdiv : a.val.val / K = b.val.val / K := congrArg Fin.val hab
    apply Subtype.ext; apply Fin.ext
    rw [← Nat.mod_add_div a.val.val K, ← Nat.mod_add_div b.val.val K, hmod, hdiv]
  have hpart (v : Fin n) : G.degree v = ∑ i, (G.neighborFinset v ∩ block i).card := by
    rw [← card_neighborFinset_eq_degree]
    convert Finset.card_eq_sum_card_fiberwise (s := G.neighborFinset v)
      (t := univ) (f := lab) (fun _ _ ↦ mem_univ _) using 2
    rename_i i; congr 1; ext; simp [block]
  calc ∑ v ∈ U, G.degree v = ∑ i : Fin K, ∑ v ∈ U, (G.neighborFinset v ∩ block i).card := by
        simp_rw [hpart]; rw [sum_comm]
    _ ≤ ∑ i : Fin K, 2 * extremalNumber (2*(n/K + 1)) H := by
        refine sum_le_sum fun i _ ↦ cut_block_bound hf U (block i) ?_ (by simpa using hn)
        calc (U ∪ block i).card ≤ U.card + (block i).card := card_union_le _ _
          _ ≤ _ := by have := hsz i; omega
    _ = _ := by simp; ring

/-- `2c` is an eventual upper coefficient whenever `c` is the leading coefficient. -/
theorem eventual_two_mul_bound {A : Type*} {H : SimpleGraph A} {a c : ℝ} (hc : 0<c)
    (he : (fun n : ℕ ↦ (extremalNumber n H : ℝ)) ~[atTop] (fun n ↦ c * (n:ℝ)^a)) :
    ∀ᶠ n : ℕ in atTop, (extremalNumber n H : ℝ) ≤ 2*c*(n:ℝ)^a := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < c*(n:ℝ)^a := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
    positivity
  have hz := hpos.mono fun _ h ↦ h.ne'
  have ht := (isEquivalent_iff_tendsto_one hz).mp he
  have h₂ := ht.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
  filter_upwards [h₂,hpos] with n hn hp
  change (extremalNumber n H : ℝ) / (c*(n:ℝ)^a) < 2 at hn
  linarith [(div_lt_iff₀ hp).mp hn]

/-- Degree mass in a fraction `1/K` of the vertices has uniformly small leading coefficient,
independent of the forbidden graph and of `3/2 ≤ a ≤ 2`. -/
theorem eventual_small_mass {A : Type*} {H : SimpleGraph A} {a c : ℝ} (hc : 0<c)
    (ha : 3/2 ≤ a) (ha' : a ≤ 2) (K : ℕ) (hK : 4 ≤ K)
    (he : (fun n : ℕ ↦ (extremalNumber n H : ℝ)) ~[atTop] (fun n ↦ c * (n:ℝ)^a)) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), H.Free G → ∀ U : Finset (Fin n),
      U.card ≤ n/K+1 → (∑ u ∈ U, (G.degree u : ℝ)) ≤ 64/Real.sqrt K * (c*(n:ℝ)^a) := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1 (eventual_two_mul_bound hc he)
  filter_upwards [eventually_ge_atTop (K*(n₀+1)+4*K)] with n hn
  intro G hf U hu
  have hkpos : 0<K := by omega
  have hk : (4:ℝ) ≤ K := by exact_mod_cast hK
  have hk₀ : (0:ℝ)<K := by positivity
  have hnk : K ≤ n := by omega
  have hbase : n₀ ≤ n/K := (Nat.le_div_iff_mul_le hkpos).mpr (by nlinarith)
  have hD := Nat.div_mul_le_self n K
  have hDK : 2*(n/K+1) ≤ n := by nlinarith [Nat.zero_le (n/K), Nat.mul_le_mul_left (n/K) hK]
  have hb := degree_mass_partition hkpos hDK hf U hu
  have hb' : (∑ u ∈ U, (G.degree u : ℝ)) ≤ (2*(K:ℝ))*(extremalNumber (2*(n/K+1)) H:ℝ) := by
    exact_mod_cast hb
  have hNk : (n/K:ℕ) + (1:ℝ) ≤ (n:ℝ)/K * 2 := by
    have hh : (1:ℝ) ≤ (n:ℝ)/K := (one_le_div hk₀).mpr (by exact_mod_cast hnk)
    linarith [Nat.cast_div_le (α := ℝ) (m := n) (n := K)]
  have hN : ((2*(n/K+1):ℕ):ℝ) ≤ (4:ℝ)*n/K := by push_cast; rw [mul_div_assoc]; linarith [hNk]
  have hc4 : (4:ℝ)^a ≤ 16 := by
    calc (4:ℝ)^a ≤ (4:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha'
      _ = _ := by norm_num
  have hpowK : (K:ℝ)*Real.sqrt K ≤ (K:ℝ)^a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one (K:ℝ)]
    simp only [Real.rpow_one];
    calc (K:ℝ)*(K:ℝ)^(1/2:ℝ) = (K:ℝ)^(1+(1/2):ℝ) := by rw [Real.rpow_add hk₀, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc ∑ u ∈ U, (G.degree u : ℝ) ≤ _ := hb'
    _ ≤ (2*(K:ℝ)) * (2*c*((2*(n/K+1):ℕ):ℝ)^a) := by
      gcongr; exact h₀ _ (by omega)
    _ ≤ (2*(K:ℝ)) * (2*c*((4:ℝ)*n/K)^a) := by gcongr
    _ ≤ _ := by
      rw [Real.div_rpow (by positivity) hk₀.le, Real.mul_rpow (by norm_num) (by positivity)]
      have hkp : 0 < (K:ℝ)^a := by positivity
      have hsp : 0 < Real.sqrt K := Real.sqrt_pos.2 hk₀
      have hnP : 0 ≤ (n:ℝ)^a := by positivity
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hpowK (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) hnP),
        mul_le_mul_of_nonneg_right hc4 (mul_nonneg (by positivity : (0:ℝ) ≤ 4*K*Real.sqrt K) hnP)]

/-- Uniform degree truncation under an extremal power law. No pseudo-randomness or absence
of isolated forbidden vertices is required. The constants are independent of `H`, `a`, `c`. -/
theorem eventual_degree_truncate {A : Type*} {H : SimpleGraph A} {a c : ℝ} (hc : 0<c)
    (ha : 3/2 ≤ a) (ha' : a ≤ 2) (K : ℕ) (hK : 4 ≤ K)
    (he : (fun n : ℕ ↦ (extremalNumber n H : ℝ)) ~[atTop] (fun n ↦ c * (n:ℝ)^a)) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), H.Free G →
      ∃ J : SimpleGraph (Fin n), J ≤ G ∧
        (∀ v, (J.degree v : ℝ) ≤ 4*(K:ℝ)*c*(n:ℝ)^(a-1)) ∧
        (G.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + 64/Real.sqrt K * (c*(n:ℝ)^a) := by
  classical
  filter_upwards [eventual_small_mass hc ha ha' K hK he, eventual_two_mul_bound hc he,
    eventually_ge_atTop 1] with n hmass hex hn
  intro G hf
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hk₀ : (0:ℝ)<K := by exact_mod_cast (by omega : 0<K)
  let T : ℝ := 4*K*c*(n:ℝ)^(a-1)
  let U : Finset (Fin n) := univ.filter (fun v ↦ T < G.degree v)
  have hcap : (U.card : ℝ) * T ≤ 4*c*(n:ℝ)^a := by
    have hsum : ∑ v, (G.degree v : ℝ) = 2*G.edgeFinset.card := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have heG : (G.edgeFinset.card : ℝ) ≤ extremalNumber n H := by
      exact_mod_cast (show G.edgeFinset.card ≤ extremalNumber n H by
        simpa using card_edgeFinset_le_extremalNumber hf)
    calc (U.card : ℝ) * T = ∑ _v ∈ U, T := by simp
      _ ≤ ∑ v ∈ U, (G.degree v : ℝ) := sum_le_sum fun v hv ↦ (mem_filter.mp hv).2.le
      _ ≤ ∑ v, (G.degree v : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ U) (by intros; positivity)
      _ ≤ _ := by linarith
  have hU : U.card ≤ n/K+1 := by
    have ht : T = 4*(K:ℝ)*c*(n:ℝ)^a/n := by dsimp [T]; rw [Real.rpow_sub_one hn₀.ne']; ring
    rw [ht, ← mul_div_assoc, div_le_iff₀ hn₀] at hcap
    have hprod : ((U.card:ℝ) * K) * (4*c*(n:ℝ)^a) ≤ (n:ℝ) * (4*c*(n:ℝ)^a) := by linarith
    have hr := (mul_le_mul_iff_left₀ (show 0<4*c*(n:ℝ)^a by positivity)).mp hprod
    have hnat : U.card*K ≤ n := by exact_mod_cast hr
    exact (Nat.le_div_iff_mul_le (by omega : 0<K)).2 hnat |>.trans (by omega)
  let S := U.biUnion (fun v ↦ G.incidenceFinset v)
  let J := G.deleteEdges (S : Set _)
  let _ : DecidableRel J.Adj := fun _ _ ↦ Classical.propDecidable _
  have hJG : J ≤ G := deleteEdges_le _
  refine ⟨J,hJG,?_,?_⟩
  · intro v
    by_cases hv : v ∈ U
    · have hzero : J.degree v = 0 := by
        rw [degree_eq_zero]; intro w hw
        obtain ⟨hadj,hnot⟩ := deleteEdges_adj.mp hw
        apply hnot
        apply mem_biUnion.mpr ⟨v,hv,?_⟩
        simpa [mk'_mem_incidenceSet_iff] using hadj
      rw [hzero, Nat.cast_zero]; positivity
    · have hsmall : (G.degree v : ℝ) ≤ T := by simpa [U] using hv
      refine le_trans ?_ hsmall
      exact_mod_cast J.degree_le_of_le hJG (v := v)
  · have hS : S.card ≤ ∑ v ∈ U, G.degree v := by simpa [S] using card_biUnion_le (s := U) (t := fun v ↦ G.incidenceFinset v)
    have hsub : S ⊆ G.edgeFinset := fun v hv ↦ by
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp hv
      exact G.incidenceFinset_subset u hu
    have hE : G.edgeFinset.card = J.edgeFinset.card + S.card := by
      have hdel : J.edgeFinset = G.edgeFinset \ S := by
        ext v; simp only [mem_edgeFinset, Finset.mem_sdiff, J, edgeSet_deleteEdges, Set.mem_sdiff, mem_coe]
      rw [hdel, card_sdiff_of_subset hsub]; have := card_le_card hsub; omega
    have hS' : (S.card : ℝ) ≤ ∑ v ∈ U, (G.degree v : ℝ) := by exact_mod_cast hS
    have hE' : (G.edgeFinset.card : ℝ) = J.edgeFinset.card + S.card := by exact_mod_cast hE
    linarith [hmass G hf U hU]

end Erdos713.Uniform
