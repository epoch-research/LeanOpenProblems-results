import FormalConjecturesUtil

/-! # Regularizing dense graphs above a power-law threshold -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos571.Regularize
noncomputable section

private lemma select_subset_avg {V : Type*} (s : Finset V) (k : ℕ) (hk : k ≤ s.card)
    (f : V → ℝ) : ∃ t ⊆ s, t.card = k ∧ #t * (∑ x ∈ s, f x) ≤ #s * (∑ x ∈ t, f x) := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases eq_or_lt_of_le hk with h | h
  · exact ⟨s, Subset.rfl, h.symm, le_rfl⟩
  have hs : s.Nonempty := Finset.card_pos.1 (lt_of_le_of_lt k.zero_le h)
  have hn : (0:ℝ) < #s := by exact_mod_cast hs.card_pos
  have hsum : ∑ x ∈ s, f x ≤ ∑ _x ∈ s, ((∑ x ∈ s, f x) / #s) := by
    simp only [sum_const, nsmul_eq_mul]; field_simp; rfl
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hs hsum
  have hle' := (le_div_iff₀ hn).1 hle
  have hcard := s.card_erase_add_one ha
  have hcard' : (#(s.erase a) : ℝ) + 1 = #s := by exact_mod_cast hcard
  have herr := s.sum_erase_add f ha
  have hs' : k ≤ #(s.erase a) := by omega
  obtain ⟨t, hts, ht, havg⟩ := ih _ (Finset.erase_ssubset ha) hs'
  refine ⟨t, hts.trans (erase_subset ..), ht, ?_⟩
  by_cases hz : (s.erase a).Nonempty
  · have hz' : (0:ℝ) < #(s.erase a) := by exact_mod_cast hz.card_pos
    calc
      (#t : ℝ) * (∑ x ∈ s, f x)
          ≤ (#t : ℝ) * (#s * (∑ x ∈ s.erase a, f x) / #(s.erase a)) := by
            gcongr _ * ?_
            apply (le_div_iff₀ hz').2
            rw [← hcard', ← herr] at hle' ⊢; nlinarith only [hle']
      _ = #s * ((#t : ℝ) * (∑ x ∈ s.erase a, f x) / #(s.erase a)) := by ring
      _ ≤ #s * (∑ x ∈ t, f x) := by
        gcongr _ * ?_; apply (div_le_iff₀ hz').2; linarith only [havg]
  · have ht0 : t = ∅ := subset_empty.1 ((Finset.not_nonempty_iff_eq_empty.1 hz) ▸ hts)
    simp [ht0]

variable {V : Type*} (G : SimpleGraph V)
private def adjW (x y : V) : ℝ := if G.Adj x y then 1 else 0
private def d (s : Finset V) (x : V) := ∑ y ∈ s, adjW G x y
private def e (s t : Finset V) := ∑ x ∈ s, d G t x
private lemma adjW_nonneg (x y : V) : 0 ≤ adjW G x y := by simp [adjW]; split_ifs <;> norm_num
private lemma adjW_symm (x y : V) : adjW G x y = adjW G y x := by
  rw [adjW, adjW, G.adj_comm]
private lemma d_nonneg (s : Finset V) (x : V) : 0 ≤ d G s x :=
  Finset.sum_nonneg fun y _ => adjW_nonneg _ x y
private lemma e_nonneg (s t : Finset V) : 0 ≤ e G s t :=
  Finset.sum_nonneg fun x _ => d_nonneg _ t x
private lemma d_mono {s t : Finset V} (hst : s ⊆ t) (x : V) : d G s x ≤ d G t x :=
  Finset.sum_le_sum_of_subset_of_nonneg hst (fun y _ _ => adjW_nonneg _ x y)
private lemma e_symm (s t : Finset V) : e G s t = e G t s := by
  rw [e, e]; simp_rw [d]; rw [Finset.sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => adjW_symm ..
private lemma e_mono {s s' t t' : Finset V} (h : s ⊆ s') (h' : t ⊆ t') : e G s t ≤ e G s' t' :=
  (Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => d_nonneg G t x).trans <|
    Finset.sum_le_sum fun x _ => d_mono G h' x
private lemma d_erase {s : Finset V} {x : V} (hx : x ∈ s) (y : V) :
    d G (s.erase x) y + adjW G y x = d G s y := s.sum_erase_add _ hx
private lemma e_erase {s t : Finset V} {x : V} (hx : x ∈ s) :
    e G (s.erase x) t + d G t x = e G s t := s.sum_erase_add _ hx
private lemma e_erase_both {s : Finset V} {x : V} (hx : x ∈ s) :
    e G (s.erase x) (s.erase x) + 2 * d G s x = e G s s := by
  have h₁ := e_erase G (t := s) hx
  have h₂ := e_erase G (t := s.erase x) hx
  rw [e_symm G s] at h₂
  have h₃ := d_erase G hx x
  simp [adjW] at h₃
  linarith
private lemma d_le_card (s : Finset V) (x : V) : d G s x ≤ #s := by
  calc d G s x ≤ ∑ _ ∈ s, (1:ℝ) := Finset.sum_le_sum fun y _ => by simp [adjW]; split_ifs <;> norm_num
       _ = _ := by simp
private lemma e_sdiff_right {t s : Finset V} (h : t ⊆ s) (u : Finset V) :
    e G u (s \ t) + e G u t = e G u s := by
  rw [e_symm G u, e_symm G u, e_symm G u]; exact sum_sdiff h

/-- In a finite graph, taking the subsets maximizing `edge count - c * card`
gives a nonempty subgraph of minimum degree at least `c/2` if the starting set has positive score. -/
private lemma prune {t : Finset V} (c : ℝ) (h : c * #t < e G t t) :
    ∃ u ⊆ t, u.Nonempty ∧ ∀ v ∈ u, c ≤ 2 * d G u v := by
  classical
  obtain ⟨u, hut, hmax⟩ := exists_max_image t.powerset (fun u ↦ e G u u - c * #u) ⟨∅, mem_powerset.2 (empty_subset _)⟩
  refine ⟨u, mem_powerset.1 hut, ?_, ?_⟩
  · have h' := hmax t (mem_powerset_self t)
    by_contra! he; simp [he, e] at h'; exact h.not_ge h'
  · intro x hx
    have hmax' := hmax (u.erase x) (mem_powerset.2 ((erase_subset ..).trans (mem_powerset.1 hut)))
    have h' := e_erase_both G hx
    have hcard : (#(u.erase x) : ℝ) + 1 = #u := by exact_mod_cast u.card_erase_add_one hx
    rw [← hcard, ← h'] at hmax'; linarith

private lemma exists_bicut (s : Finset V) :
    ∃ a b : Finset V, Disjoint a b ∧ a ∪ b = s ∧ e G s s ≤ 4 * e G a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp [e]⟩
  | @insert x s hx ih =>
    obtain ⟨a,b,hab,hu,he⟩ := ih
    have hxa : x ∉ a := fun h ↦ hx <| hu ▸ mem_union_left _ h
    have hxb : x ∉ b := fun h ↦ hx <| hu ▸ mem_union_right _ h
    have hdi : d G a x + d G b x = d G s x := by rw [← hu, d, d, d, sum_union hab]
    have hdr : d G (insert x s) x = d G s x := by rw [d, sum_insert hx, d]; simp [adjW]
    have her := e_erase_both G (s := insert x s) (x := x) (mem_insert_self ..)
    rw [erase_insert hx, hdr] at her
    by_cases h : d G a x ≤ d G b x
    · refine ⟨insert x a, b, Finset.disjoint_insert_left.mpr ⟨hxb, hab⟩, by simp [hu], ?_⟩
      have hp : e G (insert x a) b = d G b x + e G a b := Finset.sum_insert hxa
      linarith
    · refine ⟨a, insert x b, Finset.disjoint_insert_right.mpr ⟨hxa, hab⟩, by simp [hu], ?_⟩
      have hp : e G a (insert x b) = d G a x + e G a b := by
        rw [e_symm G a, e_symm G a]; exact Finset.sum_insert hxb
      linarith

private lemma e_between_pair {a b : Finset V} (_h : Disjoint a b) :
    e (G.between ↑a ↑b) a b = e G a b := by
  refine Finset.sum_congr rfl fun x hx => ?_
  exact Finset.sum_congr rfl fun y hy => by simp [adjW, between, hx, hy]

private lemma exists_bipartite_dense (s : Finset V) :
    ∃ J : SimpleGraph V, J.IsBipartite ∧ J ≤ G ∧ e G s s ≤ 4 * e J s s := by
  obtain ⟨a,b,hd,hab,h⟩ := exists_bicut G s
  refine ⟨G.between ↑a ↑b, between_isBipartite (Finset.disjoint_coe.mpr hd), between_le, ?_⟩
  rw [← e_between_pair G hd] at h
  refine h.trans (mul_le_mul_of_nonneg_left (e_mono _ ?_ ?_) (by norm_num)) <;>
    subst s <;> simp

private lemma small_source_bound {s b : Finset V} {x : ℝ}
    (hs : s.Nonempty) (hx : 0 < x) (hb : b ⊆ s)
    (hopt : ∀ t ⊆ s, e G t t ≤ e G s s * ((#t:ℝ) / #s) ^ (1 + x)) :
    e G b s ≤ e G s s * 2 ^ (1 + x) * ((#b:ℝ)/#s)^x := by
  let n : ℝ := #s
  let m : ℝ := #b
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hs.card_pos
  by_cases hB : b.Nonempty
  · have hm : 0 < m := by dsimp [m]; exact_mod_cast hB.card_pos
    obtain ⟨a,has,ha,hw⟩ := select_subset_avg s #b (card_le_card hb) (d G b)
    change ((#a:ℝ) * e G s b ≤ n * e G a b) at hw
    rw [ha, e_symm G s] at hw
    change m * e G b s ≤ n * e G a b at hw
    have hab : e G a b ≤ e G (a ∪ b) (a ∪ b) := e_mono _ subset_union_left subset_union_right
    have hopt' := hopt (a∪b) (union_subset has hb)
    have hcard : (#(a∪b) : ℝ) ≤ 2*m := by
      have h' := card_union_le a b; rw [ha] at h'; dsimp [m]; exact_mod_cast (by omega : #(a∪b) ≤ 2*#b)
    have hsmall : e G a b ≤ e G s s * ((2*m)/n) ^ (1+x) := by
      apply hab.trans (hopt'.trans _)
      apply mul_le_mul_of_nonneg_left _ (e_nonneg ..)
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      exact div_le_div_of_nonneg_right hcard hn.le
    change e G b s ≤ e G s s * 2 ^ (1 + x) * (m/n)^x
    calc e G b s ≤ n * e G a b / m := by apply (le_div_iff₀ hm).2; linarith only [hw]
         _ ≤ n * (e G s s * ((2*m)/n) ^ (1+x)) / m := by gcongr
         _ = e G s s * 2 ^ (1+x) * (m/n)^x := by
           rw [mul_div_assoc (2:ℝ) m n, Real.mul_rpow (by norm_num) (by positivity),
             Real.rpow_add (div_pos hm hn), Real.rpow_one]; field_simp
  · have hb0 := Finset.not_nonempty_iff_eq_empty.1 hB
    simp [hb0, e, Real.zero_rpow hx.ne']

private lemma exists_γ (x : ℝ) (hx : 0 < x) :
    ∃ γ : ℝ, 0 < γ ∧ 2 ^ (1 + x) * γ^x ≤ 1 / 8 := by
  let c : ℝ := 2^(1+x)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨((1:ℝ)/(8*c))^x⁻¹, by positivity, ?_⟩
  change c * _ ≤ _
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hx.ne', Real.rpow_one]
  field_simp; rfl

private lemma almost_regular_core (s : Finset V) (x c γ : ℝ) (hx : 0 < x) (hc : 0 < c)
    (hγ : 0 < γ) (hγ' : 2 ^ (1 + x) * γ^x ≤ 1 / 8)
    (hD : 8*c*(#s:ℝ)^(1+x) < e G s s) :
    ∃ u ⊆ s, u.Nonempty ∧ ∃ δ : ℝ, c*(#u:ℝ)^x ≤ δ ∧
      ∀ v ∈ u, δ ≤ d G u v ∧ d G u v ≤ (8/γ)*δ := by
  let φ (t : Finset V) := e G t t / (#t:ℝ)^(1+x)
  obtain ⟨a,has,hmax⟩ := exists_max_image s.powerset φ ⟨∅, mem_powerset.2 (empty_subset _)⟩
  replace has := mem_powerset.1 has
  have hs : s.Nonempty := by
    by_contra! hh; simp [hh,e, Real.zero_rpow (show 1 + x ≠ 0 by linarith)] at hD
  have hs' : 0 < (#s:ℝ) := by exact_mod_cast hs.card_pos
  have hφ : 8*c < φ a :=
    ((lt_div_iff₀ (Real.rpow_pos_of_pos hs' _)).2 hD).trans_le (hmax s (mem_powerset_self ..))
  have ha : a.Nonempty := by by_contra! hh; simp [hh, φ, e] at hφ; linarith
  have ha' : (0:ℝ) < #a := by exact_mod_cast ha.card_pos
  have hopt : ∀ t ⊆ a, e G t t ≤ e G a a * ((#t:ℝ)/(#a:ℝ))^(1+x) := by
    intro t hta
    by_cases ht : t.Nonempty
    · have ht' : (0:ℝ) < #t := by exact_mod_cast ht.card_pos
      have h' := (div_le_iff₀ (Real.rpow_pos_of_pos ht' (1+x))).1
        (hmax t (mem_powerset.2 (hta.trans has)))
      rw [Real.div_rpow (by positivity) ha'.le]; dsimp [φ] at h'; exact h'.trans_eq (by ring)
    · simp [not_nonempty_iff_eq_empty.mp ht, e, Real.zero_rpow (show 1 + x ≠ 0 by linarith)]
  let η := e G a a / #a
  have hη : 8 * c * (#a:ℝ)^x < η := by
    apply (lt_div_iff₀ ha').2
    have h' := (lt_div_iff₀ (Real.rpow_pos_of_pos ha' _)).1 hφ
    rwa [Real.rpow_add ha', Real.rpow_one, mul_comm (#a:ℝ), ← mul_assoc] at h'
  have hη' : 0 < η := (by positivity : 0 < 8*c*(#a:ℝ)^x).trans hη
  have hηa : η * #a = e G a a := div_mul_cancel₀ _ ha'.ne'
  let b := {v ∈ a | η / γ < d G a v}
  have hba : b ⊆ a := filter_subset _ _
  have hhigh : (#b:ℝ) * (η / γ) ≤ e G a a := by
    calc (#b:ℝ) * (η / γ) = ∑ _v ∈ b, η / γ := by simp
         _ ≤ e G b a := Finset.sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
         _ ≤ e G a a := e_mono _ hba Subset.rfl
  have hbfrac : (#b:ℝ) / #a ≤ γ := by
    apply (div_le_iff₀ ha').2
    rw [← hηa, ← mul_div_assoc, div_le_iff₀ hγ] at hhigh
    exact (le_of_mul_le_mul_right (by linarith only [hhigh] : (#b:ℝ) * η ≤ γ * #a * η) hη')
  have hsmall : e G b a ≤ e G a a / 8 := by
    calc e G b a ≤ _ := small_source_bound G ha hx hba hopt
         _ ≤ e G a a * 2^(1+x) * γ^x := by
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbfrac hx.le)
                (mul_nonneg (e_nonneg ..) (by positivity))
         _ ≤ e G a a * (1/8) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hγ' (e_nonneg ..)
         _ = _ := by ring
  let t := a \ b
  have ht : t ⊆ a := sdiff_subset
  have ht_edges : e G a a / 2 ≤ e G t t := by
    have ha₁ := e_sdiff_right G hba a
    have ha₂ := e_sdiff_right G hba t
    rw [e_symm G a b, e_symm G a (a \ b)] at ha₁
    change e G t a + e G b a = e G a a at ha₁
    change e G t t + e G t b = e G t a at ha₂
    have hm : e G t b ≤ e G b a := by rw [e_symm]; exact e_mono _ Subset.rfl ht
    linarith [e_nonneg G a a]
  have hprune : η/4 * (#t:ℝ) < e G t t := by
    have hle : (#t:ℝ) ≤ #a := by exact_mod_cast card_le_card ht
    nlinarith [mul_le_mul_of_nonneg_left hle hη'.le, mul_pos hη' ha']
  obtain ⟨u,hut,hu,hδ⟩ := prune G _ hprune
  have hua := hut.trans ht
  refine ⟨u,hua.trans has,hu,η / 8,?_,?_⟩
  · have hl : (#u:ℝ)^x ≤ (#a:ℝ)^x := by
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card hua) hx.le
    nlinarith only [hη, mul_le_mul_of_nonneg_left hl hc.le]
  · intro v hv
    have hv' := hδ v hv
    have hvna := mem_sdiff.1 (hut hv)
    have hlow : d G a v ≤ η / γ := le_of_not_gt fun h ↦ hvna.2 (mem_filter.2 ⟨hvna.1, h⟩)
    have hm := d_mono G hua v
    constructor
    · linarith
    · calc d G u v ≤ _ := hm.trans hlow
           _ = _ := by ring

private lemma degree_eq_d [Fintype V] [DecidableRel G.Adj] (v : V) :
    (G.degree v : ℝ) = d G univ v := by
  rw [degree, neighborFinset_eq_filter, Finset.card_filter]; push_cast
  exact sum_congr rfl fun x _ => by unfold adjW; split_ifs <;> rfl
private lemma e_univ [Fintype V] [DecidableRel G.Adj] :
    e G univ univ = 2 * (#G.edgeFinset:ℝ) := by
  simp_rw [e, ← degree_eq_d]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges
private lemma d_induced (s : Finset V) (v : s) :
    ((G.induce (s:Set V)).degree v : ℝ) = d G s v := by
  classical
  rw [degree_eq_d]; change (∑ w : s, adjW G v w) = _
  exact sum_attach s _

/-- Erdős–Simonovits regularization. Above a fixed power-law density threshold,
a dense graph has a bipartite subgraph with all degrees between `δ` and `K * δ`
and with `δ` above the same power law on its own number of vertices. -/
theorem regularize (x : ℝ) (hx : 0 < x) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : ℝ) (_ : 0 < c),
      16 * c * (Fintype.card V:ℝ)^(1+x) < #G.edgeFinset →
      ∃ (s : Finset V) (J : SimpleGraph s), s.Nonempty ∧ J.IsBipartite ∧ J ⊑ G ∧
        ∃ δ : ℝ, c*(#s:ℝ)^x ≤ δ ∧ ∀ v, δ ≤ J.degree v ∧ (J.degree v:ℝ) ≤ K*δ := by
  classical
  obtain ⟨γ,hγ,hγ'⟩ := exists_γ x hx
  refine ⟨8/γ, by positivity, ?_⟩
  intro V _ G _ c hc hG
  obtain ⟨B,hB,hBsub,hBd⟩ := exists_bipartite_dense G univ
  rw [e_univ] at hBd
  have hD : 8*c*(#(univ:Finset V):ℝ)^(1+x) < e B univ univ := by
    rw [card_univ]; linarith
  obtain ⟨s,_,hs,δ,hδ,hh⟩ := almost_regular_core B univ x c γ hx hc hγ hγ' hD
  let J := B.induce (s:Set V)
  exact ⟨s,J,hs,Colorable.of_hom (Copy.induce B s).toHom hB,
    IsContained.trans ⟨Copy.induce B s⟩ (IsContained.of_le hBsub), δ, hδ,
    fun v => by
      have hsum := hh v v.prop
      rw [← d_induced B s v] at hsum
      exact hsum⟩

open Asymptotics Filter
/-- Sufficient condition for a sparse Turán upper bound. Only bipartite test graphs
of large order and within constant factors of regularity need to be considered. -/
theorem isBigO_extremalNumber_of_almostRegular {W : Type*} (H : SimpleGraph W)
    (x : ℝ) (hx : 0 < x)
    (h : ∀ K : ℝ, 0 < K → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj], N ≤ Fintype.card V →
        J.IsBipartite → ∀ δ : ℝ, c*(Fintype.card V:ℝ)^x ≤ δ →
        (∀ v, δ ≤ J.degree v ∧ (J.degree v:ℝ) ≤ K*δ) → H ⊑ J) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ)^(1+x)) := by
  classical
  obtain ⟨K,hK,hKreg⟩ := regularize x hx
  obtain ⟨c,hc,N,h⟩ := h K hK
  let M := max c (N:ℝ)
  have hM := hc.trans_le (le_max_left c (N:ℝ))
  apply isBigO_iff.2 ⟨16*M, Filter.Eventually.of_forall ?_⟩
  intro n
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff_of_nonneg H (by dsimp [M]; positivity)]
  intro J _ hJ
  by_contra! hd
  obtain ⟨s,B,hs,hB,hBG,δ,hδ,hds⟩ := hKreg J M hM (by simpa using hd)
  have hs' : (1:ℝ) ≤ #s := by exact_mod_cast hs.card_pos
  obtain ⟨v,hv⟩ := hs
  have h1 : 1 ≤ (#s:ℝ)^x := Real.one_le_rpow hs' hx.le
  have hN : (N:ℝ) ≤ δ :=
    (le_max_right c (N:ℝ)).trans ((le_mul_of_one_le_right hM.le h1).trans hδ)
  have hN' : N ≤ Fintype.card s := by
    have hvN : (N:ℝ) ≤ B.degree ⟨v,hv⟩ := hN.trans (hds ⟨v,hv⟩).1
    exact (show N ≤ B.degree ⟨v,hv⟩ by exact_mod_cast hvN).trans (B.degree_lt_card_verts ⟨v,hv⟩).le
  have hc' : c*(Fintype.card s:ℝ)^x ≤ δ := by
    rw [Fintype.card_coe]; exact (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans hδ
  exact hJ ((h s B hN' hB δ hc' hds).trans hBG)

end
end Erdos571.Regularize
