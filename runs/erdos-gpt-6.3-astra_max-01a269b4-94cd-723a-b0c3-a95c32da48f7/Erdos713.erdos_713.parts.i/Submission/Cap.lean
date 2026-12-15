import Mathlib

open Finset Filter SimpleGraph
open scoped Classical Topology
namespace EP713
noncomputable section

namespace Cap

/-! We first work with a function of the side length rather than the graph order. -/

private lemma powers : Tendsto (fun k : ℕ => 2^k : ℕ → ℕ) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

private lemma sides : Tendsto (fun r : ℕ => 3*2^r : ℕ → ℕ) atTop atTop :=
  tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left _ (by decide)) powers

private lemma dyadic_lower {f : ℕ → ℕ}
    (hlow : ∀ k : ℕ, 0 < k → let q := 2^k; q^2*(q-1) ≤ 2 * f q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, let q : ℕ := 2^k
      (1-δ) * (q:ℝ)^3 ≤ 2 * (f q : ℝ) := by
  have ht : Tendsto (fun k : ℕ => ((2^k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp powers
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop (1/δ))] with k hk hq
  let q : ℕ := 2^k
  have h := hlow k hk
  change q^2*(q-1) ≤ 2*f q at h
  have h' : (q:ℝ)^2 * ((q:ℝ)-1) ≤ 2 * (f q : ℝ) := by
    have hq1 : 1 ≤ q := one_le_pow₀ (by decide)
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one, Nat.cast_ofNat]
      using (Nat.cast_le (α := ℝ)).mpr h
  have hq' : (1-δ) * (q:ℝ) ≤ q-1 := by linarith [(div_le_iff₀ hδ).mp hq]
  calc
    _ = (q:ℝ)^2 * ((1-δ) * q) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hq' (sq_nonneg _)).trans h'

private lemma exponent_ge {f : ℕ → ℕ} {p c : ℝ} {φ : ℕ → ℝ}
    (hlow : ∀ k : ℕ, 0 < k → let q := 2^k; q^2*(q-1) ≤ 2 * f q)
    (hc : 0 < c) (hφ : Tendsto φ atTop (𝓝 1))
    (heq : ∀ᶠ q : ℕ in atTop, (f q : ℝ) = φ q * (c * (q:ℝ)^p)) :
    3 ≤ p := by
  by_contra! h
  have ht : Tendsto (fun k : ℕ => ((2^k : ℕ) : ℝ) ^ (3-p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop.comp powers)
  obtain ⟨k, hlarge, hl, hφk, hk⟩ := ((ht.eventually (eventually_gt_atTop (8*c))).and
    ((dyadic_lower hlow (δ := 1/2) (by norm_num)).and
      ((powers.eventually (hφ.eventually_le_const (show (1:ℝ) < 2 by norm_num))).and
        (powers.eventually heq)))).exists
  let q : ℕ := 2^k
  have hq : 0 < (q:ℝ) := by unfold q; positivity
  change 8*c < (q:ℝ)^(3-p) at hlarge
  rw [Real.rpow_sub hq, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    lt_div_iff₀ (by positivity)] at hlarge
  change (1-1/2) * (q:ℝ)^3 ≤ 2 * (f q : ℝ) at hl
  change (f q : ℝ) = φ q * (c * (q:ℝ)^p) at hk
  rw [hk] at hl
  have hbound := mul_le_mul_of_nonneg_right hφk (show 0 ≤ c * (q:ℝ)^p by positivity)
  linarith only [hlarge, hl, hbound]

private lemma scale {f : ℕ → ℕ} {p c : ℝ} {φ : ℕ → ℝ}
    (hp : 3 ≤ p) (hc : 0 < c) (hφ : Tendsto φ atTop (𝓝 1))
    (heq : ∀ᶠ q : ℕ in atTop, (f q : ℝ) = φ q * (c * (q:ℝ)^p))
    {a : ℕ} (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, (1-δ) * (a:ℝ)^3 * (f q : ℝ) ≤ (f (a*q) : ℝ) := by
  have ht : Tendsto (fun q : ℕ => a*q) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_mul_of_pos_left q ha) tendsto_id
  have hr := ((hφ.comp ht).sub (hφ.const_mul (1-δ))).eventually_const_le
    (show 0 < (1:ℝ) - (1-δ)*1 by linarith)
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hpow : (a:ℝ)^3 ≤ (a:ℝ)^p := by
    simpa using Real.rpow_le_rpow_of_exponent_le ha' hp
  filter_upwards [heq, ht.eventually heq, hr, (hφ.comp ht).eventually_const_le zero_lt_one]
    with q hq haq hrat hpos
  have hrat' : (1-δ) * φ q ≤ φ (a*q) := sub_nonneg.mp hrat
  change 0 ≤ φ (a*q) at hpos
  rw [hq, haq, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  calc
    _ = ((1-δ) * φ q) * (a:ℝ)^3 * (c * (q:ℝ)^p) := by ring
    _ ≤ φ (a*q) * (a:ℝ)^p * (c * (q:ℝ)^p) := by gcongr
    _ = _ := by ring

/-- At the desired orders we can afford to lose `R` times the extremal number
at the smaller order `2*m`. We arrange `R = 2*a²` for a dyadic `a`, so that
passing between these two orders is just a dilation of side lengths by `a`. -/
private lemma estimates {F : ℕ → ℕ}
    (hlow : ∀ k : ℕ, 0 < k → let q := 2^k; q^2*(q-1) ≤ 2 * F (q^2))
    {α c : ℝ} (hc : 0 < c)
    (hlim : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (F n : ℝ)) (fun n : ℕ => c * (n:ℝ)^α))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ᶠ r : ℕ in atTop, let q : ℕ := 3*2^r
      ∃ m : ℕ, q^2 = R*m ∧ 0 < F (q^2) ∧
        (1-ε) * (q:ℝ)^3 + 2 * R * (F (2*m):ℝ) ≤ 2 * (F (q^2):ℝ) := by
  let f : ℕ → ℕ := fun q => F (q^2)
  obtain ⟨ψ, hψ, heq⟩ := hlim.exists_eq_mul
  let φ := fun q : ℕ => ψ (q^2)
  have ht : Tendsto (fun q : ℕ => q^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hφ : Tendsto φ atTop (𝓝 1) := hψ.comp ht
  have hf : ∀ᶠ q : ℕ in atTop, (f q:ℝ) = φ q * (c * (q:ℝ)^(2*α)) := by
    filter_upwards [ht.eventually heq] with q hq
    change (f q:ℝ) = φ q * (c * ((q^2:ℕ):ℝ)^α) at hq
    rw [hq, Nat.cast_pow, Real.rpow_mul (by positivity), Real.rpow_two]
  have hp := exponent_ge (f := f) hlow hc hφ hf
  let δ := min (ε/3) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := min_le_right _ _
  have hd1 : 0 < 1 - δ := by linarith
  have hcube : 1-ε ≤ (1-δ)^3 := by
    have hde : δ ≤ ε/3 := min_le_left _ _
    linarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ 3-δ by linarith)]
  obtain ⟨t, hta⟩ := pow_unbounded_of_one_lt (4/δ) (show (1:ℝ) < 2 by norm_num)
  let a : ℕ := 2^t
  have ha : 0 < a := by unfold a; positivity
  have hda : 4 ≤ (a:ℝ)*δ := by
    apply (div_le_iff₀ hd).mp
    simpa [a] using hta.le
  let R := 2*a^2
  have hR : 2 ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
  have hcoeff : (R:ℝ) ≤ δ * ((1-1/2)*(a:ℝ)^3) := by
    unfold R
    push_cast
    linarith [mul_le_mul_of_nonneg_right hda (sq_nonneg (a:ℝ))]
  refine ⟨R, hR, ?_⟩
  have h3 := scale hp hc hφ hf (a := 3) (by decide) hd
  have hs := scale hp hc hφ hf ha (δ := 1/2) (by norm_num)
  filter_upwards [eventually_gt_atTop t, dyadic_lower (f := f) hlow hd,
    powers.eventually h3, (sides.comp (tendsto_sub_atTop_nat t)).eventually hs]
    with r hr hl h3r hsr
  let q : ℕ := 3*2^r
  let p : ℕ := 3*2^(r-t)
  have hq : q = a*p := by
    unfold q a p
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hr.le]
  obtain ⟨m, hm⟩ : 2 ∣ p^2 := by
    have h2 : 2 ∣ 2^(r-t) := dvd_pow_self _ (by omega)
    exact dvd_pow (dvd_mul_of_dvd_right h2 3) (by decide)
  have hcard : q^2 = R*m := by rw [hq, mul_pow, hm]; unfold R; ring
  have hmain : (1-δ)^2 * (q:ℝ)^3 ≤ 2*(f q:ℝ) := by
    change (1-δ) * ((2^r:ℕ):ℝ)^3 ≤ 2 * (f (2^r):ℝ) at hl
    calc
      _ = (1-δ) * ((3:ℕ):ℝ)^3 * ((1-δ) * ((2^r:ℕ):ℝ)^3) := by
        unfold q; rw [Nat.cast_mul]; ring
      _ ≤ (1-δ) * ((3:ℕ):ℝ)^3 * (2 * (f (2^r):ℝ)) := by gcongr
      _ ≤ _ := by unfold q; linarith only [h3r]
  have hsmall : (R:ℝ) * (F (2*m):ℝ) ≤ δ * (f q:ℝ) := by
    rw [← hm, hq]
    calc
      _ ≤ δ * ((1-1/2)*(a:ℝ)^3) * (f p:ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
      _ = δ * ((1-1/2)*(a:ℝ)^3 * (f p:ℝ)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hsr hd.le
  refine ⟨m, hcard, ?_, ?_⟩
  · have hpos : 0 < (1-δ)^2 * (q:ℝ)^3 := by unfold q; positivity
    have : 0 < (f q:ℝ) := by linarith
    exact Nat.cast_pos.mp this
  · calc
      _ ≤ (1-δ)^3 * (q:ℝ)^3 + 2 * R * (F (2*m):ℝ) := by gcongr
      _ ≤ 2 * (f q : ℝ) := by
        linarith only [mul_le_mul_of_nonneg_left hmain hd1.le, hsmall]

/-! Finite graph argument. -/

variable {W V : Type} [Fintype W]

private lemma add_edge_bounded {G K : SimpleGraph W}
    {x y : W} (hk : K = G ⊔ edge x y) {B : ℕ} (hG : ∀ v, G.degree v ≤ B)
    (hx : G.degree x < B) (hy : G.degree y < B) (v : W) : K.degree v ≤ B := by
  by_cases hv : v = x ∨ v = y
  · have hsmall : G.degree v < B := hv.elim (fun h => h ▸ hx) (fun h => h ▸ hy)
    have hs : K.neighborFinset v ⊆ insert (if v = x then y else x) (G.neighborFinset v) := by
      intro z hz
      rw [mem_neighborFinset, hk, sup_adj, edge_adj] at hz
      rw [mem_insert, mem_neighborFinset]
      grind
    exact (card_le_card hs).trans ((card_insert_le _ _).trans hsmall)
  · have hs : K.neighborFinset v ⊆ G.neighborFinset v := by
      intro z hz
      rw [mem_neighborFinset, hk, sup_adj, edge_adj] at hz
      rw [mem_neighborFinset]
      grind
    exact (card_le_card hs).trans (hG v)

/-- Missing edges in a maximal bounded-degree subgraph have a saturated endpoint. -/
private lemma maximal_cap (J : SimpleGraph W) (B : ℕ) :
    ∃ G : SimpleGraph W, G ≤ J ∧ (∀ v, G.degree v ≤ B) ∧
      ∀ x y, J.Adj x y → ¬ G.Adj x y → B ≤ G.degree x ∨ B ≤ G.degree y := by
  let P (G : SimpleGraph W) := G ≤ J ∧ ∀ v, G.degree v ≤ B
  have hne : ∃ G, P G := ⟨⊥, bot_le, by simp [degree]⟩
  obtain ⟨G, _, hmax⟩ := (exists_isExtremal_iff_exists P).mpr hne
  obtain ⟨hle, hG⟩ := hmax.prop
  refine ⟨G, hle, hG, ?_⟩
  intro x y hJ hnot
  by_contra! h
  have hP : P (G ⊔ edge x y) := by
    refine ⟨sup_le hle ((edge_le_iff J).mpr (Or.inr hJ)), ?_⟩
    exact add_edge_bounded rfl hG h.1 h.2
  have hlt := G.lt_sup_edge x y hJ.ne hnot
  exact hlt.ne ((hmax.le_iff_eq hP).mp hlt.le)

private lemma induced_bound {H : SimpleGraph V} {J : SimpleGraph W} [DecidableRel J.Adj]
    (hJ : H.Free J) {s : Finset W} {n : ℕ} (hs : #s ≤ n) (hn : n ≤ Fintype.card W) :
    #{e ∈ J.edgeFinset | e.toFinset ⊆ s} ≤ extremalNumber n H := by
  obtain ⟨u, hsu, -, hu⟩ := exists_subsuperset_card_eq (subset_univ s) hs (by simpa using hn)
  calc
    _ ≤ #{e ∈ J.edgeFinset | e.toFinset ⊆ u} := by
      apply card_le_card
      intro e he
      exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans hsu⟩
    _ = #(J.induce ↑u).edgeFinset := card_filter_edgeFinset_toFinset_subset _
    _ ≤ extremalNumber (Fintype.card ↥u) H :=
      card_edgeFinset_le_extremalNumber (fun h => hJ (h.trans ⟨Copy.induce J u⟩))
    _ = extremalNumber n H := by rw [Fintype.card_coe, hu]

/-- Partition the vertices into `R` blocks of size `m`. The union of each block
with `S` has size at most `2*m`; the induced subgraphs on these unions cover
every deleted edge. -/
private lemma covered_bound {H : SimpleGraph V} {J G : SimpleGraph W}
    [DecidableRel J.Adj] [DecidableRel G.Adj] (hJ : H.Free J)
    {R m : ℕ} (hR : 2 ≤ R) (hcard : Fintype.card W = R*m)
    {S : Finset W} (hS : #S ≤ m)
    (hcover : ∀ x y, J.Adj x y → ¬ G.Adj x y → x ∈ S ∨ y ∈ S) :
    #J.edgeFinset ≤ #G.edgeFinset + R * extremalNumber (2*m) H := by
  let e : W ≃ Fin R × Fin m := Fintype.equivOfCardEq (by simp [hcard])
  let T (i : Fin R) := univ.image (fun j : Fin m => e.symm (i,j))
  have hT (v : W) : v ∈ T (e v).1 :=
    mem_image.mpr ⟨(e v).2, mem_univ _, by simp⟩
  let E (i : Fin R) := {z ∈ J.edgeFinset | z.toFinset ⊆ S ∪ T i}
  have hE (i : Fin R) : #(E i) ≤ extremalNumber (2*m) H := by
    apply induced_bound hJ
    · have ht : #(T i) ≤ m := card_image_le.trans (by simp)
      exact (card_union_le _ _).trans (by omega)
    · rw [hcard]
      exact Nat.mul_le_mul_right _ hR
  have hs : J.edgeFinset ⊆ G.edgeFinset ∪ univ.biUnion E := by
    intro z
    induction z using Sym2.inductionOn with
    | _ x y =>
      intro hxy
      rw [mem_union]
      by_cases hg : s(x, y) ∈ G.edgeFinset
      · exact Or.inl hg
      right
      have hxy' := (J.mem_edgeSet.mp (mem_edgeFinset.mp hxy))
      rw [mem_edgeFinset, mem_edgeSet] at hg
      have aux (i : Fin R) (hx : x ∈ S ∪ T i) (hy : y ∈ S ∪ T i) :
          s(x, y) ∈ univ.biUnion E := by
        refine mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hxy, ?_⟩⟩
        intro v hv
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact hx
        · exact hy
      rcases hcover x y hxy' hg with hx | hy
      · exact aux (e y).1 (mem_union_left _ hx) (mem_union_right _ (hT y))
      · exact aux (e x).1 (mem_union_right _ (hT x)) (mem_union_left _ hy)
  calc
    _ ≤ #G.edgeFinset + #(univ.biUnion E) := (card_le_card hs).trans (card_union_le _ _)
    _ ≤ #G.edgeFinset + ∑ i, #(E i) := Nat.add_le_add_left card_biUnion_le _
    _ ≤ #G.edgeFinset + ∑ _i : Fin R, extremalNumber (2*m) H :=
      Nat.add_le_add_left (sum_le_sum (fun i _ => hE i)) _
    _ = _ := by simp

private lemma cap_graph (H : SimpleGraph V) {R m q : ℕ} (hR : 2 ≤ R)
    (hq : 0 < q) (hcard : q^2 = R*m) (hpos : 0 < extremalNumber (q^2) H) :
    ∃ G : SimpleGraph (Fin (q^2)), H.Free G ∧ (∀ v, G.degree v ≤ R*q) ∧
      (q^3 ≤ 2 * #G.edgeFinset ∨
        extremalNumber (q^2) H ≤ #G.edgeFinset + R * extremalNumber (2*m) H) := by
  have hne : ∃ J : SimpleGraph (Fin (q^2)), H.Free J := by
    rw [← Fintype.card_fin (q^2), lt_extremalNumber_iff] at hpos
    obtain ⟨J, _, hJ, -⟩ := hpos
    exact ⟨J, hJ⟩
  obtain ⟨J, _, hmax⟩ := (exists_isExtremal_iff_exists H.Free).mpr hne
  obtain ⟨hJ, he⟩ := isExtremal_free_iff.mp hmax
  rw [Fintype.card_fin] at he
  obtain ⟨G, hle, hG, hsat⟩ := maximal_cap J (R*q)
  refine ⟨G, fun h => hJ (h.mono_right hle), hG, ?_⟩
  rcases le_or_gt (q^3) (2 * #G.edgeFinset) with h | h
  · exact Or.inl h
  right
  let S : Finset (Fin (q^2)) := {x ∈ univ | R*q ≤ G.degree x}
  have hS : #S ≤ m := by
    have hR0 : 0 < R := by omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < R*q by positivity)
    calc
      _ = ∑ _ ∈ S, R*q := by simp
      _ ≤ ∑ x ∈ S, G.degree x := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
      _ ≤ ∑ x, G.degree x := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
      _ ≤ q^3 := h.le
      _ = m*(R*q) := by rw [show q^3 = q^2*q by ring, hcard]; ring
  rw [← he]
  apply covered_bound hJ hR (by simpa using hcard) hS
  intro x y hx hn
  simpa only [S, mem_filter, mem_univ, true_and] using hsat x y hx hn

end Cap

/-- If extremalNumber H ≥ q²(q-1)/2 on q=2^k for all k>0 and the proposed asymptotics holds, then obtain near-extremal graphs of order (3*2^r)^2 and degree cap. -/
theorem capped {V : Type} [Fintype V] (H : SimpleGraph V)
    (hlow : ∀ k : ℕ, 0 < k → let q := 2^k; q^2*(q-1) ≤ 2 * extremalNumber (q^2) H)
    (hlim : ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n H : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ᶠ r : ℕ in atTop, let q := 3*2^r
      ∃ G : SimpleGraph (Fin (q^2)), H.Free G ∧
        (1-ε) * (q:ℝ)^3 ≤ 2 * G.edgeFinset.card ∧ (∀ v, G.degree v ≤ D*q) := by
  obtain ⟨α, c, -, hc, hlim⟩ := hlim
  obtain ⟨R, hR, hest⟩ := Cap.estimates (F := fun n => extremalNumber n H) hlow hc hlim hε
  refine ⟨R, ?_⟩
  filter_upwards [hest] with r hr
  let q : ℕ := 3*2^r
  obtain ⟨m, hcard, hpos, hbudget⟩ := hr
  obtain ⟨G, hG, hdeg, hsize⟩ := Cap.cap_graph H hR (show 0 < q by unfold q; positivity) hcard hpos
  refine ⟨G, hG, ?_, hdeg⟩
  rcases hsize with h | h
  · calc
      _ ≤ (q:ℝ)^3 := mul_le_of_le_one_left (by positivity) (by linarith)
      _ ≤ _ := by exact_mod_cast h
  · have h' : (extremalNumber (q^2) H : ℝ) ≤
        (G.edgeFinset.card:ℝ) + R * (extremalNumber (2*m) H:ℝ) := by exact_mod_cast h
    linarith only [h', hbudget]

end
end EP713
