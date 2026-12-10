import FormalConjecturesUtil

/-! Degree bounds don't affect the power-law dichotomy: spanning restriction and deterministic cap. -/
set_option backward.isDefEq.respectTransparency false
namespace Trim
open SimpleGraph Filter Asymptotics Fintype Finset
open scoped Classical Topology
noncomputable section
local instance (priority := 2500) decidRel {V : Type*} (G : SimpleGraph V) : DecidableRel G.Adj :=
  fun _ _ => Classical.propDecidable _
local instance (priority := 2500) edgeInst {V : Type*} [Fintype V] (G : SimpleGraph V) : Fintype G.edgeSet :=
  G.fintypeEdgeSet

/-- Isolate the vertices outside `U`. -/
def onSet {V : Type*} (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl x h := G.loopless.irrefl x h.1

lemma onSet_le {V : Type*} (G : SimpleGraph V) (U : Set V) : onSet G U ≤ G := fun _ _ h => h.1

variable {V : Type*} [Fintype V]
lemma edges_onSet (G : SimpleGraph V) (U : Finset V) :
    (onSet G (U : Set V)).edgeFinset = G.edgeFinset.filter (·.toFinset ⊆ U) := by
  ext e
  induction e using Sym2.ind with | _ x y =>
    simp only [mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff]
    rfl

lemma card_edges_onSet (G : SimpleGraph V) (U : Finset V) :
    (onSet G U).edgeFinset.card = (G.induce (U : Set V)).edgeFinset.card := by
  rw [edges_onSet, G.card_filter_edgeFinset_toFinset_subset]

lemma degree_onSet_of_notMem (G : SimpleGraph V) (U : Set V) {x : V} (hx : x ∉ U) :
    (onSet G U).degree x = 0 := by
  rw [← card_neighborFinset_eq_degree]
  rw [Finset.card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr; intro y hy
  exact hx ((mem_neighborFinset ..).mp hy).2.1

/-- Sum of cardinalities of edges at a vertex cover bounds the total edge count. -/
lemma card_le_cover (G : SimpleGraph V) (U : Finset V)
    (hU : ∀ x y, G.Adj x y → x ∈ U ∨ y ∈ U) : G.edgeFinset.card ≤ ∑ v ∈ U, G.degree v := by
  calc
    _ ≤ (U.biUnion (fun v => G.incidenceFinset v)).card := card_le_card (by
      intro e he
      induction e using Sym2.ind with | _ x y =>
        have hxy := mem_edgeFinset.mp he
        rcases hU x y hxy with hx|hy
        · exact mem_biUnion.mpr ⟨_,hx,by simpa [incidenceFinset_eq_filter] using he⟩
        · exact mem_biUnion.mpr ⟨_,hy,by simpa [incidenceFinset_eq_filter] using he⟩)
    _ ≤ _ := by simpa using card_biUnion_le (s := U) (t := fun v => G.incidenceFinset v)

/-- There is a maximal bounded-degree subgraph, costing at most a factor `1+2D/k`. -/
lemma compress (G : SimpleGraph V) {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (k : ℕ) :
    ∃ J : SimpleGraph V, J ≤ G ∧ (∀ v, J.degree v ≤ k) ∧
      k * G.edgeFinset.card ≤ (k + 2*D) * J.edgeFinset.card := by
  let f (J : SimpleGraph V) := J.edgeFinset.card
  let S := univ.filter (fun J : SimpleGraph V => J ≤ G ∧ ∀ v, J.degree v ≤ k)
  have hbot : (⊥ : SimpleGraph V) ∈ S := by simp [S]
  obtain ⟨J, hJ, hmax⟩ := exists_max_image S f ⟨_, hbot⟩
  obtain ⟨hjg,hjd⟩ : J ≤ G ∧ ∀ v, J.degree v ≤ k := (mem_filter.mp hJ).2
  refine ⟨J, hjg, hjd, ?_⟩
  let U := univ.filter (fun v => J.degree v = k)
  have hs : ∀ x y, (G \ J).Adj x y → x ∈ U ∨ y ∈ U := by
    intro x y hxy
    obtain ⟨he,hn⟩ := hxy
    by_contra! hh
    have hx : J.degree x < k := lt_of_le_of_ne (hjd x) (by simpa [U] using hh.1)
    have hy : J.degree y < k := lt_of_le_of_ne (hjd y) (by simpa [U] using hh.2)
    have hn' : x ≠ y := he.ne
    let J' := J ⊔ edge x y
    have hcap (z) : J'.degree z ≤ k := by
      rw [← card_neighborFinset_eq_degree]
      change (neighborFinset (J ⊔ edge x y) z).card ≤ k
      rw [neighborFinset_sup]
      by_cases hz : z = x
      · subst z
        apply (card_union_le ..).trans
        have h1 : (edge x y).neighborFinset x ⊆ {y} := by intro w hw; simp_all [edge_adj]
        have h2 := card_le_card h1
        simp only [card_singleton] at h2
        rw [card_neighborFinset_eq_degree J]; omega
      · by_cases hz' : z = y
        · subst z
          apply (card_union_le ..).trans
          have h1 : (edge x y).neighborFinset y ⊆ {x} := by intro w hw; simp_all [edge_adj]
          have h2 := card_le_card h1
          simp only [card_singleton] at h2
          rw [card_neighborFinset_eq_degree]; omega
        · have hz'' : (edge x y).neighborFinset z = ∅ := by
            ext w; simp [edge_adj, hz, hz']
          simpa [hz''] using hjd z
    have hj' : J' ∈ S := by
      simp only [S,mem_filter,mem_univ,true_and]; exact ⟨sup_le hjg (G.edge_le_iff.mpr (Or.inr he)),hcap⟩
    have := hmax J' hj'
    dsimp only [f,J'] at this
    exact (not_lt_of_ge this) (card_lt_card (edgeFinset_ssubset_edgeFinset.mpr (J.lt_sup_edge x y hn' hn)))
  have hdeg (v) : (G \ J).degree v ≤ D :=
    le_trans (SimpleGraph.degree_le_of_le (v:=v) (sdiff_le : G \ J ≤ G)) (hD v)
  have hv := (card_le_cover (G \ J) U hs).trans (sum_le_sum (fun i (_ : i ∈ U) => by convert! hdeg i using 1))
  simp only [sum_const, nsmul_eq_mul] at hv
  have hw : U.card * k ≤ 2 * J.edgeFinset.card := by
    rw [← J.sum_degrees_eq_twice_card_edges]
    calc
      _ = ∑ i ∈ U, J.degree i := by
        rw [← Nat.nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun i hi => (mem_filter.mp hi).2.symm
      _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have he : G.edgeFinset.card = (G \ J).edgeFinset.card + J.edgeFinset.card := by
    have hEq : (G \ J).edgeFinset = G.edgeFinset \ J.edgeFinset := by ext e; simp [mem_edgeFinset]
    rw [hEq,card_sdiff_add_card_eq_card (edgeFinset_subset_edgeFinset.mpr hjg)]
  calc
    _ = k * (G \ J).edgeFinset.card + k * J.edgeFinset.card := by rw [he,mul_add]
    _ ≤ k * (U.card*D) + k * J.edgeFinset.card := by
      gcongr; assumption
    _ = U.card*k*D + k*J.edgeFinset.card := by ring
    _ ≤ (2*J.edgeFinset.card)*D + k*J.edgeFinset.card := by gcongr
    _ = _ := by ring

/-- Integer intervals of length `k`, enough to partition a finite host without randomness. -/
private def piece {n : ℕ} (k i : ℕ) : Finset (Fin n) := univ.filter (fun x => (x:ℕ)/k=i)

private lemma card_piece {n k : ℕ} (hk : 0 < k) (i : ℕ) : (piece (n:=n) k i).card ≤ k := by
  apply LE.le.trans_eq _ (card_range k)
  apply card_le_card_of_injOn (fun x : Fin n => (x:ℕ) % k)
  · exact fun x _ => mem_range.mpr (Nat.mod_lt _ hk)
  · intro x hx y hy hxy
    have hx' : (x:ℕ)/k=i := (mem_filter.mp hx).2
    have hy' : (y:ℕ)/k=i := (mem_filter.mp hy).2
    change (x:ℕ)%k=(y:ℕ)%k at hxy
    apply Fin.ext
    calc
      (x:ℕ) = ((x:ℕ)/k)*k + ((x:ℕ)%k) := (Nat.div_add_mod' ..).symm
      _ = (y:ℕ) := by rw [hx',←hy',hxy]; apply Nat.div_add_mod'

variable {W : Type*} {H : SimpleGraph W}
private lemma card_trim_le {n k L : ℕ} (hk : 0 < k) (hn : n ≤ L*k) (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (ha : A.card ≤ k) (hfree : H.Free G) (b : ℝ)
    (hb : ∀ m, m ≤ 2*k → (extremalNumber m H : ℝ) ≤ b) :
    (G.edgeFinset.card : ℝ) ≤ (onSet G (Aᶜ : Finset (Fin n))).edgeFinset.card + (L:ℝ)*b := by
  let T (i : ℕ) := A ∪ piece k i
  let I (i : ℕ) := onSet G (T i)
  have hcard (i) : (T i).card ≤ 2*k := (card_union_le ..).trans (by linarith [card_piece (n:=n) hk i])
  have hcover : G.edgeFinset ⊆ (onSet G (Aᶜ : Finset (Fin n))).edgeFinset ∪
      ((range L).biUnion fun i => (I i).edgeFinset) := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
      have he' : G.Adj x y := (G.mem_edgeSet).mp (mem_edgeFinset.mp he)
      have hdiv (v : Fin n) : (v:ℕ)/k < L := (Nat.div_lt_iff_lt_mul hk).mpr (v.isLt.trans_le hn)
      rw [mem_union]
      by_cases hx : x ∈ A
      · right
        refine mem_biUnion.mpr ⟨_,mem_range.mpr (hdiv y), ?_⟩
        apply mem_edgeFinset.mpr; apply (SimpleGraph.mem_edgeSet _).mpr
        exact ⟨he',mem_union_left _ hx,mem_union_right _ (by simp [piece])⟩
      · by_cases hy : y ∈ A
        · right
          refine mem_biUnion.mpr ⟨_,mem_range.mpr (hdiv x), ?_⟩
          apply mem_edgeFinset.mpr; apply (SimpleGraph.mem_edgeSet _).mpr
          exact ⟨he',mem_union_right _ (by simp [piece]),mem_union_left _ hy⟩
        · left
          apply mem_edgeFinset.mpr; apply (SimpleGraph.mem_edgeSet _).mpr
          exact ⟨he',mem_compl.mpr hx,mem_compl.mpr hy⟩
  have hci (i : ℕ) : ((I i).edgeFinset.card : ℝ) ≤ b := by
    dsimp only [I]; rw [card_edges_onSet]
    have h' : H.Free (G.induce (T i)) := fun h => hfree <| h.trans ⟨Copy.induce G (T i)⟩
    have h'' := card_edgeFinset_le_extremalNumber h'
    convert! (show ((G.induce ↑(T i)).edgeFinset.card : ℝ) ≤ (extremalNumber (Fintype.card (T i)) H : ℝ) by exact_mod_cast h'').trans (hb _ (by simpa using hcard i)) using 4
  have hc := (card_le_card hcover).trans ((card_union_le ..).trans <| add_le_add le_rfl card_biUnion_le)
  calc
    _ ≤ ((onSet G (Aᶜ : Finset (Fin n))).edgeFinset.card : ℝ) + ∑ i ∈ range L, ((I i).edgeFinset.card:ℝ) := by exact_mod_cast hc
    _ ≤ ((onSet G (Aᶜ : Finset (Fin n))).edgeFinset.card : ℝ) + ∑ i ∈ range L, b := by gcongr with i hi; exact hci i
    _ = _ := by simp

/-- Isolating high degree vertices: the loss costs at most `L·ex(2⌊n/L⌋+2,H)`
when written with a monotone upper bound `b` for the smaller extremal numbers. -/
lemma trim_finite {n L : ℕ} (hL : 0 < L) (G : SimpleGraph (Fin n)) (hg : H.Free G) (b : ℝ)
    (hb : ∀ m, m ≤ 2*(n/L+1) → (extremalNumber m H : ℝ) ≤ b) :
    ∃ J : SimpleGraph (Fin n), J ≤ G ∧ (∀ v, n*J.degree v ≤ 2*L*G.edgeFinset.card) ∧
      (G.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + (L:ℝ)*b := by
  let A := univ.filter (fun v => 2*L*G.edgeFinset.card < n*G.degree v)
  let J := onSet G (Aᶜ : Finset (Fin n))
  have hsmall : A.card ≤ n/L+1 := by
    by_cases hNo : G.edgeFinset.card = 0
    · have hgbot := edgeFinset_eq_empty.mp (card_eq_zero.mp hNo)
      simp [A,hgbot]
    have hs : A.card * (2*L*G.edgeFinset.card) ≤ n*(2*G.edgeFinset.card) := calc
      _ = ∑ _v ∈ A, 2*L*G.edgeFinset.card := by simp
      _ ≤ ∑ v ∈ A, n*G.degree v := sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
      _ ≤ ∑ v, n*G.degree v := sum_le_univ_sum_of_nonneg (fun _ => by positivity)
      _ = _ := by rw [← mul_sum, G.sum_degrees_eq_twice_card_edges]
    have hmul : A.card * L * (2*G.edgeFinset.card) ≤ n*(2*G.edgeFinset.card) := by convert hs using 1; ring
    have hh := Nat.le_of_mul_le_mul_right hmul (by positivity)
    exact (Nat.le_div_iff_mul_le hL).mpr hh |>.trans (by omega)
  refine ⟨J,onSet_le .., ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ A
    · have hv' : v ∉ (↑(Aᶜ) : Set (Fin n)) := by simpa using hv
      simp [J, degree_onSet_of_notMem _ _ hv']
    · exact (Nat.mul_le_mul_left _ <| SimpleGraph.degree_le_of_le <| onSet_le G _).trans
        (by simpa [A] using hv)
  · apply card_trim_le (k:=n/L+1) (by positivity) _ G A hsmall hg b hb
    simpa only [Nat.mul_succ] using
      (show n ≤ L*(n/L)+L by have := Nat.mod_lt n hL; have := Nat.div_add_mod n L; omega)

abbrev powLaw (H : SimpleGraph W) (a c : ℝ) :=
  (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop] (fun n => c * (n : ℝ)^a)

lemma ratio {a c : ℝ} (hc : 0<c) (hp : powLaw H a c) :
    Tendsto (fun n : ℕ => (extremalNumber n H : ℝ)/(n:ℝ)^a) atTop (𝓝 c) := by
  have hz : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^a ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using (by positivity)
  have h := (isEquivalent_iff_tendsto_one hz).mp hp
  have h' := h.const_mul c
  rw [mul_one] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp; field_simp

private lemma bound_shift {a : ℝ} (ha : 0 ≤ a) {f : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ᶠ n : ℕ in atTop, f n ≤ b*(n:ℝ)^a) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, f n ≤ B*((n:ℝ)+1)^a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  let B := (1+b) + ∑ n ∈ range N, |f n|
  have hsum : 0 ≤ ∑ n ∈ range N, |f n| := by positivity
  have hB : b ≤ B := by dsimp [B]; linarith
  refine ⟨B,by dsimp [B]; positivity, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · apply (hN n hn).trans
    gcongr
    linarith
  · have hnf := single_le_sum (fun (i : ℕ) (_ : i ∈ range N) => abs_nonneg (f i)) (mem_range.mpr (lt_of_not_ge hn))
    apply (le_abs_self (f n)).trans <| hnf.trans <| LE.le.trans _ ?_
    · exact B
    · dsimp [B]; linarith
    · apply le_mul_of_one_le_right (by positivity : 0 ≤ B)
      exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) n]) ha

/-- Under a proposed superlinear power law (with arbitrary exponent), one may demand
bounded maximum degree relative to the average with arbitrarily small edge loss. -/
theorem bounded_scale {a c : ℝ} (ha : 1<a) (hc : 0<c) (hp : powLaw H a c)
    {ε : ℝ} (hε : 0<ε) (hεc : ε<c) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∃ J : SimpleGraph (Fin n), H.Free J ∧
      (∀ v, (J.degree v : ℝ) ≤ C*(n:ℝ)^(a-1)) ∧
      (c-ε)*(n:ℝ)^a ≤ (J.edgeFinset.card : ℝ) := by
  have hrat := ratio hc hp
  have hub : ∀ᶠ n : ℕ in atTop, (extremalNumber n H : ℝ) ≤ (2*c)*(n:ℝ)^a := by
    filter_upwards [hrat.eventually_lt_const (show c<2*c by linarith), eventually_gt_atTop (0:ℕ)] with n h hn
    exact (div_le_iff₀ (by positivity)).mp h.le
  have hlt : ∀ᶠ n : ℕ in atTop, (c-ε/2)*(n:ℝ)^a < (extremalNumber n H : ℝ) := by
    filter_upwards [hrat.eventually_const_lt (show c-ε/2<c by linarith), eventually_gt_atTop (0:ℕ)] with n h hn
    exact (lt_div_iff₀ (by positivity)).mp h
  obtain ⟨B,hB,hb⟩ := bound_shift (by linarith : 0≤a) (by positivity : 0≤2*c) hub
  have hll := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (B*5^a)
  rw [mul_zero] at hll
  obtain ⟨L,hL,hcoef⟩ := ((eventually_gt_atTop (0:ℕ)).and (hll.eventually_lt_const (half_pos hε))).exists
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hcoef' : (L:ℝ) * (B*5^a) / (L:ℝ)^a ≤ ε/2 := by
    dsimp only [Function.comp_apply] at hcoef
    rw [Real.rpow_neg hLr.le, Real.rpow_sub_one hLr.ne', inv_div, ← mul_div_assoc,
      mul_comm (B*5^a)] at hcoef
    exact hcoef.le
  refine ⟨4*L*c, by positivity, ?_⟩
  filter_upwards [hub,hlt,eventually_ge_atTop L] with n hnu hnl hn
  have hn' : 0 < n := hL.trans_le hn
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hnlr : (L:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (↑(n/L) : ℝ) * L ≤ n := by exact_mod_cast Nat.div_mul_le_self n L
  have hbnd (m : ℕ) (hm : m ≤ 2*(n/L+1)) : (extremalNumber m H : ℝ) ≤ B*(5*(n:ℝ)/L)^a := by
    apply (hb m).trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    apply Real.rpow_le_rpow (by positivity) _ (by linarith : 0≤a)
    rw [le_div_iff₀ hLr]
    have hr : (m:ℝ) ≤ 2*((n/L:ℕ):ℝ) + 2 := by exact_mod_cast (by omega : m ≤ 2*(n/L)+2)
    nlinarith [mul_le_mul_of_nonneg_right hr hLr.le]
  have hTotal : (L:ℝ)*(B*(5*(n:ℝ)/L)^a) ≤ ε/2*(n:ℝ)^a := calc
    _ = ((L:ℝ)*(B*5^a)/(L:ℝ)^a)*(n:ℝ)^a := by
      rw [Real.div_rpow (by positivity) hLr.le, Real.mul_rpow (by norm_num) hnr.le]; ring
    _ ≤ _ := by gcongr
  have hpos : 0 ≤ c-ε/2 := by linarith
  nth_rw 2 [← Fintype.card_fin n] at hnl
  rw [lt_extremalNumber_iff_of_nonneg (V:=Fin n) H (by positivity)] at hnl
  obtain ⟨G,dec,hG,hcard⟩ := hnl
  have hgc : (c-ε/2)*(n:ℝ)^a < (G.edgeFinset.card:ℝ) := by convert! hcard using 5
  obtain ⟨J,hjg,hjd,hje⟩ := trim_finite hL G hG _ hbnd
  have hcge : (G.edgeFinset.card:ℝ) ≤ (2*c)*(n:ℝ)^a := calc
    _ ≤ (extremalNumber n H : ℝ) := by
      norm_cast
      convert! (card_edgeFinset_le_extremalNumber hG) using 6 <;> try simp
      exact .refl
    _ ≤ _ := hnu
  refine ⟨J,(fun h => hG (h.mono_right hjg)), ?_, ?_⟩
  · intro v
    rw [Real.rpow_sub_one hnr.ne', ← mul_div_assoc, le_div_iff₀ hnr]
    have hv : (n:ℝ)*J.degree v ≤ 2*(L:ℝ)*G.edgeFinset.card := by exact_mod_cast hjd v
    nlinarith [mul_le_mul_of_nonneg_left hcge (by positivity : (0:ℝ) ≤ 2*L)]
  · nlinarith

/-- Capping at the square-root scale is legitimate even when the asserted extremal
exponent exceeds 3/2. Then any *fixed* target leading coefficient is attainable. -/
theorem bounded_degree_hosts {a c A : ℝ} (ha : 3/2 ≤ a) (hc : 0 < c) (hA : 0 < A)
    (hg : a = 3/2 → A < c) (hp : powLaw H a c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), H.Free G ∧
      (∀ v, (G.degree v : ℝ) ≤ K*Real.sqrt n) ∧
      A*(n:ℝ)^(3/2:ℝ) ≤ (G.edgeFinset.card:ℝ) := by
  rcases eq_or_lt_of_le ha with h|h
  · subst a
    have hAc := hg rfl
    obtain ⟨C,hC,hf⟩ := bounded_scale (by norm_num : (1:ℝ)<3/2) hc hp
      (sub_pos.mpr hAc) (show c-A<c by linarith)
    refine ⟨C,hC, ?_⟩
    filter_upwards [hf] with n hn
    obtain ⟨G,hG,hd,he⟩ := hn
    exact ⟨G,hG,(fun v => by simpa [Real.sqrt_eq_rpow,show (3/2:ℝ)-1=1/2 by norm_num] using hd v), by simpa using he⟩
  · obtain ⟨C,hC,hf⟩ := bounded_scale (by linarith : 1 < a) hc hp (half_pos hc) (show c/2<c by linarith)
    let T : ℝ := 2*A*(2*C+3)/c
    have hT : 0 < T := by dsimp [T]; positivity
    refine ⟨T+1, by positivity, ?_⟩
    have hratio := (tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [hf,hratio.eventually_ge_atTop (T+1),eventually_ge_atTop (1:ℕ)] with n hn hgrowth hn1
    obtain ⟨G,hG,hd,he⟩ := hn
    have hnr : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
    have hnpos : 0 < (n:ℝ) := by linarith
    let q : ℝ := Real.sqrt n
    let R : ℝ := (n:ℝ)^(a-1)
    have hq : 1 ≤ q := Real.one_le_sqrt.mpr hnr
    have hR : 1 ≤ R := Real.one_le_rpow hnr (by linarith)
    let D := ⌈C*R⌉₊
    let k := ⌈T*q⌉₊
    have hD : (D:ℝ) ≤ (C+1)*R := by
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ C*R)
      dsimp [D]; linarith
    have hk : (k:ℝ) ≤ (T+1)*q := by
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ T*q)
      dsimp [k]; linarith
    have hqR : (T+1)*q ≤ R := by
      dsimp only [R,q]; rw [Real.sqrt_eq_rpow]
      rw [show a-1=(a-3/2)+(1/2) by ring,Real.rpow_add hnpos]
      exact mul_le_mul_of_nonneg_right hgrowth (by positivity)
    have hgD (v) : G.degree v ≤ D := by exact_mod_cast (hd v).trans (Nat.le_ceil (C*R))
    obtain ⟨J,hjg,hjd,hje⟩ := compress G hgD k
    refine ⟨J,(fun z => hG (z.mono_right hjg)),(fun v => (Nat.cast_le.mpr (hjd v)).trans hk), ?_⟩
    have hje' : (k:ℝ)*G.edgeFinset.card ≤ ((k:ℝ)+2*D)*J.edgeFinset.card := by exact_mod_cast hje
    have hu : (k:ℝ) + 2*D ≤ (2*C+3)*R := by linarith [hk.trans hqR]
    have he' : c/2*(n:ℝ)^a ≤ G.edgeFinset.card := by linarith
    have haR : (n:ℝ)^a = R*n := by dsimp [R]; rw [Real.rpow_sub_one hnpos.ne', div_mul_cancel₀ _ hnpos.ne']
    have hnq : (n:ℝ)^(3/2:ℝ) = q*n := by
      rw [show (3/2:ℝ)=(1/2)+1 by norm_num,Real.rpow_add_one hnpos.ne',← Real.sqrt_eq_rpow]
    apply le_of_mul_le_mul_left (a:=(2*C+3)*R) _ (by positivity : 0 < (2*C+3)*R)
    calc
      _ = (T*q)*(c/2*(n:ℝ)^a) := by rw [haR,hnq]; dsimp [T]; field_simp <;> ring
      _ ≤ (k:ℝ)*G.edgeFinset.card := by
        exact mul_le_mul (Nat.le_ceil (T*q)) he' (by positivity) (by positivity)
      _ ≤ _ := hje'.trans <| mul_le_mul_of_nonneg_right hu (by positivity)

end
end Trim
#print axioms Trim.bounded_degree_hosts
