import FormalConjecturesUtil

/-! # Regularizing extremal graphs when the extremal function has smooth power growth

Sampling a second small vertex set bounds the total degree of every small set of
vertices.  We give a deterministic form, using a partition of the complementary
endpoints.  The bounds are uniform over forbidden graphs when the exponent lies
in `[3/2,2]`; only the `eventually` cutoff can depend on the forbidden graph.
-/

open scoped Classical
open Finset Fintype SimpleGraph Filter Asymptotics Topology
namespace E713.SmoothTrim

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) {H : SimpleGraph W}

private lemma partition {m k : ℕ} (h : Fintype.card V ≤ m*k) :
    ∃ f : V → Fin m, ∀ i, #{x | f x = i} ≤ k := by
  obtain ⟨e⟩ := (Function.Embedding.nonempty_of_card_le (α := V) (β := Fin m × Fin k) (by simpa using h))
  refine ⟨fun x => (e x).1, fun i => ?_⟩
  let s : Finset V := {x | (e x).1 = i}
  let g (x : s) := (e x).2
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply e.injective
    exact Prod.ext ((mem_filter.mp x.2).2.trans (mem_filter.mp y.2).2.symm) hxy
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective g hg

omit [Fintype V] in
private lemma card_mask {s t U : Finset V} (hs : s ⊆ U) (ht : t ⊆ U) (hfree : H.Free G) :
    #((s ×ˢ t).filter fun p => G.Adj p.1 p.2) ≤ 2 * extremalNumber #U H := by
  let J := G.induce (U:Set V)
  have hJ : H.Free J := fun h => hfree (h.trans ⟨Copy.induce G _⟩)
  have hf : #J.edgeFinset ≤ extremalNumber #U H := by rw [← Fintype.card_coe U]; convert! card_edgeFinset_le_extremalNumber hJ; exact Iso.refl
  have he : 2*#J.edgeFinset = #((U ×ˢ U).filter fun p => G.Adj p.1 p.2) := by
    rw [J.two_mul_card_edgeFinset]
    apply card_bij (fun p _ => (p.1.1,p.2.1))
    · rintro ⟨x,y⟩ h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨x.2,y.2⟩,(mem_filter.mp h).2⟩
    · exact fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro p hp
      rcases mem_filter.mp hp with ⟨hm,ha⟩
      rcases mem_product.mp hm with ⟨h1,h2⟩
      exact ⟨(⟨p.1,h1⟩,⟨p.2,h2⟩),mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  refine (card_le_card (filter_subset_filter _ (product_subset_product hs ht))).trans ?_
  rw [← he]; gcongr

/-- Degree mass of a small set, using the extremal function at `2*k`.
This includes isolates in `H` and does not rely on monotonicity of `extremalNumber`. -/
theorem small_mass (hfree : H.Free G) {m k : ℕ} (hlo : 2*k ≤ Fintype.card V)
    (hhi : Fintype.card V ≤ m*k) (s : Finset V) (hs : #s ≤ k) :
    ∑ x ∈ s, G.degree x ≤ 2*m*extremalNumber (2*k) H := by
  obtain ⟨f,hf⟩ := partition hhi
  let pairs := (s ×ˢ (univ : Finset V)).filter fun p => G.Adj p.1 p.2
  have hpair : #pairs = ∑ x ∈ s, G.degree x := by
    simp only [pairs, card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [← card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext; simp
  rw [← hpair]
  have hsum := @card_eq_sum_card_fiberwise (V×V) (Fin m) _ (fun p => f p.2) pairs univ (by simp [Set.MapsTo])
  rw [hsum]
  calc
    _ ≤ ∑ _i : Fin m, 2*extremalNumber (2*k) H := by
      apply sum_le_sum
      intro i _
      let t : Finset V := {y | f y = i}
      obtain ⟨U,hu,hu'⟩ := exists_superset_card_eq (s:=s ∪ t)
        ((card_union_le s t).trans (by have := hf i; change #t ≤ k at this; omega : #s+#t ≤ 2*k)) hlo
      rw [← hu']
      apply le_trans _ (card_mask G ((Finset.subset_union_left (s₂:=t)).trans hu)
        ((Finset.subset_union_right (s₁:=s)).trans hu) hfree)
      apply card_le_card
      intro p hp
      obtain ⟨hp,hfp⟩ := mem_filter.mp hp
      rcases mem_filter.mp hp with ⟨hp,hap⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hp).1,mem_filter.mpr ⟨mem_univ _,hfp⟩⟩,hap⟩
    _ = _ := by simp; ring

/-- Keep precisely the edges whose endpoints have degree at most the cutoff. -/
noncomputable def cap (A : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ G.degree x ≤ A ∧ G.degree y ≤ A
  symm := ⟨fun _ _ ⟨h,h1,h2⟩ => ⟨h.symm,h2,h1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem cap_le (A : ℝ) : cap G A ≤ G := fun _ _ h => h.1

theorem degree_cap_le {A : ℝ} (hA : 0 ≤ A) (v : V) : ((cap G A).degree v : ℝ) ≤ A := by
  rcases le_or_gt (G.degree v : ℝ) A with hv|hv
  · exact (Nat.cast_le.mpr ((cap G A).degree_le_of_le (v:=v) (cap_le G A))).trans hv
  · have : (cap G A).neighborFinset v = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hv.not_ge ((mem_neighborFinset ..).mp hx).2.1
    rwa [← card_neighborFinset_eq_degree, this, Finset.card_empty, Nat.cast_zero]

theorem maxDegree_cap_le {A : ℝ} (hA : 0 ≤ A) : ((cap G A).maxDegree : ℝ) ≤ A := by
  rw [← Nat.le_floor_iff hA]
  exact (cap G A).maxDegree_le_of_forall_degree_le _ fun v =>
    (Nat.le_floor_iff hA).mpr (degree_cap_le G hA v)

/-- Number of discarded edges is at most the original degree mass on the hubs. -/
lemma cap_loss (A : ℝ) :
    #G.edgeFinset ≤ #(cap G A).edgeFinset + ∑ x ∈ {x | A < G.degree x}, G.degree x := by
  let B : Finset V := {x | A < G.degree x}
  have hp (v : V) : G.degree v ≤ (cap G A).degree v + #(B.bipartiteAbove G.Adj v) +
      if v ∈ B then G.degree v else 0 := by
    by_cases hv : v∈B
    · simp [hv]
    have hv' : G.degree v ≤ A := le_of_not_gt (show ¬A<G.degree v by simpa [B] using hv)
    simp only [if_neg hv, add_zero]
    have he : G.neighborFinset v = (cap G A).neighborFinset v ∪ B.bipartiteAbove G.Adj v := by
      ext z
      simp only [mem_union, mem_neighborFinset, B, bipartiteAbove, mem_filter, mem_univ, true_and]
      change _ ↔ G.Adj v z ∧ (G.degree v:ℝ) ≤ A ∧ (G.degree z:ℝ) ≤ A ∨ A < G.degree z ∧ G.Adj v z
      rcases le_or_gt (G.degree z : ℝ) A with hz | hz <;> simp_all [not_lt.mpr, not_le.mpr]
    rw [← G.card_neighborFinset_eq_degree, he]
    exact card_union_le ..
  have hsum := sum_le_sum (s:=univ) fun v _ => hp v
  rw [sum_add_distrib, sum_add_distrib, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, ←sum_filter] at hsum
  simp_rw [filter_mem_eq_inter, univ_inter] at hsum
  have eqd (v : V) : #(univ.bipartiteBelow G.Adj v) = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]; congr 1; ext z; simp [bipartiteBelow,G.adj_comm v]
  simp_rw [eqd] at hsum
  rw [G.sum_degrees_eq_twice_card_edges, (cap G A).sum_degrees_eq_twice_card_edges] at hsum
  change _ ≤ _ + ∑ x ∈ B, G.degree x
  omega

/-- A finite trimming inequality. `m` indexes the number of blocks used to upper-bound
incidences of high-degree vertices. -/
theorem cap_finite {m k : ℕ} {A : ℝ} (hfree : H.Free G) (hlo : 2*k ≤ Fintype.card V)
    (hhi : Fintype.card V ≤ m*k) (hA : 0 < A) (he : 2*(#G.edgeFinset : ℝ) ≤ k*A) :
    #G.edgeFinset ≤ #(cap G A).edgeFinset + 2*m*extremalNumber (2*k) H := by
  let B : Finset V := {x | A < G.degree x}
  have hsum : (#B : ℝ) * A ≤ ∑ v ∈ B, (G.degree v : ℝ) := by
    calc
      _ = ∑ _v ∈ B, A := by simp
      _ ≤ _ := sum_le_sum fun v hv => (show A < _ from (mem_filter.mp hv).2).le
  have hmax : (∑ v ∈ B, (G.degree v : ℝ)) ≤ 2*(#G.edgeFinset : ℝ) := by
    rw [←Nat.cast_two, ←Nat.cast_mul, ← sum_degrees_eq_twice_card_edges, Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg B.subset_univ (fun _ _ _ => by positivity)
  have hB : #B ≤ k := by exact_mod_cast le_of_mul_le_mul_right ((hsum.trans hmax).trans he) hA
  exact (cap_loss G A).trans (Nat.add_le_add_left (small_mass G hfree hlo hhi B hB) _)

private lemma two_upper {c α : ℝ} (hc : 0 < c)
    (h : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H:ℝ)) (fun n : ℕ => c*(n:ℝ)^α)) :
    ∀ᶠ n : ℕ in atTop, (extremalNumber n H:ℝ) ≤ 2*c*(n:ℝ)^α := by
  obtain ⟨f,ht,hf⟩ := isEquivalent_iff_exists_eq_mul.mp h
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),hf] with n hn he
  change _ = f n * (c*n^α) at he
  rw [he, mul_assoc]
  exact mul_le_mul_of_nonneg_right hn.le (by positivity)

/-- **Uniform high-degree truncation under a power law.** For a fixed `m ≥ 4`, at most
`64 / sqrt m` in units `c n^α` of the edges are lost by capping maximum degree at
`4 m c n^(α-1)`. This applies simultaneously to *all* `H`-free graphs of order `n`.
The constants are independent of `H`, `α`, and `c`. -/
theorem eventually_cap {c α : ℝ} (hα : 3/2 ≤ α) (hα' : α ≤ 2) (hc : 0 < c)
    (h : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H:ℝ)) (fun n : ℕ => c*(n:ℝ)^α))
    (m : ℕ) (hm : 4 ≤ m) : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), H.Free G →
      let A := 4*m*c*(n:ℝ)^(α-1)
      (G.edgeFinset.card:ℝ) ≤ (cap G A).edgeFinset.card + (64/Real.sqrt m)*c*(n:ℝ)^α ∧
      ((cap G A).maxDegree:ℝ) ≤ A := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (two_upper hc h)
  filter_upwards [eventually_ge_atTop (m * (N+1))] with n hn
  have hm0 : 0 < m := by omega
  have hm1 : 0 < (m:ℝ) := by positivity
  have hnm : m ≤ n := (Nat.le_mul_of_pos_right m (Nat.succ_pos _)).trans hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hm0.trans_le hnm
  have hNn : N ≤ n := by nlinarith
  let k := n/m+1
  have hmkn : n ≤ m*k := (Nat.lt_mul_div_succ n hm0).le
  have hkn2 : m*k ≤ 2*n := by
    have hmod := Nat.div_add_mod n m
    dsimp [k]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hk2 : 2*k ≤ n := by nlinarith only [hkn2,Nat.mul_le_mul_right k hm]
  have hNk : N ≤ 2*k := by nlinarith only [hmkn,hn,hm0]
  intro G hfree
  let A := 4*m*c*(n:ℝ)^(α-1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨?_, maxDegree_cap_le G hA.le⟩
  change (#G.edgeFinset:ℝ) ≤ #(cap G A).edgeFinset + _
  have dG : (2:ℝ)*(#G.edgeFinset:ℝ) ≤ k*A := calc
    _ ≤ 2*(extremalNumber n H:ℝ) := by
      gcongr
      exact_mod_cast (by simpa using card_edgeFinset_le_extremalNumber hfree)
    _ ≤ 2*(2*c*(n:ℝ)^α) := by gcongr; exact hN n hNn
    _ ≤ _ := by
      dsimp [A]
      have w : (n:ℝ)^(α-1)*n = (n:ℝ)^α := by rw [Real.rpow_sub hn0, Real.rpow_one, div_mul_cancel₀ _ hn0.ne']
      have hr : (n:ℝ) ≤ m*k := by exact_mod_cast hmkn
      nlinarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 4*c*(n:ℝ)^(α-1) by positivity),
        congrArg (4*c*·) w]
  have F := cap_finite G hfree (by simpa only [Fintype.card_fin] using hk2) (by simpa only [Fintype.card_fin] using hmkn) hA dG
  have hF : (#G.edgeFinset:ℝ) ≤ #(cap G A).edgeFinset + 2*m*(extremalNumber (2*k) H:ℝ) := by exact_mod_cast F
  apply hF.trans
  gcongr 1
  have hk2r : (2*k:ℝ) ≤ (4*n:ℝ)/m := (le_div_iff₀ hm1).mpr <| by exact_mod_cast (by nlinarith only [hkn2] : 2*k*m ≤ 4*n)
  have he' : (extremalNumber (2*k) H:ℝ) ≤ 2*c*((4*n:ℝ)/m)^α := calc
    _ ≤ 2*c*(↑(2*k):ℝ)^α := hN _ hNk
    _ ≤ _ := by push_cast; gcongr
  calc
    2*m*(extremalNumber (2*k) H:ℝ) ≤ 2*m*(2*c*((4*n:ℝ)/m)^α) := by gcongr
    _ ≤ _ := by
      have hmge : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have h4 : (4:ℝ)^α ≤ 16 := calc
        _ ≤ 4^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα'
        _ = _ := by norm_num
      have heM : (m:ℝ)*Real.sqrt m ≤ (m:ℝ)^α := by
        rw [Real.sqrt_eq_rpow]
        calc
          _ = (m:ℝ)^(1+1/2 : ℝ) := by rw [Real.rpow_add hm1, Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hmge (by linarith)
      rw [Real.div_rpow (by positivity) hm1.le, Real.mul_rpow (by norm_num) hn0.le]
      have hpow := Real.rpow_pos_of_pos hm1 α
      have hsrt := Real.sqrt_pos.mpr hm1
      field_simp
      nlinarith only [heM, mul_le_mul_of_nonneg_right h4 (show 0 ≤ 4*m*Real.sqrt m by positivity)]

end E713.SmoothTrim
