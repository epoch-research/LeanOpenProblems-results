import Submission.CompressRoutePath

/-! Protected routing inside each original bank and expansion of the enlarged,
post-routing bank. `D` may be either `T²` or the oracle's larger budget `T⁸`. -/

namespace Erdos184.Local
open Finset SimpleGraph
open scoped Classical
variable {V I : Type*}
set_option exponentiation.threshold 10110

/-- Saturation is forbidden only internally; protected vertices are forbidden entirely. -/
noncomputable def routeAllowed (S : Finset V) (J : Edges V) (W : Finset V) (L : ℕ)
    (x y : V) := S \ (W ∪ (routeSat J S L \ {x,y}))

theorem routeAllowed_expands {B : Bank V} {J : Edges V} {W : Finset V} {x y : V} {T D : ℕ}
    (ht : 1024 ≤ T) (hD : D ≤ T^8) (hs : B.verts.card ≤ T^10020)
    (he : Expands B.edges B.verts (T^9990)) (hj : J.card ≤ B.verts.card*D*T^35)
    (hd : ∀ v ∈ B.verts, (neighbors J B.verts v).card ≤ T^9800+2+D) (hw : W.card ≤ 2*T^9800+2) :
    Expands (B.edges \ J) (routeAllowed B.verts J W (T^9800) x y) (T^9989) := by
  classical
  let S := B.verts
  let K := routeAllowed S J W (T^9800) x y
  have hk : K ⊆ S := sdiff_subset
  have hdel : S \ K ⊆ W ∪ routeSat J S (T^9800) := by
    intro v hv
    have ⟨hvs, hvk⟩ := mem_sdiff.mp hv
    have hfor : v ∈ W ∪ (routeSat J S (T^9800) \ {x,y}) := by
      by_contra hn
      exact hvk (mem_sdiff.mpr ⟨hvs, hn⟩)
    exact (mem_union.mp hfor).elim (mem_union_left _) (fun h => mem_union_right _ (mem_sdiff.mp h).1)
  have bound := (card_le_card hdel).trans (card_union_le ..)
  have sat := routeSat_card ht hD hs hj
  have loss := route_scale_loss ht
  apply route_delete_expands he hk (fun v hv => hd v (hk hv))
  change T^9989 + (T^9800+2+D) + (S \ K).card ≤ T^9990
  change (routeSat J S (T^9800)).card ≤ T^264 at sat
  omega

/-- A certificate directly usable as the replacement for a virtual arc. `degree`
counts the exact load increment, not just an upper bound. -/
structure BankRoute (B : Bank V) (J : Edges V) (W : Finset V) (L ℓ : ℕ) (x y : V)
    (P : List (Arc V I)) : Prop where
  nonempty : P ≠ []
  chain : Chain x P y
  simple : (points P y).Nodup
  edges_nodup : (P.map Arc.edge).Nodup
  length_le : P.length ≤ ℓ
  real : ∀ a ∈ P, a.mark = none
  fresh : ∀ a ∈ P, a.edge ∈ B.edges \ J
  inside : ∀ v ∈ points P y, v ∈ B.verts
  avoid : ∀ v ∈ points P y, v ≠ x → v ≠ y → v ∉ W
  unsat : ∀ v ∈ points P y, v ≠ x → v ≠ y → (neighbors J B.verts v).card < L
  degree : ∀ A, B.verts ⊆ A → ∀ v, (neighbors (J ∪ routeEdges P) A v).card =
    (neighbors J A v).card + (if v = x ∨ v = y then 1 else if v ∈ points P y then 2 else 0)

/-- Protected route using nothing but unused actual edges in the original core. -/
theorem routeBankPath {B : Bank V} {J : Edges V} {W : Finset V} {x y : V} {T D : ℕ}
    (ht : 1024 ≤ T) (hD : D ≤ T^8) (hs : B.verts.card ≤ T^10020)
    (he : Expands B.edges B.verts (T^9990)) (hj : J.card ≤ B.verts.card*D*T^35)
    (hd : ∀ v ∈ B.verts, (neighbors J B.verts v).card ≤ T^9800+2+D)
    (hx : x ∈ B.verts) (hy : y ∈ B.verts) (hxy : x ≠ y)
    (hw : W.card ≤ 2*T^9800+2) (hxw : x ∉ W) (hyw : y ∉ W) :
    ∃ P : List (Arc V I), BankRoute B J W (T^9800) (T^35) x y P := by
  classical
  let K := routeAllowed B.verts J W (T^9800) x y
  have hk : K ⊆ B.verts := sdiff_subset
  have hxK : x ∈ K := by simp [K, routeAllowed, hx, hxw]
  have hyK : y ∈ K := by simp [K, routeAllowed, hy, hyw]
  have hres : Expands (B.edges \ J) K (T^9989) := routeAllowed_expands ht hD hs he hj hd hw
  have ht0 : 0 < T := by omega
  have hr : K.card ≤ T^32*T^9989 := by
    rw [← pow_add]
    exact (card_le_card hk).trans (hs.trans (Nat.pow_le_pow_right ht0 (by decide)))
  obtain ⟨p,hp,hl⟩ := route_short_path hres hr hxK hyK
  let P : List (Arc V I) := walkArcs p
  have pts : points P y = p.support := walkArcs_points p
  have eds : P.map Arc.edge = p.edges := walkArcs_edges p
  have len : P.length = p.length := walkArcs_length p
  have ptsK (v : V) (hv : v ∈ points P y) := routeGraph_support p hxK v (pts ▸ hv)
  have fresh (a : Arc V I) (ha : a ∈ P) : a.edge ∈ B.edges \ J :=
    (p.adj_of_mem_edges (eds ▸ List.mem_map_of_mem (f := Arc.edge) ha)).2.2.1
  have hdisj : Disjoint J (routeEdges P) := disjoint_left.mpr fun _ hj' hp' =>
    (mem_sdiff.mp (routeEdges_subset fresh hp')).2 hj'
  refine ⟨P, ?_, walkArcs_chain p, pts ▸ hp.support_nodup, eds ▸ hp.isTrail.edges_nodup, ?_,
    walkArcs_real p, fresh, fun v hv => hk (ptsK v hv), ?_, ?_, ?_⟩
  · exact List.length_pos_iff.mp (len ▸ Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hxy : ¬p.Nil))
  · have h2 : 2*T^32 ≤ T^35 := route_pow_gap ht0 (by omega) (by decide)
    omega
  · intro v hv _ _ hW
    exact (mem_sdiff.mp (ptsK v hv)).2 (mem_union_left _ hW)
  · intro v hv h₁ h₂
    apply lt_of_not_ge
    intro hsat
    apply (mem_sdiff.mp (ptsK v hv)).2
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hk (ptsK v hv), hsat⟩, by simp [h₁,h₂]⟩)
  · intro A hA v
    rw [route_neighbors_union_card hdisj, pts, routeEdges, eds,
      route_walk_degree hp hxy (fun z hz => hA (hk (routeGraph_support p hxK z hz)))]

namespace BankRoute
variable {B : Bank V} {J : Edges V} {W : Finset V} {L ℓ : ℕ} {x y : V} {P : List (Arc V I)}
variable (h : BankRoute B J W L ℓ x y P)

include h

theorem edge_subset : routeEdges P ⊆ B.edges \ J := routeEdges_subset h.fresh

theorem disjoint_used : Disjoint J (routeEdges P) :=
  disjoint_left.mpr fun _ hj hp => (mem_sdiff.mp (h.edge_subset hp)).2 hj

theorem edge_card : (routeEdges P).card = P.length := by
  simpa only [routeEdges, List.length_map] using List.toFinset_card_of_nodup h.edges_nodup

theorem update_card : (J ∪ routeEdges P).card = J.card + P.length := by
  rw [card_union_of_disjoint h.disjoint_used, h.edge_card]

theorem update_card_le {k : ℕ} (hj : J.card ≤ k*ℓ) : (J ∪ routeEdges P).card ≤ (k+1)*ℓ := by
  rw [h.update_card, Nat.succ_mul]
  exact Nat.add_le_add hj h.length_le

/-- A useful per-vertex scheduler invariant: degree plus still outstanding endpoint
requests. An endpoint retires one request, an interior vertex was below `L`, and a
vertex off the path does not gain any degree. -/
theorem update_degree_budget {D : ℕ} {r r' : V → ℕ}
    (old : ∀ v ∈ B.verts, (neighbors J B.verts v).card + r v ≤ L+2+D)
    (step : ∀ v ∈ B.verts, (if v = x ∨ v = y then 1 else 0) + r' v ≤ r v)
    (requests : ∀ v ∈ B.verts, r' v ≤ D) :
    ∀ v ∈ B.verts, (neighbors (J ∪ routeEdges P) B.verts v).card + r' v ≤ L+2+D := by
  classical
  intro v hv
  rw [h.degree _ Subset.rfl]
  have ho := old v hv
  have hs := step v hv
  by_cases he : v = x ∨ v = y
  · rw [if_pos he]; rw [if_pos he] at hs; omega
  · rw [if_neg he]; rw [if_neg he] at hs
    split_ifs with hm
    · have hl := h.unsat v hm (fun e => he (Or.inl e)) (fun e => he (Or.inr e))
      have hr := requests v hv
      omega
    · omega

/-- Same invariant expressed with a count of endpoints already served. -/
theorem update_degree_spent {r r' : V → ℕ}
    (old : ∀ v ∈ B.verts, (neighbors J B.verts v).card ≤ L+2+r v)
    (step : ∀ v ∈ B.verts, r v + (if v = x ∨ v = y then 1 else 0) ≤ r' v) :
    ∀ v ∈ B.verts, (neighbors (J ∪ routeEdges P) B.verts v).card ≤ L+2+r' v := by
  classical
  intro v hv
  rw [h.degree _ Subset.rfl]
  have ho := old v hv
  have hs := step v hv
  by_cases he : v = x ∨ v = y
  · rw [if_pos he]; rw [if_pos he] at hs; omega
  · rw [if_neg he]; rw [if_neg he] at hs
    split_ifs with hm
    · have hl := h.unsat v hm (fun e => he (Or.inl e)) (fun e => he (Or.inr e))
      omega
    · omega

theorem update_card_reserve {k budget : ℕ} (old : J.card + (k+1)*ℓ ≤ budget) :
    (J ∪ routeEdges P).card + k*ℓ ≤ budget := by
  rw [h.update_card]
  rw [Nat.succ_mul] at old
  have := h.length_le
  omega

end BankRoute

/-- Counting source requests alone already bounds the total number of links. -/
theorem route_link_count {l : List (Arc V I)} {S : Finset V} {D : ℕ}
    (hS : ∀ a ∈ l, a.src ∈ S) (hD : ∀ v ∈ S, (l.map Arc.src).count v ≤ D) :
    l.length ≤ S.card*D := by
  classical
  let M : Multiset V := l.map Arc.src
  have hin (v : V) (hv : v ∈ M) : v ∈ S := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hv)
    exact hS a ha
  calc
    l.length = ∑ v ∈ S, (l.map Arc.src).count v := by
      simpa [M] using (Multiset.sum_count_eq_card hin).symm
    _ ≤ ∑ _v ∈ S, D := sum_le_sum hD
    _ = _ := by simp

/-- Absorb the protected splitting overhead into `n / T`, also for the larger
`m ≤ n*T^4` variant of the compression oracle. -/
theorem route_overhead_le {T m n : ℕ} (ht : 1024 ≤ T) (hm : m ≤ n*T^4) :
    T^35*(1+T^35)*m / T^9800 ≤ n/T := by
  have hp : 0 < T := by omega
  have h35 : 1 ≤ T^35 := Nat.pow_pos hp
  have hcoef : T^35*(1+T^35)*T^4*T ≤ T^9800 := calc
    _ ≤ T^35*(2*T^35)*T^4*T := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    _ = 2*T^75 := by rw [pow_succ T 74, show 74 = 35+35+4 by decide,
      pow_add T (35+35) 4, pow_add T 35 35]; ac_rfl
    _ ≤ _ := route_pow_gap hp (by omega) (by decide)
  apply (Nat.le_div_iff_mul_le hp).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hp (n := 9800))
  calc
    _ = (T^35*(1+T^35)*m / T^9800*T^9800)*T := by ac_rfl
    _ ≤ (T^35*(1+T^35)*m)*T := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ ≤ (T^35*(1+T^35)*(n*T^4))*T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
    _ = n*(T^35*(1+T^35)*T^4*T) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hcoef

/-- Adjoining stars preserves expansion. Orient each cut so its row side contains
fewer old vertices. If old vertices dominate the row side, use just the old cut.
Otherwise the row side contains at most `#new` old vertices, so every new vertex
in it sends at least `2*b` star edges across the cut. -/
theorem route_expand_stars {E F : Edges V} {S U : Finset V} {a b : ℕ}
    (hexp : Expands E S a) (hS : S ⊆ U) (keep : E ⊆ F) (hab : 2*b ≤ a)
    (star : ∀ z ∈ U \ S, 2*b + (U \ S).card ≤ (neighbors F S z).card) : Expands F U b := by
  classical
  have side (A : Finset V) (hA : A ⊆ U) (small : (A ∩ S).card ≤ ((U \ A) ∩ S).card) :
      b*A.card ≤ cut F A (U \ A) := by
    let C := A ∩ S
    let Z := A \ S
    have hC : C ⊆ S := inter_subset_right
    have hCA : C ⊆ A := inter_subset_left
    have hZ : Z ⊆ U \ S := fun _ hv => mem_sdiff.mpr ⟨hA (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
    have part : C.card + Z.card = A.card := card_inter_add_card_sdiff A S
    have comp : S \ C = (U \ A) ∩ S := by
      ext v
      simp only [C, mem_sdiff, mem_inter]
      exact ⟨fun ⟨hs,hn⟩ => ⟨⟨hS hs, fun ha => hn ⟨ha,hs⟩⟩,hs⟩,
        fun ⟨⟨_,hn⟩, hs⟩ => ⟨hs, fun ha => hn ha.1⟩⟩
    rcases le_total Z.card C.card with hz | hz
    · have core := hexp C hC
      rw [comp, min_eq_left small] at core
      calc
        _ ≤ b*(2*C.card) := Nat.mul_le_mul_left _ (by omega)
        _ = (2*b)*C.card := by ac_rfl
        _ ≤ a*C.card := Nat.mul_le_mul_right _ hab
        _ ≤ cut E C ((U \ A) ∩ S) := core
        _ ≤ _ := route_cut_mono keep hCA inter_subset_left
    · have row (v : V) (hv : v ∈ Z) : 2*b ≤ (neighbors F (U \ A) v).card := by
        have split : neighbors F S v ⊆ neighbors F (U \ A) v ∪ C := by
          intro w hw
          obtain ⟨hs, he⟩ := mem_filter.mp hw
          by_cases ha : w ∈ A
          · exact mem_union_right _ (mem_inter.mpr ⟨ha, hs⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hS hs, ha⟩, he⟩)
        have upper := (card_le_card split).trans (card_union_le ..)
        have lower := star v (hZ hv)
        have extra := card_le_card hZ
        omega
      calc
        _ ≤ b*(2*Z.card) := Nat.mul_le_mul_left _ (by omega)
        _ = ∑ _v ∈ Z, 2*b := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id]; ac_rfl
        _ ≤ cut F Z (U \ A) := sum_le_sum row
        _ ≤ _ := route_cut_mono Subset.rfl (sdiff_subset : Z ⊆ A) Subset.rfl
  intro X hX
  rcases le_total (X ∩ S).card ((U \ X) ∩ S).card with hl | hl
  · exact (Nat.mul_le_mul_left _ (min_le_left ..)).trans (side X hX hl)
  · have hc := Finset.sdiff_sdiff_eq_self hX
    rw [route_cut_symm]
    apply (Nat.mul_le_mul_left _ (min_le_right ..)).trans
    simpa only [hc] using side (U \ X) sdiff_subset (by simpa only [hc] using hl)

/-- Residual expansion with the full original support still present. -/
theorem route_core_residual {B : Bank V} {J : Edges V} {T D : ℕ} (ht : 1024 ≤ T) (hD : D ≤ T^8)
    (he : Expands B.edges B.verts (T^9990))
    (hd : ∀ v ∈ B.verts, (neighbors J B.verts v).card ≤ T^9800+2+D) :
    Expands (B.edges \ J) B.verts (T^9989) := by
  apply route_delete_expands he Subset.rfl hd
  simp only [Finset.sdiff_self, card_empty, Nat.add_zero]
  have := route_scale_loss ht
  omega

/-- The enlarged post-routing bank meets both the tight mass bound and the dimension
and expansion exponents for the dense lemma at base `T^101`. The hypotheses on `F`
are just containment of the residual core and enough distinct old star neighbors. -/
theorem routeEnlargedBank {B : Bank V} {J F : Edges V} {U : Finset V} {T D : ℕ}
    (ht : 1024 ≤ T) (hD : D ≤ T^8) (hs : B.verts.card ≤ T^10020)
    (he : Expands B.edges B.verts (T^9990))
    (hd : ∀ v ∈ B.verts, (neighbors J B.verts v).card ≤ T^9800+2+D)
    (hU : B.verts ⊆ U) (extra : (U \ B.verts).card ≤ T^130) (keep : B.edges \ J ⊆ F)
    (star : ∀ z ∈ U \ B.verts, T^9900 ≤ (neighbors F B.verts z).card) :
    U.card ≤ 2*T^10020 ∧ U.card ≤ T^(101*100) ∧ Expands F U (T^(101*95)) := by
  have hp : 0 < T := by omega
  have sz : U.card ≤ 2*T^10020 := by
    have := Finset.card_sdiff_add_card_eq_card hU
    have h : T^130 ≤ T^10020 := Nat.pow_le_pow_right hp (by decide)
    omega
  refine ⟨sz, sz.trans (route_pow_gap hp (by omega) (by decide)), ?_⟩
  apply route_expand_stars (route_core_residual ht hD he hd) hU keep (route_pow_gap hp (by omega) (by decide))
  intro z hz
  apply le_trans _ (star z hz)
  have h : T^130 ≤ T^(101*95) := Nat.pow_le_pow_right hp (by decide)
  have h' : 3*T^(101*95) ≤ T^9900 := route_pow_gap hp (by omega) (by decide)
  omega

/-- Relative support bound: even a single new vertex forces the old support to
have at least the star threshold many vertices. -/
theorem route_enlarged_mass {F : Edges V} {S U : Finset V} {T : ℕ} (ht : 0 < T)
    (hU : S ⊆ U) (extra : (U \ S).card ≤ T^130)
    (star : ∀ z ∈ U \ S, T^9900 ≤ (neighbors F S z).card) : U.card ≤ 2*S.card := by
  classical
  have part := Finset.card_sdiff_add_card_eq_card hU
  by_cases h : (U \ S).Nonempty
  · obtain ⟨z,hz⟩ := h
    have hS := (star z hz).trans (card_le_card (filter_subset _ _))
    have hscale : T^130 ≤ T^9900 := Nat.pow_le_pow_right ht (by decide)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, card_empty] at part
    omega

/-- Convenient form when the augmented edges are `B.edges ∪ A`, star edges
`A` are disjoint from used core edges, and the final residue is `(B.edges ∪ A) \ J`. -/
theorem routeEnlargedStars {B : Bank V} {J A : Edges V} {U : Finset V} {T D : ℕ}
    (ht : 1024 ≤ T) (hD : D ≤ T^8) (hs : B.verts.card ≤ T^10020)
    (he : Expands B.edges B.verts (T^9990))
    (hd : ∀ v ∈ B.verts, (neighbors J B.verts v).card ≤ T^9800+2+D)
    (hU : B.verts ⊆ U) (extra : (U \ B.verts).card ≤ T^130) (dj : Disjoint J A)
    (star : ∀ z ∈ U \ B.verts, T^9900 ≤ (neighbors A B.verts z).card) :
    U.card ≤ 2*B.verts.card ∧ U.card ≤ 2*T^10020 ∧ U.card ≤ T^(101*100) ∧
      Expands ((B.edges ∪ A) \ J) U (T^(101*95)) := by
  have add : A ⊆ (B.edges ∪ A) \ J := fun e ha => mem_sdiff.mpr
    ⟨mem_union_right _ ha, fun hj => disjoint_left.mp dj hj ha⟩
  refine ⟨route_enlarged_mass (by omega : 0 < T) hU extra star,
    routeEnlargedBank ht hD hs he hd hU extra ?_ ?_⟩
  · intro e he
    have ⟨hb, hn⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨mem_union_left _ hb, hn⟩
  · intro z hz
    exact (star z hz).trans (card_le_card (route_neighbors_mono add Subset.rfl z))

end Erdos184.Local
