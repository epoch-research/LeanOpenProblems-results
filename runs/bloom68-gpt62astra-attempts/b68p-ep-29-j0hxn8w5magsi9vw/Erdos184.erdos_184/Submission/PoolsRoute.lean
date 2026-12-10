import Submission.PoolsSearch

/-! Short paths in a single depleted pool. All walks are in the actual graph
difference, not in an auxiliary reachability relation. -/

namespace EG184.Pools
open Finset SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The access and routing interface for one terminal pool. Both endpoints may
belong to the forbidden set `F`; the prohibition is on internal vertices only.
The bound on `R` is a maximum degree, not a bound on its total size. -/
structure IsPool (G : SimpleGraph V) (U : Finset V) (q lengthBound : ℕ) : Prop where
  access : ∀ z, q ≤ (nbr G U z).card
  route : ∀ {x y : V}, x ∈ U → y ∈ U → x ≠ y → ∀ (F : Finset V) (R : SimpleGraph V),
    F.card ≤ q/10 → (∀ z, (nbr R univ z).card ≤ q/10) →
    ∃ p : (G \ R).Walk x y, p.IsPath ∧ p.length ≤ lengthBound ∧
      (∀ z ∈ p.support, z ∈ U) ∧ ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ F

/-- Variant taking mathlib's `maxDegree` directly, with the caller's adjacency
instance. Deletion does not require that every edge of `R` occur in `G`. -/
theorem IsPool.route_of_maxDegree {U : Finset V} {q L : ℕ} (h : IsPool G U q L)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) (F : Finset V) (R : SimpleGraph V)
    [DecidableRel R.Adj] (hF : F.card ≤ q/10) (hR : R.maxDegree ≤ q/10) :
    ∃ p : (G \ R).Walk x y, p.IsPath ∧ p.length ≤ L ∧
      (∀ z ∈ p.support, z ∈ U) ∧ ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ F := by
  apply h.route hx hy hne F R hF
  intro z
  have he : nbr R univ z = R.neighborFinset z := by ext w; simp
  rw [he,R.card_neighborFinset_eq_degree]
  exact (R.degree_le_maxDegree z).trans hR

/-- Discard `F`, the bad neighbors of the root (to protect the final edge),
and the bad neighbors of the current vertex (to protect the next edge). -/
private theorem live_point {q : ℕ} (hq : 0 < q) (F : Finset V) (R : SimpleGraph V)
    (hF : F.card ≤ q/10) (hR : ∀ z, (nbr R univ z).card ≤ q/10)
    (root v : V) (P : Finset V) (hP : q ≤ P.card) :
    ∃ w ∈ P, w ∉ F ∧ ¬R.Adj root w ∧ ¬R.Adj v w := by
  classical
  let B := (F ∪ nbr R univ root) ∪ nbr R univ v
  have hB : B.card ≤ 3*(q/10) := calc
    _ ≤ (F ∪ nbr R univ root).card + (nbr R univ v).card := card_union_le ..
    _ ≤ _ := by have := card_union_le F (nbr R univ root); have := hR root; have := hR v; omega
  obtain ⟨w,hw,hwB⟩ := exists_mem_notMem_of_card_lt_card (show B.card < P.card by omega)
  exact ⟨w,hw,by simpa [B,not_or,and_assoc] using hwB⟩

/-- Turn passing tests into the oracle. Take a live neighbor even at the initial
endpoint: the direct edge to the root may itself have been deleted. Erase repetitions
only after the whole walk is in `G \ R`, preserving the support and length bounds. -/
theorem pool_of_tests [DecidableEq V] {U : Finset V} {r q k : ℕ} (hq : 0 < q)
    (full : ∀ x, layer G r x k = univ)
    (hit : ∀ T ∈ tests G r, q ≤ (T ∩ U).card) :
    IsPool G U q (k+2) := by
  classical
  obtain ⟨access,pred⟩ := tests_spec G hit
  refine ⟨access,?_⟩
  intro x y hx hy _ F R hF hR
  have chooseLive := live_point hq F R hF hR y
  have descend (i : ℕ) (v : V) (hi : v ∈ layer G r y i) (hv : v ∈ U)
      (hvF : v ∉ F) (hlast : ¬R.Adj y v) :
      ∃ p : (G \ R).Walk v y, p.length ≤ i+1 ∧
        ∀ w ∈ p.support, w ∈ U ∧ (w = y ∨ w ∉ F) := by
    induction i generalizing v with
    | zero =>
      have he : (G \ R).Adj v y :=
        ((sdiff_adj ..).mpr ⟨(mem_layer_zero G).mp hi,hlast⟩ : (G \ R).Adj y v).symm
      refine ⟨.cons he .nil,by simp,?_⟩
      intro w hw
      rcases (by simpa using hw : w = v ∨ w = y) with rfl|rfl
      · exact ⟨hv,Or.inr hvF⟩
      · exact ⟨hy,Or.inl rfl⟩
    | succ i ih =>
      obtain hold|rich := (mem_layer_succ G).mp hi
      · obtain ⟨p,hl,hp⟩ := ih v hold hv hvF hlast
        exact ⟨p,by omega,hp⟩
      · obtain ⟨w,hw,hwF,hwy,hwv⟩ := chooseLive v _ (pred y v i rich)
        obtain ⟨hn,hwU⟩ := mem_inter.mp hw
        obtain ⟨hwi,hvw⟩ := (mem_nbr G).mp hn
        obtain ⟨p,hl,hp⟩ := ih w hwi hwU hwF hwy
        have he : (G \ R).Adj v w := (sdiff_adj ..).mpr ⟨hvw,hwv⟩
        refine ⟨.cons he p,by simp only [Walk.length_cons]; omega,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨hv,Or.inr hvF⟩
        · exact hp z hz
  obtain ⟨v,hv,hvF,hvy,hvx⟩ := chooseLive x _ (access x)
  obtain ⟨hvU,hxv⟩ := (mem_nbr G).mp hv
  obtain ⟨p,hl,hp⟩ := descend k v (by rw [full]; exact mem_univ _) hvU hvF hvy
  let walk : (G \ R).Walk x y := .cons ((sdiff_adj ..).mpr ⟨hxv,hvx⟩) p
  have hsup {w : V} (hw : w ∈ walk.bypass.support) : w = x ∨ w ∈ p.support :=
    List.mem_cons.mp (walk.support_bypass_subset_support hw)
  refine ⟨walk.bypass,walk.bypass_isPath,walk.length_bypass_le_length.trans (by
    change p.length + 1 ≤ k+2; omega),?_,?_⟩
  · intro w hw
    obtain rfl|h := hsup hw
    · exact hx
    · exact (hp w h).1
  · intro w hw hnx hny
    exact ((hp w ((hsup hw).resolve_left hnx)).2).resolve_left hny

end EG184.Pools
