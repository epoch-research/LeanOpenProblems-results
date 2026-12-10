import Submission.CoreSingleRoute
import Submission.CoreSplit

/-!
# A fresh route for a low-phase batch

`Available` is the interface for joining two selected vertices of the same label.
Only the endpoints have local load hypotheses. We double count incidences with the
old edge set to exclude saturated transit vertices, then use the robust layers of
the **original** core, restricting the choices at each step to its sampled reservoir.
-/

namespace EG.Low

open Finset Erdos184.Core

variable {V κ : Type*}

/-- The low batch oracle. `U` is the set of previously spent auxiliary edges and `W`
contains forbidden internal vertices (in particular, earlier interiors in this batch).
The direct edge is forbidden even when it is not in `U`. -/
def Available [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S R : Finset V)
    (tag : V → κ) (r : ℕ) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, tag x = tag z → x ≠ z → ∀ (U : Finset (Sym2 V)) (W : Finset V),
    U.card ≤ 4 * Fintype.card V * r^846 * r^44 → W.card ≤ 4 * r^886 * r^44 →
    (usedNeighbors R U x).card ≤ 3 * r^904 → (usedNeighbors R U z).card ≤ 3 * r^904 →
    ∃ p : G.Walk x z, p.IsPath ∧ p.length ≤ 3 * r^44 ∧
      (∀ v ∈ p.support.tail.dropLast, v ∈ R \ W) ∧ Disjoint p.edges.toFinset (insert s(x,z) U)

/-- The reservoir-restricted neighbor count is bounded by the number of used edges
incident to the vertex, even if the used set is not a subset of a graph's edges. -/
theorem usedNeighbors_card_le_incident [DecidableEq V] (R : Finset V) (U : Finset (Sym2 V))
    (v : V) : (usedNeighbors R U v).card ≤ (U.filter (fun e ↦ v ∈ e)).card :=
  card_le_card_of_injOn (Sym2.mkEmbedding v) (fun _ hw ↦
    mem_filter.mpr ⟨(mem_usedNeighbors.mp hw).2, Sym2.mem_mk_left ..⟩)
    (Sym2.mkEmbedding v).injective.injOn

/-- Forbidding the direct edge costs nothing toward a reservoir containing neither end. -/
theorem usedNeighbors_insert_outside [DecidableEq V] {R : Finset V} {x z : V}
    (hx : x ∉ R) (hz : z ∉ R) (U : Finset (Sym2 V)) (v : V) :
    usedNeighbors R (insert s(x,z) U) v = usedNeighbors R U v := by
  ext w
  simp only [mem_usedNeighbors, mem_insert]
  constructor
  · rintro ⟨hw, he | he⟩
    · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (hz hw).elim
      · exact (hx hw).elim
    · exact ⟨hw, he⟩
  · exact fun ⟨hw, he⟩ ↦ ⟨hw, Or.inr he⟩

variable [Fintype V] [DecidableEq V]

/-- Saturation is tested against *all* incident used edges, not just one core. -/
def saturatedVertices (U : Finset (Sym2 V)) (H : ℕ) : Finset V :=
  univ.filter fun v ↦ H ≤ (U.filter (fun e ↦ v ∈ e)).card

@[simp] theorem mem_saturatedVertices {U : Finset (Sym2 V)} {H : ℕ} {v : V} :
    v ∈ saturatedVertices U H ↔ H ≤ (U.filter (fun e ↦ v ∈ e)).card := by
  simp [saturatedVertices]

/-- Each saturated vertex charges at least `H` incidences. Every unordered pair
pays at most twice (diagonal pairs pay only once). -/
theorem saturated_card_mul_le (U : Finset (Sym2 V)) (H : ℕ) :
    (saturatedVertices U H).card * H ≤ 2 * U.card := by
  rw [Nat.mul_comm 2 U.card]
  apply card_mul_le_card_mul (fun (v : V) (e : Sym2 V) ↦ v ∈ e)
  · exact fun _ hv ↦ mem_saturatedVertices.mp hv
  · intro e _
    calc
      _ ≤ e.toFinset.card := card_le_card fun _ hv ↦ Sym2.mem_toFinset.mpr (mem_filter.mp hv).2
      _ ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide

/-- At the batch budgets, the actual blocked count is at most `4*r^930 + 8*r^942`. -/
theorem blocked_card_le {r : ℕ} (hr : 0 < r) (hmax : Fintype.card V ≤ r^1001)
    {U : Finset (Sym2 V)} {W : Finset V} (hU : U.card ≤ 4 * Fintype.card V * r^846 * r^44)
    (hW : W.card ≤ 4 * r^886 * r^44) :
    (W ∪ saturatedVertices U (r^949)).card ≤ 4 * r^930 + 8 * r^942 := by
  have hsat : (saturatedVertices U (r^949)).card ≤ 8 * r^942 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hr 949)
    calc
      _ ≤ 2 * U.card := saturated_card_mul_le U _
      _ ≤ 2 * (4 * r^1001 * r^846 * r^44) := Nat.mul_le_mul_left 2
        (hU.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hmax))))
      _ = 8 * r^942 * r^949 := by ring
  have hw : W.card ≤ 4 * r^930 := hW.trans_eq (by ring)
  exact (card_union_le ..).trans (Nat.add_le_add hw hsat)

/-- Spend one power to absorb a constant factor. -/
private lemma absorb_coeff {r c a b : ℕ} (hr : 0 < r) (hc : c ≤ r) (hab : a < b) :
    c * r^a ≤ r^b := calc
  _ ≤ r * r^a := Nat.mul_le_mul_right _ hc
  _ = r^(a+1) := (pow_succ' ..).symm
  _ ≤ r^b := Nat.pow_le_pow_right hr hab

set_option exponentiation.threshold 1024 in
/-- Strong one-core result: every interior vertex is in the sampled part of this very
core, outside both the supplied forbidden set and the globally saturated set. The
ranks and prior sets in the hypotheses are those of `Q`, not of `Q ∩ R`. -/
theorem exists_route_in_sampled_core (G : SimpleGraph V) {Q R : Finset V} {g D r : ℕ}
    {x z : V} (hr : 64 ≤ r) (hmax : Fintype.card V ≤ r^1001) (hxR : x ∉ R) (hzR : z ∉ R)
    (hnx : r^978 ≤ degreeIn G (Q ∩ R) x) (hnz : r^978 ≤ degreeIn G (Q ∩ R) z)
    (hcover : ∀ a ∈ Q ∩ R, robustLayer G Q a g D = Q)
    (hprior : ∀ a ∈ Q ∩ R, ∀ v ∈ Q ∩ R, 2 ≤ robustRank G Q a g v →
      r^956 ≤ (robustPrior G Q a g v ∩ (Q ∩ R)).card)
    (U : Finset (Sym2 V)) (W : Finset V) (hU : U.card ≤ 4 * Fintype.card V * r^846 * r^44)
    (hW : W.card ≤ 4 * r^886 * r^44) (hxU : (usedNeighbors R U x).card ≤ 3 * r^904)
    (hzU : (usedNeighbors R U z).card ≤ 3 * r^904) :
    ∃ p : G.Walk x z, p.IsPath ∧ p.length ≤ 2 * D + 2 ∧
      (∀ v ∈ p.support.tail.dropLast, v ∈ (Q ∩ R) \ (W ∪ saturatedVertices U (r^949))) ∧
      Disjoint p.edges.toFinset (insert s(x,z) U) := by
  let _ : DecidableRel G.Adj := fun _ _ ↦ Classical.propDecidable _
  let C := Q ∩ R
  let T := W ∪ saturatedVertices U (r^949)
  let E := insert s(x,z) U
  have hlocal (v : V) : (usedNeighbors C E v).card ≤ (usedNeighbors R U v).card := by
    rw [← usedNeighbors_insert_outside hxR hzR U v]
    exact card_le_card fun _ hw ↦ mem_usedNeighbors.mpr
      ⟨inter_subset_right (mem_usedNeighbors.mp hw).1, (mem_usedNeighbors.mp hw).2⟩
  have hload (v : V) (hv : v ∈ C \ T) : (usedNeighbors C E v).card ≤ r^949 := by
    have hn : v ∉ saturatedVertices U (r^949) := fun hs ↦ (mem_sdiff.mp hv).2 (mem_union_right W hs)
    exact (hlocal v).trans ((usedNeighbors_card_le_incident R U v).trans
      (lt_of_not_ge (fun h ↦ hn (mem_saturatedVertices.mpr h))).le)
  have hr0 : 0 < r := by omega
  have hT : T.card ≤ r^949 := calc
    _ ≤ 4 * r^930 + 8 * r^942 := blocked_card_le hr0 hmax hU hW
    _ ≤ 4 * r^942 + 8 * r^942 := Nat.add_le_add_right
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hr0 (by decide : 930 ≤ 942))) _
    _ = 12 * r^942 := by omega
    _ ≤ r^949 := absorb_coeff hr0 (by omega) (by decide)
  have hK : T.card + r^949 + r^949 + 2 < r^956 := by
    have h6 : 6 * r^949 ≤ r^956 := absorb_coeff hr0 (by omega) (by decide)
    have hpos := pow_pos hr0 949
    omega
  have hwide : r^956 ≤ r^978 := Nat.pow_le_pow_right hr0 (by decide)
  have htC : T.card < C.card := by
    have hC : r^956 ≤ C.card := hwide.trans (hnx.trans (degreeIn_le_card G C x))
    omega
  obtain ⟨a, haC, haT⟩ := exists_mem_notMem_of_card_lt_card htC
  have ha : a ∈ C \ T := mem_sdiff.mpr ⟨haC, haT⟩
  have entry (v : V) (hv : (usedNeighbors R U v).card ≤ 3 * r^904)
      (hn : r^978 ≤ degreeIn G C v) :
      T.card + r^949 + (usedNeighbors C E v).card + 2 < (C.filter (G.Adj v)).card := by
    have he : (usedNeighbors C E v).card ≤ r^949 :=
      (hlocal v).trans (hv.trans (absorb_coeff hr0 (by omega) (by decide)))
    have hd := hwide.trans (hn.trans_eq (degreeIn_eq_card_filter G C v))
    omega
  obtain ⟨p, hp, hlen, hdis, _, hint⟩ := exists_single_route_of_decidable G inter_subset_left
    hcover hprior ha (hload a ha) hload hK (entry x hxU hnx) (entry z hzU hnz)
  exact ⟨p, hp, hlen, hint, hdis⟩

/-- Sampled neighbors and priors on the original labelled cores suffice for all low
requests. Only labels attained on `S` matter. The separate lower bound on the size
of each sampled core follows already from `hnbr`. -/
theorem available_of_sampled (G : SimpleGraph V) (S R : Finset V) (tag : V → κ)
    (Q : κ → Finset V) {r g D : ℕ} (hr : 64 ≤ r) (hmax : Fintype.card V ≤ r^1001)
    (hD : D ≤ r^44) (hSR : Disjoint S R)
    (hnbr : ∀ x ∈ S, r^978 ≤ degreeIn G (Q (tag x) ∩ R) x)
    (hcover : ∀ x ∈ S, ∀ a ∈ Q (tag x) ∩ R, robustLayer G (Q (tag x)) a g D = Q (tag x))
    (hprior : ∀ x ∈ S, ∀ a ∈ Q (tag x) ∩ R, ∀ v ∈ Q (tag x) ∩ R,
      2 ≤ robustRank G (Q (tag x)) a g v → r^956 ≤ (robustPrior G (Q (tag x)) a g v ∩
        (Q (tag x) ∩ R)).card) : Available G S R tag r := by
  intro x hx z hz htag _ U W hU hW hxU hzU
  have hnz := hnbr z hz
  rw [← htag] at hnz
  obtain ⟨p, hp, hlen, hint, hdis⟩ := exists_route_in_sampled_core G hr hmax
    (disjoint_left.mp hSR hx) (disjoint_left.mp hSR hz) (hnbr x hx) hnz
    (hcover x hx) (hprior x hx) U W hU hW hxU hzU
  have h2 : 2 ≤ r^44 := (show 2 ≤ r by omega).trans (Nat.le_pow (by decide))
  exact ⟨p, hp, by omega, fun v hv ↦ sdiff_subset_sdiff inter_subset_right subset_union_left
    (hint v hv), hdis⟩

set_option exponentiation.threshold 2048 in
omit [DecidableEq V] in
/-- At the original expansion/threshold scales, `m / r^958 + 2 ≤ r^44`, so the
uniform depth in the oracle needs no extra multiplicative constant. -/
theorem low_scale_core_cover (G : SimpleGraph V) {Q : Finset V} {a : V} {r : ℕ}
    (hr : 64 ≤ r) (hmax : Fintype.card V ≤ r^1001) (hexp : Expands G (r^980) Q)
    (hQ : 2 ≤ Q.card) (ha : a ∈ Q) : robustLayer G Q a (r^958) (r^44) = Q := by
  have hr0 : 0 < r := by omega
  have hsmall : 8 * Fintype.card V * r^958 ≤ (r^980)^2 := calc
    _ ≤ 8 * r^1001 * r^958 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hmax)
    _ = 8 * r^1959 := by rw [Nat.mul_assoc, ← pow_add]
    _ ≤ r^1960 := absorb_coeff hr0 (by omega) (by decide)
    _ = (r^980)^2 := (pow_mul r 980 2)
  have hd : Fintype.card V / r^958 + 2 ≤ r^44 := by
    have hdiv : Fintype.card V / r^958 ≤ r^43 :=
      Nat.div_le_of_le_mul (hmax.trans_eq (pow_add r 958 43))
    have hm : 3 * r^43 ≤ r^44 := absorb_coeff hr0 (by omega) (by decide)
    have hpos := pow_pos hr0 43
    omega
  have hcov := robustLayer_cover G hexp ha hQ Q.card_le_univ (pow_pos hr0 958) hsmall hsmall
  refine Finset.Subset.antisymm (robustLayer_subset G _ ha _) ?_
  calc
    Q = robustLayer G Q a (r^958) (Fintype.card V / r^958 + 2) := hcov.symm
    _ ⊆ _ := robustLayer_mono G Q a _ hd

set_option exponentiation.threshold 1024 in
/-- Version for the sampled-core certificate: instead of supplying any depth or
cover, use the expansion of the original cores and the sampled prior sets at `r^958`. -/
theorem available_of_sampled_expanders (G : SimpleGraph V) (S R : Finset V) (tag : V → κ)
    (Q : κ → Finset V) {r : ℕ} (hr : 64 ≤ r) (hmax : Fintype.card V ≤ r^1001)
    (hSR : Disjoint S R) (hnbr : ∀ x ∈ S, r^978 ≤ degreeIn G (Q (tag x) ∩ R) x)
    (hexp : ∀ x ∈ S, Expands G (r^980) (Q (tag x)))
    (hprior : ∀ x ∈ S, ∀ a ∈ Q (tag x) ∩ R, ∀ v ∈ Q (tag x) ∩ R,
      2 ≤ robustRank G (Q (tag x)) a (r^958) v → r^956 ≤
        (robustPrior G (Q (tag x)) a (r^958) v ∩ (Q (tag x) ∩ R)).card) :
    Available G S R tag r := by
  apply available_of_sampled G S R tag Q hr hmax le_rfl hSR hnbr _ hprior
  intro x hx a ha
  have h2 : 2 ≤ r^978 := (show 2 ≤ r by omega).trans (Nat.le_pow (by decide))
  have hQ := (hnbr x hx).trans ((degreeIn_le_card G _ x).trans (card_le_card inter_subset_left))
  exact low_scale_core_cover G hr hmax (hexp x hx) (h2.trans hQ) (mem_inter.mp ha).1

end EG.Low
