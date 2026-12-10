import Submission.RouterDefs
import Submission.CoreColor
import Submission.CoreScale

/-!
# One high-phase routing step from a sampled reservoir

Saturation is measured in the *old* edge set, counting distinct used neighbors.
The endpoint pair is then reserved separately; even if it is a loop this adds
at most one used neighbor per vertex. The expanding layers are taken in the
original core, while the route enters and descends through its sampled part.
-/

namespace EG.High

open Finset Erdos184.Core

variable {V : Type*} [Fintype V]

/-- Count the used neighbors of `v` by mapping them to distinct incident pairs.
This bijection counts a loop once, not twice. -/
private theorem card_usedNeighbors_univ [DecidableEq V] (U : Finset (Sym2 V)) (v : V) :
    (usedNeighbors univ U v).card = (U.filter fun e ↦ v ∈ e).card := by
  have h : (usedNeighbors univ U v).map (Sym2.mkEmbedding v) = U.filter (fun e ↦ v ∈ e) := by
    ext e
    constructor
    · intro he
      obtain ⟨w, hw, rfl⟩ := mem_map.mp he
      exact mem_filter.mpr ⟨(mem_usedNeighbors.mp hw).2, Sym2.mem_mk_left v w⟩
    · intro he
      obtain ⟨heU, hv⟩ := mem_filter.mp he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact mem_map.mpr ⟨w, mem_usedNeighbors.mpr ⟨mem_univ _, heU⟩, rfl⟩
  rw [← h, card_map]

/-- The total used-neighbor load is bounded by twice the number of used pairs.
No looplessness or graph membership assumption on the reserved pairs is needed. -/
theorem sum_card_usedNeighbors_le (U : Finset (Sym2 V)) :
    ∑ v : V, (usedNeighbors univ U v).card ≤ 2 * U.card := by
  classical
  calc
    _ = ∑ v : V, (U.filter fun e ↦ v ∈ e).card :=
      sum_congr rfl fun v _ ↦ card_usedNeighbors_univ U v
    _ = ∑ e ∈ U, (univ.filter fun v : V ↦ v ∈ e).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (v : V) (e : Sym2 V) ↦ v ∈ e)
    _ ≤ ∑ _e ∈ U, 2 := by
      apply sum_le_sum
      intro e _
      have he : (univ.filter fun v : V ↦ v ∈ e) = e.toFinset := by ext v; simp
      rw [he, Sym2.card_toFinset]
      split <;> decide
    _ = _ := by simp [Nat.mul_comm]

/-- Adding an arbitrary reservation costs at most one new neighbor, even when
both ends coincide. Restricting the neighbor set to `S` can only reduce the cost. -/
theorem card_usedNeighbors_insert_le [DecidableEq V] (S : Finset V) (U : Finset (Sym2 V))
    (e : Sym2 V) (v : V) :
    (usedNeighbors S (insert e U) v).card ≤ (usedNeighbors univ U v).card + 1 := by
  calc
    _ ≤ (usedNeighbors univ (insert e U) v).card := card_le_card fun w hw ↦
      mem_usedNeighbors.mpr ⟨mem_univ w, (mem_usedNeighbors.mp hw).2⟩
    _ ≤ _ := by
      rw [card_usedNeighbors_univ, card_usedNeighbors_univ, filter_insert]
      split
      · exact card_insert_le _ _
      · exact Nat.le_succ _

/-- Vertices too heavily loaded to be used as new interior vertices. -/
noncomputable def saturatedVertices (U : Finset (Sym2 V)) (k : ℕ) : Finset V :=
  univ.filter fun v ↦ k < (usedNeighbors univ U v).card

@[simp] theorem mem_saturatedVertices {U : Finset (Sym2 V)} {k : ℕ} {v : V} :
    v ∈ saturatedVertices U k ↔ k < (usedNeighbors univ U v).card := by
  simp [saturatedVertices]

theorem card_saturatedVertices_mul_le (U : Finset (Sym2 V)) (k : ℕ) :
    (saturatedVertices U k).card * k ≤ 2 * U.card := calc
  _ = ∑ _v ∈ saturatedVertices U k, k := by simp
  _ ≤ ∑ v ∈ saturatedVertices U k, (usedNeighbors univ U v).card :=
    sum_le_sum fun _ hv ↦ (mem_saturatedVertices.mp hv).le
  _ ≤ ∑ v : V, (usedNeighbors univ U v).card := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  _ ≤ _ := sum_card_usedNeighbors_le U

set_option exponentiation.threshold 2000

private lemma card_saturatedVertices_le_of_budget {U : Finset (Sym2 V)} {r : ℕ} (hr : 64 ≤ r)
    (hU : U.card ≤ r^1090) : (saturatedVertices U (r^700)).card ≤ r^392 := by
  apply Nat.le_of_mul_le_mul_right (c := r^700) _ (Nat.pow_pos (by omega))
  calc
    _ ≤ 2 * U.card := card_saturatedVertices_mul_le U _
    _ ≤ 2 * r^1090 := Nat.mul_le_mul_left _ hU
    _ ≤ r^(392 + 700) := const_mul_pow_le_pow (by omega) (by decide) (by omega)
    _ = _ := pow_add ..

private lemma forbidden_budget {r w n : ℕ} (hr : 64 ≤ r) (hw : w ≤ r^450) (hn : n ≤ r^392) :
    w + n ≤ r^451 := by
  have h : r^392 ≤ r^450 := Nat.pow_le_pow_right (by omega) (by decide : 392 ≤ 450)
  exact (show w + n ≤ 2 * r^450 by omega).trans (const_mul_pow_le_pow (by omega) (by decide) (by omega))

/-- There is room even at an augmented endpoint, where the sampled degree
quota is smaller and the load need not satisfy the interior saturation cap. -/
private lemma fresh_budget {r t d : ℕ} (hr : 64 ≤ r) (ht : t ≤ r^451) (hd : d ≤ r^800 + 1) :
    t + (r^700 + 1) + d + 2 < r^837 := by
  have h₁ : r^451 ≤ r^800 := Nat.pow_le_pow_right (by omega) (by decide : 451 ≤ 800)
  have h₂ : r^700 ≤ r^800 := Nat.pow_le_pow_right (by omega) (by decide : 700 ≤ 800)
  have h₃ : 1 ≤ r^800 := Nat.one_le_pow _ _ (by omega)
  have h₄ : 7 * r^800 < r^837 := const_mul_pow_lt_pow (by omega) (by decide)
  omega

private lemma layer_budget {r m : ℕ} (hr : 64 ≤ r) (hm : m ≤ r^1001) :
    8 * m * r^958 ≤ (r^980)^2 ∧ m / r^958 + 2 ≤ r^44 := by
  constructor
  · calc
      _ ≤ 8 * r^1001 * r^958 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
      _ ≤ _ := by
        rw [Nat.mul_assoc, ← pow_add, ← pow_mul]
        exact const_mul_pow_le_pow (by omega) (by decide) (by omega)
  · have hdiv : m / r^958 ≤ r^43 := Nat.div_le_of_le_mul (hm.trans_eq (pow_add r 958 43))
    have hone : 1 ≤ r^43 := Nat.one_le_pow _ _ (by omega)
    have hthree : 3 * r^43 ≤ r^44 := const_mul_pow_le_pow (by omega) (by decide) (by omega)
    omega

/-- A sampled reservoir supports every local step required by the high router.
Only the first endpoint is assumed non-low: the common label puts the second
endpoint in the same augmented class. No finiteness of the job type is needed. -/
theorem stepAvailable_of_reservoir {I : Type*} [DecidableEq V] {G : SimpleGraph V}
    {F R : Finset V} {r : ℕ} (s : Setup G F r) (cert : s.ReservoirCert R)
    (x y : I → V) (W : I → Finset V) (hr : 64 ≤ r) (hm : Fintype.card V ≤ r^1001)
    (hW : ∀ i, (W i).card ≤ r^450) (hN : ∀ i, x i ∉ s.low)
    (hL : ∀ i, s.label (x i) = s.label (y i)) :
    StepAvailable G r x y (fun j ↦ s.label (x j) ∩ R) W := by
  classical
  intro j U hU hUx hUy
  let Q := s.label (x j)
  let B := Q ∩ R
  let T := W j ∪ saturatedVertices U (r^700)
  let U₁ := insert s(x j, y j) U
  have hr₀ : 0 < r := by omega
  have hQ : Q ∈ s.parts := s.label_mem_iff.mpr (hN j)
  have hT : T.card ≤ r^451 := (card_union_le (W j) _).trans
    (forbidden_budget hr (hW j) (card_saturatedVertices_le_of_budget hr hU))
  have hB : r^978 ≤ B.card := cert.card_inter hQ
  obtain ⟨a, haB, haT⟩ := exists_mem_notMem_of_card_lt_card (hT.trans_lt
    ((Nat.pow_lt_pow_right (by omega : 1 < r) (by decide : 451 < 978)).trans_le hB))
  have ha : a ∈ B \ T := mem_sdiff.mpr ⟨haB, haT⟩
  have outside (v : V) (hv : v ∉ T) : v ∉ W j ∧ (usedNeighbors univ U v).card ≤ r^700 := by
    simpa only [T, mem_union, mem_saturatedVertices, not_or, not_lt] using hv
  have hload (v : V) (hv : v ∈ B \ T) : (usedNeighbors B U₁ v).card ≤ r^700 + 1 :=
    (card_usedNeighbors_insert_le B U s(x j, y j) v).trans
      (Nat.add_le_add_right (outside v (mem_sdiff.mp hv).2).2 1)

  let D := Fintype.card V / r^958 + 2
  obtain ⟨hg, hD⟩ := layer_budget hr hm
  have hcover (b : V) (hb : b ∈ B) : robustLayer G Q b (r^958) D = Q :=
    robustLayer_cover G (s.expands Q hQ) (mem_inter.mp hb).1 (s.two_le_card Q hQ)
      Q.card_le_univ (Nat.pow_pos hr₀) hg hg
  have hprior (b : V) (hb : b ∈ B) (z : V) (_ : z ∈ B) : 2 ≤ robustRank G Q b (r^958) z →
      r^956 ≤ ((robustPrior G Q b (r^958) z) ∩ B).card :=
    cert.prior Q hQ b (mem_inter.mp hb).1 z
  have hK : T.card + (r^700 + 1) + (r^700 + 1) + 2 < r^956 :=
    (fresh_budget hr hT (Nat.add_le_add_right (Nat.pow_le_pow_right hr₀ (by decide : 700 ≤ 800)) 1)).trans_le
      (Nat.pow_le_pow_right hr₀ (by decide : 837 ≤ 956))
  have hEnd (v : V) (hv : s.label v = Q) (hu : (usedNeighbors univ U v).card ≤ r^800) :
      T.card + (r^700 + 1) + (usedNeighbors B U₁ v).card + 2 < (B.filter (G.Adj v)).card := by
    have hn : v ∉ s.low := s.label_mem_iff.mp (by rwa [hv])
    have hd := cert.augmented v hn
    rw [hv, degreeIn_eq_card_filter] at hd
    exact (fresh_budget hr hT ((card_usedNeighbors_insert_le B U s(x j, y j) v).trans
      (Nat.add_le_add_right hu 1))).trans_le hd

  obtain ⟨p, hp, hlen, hdis, _, hint⟩ := exists_single_route_of_decidable G
    (show B ⊆ Q from inter_subset_left) hcover hprior ha (hload a ha) hload hK
    (hEnd _ rfl hUx) (hEnd _ (hL j).symm hUy)
  refine ⟨p, hp, hlen.trans ?_, hdis, ?_⟩
  · have htwo : 2 ≤ r^44 := (show 2 ≤ r by omega).trans (Nat.le_self_pow (by decide) r)
    change 2 * (Fintype.card V / r^958 + 2) + 2 ≤ 3 * r^44
    omega
  · intro v hv
    obtain ⟨hvB, hvT⟩ := mem_sdiff.mp (hint v hv)
    obtain ⟨hvW, hvU⟩ := outside v hvT
    exact ⟨mem_sdiff.mpr ⟨hvB, hvW⟩, hvU⟩

end EG.High
