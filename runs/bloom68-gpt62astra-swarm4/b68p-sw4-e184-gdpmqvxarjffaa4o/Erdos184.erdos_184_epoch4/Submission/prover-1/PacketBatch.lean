import Submission.PacketDefs

/-! # Building a batch of light, mutually separated packets

Apply weighted Pósa in the current induced graph and discard the closed neighborhood
of its packet. Each discarded neighborhood costs at most three times the packet's size.
-/

namespace Erdos184

open SimpleGraph

variable {V : Type*}

/-- One application of Pósa in `A`. In ambient coordinates, `D` is the packet plus
all its neighbors in `A`. No condition on the neighbors outside `A` is needed. -/
private theorem exists_packet_step [DecidableEq V] (F : SimpleGraph V) (A : Finset V) (hA : A.Nonempty)
    (μ : V → ℝ) (η : ℝ) (hnonneg : ∀ x ∈ A, 0 ≤ μ x) (hatom : ∀ x ∈ A, μ x ≤ η)
    (hcycles : ∀ (v : V) (p : F.Walk v v), p.IsCycle → (∑ x ∈ p.support.toFinset, μ x) ≤ η) :
    ∃ Q D : Finset V, Q.Nonempty ∧ Q ⊆ D ∧ D ⊆ A ∧ (∑ x ∈ Q, μ x) ≤ 2 * η ∧
      D.card ≤ 3 * Q.card ∧ ∀ x ∈ Q, ∀ y ∈ A \ D, ¬ F.Adj x y := by
  let G := F.induce (A : Set V)
  let e : ↥A ↪ V := Function.Embedding.subtype _
  let f : G →g F := (Copy.induce F (A : Set V)).toHom
  have hlight (v : ↥A) (p : G.Walk v v) (hp : p.IsCycle) :
      (∑ x ∈ p.support.toFinset, μ (e x)) ≤ η := by
    have h := hcycles _ (p.map f) (hp.map (f := f) e.injective)
    have heq : (p.map f).support.toFinset = p.support.toFinset.map e := by
      ext y
      simp only [Walk.support_map, List.mem_toFinset, List.mem_map, Finset.mem_map]
      rfl
    rwa [heq, Finset.sum_map] at h
  let : Nonempty ↥A := hA.to_subtype
  obtain ⟨R, hR, hmass, hcard, -⟩ := G.exists_weighted_posa_set (fun x ↦ μ (e x)) η
    (fun x ↦ hnonneg (e x) x.property) (fun x ↦ hatom x x.property) hlight
  refine ⟨R.map e, (R ∪ G.externalNeighborhood R).map e, Finset.map_nonempty.mpr hR,
    Finset.map_subset_map.mpr Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
    exact x.property
  · rwa [Finset.sum_map]
  · simp only [Finset.card_map]
    have h := Finset.card_union_le R (G.externalNeighborhood R)
    omega
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hyA, hyD⟩ := Finset.mem_sdiff.mp hy
    let b : ↥A := ⟨y, hyA⟩
    apply hyD
    apply Finset.mem_map_of_mem e (a := b)
    by_cases hb : b ∈ R
    · exact Finset.mem_union_left _ hb
    · exact Finset.mem_union_right _ (mem_externalNeighborhood.mpr ⟨hb, a, ha, hxy⟩)

/-- Repeated weighted Pósa extraction. The packets collectively contain at least a third
of the active vertices and have mass at most `2 * η` each. In particular, all separation
properties refer to the ambient graph `F`, not just to some intermediate induced graph. -/
theorem exists_packet_batch_of_nonnegOn [DecidableEq V] (F : SimpleGraph V) (A : Finset V) (μ : V → ℝ) (η : ℝ)
    (hnonneg : ∀ x ∈ A, 0 ≤ μ x) (hatom : ∀ x ∈ A, μ x ≤ η)
    (hcycles : ∀ (v : V) (p : F.Walk v v), p.IsCycle → (∑ x ∈ p.support.toFinset, μ x) ≤ η) :
    ∃ T : Finset (Finset V), IsPackets F A T ∧ A.card ≤ 3 * (∑ Q ∈ T, Q.card) ∧
      ∀ Q ∈ T, (∑ x ∈ Q, μ x) ≤ 2 * η := by
  induction A using Finset.strongInductionOn with | _ A ih
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, ⟨by simp, by simp, by simp, by simp⟩, by simp, by simp⟩
  obtain ⟨Q, D, hQ, hQD, hDA, hw, hsize, hcut⟩ :=
    exists_packet_step F A hA μ η hnonneg hatom hcycles
  obtain ⟨T, hT, hcount, hmass⟩ := ih (A \ D) (Finset.sdiff_ssubset hDA (hQ.mono hQD))
    (fun x hx ↦ hnonneg x (Finset.sdiff_subset hx)) (fun x hx ↦ hatom x (Finset.sdiff_subset hx))
  have hd (S) (hS : S ∈ T) : Disjoint Q S := Finset.disjoint_left.mpr fun _ hxQ hxS ↦
    (Finset.mem_sdiff.mp (hT.contained S hS hxS)).2 (hQD hxQ)
  have hQT : Q ∉ T := by
    obtain ⟨x, hx⟩ := hQ
    intro h
    exact Finset.disjoint_left.mp (hd Q h) hx hx
  refine ⟨insert Q T, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact hQ
    · exact hT.nonempty _ hS
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact hQD.trans hDA
    · exact (hT.contained _ hS).trans Finset.sdiff_subset
  · rw [Finset.coe_insert]
    exact hT.disjoint.insert_of_notMem hQT hd
  · intro S hS U hU hne x hx y hy
    rcases Finset.mem_insert.mp hS with rfl | hST <;> rcases Finset.mem_insert.mp hU with rfl | hUT
    · exact (hne rfl).elim
    · exact hcut x hx y (hT.contained _ hUT hy)
    · exact fun h ↦ hcut y hy x (hT.contained _ hST hx) h.symm
    · exact hT.separated _ hST _ hUT hne x hx y hy
  · rw [Finset.sum_insert hQT]
    have h := Finset.card_sdiff_add_card_eq_card hDA
    omega
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact hw
    · exact hmass _ hS

/-- Weighted packet extraction with globally nonnegative masses. Only the atom bound
has to hold on the active set. -/
theorem exists_packet_batch [DecidableEq V] (F : SimpleGraph V) (A : Finset V) (μ : V → ℝ) (η : ℝ)
    (hnonneg : ∀ x, 0 ≤ μ x) (hatom : ∀ x ∈ A, μ x ≤ η)
    (hcycles : ∀ (v : V) (p : F.Walk v v), p.IsCycle → (∑ x ∈ p.support.toFinset, μ x) ≤ η) :
    ∃ T : Finset (Finset V), IsPackets F A T ∧ A.card ≤ 3 * (∑ Q ∈ T, Q.card) ∧
      ∀ Q ∈ T, (∑ x ∈ Q, μ x) ≤ 2 * η :=
  exists_packet_batch_of_nonnegOn F A μ η (fun x _ ↦ hnonneg x) hatom hcycles

/- Trimming packets with reciprocal-degree weights. -/

/-- Keep exactly the vertices whose degree parameter is at least four times the
*original* size of their packet. -/
def trimPacket (d : V → ℕ) (Q : Finset V) : Finset V :=
  Q.filter fun x ↦ 4 * Q.card ≤ d x

/-- Markov's bound for one packet: at reciprocal-degree mass at most `1/8`, at most
half the vertices can have degree less than `4 * Q.card`. -/
theorem card_le_two_mul_trimPacket (d : V → ℕ) (Q : Finset V) (hd : ∀ x ∈ Q, 0 < d x)
    (hmass : (∑ x ∈ Q, 1 / (d x : ℝ)) ≤ 2 * (1 / 16 : ℝ)) :
    Q.card ≤ 2 * (trimPacket d Q).card := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · simp
  let B := Q \ trimPacket d Q
  have hB : B ⊆ Q := Finset.sdiff_subset
  have hsmall (x) (hx : x ∈ B) : d x ≤ 4 * Q.card := by
    apply le_of_lt
    apply lt_of_not_ge
    exact fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hB hx, h⟩)
  have hbound : (∑ _x ∈ B, 1 / (4 * (Q.card : ℝ))) ≤ 2 * (1 / 16 : ℝ) := calc
    _ ≤ ∑ x ∈ B, 1 / (d x : ℝ) := Finset.sum_le_sum fun x hx ↦
      one_div_le_one_div_of_le (by exact_mod_cast hd x (hB hx)) (by exact_mod_cast hsmall x hx)
    _ ≤ ∑ x ∈ Q, 1 / (d x : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hB (by intros; positivity)
    _ ≤ _ := hmass
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hbound
  have hpos : (0 : ℝ) < Q.card := by exact_mod_cast Finset.card_pos.mpr hQ
  have h := (div_le_iff₀ (by positivity : 0 < 4 * (Q.card : ℝ))).mp hbound
  have hbad : 2 * B.card ≤ Q.card := by
    have : 2 * (B.card : ℝ) ≤ Q.card := by linarith
    exact_mod_cast this
  have htotal : B.card + (trimPacket d Q).card = Q.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  omega

/-- Trimming a batch preserves separation. The explicit image family makes it possible
to recover the old packet from which each new packet came. -/
theorem IsPackets.trim_batch [DecidableEq V] {F : SimpleGraph V} {A : Finset V} {T : Finset (Finset V)}
    (hT : IsPackets F A T) (d : V → ℕ) (hcover : A.card ≤ 3 * (∑ Q ∈ T, Q.card))
    (hd : ∀ x ∈ A, 16 ≤ d x) (hmass : ∀ Q ∈ T, (∑ x ∈ Q, 1 / (d x : ℝ)) ≤ 2 * (1 / 16 : ℝ)) :
    IsPackets F A (T.image (trimPacket d)) ∧
      A.card ≤ 6 * (∑ R ∈ T.image (trimPacket d), R.card) ∧
      ∀ R ∈ T.image (trimPacket d), ∀ x ∈ R, 4 * R.card ≤ d x := by
  have hsub (Q) : trimPacket d Q ⊆ Q := Finset.filter_subset ..
  have hhalf (Q) (hQ : Q ∈ T) : Q.card ≤ 2 * (trimPacket d Q).card :=
    card_le_two_mul_trimPacket d Q
      (fun x hx ↦ (by decide : 0 < 16).trans_le (hd x (hT.contained Q hQ hx))) (hmass Q hQ)
  have hne (Q) (hQ : Q ∈ T) : (trimPacket d Q).Nonempty := by
    have := hhalf Q hQ
    have := Finset.card_pos.mpr (hT.nonempty Q hQ)
    apply Finset.card_pos.mp
    omega
  have hinj : Set.InjOn (trimPacket d) (T : Set (Finset V)) := by
    intro Q hQ R hR heq
    obtain ⟨x, hx⟩ := hne Q hQ
    exact hT.disjoint.elim hQ hR (Finset.not_disjoint_iff.mpr ⟨x, hsub Q hx, hsub R (heq ▸ hx)⟩)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro R hR
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact hne Q hQ
  · intro R hR
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact (hsub Q).trans (hT.contained Q hQ)
  · rw [Finset.coe_image]
    exact hT.disjoint.image_of_le hsub
  · intro R hR S hS hRS x hx y hy
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hS
    exact hT.separated _ hQ _ hP (ne_of_apply_ne _ hRS) x (hsub Q hx) y (hsub P hy)
  · rw [Finset.sum_image hinj]
    have hle : (∑ Q ∈ T, Q.card) ≤ 2 * (∑ Q ∈ T, (trimPacket d Q).card) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hhalf
    omega
  · intro R hR x hx
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hR
    exact (Nat.mul_le_mul_left 4 (Finset.card_le_card (hsub Q))).trans (Finset.mem_filter.mp hx).2

/-- Existential interface for trimming an existing packet batch. -/
theorem trim_packet_batch {F : SimpleGraph V} {A : Finset V} {T : Finset (Finset V)}
    (d : V → ℕ) (hT : IsPackets F A T) (hcover : A.card ≤ 3 * (∑ Q ∈ T, Q.card))
    (hd : ∀ x ∈ A, 16 ≤ d x) (hmass : ∀ Q ∈ T, (∑ x ∈ Q, 1 / (d x : ℝ)) ≤ 2 * (1 / 16 : ℝ)) :
    ∃ T' : Finset (Finset V), IsPackets F A T' ∧ A.card ≤ 6 * (∑ R ∈ T', R.card) ∧
      ∀ R ∈ T', ∀ x ∈ R, 4 * R.card ≤ d x := by
  classical
  exact ⟨_, hT.trim_batch d hcover hd hmass⟩

/-- With reciprocal-degree cycle weights, extraction followed by trimming produces a
sixth of the active vertices in packets satisfying the required pointwise degree bound. -/
theorem exists_trimmed_packet_batch [DecidableEq V] (F : SimpleGraph V) (A : Finset V) (d : V → ℕ)
    (hd : ∀ x ∈ A, 16 ≤ d x) (hcycles : ∀ (v : V) (p : F.Walk v v),
      p.IsCycle → (∑ x ∈ p.support.toFinset, 1 / (d x : ℝ)) ≤ 1 / 16) :
    ∃ T : Finset (Finset V), IsPackets F A T ∧ A.card ≤ 6 * (∑ R ∈ T, R.card) ∧
      ∀ R ∈ T, ∀ x ∈ R, 4 * R.card ≤ d x := by
  obtain ⟨T, hT, hcover, hmass⟩ := exists_packet_batch F A (fun x ↦ 1 / (d x : ℝ)) (1 / 16)
    (fun x ↦ by positivity)
    (fun x hx ↦ one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd x hx)) hcycles
  exact trim_packet_batch d hT hcover hd hmass

end Erdos184
