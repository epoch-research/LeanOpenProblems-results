import Submission.Term32.Additive

/-!
# A finite obstruction for a menu of two-input linear relations
-/

namespace Erdos101.GainObstruction

open Finset Erdos101.Additive

variable {K G ι υ : Type*} [Field K] [AddCommGroup G] [Module K G]

def ProjectiveCap (K : Type*) [Field K] [Module K G] (r : ℕ) (I : Finset ι) (w : ι → G) : Prop :=
  ∀ (p v : G) (J : Finset ι), J ⊆ I → (∀ i ∈ J, w i ∈ Submodule.span K {p, v}) → J.card ≤ r








theorem ProjectiveCap.smul {r : ℕ} {I : Finset ι} {w : ι → G} (hcap : ProjectiveCap K r I w)
    (s : ι → K) (hs : ∀ i ∈ I, s i ≠ 0) : ProjectiveCap K r I (fun i => s i • w i) := by
  intro p v J hJ hm
  apply hcap p v J hJ
  intro i hi
  exact ((Submodule.span K {p, v}).smul_mem_iff (hs i (hJ hi))).mp (hm i hi)

theorem ProjectiveCap.natLineCap [CharZero K] [DecidableEq G] {r : ℕ} {I : Finset ι} {w : ι → G}
    (hcap : ProjectiveCap K r I w) : NatLineCap r (I.image w) := by
  classical
  intro p v hv L
  let U := Submodule.span K {p, v}
  let J := I.filter fun i => w i ∈ U
  let f (j : ℕ) := p - j • v
  let T := (range L).filter fun j => f j ∈ I.image w
  have hf : Function.Injective f := by
    intro i j hij
    apply Nat.cast_injective (R := K)
    apply smul_left_injective K hv
    simpa only [Nat.cast_smul_eq_nsmul] using (sub_right_inj.mp hij : i • v = j • v)
  have hmem (j : ℕ) : f j ∈ U := by
    apply U.sub_mem (Submodule.subset_span (Set.mem_insert p {v}))
    rw [← Nat.cast_smul_eq_nsmul K]
    exact U.smul_mem _ (Submodule.subset_span (by simp))
  change T.card ≤ r
  calc
    T.card ≤ (J.image w).card := by
      apply card_le_card_of_injOn f _ hf.injOn
      intro j hj
      obtain ⟨i, hi, h⟩ := mem_image.mp (mem_filter.mp hj).2
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, h.symm ▸ hmem j⟩, h⟩
    _ ≤ J.card := card_image_le
    _ ≤ r := hcap p v J (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)


theorem natLineCap_image_smul [DecidableEq G] {r : ℕ} {W : Finset G} (hcap : NatLineCap r W)
    {α : K} (hα : α ≠ 0) : NatLineCap r (W.image (fun x => α • x)) := by
  intro p v hv L
  refine (card_le_card ?_).trans
    (hcap (α⁻¹ • p) (α⁻¹ • v) (smul_ne_zero (inv_ne_zero hα) hv) L)
  intro j hj
  obtain ⟨hj, hmem⟩ := mem_filter.mp hj
  obtain ⟨x, hx, heq⟩ := mem_image.mp hmem
  have h : x = α⁻¹ • p - j • (α⁻¹ • v) := by
    simpa only [inv_smul_smul₀ hα, smul_sub, smul_comm α⁻¹ j] using
      congrArg (fun z : G => α⁻¹ • z) heq
  exact mem_filter.mpr ⟨hj, h ▸ hx⟩

def gainBound (C D r na nb : ℕ) : ℕ :=
  let H := (C + 1)^2 * D * (na * nb) + 1
  let d := 16 * H^2 * (256 * H^3)^2
  let L := d^3 * r + 1
  4 * H * (d^L)^L


omit [Field K] in
/-- A cover by menu pairs has a large member. The cover need not be disjoint: sites with
more than one admissible coefficient pair require no arbitrary global choice. -/
private theorem freeze_pair (E : Finset υ) (A B : Finset K) (P : K → K → υ → Prop)
    (hne : E.Nonempty) (h : ∀ e ∈ E, ∃ α ∈ A, ∃ β ∈ B, P α β e) :
    ∃ α ∈ A, ∃ β ∈ B, ∃ F ⊆ E, E.card ≤ (A.card * B.card) * F.card ∧ ∀ e ∈ F, P α β e := by
  classical
  let colors := A ×ˢ B
  let fiber (t : K × K) := E.filter (P t.1 t.2)
  have hc : colors.Nonempty := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨α, hα, β, hβ, -⟩ := h e he
    exact ⟨(α, β), mem_product.mpr ⟨hα, hβ⟩⟩
  obtain ⟨t, ht, hmax⟩ := colors.exists_max_image (fun t => (fiber t).card) hc
  have hsub : E ⊆ colors.biUnion fiber := by
    intro e he
    obtain ⟨α, hα, β, hβ, hrel⟩ := h e he
    exact mem_biUnion.mpr ⟨(α, β), mem_product.mpr ⟨hα, hβ⟩, mem_filter.mpr ⟨he, hrel⟩⟩
  obtain ⟨hα, hβ⟩ := mem_product.mp ht
  refine ⟨t.1, hα, t.2, hβ, fiber t, filter_subset _ _, ?_, fun _ he => (mem_filter.mp he).2⟩
  simpa only [colors, card_product] using (card_le_card hsub).trans
    (card_biUnion_le_card_mul colors fiber _ hmax)

theorem bound_of_natLineCap [DecidableEq G] (I : Finset ι) (w : ι → G) (E : Finset υ)
    (a b c : υ → ι) (A B : Finset K) {C D r n : ℕ} (hw : Set.InjOn w ↑I)
    (hcap : NatLineCap r (I.image w)) (hA : 0 ∉ A) (hB : 0 ∉ B)
    (hlabels : ∀ e ∈ E, a e ∈ I ∧ b e ∈ I ∧ c e ∈ I)
    (hpairs : Set.InjOn (fun e => (a e, b e)) ↑E)
    (hgain : ∀ e ∈ E, ∃ α ∈ A, ∃ β ∈ B, w (c e) = α • w (a e) + β • w (b e))
    (hI : I.card ≤ C * n) (hE : n^2 ≤ D * E.card) : n ≤ gainBound C D r A.card B.card := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have hne := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hn 2).trans_le hE))
  obtain ⟨α, hαA, β, hβB, F, hFE, hcount, hrel⟩ := freeze_pair E A B _ hne hgain
  have hα : α ≠ 0 := fun heq => hA (heq ▸ hαA)
  have hβ : β ≠ 0 := fun heq => hB (heq ▸ hβB)
  let W := I.image w
  let X := W.image (fun x => α • x)
  let Y := W.image (fun x => β • x)
  let graph := (Y ×ˢ X).filter fun t => t.2 + t.1 ∈ W
  have hgraph : F.card ≤ ∑ y ∈ Y, (X.filter fun x => x + y ∈ W).card := by
    have hmap : F.card ≤ graph.card := by
      apply card_le_card_of_injOn (fun e => (β • w (b e), α • w (a e)))
      · intro e he
        obtain ⟨ha, hb, hc⟩ := hlabels e (hFE he)
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_image_of_mem w hb),
          mem_image_of_mem _ (mem_image_of_mem w ha)⟩, ?_⟩
        change α • w (a e) + β • w (b e) ∈ W
        rw [← hrel e he]
        exact mem_image_of_mem w hc
      · intro i hi j hj hij
        obtain ⟨hai, hbi, -⟩ := hlabels i (hFE hi)
        obtain ⟨haj, hbj, -⟩ := hlabels j (hFE hj)
        apply hpairs (hFE hi) (hFE hj)
        exact Prod.ext (hw hai haj (smul_right_injective G hα (congrArg Prod.snd hij)))
          (hw hbi hbj (smul_right_injective G hβ (congrArg Prod.fst hij)))
    simpa only [graph, card_filter, sum_product] using hmap
  let M := (C + 1) * n
  let H := (C + 1)^2 * D * (A.card * B.card) + 1
  have hW : W.card ≤ M := card_image_le.trans (hI.trans (Nat.mul_le_mul_right n (Nat.le_succ C)))
  let edges := ∑ y ∈ Y, (X.filter fun x => x + y ∈ W).card
  have he : M^2 ≤ H * edges := calc
    M^2 = (C + 1)^2 * n^2 := mul_pow ..
    _ ≤ (C + 1)^2 * (D * ((A.card * B.card) * edges)) := Nat.mul_le_mul_left _
      (hE.trans (Nat.mul_le_mul_left D (hcount.trans (Nat.mul_le_mul_left _ hgraph))))
    _ = ((C + 1)^2 * D * (A.card * B.card)) * edges := by ac_rfl
    _ ≤ H * edges := Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact (Nat.le_mul_of_pos_left n (Nat.succ_pos C)).trans
    (bound_of_dense_sums X Y W (Nat.mul_pos (Nat.succ_pos C) hn) (Nat.succ_pos _)
      (card_image_le.trans hW) (card_image_le.trans hW) hW (natLineCap_image_smul hcap hα) he)

theorem bound_of_projectiveCap [CharZero K] (I : Finset ι) (w : ι → G) (E : Finset υ)
    (a b c : υ → ι) (A B : Finset K) {C D r n : ℕ} (hw : Set.InjOn w ↑I)
    (hcap : ProjectiveCap K r I w) (hA : 0 ∉ A) (hB : 0 ∉ B)
    (hlabels : ∀ e ∈ E, a e ∈ I ∧ b e ∈ I ∧ c e ∈ I)
    (hpairs : Set.InjOn (fun e => (a e, b e)) ↑E)
    (hgain : ∀ e ∈ E, ∃ α ∈ A, ∃ β ∈ B, w (c e) = α • w (a e) + β • w (b e))
    (hI : I.card ≤ C * n) (hE : n^2 ≤ D * E.card) : n ≤ gainBound C D r A.card B.card := by
  classical
  exact bound_of_natLineCap I w E a b c A B hw hcap.natLineCap hA hB hlabels hpairs hgain hI hE


end Erdos101.GainObstruction
