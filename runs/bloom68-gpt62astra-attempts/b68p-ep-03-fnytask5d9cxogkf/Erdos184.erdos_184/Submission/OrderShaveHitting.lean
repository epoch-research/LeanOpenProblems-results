import Submission.Targets

/-! A finite, deterministic multi-transversal lemma, used to thin a routing reservoir. -/
namespace EG.OrderTools
variable {V : Type*} [DecidableEq V]
open Finset

private def missed (F : Finset (Finset V)) (H : Finset V) :=
  F.filter (fun A => Disjoint A H)

private theorem missed_union (F : Finset (Finset V)) (H K : Finset V) :
    missed F (H ∪ K) = missed (missed F H) K := by
  ext; simp [missed, Finset.disjoint_union_right, and_assoc]

/-- In a family of `b`-element-or-larger sets, a point hits at least a `1/k` fraction. -/
private theorem popular {S : Finset V} {F : Finset (Finset V)} {b k : ℕ}
    (hb : 0 < b) (hs : S.card ≤ b * k) (hf : F.Nonempty)
    (hF : ∀ A ∈ F, A ⊆ S ∧ b ≤ A.card) :
    ∃ v ∈ S, F.card ≤ k * (F.filter (fun A => v ∈ A)).card := by
  classical
  obtain ⟨A,hA⟩ := hf
  have hS : S.Nonempty := (Finset.card_pos.mp (hb.trans_le (hF A hA).2)).mono (hF A hA).1
  let c := fun v : V => (F.filter (fun A => v ∈ A)).card
  obtain ⟨v,hv,hmax⟩ := S.exists_max_image c hS
  refine ⟨v,hv, Nat.le_of_mul_le_mul_left ?_ hb⟩
  calc
    b * F.card = ∑ _A ∈ F, b := by simp [Nat.mul_comm]
    _ ≤ ∑ A ∈ F, (S.filter (fun v => v ∈ A)).card := by
      apply Finset.sum_le_sum; intro A hA
      have he : S.filter (fun v => v ∈ A) = A := by ext; simp; exact fun h => (hF A hA).1 h
      rw [he]; exact (hF A hA).2
    _ = ∑ v ∈ S, c v := by simp only [c, Finset.card_filter]; rw [Finset.sum_comm]
    _ ≤ ∑ _w ∈ S, c v := Finset.sum_le_sum hmax
    _ = S.card * c v := by simp
    _ ≤ b * (k * c v) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hs

private theorem thin_steps {S : Finset V} {b k : ℕ} (hb : 0 < b) (hs : S.card ≤ b*k)
    (m j : ℕ) (F : Finset (Finset V)) (hF : ∀ A ∈ F, A ⊆ S ∧ b ≤ A.card) :
    ∃ H ⊆ S, H.card ≤ j ∧ (2*(missed F H).card ≤ m ∨
      j*m + (2*k)*(missed F H).card ≤ (2*k)*F.card) := by
  classical
  induction j generalizing F with
  | zero => exact ⟨∅,by simp,by simp,Or.inr (by simp [missed])⟩
  | succ j ih =>
    by_cases h : 2*F.card ≤ m
    · exact ⟨∅,by simp,by simp,Or.inl (by simpa [missed] using h)⟩
    have hf : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v,hv,hpop⟩ := popular hb hs hf hF
    let G := missed F {v}
    have hG : G ⊆ F := Finset.filter_subset ..
    obtain ⟨H,hHS,hH,hsmall | hdec⟩ := ih G (fun A hA => hF A (hG hA))
    · exact ⟨{v} ∪ H,Finset.union_subset (by simpa) hHS,
        ((Finset.card_union_le _ _).trans (by simp; omega)), Or.inl (by rwa [missed_union])⟩
    · refine ⟨{v} ∪ H,Finset.union_subset (by simpa) hHS,
        ((Finset.card_union_le _ _).trans (by simp; omega)),Or.inr ?_⟩
      rw [missed_union]; change (j+1)*m + (2*k)*(missed G H).card ≤ _
      have hcount : G.card + (F.filter (fun A => v ∈ A)).card = F.card := by
        simpa [G,missed,Finset.disjoint_singleton_right, Nat.add_comm] using
          (F.card_filter_add_card_filter_not (fun A => v ∈ A))
      have hgain : m ≤ 2*(k*(F.filter (fun A => v ∈ A)).card) := by omega
      calc
        _ = (j*m + (2*k)*(missed G H).card) + m := by ring
        _ ≤ (2*k)*G.card + 2*(k*(F.filter (fun A => v ∈ A)).card) := Nat.add_le_add hdec hgain
        _ = _ := by rw [← hcount]; ring

private theorem thin_halves {S : Finset V} {F : Finset (Finset V)} {b k : ℕ}
    (hb : 0 < b) (hk : 0 < k) (hs : S.card ≤ b*k)
    (hF : ∀ A ∈ F, A ⊆ S ∧ b ≤ A.card) :
    ∃ H ⊆ S, H.card ≤ k ∧ 2*(missed F H).card ≤ F.card := by
  obtain ⟨H,hHS,hH,h | h⟩ := thin_steps hb hs F.card k F hF
  · exact ⟨H,hHS,hH,h⟩
  · refine ⟨H,hHS,hH,?_⟩
    have h' : k*(F.card + 2*(missed F H).card) ≤ k*(2*F.card) := by nlinarith only [h]
    have := Nat.le_of_mul_le_mul_left h' hk
    omega

private theorem thin_rounds {S : Finset V} {b k : ℕ} (hb : 0 < b) (hk : 0 < k)
    (hs : S.card ≤ b*k) (m : ℕ) (F : Finset (Finset V)) (hF : ∀ A ∈ F, A ⊆ S ∧ b ≤ A.card) :
    ∃ H ⊆ S, H.card ≤ m*k ∧ 2^m*(missed F H).card ≤ F.card := by
  induction m generalizing F with
  | zero => exact ⟨∅,by simp,by simp,by simp [missed]⟩
  | succ m ih =>
    obtain ⟨K,hK,hKc,hKg⟩ := thin_halves hb hk hs hF
    obtain ⟨H,hH,hHc,hHg⟩ := ih (missed F K) (fun A h => hF A (Finset.mem_filter.mp h).1)
    refine ⟨K ∪ H,Finset.union_subset hK hH, (Finset.card_union_le _ _).trans ?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [missed_union,pow_succ]; calc
        _ = 2*(2^m*(missed (missed F K) H).card) := by ring
        _ ≤ 2*(missed F K).card := Nat.mul_le_mul_left _ hHg
        _ ≤ F.card := hKg

/-- With enough slack in every candidate, build `q` hits by repeatedly hitting the
residual candidates (the previous hits have been removed). No independence assumptions. -/
theorem multi_hit {S : Finset V} {F : Finset (Finset V)} {b k m q : ℕ}
    (hb : 0 < b) (hk : 0 < k) (hs : S.card ≤ b*k) (hm : F.card < 2^m)
    (hF : ∀ A ∈ F, A ⊆ S ∧ b + q*(m*k) ≤ A.card) :
    ∃ H ⊆ S, H.card ≤ q*(m*k) ∧ ∀ A ∈ F, q ≤ (A ∩ H).card := by
  classical
  induction q with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ q ih =>
    obtain ⟨H,hH,hHc,hHt⟩ := ih (fun A hA => ⟨(hF A hA).1, by have := (hF A hA).2; rw [Nat.succ_mul] at this; omega⟩)
    let G := F.image (fun A => A \ H)
    have hG (B) (hB : B ∈ G) : B ⊆ S ∧ b ≤ B.card := by
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
      refine ⟨(Finset.sdiff_subset).trans (hF A hA).1,?_⟩
      have h := (hF A hA).2; rw [Nat.succ_mul] at h
      have := Finset.le_card_sdiff H A
      omega
    obtain ⟨K,hK,hKc,hKg⟩ := thin_rounds hb hk hs m G hG
    have hg : (missed G K).card = 0 := by
      by_contra! hz
      have hc : G.card ≤ F.card := Finset.card_image_le
      have h1 := Nat.mul_le_mul_left (2^m) (show 1 ≤ (missed G K).card by omega)
      simp only [Nat.mul_one] at h1
      omega
    refine ⟨H ∪ K,Finset.union_subset hH hK, (Finset.card_union_le _ _).trans ?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · intro A hA
      have hAK : ¬ Disjoint (A \ H) K := by
        intro hd
        have hB : A \ H ∈ missed G K := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hA,hd⟩
        simp [Finset.card_eq_zero.mp hg] at hB
      obtain ⟨v,hv,hvK⟩ := Finset.not_disjoint_iff.mp hAK
      have hvA := Finset.mem_sdiff.mp hv
      have hsub : A ∩ H ⊂ A ∩ (H ∪ K) := Finset.ssubset_iff_of_subset
        (Finset.inter_subset_inter (by rfl) Finset.subset_union_left) |>.mpr
          ⟨v,by simp [hvA,hvK]⟩
      have := Finset.card_lt_card hsub
      have := hHt A hA
      omega

end EG.OrderTools
