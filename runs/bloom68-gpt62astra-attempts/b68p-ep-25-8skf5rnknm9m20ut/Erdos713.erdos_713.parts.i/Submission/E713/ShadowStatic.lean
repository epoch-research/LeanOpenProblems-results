import Submission.E713.Interface

/-! # Static neighborhood overlap, including the diagonal

This is an incidence bound in the original simple host. No bound on the
square mass of its exceptional pairs is needed.
-/
namespace E713.Shadow
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma common13 (hf : J.Free G) (A Z : Finset V) (ha : A.card = 13)
    (hz : ∀ a ∈ A, ∀ z ∈ Z, G.Adj a z) : Z.card ≤ 15 := by
  by_contra! h
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α := Anchor) (β := A) (by simpa [Anchor,Gate,ha] using (le_refl 13))
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le (α := Witness) (β := Z) (by simpa [Witness,Gate] using (show 16 ≤ Z.card by omega))
  let p := a.trans (Function.Embedding.subtype _)
  let q := w.trans (Function.Embedding.subtype _)
  have adj (i j) : G.Adj (p i) (q j) := hz _ (a i).property _ (w j).property
  apply hf
  refine ⟨⟨⟨Sum.elim p q,?_⟩,Sum.elim_injective.mpr ⟨p.injective,q.injective,fun i j ↦ (adj i j).ne⟩⟩⟩
  rintro (i|j) (i'|j') h <;> first | exact (adj _ _) | exact (adj _ _).symm | exact h.elim

def overlaps (G : SimpleGraph V) (T : ℝ) (x : V) := univ.filter fun z ↦ T ≤ ((mates G x z).card : ℝ)

lemma static_bound (hf : J.Free G) {D T : ℝ} (hD : ∀ x, (G.degree x : ℝ) ≤ D) (hT : 26 ≤ T) (x : V) :
    ((overlaps G T x).card : ℝ) ≤ 15*(2*D/T)^13 := by
  let H := overlaps G T x
  let S := (G.neighborFinset x).powersetCard 13
  let F (z : V) := S.filter fun A ↦ A ⊆ G.neighborFinset z
  have heq (z) : F z = (mates G x z).powersetCard 13 := by ext A; simp [F,S,mates,subset_inter_iff,and_assoc,and_comm,and_left_comm]
  have hc (A) (h : A ∈ S) : (H.filter fun z ↦ A ⊆ G.neighborFinset z).card ≤ 15 := by
    apply common13 hf A _ (mem_powersetCard.mp h).2
    intro a ha z hz; exact ((G.mem_neighborFinset _ _).mp ((mem_filter.mp hz).2 ha)).symm
  have hu : ∑ z ∈ H, (F z).card ≤ S.card * 15 := by
    calc
      _ = ∑ A ∈ S, (H.filter fun z ↦ A ⊆ G.neighborFinset z).card := by simp only [F,card_filter]; rw [sum_comm]
      _ ≤ ∑ _ ∈ S, 15 := sum_le_sum hc
      _ = _ := by simp
  have hTp : 0 < T := by linarith
  let f : ℝ := Nat.factorial 13
  have fp : 0 < f := by dsimp [f]; positivity
  have hl (z) (hz : z ∈ H) : (T/2)^13 / f ≤ ((F z).card : ℝ) := by
    have hh : T ≤ ((mates G x z).card : ℝ) := (mem_filter.mp hz).2
    have hn : 13 ≤ (mates G x z).card := by exact_mod_cast (show (13:ℝ) ≤ (mates G x z).card by linarith)
    rw [heq,card_powersetCard]
    apply le_trans _ (Nat.pow_le_choose (α := ℝ) 13 _)
    dsimp [f]; gcongr
    rw [Nat.cast_sub (by omega : 13 ≤ (mates G x z).card + 1),Nat.cast_add]; norm_num; linarith
  have low := sum_le_sum hl
  have up : ((∑ z ∈ H, (F z).card : ℕ) : ℝ) ≤ S.card * (15:ℝ) := by exact_mod_cast hu
  have sup' : (S.card : ℝ) ≤ D^13 / f := by
    rw [Finset.card_powersetCard]; apply (Nat.choose_le_pow_div (α := ℝ) ..).trans
    dsimp [f]; gcongr; simpa using hD x
  push_cast at up
  simp only [sum_const,nsmul_eq_mul] at low
  have h := low.trans (up.trans (mul_le_mul_of_nonneg_right sup' (by norm_num)))
  change (H.card : ℝ) ≤ _
  rw [div_pow,mul_div_assoc']; apply (le_div_iff₀ (pow_pos hTp _)).mpr
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right fp] at h
  calc
    _ = ((H.card : ℝ) * (T / 2) ^ 13) * 2^13 := by ring
    _ ≤ _ := by nlinarith only [h]

end
end E713.Shadow
