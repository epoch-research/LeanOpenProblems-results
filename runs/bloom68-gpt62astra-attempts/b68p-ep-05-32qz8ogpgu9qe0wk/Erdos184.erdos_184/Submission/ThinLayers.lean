import Submission.Interfaces

/-! Dense cuts give bounded-depth layers with large predecessor sets. -/
namespace EG184.Thin
open Finset

/-- Count crossing edges oriented from `Y` to `X`. -/
def cut (E : ES) (X Y : Block) : ℕ := ∑ z ∈ Y, (nb E z ∩ X).card

def DenseCuts (E : ES) (A : Block) (s : ℕ) : Prop :=
  ∀ X ⊆ A, X.Nonempty → (A \ X).Nonempty → X.card*(A \ X).card < s * cut E X (A \ X)

def ball (E : ES) (A : Block) (t x : ℕ) : ℕ → Block
  | 0 => nb E x
  | i+1 => let B := ball E A t x i; B ∪ A.filter fun z => t ≤ (nb E z ∩ B).card

lemma ball_sub {E : ES} {A : Block} (hA : verts E ⊆ A) (t x i : ℕ) : ball E A t x i ⊆ A := by
  induction i with
  | zero => exact (filter_subset ..).trans hA
  | succ i ih => exact union_subset ih (filter_subset ..)

lemma ball_mono (E : ES) (A : Block) (t x i : ℕ) : ball E A t x i ⊆ ball E A t x (i+1) := subset_union_left

/-- Apply the cut condition to the complement of a singleton. -/
lemma large_nb {E : ES} {A : Block} {s : ℕ} (hs : 16 ≤ s) (hn : s^99 < A.card)
    (hd : DenseCuts E A s) {x : ℕ} (hx : x ∈ A) : s^98 ≤ (nb E x).card := by
  let X := A \ {x}
  have hX : X.card + 1 = A.card := by simpa [X] using card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hx)
  have hp : 0 < s^99 := Nat.pow_pos (by omega)
  have hc : A \ X = {x} := Finset.sdiff_sdiff_eq_self (singleton_subset_iff.mpr hx)
  have hh := hd X sdiff_subset (card_pos.mp (by omega)) (by rw [hc]; simp)
  rw [hc] at hh; simp only [card_singleton,mul_one,cut,sum_singleton] at hh
  have hle := card_le_card (inter_subset_left : nb E x ∩ X ⊆ nb E x)
  have hpow : s^99 = s*s^98 := by ring
  apply Nat.le_of_mul_le_mul_left (c := s) _ (by omega)
  calc
    s*s^98 = s^99 := hpow.symm
    _ ≤ X.card := by omega
    _ ≤ s*(nb E x).card := hh.le.trans (Nat.mul_le_mul_left _ hle)

/-- One bootstrap step either finishes or gains at least `s^95` vertices.
If the complement is small, minimum degree gives the former. Otherwise count
crossing edges at vertices that do and do not join the ball. -/
private lemma gain {E : ES} {A B : Block} {s : ℕ} (hs : 16 ≤ s) (hn : s^99 < A.card)
    (hA : verts E ⊆ A) (hd : DenseCuts E A s) (hB : B ⊆ A) (hb : s^98 ≤ B.card) :
    let N := B ∪ A.filter fun z => s^95 ≤ (nb E z ∩ B).card
    A ⊆ N ∨ B.card+s^95 ≤ N.card := by
  let t := s^95
  let Y := A \ B
  let G := Y.filter fun z => t ≤ (nb E z ∩ B).card
  let N := B ∪ A.filter fun z => t ≤ (nb E z ∩ B).card
  change A ⊆ N ∨ B.card+t ≤ N.card
  have hG : G ⊆ Y := filter_subset ..
  have hp : 0 < s := by omega
  have hscale : 2*s*t ≤ s^97 := calc
    _ ≤ s*s*t := by gcongr; omega
    _ = _ := by dsimp [t]; ring
  have hscale' : 2*s^97 ≤ s^98 := calc
    _ ≤ s*s^97 := by gcongr; omega
    _ = _ := by ring
  by_cases hy : Y.card < s^97
  · left; intro z hz; apply mem_union_right; apply mem_filter.mpr; refine ⟨hz,?_⟩
    have hnb : nb E z ⊆ A := (filter_subset ..).trans hA
    have he : nb E z \ B ⊆ Y := Finset.sdiff_subset_sdiff_left _ hnb
    have hc := card_sdiff_add_card_inter (nb E z) B
    have hl := card_le_card he
    have hm := large_nb hs hn hd hz
    have ht : t ≤ s^97 := Nat.pow_le_pow_right hp (by decide : 95 ≤ 97)
    omega
  · have hypos := (Nat.pow_pos hp (n := 97)).trans_le (Nat.le_of_not_lt hy)
    have hbpos := (Nat.pow_pos hp (n := 98)).trans_le hb
    have hh := hd B hB (card_pos.mp hbpos) (card_pos.mp hypos)
    change B.card*Y.card < s*cut E B Y at hh
    let f (z : ℕ) := (nb E z ∩ B).card
    have hc : cut E B Y ≤ G.card*B.card + Y.card*t := calc
      _ = (∑ z ∈ G, f z) + ∑ z ∈ Y \ G, f z := (sum_sdiff hG).symm.trans (Nat.add_comm ..)
      _ ≤ (∑ _ ∈ G, B.card) + ∑ _ ∈ Y \ G, t := by
        apply Nat.add_le_add (sum_le_sum fun _ _ => card_le_card inter_subset_right)
        apply sum_le_sum; intro z hz
        exact (Nat.lt_of_not_ge (fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩))).le
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)) _
    have hg : t ≤ G.card := by
      by_contra! h
      have h₁ : (2*s*t)*B.card ≤ Y.card*B.card := Nat.mul_le_mul_right _ (hscale.trans (Nat.le_of_not_lt hy))
      have h₂ : (2*s*t)*Y.card ≤ B.card*Y.card := Nat.mul_le_mul_right _ (hscale.trans (show s^97 ≤ B.card by omega))
      have h₃ := Nat.mul_le_mul_left s hc
      have h₄ := Nat.mul_le_mul_right B.card h.le
      have h₅ := Nat.mul_le_mul_left s h₄
      nlinarith
    have hsub : B ∪ G ⊆ N := union_subset subset_union_left (fun z hz => mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩))
    have hdis : Disjoint B G := Finset.sdiff_disjoint.symm.mono_right hG
    right; exact (Nat.add_le_add_left hg _).trans ((card_union_of_disjoint hdis).symm.le.trans (card_le_card hsub))

lemma full_ball {E : ES} {A : Block} {s : ℕ} (hs : 16 ≤ s) (hn : s^99 < A.card) (hu : A.card ≤ s^100)
    (hA : verts E ⊆ A) (hd : DenseCuts E A s) {x : ℕ} (hx : x ∈ A) : A ⊆ ball E A (s^95) x (s^5) := by
  let B := ball E A (s^95) x
  have hp : 0 < s := by omega
  have hsz (i : ℕ) : A ⊆ B i ∨ s^98+i*s^95 ≤ (B i).card := by
    induction i with
    | zero => right; simpa [B,ball] using large_nb hs hn hd hx
    | succ i ih =>
      rcases ih with hi | hi
      · exact Or.inl (hi.trans (ball_mono ..))
      · rcases gain hs hn hA hd (ball_sub hA ..) (show s^98 ≤ (B i).card by omega) with hg | hg
        · exact Or.inl hg
        · right; change (B i).card + s^95 ≤ (B (i+1)).card at hg; rw [Nat.succ_mul]; omega
  rcases hsz (s^5) with h | h
  · exact h
  · have hh := (card_le_card (ball_sub hA (s^95) x (s^5))).trans hu
    change (B (s^5)).card ≤ _ at hh
    rw [← pow_add] at h
    change s^98+s^100 ≤ (B (s^5)).card at h
    exact False.elim (by have := Nat.pow_pos hp (n := 98); omega)

end EG184.Thin
