import Submission.Final26
import Submission.MaskInd
import Submission.MaskFits
import Submission.RootMass6

/-! The rooted hitting-time estimate and its consequence for unrooted trees. -/
namespace Erdos548.RootMass6
open Finset SimpleGraph Rank
variable {W A : Type*} [Fintype W] [DecidableEq A]

lemma rooted_bound (G : SimpleGraph W) (K : Kernel W) (T : SimpleGraph A)
    (hT : T.IsAcyclic) (S : Finset A) (r : A) (hr : r ∈ S) :
    mass G K (Fits T G S r) ≤ ((S.card : ℚ) - 1) * Fintype.card W := by
  classical
  let P (M : Finset A) (s : A) :=
    mass G K (Fits T G M s) ≤ ((M.card : ℚ) - 1) * Fintype.card W
  apply MaskInd.forest_induction T hT P _ _ _ S r hr
  · intro x
    have hz : mass G K (Fits T G {x} x) = 0 := mass_zero G K fun u v _ Y _ => fits_singleton T G x u Y
    simp [P, hz]
  · intro B x c hxb hcb hsole hB
    have hun := mass_unary G K (P := Fits T G B c) (R := Fits T G (insert x B) x)
      (fun _ _ _ hst h => h.mono hst) (fun u v huv U hU f =>
        f.addParent hxb hcb (fun {_} hy => hsole _ hy) huv (by
          intro hu
          have := hU hu
          simpa [ground] using this))
    dsimp only [P] at hB ⊢
    rw [card_insert_of_notMem hxb]
    push_cast
    linarith
  · intro M N x hxm hxn hcap hcross hm hn
    have hinter {z : A} (ha : z ∈ M) (hb : z ∈ N) : z = x := by
      have : z ∈ M ∩ N := mem_inter.mpr ⟨ha,hb⟩
      simpa [hcap] using this
    have he {a b : A} (ha : a ∈ M ∪ N) (hb : b ∈ M ∪ N) (hab : T.Adj a b) :
        a ∈ M ∧ b ∈ M ∨ a ∈ N ∧ b ∈ N := by
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact Or.inl ⟨ha,hb⟩
      · rcases hcross a ha b hb hab with rfl | rfl
        · exact Or.inr ⟨hxn,hb⟩
        · exact Or.inl ⟨ha,hxm⟩
      · rcases hcross b hb a ha hab.symm with rfl | rfl
        · exact Or.inr ⟨ha,hxn⟩
        · exact Or.inl ⟨hxm,hb⟩
      · exact Or.inr ⟨ha,hb⟩
    have hmg := mass_merge G K (P := Fits T G M x) (Q := Fits T G N x) (R := Fits T G (M ∪ N) x)
      (fun _ _ _ hst h => h.mono hst) (fun _ _ _ Y _ U hUY f g => by
        have H := f.merge g hxm hxn @hinter @he (Finset.disjoint_sdiff)
        exact H.mono (union_subset hUY sdiff_subset))
    dsimp only [P] at hm hn ⊢
    have hc := card_union_add_card_inter M N
    rw [hcap, card_singleton] at hc
    have hc' : ((M ∪ N).card : ℚ) + 1 = (M.card : ℚ) + N.card := by exact_mod_cast hc
    rw [show (((M ∪ N).card : ℚ) - 1) = M.card - 1 + ((N.card : ℚ) - 1) by linarith,
      add_mul]
    linarith

lemma erdos_of_kernel (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) (K : Kernel (Fin n)) : T.IsContained G := by
  classical
  apply Final26.complete_by_masks n k hk G H T hT
  intro M r hr _ hblock
  have hfull := mass_full G K (P := Fits T G M r) (by
    intro u v huv S hS
    rintro ⟨f,hfr,hinj,hadj,hfit⟩
    apply hblock u v huv
    refine ⟨f,hfr,hinj, fun a ha b hb => hadj ha hb, ?_⟩
    intro a ha
    by_cases h : a = r
    · simpa [h,hfr] using huv.ne
    intro heq
    have hz := hS (hfit ha h)
    simpa [ground,heq] using hz)
  have hb := rooted_bound G K T hT.isAcyclic M r hr
  have hc : ((M.card - 1 : ℕ) : ℚ) = (M.card : ℚ) - 1 := by rw [Nat.cast_sub (show 1 ≤ M.card from card_pos.mpr ⟨r,hr⟩)]; norm_num
  rw [hfull, Fintype.card_fin, ← hc] at hb
  exact_mod_cast hb
end Erdos548.RootMass6
