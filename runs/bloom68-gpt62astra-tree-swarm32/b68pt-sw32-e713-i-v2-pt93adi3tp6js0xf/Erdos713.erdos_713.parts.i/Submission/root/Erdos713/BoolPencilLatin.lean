import Submission.Erdos713.BoolMakeLatin
import Submission.Erdos713.BoolPadding

/-! A good three-pencil seed gives a square with few missing entries. -/
namespace Erdos713.BoolNet
open scoped Classical
variable {X : Type*} [Fintype X] {Q : SimpleGraph X}

theorem Seed.square (s : Seed Q) (q : ℝ) (hq : 10^35 ≤ q) (hF : ¬HasStrongFailure Q)
    (hs : ∀ u, u=s.v ∨ u=s.h ∨ u=s.d →
      (1-1/10^31)*q ≤ ((pencil Q u s.inf).card : ℝ) ∧
      ((pencil Q u s.inf).card : ℝ) ≤ (1+1/10^31)*q)
    (hg : ((gaps Q s).card : ℝ) ≤ q^2 / 10^31) :
    ∃ m : ℕ, 0 < m ∧ (1-1/100)*q ≤ m ∧ (m:ℝ) ≤ (1+1/100)*q ∧
      ∃ L : PartialLatin (Fin m), L.holes ≤ (1:ℝ)/10^26 := by
  classical
  have hw (u : X) (hu : u=s.v ∨ u=s.h ∨ u=s.d) :
      (Fintype.card ↥(pencil Q u s.inf) : ℝ) ∈ Set.Icc ((1-1/10^30)*q) ((1+1/10^30)*q) := by
    rw [Fintype.card_coe]; obtain ⟨a,b⟩ := hs u hu
    constructor <;> linarith
  have hR := hw s.v (Or.inl rfl)
  have hC := hw s.h (Or.inr (Or.inl rfl))
  have hT := hw s.d (Or.inr (Or.inr rfl))
  have hne {u : X} (hu : u=s.v ∨ u=s.h ∨ u=s.d) : Nonempty ↥(pencil Q u s.inf) := by
    apply Fintype.card_pos_iff.mp
    have h := (hw u hu).1
    exact_mod_cast (show (0:ℝ) < Fintype.card ↥(pencil Q u s.inf) by linarith)
  letI : Nonempty s.Rows := hne (Or.inl rfl)
  letI : Nonempty s.Cols := hne (Or.inr (Or.inl rfl))
  letI : Nonempty s.Symbols := hne (Or.inr (Or.inr rfl))
  apply (s.asRect hF).pad q hq hR hC hT
  let P := (pencil Q s.v s.inf).product (pencil Q s.h s.inf)
  have hic : (Finset.univ.filter fun p : s.Rows × s.Cols => ¬(s.asRect hF).filled p.1 p.2).card ≤
      (P.filter fun p => ¬s.Present p).card := by
    apply Finset.card_le_card_of_injOn (fun p : s.Rows × s.Cols => ((p.1:X),(p.2:X)))
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.2,p.2.2⟩,(Finset.mem_filter.mp hp).2⟩
    · intro a ha b hb h; exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have bound := hic.trans s.absent_card
  have bndr := (hs s.v (Or.inl rfl)).2
  have bndc := (hs s.h (Or.inr (Or.inl rfl))).2
  have bndt := (hs s.d (Or.inr (Or.inr rfl))).2
  have H := (Nat.cast_le (α := ℝ)).mpr bound
  push_cast at H
  nlinarith [show 10^35 * q ≤ q^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q by linarith)]]

end Erdos713.BoolNet
