import Submission.Erdos571.DualSmallClean
import Submission.Erdos571.DualSmallLoads

/-! # Small-moment branch: a dense cut with bounded loads

The threshold for testing fibres and the larger threshold used in `Cut`
are independent of the host. We test every short interval and every marked
slot in both intervals of length `s+2`, then pigeonhole the two poles.
No vertex/mark slotting or selection of central witnesses is needed here. -/
namespace E571Work.Dual
open Finset
noncomputable section
open scoped Classical

namespace Small
variable {V M : Type} [Fintype V] [Nonempty V] (H : Host V M)

/-- Pigeonhole over ordered poles. Positivity of the lower bound ensures
that the selected fibre actually witnesses the required initial side. -/
lemma select_cut {s T : ℕ} {d C : ℝ} (hd : 0 < d) (hC : 0 < C) (S : Finset (Window V s))
    (hS : ∀ p ∈ S, p ∈ clean H (s+3) ∧ Tested H s T p)
    (hmass : nV V * d^(s+3) ≤ C*S.card) :
    ∃ P Q : V, ∃ X : Finset (Window V s), Cut H P Q (Fixed.load s T) X ∧ d^(s+3)/(C*nV V) ≤ X.card := by
  let n := nV V
  have hn : 0 < n := by dsimp [n,nV]; exact_mod_cast Fintype.card_pos
  let f (p : Window V s) := (p 0,p (Fin.last (s+3)))
  let w := d^(s+3)/(C*n)
  have hpos : 0 < w := div_pos (pow_pos hd _) (mul_pos hC hn)
  have htot : (univ : Finset (V × V)).card • w ≤ (S.card : ℝ) := by
    rw [nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul]
    change n*n*(d^(s+3)/(C*n)) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hC hn)]
    calc _ = n*(n*d^(s+3)) := by ring
         _ ≤ n*(C*S.card) := mul_le_mul_of_nonneg_left hmass hn.le
         _ = _ := by ring
  obtain ⟨⟨P,Q⟩,_,hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (f := f) (s := S)
    (t := univ) (fun _ _ ↦ mem_univ _) univ_nonempty htot
  let X := S.filter (fun p ↦ f p = (P,Q))
  change w ≤ (X.card : ℝ) at hb
  have hX : Fixed H s T P Q X :=
    ⟨fun _ hp ↦ congrArg Prod.fst (mem_filter.mp hp).2, fun _ hp ↦ congrArg Prod.snd (mem_filter.mp hp).2,
     fun p hp ↦ ((mem_clean H).mp (hS p (mem_filter.mp hp).1).1).1, fun p hp ↦ (hS p (mem_filter.mp hp).1).2⟩
  have hne : 0 < X.card := by exact_mod_cast hpos.trans_le hb
  obtain ⟨p,hp⟩ := card_pos.mp hne
  have hside := ((mem_clean H).mp (hS p (mem_filter.mp hp).1).1).2
  exact ⟨P,Q,X,hX.toCut (hX.start p hp ▸ hside),hb⟩

end Small

/-- First half of §3 of the direct-pole transfer. The central length is
`s+1`. Only the marked second moments at `j = s+1` are required. -/
theorem small_cut (s b B : ℕ) (K R : ℝ) (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∃ (L : ℕ) (C dmin : ℝ), 0 < C ∧ 0 < dmin ∧
    ∀ {V M : Type} [Fintype V] [Nonempty V] [Fintype M] (H : Host V M) {d : ℝ},
      Bounded H b B → Regular H d K → dmin ≤ d →
      (∀ j ≤ s+1, (∑ x, ∑ y, μ H j x y ^ 2) ≤ nV V * (R*K*d)^j) →
      (∀ i : Fin (s+2), (∑ x, ∑ y, ∑ c, μmark H (s+2) i x y c ^ 2) ≤
        (b:ℝ)*B*K*d*nV V*(R*K*d)^(s+1)) →
      ∃ P Q : V, ∃ X : Finset (Window V s), Cut H P Q L X ∧ d^(s+3)/(C*nV V) ≤ X.card := by
  let m := s+3
  let A₀ : ℝ := (K+1)*2^m
  let E : ℝ := (((s+4)*(s+2) : ℕ) : ℝ)*(1+(b:ℝ)*B)*(R*K)^m
  have hK₀ : 0 < K := by linarith
  have hR₀ : 0 < R := by linarith
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨T,hT⟩ := exists_nat_ge (2*A₀*E)
  let dmin := 2*(Small.budget m b B : ℝ)+1
  have hmin : 0 < dmin := by dsimp [dmin]; positivity
  refine ⟨Small.Fixed.load s T,2*A₀,dmin,by positivity,hmin,?_⟩
  intro V M _ _ _ H d hb hr hdm hw hm
  have hd := hmin.trans_le hdm
  let A := R*K*d
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : K*d ≤ A := by dsimp [A]; rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hR
  let N := nV V
  let Z := (b:ℝ)*B*N
  let S := Small.clean H m
  let F := Small.exceptions H s T
  have h₁ : N*d^m ≤ A₀*S.card := by
    have hc := Small.clean_lower H (m := m) hb hr (by dsimp [dmin] at hdm; linarith)
    have hsc := Small.side_count H hd hr
    calc _ ≤ ((K+1)*(Small.trueSide H).card)*d^m := mul_le_mul_of_nonneg_right hsc (pow_nonneg hd.le _)
         _ = A₀*((Small.trueSide H).card * (d/2)^m) := by dsimp only [A₀]; rw [div_pow]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hc hA₀.le
  have hmark (i : Fin (s+2)) : (∑ x, ∑ y, ∑ c, μmark H (s+2) i x y c ^ 2) ≤ Z*A^(s+2) := by
    apply (hm i).trans
    calc _ = Z*A^(s+1)*(K*d) := by dsimp [Z,N,A]; ring
         _ ≤ Z*A^(s+1)*A := mul_le_mul_of_nonneg_left hD (by dsimp [Z,N,nV]; positivity)
         _ = Z*A^(s+2) := by rw [pow_succ A (s+1),mul_assoc]
  have h₂ : (T : ℝ)*F.card ≤ E*(N*d^m) := calc
    _ ≤ (((s+4)*(s+2) : ℕ) : ℝ)*((N+Z)*A^m) := Small.exceptions_le H s T hA.le
      (fun x ↦ (hr x).2.trans hD) hw hmark
    _ = _ := by dsimp only [A,E,Z]; rw [mul_pow]; ring
  have h₃ : (2*A₀)*F.card ≤ N*d^m := by
    apply (mul_le_mul_iff_right₀ hE).mp
    calc _ = (2*A₀*E)*F.card := by ring
         _ ≤ (T:ℝ)*F.card := mul_le_mul_of_nonneg_right hT (by positivity)
         _ ≤ _ := h₂
  let Y := S \ F
  have hsub : S.card ≤ Y.card + F.card := by
    have h := card_sdiff_add_card_inter S F; exact h.ge.trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)
  have hsub' : (S.card : ℝ) ≤ Y.card + F.card := by exact_mod_cast hsub
  have hmass : N*d^m ≤ (2*A₀)*Y.card := by
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left hsub' hA₀.le]
  apply Small.select_cut H hd (by positivity) Y _ hmass
  intro p hp; obtain ⟨hs,hf⟩ := mem_sdiff.mp hp
  exact ⟨hs,Small.tested_of_not_exception H (((Small.mem_clean H).mp hs).1.1) hf⟩

end
end E571Work.Dual
