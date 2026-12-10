import Submission.E773.GridAverage1
import Submission.E773.GridChart1
import Submission.E773.GridVariation1

/-! # Comparing coherent Fourier atoms on one finite Gaussian lattice

The full-plane sum can be unfolded into horizontal translates of a common lattice.
The rational components are exactly invariant. Bounds on the real phase variation and on
points whose interval tests flip then suffice, even with the original root cutoffs.
-/

namespace E773.Grid1

noncomputable section

open scoped ComplexConjugate
open Finset
local instance (N : ℕ) (b z : ℤ × ℤ) : Decidable (rotGate N b z) := by
  unfold rotGate
  infer_instance

private theorem char_sub (x y : AddCircle (1:ℝ)) : char1 (x-y) = char1 x * conj (char1 y) := by
  simp only [char1, AddChar.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

private theorem and_flip {ι : Type*} (S : Finset ι) (u v u' v' : ι → Prop)
    [DecidablePred u] [DecidablePred v] [DecidablePred u'] [DecidablePred v'] :
    (S.filter (fun z => ¬ ((u z ∧ v z) ↔ (u' z ∧ v' z)))).card ≤
      (S.filter (fun z => ¬ (u z ↔ u' z))).card + (S.filter (fun z => ¬ (v z ↔ v' z))).card := by
  classical
  refine (card_le_card (t := (S.filter (fun z => ¬ (u z ↔ u' z))) ∪
    (S.filter (fun z => ¬ (v z ↔ v' z)))) ?_).trans (card_union_le ..)
  intro z hz
  obtain ⟨hS,h⟩ := mem_filter.mp hz
  by_cases he : u z ↔ u' z
  · exact mem_union_right _ (mem_filter.mpr ⟨hS, fun hv => h (and_congr he hv)⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hS, he⟩)

private theorem card_gateFlip {N W C M : ℕ} {s : ℤ} (b : ℤ × ℤ)
    (hb : gNorm b ≤ M) (hs : |s| ≤ W) :
    ((iSquare C).filter (fun z => ¬(rotGate N b z ↔ rotGate N b (z.1+s,z.2)))).card ≤
      4 * (2*C+1) * (2*(M*W)+1) := by
  classical
  have haux (a : ℤ) (ha : |a| ≤ gNorm b) : |a*s| ≤ (↑(M*W) : ℤ) := by
    simpa only [abs_mul, Nat.cast_mul] using mul_le_mul (ha.trans hb) hs (abs_nonneg s) (Int.natCast_nonneg M)
  let P := bandWindow (rotA b) (-(rotB b)) (gNorm b) N
  let Q := bandWindow (rotB b) (rotA b) (gNorm b) N
  have h1 := card_bandWindow_flip (rotA b) (-(rotB b)) (gNorm b) C N (M*W) s (haux _ (abs_rotA_le b))
  have h2 := card_bandWindow_flip (rotB b) (rotA b) (gNorm b) C N (M*W) s (haux _ (abs_rotB_le b))
  have h := and_flip (iSquare C) P Q (fun z => P (z.1+s,z.2)) (fun z => Q (z.1+s,z.2))
  have hbound := h.trans (Nat.add_le_add h1 h2)
  simp only [P, Q, rotGate, ← two_mul, ← mul_assoc, Nat.reduceMul] at hbound ⊢
  exact hbound

/-- Weighted variation when a windowed wave experiences occasional gate flips. -/
private theorem variation {ι : Type*} (S : Finset ι) (F G : ι → ℂ) (P Q : ι → Prop)
    [DecidablePred P] [DecidablePred Q] {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ z ∈ S, ‖F z‖ ≤ 1) (hG : ∀ z ∈ S, ‖G z‖ ≤ 1)
    (hu : ∀ z ∈ S, ‖F z - G z‖ ≤ δ) :
    (∑ z ∈ S, ‖(if P z then F z else 0) - (if Q z then G z else 0)‖) ≤
      S.card * δ + (S.filter fun z => ¬(Q z ↔ P z)).card := by
  calc
    _ ≤ ∑ z ∈ S, (δ + (if ¬(Q z ↔ P z) then (1:ℝ) else 0)) := by
      refine sum_le_sum fun z hz => ?_
      by_cases a : P z <;> by_cases b : Q z <;> simp [a,b,hδ,hu z hz] <;>
        linarith [hF z hz, hG z hz]
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [nsmul_eq_mul]

private theorem card_iSquare (n : ℕ) : (iSquare n).card = (2*n+1)^2 := by
  have : (Finset.Icc (-(n : ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
  simp only [iSquare, card_product, this, sq]

def slideBound (N W M : ℕ) (A : ℝ) : ℝ :=
  ((6*(N:ℝ)+1)^2) * (1000*A*W/N) + 8*(6*(N:ℝ)+1)*(2*(M:ℝ)*W+1)

private theorem norm_single_aux {N q M W : ℕ} {b : ℤ×ℤ} {A : ℝ} {p : Lift} {r : AddCircle (1:ℝ)}
    {g : ℝ} {j : ℤ} (hN : 1≤N) (hA : 0≤A) (hp : rationalOk p) (hv : smoothOk N A p.sm)
    (hd : p.den ∣ q) (hrad : p.rad = r+(g:AddCircle (1:ℝ))) (hr : (q:ℤ) • r=0)
    (hg : |g|≤A/(N:ℝ)^2) (hc : IsCoprime (gNorm b) (p.den:ℤ)) (hb : gNorm b ≤ M)
    (hs : |(q:ℤ)*j| ≤ W) (hWN : W≤N) :
    (∑ z∈iSquare (3*N), ‖model N p b (z.1+(q:ℤ)*j,z.2) - model N p b z‖) ≤ slideBound N W M A := by
  classical
  let s := (q:ℤ)*j
  have hrW : ((|(q:ℤ)*j|:ℤ):ℝ) ≤ W := by exact_mod_cast hs
  have hwδ : 1000*A*((|(q:ℤ)*j|:ℤ):ℝ)/N ≤ 1000*A*W/N := by gcongr
  have h := variation (iSquare (3*N)) (fun z => singleWave p b (z.1+s,z.2)) (singleWave p b)
    (fun z => rotGate N b (z.1+s,z.2)) (rotGate N b) (δ := 1000*A*W/N) (by positivity)
    (fun _ _ => by simp [singleWave]) (fun _ _ => by simp [singleWave])
    (fun z hz => (norm_wave_shift b z j hN hA hp hv hd hrad hr hg hz
      (hs.trans (by exact_mod_cast hWN))).trans hwδ)
  have h' := card_gateFlip (N:=N) (C:=3*N) b hb hs
  have h8 : ((iSquare (3*N)).filter (fun z => ¬(rotGate N b z ↔ rotGate N b (z.1+s,z.2)))).card ≤
      8*(2*(3*N)+1)*(2*(M*W)+1) := le_trans h' (by gcongr; decide)
  have h8r := (Nat.cast_le (α:=ℝ)).mpr h8
  rw [card_iSquare] at h
  simp only [model, hc, true_and, singleWave] at *
  refine h.trans ?_
  unfold slideBound
  push_cast at h8r ⊢
  linarith

/-- Normalized comparison, before restricting a row to a particular prime band. -/
theorem single_grid {N q M W : ℕ} {b u : ℤ×ℤ} {A : ℝ} {p : Lift} {r : AddCircle (1:ℝ)}
    {g : ℝ} (hN : 1≤N) (hA : 0≤A) (hp : rationalOk p) (hv : smoothOk N A p.sm)
    (hd : p.den ∣ q) (hrad : p.rad = r+(g:AddCircle (1:ℝ))) (hr : (q:ℤ) • r=0)
    (hg : |g|≤A/(N:ℝ)^2) (hc : IsCoprime (gNorm b) (p.den:ℤ)) (hb : gNorm b ≤ M)
    (hu : IsCoprime u.1 u.2) (hun : 32 ≤ gNorm u) (hq : IsCoprime (q:ℤ) (gNorm u))
    (hW : q*(gNorm u).toNat ≤ W) (hWN : W ≤ N) :
    ‖(∑ z∈iSquare (2*N), model N p b z) - (gNorm u:ℂ) *
      (∑ w∈iSquare N, model N p b (gMult u w))‖ ≤ (gNorm u:ℝ)*slideBound N W M A := by
  apply norm_sum_sub_dn_mul_sum_gm_le_of_width _ hu hun hq hW hWN
      (fun _ => mem_iSquare_of_model_ne_zero)
  intro j
  apply norm_single_aux hN hA hp hv hd hrad hr hg hc hb _ hWN
  have hj : j.val ≤ (gNorm u).toNat := j.isLt.le
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_left q hj).trans hW

private theorem model_mul_conj (N : ℕ) (p p' : Lift) (b c z : ℤ×ℤ)
    (hc : IsCoprime (gNorm b) (p.den:ℤ)) (hc' : IsCoprime (gNorm c) (p'.den:ℤ)) :
    model N p b z * conj (model N p' c z) =
    if rotGate N b z ∧ rotGate N c z then pairWave p p' b c z else 0 := by
  by_cases h : rotGate N b z <;> by_cases h' : rotGate N c z <;>
    simp [model,pairWave,char_sub,h,h',hc,hc']

private theorem norm_pair_aux {N q M W : ℕ} {b c : ℤ×ℤ} {A : ℝ} {p p' : Lift} {r : AddCircle (1:ℝ)}
    {g : ℝ} {j : ℤ} (hN : 1≤N) (hA : 0≤A) (hp : rationalOk p) (hp' : rationalOk p')
    (hv : smoothOk N A p.sm) (hv' : smoothOk N A p'.sm) (hd : p.den ∣ q) (hd' : p'.den ∣ q)
    (hrad : p.rad-p'.rad = r+(g:AddCircle (1:ℝ))) (hr : (q:ℤ) • r=0) (hg : |g|≤A/(N:ℝ)^2)
    (hc : IsCoprime (gNorm b) (p.den:ℤ)) (hc' : IsCoprime (gNorm c) (p'.den:ℤ))
    (hb : gNorm b ≤ M) (hb' : gNorm c ≤ M) (hs : |(q:ℤ)*j| ≤ W) (hWN : W≤N) :
    let F := fun z => model N p b z * conj (model N p' c z)
    (∑ z∈iSquare (3*N), ‖F (z.1+(q:ℤ)*j,z.2) - F z‖) ≤ slideBound N W M A := by
  classical
  dsimp only
  let s := (q:ℤ)*j
  have hrW : ((|(q:ℤ)*j|:ℤ):ℝ) ≤ W := by exact_mod_cast hs
  have hwδ : 1000*A*((|(q:ℤ)*j|:ℤ):ℝ)/N ≤ 1000*A*W/N := by gcongr
  let P := rotGate N b
  let Q := rotGate N c
  have h := variation (iSquare (3*N)) (fun z => pairWave p p' b c (z.1+s,z.2)) (pairWave p p' b c)
    (fun z => P (z.1+s,z.2) ∧ Q (z.1+s,z.2)) (fun z => P z ∧ Q z) (δ := 1000*A*W/N) (by positivity)
    (fun _ _ => by simp [pairWave]) (fun _ _ => by simp [pairWave])
    (fun z hz => (norm_pairWave_shift b c z j hN hA hp hp' hv hv' hd hd' hrad hr hg hz
      (hs.trans (by exact_mod_cast hWN))).trans hwδ)
  have h1 := card_gateFlip (N:=N) (C:=3*N) b hb hs
  have h2 := card_gateFlip (N:=N) (C:=3*N) c hb' hs
  have hcard := (and_flip (iSquare (3*N)) P Q (fun z => P (z.1+s,z.2)) (fun z => Q (z.1+s,z.2))).trans
    (Nat.add_le_add h1 h2)
  have h8r := (Nat.cast_le (α:=ℝ)).mpr hcard
  rw [card_iSquare] at h
  simp_rw [fun z => model_mul_conj N p p' b c z hc hc']
  refine h.trans ?_
  unfold slideBound
  push_cast at h8r ⊢
  linarith

/-- Joint coherent comparison of a pair of model atoms and the actual two physical pair atoms,
with unnormalized integer sums and no disk/integral approximation. -/
theorem pair_grid {N q M W : ℕ} {b c : ℤ×ℤ} {A : ℝ} {p p' : Lift} {r : AddCircle (1:ℝ)}
    {g : ℝ} (hN : 1≤N) (hA : 0≤A) (hp : rationalOk p) (hp' : rationalOk p')
    (hv : smoothOk N A p.sm) (hv' : smoothOk N A p'.sm) (hd : p.den ∣ q) (hd' : p'.den ∣ q)
    (hrad : p.rad-p'.rad = r+(g:AddCircle (1:ℝ))) (hr : (q:ℤ) • r=0) (hg : |g|≤A/(N:ℝ)^2)
    (hbp : IsCoprime (gNorm b) (p.den:ℤ)) (hcp : IsCoprime (gNorm c) (p'.den:ℤ))
    (hbpos : 0<gNorm b) (hcpos : 0<gNorm c) (hb : gNorm b ≤ M) (hc : gNorm c ≤ M)
    (hprim : IsCoprime (gMult (gBar b) (gBar c)).1 (gMult (gBar b) (gBar c)).2)
    (hlow : 32 ≤ gNorm b * gNorm c) (hq : IsCoprime (q:ℤ) (gNorm b * gNorm c))
    (hW : q*(gNorm b * gNorm c).toNat ≤ W) (hWN : W ≤ N) :
    ‖(∑ z∈iSquare (2*N), model N p b z * conj (model N p' c z)) - (gNorm b * gNorm c:ℂ) *
       (∑ w∈iSquare N, physical N p (gMult (gMult b (gBar c)) w) *
         conj (physical N p' (gMult (gMult c (gBar b)) w)))‖ ≤
       (gNorm b * gNorm c:ℝ)*slideBound N W M A := by
  let u := gMult (gBar b) (gBar c)
  let F := fun z => model N p b z * conj (model N p' c z)
  have hun : dn u = gNorm b * gNorm c := by change gNorm (gMult (gBar b) (gBar c)) = _; simp
  have h := norm_sum_sub_dn_mul_sum_gm_le_of_width F hprim (hun ▸ hlow) (hun ▸ hq) (hun ▸ hW) hWN
    (fun z h => mem_iSquare_of_model_ne_zero (left_ne_zero_of_mul h)) (E:=slideBound N W M A) (by
      intro j
      apply norm_pair_aux hN hA hp hp' hv hv' hd hd' hrad hr hg hbp hcp hb hc _ hWN
      have hj : j.val ≤ (gNorm b * gNorm c).toNat := hun ▸ j.isLt.le
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (Nat.mul_le_mul_left q hj).trans hW)
  have he (w : ℤ×ℤ) : F (gm u w) = _ :=
    congrArg₂ (fun (x y:ℂ) => x*conj y) (model_pair_left N p b c w hbpos hbp hp)
        (model_pair_right N p' b c w hcpos hcp hp')
  change ‖(∑ z ∈ iSquare (2*N), F z) - (dn u:ℂ)*(∑ w∈iSquare N, F (gm u w))‖ ≤ (dn u:ℝ)*_ at h
  simp only [he,hun,Int.cast_mul] at h
  exact h

/-- Coherent one-index model mean versus the mean of the physical pair atom. The intermediate
chart, including its normalization, is the same in the two comparisons. -/
theorem single_physical {N q M W : ℕ} {b : ℤ×ℤ} {A : ℝ} {p : Lift} {r : AddCircle (1:ℝ)}
    {g : ℝ} (hN : 1≤N) (hA : 0≤A) (hp : rationalOk p) (hv : smoothOk N A p.sm)
    (hd : p.den ∣ q) (hrad : p.rad = r+(g:AddCircle (1:ℝ))) (hr : (q:ℤ) • r=0)
    (hg : |g|≤A/(N:ℝ)^2) (hc : IsCoprime (gNorm b) (p.den:ℤ)) (hb : gNorm b ≤ M)
    (hu : IsCoprime b.1 b.2) (hun : 32 ≤ gNorm b) (hq : IsCoprime (q:ℤ) (gNorm b))
    (hW : q*(gNorm b).toNat ≤ W) (hWN : W ≤ N) :
    ‖(∑ z∈iSquare (2*N), model N p b z) - (∑ z∈iSquare (2*N), physical N p z)‖ ≤
       2*(gNorm b:ℝ)*slideBound N W M A := by
  have hbpos : 0<gNorm b := by omega
  have hu' : IsCoprime (gBar b).1 (gBar b).2 := hu.neg_right
  have h1 := single_grid (u:=gBar b) hN hA hp hv hd hrad hr hg hc hb hu'
    (by simpa using hun) (by simpa using hq) (by simpa using hW) hWN
  have h2 := single_grid (b:=(1,0)) (u:=b) hN hA hp hv hd hrad hr hg (by simpa [gNorm] using (isCoprime_one_left (x:=(p.den:ℤ))))
    (by simp [gNorm]; omega : gNorm (1,0) ≤ M) hu hun hq hW hWN
  simp only [gNorm_gBar, fun w => model_single N p b w hbpos hc hp] at h1
  simp only [model_id] at h2
  rw [← norm_neg, neg_sub] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add h1 h2).trans_eq (by ring))

end
end E773.Grid1
