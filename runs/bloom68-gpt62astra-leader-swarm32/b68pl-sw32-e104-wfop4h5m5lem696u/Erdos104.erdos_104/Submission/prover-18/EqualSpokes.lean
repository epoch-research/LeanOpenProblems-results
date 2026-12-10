import Submission.DistancePivot

/-! Repeated-spoke dichotomy in the original multiplicative valuation, using three
ultrametric pivots, with scalar (not two-coordinate) additive tags. -/

open Finset Erdos104.DistancePivot
namespace Erdos104.EqualSpokes
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
variable {K Γ A B C ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

structure Data (v : Valuation K Γ) (ι A B C : Type*) where
  E : Finset ι
  a : ι → A
  b : ι → B
  c : ι → C
  za : A → K
  zb : B → K
  zc : C → K
  wb : B → K
  wc : C → K
  X : ι → K
  Y : ι → K
  hitB : ∀e ∈ E, (zb (b e)-X e)*(wb (b e)-Y e) = 1
  hitC : ∀e ∈ E, (zc (c e)-X e)*(wc (c e)-Y e) = 1
  diff : ∀e ∈ E, zb (b e) ≠ zc (c e)
  small : ∀e ∈ E, v (za (a e)-X e) < v (zb (b e)-X e)
  equal : ∀e ∈ E, v (zb (b e)-X e) = v (zc (c e)-X e)

variable {v : Valuation K Γ} (D : Data v ι A B C)

def Data.radius (e : ι) := v (D.zb (D.b e)-D.X e)

lemma Data.radius_ne {e} (he : e ∈ D.E) : D.radius e ≠ 0 :=
  (zero_le.trans_lt (D.small e he)).ne'

lemma Data.diffAB {e} (he : e ∈ D.E) : v (D.za (D.a e)-D.zb (D.b e)) = D.radius e := by
  have h := v.map_sub_eq_of_lt_right (D.small e he)
  rwa [sub_sub_sub_cancel_right] at h

lemma Data.diffAC {e} (he : e ∈ D.E) : v (D.za (D.a e)-D.zc (D.c e)) = D.radius e := by
  have h := v.map_sub_eq_of_lt_right ((D.small e he).trans_eq (D.equal e he))
  rw [sub_sub_sub_cancel_right, ← D.equal e he] at h; exact h

lemma Data.radius_square {e} (he : e ∈ D.E) :
    unit (v (D.zb (D.b e)-D.zc (D.c e))) = unit (v (D.wb (D.b e)-D.wc (D.c e))) +
      (2:ℕ) • unit (D.radius e) := by
  let z := D.zb (D.b e); let z' := D.zc (D.c e)
  let w := D.wb (D.b e); let w' := D.wc (D.c e)
  let X := D.X e; let Y := D.Y e
  have hb : (z-X)*(w-Y)=1 := D.hitB e he
  have hc : (z'-X)*(w'-Y)=1 := D.hitC e he
  have h0 : (w-w')*(z-X)*(z'-X) = -(z-z') := by linear_combination (z'-X)*hb - (z-X)*hc
  have h := congrArg v h0
  simp only [map_mul, v.map_neg, show v (z'-X)=D.radius e from (D.equal e he).symm,
    show v (z-X)=D.radius e from rfl] at h
  have hdz : v (z-z') ≠ 0 := (map_ne_zero v).mpr (sub_ne_zero.mpr (D.diff e he))
  have hn : v (w-w')*D.radius e*D.radius e ≠ 0 := h.trans_ne hdz
  have hw : v (w-w') ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  change unit (v (z-z')) = unit (v (w-w')) + _
  rw [← h, unit_mul (left_ne_zero_of_mul hn) (D.radius_ne he), unit_mul hw (D.radius_ne he), two_nsmul]; abel

private lemma far_from {x y p : K} (h : v (x-p) < v (x-y)) : v (y-p) = v (x-y) := by
  have H := v.map_sub_eq_of_lt_left h
  rwa [show (x-y)-(x-p) = -(y-p) by ring,v.map_neg] at H

def cost (k l : ℕ) : ℕ := ((fun m => 2 * DistancePivot.loss k m)^[3]) l

variable [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]

omit [Nonempty A] in
/-- One pivot in the common `z` ball of the edge, followed by two pivots on its
`BC` differences, give scalar tags coding the repeated radius. -/
theorem Data.tags {n l k : ℕ} (hab : TriangleGauge.cap D.E (fun e => (D.a e,D.b e)) k)
    (hbc : TriangleGauge.cap D.E (fun e => (D.b e,D.c e)) k)
    (hAB : Fintype.card A * Fintype.card B ≤ n) (hBC : Fintype.card B * Fintype.card C ≤ n)
    (hd : n ≤ l * D.E.card) :
    ∃ F ⊆ D.E, ∃ X : A → Additive Γˣ, ∃ Y : B → Additive Γˣ, ∃ Z : C → Additive Γˣ,
      n ≤ cost k l * F.card ∧ (∀e ∈ F, X (D.a e) + Y (D.b e) + Z (D.c e) = 0) ∧
      ∀ e ∈ F, ∀ f ∈ F, X (D.a e) = X (D.a f) → Y (D.b e) = Y (D.b f) → D.radius e = D.radius f := by
  obtain ⟨j,hj⟩ := lower_pivot D.E D.a D.b (fun i j => v (D.za i-D.zb j)) hab hAB hd
  let p := D.zb j
  let S := D.E.filter fun e => v (D.za (D.a e)-p) ≤ v (D.za (D.a e)-D.zb (D.b e))
  let L (e : ι) (β : Bool) : Prop := if β then D.radius e = v (D.za (D.a e)-p) else
    D.radius e = v (D.zb (D.b e)-p) ∧ D.radius e = v (D.zc (D.c e)-p)
  obtain ⟨β,M,hMS,hsize,hL⟩ := TriangleGauge.choose_color S L (by
    intro e he
    have hE := (mem_filter.mp he).1; have h := (mem_filter.mp he).2
    rcases eq_or_lt_of_le h with h|h
    · exact ⟨true,(D.diffAB hE).symm.trans h.symm⟩
    · exact ⟨false,(D.diffAB hE).symm.trans (far_from h).symm,
        (D.diffAC hE).symm.trans (far_from ((h.trans_eq (D.diffAB hE)).trans_eq (D.diffAC hE).symm)).symm⟩)
  have hME : M ⊆ D.E := hMS.trans (filter_subset _ _)
  have hs : n ≤ (2*DistancePivot.loss k l)*M.card := by
    have h := hj.trans (Nat.mul_le_mul_left _ hsize)
    simpa only [Fintype.card_bool,Nat.mul_left_comm,Nat.mul_assoc] using h
  obtain ⟨M',h'M,fb,fc,hd',hZ⟩ := difference v M D.b D.c D.zb D.zc (hbc.mono hME) hBC hs
  obtain ⟨F,hF',gb,gc,hdF,hW⟩ := difference v M' D.b D.c D.wb D.wc (hbc.mono (h'M.trans hME)) hBC hd'
  have hFM := hF'.trans h'M
  have hFE := hFM.trans hME
  have hsizeF : n ≤ cost k l * F.card := hdF
  refine ⟨F,hFE,?_⟩
  cases β
  · refine ⟨fun _ => 0, fun i => unit (v (D.zb i-p)), fun i => -unit (v (D.zc i-p)),hsizeF,?_,?_⟩
    · intro e he
      have ⟨hb,hc⟩ := hL e (hFM he)
      simp [← hb, ← hc]
    · intro e he f hf _ hh
      have ⟨hbe,_⟩ := hL e (hFM he); have ⟨hbf,_⟩ := hL f (hFM hf)
      apply unit_inj (D.radius_ne (hFE he)) (D.radius_ne (hFE hf))
      simpa only [← hbe, ← hbf] using hh
  · let ua (i : A) := unit (v (D.za i-p))
    refine ⟨fun i => -((2:ℕ) • ua i), fun i => fb i-gb i, fun i => fc i-gc i, hsizeF,?_,?_⟩
    · intro e he
      have hr : D.radius e = v (D.za (D.a e)-p) := hL e (hFM he)
      have h := D.radius_square (hFE he)
      rw [hW e he, hZ e (hF' he), hr] at h
      change -((2:ℕ) • (unit _)) + _ + _ = _
      rw [show -((2:ℕ) • (unit (v (D.za (D.a e)-p))))+(fb (D.b e)-gb (D.b e))+(fc (D.c e)-gc (D.c e)) =
        -((2:ℕ) • (unit (v (D.za (D.a e)-p))))+((fb (D.b e)+fc (D.c e))-(gb (D.b e)+gc (D.c e))) by abel,h]
      abel
    · intro e he f hf hh _
      apply unit_inj (D.radius_ne (hFE he)) (D.radius_ne (hFE hf))
      rw [show D.radius e = v (D.za (D.a e)-p) from hL e (hFM he),
        show D.radius f = v (D.za (D.a f)-p) from hL f (hFM hf)]
      exact nsmul_right_injective (by decide : (2:ℕ) ≠ 0) (neg_inj.mp hh)

/-- Unconditional repeated-spoke analogue of the three-strict median alternative.
The first density constant does not depend on the requested cutoff `h`. -/
theorem Data.main {n k l : ℕ} (hk : 0 < k) (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n)
    (hC : Fintype.card C ≤ n) (hd : n^2 ≤ l*D.E.card)
    (hab : TriangleGauge.cap D.E (fun e => (D.a e,D.b e)) k)
    (hbc : TriangleGauge.cap D.E (fun e => (D.b e,D.c e)) k)
    (hca : TriangleGauge.cap D.E (fun e => (D.c e,D.a e)) k) (h : ℕ) : ∃ F ⊆ D.E,
      (h^2 < (6*k*cost k l)^2 * F.card ∧ (TagLock.width F D.a D.b D.c)^2 ≤ (6*k*cost k l)^2 * F.card ∧
        ∃ R, ∀ e ∈ F, D.radius e = R) ∨
      (n^2 ≤ cost k l * (2*(h+1)^3)*F.card ∧ ∃ X : A → Additive Γˣ, ∃ Y : B → Additive Γˣ,
        ∃ Z : C → Additive Γˣ, Set.InjOn X (F.image D.a) ∧ Set.InjOn Y (F.image D.b) ∧
          Set.InjOn Z (F.image D.c) ∧ ∀ e ∈ F, X (D.a e) + Y (D.b e) + Z (D.c e) = 0) := by
  obtain ⟨M,hM,X,Y,Z,hsize,hadd,hread⟩ := D.tags hab hbc (by simpa only [pow_two] using Nat.mul_le_mul hA hB)
    (by simpa only [pow_two] using Nat.mul_le_mul hB hC) hd
  have hc : 0 < cost k l := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (pow_pos
    (lt_of_lt_of_le Fintype.card_pos hA) _) hsize)
  obtain ⟨F,hFM,H⟩ := TagLock.lock_or_injective M D.a D.b D.c X Y Z D.radius hk hc hA hB hC hsize
    (hab.mono hM) (hbc.mono hM) (hca.mono hM) hadd hread h
  exact ⟨F,hFM.trans hM,H.imp_right fun ⟨hs,ha,hb,hc'⟩ =>
    ⟨hs,X,Y,Z,ha,hb,hc',fun e he => hadd e (hFM he)⟩⟩

end
end Erdos104.EqualSpokes
