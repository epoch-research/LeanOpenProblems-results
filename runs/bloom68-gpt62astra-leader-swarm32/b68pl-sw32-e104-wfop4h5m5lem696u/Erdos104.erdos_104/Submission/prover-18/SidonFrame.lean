import Submission.SidonModal

/-! # Geometric size deficit on marked rectangle-free Latin splits
The `a,b,c` fractions may be strictly less than their full record-class bounds, e.g.
when many labels of a class are absent from the true child. -/
noncomputable section
open scoped Classical
namespace Erdos104.ParabolicCells
open Finset
variable {W U V P : Type*}

def ExistEdge (S : Finset P) (y : P→U) (z : P→V) (i : U) (j : V) := ∃ p∈S, y p=i ∧ z p=j

def UniquePair (S : Finset P) (x : P→U) (y : P→V) :=
  ∀ p∈S, ∀ q∈S, x p=x q → y p=y q → p=q

structure Frame (W U V P : Type*) where
  A : Law W
  B : Law U
  C : Law V
  S : Finset P
  x : P→W
  y : P→U
  z : P→V
  ax : ∀ p∈S, x p∈A.S
  by_ : ∀ p∈S, y p∈B.S
  cz : ∀ p∈S, z p∈C.S
  xy : UniquePair S x y
  xz : UniquePair S x z
  yz : UniquePair S y z
  sidon : NoBox (ExistEdge S y z)
  a : P→ℝ
  b : P→ℝ
  c : P→ℝ
  ba : ∀ p∈S, 0≤a p ∧ a p≤A.w (x p)
  bb : ∀ p∈S, 0≤b p ∧ b p≤B.w (y p)
  bc : ∀ p∈S, 0≤c p ∧ c p≤C.w (z p)

private theorem sum_under {D : Finset P} {T : Finset U} {f : P→U} {v : U→ℝ} {w : P→ℝ}
    (hm : ∀ p∈D, f p∈T) (hi : Set.InjOn f D) (hw : ∀ p∈D, w p≤v (f p)) (hv : ∀ t∈T, 0≤v t) :
    ∑ p∈D,w p ≤ ∑ t∈T,v t := calc
  _ ≤ ∑ p∈D,v (f p) := sum_le_sum hw
  _ = ∑ t∈D.image f,v t := (sum_image hi).symm
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) (fun t ht _ ↦ hv t ht)

private theorem pair_under {S : Finset P} {T : Finset (U×V)} {f : P→U} {g : P→V} {A : U→ℝ} {B : V→ℝ} {a b : P→ℝ}
    (hm : ∀ p∈S,(f p,g p)∈T) (hi : UniquePair S f g)
    (ha : ∀ p∈S, 0≤a p ∧ a p≤A (f p)) (hb : ∀ p∈S, 0≤b p ∧ b p≤B (g p))
    (hn : ∀ t∈T, 0≤A t.1 * B t.2) :
    ∑ p∈S, a p*b p ≤ ∑ t∈T,A t.1 * B t.2 :=
  sum_under (f := fun p ↦ (f p,g p)) hm (fun p hp q hq e ↦ hi p hp q hq (congrArg Prod.fst e) (congrArg Prod.snd e))
    (fun p hp ↦ mul_le_mul (ha p hp).2 (hb p hp).2 (hb p hp).1 ((ha p hp).1.trans (ha p hp).2)) hn

private theorem pair_budget (B : Law U) (C : Law V) {S D : Finset P} {T : Finset U}
    {f : P→U} {g : P→V} {a b : P→ℝ} (hd : D⊆S) (hT : T⊆B.S)
    (h1 : ∀ p∈D,f p∈T) (h2 : ∀ p∈S,g p∈C.S) (hi : UniquePair S f g)
    (ha : ∀ p∈S, 0≤a p ∧ a p≤B.w (f p)) (hb : ∀ p∈S, 0≤b p ∧ b p≤C.w (g p)) :
    ∑ p∈D, a p*b p ≤ ∑ i∈T,B.w i := calc
  _ ≤ ∑ t∈T×ˢC.S, B.w t.1*C.w t.2 :=
    pair_under (fun p hp ↦ mem_product.mpr ⟨h1 p hp,h2 p (hd hp)⟩)
      (fun p hp q hq ↦ hi p (hd hp) q (hd hq)) (fun p hp ↦ ha p (hd hp)) (fun p hp ↦ hb p (hd hp))
      (fun t ht ↦ mul_nonneg (B.nn _ (hT (mem_product.mp ht).1)) (C.nn _ (mem_product.mp ht).2))
  _ = _ := by simp only [sum_product,←mul_sum,C.total,mul_one]

namespace Frame
variable (D : Frame W U V P)
abbrev g (p : P) := geom (D.a p) (D.b p) (D.c p)

lemma ab_le {S : Finset P} (hs : S⊆D.S) : ∑ p∈S,D.a p*D.b p ≤ 1 :=
  D.A.total ▸ pair_budget D.A D.B hs (Subset.rfl) (fun p hp ↦ D.ax p (hs hp)) D.by_ D.xy D.ba D.bb
lemma ac_le {S : Finset P} (hs : S⊆D.S) : ∑ p∈S,D.a p*D.c p ≤ 1 :=
  D.A.total ▸ pair_budget D.A D.C hs (Subset.rfl) (fun p hp ↦ D.ax p (hs hp)) D.cz D.xz D.ba D.bc

lemma bc_graph : ∑ p∈D.S,D.b p*D.c p ≤ D.B.edges D.C (ExistEdge D.S D.y D.z) := by
  let R := ExistEdge D.S D.y D.z
  let T := (D.B.S ×ˢ D.C.S).filter fun t ↦ R t.1 t.2
  have ht : ∀ p∈D.S,(D.y p,D.z p)∈T := fun p hp ↦
    mem_filter.mpr ⟨mem_product.mpr ⟨D.by_ p hp,D.cz p hp⟩,p,hp,rfl,rfl⟩
  calc
    _ ≤ ∑ t∈T, D.B.w t.1 * D.C.w t.2 := pair_under ht D.yz D.bb D.bc
      (fun t h ↦ mul_nonneg (D.B.nn _ (mem_product.mp (mem_filter.mp h).1).1) (D.C.nn _ (mem_product.mp (mem_filter.mp h).1).2))
    _ = _ := by
      unfold Law.edges; simp only [T,sum_filter,sum_product,mul_sum]; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; simp only [mul_ite,mul_zero]; rfl

lemma scaled {S : Finset P} (hs : S⊆D.S) {t : ℝ} (ht : 0<t) :
    3*(∑ p∈S,D.g p) ≤ 2*t + (∑ p∈S,D.b p*D.c p)/t^2 := by
  have h := sum_le_sum (s := S) (fun p hp ↦ geom_scaled (D.ba p (hs hp)).1 (D.bb p (hs hp)).1 (D.bc p (hs hp)).1 ht)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_div] at h
  linarith [mul_le_mul_of_nonneg_left (D.ab_le hs) ht.le,mul_le_mul_of_nonneg_left (D.ac_le hs) ht.le]

/-- If the entire parent `y` record mass is on one row up to `t³`, a gap on every
actual child already gives a strict one-step geometric deficit. -/
lemma row_bound {i} (hi : i∈D.B.S) {η t : ℝ} (ht : 0<t) (hη : η≤1)
    (hm : 1-t^3≤D.B.w i) (hmiss : ∀ p∈D.S, D.a p≤1-η ∨ D.b p≤1-η ∨ D.c p≤1-η) :
    ∑ p∈D.S, D.g p ≤ 1-η/6+t := by
  let S := D.S.filter fun p ↦ D.y p=i
  let T := D.S.filter fun p ↦ ¬D.y p=i
  have hs : S⊆D.S := filter_subset ..
  have ht' : T⊆D.S := filter_subset ..
  have ho : ∑ p∈T,D.b p*D.c p ≤ t^3 := calc
    _ ≤ ∑ u∈D.B.S.erase i, D.B.w u :=
      pair_budget D.B D.C ht' (erase_subset ..) (fun p hp ↦ mem_erase.mpr ⟨(mem_filter.mp hp).2,D.by_ _ (ht' hp)⟩) D.cz D.yz D.bb D.bc
    _ ≤ _ := by linarith [sum_erase_add D.B.S D.B.w hi,D.B.total]
  have hout := D.scaled ht' ht
  have h' : (∑ p∈T,D.b p*D.c p)/t^2 ≤ t := by rw [div_le_iff₀ (sq_pos_of_pos ht),show t*t^2=t^3 by ring]; exact ho
  have hA : (∑ p∈S,D.a p) ≤ 1 := D.A.total ▸ sum_under (fun p hp ↦ D.ax p (hs hp))
    (fun p hp q hq he ↦ D.xy p (hs hp) q (hs hq) he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
    (fun p hp ↦ (D.ba p (hs hp)).2) D.A.nn
  have hC : (∑ p∈S,D.c p) ≤ 1 := D.C.total ▸ sum_under (fun p hp ↦ D.cz p (hs hp))
    (fun p hp q hq he ↦ D.yz p (hs hp) q (hs hq) ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he)
    (fun p hp ↦ (D.bc p (hs hp)).2) D.C.nn
  have hrow (p) (hp : p∈S) := geom_row (D.ba p (hs hp)).1 (D.bb p (hs hp)).1 (D.bc p (hs hp)).1
    ((D.ba p (hs hp)).2.trans (D.A.le_one (D.ax p (hs hp)))) ((D.bb p (hs hp)).2.trans (D.B.le_one (D.by_ p (hs hp))))
    ((D.bc p (hs hp)).2.trans (D.C.le_one (D.cz p (hs hp)))) (hmiss p (hs hp))
  have hin := sum_le_sum (s := S) hrow
  rw [← sum_mul,← sum_div,sum_add_distrib] at hin
  have hsum : (∑ p∈S,D.g p) + ∑ p∈T,D.g p = ∑ p∈D.S,D.g p := sum_filter_add_sum_filter_not ..
  have hg : 0 ≤ 1-η/6 := by linarith
  change (∑ p∈S,D.g p) ≤ _ at hin
  linarith [mul_le_mul_of_nonneg_right (show ((∑ p∈S,D.a p)+(∑ p∈S,D.c p))/2≤1 by linarith) hg]

def flip : Frame W V U P where
  A := D.A; B := D.C; C := D.B; S := D.S; x := D.x; y := D.z; z := D.y
  ax := D.ax; by_ := D.cz; cz := D.by_; xy := D.xz; xz := D.xy
  yz := fun p hp q hq h k ↦ D.yz p hp q hq k h
  sidon := by
    intro j l i k h1 h2 h3 h4
    have swap {a b} (h : ExistEdge D.S D.z D.y a b) : ExistEdge D.S D.y D.z b a := by obtain ⟨p,hp,h,z⟩ := h; exact ⟨p,hp,z,h⟩
    exact (D.sidon i k j l (swap h1) (swap h3) (swap h2) (swap h4)).symm
  a := D.a; b := D.c; c := D.b; ba := D.ba; bb := D.bc; bc := D.bb

/-- A uniform gap over all graphs and weights, on balanced nodes. -/
theorem deficit {η : ℝ} (he : 0<η) (he' : η≤1)
    (hmiss : ∀ p∈D.S,D.a p≤1-η ∨ D.b p≤1-η ∨ D.c p≤1-η) :
    ∑ p∈D.S, D.g p ≤ 1-((η/24)^3)^2/12 := by
  let t := η/24
  let τ := t^3
  have ht : 0<t := by dsimp [t]; positivity
  have ht' : t≤1 := by dsimp [t]; linarith
  have hτ : 0<τ := pow_pos ht _
  have hτt : τ≤t := by dsimp [τ]; calc
    _ = t^2*t := pow_succ ..
    _ ≤ 1*t := mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht') ht.le
    _ = _ := one_mul _
  change _ ≤ 1-τ^2/12
  by_contra! h
  have hb := D.scaled (S := D.S) Subset.rfl (show 0<(1:ℝ) by norm_num)
  norm_num at hb
  have hg : 1-τ^2/3 ≤ D.B.edges D.C (ExistEdge D.S D.y D.z) := by linarith [D.bc_graph,sq_nonneg τ]
  have hτ2 : τ^2≤t := calc
    _ = τ*τ := sq _
    _ ≤ 1*τ := mul_le_mul_of_nonneg_right (hτt.trans ht') hτ.le
    _ ≤ t := by simpa using hτt
  suffices HH : (∑ p∈D.S,D.g p) ≤ 1-η/6+t by
    have : t=η/24 := rfl
    linarith
  rcases D.B.dominant D.C _ D.sidon hτ (hτt.trans ht') hg with ⟨i,hi,hm⟩|⟨i,hi,hm⟩
  · exact D.row_bound hi ht he' hm hmiss
  · have hx := D.flip.row_bound (i := i) hi ht he' hm (fun p hp ↦ by simpa [flip,or_left_comm,or_comm,or_assoc] using hmiss p hp)
    simpa only [flip,g,geom,mul_right_comm (D.a _) ] using hx
end Frame
end Erdos104.ParabolicCells
