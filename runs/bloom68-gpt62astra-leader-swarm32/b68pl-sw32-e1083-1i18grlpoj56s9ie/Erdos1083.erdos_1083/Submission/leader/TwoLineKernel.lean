import Submission.GridPalette

/-! # The two-line squared distance function

For a nonspecial angle, `K x t = x² + t² - 2κxt` has at least order `m^(4/3)`
values on a Cartesian product of two samples of size `m`. -/
namespace Erdos1083.TwoLines
open Polynomial Finset GridPalette
open scoped Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable

def K (k x t : ℝ) := x^2+t^2-2*k*x*t

private lemma quad_test {α : Type*} (S : Finset α) (w : α → ℝ) (hw : (S : Set α).InjOn w) (a b c : ℝ)
    (h : ¬(a=0 ∧ b=0 ∧ c=0)) (he : ∀ s∈S, a*(w s)^2+b*w s+c=0) : S.card≤2 := by
  let p : ℝ[X] := C a * X^2 + C b * X + C c
  have hne : p ≠ 0 := by
    intro eq
    have e (t : ℝ) : a*t^2+b*t+c=0 := by simpa [p] using congrArg (eval t) eq
    apply h
    have h0 := e 0; have h1 := e 1; have hn := e (-1)
    norm_num at h0 h1 hn
    exact ⟨by linarith, by linarith, h0⟩
  have hmem : (S.image w).val ⊆ p.roots := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show z∈S.image w from hz)
    apply (mem_roots hne).mpr
    simpa [IsRoot,p] using he x hx
  calc S.card = (S.image w).card := (card_image_of_injOn hw).symm
       _ ≤ p.natDegree := card_le_degree_of_subset_roots hmem
       _ ≤ 2 := natDegree_quadratic_le

private lemma cross_test (S : Finset (ℝ×ℝ)) {k t t' u u' : ℝ} (hk:k≠0) (h1:k^2≠1)
    (ht:t^2≠t'^2) (hd:t ≠ u ∨ t' ≠ u')
    (et : ∀ p∈S,K k p.1 t=K k p.2 t') (eu : ∀ p∈S,K k p.1 u=K k p.2 u') : S.card ≤ 2 := by
  let A := 2*k*(t-u)
  let B := -2*k*(t'-u')
  let L := t^2-u^2-t'^2+u'^2 - A*k*t-B*k*t'
  let C := (k^2-1)*(t^2-t'^2)
  have hC : C ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr ht)
  let x (p : ℝ×ℝ) := p.1-k*t
  let y (p : ℝ×ℝ) := p.2-k*t'
  let U p := x p + y p
  let V p := x p - y p
  have hpoly p (hp:p∈S) : U p*V p=C := by
    have e:=et p hp
    dsimp [U,V,x,y,C,K] at *
    linear_combination e
  have hline p (hp:p∈S) : (A+B)*U p + (A-B)*V p=2*L := by
    have e:=et p hp; have e':=eu p hp
    dsimp [U,V,x,y,L,A,B,K] at *
    linear_combination 2*e' - 2*e
  have I : (S:Set (ℝ×ℝ)).InjOn U := by
    intro p hp q hq hE
    have hn : U q≠0 := fun hn => hC <| by rw [←hpoly q hq,hn,zero_mul]
    have hv : V p=V q := mul_left_cancel₀ hn (calc U q*V p = U p*V p := by rw [hE]
                                                   _ = U q*V q := (hpoly p hp).trans (hpoly q hq).symm)
    dsimp [U,V,x,y] at hE hv
    exact Prod.ext (by linarith) (by linarith)
  apply quad_test S U I (A+B) (-2*L) ((A-B)*C)
  · rintro ⟨hab,_,hC'⟩
    have hdif := (mul_eq_zero.mp hC').resolve_right hC
    have hA : A=0 := by linarith
    have hB : B=0 := by linarith
    dsimp [A] at hA; dsimp [B] at hB
    rcases hd with h|h
    · exact (mul_ne_zero (mul_ne_zero (by norm_num) hk) (sub_ne_zero.mpr h)) hA
    · exact (mul_ne_zero (mul_ne_zero (by norm_num) hk) (sub_ne_zero.mpr h)) hB
  · intro p hp
    linear_combination U p*(hline p hp) - (A-B)*(hpoly p hp)

/-- Monotonicity of the two branches of `K k x` separated by their vertex. -/
private lemma mono {n} (y : Fin n→ℝ) (hy : StrictMono y) (k x : ℝ) {i j : Fin n} (b : Bool)
    (hi:decide (k*x≤y i)=b) (hj:decide (k*x≤y j)=b)
    (he:GridZones.rank b i < GridZones.rank b j) : K k x (y i)<K k x (y j) := by
  cases b
  · simp only [GridZones.rank, Bool.false_eq_true, if_false] at he
    simp only [decide_eq_false_iff_not] at hi hj
    have e := hy (show j < i by omega)
    have z := mul_pos (sub_pos.mpr e) (show 0<2*k*x-y i-y j by linarith)
    dsimp [K]; nlinarith only [z]
  · simp [GridZones.rank] at he
    simp only [decide_eq_true_eq] at hi hj
    have e := hy he
    have z := mul_pos (sub_pos.mpr e) (show 0<y i+y j-2*k*x by linarith)
    dsimp [K]; nlinarith only [z]

/-- Uniform palette bound for the squared-distance polynomial of two signed line parameters. -/
theorem kernel_palette (S T : Finset ℝ) (m : ℕ) (hs:m≤S.card) (ht:m≤T.card)
    (k : ℝ) (hk:k≠0) (hns:k^2≠1) (P : Finset ℝ) (hp : ∀x∈S,∀y∈T,K k x y∈P) :
    m^4 ≤ 80^3*P.card^3 := by
  obtain ⟨A,hAS,hA⟩:=exists_subset_card_eq hs
  obtain ⟨B,hBT,hB⟩:=exists_subset_card_eq ht
  let e := B.orderIsoOfFin hB
  let y (i:Fin m) : ℝ := (e i).val
  have hy : StrictMono y := fun _ _ h => e.strictMono h
  let D : Family ℝ m := ⟨A,fun a i => K k a (y i),fun x i => decide (k*x≤y i),fun p => (y p.1)^2 ≠ (y p.2)^2⟩
  have H : Bounds D := by
    constructor
    · intro a _ i j b hi hj he
      exact mono y hy k a b hi hj he
    · intro q
      let R := (A ×ˢ A).filter (fun p => matchAt D p q)
      apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) 2
      intro a _
      let X := R.filter fun r => r.1=a
      have hI : (X:Set (ℝ×ℝ)).InjOn Prod.snd := fun _ hp _ hq he =>
        Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
      apply quad_test X Prod.snd hI 1 (-2*k*y q.2) (y q.2^2 - K k a (y q.1)) (by simp)
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      rw [←h2]
      have hE : K k p.1 (y q.1) = K k p.2 (y q.2) := (mem_filter.mp h1).2
      dsimp only [K] at *; linear_combination -hE
    · intro p hp q _ hne
      apply cross_test _ hk hns (show y p.1^2≠y p.2^2 from mem_good.mp hp)
         (Or.imp hy.injective.ne hy.injective.ne (not_and_or.mp (fun h => hne (Prod.ext h.1 h.2))))
      · intro r hr; exact (mem_filter.mp hr).2.1
      · intro r hr; exact (mem_filter.mp hr).2.2
    · calc (bad D).card ≤ 2*(univ : Finset (Fin m)).card := by
             apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun _ _ => mem_univ _) 2
             intro j _
             let X := (bad D).filter fun q => q.1=j
             let w (p:Pair m) := y p.2
             have hI : (X:Set (Pair m)).InjOn w := fun _ hp _ hq h =>
               Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) (hy.injective h)
             apply quad_test X w hI 1 0 (-(y j)^2) (by simp)
             intro p hp
             obtain ⟨h1,h2⟩ := mem_filter.mp hp
             have he0 : ¬(y p.1^2≠y p.2^2) := mem_bad.mp h1
             have he : y p.1^2=y p.2^2 := not_not.mp he0
             dsimp only [w]; rw [←h2]; linarith
           _ = _ := by simp
  exact ordered_palette D H hA P (fun x hx i => hp _ (hAS hx) _ (hBT (e i).property))

end
end Erdos1083.TwoLines
