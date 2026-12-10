import FormalConjecturesUtil

/-! # Popular centers and scales for dense balanced metric triples

Two applications of a comparison-counting lemma give a center and a radius
for a positive-density subsystem. No assumption on the ambient dimension,
metric covering numbers, number of scales, or multiplicity of radial ties.
-/
namespace Erdos101.MetricCenter
open Finset
noncomputable section
open Classical

private lemma single_row {L Y W : Type*} [Fintype Y] [LinearOrder W]
    (S : Finset L) (b : L → Y) (f : Y → W) (P : Y → Prop)
    (hin : Set.InjOn b S) (hP : ∀ e ∈ S, P (b e)) :
    S.card ^ 2 ≤ 2 * ∑ q : Y, (S.filter fun e => P q ∧ f q ≤ f (b e)).card := by
  classical
  let H := (S ×ˢ S).filter fun z => f (b z.1) ≤ f (b z.2)
  let G := (S ×ˢ S).filter fun z => f (b z.2) ≤ f (b z.1)
  have hG : G.card ≤ H.card := by
    apply Finset.card_le_card_of_injOn Prod.swap
    · intro z hz
      obtain ⟨⟨h1,h2⟩,h⟩ := (show (z.1 ∈ S ∧ z.2 ∈ S) ∧ f (b z.2) ≤ f (b z.1) by
        simpa only [G,Finset.mem_coe,mem_filter,mem_product] using hz)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,h⟩
    · exact Prod.swap_injective.injOn
  have hcover : S ×ˢ S ⊆ H ∪ G := by
    intro z hz
    rcases le_total (f (b z.1)) (f (b z.2)) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
  have hcount : S.card ^ 2 ≤ 2 * H.card := by
    have hc := Finset.card_le_card hcover
    rw [Finset.card_product, ← sq] at hc
    have hu := Finset.card_union_le H G
    omega
  let T := ((univ : Finset Y) ×ˢ S).filter fun z => P z.1 ∧ f z.1 ≤ f (b z.2)
  have hmap : H.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun z => (b z.1,z.2))
    · intro z hz
      obtain ⟨⟨h1,h2⟩,h⟩ := (show (z.1 ∈ S ∧ z.2 ∈ S) ∧ f (b z.1) ≤ f (b z.2) by
        simpa only [H,Finset.mem_coe,mem_filter,mem_product] using hz)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,h2⟩, hP _ h1, h⟩
    · intro z hz z' hz' hh
      have h1 := (mem_product.mp (mem_filter.mp hz).1).1
      have h1' := (mem_product.mp (mem_filter.mp hz').1).1
      exact Prod.ext (hin h1 h1' (Prod.ext_iff.mp hh).1) (Prod.ext_iff.mp hh).2
  have hT : T.card = ∑ q : Y, (S.filter fun e => P q ∧ f q ≤ f (b e)).card := by
    simp only [T,Finset.card_filter, Finset.sum_product]
  exact hcount.trans (Nat.mul_le_mul_left 2 (hmap.trans_eq hT))

/-- Dense edges have a common anchor label `q` eligible in the same row and
with weight at most the edge's own column weight. Works with ties, rowwise
weights and arbitrary hereditary subfamilies of the original edge set. -/
theorem exists_row_anchor {L X Y W : Type*} [Fintype X] [Fintype Y]
    [Nonempty Y] [LinearOrder W]
    (S : Finset L) (a : L → X) (b : L → Y) (w : X → Y → W) (P : X → Y → Prop)
    (hinj : Set.InjOn (fun e => (a e, b e)) S) (hP : ∀ e ∈ S, P (a e) (b e)) :
    ∃ q : Y, S.card ^ 2 ≤ 2 * Fintype.card X * Fintype.card Y *
      (S.filter fun e => P (a e) q ∧ w (a e) q ≤ w (a e) (b e)).card := by
  classical
  let row (x : X) := S.filter fun e => a e = x
  let G (q : Y) := S.filter fun e => P (a e) q ∧ w (a e) q ≤ w (a e) (b e)
  have hrow (x : X) : (row x).card ^ 2 ≤ 2 * ∑ q : Y,
      ((row x).filter fun e => P x q ∧ w x q ≤ w x (b e)).card := by
    apply single_row
    · intro e he e' he' hy
      have ha := mem_filter.mp he; have ha' := mem_filter.mp he'
      exact hinj ha.1 ha'.1 (Prod.ext (ha.2.trans ha'.2.symm) hy)
    · intro e he
      obtain ⟨hs,rfl⟩ := mem_filter.mp he
      exact hP e hs
  have cnt (q : Y) : (∑ x : X, ((row x).filter fun e => P x q ∧ w x q ≤ w x (b e)).card) =
      (G q).card := by
    calc ∑ x : X, ((row x).filter fun e => _).card =
        ∑ x : X, ((G q).filter fun e => a e = x).card := by
          apply Finset.sum_congr rfl
          intro x _
          congr 1
          ext e
          simp only [row,G,mem_filter]
          grind
         _ = (G q).card := by simpa using Finset.sum_card_fiberwise_eq_card_filter (G q) univ a
  obtain ⟨q,-,hq⟩ := (univ : Finset Y).exists_max_image (fun q => (G q).card) Finset.univ_nonempty
  refine ⟨q,?_⟩
  have htot : ∑ x : X, (row x).card = S.card := by
    simpa [row] using Finset.sum_card_fiberwise_eq_card_filter S univ a
  calc S.card ^ 2 = (∑ x : X, (row x).card) ^ 2 := by rw [htot]
       _ ≤ Fintype.card X * ∑ x : X, (row x).card ^ 2 := by
         simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x : X => (row x).card))
       _ ≤ Fintype.card X * ∑ x : X, (2 * ∑ q' : Y, ((row x).filter fun e => P x q' ∧ w x q' ≤ w x (b e)).card) :=
         Nat.mul_le_mul_left _ (sum_le_sum fun x _ => hrow x)
       _ = Fintype.card X * (2 * ∑ q' : Y, (G q').card) := by
         rw [← Finset.mul_sum, Finset.sum_comm]
         simp_rw [cnt]
       _ ≤ Fintype.card X * (2 * ∑ _ : Y, (G q).card) := by
         exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sum_le_sum hq))
       _ = _ := by simp [G]; ring

private abbrev SlotPair := {z : Fin 3 × Fin 3 // z.1 ≠ z.2}

private lemma slotPair_card : Fintype.card SlotPair = 6 := by decide
private instance : Nonempty SlotPair := ⟨⟨(0,1), by decide⟩⟩

private lemma sorted_far_pair (r : Fin 3 → ℝ) (h : ℝ)
    (hp : ∀ i j : Fin 3, i ≠ j → h ≤ r i + r j) :
    ∃ k : SlotPair, h ≤ 2 * r k.1.1 ∧ r k.1.1 ≤ r k.1.2 := by
  have one (i j : Fin 3) (hij : i ≠ j) : h ≤ 2 * r i ∨ h ≤ 2 * r j := by
    specialize hp i j hij
    rcases le_total (r i) (r j) with hh | hh
    · right; linarith
    · left; linarith
  have make (i j : Fin 3) (hij : i ≠ j) (hi : h ≤ 2 * r i) (hj : h ≤ 2 * r j) :
      ∃ k : SlotPair, h ≤ 2 * r k.1.1 ∧ r k.1.1 ≤ r k.1.2 := by
    rcases le_total (r i) (r j) with hr|hr
    · exact ⟨⟨(i,j),hij⟩, hi, hr⟩
    · exact ⟨⟨(j,i),hij.symm⟩, hj, hr⟩
  by_cases h0 : h ≤ 2 * r 0
  · rcases one 1 2 (by decide) with h1|h2
    · exact make 0 1 (by decide) h0 h1
    · exact make 0 2 (by decide) h0 h2
  · exact make 1 2 (by decide) ((one 0 1 (by decide)).resolve_left h0)
      ((one 0 2 (by decide)).resolve_left h0)

/-- Let `M` balanced metric triples have `N` possible labels, with any ordered
pair of slots determining the triple. For some label center `q` and label-witnessed
radius `R = dist (p q) (p t) > 0`, at least `M^4/(288 N^6)` triples lie in the
ball of radius `4 R / κ` about `q` and have all pair distances at least `κ R / 2`.
The map to the ambient pseudometric space need not be injective on the labels. -/
theorem common_center_scale {L X Z : Type*} [Fintype X] [Nonempty X] [PseudoMetricSpace Z]
    (S : Finset L) (hS : S.Nonempty) (u : Fin 3 → L → X) (p : X → Z) (D : L → ℝ)
    (κ : ℝ) (hk : 0 < κ) (hD : ∀ e ∈ S, 0 < D e)
    (hinj : ∀ i j : Fin 3, i ≠ j → Set.InjOn (fun e => (u i e,u j e)) S)
    (hd : ∀ e ∈ S, ∀ i j, dist (p (u i e)) (p (u j e)) ≤ D e)
    (hsep : ∀ e ∈ S, ∀ i j, i ≠ j → κ * D e ≤ dist (p (u i e)) (p (u j e))) :
    ∃ (q t : X) (H : Finset L), H ⊆ S ∧ S.card ^ 4 ≤ 288 * Fintype.card X ^ 6 * H.card ∧
      0 < dist (p q) (p t) ∧ ∀ e ∈ H,
        (∀ i, κ * dist (p q) (p (u i e)) ≤ 4 * dist (p q) (p t)) ∧
        (∀ i j, i ≠ j → κ * dist (p q) (p t) ≤ 2 * dist (p (u i e)) (p (u j e))) := by
  classical
  let n := Fintype.card X
  obtain ⟨q,hq⟩ := exists_row_anchor S (u 0) (u 1) (fun x y => dist (p y) (p x))
    (fun _ _ => True) (hinj 0 1 (by decide)) (by simp)
  let r := fun x : X => dist (p q) (p x)
  let Q := S.filter fun e => r (u 0 e) ≤ dist (p (u 1 e)) (p (u 0 e))
  have hcnt1 : S.card ^ 2 ≤ 2*n*n*Q.card := by
    simpa [Q,r,n] using hq
  have hup (e : L) (he : e ∈ Q) (i : Fin 3) : r (u i e) ≤ 2 * D e := by
    obtain ⟨hs, h0⟩ := mem_filter.mp he
    calc r (u i e) ≤ r (u 0 e) + dist (p (u 0 e)) (p (u i e)) := dist_triangle ..
         _ ≤ D e + D e := add_le_add (h0.trans (hd e hs 1 0)) (hd e hs 0 i)
         _ = _ := by ring
  let B (k : SlotPair) := Q.filter fun e => κ * D e ≤ 2 * r (u k.1.1 e) ∧
    r (u k.1.1 e) ≤ r (u k.1.2 e)
  have cover : Q ⊆ univ.biUnion B := by
    intro e he
    have hs := (mem_filter.mp he).1
    have hsum (i j : Fin 3) (hij : i ≠ j) : κ * D e ≤ r (u i e) + r (u j e) := by
      calc κ * D e ≤ dist (p (u i e)) (p (u j e)) := hsep e hs i j hij
           _ ≤ dist (p (u i e)) (p q) + dist (p q) (p (u j e)) := dist_triangle ..
           _ = _ := by rw [dist_comm (p (u i e)) (p q)]
    obtain ⟨k,hk'⟩ := sorted_far_pair (fun i => r (u i e)) _ hsum
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨he,hk'⟩⟩
  obtain ⟨best,-,hbest⟩ := univ.exists_max_image (fun k : SlotPair => (B k).card) Finset.univ_nonempty
  have hcnt2 : Q.card ≤ 6 * (B best).card := by
    calc Q.card ≤ (univ.biUnion B).card := card_le_card cover
         _ ≤ ∑ k, (B k).card := card_biUnion_le
         _ ≤ ∑ _ : SlotPair, (B best).card := sum_le_sum hbest
         _ = _ := by rw [Finset.sum_const, Finset.card_univ, slotPair_card, nsmul_eq_mul]; norm_num
  let u' := u best.1.1
  let v' := u best.1.2
  have sub : B best ⊆ S := (filter_subset ..).trans (filter_subset ..)
  obtain ⟨t,ht⟩ := exists_row_anchor (B best) u' v' (fun _ y => r y)
    (fun x y => r x ≤ r y) ((hinj _ _ best.2).mono sub) (fun e he => (mem_filter.mp he).2.2)
  let H := (B best).filter fun e => r (u' e) ≤ r t ∧ r t ≤ r (v' e)
  have hcnt3 : (B best).card ^ 2 ≤ 2*n*n*H.card := ht
  have mass : S.card ^ 4 ≤ 288 * n ^ 6 * H.card := by
    calc S.card ^ 4 = (S.card ^ 2) ^ 2 := by ring
         _ ≤ (2 * n * n * (6 * (B best).card)) ^ 2 := by
           exact Nat.pow_le_pow_left (hcnt1.trans (Nat.mul_le_mul_left _ hcnt2)) _
         _ = 144 * n ^ 4 * (B best).card ^ 2 := by ring
         _ ≤ 144 * n ^ 4 * (2 * n * n * H.card) := Nat.mul_le_mul_left _ hcnt3
         _ = _ := by ring
  have subH : H ⊆ S := (filter_subset ..).trans sub
  have small (e : L) (he : e ∈ H) : κ * D e ≤ 2 * r t := by
    obtain ⟨hb,ht',_⟩ := mem_filter.mp he
    have hb0 : κ * D e ≤ 2 * r (u' e) := (mem_filter.mp hb).2.1
    linarith
  have large (e : L) (he : e ∈ H) : r t ≤ 2 * D e := by
    obtain ⟨hb,_,ht'⟩ := mem_filter.mp he
    exact ht'.trans (hup e (mem_filter.mp hb).1 _)
  have hH : H.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, mul_zero] at mass
    exact (pow_pos (Finset.card_pos.mpr hS) 4).not_ge mass
  obtain ⟨e0,he0⟩ := hH
  have hpos : 0 < r t := by
    have hp := mul_pos hk (hD e0 (subH he0)); linarith [small e0 he0]
  refine ⟨q,t,H,subH,mass,hpos,?_⟩
  intro e he
  have hd' := large e he; have hs' := small e he
  constructor
  · intro i
    have hup' := mul_le_mul_of_nonneg_left (hup e (mem_filter.mp (mem_filter.mp he).1).1 i) hk.le
    change κ * r (u i e) ≤ 4 * r t
    linarith
  · intro i j hij
    have hpair := hsep e (subH he) i j hij
    have hrad := mul_le_mul_of_nonneg_left hd' hk.le
    change κ * r t ≤ _
    linarith

end
end Erdos101.MetricCenter
