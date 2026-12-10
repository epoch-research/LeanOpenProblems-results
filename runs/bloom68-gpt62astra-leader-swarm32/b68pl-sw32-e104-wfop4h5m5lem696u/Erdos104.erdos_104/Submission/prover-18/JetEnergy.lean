import Submission.JetGlobal

/-! # From separated local packet witnesses to a global high-event bound

The count of occupied balls uses only witnessed **left** labels. Each participating
ball nonetheless has at least two original labels, allowing its whole population
squared to be charged to ordered distinct collocations. These are summed over all
places and levels using the zero divisor of each site difference.
-/

open Finset Polynomial
open scoped WithZero Polynomial.Bivariate

namespace Erdos104.JetInterpolation
variable {k F V I J : Type*} [Field k] [Field F] [Algebra k F]
variable {S : PoleResidues k F V} (A : PlaceSystem S) (x : I → F)

/-- Agree through the positive depth `p.2+1` at place `p.1`. -/
def Agrees (p : V × ℕ) (i j : I) : Prop := A.val p.1 (x i-x j) ≤ WithZero.exp (-((p.2:ℤ)+1))

namespace Agrees
variable {A x} {p : V×ℕ} {i j k' : I}
protected theorem refl (i : I) : Agrees A x p i i := by simp [Agrees]
protected theorem symm (h : Agrees A x p i j) : Agrees A x p j i := by
  simpa only [Agrees,← neg_sub (x i) (x j),(A.val _).map_neg] using h
protected theorem trans (h : Agrees A x p i j) (h' : Agrees A x p j k') : Agrees A x p i k' := by
  unfold Agrees; rw [show x i-x k'=(x i-x j)+(x j-x k') by ring]; exact ((A.val _).map_add ..).trans (max_le h h')
end Agrees

open scoped Classical in
/-- The full ambient population in an agreement ball, including sites which are
not witnesses of the equation at this layer. -/
noncomputable def cluster [Fintype I] (p : V×ℕ) (i : I) := univ.filter fun j => Agrees A x p i j

theorem mem_cluster [Fintype I] {p : V×ℕ} {i j:I} : j ∈ cluster A x p i ↔ Agrees A x p i j := by
  classical
  simp [cluster]

private theorem cluster_eq [Fintype I] {p : V×ℕ} {i j:I} (h : Agrees A x p i j) : cluster A x p i=cluster A x p j := by
  ext t; simp only [mem_cluster]; exact ⟨fun hh => h.symm.trans hh, fun hh => h.trans hh⟩

open scoped Classical in
theorem cluster_count [Fintype I] (p : V×ℕ) (E : Finset I) (N : ℕ)
    (h : ∀ W ⊆ E, (∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬Agrees A x p i j) → W.card ≤ N) :
    (E.image (cluster A x p)).card ≤ N := by
  classical
  obtain ⟨W,hW,hI,hImg⟩ := exists_subset_injOn_image_eq_of_surjOn (s := E) (t := E.image (cluster A x p))
    (f := cluster A x p) (by simp [Set.SurjOn])
  rw [← hImg,card_image_of_injOn hI]
  exact h _ hW fun i hi j hj hn ha => hn (hI hi hj (cluster_eq A x ha))

namespace Events
variable {A x} {y : I → F} {K P : ℕ} (C : Events (J := J) A x y K P)

def key (j : J) : V × ℕ := (C.place j,C.level j)

open scoped Classical in
noncomputable def layer (T : Finset J) (p : V×ℕ) := T.filter fun j => C.key j=p

private theorem edge_agrees (j : J) (hj:j ∈ C.marks) : Agrees A x (C.key j) (C.l j) (C.r j) := by
  apply Agrees.symm; rw [Agrees,key,C.diff_x j hj,WithZero.exp_le_exp]; have := C.depth j hj; omega

private theorem sites_ne (j : J) (hj:j ∈ C.marks) : C.l j ≠ C.r j := by
  intro he; have hx := C.diff_x j hj; rw [he,sub_self,map_zero] at hx; exact WithZero.exp_ne_zero hx.symm

open scoped Classical in
private theorem one_layer_coll [Fintype I] (p : V×ℕ) (sites : Finset I) :
    (∑ B ∈ sites.image (cluster A x p), B.card*(B.card-1)) ≤
      (((univ : Finset I).offDiag).filter fun ij => Agrees A x p ij.1 ij.2).card := by
  classical
  let U := sites.image (cluster A x p)
  have hB {B : Finset I} (hb:B∈U) {i:I} (hi:i∈B) : B=cluster A x p i := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp hb; exact cluster_eq _ _ ((mem_cluster A x).mp hi)
  have hd : (↑U : Set (Finset I)).PairwiseDisjoint (fun B => B.offDiag) := by
    intro B hB₁ K hK₁ hBK; rw [Function.onFun]; apply Finset.disjoint_left.mpr; intro ij h h'
    exact hBK ((hB hB₁ (mem_offDiag.mp h).1).trans (hB hK₁ (mem_offDiag.mp h').1).symm)
  have hc (B : Finset I) : B.card*(B.card-1)=B.offDiag.card := by rw [offDiag_card,Nat.mul_sub_left_distrib,mul_one]
  simp_rw [hc]; rw [← card_biUnion (s := U) hd]; apply card_le_card
  intro ij hij; obtain ⟨B,hBu,hij⟩ := mem_biUnion.mp hij; obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp hij
  rw [hB hBu hi] at hj; exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hn⟩,(mem_cluster A x).mp hj⟩

private theorem pole_diff {z z' : F} : S.pole (z-z') ≤ S.pole z+S.pole z' := by
  have hneg : S.pole (-z') ≤ S.pole z' := by simpa only [neg_one_smul] using S.smul_pole (-1:k) z'
  intro v; rw [sub_eq_add_neg]; exact (S.add_pole ..).trans (max_le (Nat.le_add_right ..) ((hneg v).trans (Nat.le_add_left ..)))

open scoped Classical in
/-- Every ordered pair of distinct sites can be collocated at finitely many
`(place,level)` slots, bounded by its pole degree, irrespective of the number of
other sites or packets used. -/
theorem collisions [Fintype I] (hinj : Function.Injective x) (L : Finset (V×ℕ)) {H : ℕ}
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) :
    (∑ p ∈ L, (((univ : Finset I).offDiag).filter fun ij => Agrees A x p ij.1 ij.2).card) ≤
      2*(Fintype.card I)^2*H := by
  classical
  let W := (univ : Finset I).offDiag
  have h (ij:I×I) (hij:ij∈W) : (L.filter fun p => Agrees A x p ij.1 ij.2).card ≤ 2*H := by
    let u := x ij.1-x ij.2
    have hu : u ≠ 0 := sub_ne_zero.mpr (hinj.ne (mem_offDiag.mp hij).2.2)
    have hslot : (L.filter fun p => Agrees A x p ij.1 ij.2).card ≤ 1*mass V (A.zdiv u) := by
      refine slot_card Prod.fst Prod.snd _ ?_ 1 ?_
      · intro p hp; have ho := A.order_le p.1 u (p.2+1:ℤ) hu (mem_filter.mp hp).2; omega
      · intro v l; apply card_le_one_iff.mpr; intro p q hp hq; exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    rw [one_mul] at hslot
    obtain ⟨F',hf⟩ := exists_add_of_le (pole_diff (S := S) (z := x ij.1) (z' := x ij.2))
    have hp : mass V (S.pole u) ≤ mass V (S.pole (x ij.1)+S.pole (x ij.2)) := by dsimp only [u]; rw [hf,map_add]; omega
    rw [map_add] at hp; exact hslot.trans ((A.mass_zdiv u).trans (hp.trans ((Nat.add_le_add (hx _) (hx _)).trans_eq (by ring))))
  have he : (∑ p ∈ L, (W.filter fun ij => Agrees A x p ij.1 ij.2).card) =
      ∑ ij ∈ W, (L.filter fun p => Agrees A x p ij.1 ij.2).card := by simp_rw [card_eq_sum_ones,sum_filter]; rw [sum_comm]
  rw [he]; refine (sum_le_sum h).trans ?_
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id]; change W.card*(2*H) ≤ _
  have hn : W.card ≤ (Fintype.card I)^2 := by rw [show W=(univ:Finset I).offDiag from rfl,offDiag_card,card_univ,sq]; omega
  exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)

open scoped Classical in
/-- Squared contact count for any witnessed subfamily `T`.  Only a bound for
sets of **separated left endpoints** is required at each place and level. -/
theorem separated_mass [Fintype I] (T : Finset J) (hT : T ⊆ C.marks) (hinj : Function.Injective x) {H : ℕ}
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (d : ℕ) (sep : ∀ p ∈ T.image C.key, ∀ W ⊆ (C.layer T p).image C.l,
      (∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬ Agrees A x p i j) → W.card ≤ d) :
    T.card^2 ≤ 4*K^2*d*(T.image C.key).card*(Fintype.card I)^2*H := by
  classical
  let L := T.image C.key
  let sites p := (C.layer T p).image C.l
  let B p := (sites p).image (cluster A x p)
  let row p G := (C.layer T p).filter fun j => cluster A x p (C.l j)=G
  let m p G := (row p G).card
  have hm (p) (G : Finset I) : m p G ≤ K*G.card := by
    apply card_le_mul_card_image_of_maps_to (s := row p G) (t := G) (f := C.l)
    · intro j hj; rw [← (mem_filter.mp hj).2,mem_cluster]; exact Agrees.refl ..
    · intro i _; refine (card_le_card ?_).trans (C.cap i p.1 p.2)
      intro j hj; obtain ⟨hj,hi⟩ := mem_filter.mp hj; obtain ⟨hj,_⟩ := mem_filter.mp hj; obtain ⟨hj,hp⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hT hj, Or.inl hi, hp⟩
  have hr (p) (G : Finset I) (hn : 0 < m p G) : 2 ≤ G.card := by
    obtain ⟨j,hj⟩ := card_pos.mp hn; obtain ⟨hj,hG⟩ := mem_filter.mp hj; obtain ⟨hj,rfl⟩ := mem_filter.mp hj
    rw [← hG]; apply one_lt_card.mpr; exact ⟨C.l j,(mem_cluster A x).mpr (.refl _), C.r j,(mem_cluster A x).mpr (C.edge_agrees _ (hT (mem_filter.mp hj).1)), C.sites_ne _ (hT (mem_filter.mp hj).1)⟩
  have hnum (p) (hp:p∈L) : (B p).card ≤ d := cluster_count _ _ _ _ _ (sep p hp)
  have hcnt (p) : (C.layer T p).card = ∑ G ∈ B p, m p G := card_eq_sum_card_fiberwise (f := fun j => cluster A x p (C.l j)) (fun j hj => mem_image_of_mem _ (mem_image_of_mem _ hj))
  have hsq (p G) : m p G ^2 ≤ 2*K^2*(G.card*(G.card-1)) := by
    by_cases h : m p G=0
    · simp [h]
    have ha := hr p G (Nat.pos_of_ne_zero h)
    have hz := Nat.mul_le_mul_left G.card (show G.card ≤ 2*(G.card-1) by omega)
    calc
      _ ≤ (K*G.card)^2 := Nat.pow_le_pow_left (hm ..) _
      _ = K^2*(G.card*G.card) := by ring
      _ ≤ K^2*(G.card*(2*(G.card-1))) := Nat.mul_le_mul_left _ hz
      _ = _ := by ring
  have hcoll := collisions (A := A) hinj L hx
  have hsum : T.card=∑ p∈L,(C.layer T p).card := card_eq_sum_card_image _ _
  calc
    _ = (∑ p∈L,(C.layer T p).card)^2 := congrArg (·^2) hsum
    _ ≤ L.card * ∑ p∈L,(C.layer T p).card^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ L.card * ∑ p∈L, d*(2*K^2*(∑ G ∈ B p, G.card*(G.card-1))) := Nat.mul_le_mul_left _ <| sum_le_sum fun p hp => calc
      _ = (∑ G ∈ B p, m p G)^2 := congrArg (·^2) (hcnt p)
      _ ≤ (B p).card * ∑ G ∈ B p, m p G^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ d * ∑ G ∈ B p, 2*K^2*(G.card*(G.card-1)) := Nat.mul_le_mul (hnum _ hp) (sum_le_sum fun G _ => hsq _ G)
      _ = _ := by simp only [← mul_sum]
    _ ≤ L.card*(d*(2*K^2*(2*(Fintype.card I)^2*H))) := by
      simp_rw [← Finset.mul_sum]; gcongr
      exact (sum_le_sum fun p _ => one_layer_coll (A := A) (x := x) p (sites p)).trans hcoll
    _ = _ := by dsimp [L]; ring

open scoped Classical in
/-- It now suffices to bound the number of mutually separated *site labels* in
one place/depth layer, carrying the same genuine regular implicit-slope witness. -/
theorem sparse_count_of_separated [Infinite V] [CharZero F] [Fintype I] {O : ResidueRings S} (R : Reversal C) (Oa : Compatible A O)
    {H q X D : ℕ} (hH : 0<H) (hK : 0<K) (hq : 0<q) (hinj : Function.Injective x)
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ X*H)
    {E₀ Δ : V →₀ ℕ} (hE : mass V E₀ ≤ X*H) (hd : 0 < mass V Δ)
    (bank : ∀ l : ℕ, mass V Δ*(l+1) ≤ Module.finrank k (S.bounded (E₀+l•Δ)))
    (hRam : mass V C.ram ≤ X*H) (hPair : P ≤ K*H) (hL : (C.marks.image C.key).card ≤ K*Fintype.card I*H)
    (hn : contactThreshold q K (4*K^3*D) X ≤ Fintype.card I) :
    let b := highB K (8*(3*q))
    let a := highA b X
    (∀ Q : F[X][Y], Irreducible Q → 0 < (Bivariate.swap Q).natDegree → (Bivariate.swap Q).natDegree ≤ a →
        0 < Q.natDegree → Q.natDegree ≤ b → ∀ p : V×ℕ, ∀ Z : Finset I,
        (∀ i ∈ Z, ∃ j ∈ C.marks, C.key j=p ∧ C.l j=i ∧ (C.high b).Witness (C.euler b) Q j) →
        (∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ¬ Agrees A x p i j) → Z.card ≤ D*(a+b+1)^2) →
      q*C.marks.card ≤ (Fintype.card I)^2*H := by
  classical
  intro b a oracle; refine C.sparse_count R Oa hH hK hq hinj hx hy hE hd bank hRam hPair hn ?_
  intro Q hr hw ha hb hd T hT ht
  have hT' : T ⊆ C.marks := hT.trans (filter_subset _ _)
  have hbnd := C.separated_mass T hT' hinj hx (D*(a+b+1)^2) ?_
  · have hl := (card_le_card (image_subset_image (f := C.key) hT')).trans hL
    calc
      _ ≤ _ := hbnd
      _ ≤ 4*K^2*(D*(a+b+1)^2)*(K*Fintype.card I*H)*(Fintype.card I)^2*H := by gcongr
      _ = _ := by ring
  · intro p _ Z hZ hsep; refine oracle Q hr hw ha hb hd p Z ?_ hsep
    intro i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp (hZ hi)
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    exact ⟨j,hT' hj,hp,rfl,ht _ hj⟩

end Events
end Erdos104.JetInterpolation
