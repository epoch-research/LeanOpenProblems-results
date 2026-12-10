import Submission.EllipseCore
import Submission.GridZones

/-! # Equal-dot energy of two finite samples on a pair of circles

For a nonsimilarity cross-Gram matrix, pairs of semicircle arguments form a
Cartesian grid that is cut efficiently by consecutive rank blocks. -/

namespace Erdos1083.Hopf4.Ellipse
open Matrix Finset
open scoped Matrix
noncomputable section
attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-- Circle arguments restricted to a front semicircle, in increasing slope order. -/
structure Ordered (n : ℕ) where
  pt : Fin n → V2
  unit : ∀i,half (pt i)
  sorted : StrictMono (fun i => slope (pt i))

lemma Ordered.inj (Y : Ordered n) : Function.Injective Y.pt :=
  fun _ _ h => Y.sorted.injective (congrArg slope h)

def flag (a x : V2) : Bool := decide (up a x)

lemma dot_lt_rank (Y : Ordered n) {a : V2} (ha : a ≠ 0) {b : Bool} {i j : Fin n}
    (hi : flag a (Y.pt i)=b) (hj : flag a (Y.pt j)=b)
    (h : Erdos1083.GridZones.rank b i < Erdos1083.GridZones.rank b j) : a ⬝ᵥ Y.pt i < a ⬝ᵥ Y.pt j := by
  cases b
  · simp only [Erdos1083.GridZones.rank, Bool.false_eq_true, if_false] at h
    simp [flag] at hi hj
    exact dot_gt_of_not_up (Y.unit j) (Y.unit i) (Y.sorted (show j < i by omega)) hj hi
  · simp [Erdos1083.GridZones.rank] at h
    simp [flag] at hi hj
    exact dot_lt_of_up ha (Y.unit i) (Y.unit j) (Y.sorted h) hi hj

def kernel (M : Mat) (x y : V2) := x ⬝ᵥ M *ᵥ y

lemma covector (M : Mat) (x y : V2) : kernel M x y=(M.transpose *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_comm (M.transpose *ᵥ x), Matrix.dotProduct_transpose_mulVec]; rfl

lemma covector_ne {M : Mat} (h : M.det ≠ 0) {u : V2} (hu : half u) : M.transpose*ᵥu≠0 :=
  fun he => half_ne_zero hu (Matrix.eq_zero_of_mulVec_eq_zero (by simpa using h : M.transpose.det≠0) he)

abbrev Pair n := Fin n×Fin n

def matchAt (Y : Ordered n) (M : Mat) (r : V2×V2) (q : Pair n) := kernel M r.1 (Y.pt q.1) = kernel M r.2 (Y.pt q.2)
def good (Y : Ordered n) (M : Mat) : Finset (Pair n) := univ.filter <|
  fun q => n2 (M *ᵥ Y.pt q.1) ≠ n2 (M *ᵥ Y.pt q.2)
def signs (Y : Ordered n) (M : Mat) (r : V2×V2) (q : Pair n) :=
  (flag (M.transpose *ᵥ r.1) (Y.pt q.1),flag (M.transpose *ᵥ r.2) (Y.pt q.2))
def nb (Y : Ordered n) (M : Mat) (f g : Bool) (r : V2×V2) : Finset (Pair n) :=
  (good Y M).filter fun q => matchAt Y M r q ∧ signs Y M r q = (f,g)

lemma mem_nb {Y : Ordered n} {M : Mat} {f g : Bool} {r : V2×V2} {q : Pair n} :
    q∈nb Y M f g r ↔ q∈good Y M ∧ matchAt Y M r q ∧ signs Y M r q = (f,g) := mem_filter

/-- Within a sign block a row preserves both orders strictly. -/
lemma order_equiv (Y : Ordered n) (M : Mat) (hM:M.det≠0) (f g : Bool) {r : V2×V2}
    (hr : half r.1 ∧ half r.2) {p q : Pair n} (hp:p∈nb Y M f g r) (hq:q∈nb Y M f g r) :
    Erdos1083.GridZones.rank f p.1 < Erdos1083.GridZones.rank f q.1 ↔ Erdos1083.GridZones.rank g p.2 < Erdos1083.GridZones.rank g q.2 := by
  obtain ⟨_, h1, hp'⟩ := mem_nb.mp hp
  obtain ⟨_, h2, hq'⟩ := mem_nb.mp hq
  obtain ⟨pa,pb⟩ := Prod.mk.inj hp'
  obtain ⟨qa,qb⟩ := Prod.mk.inj hq'
  simp only [matchAt,covector] at h1 h2
  have L := covector_ne hM hr.1; have L' := covector_ne hM hr.2
  constructor
  · intro he
    have ha := dot_lt_rank Y L pa qa he
    rw [h1,h2] at ha
    by_contra! hh
    rcases hh.eq_or_lt with e|e
    · exact ha.ne (by rw [Erdos1083.GridZones.rank_injective g e])
    · exact (dot_lt_rank Y L' qb pb e).not_gt ha
  · intro he
    have ha := dot_lt_rank Y L' pb qb he
    rw [←h1,←h2] at ha
    by_contra! hh
    rcases hh.eq_or_lt with e|e
    · exact ha.ne (by rw [Erdos1083.GridZones.rank_injective f e])
    · exact (dot_lt_rank Y L qa pa e).not_gt ha

lemma nb_slots (Y : Ordered n) (M : Mat) (hM:M.det≠0) (f g : Bool) {r : V2×V2}
    (hr : half r.1 ∧ half r.2) (h : ℕ) :
    ((nb Y M f g r).image (Erdos1083.GridZones.cell f g h)).card ≤ 2*(n/h)+1 := by
  apply Erdos1083.GridZones.slots
  intro p hp q hq
  have h1 := order_equiv Y M hM f g hr hp hq
  have h2 := order_equiv Y M hM f g hr hq hp
  omega

theorem good_band (X : Finset V2) (hX : ∀x∈X,half x) (Y : Ordered n) (M : Mat) (hM:M.det≠0)
    (f g : Bool) (h : ℕ) (hh:0<h) :
    ∑ r∈ X ×ˢ X, (nb Y M f g r).card ≤ X.card^2*(2*(n/h)+1) + (good Y M).card*h^2*2 := by
  let R := X ×ˢ X
  have halfR {r : V2×V2} (hr : r∈R) : half r.1 ∧ half r.2 := by
    exact ⟨hX _ (mem_product.mp hr).1,hX _ (mem_product.mp hr).2⟩
  have pairCap (p) (hp:p∈good Y M) (q) (_hq:q∈good Y M) (hne:p≠q) :
      (R.filter fun r => p∈nb Y M f g r ∧ q∈nb Y M f g r).card ≤ 2 := by
    let S := R.filter fun r => p∈nb Y M f g r ∧ q∈nb Y M f g r
    by_cases hS : S.Nonempty
    · obtain ⟨r,hr⟩ := hS
      obtain ⟨hrR, hpr,hqr⟩ := mem_filter.mp hr
      have od := order_equiv Y M hM f g (halfR hrR) hpr hqr
      have od' := order_equiv Y M hM f g (halfR hrR) hqr hpr
      have h2 : p.2≠q.2 := by
        intro e
        rw [e] at od od'
        apply hne
        exact Prod.ext (Erdos1083.GridZones.rank_injective f (by omega)) e
      apply codegree S (M*ᵥY.pt p.1) (M*ᵥY.pt p.2) (M*ᵥY.pt q.1) (M*ᵥY.pt q.2)
      · rw [area_mulVec]; exact mul_ne_zero hM (area_ne_zero (Y.unit _) (Y.unit _) (Y.inj.ne h2))
      · exact (mem_filter.mp hp).2
      · intro s hs; exact halfR (mem_filter.mp hs).1
      · intro s hs
        rw [dotProduct_comm (M*ᵥY.pt p.1),dotProduct_comm (M*ᵥY.pt p.2)]
        exact (mem_nb.mp (mem_filter.mp hs).2.1).2.1
      · intro s hs
        rw [dotProduct_comm (M*ᵥY.pt q.1),dotProduct_comm (M*ᵥY.pt q.2)]
        exact (mem_nb.mp (mem_filter.mp hs).2.2).2.1
    · change S.card ≤ 2
      simp [not_nonempty_iff_eq_empty.mp hS]
  convert Erdos1083.GridZones.sum_neighbors R (good Y M) (nb Y M f g) (Erdos1083.GridZones.cell f g h) (2*(n/h)+1) (h^2) 2
    (fun r _ => filter_subset _ _) (fun r hr => nb_slots Y M hM f g (halfR hr) h)
    (fun p _ => Erdos1083.GridZones.fiber_size _ _ _ h hh p) (fun p hp q hq hn _ => pairCap p hp q hq hn) using 1
  simp [R, sq]

/-- Swap the order of finite incidence counting. -/
lemma swap_count {α β : Type*} (S : Finset α) (T : Finset β) (p : α → β → Prop) [DecidableRel p] :
    ∑ x∈S, (T.filter (p x)).card = ∑ y∈T, (S.filter fun x => p x y).card := by
  calc ∑ x∈S,(T.filter (p x)).card = ∑ x∈S,∑ y∈T,if p x y then 1 else 0 :=
        sum_congr rfl fun x _ => (sum_boole (R:=ℕ) (p x) T).symm
       _ = ∑ y∈T,∑ x∈S,if p x y then 1 else 0 := sum_comm
       _ = _ := sum_congr rfl fun y _ => sum_boole (R:=ℕ) (fun x => p x y) S

/-- Exceptional columns have equal test-vector norms. -/
def bad (Y : Ordered n) (M : Mat) : Finset (Pair n) := univ.filter <|
  fun q => n2 (M *ᵥ Y.pt q.1) = n2 (M *ᵥ Y.pt q.2)

lemma bad_card (Y : Ordered n) (M : Mat) (hns:¬Similar M) : (bad Y M).card ≤ 2*n := by
  have h : (bad Y M).card ≤ 2*(univ : Finset (Fin n)).card := by
    apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun _ _ => mem_univ _) 2
    intro i _
    let F := (bad Y M).filter fun q => q.1 = i
    let val : Pair n → V2 := fun p => Y.pt p.2
    have inj : (F : Set (Pair n)).InjOn val := fun _ hp _ hq he =>
      Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) (Y.inj he)
    rw [← card_image_of_injOn inj]
    apply card_n2_level _ M (n2 (M *ᵥ Y.pt i)) (gram_ne_scalar M hns _)
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact Y.unit p.2
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have hh := (mem_filter.mp h1).2.symm
      exact h2 ▸ hh
  simpa using h

lemma all_row_count (X : Finset V2) (hX:∀ x∈X,half x) (Y : Ordered n) (M : Mat) (hM:M.det≠0)
    (q : Pair n) : ((X ×ˢ X).filter fun r => matchAt Y M r q).card ≤ 2*X.card := by
  let S := (X ×ˢ X).filter fun r => matchAt Y M r q
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) 2
  intro x _
  let T := S.filter fun r => r.1=x
  have inj : (T:Set (V2×V2)).InjOn Prod.snd := fun _ hp _ hq he =>
    Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  rw [←card_image_of_injOn inj]
  apply card_dot_level _ _ (M *ᵥ Y.pt q.2)
    (fun e => half_ne_zero (Y.unit q.2) (Matrix.eq_zero_of_mulVec_eq_zero hM e)) (kernel M x (Y.pt q.1))
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    rw [←h2]; exact (mem_filter.mp h1).2.symm
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact hX _ (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2

def energy (X : Finset V2) (Y : Ordered n) (M : Mat) :=
  ∑ r∈X ×ˢ X, (univ.filter (matchAt Y M r)).card

/-- Two finite point clouds on the positive semicircle, with one paired by a
nonsingular nonsimilarity, satisfy the Cartesian incidence estimate at every scale. -/
theorem energy_bound (X : Finset V2) (hX:∀x∈X,half x) (Y : Ordered n) (M : Mat)
    (hM:M.det≠0) (hns:¬Similar M) (h : ℕ) (hh:0<h) :
    energy X Y M ≤ 4*(X.card^2*(2*(n/h)+1)+n^2*h^2*2) + 4*n*X.card := by
  let R := X ×ˢ X
  let G (r : V2×V2) := (good Y M).filter (matchAt Y M r)
  let B (r : V2×V2) := (bad Y M).filter (matchAt Y M r)
  have split : energy X Y M = (∑ r∈R, (G r).card) + ∑r∈R, (B r).card := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro r _
    let a := fun p : Pair n => n2 (M *ᵥ Y.pt p.1) ≠ n2 (M *ᵥ Y.pt p.2)
    have e := (card_filter_add_card_filter_not (s:=univ.filter (matchAt Y M r)) a).symm
    simpa only [G,B,good,bad,a,filter_filter,not_not,and_comm] using e
  have bsum : ∑ r∈R,(B r).card ≤ 4*n*X.card := by
    unfold B
    rw [swap_count R (bad Y M) (matchAt Y M)]
    calc ∑ q∈bad Y M, _ ≤ ∑ _q∈bad Y M, (2*X.card) := sum_le_sum (fun q _ => all_row_count X hX Y M hM q)
         _ = (bad Y M).card*(2*X.card) := by simp
         _ ≤ (2*n)*(2*X.card) := Nat.mul_le_mul_right _ (bad_card _ _ hns)
         _ = _ := by ring
  have band_le (b : Bool×Bool) : ∑ r∈R,(nb Y M b.1 b.2 r).card ≤ X.card^2*(2*(n/h)+1)+n^2*h^2*2 := by
    apply (good_band X hX Y M hM _ _ _ hh).trans
    have hle : (good Y M).card ≤ n^2 := by simpa only [good,sq,card_univ,Fintype.card_prod,Fintype.card_fin] using (card_filter_le univ (fun q : Pair n =>
      n2 (M *ᵥ Y.pt q.1) ≠ n2 (M *ᵥ Y.pt q.2)))
    gcongr
  have gsum : ∑ r∈R,(G r).card ≤ 4*(X.card^2*(2*(n/h)+1)+n^2*h^2*2) := by
    have eg (r) : (G r).card = ∑ b : Bool×Bool,(nb Y M b.1 b.2 r).card := by
      have hmap : (G r : Set (Pair n)).MapsTo (signs Y M r) (univ : Finset (Bool×Bool)) := by simp [Set.MapsTo]
      simpa only [nb,G,filter_filter,and_assoc,Prod.mk.eta] using card_eq_sum_card_fiberwise hmap
    simp_rw [eg]
    rw [sum_comm]
    exact (sum_le_sum fun b _ => band_le b).trans_eq (by simp)
  rw [split]; exact Nat.add_le_add gsum bsum

/-- Collision Cauchy bound, expressed with a given superset of the answers. -/
lemma collision_lower (X : Finset V2) (Y : Ordered n) (M : Mat) (P : Finset ℝ)
    (hP: ∀ x∈X,∀ i,kernel M x (Y.pt i) ∈ P) : (X.card*n)^2 ≤ P.card*energy X Y M := by
  let Z := X ×ˢ (univ : Finset (Fin n))
  let f (p : V2×Fin n) := kernel M p.1 (Y.pt p.2)
  let count (s : ℝ) := (Z.filter fun p => f p = s).card
  have hmap : (Z : Set (V2×Fin n)).MapsTo f P := fun p hp => hP p.1 (mem_product.mp hp).1 p.2
  have ht : Z.card = ∑ s∈P,count s := card_eq_sum_card_fiberwise hmap
  have hcoll : ∑ s∈P,count s^2 = ∑ p∈Z,∑ q∈Z,if f p = f q then 1 else 0 := by
    calc ∑ s∈P,count s^2 = ∑ s∈P,∑ p∈Z with f p=s, count (f p) := by
          apply sum_congr rfl
          intro s _
          calc count s^2 = ∑ _p∈Z with f _p=s,count s := by simp [sq,count]
               _ = _ := sum_congr rfl fun p hp => congrArg count (mem_filter.mp hp).2.symm
         _ = ∑ p∈Z,count (f p) := sum_fiberwise_of_maps_to hmap _
         _ = _ := by
           refine sum_congr rfl fun p _ => ?_
           rw [sum_boole (R:=ℕ) (fun q => f p=f q) Z]
           simp [count,eq_comm]
  have herr : (∑ p∈Z,∑ q∈Z,if f p = f q then 1 else 0) = energy X Y M := by
    unfold energy
    simp_rw [show ∀ r, (#(univ.filter (matchAt Y M r)) : ℕ) =
        ∑ q : Pair n, if matchAt Y M r q then 1 else 0 from
      fun r => (sum_boole (R:=ℕ) _ _).symm]
    simp only [Z, sum_product, Fintype.sum_prod_type, f,matchAt]
    exact sum_congr rfl fun x _ => sum_comm
  rw [show X.card*n=Z.card from by simp [Z],ht, ←herr, ←hcoll]
  exact sq_sum_le_card_mul_sum_sq

/-- For two equally-sized samples on the open positive semicircle, the
number of possible dot values is at least order `n^(4/3)`. -/
theorem ordered_palette (X : Finset V2) (hX:∀x∈X,half x) (Y : Ordered n)
    (hn:X.card=n) (M : Mat) (hM:M.det≠0) (hns:¬Similar M) (P : Finset ℝ)
    (hP:∀x∈X,∀ i,kernel M x (Y.pt i)∈P) : n^4 ≤ 80^3*P.card^3 := by
  rcases Nat.eq_zero_or_pos n with hn' | hn'
  · simp [hn']
  let h := Nat.nthRoot 3 n
  have hh : 0<h := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr (by simpa using (show 1 ≤ n by omega))
  have hlo : h^3≤n := Nat.pow_nthRoot_le (.inl (by decide : 3≠0))
  have hup : n < (h+1)^3 := Nat.lt_pow_nthRoot_add_one (by decide : 3≠0) n
  have hd : n/h ≤ 8*h^2 := by
    have h8 : n ≤ 8*h^2 * h := (hup.le.trans <| by
      calc (h+1)^3 ≤ (2*h)^3 := by gcongr; omega
           _ = _ := by ring)
    exact Nat.div_le_of_le_mul (by simpa [mul_comm] using h8)
  have he := energy_bound X hX Y M hM hns h hh
  rw [hn] at he
  have hE : energy X Y M ≤ n^2*(80*h^2) := by
    apply he.trans
    calc 4*(n^2*(2*(n/h)+1) + n^2*h^2*2)+4*n*n ≤ 4*(n^2*(2*(8*h^2)+1) + n^2*h^2*2)+4*n*n := by gcongr
         _ = n^2*(72*h^2+8) := by ring
         _ ≤ _ := by gcongr; nlinarith [show 1 ≤ h^2 from Nat.one_le_pow _ _ hh]
  have hL := collision_lower X Y M P hP
  rw [hn] at hL
  have hN : n^2 ≤ P.card*(80*h^2) := Nat.le_of_mul_le_mul_left (a:=n^2) (by
    calc n^2*n^2 = (n*n)^2 := by ring
         _ ≤ _ := hL
         _ ≤ P.card*(n^2*(80*h^2)) := Nat.mul_le_mul_left _ hE
         _ = n^2*(P.card*(80*h^2)) := by ring) (by positivity)
  apply Nat.le_of_mul_le_mul_left (c:=n^2) _ (by positivity)
  calc n^2*n^4 = (n^2)^3 := by ring
       _ ≤ (P.card * (80*h^2))^3 := by gcongr
       _ = (h^3)^2*(80^3*P.card^3) := by ring
       _ ≤ _ := by gcongr

/-- Sorting an arbitrary finite front-semicircle set by its slope. -/
lemma sorted_sample (S : Finset V2) (hS:∀ u∈S,half u) : ∃ Y:Ordered S.card, ∀i,Y.pt i∈S := by
  let T := S.image slope
  have he : T.card=S.card := card_image_of_injOn (fun x hx y hy => (slope_eq_iff (hS _ hx) (hS _ hy)).mp)
  let order := T.orderIsoOfFin he
  have pre (i : Fin S.card) : ∃ x∈S, slope x = (order i : ℝ) := mem_image.mp (order i).property
  choose pts hin hsl using pre
  refine ⟨⟨pts,fun i => hS _ (hin i),?_⟩,hin⟩
  intro i j hij
  change slope (pts i)<slope (pts j)
  rw [hsl,hsl]; exact order.strictMono hij

def foldSign (x : V2) : V2 := if 0<x 0 then x else -x

def front (S : Finset V2) := (S.filter (fun u => u 0 ≠ 0)).image foldSign

lemma fold_cases (x : V2) : foldSign x = x ∨ foldSign x = -x := by
  by_cases h:0<x 0 <;> simp [foldSign,h]

lemma front_half {S : Finset V2} (hS:∀x∈S,n2 x=1) : ∀ x∈front S, half x := by
  intro u hu
  obtain ⟨x,h,rfl⟩ := mem_image.mp hu
  obtain ⟨hx,hx'⟩ := mem_filter.mp h
  have h₁ : x ⬝ᵥ x = 1 := hS x hx
  by_cases e:0<x 0
  · simpa [foldSign,e] using (show half x from ⟨e,h₁⟩)
  · have hh : 0 < -x 0 := by linarith [lt_of_le_of_ne (le_of_not_gt e) hx']
    simpa [foldSign,e] using (show half (-x) from ⟨hh,by rw [neg_dotProduct_neg,h₁]⟩)

lemma front_size {S : Finset V2} (hS:∀x∈S,n2 x=1) : S.card ≤ 2*(front S).card+2 := by
  let R := S.filter fun x => x 0 ≠ 0
  have h0 : (S.filter fun x => x 0=0).card ≤ 2 := by
    have inc : (S.filter fun x => x 0=0) ⊆ {![0,(1:ℝ)],![0,(-1:ℝ)]} := by
      intro x hx
      obtain ⟨hx,hx0⟩ := mem_filter.mp hx
      have hsq := hS x hx
      rw [n2_def,hx0] at hsq
      have hs : x 1=1 ∨ x 1 = -1 := by
        have : (x 1-1)*(x 1+1)=0 := by nlinarith only [hsq]
        rcases mul_eq_zero.mp this with ht|ht
        exacts [Or.inl (by linarith), Or.inr (by linarith)]
      rcases hs with ht|ht <;>
        simp only [mem_insert,mem_singleton] <;> first
        | left; ext i; fin_cases i <;> first | exact hx0 | exact ht
        | right; ext i; fin_cases i <;> first | exact hx0 | exact ht
    exact (card_le_card inc).trans (Finset.card_le_two ..)
  have hr : R.card≤2*(front S).card := by
    apply card_le_mul_card_image R 2
    intro y _
    have inc : (R.filter fun x => foldSign x = y) ⊆ {y,-y} := by
      intro x hx
      obtain ⟨_,hx'⟩ := mem_filter.mp hx
      rcases fold_cases x with h|h
      · exact mem_insert.mpr (Or.inl (h.symm.trans hx'))
      · exact mem_insert_of_mem (mem_singleton.mpr (by rw [←hx',h,neg_neg]))
    exact (card_le_card inc).trans (Finset.card_le_two ..)
  have hs := card_filter_add_card_filter_not (s:=S) (fun x : V2 => x 0 ≠ 0)
  simp only [not_not] at hs
  change R.card+_=_ at hs
  omega

/-- Lower bound on the palette for a nonsingular, non-similarity test between two
arbitrary samples on unit circles (neither ordering nor a chosen semicircle required). -/
theorem two_circle_palette (S T : Finset V2) (m:ℕ) (hs:m≤S.card) (ht:m≤T.card)
    (hS:∀ x∈S,n2 x=1) (hT:∀ x∈T,n2 x=1) (M : Mat) (hM : M.det≠0) (hns:¬Similar M)
    (P:Finset ℝ) (hP:∀ x∈S,∀ y∈T,kernel M x y∈P) : m^4 ≤ 1048576000*(P.card+1)^3 := by
  let m' := min (front S).card (front T).card
  obtain ⟨X,hXS,hXc⟩:=exists_subset_card_eq (min_le_left (front S).card (front T).card)
  obtain ⟨Y,hYT,hYc⟩:=exists_subset_card_eq (min_le_right (front S).card (front T).card)
  have hXC : X.card=m' := hXc
  have hYC : Y.card=m' := hYc
  obtain ⟨Y',hp⟩ := sorted_sample Y (fun _ hy => front_half hT _ (hYT hy))
  let P' := P ∪ P.image Neg.neg
  have hP' (x) (hx:x∈X) (i) : kernel M x (Y'.pt i)∈P' := by
    obtain ⟨a,ha,e⟩ := mem_image.mp (hXS hx)
    obtain ⟨b,hb,h⟩ := mem_image.mp (hYT (hp i))
    have h₀ := hP a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
    have h₁ : kernel M a b∈P' := mem_union_left _ h₀
    have h₂ : -(kernel M a b)∈P' := mem_union_right _ (mem_image_of_mem _ h₀)
    rw [←e,←h]
    rcases fold_cases a with h|h <;> rw [h] <;> rcases fold_cases b with hi|hi <;> rw [hi] <;>
      simp only [kernel, Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg] at h₁ h₂ ⊢ <;> assumption
  have hev := ordered_palette X (fun _ hx => front_half hS _ (hXS hx)) Y' (hXC.trans hYC.symm) M hM hns P' hP'
  rw [hYC] at hev
  have hfr : m ≤ 2*m'+2 := by
    dsimp [m']; have a:=front_size hS; have b:=front_size hT; omega
  have hPP : P'.card≤2*P.card := by
    apply (card_union_le _ _).trans; have hle : (P.image Neg.neg).card≤P.card := card_image_le; omega
  by_cases hlarge : 4 ≤ m
  · have hm4 : m≤4*m' := by omega
    calc m^4 ≤ (4*m')^4 := by gcongr
         _ = 4^4*m'^4 := by ring
         _ ≤ 4^4*(80^3*P'.card^3) := by gcongr
         _ ≤ 4^4*(80^3*(2*P.card)^3) := by gcongr
         _ = 1048576000*P.card^3 := by ring
         _ ≤ _ := by gcongr; omega
  · have hm3:m≤3 := by omega
    calc m^4 ≤ 3^4 := by gcongr
         _ ≤ _ := by have : (P.card+1)^3≥1 := Nat.one_le_pow _ _ (by omega); omega

end
end Erdos1083.Hopf4.Ellipse
