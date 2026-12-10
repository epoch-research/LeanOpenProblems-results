import Submission.FoldRoster

/-! # Two-sided finite-fiber star traces across polynomial sign blocks

The only geometric interface is `Star`: fibers are bounded, each unary curve has a
nonzero norm test in the other slot of linearly bounded degree, and the two-site
strict sign vectors have a plane and a carrier complexity bound. There is no uniform
bound on how many points lie on a cutting curve. The double-boundary estimate groups
carrier pairs by *mutual divisibility* of their norms. -/

namespace Erdos104.FoldVisits
open Finset MvPolynomial UniqueFactorizationMonoid FoldPartition FoldRoster
open scoped BigOperators FoldRoster

noncomputable def patterns {ι : Type*} (S : Finset ι) (U V : ι→Point) (A B : Bank) :
    Finset (A.Bits × B.Bits) := by
  classical exact S.image (fun z => (A.bits (U z), B.bits (V z)))

/-- Pulling back any nonzero polynomial in the second slot gives a nonzero test in the
first of bounded degree. Vanishing is required only for actual finite marks. -/
def NormTest {ι : Type*} (S : Finset ι) (U V : ι→Point) (t : ℕ) := ∀ p : Poly, p≠0 →
    ∃ N : Poly, N≠0 ∧ N.totalDegree ≤ t*p.totalDegree ∧ ∀ z∈S,eval (V z) p=0 → eval (U z) N=0

/-- All paired sign patterns including zeros regarded as not-positive; weaker estimates
on just the strict part can instead be used by restricting `S` to regular edges. -/
structure Signs {ι : Type*} (E : Finset ι) (U V : ι→Point) (t : ℕ) : Prop where
  plane : ∀ S ⊆ E, ∀ A B,#(patterns S U V A B) ≤ t*(1+A.cost+B.cost)^2
  left : ∀ S ⊆ E, ∀ f : Poly, Irreducible f → (∀z∈S,eval (U z) f=0) → ∀ A B,
    #(patterns S U V A B) ≤ t*f.totalDegree*(1+f.totalDegree+A.cost+B.cost)
  right : ∀ S ⊆ E, ∀ f : Poly, Irreducible f → (∀z∈S,eval (V z) f=0) → ∀ A B,
    #(patterns S U V A B) ≤ t*f.totalDegree*(1+f.totalDegree+A.cost+B.cost)

open Classical in
structure Star {ι α β : Type*} (E : Finset ι) (x : ι→α) (y : ι→β) (u : α→Point) (v : β→Point)
    (t : ℕ) : Prop where
  row : ∀ a,(E.filter fun z => x z=a).card ≤ t
  col : ∀ b,(E.filter fun z => y z=b).card ≤ t
  toLeft : NormTest E (u ∘ x) (v ∘ y) t
  toRight : NormTest E (v ∘ y) (u ∘ x) t
  signs : Signs E (u ∘ x) (v ∘ y) t

open Classical in
theorem charge {ι α : Type*} (E S : Finset ι) (hS : S⊆E) (x : ι→α) (A : Finset α) (t : ℕ)
    (hx : ∀z∈S,x z∈A) (hcap : ∀a,(E.filter fun z => x z=a).card≤t) : S.card ≤ A.card*t := by
  classical
  rw [card_eq_sum_card_fiberwise (f:=x) (t:=A) hx]
  calc _ ≤ ∑ _a ∈ A,t := sum_le_sum (fun a _ => (card_le_card (filter_subset_filter _ hS)).trans (hcap a))
       _ = _ := by simp

/-- Normalized factors of a nonzero norm carry at most its degree, even when the
roster was made from a different bulk family. -/
theorem neighbor_sum {α : Type*} (D : Data α) (P : Finset α) (u : α→Point) {K : ℕ}
    (hv : D.Valid P u K) (N : Poly) (hN : N≠0) (B : Finset D.factors)
    (hB : ∀ b∈B, b.val ∣ N) : ∑b∈B,b.val.totalDegree ≤ N.totalDegree := by
  classical
  let emb : D.factors ↪ Poly := ⟨Subtype.val,Subtype.coe_injective⟩
  have hs : B.map emb ⊆ primeFactors N := by
    rintro f hf; rcases mem_map.mp hf with ⟨b,hb,rfl⟩
    exact mem_primeFactors.mpr ((mem_normalizedFactors_iff' hN).mpr ⟨hv.irr b,hv.norm b,hB b hb⟩)
  calc _ = ∑f ∈ B.map emb,f.totalDegree := by simp [emb]
       _ ≤ _ := (sum_le_sum_of_subset hs).trans (factor_sum hN)

open Classical in
/-- Total for coherent curve-curve sign bounds and incoherent Bézout bounds. Only
weighted divisibility budgets in each direction are needed for mutual partners. -/
theorem sum_corners {I J : Type*} [Fintype I] [Fintype J] (d s : I→ℕ) (e w : J→ℕ)
    (rel : I→J→Prop) (a : I→J→ℕ) (t : ℕ) (hpos : ∀i,0<d i)
    (hrow : ∀i,∑j ∈ univ.filter (fun j => rel i j),e j ≤ t*d i)
    (hcol : ∀j,∑i ∈ univ.filter (fun i => rel i j),d i ≤ t*e j)
    (hco : ∀i j,rel i j → a i j ≤ t*d i*(1+d i+s i+w j))
    (hinc : ∀i j,¬rel i j → a i j ≤ t*t*d i*e j) :
    ∑i,∑j,a i j ≤ t*t*((∑i,d i)*(∑j,e j) + ∑j,e j*w j) +
      t*t*t*∑i,d i*(1+d i+s i) := by
  classical
  let R (i : I) := univ.filter (fun j => rel i j)
  let C (j : J) := univ.filter (fun i => rel i j)
  have hcount (i : I) : (R i).card ≤ t*t := by
    apply Nat.le_of_mul_le_mul_right _ (hpos i)
    calc (R i).card * d i = ∑ _j∈R i,d i := by simp
         _ ≤ ∑ j∈R i,t*e j := sum_le_sum (fun j hj =>
           (single_le_sum (s:=C j) (f:=d) (by simp) (mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hj).2⟩)).trans
             (hcol j))
         _ ≤ t*t*d i := by rw [←mul_sum,mul_assoc]; exact Nat.mul_le_mul_left _ (hrow i)
  have hh (i : I) : (∑j,a i j) ≤ t*t*d i*(∑j,e j) +
      t*t*t*d i*(1+d i+s i) + ∑j∈R i,t*d i*w j := by
    obtain hs := sum_filter_add_sum_filter_not (s:=univ) (p:=rel i) (f:=a i)
    have hc : ∑j∈R i,a i j ≤ (R i).card*(t*d i*(1+d i+s i)) + ∑j∈R i,t*d i*w j := calc
      _ ≤ ∑j∈R i,(t*d i*(1+d i+s i)+t*d i*w j) := sum_le_sum fun j hj => by
        simpa [mul_add] using hco i j (mem_filter.mp hj).2
      _ = _ := by rw [sum_add_distrib]; simp
    have hn : ∑j∈univ.filter (fun j=>¬rel i j),a i j ≤ t*t*d i*(∑j,e j) := calc
      _ ≤ ∑j∈univ.filter (fun j=>¬rel i j),t*t*d i*e j := sum_le_sum fun j hj => hinc i j (mem_filter.mp hj).2
      _ ≤ _ := by rw [mul_sum]; exact sum_le_sum_of_subset (filter_subset ..)
    change (∑j∈R i,a i j)+_=_ at hs
    nlinarith only [hc,hn,hs,Nat.mul_le_mul_right (t*d i*(1+d i+s i)) (hcount i)]
  have hcros : ∑i,∑j∈R i,t*d i*w j ≤ t*t*∑j,e j*w j := by
    simp_rw [R,sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_le_sum (fun j _ => ?_)
    have he : (∑i, if rel i j then t*d i*w j else 0)=t*(∑i∈C j,d i)*w j := by
      rw [mul_sum,sum_mul]; simp [C,sum_filter]
    rw [he]; nlinarith only [Nat.mul_le_mul_right (t*w j) (hcol j)]
  calc
    _ ≤ ∑i,(t*t*d i*(∑j,e j)+t*t*t*d i*(1+d i+s i)+∑j∈R i,t*d i*w j) := sum_le_sum (fun i _ => hh i)
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [←sum_mul, ←mul_sum]
      simp_rw [mul_assoc (t*t*t)]
      rw [←mul_sum]
      nlinarith only [hcros]

section Assembly
variable {ι α β : Type*} (E : Finset ι) (x : ι→α) (y : ι→β) (u : α→Point) (v : β→Point)
    (D : Data α) (G : Data β)

open Classical in
noncomputable def area (i : Option D.factors) (j : Option G.factors) :=
  E.filter fun z => D.home (x z)=i ∧ G.home (y z)=j

noncomputable def trace (i : Option D.factors) (j : Option G.factors) : ℕ :=
  (patterns (area E x y D G i j) (u ∘ x) (v ∘ y) (D.test i) (G.test j)).card

open Classical in
noncomputable def visits := (E.image (fun z => (D.label u (x z),G.label v (y z)))).card

theorem labels_to_traces (P : Finset α) (Q : Finset β) (hx : ∀z∈E,x z∈P) (hy : ∀z∈E,y z∈Q) {t : ℕ}
    (S : Star E x y u v t) :
    visits E x y u v D G ≤ ((D.badSet P u).card+(G.badSet Q v).card)*t +
      ∑i,∑j,trace E x y u v D G i j := by
  classical
  let L (z : ι) := D.label u (x z)
  let R (z : ι) := G.label v (y z)
  let tag (z : ι) := (L z, R z)
  let bl := E.filter fun z => x z ∈ D.badSet P u
  let br := E.filter fun z => y z ∈ G.badSet Q v
  let both (i : Option D.factors) (j : Option G.factors)
      (p : (D.test i).Bits × (G.test j).Bits) : D.Key × G.Key := (.inl ⟨i,p.1⟩,.inl ⟨j,p.2⟩)
  let pool (i : Option D.factors) (j : Option G.factors) :=
    (patterns (area E x y D G i j) (u ∘ x) (v ∘ y) (D.test i) (G.test j)).image (both i j)
  have hsub : E.image tag ⊆ (bl.image tag ∪ br.image tag) ∪ univ.biUnion (fun i => univ.biUnion (pool i)) := by
    rintro z hz; obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    by_cases h1 : x a∈D.badSet P u
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,h1⟩,rfl⟩))
    by_cases h2 : y a∈G.badSet Q v
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,h2⟩,rfl⟩))
    have hL := mt (fun hh => (mem_filter.mpr ⟨hx a ha,hh⟩ : x a∈D.badSet P u)) h1
    have hR := mt (fun hh => (mem_filter.mpr ⟨hy a ha,hh⟩ : y a∈G.badSet Q v)) h2
    refine mem_union_right _ (mem_biUnion.mpr ⟨D.home (x a),mem_univ _,mem_biUnion.mpr
      ⟨G.home (y a),mem_univ _,mem_image.mpr ⟨_,mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,rfl,rfl⟩,rfl⟩,?_⟩⟩⟩)
    simp [both,tag,L,R,Data.label,hL,hR]
  have hl := charge E bl (filter_subset ..) x _ _ (fun _ h => (mem_filter.mp h).2) S.row
  have hr := charge E br (filter_subset ..) y _ _ (fun _ h => (mem_filter.mp h).2) S.col
  have h1 := (card_union_le (bl.image tag) (br.image tag)).trans (Nat.add_le_add card_image_le card_image_le)
  have h2 := card_biUnion_le (s:=univ) (t:=fun i => univ.biUnion (pool i))
  refine (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · exact h1.trans (by rw [add_mul]; omega)
  · exact h2.trans (sum_le_sum (fun i _ => card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))))

end Assembly

private lemma single_row {I : Type*} [Fintype I] (d s : I→ℕ) (q t : ℕ) :
    ∑i,t*d i*(1+d i+s i+q) ≤ t*((∑i,d i)*(1+(∑i,d i)+q) + ∑i,d i*s i) := by
  calc
    _ = ∑i, (t*(d i*(1+d i+q)) + t*(d i*s i)) := by apply sum_congr rfl; intros; ring
    _ ≤ ∑i, (t*(d i*(1+(∑i,d i)+q)) + t*(d i*s i)) := by
      refine sum_le_sum (fun i hi => ?_)
      gcongr; exact single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) hi
    _ = _ := by simp_rw [sum_add_distrib, ←mul_sum, ←sum_mul]; ring

open Classical in
/-- For arbitrary two such rosters, a star with bounded norm and sign traces visits
only linearly many product blocks in the two roster budgets, independent of maximum
block size. -/
theorem visits_le {ι α β : Type*} (E : Finset ι) (x : ι→α) (y : ι→β) (u : α→Point) (v : β→Point)
    {K t : ℕ} (D : Data α) (G : Data β) (P : Finset α) (Q : Finset β)
    (dV : D.Valid P u K) (gV : G.Valid Q v K) (I : Intersections u P) (J : Intersections v Q)
    (hx : ∀z∈E,x z∈P) (hy : ∀z∈E,y z∈Q) (S : Star E x y u v t) :
    visits E x y u v D G ≤ 20*(t+1)^3*(D.potential P u + G.potential Q v) := by
  classical
  let A := area E x y D G
  let T := trace E x y u v D G
  let d (i : D.factors) := i.val.totalDegree
  let e (j : G.factors) := j.val.totalDegree
  let s (i : D.factors) := (D.test (some i)).cost
  let w (j : G.factors) := (G.test (some j)).cost
  let a := (D.test none).cost
  let b := (G.test none).cost
  have hs (i j) : A i j ⊆ E := filter_subset ..
  have hd (i : D.factors) (j) (z) (hz : z∈A (some i) j) : eval (u (x z)) i.val=0 := by
    obtain ⟨hz0,hz1,_⟩ := mem_filter.mp hz
    exact dV.roots i (x z) (mem_filter.mpr ⟨hx z hz0,hz1⟩)
  have he (i) (j : G.factors) (z) (hz : z∈A i (some j)) : eval (v (y z)) j.val=0 := by
    obtain ⟨hz0,_,hz2⟩ := mem_filter.mp hz
    exact gV.roots j (y z) (mem_filter.mpr ⟨hy z hz0,hz2⟩)
  choose N hN hcN hzN using fun i:D.factors => S.toRight i.val (dV.irr i).ne_zero
  choose M hM hcM hzM using fun j:G.factors => S.toLeft j.val (gV.irr j).ne_zero
  let good (i : D.factors) (j : G.factors) := i.val∣M j ∧ j.val∣N i
  have hrow (i : D.factors) : ∑ j∈univ.filter (good i),e j ≤ t*d i :=
    (neighbor_sum G Q v gV (N i) (hN i) _ (fun j hj => (mem_filter.mp hj).2.2)).trans (hcN i)
  have hcol (j : G.factors) : ∑ i∈univ.filter (fun i => good i j),d i ≤ t*e j :=
    (neighbor_sum D P u dV (M j) (hM j) _ (fun i hi => (mem_filter.mp hi).2.1)).trans (hcM j)
  have hGood (i j) (_ : good i j) : T (some i) (some j) ≤ t*d i*(1+d i+s i+w j) :=
    S.signs.left _ (hs ..) i.val (dV.irr i) (hd i (some j)) _ _
  have hBad (i j) (hg : ¬good i j) : T (some i) (some j) ≤ t*t*d i*e j := by
    have hT : T (some i) (some j) ≤ (A (some i) (some j)).card := card_image_le
    refine hT.trans ?_
    by_cases hdiv : i.val∣M j
    · have hn : ¬j.val∣N i := fun hh => hg ⟨hdiv,hh⟩
      have hh := J (gV.irr j) (hN i) hn
      have hle := charge E _ (hs (some i) (some j)) y (Q.filter (fun yy => eval (v yy) j.val=0 ∧ eval (v yy) (N i)=0)) _ (fun z hz => mem_filter.mpr
        ⟨hy z (hs _ _ hz),he _ _ z hz,hzN i z (hs _ _ hz) (hd _ _ z hz)⟩) S.col
      exact hle.trans (by dsimp [d,e]; nlinarith only [Nat.mul_le_mul_right t hh,
        Nat.mul_le_mul_right (j.val.totalDegree*t) (hcN i)])
    · have hh := I (dV.irr i) (hM j) hdiv
      have hle := charge E _ (hs (some i) (some j)) x (P.filter (fun xx => eval (u xx) i.val=0 ∧ eval (u xx) (M j)=0)) _ (fun z hz => mem_filter.mpr
        ⟨hx z (hs _ _ hz),hd _ _ z hz,hzM j z (hs _ _ hz) (he _ _ z hz)⟩) S.row
      exact hle.trans (by dsimp [d,e]; nlinarith only [Nat.mul_le_mul_right t hh,
        Nat.mul_le_mul_right (i.val.totalDegree*t) (hcM j)])
  have hCorners := sum_corners d s e w good (fun i j => T (some i) (some j)) t
    (fun i => deg_pos (dV.irr i)) (fun i => by convert! hrow i) (fun j => by convert! hcol j) hGood hBad
  have hPlane : T none none ≤ t*(1+a+b)^2 := S.signs.plane _ (hs ..) _ _
  have hLeft : ∑i,T (some i) none ≤ t*((∑i,d i)*(1+(∑i,d i)+b)+∑i,d i*s i) :=
    (sum_le_sum (fun i _ => S.signs.left _ (hs ..) i.val (dV.irr i) (hd i none) (D.test (some i)) (G.test none))).trans
      (single_row d s b t)
  have hRight : ∑j,T none (some j) ≤ t*((∑j,e j)*(1+(∑j,e j)+a)+∑j,e j*w j) := by
    refine (sum_le_sum (fun j _ => ?_)).trans (single_row e w a t)
    exact (S.signs.right _ (hs none (some j)) j.val (gV.irr j) (he none j) (D.test none) (G.test (some j))).trans
      (by change t*e j*(1+e j+a+w j) ≤ _; apply Nat.mul_le_mul_left; omega)
  have hsplit := labels_to_traces E x y u v D G P Q hx hy S
  change visits .. ≤ _ + ∑i,∑j,T i j at hsplit
  simp_rw [Fintype.sum_option] at hsplit
  rw [sum_add_distrib] at hsplit
  have hrows : (∑i,d i*(1+d i+s i)) ≤ (∑i,d i)*(1+∑i,d i)+∑i,d i*s i := by
    simpa using single_row d s 0 1
  have hr := Nat.mul_le_mul_left (t*t*t) hrows
  have htot := Nat.add_le_add (Nat.add_le_add hPlane hLeft) (Nat.add_le_add hRight hCorners)
  let Dd := D.degSum
  let Ee := G.degSum
  let V := D.localSum
  let W := G.localSum
  change T none none + (∑i,T (some i) none) + ((∑j,T none (some j)) + ∑i,∑j,T (some i) (some j)) ≤
    _ at htot
  have hraw : visits E x y u v D G ≤ ((D.badSet P u).card+(G.badSet Q v).card)*t +
      (t*(1+a+b)^2 + t*(Dd*(1+Dd+b)+V) + t*(Ee*(1+Ee+a)+W) +
      (t*t*(Dd*Ee+W) + t*t*t*(Dd*(1+Dd)+V))) := by
    change t*t*t*_ ≤ t*t*t*(Dd*(1+Dd)+V) at hr
    change _ ≤ t*(1+a+b)^2+t*(Dd*(1+Dd+b)+V)+(t*(Ee*(1+Ee+a)+W) + (t*t*(Dd*Ee+W)+_)) at htot
    omega
  let pp := D.potential P u+G.potential Q v
  let l := 1+Dd+a
  let k := 1+Ee+b
  have hpp : l^2 + k^2 + V+W + ((D.badSet P u).card+(G.badSet Q v).card) ≤ pp := by
    dsimp [pp,l,k,Dd,Ee,V,W,Data.potential,a,b]; omega
  have hlk : l*k ≤ pp := by nlinarith only [two_mul_le_add_sq l k,hpp]
  have hs2 : (l+k)^2 ≤ 2*pp := by nlinarith only [hpp,add_sq_le (a:=l) (b:=k)]
  have h1 : (1+a+b)^2 ≤ 2*pp := (Nat.pow_le_pow_left (by dsimp [l,k]; omega) 2).trans hs2
  have h2 : Dd*(1+Dd+b)+V ≤ 3*pp := by
    have := Nat.mul_le_mul (show Dd≤l by dsimp [l]; omega) (show 1+Dd+b ≤ l+k by dsimp [l,k]; omega)
    nlinarith only [this,hs2,hpp]
  have h3 : Ee*(1+Ee+a)+W ≤ 3*pp := by
    have := Nat.mul_le_mul (show Ee≤k by dsimp [k]; omega) (show 1+Ee+a ≤ l+k by dsimp [l,k]; omega)
    nlinarith only [this,hs2,hpp]
  have h4 : Dd*Ee+W ≤ 2*pp := by
    have := Nat.mul_le_mul (show Dd≤l by dsimp [l]; omega) (show Ee≤k by dsimp [k]; omega)
    omega
  have h5 : Dd*(1+Dd)+V ≤ pp := by
    have := Nat.mul_le_mul (show Dd≤l by dsimp [l]; omega) (show 1+Dd≤l by dsimp [l]; omega)
    nlinarith only [this,hpp]
  have h6 : (D.badSet P u).card+(G.badSet Q v).card ≤ pp := by omega
  have h7 : 9*t + 2*t*t + t*t*t ≤ 20*(t+1)^3 := by nlinarith [Nat.zero_le (t*t*t)]
  exact hraw.trans (by change _ ≤ 20*(t+1)^3*pp
                       nlinarith only [Nat.mul_le_mul_right pp h7,Nat.mul_le_mul_right t h6, Nat.mul_le_mul_left t h1,
                         Nat.mul_le_mul_left t h2, Nat.mul_le_mul_left t h3,
                         Nat.mul_le_mul_left (t*t) h4,Nat.mul_le_mul_left (t*t*t) h5])

universe u₁ u₂ u₃

open Classical in
/-- Main partition theorem. The two partitions are chosen **before** the star, and
work simultaneously for all finite marked correspondences admitting the same sign/norm
complexity bound `t`. Costs are independent of the block width `K` and of owner count. -/
theorem uniform_partition {α : Type u₁} {β : Type u₂} (P : Finset α) (Q : Finset β)
    (u : α→Point) (v : β→Point) (cutA : Bisector α) (cutB : Bisector β)
    (I : Intersections u P) (J : Intersections v Q) (K n : ℕ) (hK : 0<K)
    (hP : P.card ≤ n) (hQ : Q.card ≤ n) :
    ∃ (D : Data α) (G : Data β),
      (∀ i,(P.filter (fun a => D.label u a=i)).card ≤ K) ∧
      (∀ j,(Q.filter (fun b => G.label v b=j)).card ≤ K) ∧
      (P.image (D.label u)).card ≤ 4000*(n/K+1) ∧
      (Q.image (G.label v)).card ≤ 4000*(n/K+1) ∧
      ∀ {ι : Type u₃} (E : Finset ι) (x : ι→α) (y : ι→β),
        (∀z∈E,x z∈P) → (∀z∈E,y z∈Q) → ∀ t,Star E x y u v t →
        visits E x y u v D G ≤ (160000*(t+1)^3)*(n/K+1) := by
  classical
  obtain ⟨D,hD,hDa⟩ := FoldRoster.partition cutA P u I hK
  obtain ⟨G,hG,hGa⟩ := FoldRoster.partition cutB Q v J hK
  have hh : D.potential P u ≤ 4000*(n/K+1) :=
    hDa.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hP) 1))
  have hg : G.potential Q v ≤ 4000*(n/K+1) :=
    hGa.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hQ) 1))
  refine ⟨D,G,D.label_small P u hK hD,G.label_small Q v hK hG,(D.label_count P u).trans hh,
    (G.label_count Q v).trans hg,fun E x y hx hy t S => ?_⟩
  apply (visits_le _ _ _ _ _ D G P Q hD hG I J hx hy S).trans
  nlinarith only [Nat.mul_le_mul_left (20*(t+1)^3) (Nat.add_le_add hh hg)]

end Erdos104.FoldVisits
