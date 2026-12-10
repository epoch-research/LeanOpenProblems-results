import Submission.FoldPartition

/-! # Disjoint finite normal-factor rosters for plane partitions

The bulk polynomial zero set is allocated to its normalized irreducible factors.
Each component is cut by its own nonmultiple test bank; the residual zeros receive
singleton codes. We keep the sum of *degree-weighted* local complexities, not the
square of total degree across all local tests. -/

namespace Erdos104.FoldRoster
open Finset MvPolynomial UniqueFactorizationMonoid FoldPartition
open scoped BigOperators

noncomputable scoped instance : StrongNormalizationMonoid Poly :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

structure Bank where
  n : ℕ
  Q : Fin n → Poly

abbrev Bank.Bits (T : Bank) := Fin T.n → Bool

def Bank.cost (T : Bank) := ∑i,(T.Q i).totalDegree

open Classical in
noncomputable def Bank.bits (T : Bank) (x : Point) : T.Bits := fun i => decide (0<eval x (T.Q i))

def Bank.bad (T : Bank) (x : Point) := ∃ i, eval x (T.Q i)=0

open Classical in
/-- The unconditional plane-Bézout input on point locations. For injective labels
this is the exact finite bivariate intersection bound; no algebraic genericity applies. -/
def Intersections {α : Type*} (u : α→Point) (P : Finset α) : Prop := ∀ {p q : Poly},
    Irreducible p → q ≠ 0 → ¬p ∣ q →
      (P.filter fun a => eval (u a) p=0 ∧ eval (u a) q=0).card ≤ p.totalDegree*q.totalDegree

theorem deg_pos {p : Poly} (h : Irreducible p) : 0<p.totalDegree := by
  by_contra! hd
  have hf := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
  apply h.not_isUnit; rw [hf]
  apply IsUnit.map
  apply (isUnit_iff_ne_zero).mpr
  exact fun hc => h.ne_zero (by rw [hf,hc,map_zero])

/-- Distinct normalized factors of *any* nonzero polynomial, counted with total degree
weight, cost at most the total degree. Also used on norm-test polynomials. -/
theorem factor_sum {p : Poly} (hp : p≠0) :
    ∑ f ∈ primeFactors p, f.totalDegree ≤ p.totalDegree := by
  classical
  have hdeg (T : Finset Poly) (hT : ∀ q ∈ T,q≠0) :
      (∏ q ∈ T,q).totalDegree = ∑q ∈ T,q.totalDegree := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih =>
      have ht : ∀a∈T,a≠0 := fun _ h => hT _ (mem_insert_of_mem h)
      rw [prod_insert hq, sum_insert hq, totalDegree_mul_of_isDomain (hT _ (mem_insert_self ..))
        (prod_ne_zero_iff.mpr ht), ih ht]
  have hv := totalDegree_le_of_dvd_of_isDomain (radical_dvd_self (a:=p)) hp
  unfold radical at hv
  simpa [id_def,hdeg _ (fun _ hf => (irreducible_of_normalized_factor _ (mem_primeFactors.mp hf)).ne_zero)] using hv

theorem eval_factor {P : Poly} (hp : P≠0) (u : Point) (hu : eval u P=0) :
    ∃ f ∈ primeFactors P,eval u f=0 := by
  classical
  obtain ⟨n,hn⟩ := exists_dvd_radical_self_pow hp
  have ha := map_dvd (eval u) hn
  rw [hu,zero_dvd_iff,map_pow] at ha
  have hrad : eval u (radical P)=0 := by_contra fun h => pow_ne_zero n h ha
  simpa [radical,id_def,prod_eq_zero_iff] using hrad

/-- The root bank, normalized carrier roster and one bank per carrier. Actual points
at intersections are assigned to only one carrier by `home`. -/
structure Data (α : Type*) where
  factors : Finset Poly
  home : α → Option factors
  test : Option factors → Bank

namespace Data
variable {α : Type*} (D : Data α)

abbrev Key := (Σ c : Option D.factors,(D.test c).Bits) ⊕ α

open Classical in
noncomputable def label (u : α→Point) (x : α) : D.Key :=
  let c := D.home x
  if (D.test c).bad (u x) then .inr x else .inl ⟨c,(D.test c).bits (u x)⟩

noncomputable def badSet (P : Finset α) (u : α→Point) : Finset α := by
  classical exact P.filter fun a => (D.test (D.home a)).bad (u a)

noncomputable def slab (P : Finset α) (c : Option D.factors) : Finset α := by
  classical exact P.filter fun a => D.home a=c

def degSum := ∑ b : D.factors,b.val.totalDegree

def localSum := ∑ b : D.factors,b.val.totalDegree*(D.test (some b)).cost

noncomputable def potential (P : Finset α) (u : α→Point) := (1+D.degSum+(D.test none).cost)^2 + D.localSum +
    (D.badSet P u).card + ∑ c : Option D.factors,2^(D.test c).n

structure Valid (P : Finset α) (u : α→Point) (K : ℕ) : Prop where
  irr : ∀ b : D.factors, Irreducible b.val
  norm : ∀ b : D.factors, normalize b.val=b.val
  roots : ∀ b : D.factors, ∀ x ∈ D.slab P (some b),eval (u x) b.val=0
  small : ∀ c e,(cell (D.slab P c) u (D.test c).Q e).card ≤ K

theorem label_small (P : Finset α) (u : α→Point) {K : ℕ} (hK : 0<K) (h : D.Valid P u K)
    (j : D.Key) : letI := Classical.propDecidable
      (P.filter fun a => D.label u a=j).card ≤ K := by
  classical
  cases j with
  | inr a =>
    have hs (b : α) (hb : D.label u b=.inr a) : b=a := by
      unfold label at hb; dsimp only at hb; split at hb <;> simp_all
    exact (card_le_one.mpr (fun _ hb _ hc =>
      (hs _ (mem_filter.mp hb).2).trans (hs _ (mem_filter.mp hc).2).symm)).trans hK
  | inl ce =>
    rcases ce with ⟨c,e⟩
    refine (card_le_card ?_).trans (h.small c e)
    intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    have h1 : D.home x=c := by
      unfold label at hc; dsimp only at hc
      split at hc <;> simp_all
    have h2 : code u (D.test c).Q x = .inl e := by
      unfold label at hc; dsimp only at hc; rw [h1] at hc
      unfold code; split at hc
      · contradiction
      · rename_i hbad
        unfold Bank.bad at hbad
        rw [if_neg hbad, Sum.inl.injEq]; change (D.test c).bits (u x)=e
        simpa using hc
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h1⟩,(code_inl ..).mp h2⟩

open Classical in
theorem label_count (P : Finset α) (u : α→Point) :
    (P.image (D.label u)).card ≤ D.potential P u := by
  classical
  have h : P.image (D.label u) ⊆ univ.image Sum.inl ∪ (D.badSet P u).image Sum.inr := by
    intro y hy; rcases mem_image.mp hy with ⟨x,hx,rfl⟩
    unfold label; dsimp only; split
    · rename_i hz; exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨_, mem_univ _,rfl⟩)
  have ha := (card_le_card h).trans (card_union_le ..)
  have h1 := card_image_le (s:=univ (α:=Σ c:Option D.factors,(D.test c).Bits)) (f:=Sum.inl (β:=α))
  have h2 := card_image_le (s:=D.badSet P u) (f:=Sum.inr (α:=Σ c:Option D.factors,(D.test c).Bits))
  simp only [card_univ, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h1
  unfold potential; omega

end Data
private theorem eq_four (n : ℕ) : (4^n : ℕ)=2^n*2^n := by simpa using mul_pow (2:ℕ) 2 n
private theorem pow_twice (n : ℕ) : (2^(2*n) : ℕ)=4^n := by rw [pow_mul]; rfl

/-- Elementary sum-of-floors bound, including zero-size slabs. -/
theorem sum_floor {I : Type*} [Fintype I] (m : I→ℕ) {K : ℕ} (hK : 0<K) :
    ∑ i,m i/K ≤ (∑i,m i)/K := by
  rw [Nat.le_div_iff_mul_le hK, sum_mul]
  exact sum_le_sum (fun i _ => Nat.div_mul_le_self _ _)

theorem square_sum {I : Type*} [Fintype I] (d : I→ℕ) : ∑ i,d i*d i ≤ (∑ i,d i)*(∑i,d i) := by
  rw [sum_mul]
  exact sum_le_sum (fun i hi => Nat.mul_le_mul_left _ (single_le_sum (f:=d) (by simp) hi))

/-- Bundle the two partition cuts into one finite roster with a *linear* total budget.
Mere finite density of the labels on a single curve is not assumed. -/
theorem partition {α : Type*} (cut : Bisector α) (P : Finset α) (u : α→Point)
    (inter : Intersections u P) {K : ℕ} (hK : 0<K) :
    ∃ D : Data α, D.Valid P u K ∧ D.potential P u ≤ 4000*(P.card/K+1) := by
  classical
  obtain ⟨r,Q,hRounds,hQ,hCost,hCell⟩ := bulk cut P u hK
  let Y := ∏ i,Q i
  have hY : Y≠0 := prod_ne_zero_iff.mpr fun i _ => hQ i
  let B := primeFactors Y
  let d (b : B) := b.val.totalDegree
  have hb (b : B) := (mem_normalizedFactors_iff' hY).mp (mem_primeFactors.mp b.property)
  have hdpos (b : B) : 0<d b := deg_pos (hb b).1
  let o (x : α) : Option B := if h:∃ b : B,eval (u x) b.val=0 then some h.choose else none
  have hon {x : α} {b : B} (h : o x=some b) : eval (u x) b.val=0 := by
    dsimp [o] at h; split at h
    · rename_i hex; cases Option.some_injective _ h; exact hex.choose_spec
    · contradiction
  have hoff {x : α} (h : o x=none) (i : Fin (2*r)) : eval (u x) (Q i)≠0 := by
    intro hz
    have hYY : eval (u x) Y=0 := by
      rw [show Y=∏ j,Q j from rfl,map_prod,prod_eq_zero_iff]; exact ⟨i,mem_univ _,hz⟩
    obtain ⟨g,hg,he⟩ := eval_factor hY _ hYY
    simp [o] at h
    exact h g hg he
  let X (c : Option B) := P.filter fun x => o x=c
  choose t W ht hW hcW hsm using fun b : B => on_carrier cut (X (some b)) u b.val (hdpos b) hK
  let main : Bank := ⟨2*r,Q⟩
  let sub (b : B) : Bank := ⟨2*t b,W b⟩
  let D : Data α := ⟨B,o, fun c => c.elim main sub⟩
  have hsl (c : Option B) : D.slab P c = X c := rfl
  have hValid : D.Valid P u K := by
    refine ⟨fun b => (hb b).1, fun b => (hb b).2.1, ?_, ?_⟩
    · intro b x hx; exact hon (mem_filter.mp hx).2
    · intro c e; cases c with
      | some b => exact hsm b e
      | none =>
        refine (card_le_card ?_).trans (hCell e)
        intro x hx; obtain ⟨hx,hpos⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hpos⟩
  refine ⟨D,hValid,?_⟩
  let M := P.card/K+1
  let R := (2^r : ℕ)
  change 4^r ≤ 4*M at hRounds
  have hfac : ∑ b,d b ≤ 6*R := calc
    _ = ∑ b ∈ B,b.totalDegree := sum_coe_sort B totalDegree
    _ ≤ Y.totalDegree := factor_sum hY
    _ ≤ ∑i,(Q i).totalDegree := totalDegree_finsetProd ..
    _ ≤ 6*R := hCost
  have hcard : Fintype.card B ≤ ∑b,d b := by
    simpa using sum_le_sum (s:=univ) (fun (b:B) _ => (show 1 ≤ d b from hdpos b))
  have hR : R*R ≤ 4*M := by simpa [R,←eq_four] using hRounds
  have hRP : 0<R := Nat.pow_pos (by decide)
  have hdim : Fintype.card B ≤ 24*M := by nlinarith
  have hcost2 : (1+D.degSum+(D.test none).cost)^2 ≤ 676*M := by
    change (1+(∑b,d b)+main.cost)^2 ≤ _
    have hstep : 1+(∑b,d b)+main.cost ≤ 13*R := by
      change 1+(∑b,d b)+(∑i,(Q i).totalDegree) ≤ 13*R
      change (∑i,(Q i).totalDegree) ≤ 6*R at hCost
      omega
    nlinarith only [Nat.mul_self_le_mul_self hstep,hR]
  have hXs : (∑ b,#(X (some b))) ≤ P.card := by
    have hh := card_eq_sum_card_fiberwise (s:=P) (t:=univ) (f:=o) (fun _ _ => mem_univ _)
    change P.card = ∑ c, (X c).card at hh
    rw [Fintype.sum_option] at hh; omega
  have hsumT : (∑ b, 4^t b) ≤ 100*M := by
    calc
      _ ≤ ∑ b,4*(#(X (some b))/K+1) := sum_le_sum fun b _ => ht b
      _ = 4*((∑ b,#(X (some b))/K)+Fintype.card B) := by rw [←mul_sum]; simp [sum_add_distrib]
      _ ≤ 100*M := by
        have hh := (sum_floor (fun b:B=>#(X (some b))) hK).trans (Nat.div_le_div_right hXs)
        change _ ≤ 100*(P.card/K+1); dsimp [M] at hdim; omega
  have hwcost : D.localSum ≤ 932*M := by
    have hsq := square_sum d
    have hss : (∑ b,d b*d b) ≤ 144*M := by
      nlinarith only [hsq,Nat.mul_self_le_mul_self hfac,hR]
    change ∑ b, d b*(sub b).cost ≤ _
    calc
      _ ≤ ∑ b,(3*(d b*d b)+5*4^t b) := sum_le_sum fun b _ => by
        have hh := hcW b
        change d b*(sub b).cost ≤ 6*d b*2^(t b)+2*4^t b at hh
        rw [eq_four] at hh ⊢
        rcases le_total (d b) (2^t b) with h | h
        · nlinarith [Nat.mul_le_mul_right (d b) h, Nat.mul_le_mul_right (2^t b) h,
            Nat.sub_add_cancel h, Nat.zero_le ((2^t b-d b)^2)]
        · nlinarith [Nat.sub_add_cancel h, Nat.zero_le ((d b-2^t b)^2)]
      _ ≤ _ := by rw [sum_add_distrib, ←mul_sum, ←mul_sum]; omega
  have hExc (c : Option B) :
      ((D.badSet P u).filter (fun x => o x=c)).card ≤ c.elim 0 (fun b => d b*(sub b).cost) := by
    cases c with
    | none =>
      apply Nat.le_of_eq
      apply card_eq_zero.mpr; apply eq_empty_of_forall_notMem
      intro x hx; obtain ⟨hx,ho⟩ := mem_filter.mp hx
      obtain ⟨_,hbad⟩ := mem_filter.mp hx
      change (D.test (o x)).bad (u x) at hbad
      rw [ho] at hbad
      obtain ⟨i,hi⟩ := hbad
      exact hoff ho i hi
    | some b =>
      have hZ : (D.badSet P u).filter (fun x => o x=some b) ⊆
          zeros (X (some b)) u (W b) := by
        intro x hx
        obtain ⟨hx,ho⟩ := mem_filter.mp hx
        obtain ⟨hx,hbad⟩ := mem_filter.mp hx
        change (D.test (o x)).bad (u x) at hbad
        rw [ho] at hbad
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,ho⟩,hbad⟩
      refine (card_le_card hZ).trans (zeros_le _ _ _ _ (fun i => ?_))
      have hbi := hW b i
      refine (card_le_card ?_).trans (inter (hb b).1 (fun hz => hbi (hz ▸ dvd_zero b.val)) hbi)
      intro x hx; rcases mem_filter.mp hx with ⟨hx,he⟩
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hon (mem_filter.mp hx).2,he⟩
  have htotalExc : (D.badSet P u).card ≤ D.localSum := by
    rw [card_eq_sum_card_fiberwise (t:=univ) (f:=o) (fun _ _ => mem_univ _)]
    exact (sum_le_sum fun c _ => hExc c).trans (by rw [Fintype.sum_option]; change 0+_≤_; simp only [zero_add]; exact le_rfl)
  have hcodes : (∑ c:Option D.factors,2^(D.test c).n) ≤ 104*M := by
    rw [Fintype.sum_option]
    change 2^(2*r)+∑b,2^(2*t b) ≤ _
    simp_rw [pow_twice]; omega
  unfold Data.potential; change _ ≤ 4000*M; omega

end Erdos104.FoldRoster
