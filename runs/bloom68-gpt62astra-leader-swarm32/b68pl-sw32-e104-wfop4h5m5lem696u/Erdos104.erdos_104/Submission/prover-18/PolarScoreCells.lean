import Submission.PolarScores
import Submission.SlopeCut

/-! # Dense local blocks or sparse control fibers in mixed scalar charts -/

open Finset Polynomial
attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq
noncomputable section

namespace Erdos104.PolarScores

variable {ι E A B C X Y : Type*}

/-- When local pair volumes all cost `≤K m`, each marginal actually has
`square ≤ d K² m`: multiply the two marginal volumes containing it and use
the opposite volume as a lower bound for `m/d`. -/
private theorem square_of_products (a b c m d K : ℕ) (hm : 0 < m)
    (h₁ : a*b ≤ K*m) (h₂ : a*c ≤ K*m) (h₃ : m ≤ d*(b*c)) :
    a^2 ≤ d*K^2*m := by
  have hh := Nat.mul_le_mul h₁ h₂
  refine Nat.le_of_mul_le_mul_right ?_ hm
  calc
    a^2*m ≤ a^2*(d*(b*c)) := Nat.mul_le_mul_left _ h₃
    _ = d*((a*b)*(a*c)) := by ring
    _ ≤ d*((K*m)*(K*m)) := Nat.mul_le_mul_left _ hh
    _ = (d*K^2*m)*m := by ring

/-- A fully finitary concentration inequality for three local pair budgets.
At some heavy position of relative density uniform in `h` there are `>h²`
actual marks, or at least half the marks have a small test-label fiber. -/
theorem alternative (S : Finset ι) (a b c m : ι → ℕ) {L d j n h : ℕ}
    (hvol : ∑ p∈S, (a p*b p + c p*a p + c p*b p) ≤ L*n^2)
    (hab : ∀p∈S, m p ≤ d*(a p*b p)) (hbc : ∀p∈S, m p ≤ d*(b p*c p))
    (hac : ∀p∈S, m p ≤ d*(a p*c p)) (hd : n^2 ≤ j*∑ p∈S,m p) :
    let K := 2*(L*j+1)
    let D := d*K^2
    (∃ p∈S, h^2 < m p ∧ max (a p) (max (b p) (c p)) ^ 2 ≤ D*m p) ∨
      (∑ p∈S,m p) ≤ 2 * ∑ p∈S.filter (fun p => c p ≤ (d+1)*K*h),m p := by
  classical
  let K := 2*(L*j+1)
  let D := d*K^2
  change (∃ p∈S, h^2 < m p ∧ max (a p) (max (b p) (c p)) ^ 2 ≤ D*m p) ∨ _
  let T (p : ι) := a p*b p + c p*a p + c p*b p
  let bad := S.filter (fun p => K*m p < T p)
  let good := S.filter (fun p => ¬ K*m p < T p)
  have hz : ∑ p∈bad,m p + ∑ p∈good,m p = ∑ p∈S,m p := sum_filter_add_sum_filter_not ..
  have hb : K * ∑p∈bad,m p ≤ L*j*(∑p∈S,m p) := by calc
    K * ∑p∈bad,m p = ∑p∈bad,K*m p := mul_sum ..
    _ ≤ ∑p∈bad,T p := sum_le_sum (fun p hp => (mem_filter.mp hp).2.le)
    _ ≤ ∑p∈S,T p := sum_le_sum_of_subset (filter_subset ..)
    _ ≤ L*n^2 := hvol
    _ ≤ L*(j * ∑p∈S,m p) := Nat.mul_le_mul_left _ hd
    _ = _ := by ring
  have hgood : ∑p∈S,m p ≤ 2*∑p∈good,m p := by
    by_contra! hbad
    have hba : ∑p∈good,m p < ∑p∈bad,m p := by omega
    have hstrict (r : ℕ) : 0 < ∑p∈bad,m p →
        r*(∑p∈bad,m p+∑p∈good,m p)<(2*(r+1))*(∑p∈bad,m p) := by
      intro hpos; nlinarith only [Nat.mul_le_mul_left r hba.le,hpos]
    rw [←hz] at hb
    exact (hstrict _ (Nat.zero_lt_of_lt hba)).not_ge hb
  by_cases hlarge : ∃ p∈good,h^2 < m p
  · obtain ⟨p,hp,hm⟩ := hlarge
    have hs := (mem_filter.mp hp).1; have ht := le_of_not_gt (mem_filter.mp hp).2
    change a p*b p + c p*a p + c p*b p ≤ K*m p at ht
    have h1 : a p*b p ≤ K*m p := by omega
    have h2 : a p*c p ≤ K*m p := by rw [mul_comm]; omega
    have h3 : b p*c p ≤ K*m p := by rw [mul_comm]; omega
    have hmax (a b c m : ℕ) (h : 0 < m) (hab : a*b≤K*m) (hac : a*c≤K*m) (hbc : b*c≤K*m)
        (h₂ : m≤d*(b*c)) (h₃ : m≤d*(a*c)) (h₄ : m≤d*(a*b)) : max a (max b c)^2≤D*m := by
      have ha := square_of_products _ _ _ _ _ _ h hab hac h₂
      have hb := square_of_products b a c m d K h (by simpa only [mul_comm] using hab) hbc h₃
      have hc := square_of_products c a b m d K h (by simpa only [mul_comm] using hac) (by simpa only [mul_comm] using hbc) h₄
      rcases le_total b c with h|h <;> simp only [max_eq_right h,max_eq_left h]
      · rcases le_total a c with h|h <;> simp only [max_eq_right h,max_eq_left h] <;> assumption
      · rcases le_total a b with h|h <;> simp only [max_eq_right h,max_eq_left h] <;> assumption
    exact Or.inl ⟨p,hs,hm,hmax _ _ _ _ (Nat.zero_lt_of_lt hm) h1 h2 h3 (hbc p hs) (hac p hs) (hab p hs)⟩
  · right; apply hgood.trans; apply Nat.mul_le_mul_left
    change ∑p∈S.filter (fun p => ¬ K*m p < T p), m p ≤ ∑p∈S.filter (fun p => c p ≤ (d+1)*K*h),m p
    rw [sum_filter,sum_filter]; apply sum_le_sum; intro p hs
    by_cases hp : ¬ K*m p < T p
    · rw [if_pos hp]
      have hm : m p ≤ h^2 := le_of_not_gt (fun hm => hlarge ⟨p,mem_filter.mpr ⟨hs,hp⟩,hm⟩)
      by_cases hz : m p=0
      · simp [hz]
      change ¬ K*m p < a p*b p + c p*a p + c p*b p at hp
      have h1 : c p*a p ≤ K*m p := by omega
      have h2 : c p*b p ≤ K*m p := by omega
      have hc := square_of_products _ _ _ _ _ _ (Nat.pos_of_ne_zero hz) h1 h2 (hab p hs)
      have hh : (c p)^2 ≤ ((d+1)*K*h)^2 := hc.trans <| calc
        d*K^2 * m p ≤ d*K^2*h^2 := Nat.mul_le_mul_left _ hm
        _ ≤ ((d+1)*K*h)^2 := by nlinarith only
      have h' : c p ≤ (d+1)*K*h := by exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hh
      rw [if_pos h']
    · simp [hp]

/-- Original two-role codegree, retained under all restrictions below. -/
def Cap (S : Finset E) (a : E→A) (b : E→B) (d : ℕ) : Prop :=
  ∀ i j,(S.filter (fun e => a e=i ∧ b e=j)).card ≤ d

private lemma bounded_fiber (S U : Finset E) (hs : U ⊆ S) (a : E→A) (b:E→B)
    {d : ℕ} (cap : Cap S a b d) {P : Finset A} {Q : Finset B}
    (hp : ∀u∈U,a u∈P) (hq : ∀u∈U,b u∈Q) : U.card ≤ d*(P.card*Q.card) := by
  classical
  let f (e:E) := (a e,b e)
  have ht (u) (hu:u∈U) : f u ∈ P×ˢQ := mem_product.mpr ⟨hp u hu,hq u hu⟩
  calc U.card = ∑ i∈P×ˢQ,(U.filter (fun e=> f e=i)).card := card_eq_sum_card_fiberwise ht
       _ ≤ ∑ _∈P×ˢQ,d := by
         apply sum_le_sum; intro q _
         apply le_trans _ (cap q.1 q.2); apply card_le_card
         intro e he; obtain ⟨he,h⟩ := mem_filter.mp he
         exact mem_filter.mpr ⟨hs he,congrArg Prod.fst h,congrArg Prod.snd h⟩
       _ = _ := by simp [mul_comm d]

private theorem pair_vol (P : Finset ι) (U : Finset A) (V : Finset B)
    (I : ι→A→Prop) (J : ι→B→Prop) (s : ℕ)
    (test : ∀ u∈U,∀ v∈V,(P.filter (fun p=> I p u ∧ J p v)).card ≤ s) :
    ∑ p∈P, (U.filter (I p)).card*(V.filter (J p)).card ≤ s*(U.card*V.card) := by
  classical
  let R (p:ι) (c:A×B) := I p c.1 ∧ J p c.2
  have hp (p:ι) : (U.filter (I p)) ×ˢ (V.filter (J p)) = bipartiteAbove R (U×ˢV) p := by
    ext q; simp only [mem_product,mem_filter,mem_bipartiteAbove,R]; tauto
  calc
    _ = ∑ p∈P,(bipartiteAbove R (U×ˢV) p).card := by simp_rw [←hp,card_product]
    _ = ∑ i∈U×ˢV,(bipartiteBelow R P i).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _∈U×ˢV,s := by
      apply sum_le_sum; intro i hi; obtain ⟨h1,h2⟩ := mem_product.mp hi
      exact test i.1 h1 i.2 h2
    _ = _ := by simp [mul_comm s]

/-- Maximum number of actual labels among the three retained role lists. -/
def width (M : Finset E) (a : E→A) (b:E→B) (c:E→C) :=
  max (M.image a).card (max (M.image b).card (M.image c).card)

def peakCoeff (j:ℕ) := 2*(7*(4*j)+1)

def peakDensity (j d : ℕ) := d*(peakCoeff j)^2

def testBound (j d h : ℕ) := (d+1)*peakCoeff j*h

variable {k : Type*} [Field k]

/-- Actual finite concentration alternatives, with all position and level
fibers on the original indexing sets. `c` is the *test*, and `a,b` the
two scalar-score roles. `peakDensity` is uniform in the cutoff `h`. -/
def Choice (S : Finset E) (a : E→A) (b : E→B) (c : E→C) (x:C→k) (v:E→k)
    (j d h : ℕ) : Prop :=
  ∃ M⊆S,
    (h^2 < M.card ∧ (width M a b c)^2 ≤ peakDensity j d * M.card ∧
      ∃p:k×k,∀e∈M,(x (c e),v e)=p) ∨
    (S.card ≤ 8*M.card ∧ ∀e∈M,((S.image c).filter (fun i=> x i=x (c e))).card ≤ testBound j d h)

private theorem graph_vert {F : A→X→Y} {x : C→X} (P : Finset (X×Y)) (z:C) (u : A) :
    (P.filter (fun p => x z = p.1 ∧ F u p.1 = p.2)).card ≤ 1 := by
  apply card_le_one.mpr; intro l hl r hr
  obtain ⟨hl,l1,l2⟩ := mem_filter.mp hl; obtain ⟨hr,r1,r2⟩ := mem_filter.mp hr
  exact Prod.ext (l1.symm.trans r1) (by rw [←l2,←r2,←l1,←r1])

private theorem graph_cross (P : Finset (k×k)) {r t : Record k} (hrt : r≠t) :
    (P.filter (fun p=>r.value p.1=p.2 ∧ t.value p.1=p.2)).card ≤ 5 := by
  classical
  let R := P.filter (fun p=>r.value p.1=p.2 ∧ t.value p.1=p.2)
  have hi : Set.InjOn (Prod.fst : k×k→k) (R : Set (k×k)) := by
    intro u hu v hv h; exact Prod.ext h ((mem_filter.mp hu).2.1.symm.trans ((congrArg r.value h).trans (mem_filter.mp hv).2.1))
  rw [←show (R.image Prod.fst).card=R.card from card_image_of_injOn hi]
  apply Record.crossings hrt
  intro x hx; obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hu).2.1.trans (mem_filter.mp hu).2.2.symm

/-- All genuine nonidentical scalar records give a macro position or dense
bounded test multiplicity. No assumptions on *off-mark* coincidences or poles. -/
theorem cells (S : Finset E) (a:E→A) (b:E→B) (c:E→C) (r:A→Record k) (s:B→Record k)
    (x:C→k) (v:E→k) {n d j : ℕ} (h : ℕ)
    (hn : width S a b c ≤ n) (rich : n^2 ≤ j*S.card)
    (ab : Cap S a b d) (bc : Cap S b c d) (ac : Cap S a c d)
    (hit : ∀e∈S, (r (a e)).value (x (c e))=v e ∧ (s (b e)).value (x (c e))=v e ∧ r (a e)≠s (b e)) :
    Choice S a b c x v j d h := by
  classical
  have htag := fun e he => (hit e he).2.2
  obtain ⟨N,hNS,hsize,hsep⟩ := PrefixRosters.orient S (r∘a) (s∘b) htag
  let pos (e:E) := (x (c e),v e)
  let P := N.image pos
  let U := N.image a
  let V := N.image b
  let W := S.image c
  let I (p:k×k) (i:A) := (r i).value p.1=p.2
  let J (p:k×k) (i:B) := (s i).value p.1=p.2
  let K (p:k×k) (i:C) := x i = p.1
  let F (p:k×k) := N.filter (fun e => pos e=p)
  let u p := (U.filter (I p)).card
  let v' p := (V.filter (J p)).card
  let w p := (W.filter (K p)).card
  let m p := (F p).card
  have hA := (max_le_iff.mp hn).1
  have hB := (max_le_iff.mp (max_le_iff.mp hn).2).1
  have hC := (max_le_iff.mp (max_le_iff.mp hn).2).2
  have hU : U.card ≤ n := (card_le_card (image_subset_image hNS)).trans hA
  have hV : V.card ≤ n := (card_le_card (image_subset_image hNS)).trans hB
  have hW : W.card ≤ n := hC
  have test (b1) (hb1:b1∈U) (b2) (hb2:b2∈V) := graph_cross P (r := r b1) (t := s b2) (by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb1; obtain ⟨v,hv,rfl⟩ := mem_image.mp hb2; exact hsep u hu v hv)
  have H1 := pair_vol P U V I J 5 test
  have H2 := pair_vol P W U K I 1 (fun z _ i _ => graph_vert (F:=fun a =>(r a).value) (x:=x) P z i)
  have H3 := pair_vol P W V K J 1 (fun z _ i _ => graph_vert (F:=fun a =>(s a).value) (x:=x) P z i)
  have hD : ∑p∈P,(u p*v' p + w p*u p+w p*v' p) ≤ 7*n^2 := by
    simp only [sum_add_distrib]; dsimp only [u,v',w]
    calc _ ≤ 5*(U.card*V.card)+1*(W.card*U.card)+1*(W.card*V.card) := add_le_add (add_le_add H1 H2) H3
         _ ≤ 5*(n*n)+1*(n*n)+1*(n*n) := by gcongr
         _ = _ := by ring
  have hu (p) (e) (he:e∈F p) : a e ∈ U.filter (I p) := by
    obtain ⟨heN,hp⟩ := mem_filter.mp he; subst p; exact mem_filter.mpr ⟨mem_image_of_mem _ heN,(hit e (hNS heN)).1⟩
  have hv (p) (e) (he:e∈F p) : b e ∈ V.filter (J p) := by
    obtain ⟨heN,hp⟩ := mem_filter.mp he; subst p; exact mem_filter.mpr ⟨mem_image_of_mem _ heN,(hit e (hNS heN)).2.1⟩
  have hw (p) (e) (he:e∈F p) : c e ∈ W.filter (K p) := by
    obtain ⟨heN,hp⟩ := mem_filter.mp he; subst p; exact mem_filter.mpr ⟨mem_image_of_mem _ (hNS heN),rfl⟩
  have Hs (p) : F p ⊆ S := (filter_subset ..).trans hNS
  have hm : N.card=∑p∈P,m p := card_eq_sum_card_image pos N
  have hR : n^2≤(4*j)* ∑p∈P,m p := by rw [←hm]; nlinarith only [rich,Nat.mul_le_mul_left j hsize]
  obtain H|H := alternative P u v' w m hD (fun p _ => bounded_fiber _ _ (Hs p) a b ab (hu p) (hv p))
    (fun p _ => bounded_fiber _ _ (Hs p) b c bc (hv p) (hw p)) (fun p _ => bounded_fiber _ _ (Hs p) a c ac (hu p) (hw p)) (h:=h) hR
  · obtain ⟨p,hp,hbig,hud⟩ := H
    have hwid : width (F p) a b c ≤ max (u p) (max (v' p) (w p)) :=
      max_le_max (card_le_card (image_subset_iff.mpr (hu p))) (max_le_max
       (card_le_card (image_subset_iff.mpr (hv p))) (card_le_card (image_subset_iff.mpr (hw p))))
    exact ⟨F p,Hs p,Or.inl ⟨hbig,(Nat.pow_le_pow_left hwid 2).trans hud,p,fun e he=>(mem_filter.mp he).2⟩⟩
  · let B := P.filter (fun p=>w p ≤ testBound j d h)
    let M := N.filter (fun e=>pos e∈B)
    have hcardM : ∑p∈B,m p = M.card := sum_card_fiberwise_eq_card_filter N B pos
    change ∑p∈P,m p ≤ 2*∑p∈B,m p at H
    rw [hcardM,←hm] at H
    refine ⟨M,(filter_subset ..).trans hNS,Or.inr ⟨by omega,fun e he=>?_⟩⟩
    exact (mem_filter.mp (mem_filter.mp he).2).2

omit [Field k] in
/-- Bound for *all* test levels, including unused ones. Suitable for a call to
the scalar-roster theorem on the three rosters `M.image a`, `M.image b`, `M.image c`. -/
theorem fiber_bound {M S:Finset E} (hm:M⊆S) (c:E→C) (x:C→k) {T : ℕ}
    (h : ∀e∈M,((S.image c).filter (fun i=> x i=x (c e))).card ≤ T) (y:k) :
    ((M.image c).filter (fun i=>x i=y)).card ≤ T := by
  classical
  by_cases h' : ∃e∈M,x (c e)=y
  · obtain ⟨e,he,rfl⟩ := h'
    exact (card_le_card (filter_subset_filter _ (image_subset_image hm))).trans (h e he)
  · have hz : (M.image c).filter (fun i=>x i=y)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro i hi
      obtain ⟨hi,hiy⟩ := mem_filter.mp hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi; exact h' ⟨e,he,hiy⟩
    simp [hz]

/-- Actual bounded-degree rational numerator/denominator data (with no requirement
of nonidentity away from true marks). -/
theorem banks {S:Finset E} {a:E→A} {b:E→B} {c:E→C} {x:C→k} {v:E→k}
    {r:A→Record k} {s:B→Record k}
    (hit : ∀e∈S, (r (a e)).value (x (c e))=v e ∧ (s (b e)).value (x (c e))=v e ∧ r (a e)≠s (b e))
    (poles : ∀e∈S, (r (a e)).ok (x (c e)) ∧ (s (b e)).ok (x (c e))) :
    ∃ f : A→k[X]×k[X], ∃ g : B→k[X]×k[X],
      (∀ a, (f a).1.natDegree≤2 ∧ (f a).2.natDegree≤2 ∧ (f a).2≠0) ∧
      (∀ b, (g b).1.natDegree≤2 ∧ (g b).2.natDegree≤2 ∧ (g b).2≠0) ∧
      ∀e∈S, let F:=f (a e); let G:=g (b e); let y:=x (c e)
            F.1.eval y / F.2.eval y = G.1.eval y / G.2.eval y ∧ F.1*G.2≠G.1*F.2 := by
  refine ⟨fun a=>( (r a).num, (r a).den ),fun b=>((s b).num,(s b).den),fun a=>?_,fun b=>?_,fun e he=>?_⟩
  · exact ⟨(r a).num_degree, (r a).den_degree.trans (by decide), (r a).den_ne⟩
  · exact ⟨(s b).num_degree, (s b).den_degree.trans (by decide), (s b).den_ne⟩
  · refine ⟨?_, Record.differ _ _ (hit e he).2.2⟩
    dsimp; rw [Record.rat_value (poles e he).1,Record.rat_value (poles e he).2,(hit e he).1,(hit e he).2.1]

def affineRecord (p:k×k) : Record k := .poly p.2 (-p.1) 0

private lemma affine_inj : Function.Injective (@affineRecord k _) := by
  intro p q h; simp only [affineRecord, Record.poly.injEq, neg_inj] at h
  exact Prod.ext h.2.1 h.1

theorem affine_value (p:k×k) (t:k) : (affineRecord p).value t = p.2 - t*p.1 := by
  simp [affineRecord,Record.value]; ring

/-- Nonidentical affine chart produced by the site-chord LCA cut. -/
theorem affine (S : Finset E) (a:E→A) (b:E→B) (c:E→C) (p:A→k×k) (q:B→k×k)
    (x:C→k) {n d j : ℕ} (h : ℕ)
    (hn : width S a b c ≤ n) (rich : n^2 ≤ j*S.card)
    (ab : Cap S a b d) (bc : Cap S b c d) (ac : Cap S a c d)
    (hc : ∀e∈S, (p (a e)).2 - x (c e)*(p (a e)).1 = (q (b e)).2 - x (c e)*(q (b e)).1 ∧ p (a e)≠q (b e)) :
    Choice S a b c x (fun e=>(p (a e)).2 - x (c e)*(p (a e)).1) j d h := by
  apply cells _ _ _ _ (affineRecord∘p) (affineRecord∘q) _ _ _ hn rich ab bc ac
  intro e he; simp only [Function.comp_apply,affine_value]; exact ⟨trivial,(hc e he).1.symm,fun heq=>(hc e he).2 (affine_inj heq)⟩

/-- Line vs parabola (the parabolic node of the opposite-tangent regime).
The choices concern actual `(t,y)` and test-labels, regardless of how the
non-tangent subset was chosen. -/
theorem line_parabola (S : Finset E) (a:E→A) (b:E→B) (c:E→C) (u ha:A→k) (w hb:B→k)
    (x:C→k) (v:E→k) {κ:k} (hk:κ≠0) {n d j : ℕ} (h : ℕ)
    (hn : width S a b c ≤ n) (rich : n^2 ≤ j*S.card)
    (ab : Cap S a b d) (bc : Cap S b c d) (ac : Cap S a c d)
    (hc : ∀e∈S, ha (a e) + κ * u (a e)* x (c e) = v e ∧
       hb (b e) - κ*w (b e)*x (c e)+κ*(x (c e))^2 = v e) : Choice S a b c x v j d h := by
  apply cells _ _ _ _ (fun i=>.poly (ha i) (κ*u i) 0) (fun i=>.poly (hb i) (-(κ*w i)) κ) _ _ _ hn rich ab bc ac
  intro e he; obtain ⟨H,K⟩ := hc e he
  refine ⟨by simpa [Record.value] using H,?_,by simp [hk.symm]⟩
  simpa only [Record.value,neg_mul,←sub_eq_add_neg] using K

def mixedRecord (p:k×k) (finite:Bool) : Record k := if finite then .mob p.1 p.2 else .poly p.2 0 0

theorem mixed_value (p:k×k) (finite:Bool) (t:k) : (mixedRecord p finite).value t =
    (if finite then p.2 - (p.1-t)⁻¹ else p.2) := by cases finite <;> simp [mixedRecord,Record.value]

/-- Fixed-median normalized marks; only on true marks are coincident finite
profiles disallowed. Poles (if any) in the off-mark tables cause no trouble. -/
theorem mob_mixed (S : Finset E) (a:E→A) (b:E→B) (c:E→C) (p:A→k×k) (q:B→k×k) (finite:B→Bool)
    (x:C→k) (v:E→k) {n d j : ℕ} (h : ℕ)
    (hn : width S a b c ≤ n) (rich : n^2 ≤ j*S.card)
    (ab : Cap S a b d) (bc : Cap S b c d) (ac : Cap S a c d)
    (hc : ∀e∈S, (p (a e)).2 - ((p (a e)).1 - x (c e))⁻¹ = v e ∧
       (if finite (b e) then (q (b e)).2 - ((q (b e)).1 - x (c e))⁻¹ else (q (b e)).2) = v e ∧
       (finite (b e) = true → p (a e)≠q (b e))) : Choice S a b c x v j d h := by
  apply cells _ _ _ _ (fun i=>.mob (p i).1 (p i).2) (fun i=>mixedRecord (q i) (finite i)) _ _ _ hn rich ab bc ac
  intro e he; obtain ⟨H,K,L⟩ := hc e he
  refine ⟨H,by rwa [mixed_value],?_⟩
  by_cases h : finite (b e)=true
  · simp [mixedRecord,h]; intro h1 h2; exact L h (Prod.ext h1 h2)
  · simp [mixedRecord,h]


/-- End-to-end payload of the scalar-cell alternative, using only bounds on
true marked pairs. The small-level output consists of actual degree-two
score pairs, with all evaluation identities and generic difference tests
on the retained marks. No validity on unmarked triples is presumed. -/
structure ScalarRoster (M : Finset E) (a:E→A) (b:E→B) (c:E→C) (x:C→k) (T : ℕ) where
  left : A→k[X]×k[X]
  right : B→k[X]×k[X]
  multiplicity : ∀t, ((M.image c).filter (fun i=>x i=t)).card ≤ T
  degL : ∀i,(left i).1.natDegree≤2 ∧ (left i).2.natDegree≤2 ∧ (left i).2 ≠ 0
  degR : ∀i,(right i).1.natDegree≤2 ∧ (right i).2.natDegree≤2 ∧ (right i).2 ≠ 0
  hits : ∀e∈M,
    let F:= left (a e); let G:=right (b e); let t:=x (c e)
    F.1.eval t/F.2.eval t = G.1.eval t/G.2.eval t ∧ F.1*G.2 ≠ G.1*F.2

def Peak (M : Finset E) (a:E→A) (b:E→B) (c:E→C) (x:C→k) (v:E→k) (D h : ℕ) : Prop :=
   h^2 < M.card ∧ (width M a b c)^2 ≤ D * M.card ∧ ∃p:k×k,∀e∈M,(x (c e),v e)=p

theorem roster_or_peak (S : Finset E) (a:E→A) (b:E→B) (c:E→C) (r:A→Record k) (s:B→Record k)
    (x:C→k) (v:E→k) {n d j : ℕ} (h : ℕ)
    (hn : width S a b c ≤ n) (rich : n^2 ≤ j*S.card)
    (ab : Cap S a b d) (bc : Cap S b c d) (ac : Cap S a c d)
    (hit : ∀e∈S, (r (a e)).value (x (c e))=v e ∧ (s (b e)).value (x (c e))=v e ∧ r (a e)≠s (b e))
    (poles : ∀e∈S, (r (a e)).ok (x (c e)) ∧ (s (b e)).ok (x (c e))) :
    ∃ M⊆S, Peak M a b c x v (peakDensity j d) h ∨
      (n^2≤8*j*M.card ∧ Nonempty (ScalarRoster M a b c x (testBound j d h))) := by
  classical
  obtain ⟨M,hMS,H | ⟨hm,hsmall⟩⟩ := cells S a b c r s x v h hn rich ab bc ac hit
  · exact ⟨M,hMS, Or.inl H⟩
  · obtain ⟨f,g,hf,hg,ht⟩ := banks hit poles
    refine ⟨M,hMS,Or.inr ⟨?_,⟨⟨f,g,fiber_bound hMS c x hsmall,hf,hg,fun e he=>ht e (hMS he)⟩⟩⟩⟩
    calc n^2 ≤ j*S.card := rich
         _ ≤ j*(8*M.card) := Nat.mul_le_mul_left _ hm
         _ = _ := by ring

end Erdos104.PolarScores
