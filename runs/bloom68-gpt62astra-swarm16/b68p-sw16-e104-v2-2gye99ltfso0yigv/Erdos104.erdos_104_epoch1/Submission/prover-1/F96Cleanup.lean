import Submission.F96ArrayLift

/-! # Local third moment and cleanup into the finite F96 cell

The elements being counted are **ordered triples of input edges**, not hypothetical
triples of sites. The alternate-incidence hypothesis is tested at an ordinary physical
point and counts input edges with multiplicity. No circle-richness, twin, or KST estimate
is used here. The split unit equation and `Cell` are those of `Erdos104.PinTable`.

* `Stars.local_cleanup`: at hidden degree `d`, at most `(34+6*M+8*t)*d²` nongood triples.
* `Stars.cleanup_le`: full common-label cube minus good triples ≤ `(160*M+8*K+32*t)*n³`.
* `Stars.cleanup_six_le` handles the optional stronger interpretation with all six endpoint
  sites distinct, even when the two role lists overlap.
* `Stars.third_moment`, `Stars.goodEdges_moment` and `Stars.goodEdges_density_eta` are the
  lower bound and its good-graph forms. Projecting a good triple to its endpoints is injective.
-/

namespace Erdos104.F96Cleanup

open PinTable Finset Function
open scoped ComplexConjugate

noncomputable section
open Classical in
attribute [local instance] propDecidable

section Intersection
variable {F : Type*} [Field F]

private def meetPoly (p d : Pt F) : Polynomial F :=
  let a := d.1 - p.1; let b := d.2 - p.2
  Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C (-(a*b)) * Polynomial.X + Polynomial.C a

def meet (p d : Pt F) : Finset (Pt F) := by
  classical
  exact (meetPoly p d).roots.toFinset.image fun s => (p.1+s, p.2+s⁻¹)

theorem card_meet_le (p d : Pt F) : (meet p d).card ≤ 2 := by
  classical
  exact card_image_le.trans <| (Multiset.toFinset_card_le _).trans <|
    (Polynomial.card_roots' _).trans Polynomial.natDegree_quadratic_le

theorem mem_meet_of_onUnit {p d x : Pt F} (hpd : p ≠ d) (hp : OnUnit p x) (hd : OnUnit d x) :
    x ∈ meet p d := by
  classical
  let a := d.1-p.1; let b := d.2-p.2; let s := x.1-p.1; let u := x.2-p.2
  have hu : s*u=1 := hp.symm
  have hl : b*s+a*u=a*b := by
    unfold OnUnit at hp hd
    dsimp [a,b,s,u]; linear_combination hp-hd
  have hb : b ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_add, mul_zero] at hl
    have ha := (mul_eq_zero.mp hl).resolve_right (right_ne_zero_of_mul_eq_one hu)
    exact hpd (Prod.ext (sub_eq_zero.mp ha).symm (sub_eq_zero.mp h).symm)
  have hdeg : (meetPoly p d).natDegree = 2 := Polynomial.natDegree_quadratic hb
  have hne : meetPoly p d ≠ 0 := fun h => by simp [h] at hdeg
  have hz : (meetPoly p d).IsRoot s := by
    change (Polynomial.eval s (Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C (-(a*b)) * Polynomial.X + Polynomial.C a)) = 0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    linear_combination s*hl - a*hu
  refine mem_image.mpr ⟨s, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hz), ?_⟩
  apply Prod.ext
  · dsimp [s]; ring
  · change p.2+s⁻¹ = x.2
    rw [(mul_eq_one_iff_inv_eq₀ (left_ne_zero_of_mul_eq_one hu)).mp hu]
    dsimp [u]; ring

end Intersection

private theorem split_inj : Injective split := fun _ _ h => congrArg Prod.fst h

private def adjoint (x : Pt ℂ) : Pt ℂ := (conj x.2, conj x.1)

private theorem unit_adjoint {v : ℂ} {x : Pt ℂ} (h : OnUnit (split v) x) :
    OnUnit (split v) (adjoint x) := by
  change (v - x.1) * (conj v - x.2) = 1 at h
  change (v - conj x.2) * (conj v - conj x.1) = 1
  simpa [mul_comm] using congrArg conj h

theorem physical_of_three {p q r : ℂ} {x : Pt ℂ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : OnUnit (split p) x) (hq : OnUnit (split q) x) (hr : OnUnit (split r) x) :
    x = split x.1 := by
  classical
  by_cases hx : x = adjoint x
  · have hy := congrArg Prod.snd hx
    exact Prod.ext rfl hy
  have hm {v : ℂ} (h : OnUnit (split v) x) : split v ∈ meet x (adjoint x) :=
    mem_meet_of_onUnit hx h.symm (unit_adjoint h).symm
  have hs : {split p,split q,split r} ⊆ meet x (adjoint x) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [hm hp, hm hq, hm hr]
  have hc := (card_le_card hs).trans (card_meet_le _ _)
  simp [split_inj.ne hpq, split_inj.ne hqr, split_inj.ne hpr] at hc

variable {E : Type*}

structure Stars (E : Type*) where
  es : Finset E
  a : E → ℂ
  b : E → ℂ
  c : E → ℂ
  q : E → ℂ
  q' : E → ℂ

def fiber {V : Type*} (s : Finset E) (f : E → V) (v : V) := s.filter (fun e => f e = v)

@[simp] theorem mem_fiber {V : Type*} {s : Finset E} {f : E → V} {v : V} {e : E} :
    e ∈ fiber s f v ↔ e ∈ s ∧ f e = v := mem_filter

private def threeEmb (E : Type*) : (E × E × E) ↪ (Fin 3 → E) where
  toFun v := ![v.1, v.2.1, v.2.2]
  inj' := by
    intro v w h
    exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

def cube (s : Finset E) : Finset (Fin 3 → E) := (s ×ˢ (s ×ˢ s)).map (threeEmb E)

@[simp] theorem mem_cube {s : Finset E} {u : Fin 3 → E} : u ∈ cube s ↔ ∀ j, u j ∈ s := by
  constructor
  · rintro hu j
    obtain ⟨⟨i,k,l⟩,hp,rfl⟩ := mem_map.mp hu
    simp only [mem_product] at hp
    fin_cases j <;> first | exact hp.1 | exact hp.2.1 | exact hp.2.2
  · intro h
    refine mem_map.mpr ⟨(u 0,u 1,u 2), mem_product.mpr ⟨h 0, mem_product.mpr ⟨h 1,h 2⟩⟩, ?_⟩
    funext j; fin_cases j <;> rfl

@[simp] theorem card_cube (s : Finset E) : (cube s).card = s.card ^ 3 := by
  simp [cube]; ring

theorem card_filter_cube (s : Finset E) (P : (Fin 3 → E) → Prop) [DecidablePred P] :
    ((cube s).filter P).card = ∑ i ∈ s, ∑ j ∈ s, (s.filter (fun k => P ![i,j,k])).card := by
  classical
  simp only [cube, card_filter, sum_map, sum_product]; rfl

theorem count_cube_failures (s : Finset E) (P : (Fin 3 → E) → Prop) [DecidablePred P] (allowed : E → E → Prop)
    [DecidableRel allowed] {H R : ℕ} (hfirst : ∀ i ∈ s, (s.filter fun j => ¬allowed i j).card ≤ H)
    (hlast : ∀ i ∈ s, ∀ j ∈ s, allowed i j → (s.filter fun k => P ![i,j,k]).card ≤ R) :
    ((cube s).filter P).card ≤ (H+R)*s.card^2 := by
  classical
  let d := s.card
  have hrow (i) (hi : i ∈ s) : (∑ j ∈ s, (s.filter fun k => P ![i,j,k]).card) ≤ H*d+d*R := calc
    _ ≤ ∑ j ∈ s, ((if ¬allowed i j then d else 0) + R) := by
      apply sum_le_sum
      intro j hj
      by_cases hij : allowed i j
      · simpa only [hij, not_true_eq_false, if_false, zero_add] using hlast i hi j hj hij
      · rw [if_pos hij]
        exact (card_filter_le ..).trans (Nat.le_add_right ..)
    _ = (s.filter fun j => ¬allowed i j).card*d+d*R := by simp [sum_add_distrib, sum_ite, d]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hfirst i hi)) _
  rw [card_filter_cube _ P]
  calc
    _ ≤ d*(H*d+d*R) := sum_le_card_nsmul s _ _ hrow
    _ = _ := by dsimp [d]; ring

namespace Stars

variable (D : Stars E)

def row (z : ℂ) := fiber D.es D.c z

def labels : Finset ℂ := D.es.image D.c

def choices (e : E) : Finset ℂ := {D.q e, D.q' e}

structure Certified : Prop where
  genuine : ∀ e ∈ D.es, Genuine (split (D.a e)) (split (D.b e)) (split (D.c e)) (split (D.q e))
  distinct : ∀ e ∈ D.es, D.q e ≠ D.q' e
  centers : ∀ e ∈ D.es, ∀ p : Pt ℂ, Center (split (D.a e)) (split (D.b e)) p ↔
    p = split (D.q e) ∨ p = split (D.q' e)
  actual_inj : Set.InjOn D.q D.es

structure Loads (M : ℕ) : Prop where
  ac : ∀ z v, (fiber (D.row z) D.a v).card ≤ 2
  bc : ∀ z v, (fiber (D.row z) D.b v).card ≤ 2
  alternate : ∀ z p, (fiber (D.row z) D.q' p).card ≤ M

def Low (z : ℂ) (t : ℕ) : Prop := ∀ x : ℂ, x ≠ z →
  ((D.row z).filter fun e => OnUnit (split (D.q' e)) (split x)).card ≤ t

def side (f : E → ℂ) (u : Fin 3 → E) : Triple ℂ := fun j => split (f (u j))

def Good (u : Fin 3 → E) : Prop :=
  Injective (D.a ∘ u) ∧ Injective (D.b ∘ u) ∧ Cell (side D.a u) (side D.b u)

def allTriples : Finset (Fin 3 → E) := by classical exact D.labels.biUnion fun z => cube (D.row z)

def goodTriples := D.allTriples.filter D.Good

@[simp] theorem mem_row {z : ℂ} {i : E} : i ∈ D.row z ↔ i ∈ D.es ∧ D.c i = z := mem_fiber

@[simp] theorem mem_choices {p : ℂ} {i : E} : p ∈ D.choices i ↔ p = D.q i ∨ p = D.q' i := by
  simp [choices]

variable {D}

theorem Certified.center_iff {i : E} (G : D.Certified) (hi : i ∈ D.es) (p : Pt ℂ) :
    Center (split (D.a i)) (split (D.b i)) p ↔ ∃ v ∈ D.choices i, p = split v := by
  rw [G.centers i hi p]
  simp [or_and_right, exists_or]

private theorem fiber_le_one {s : Finset E} {f : E → ℂ} (h : Set.InjOn f s) (v : ℂ) :
    (fiber s f v).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,he⟩ := mem_fiber.mp hi
  obtain ⟨hj,hf⟩ := mem_fiber.mp hj
  exact h hi hj (he.trans hf.symm)

private theorem card_in_list {V : Type*} [DecidableEq V] (s : Finset E) (f : E → V) (L : Finset V)
    {k : ℕ} (h : ∀ v ∈ L, (fiber s f v).card ≤ k) :
    (s.filter fun i => f i ∈ L).card ≤ L.card * k := by
  rw [← sum_card_fiberwise_eq_card_filter]
  apply sum_le_card_nsmul L _ k
  intro v hv
  convert! h v hv using 2
  ext i; simp

private theorem union_bound {I V : Type*} [DecidableEq V] (L : Finset I) (f : I → Finset V)
    {k : ℕ} (h : ∀ v ∈ L, (f v).card ≤ k) : (L.biUnion f).card ≤ L.card*k :=
  card_biUnion_le.trans (sum_le_card_nsmul L _ k h)

variable (D)

def Compatible (i j : E) : Prop :=
  D.a i ≠ D.a j ∧ D.b i ≠ D.b j ∧ Disjoint (D.choices i) (D.choices j)

private theorem compat_symm {i j : E} (h : D.Compatible i j) : D.Compatible j i :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

variable {D}

theorem incompatible_le {M : ℕ} (G : D.Certified) (L : D.Loads M) (z : ℂ) (i : E) :
    ((D.row z).filter fun j => ¬D.Compatible i j).card ≤ 6 + 2*M := by
  classical
  let S := D.row z
  let T := D.choices i
  let A := fiber S D.a (D.a i); let B := fiber S D.b (D.b i)
  let Q := S.filter fun e => D.q e ∈ T; let R := S.filter fun e => D.q' e ∈ T
  have hsub : (S.filter fun j => ¬D.Compatible i j) ⊆ A ∪ (B ∪ (Q ∪ R)) := by
    intro j hj
    obtain ⟨hs,hn⟩ := mem_filter.mp hj
    by_cases ha : D.a j = D.a i
    · exact mem_union_left _ (mem_fiber.mpr ⟨hs,ha⟩)
    apply mem_union_right
    by_cases hb : D.b j = D.b i
    · exact mem_union_left _ (mem_fiber.mpr ⟨hs,hb⟩)
    apply mem_union_right
    by_contra h
    apply hn
    refine ⟨Ne.symm ha,Ne.symm hb,disjoint_left.mpr ?_⟩
    intro v hv hw
    rcases (D.mem_choices.mp hw) with rfl | rfl
    · exact h (mem_union_left _ (mem_filter.mpr ⟨hs,hv⟩))
    · exact h (mem_union_right _ (mem_filter.mpr ⟨hs,hv⟩))
  have hT : T.card ≤ 2 := card_le_two
  have hQ : Q.card ≤ T.card*1 := card_in_list S D.q T fun p _ =>
    fiber_le_one (G.actual_inj.mono (fun _ he => (D.mem_row.mp he).1)) p
  have hR : R.card ≤ T.card*M := card_in_list S D.q' T fun p _ => L.alternate z p
  have hRM := Nat.mul_le_mul_right M hT
  have hA : A.card ≤ 2 := L.ac ..
  have hB : B.card ≤ 2 := L.bc ..
  have h := card_le_card hsub
  have hu := card_union_le A (B ∪ (Q ∪ R)); have hv := card_union_le B (Q ∪ R)
  have hw := card_union_le Q R
  change (S.filter _).card ≤ _
  omega

variable (D)

def trials (i j : E) : Finset ℂ :=
  ((D.choices i) ×ˢ (D.choices j)).biUnion fun v => (meet (split v.1) (split v.2)).image Prod.fst

theorem card_trials_le (i j : E) : (D.trials i j).card ≤ 8 := by
  have h := union_bound (D.choices i ×ˢ D.choices j)
    (fun v => (meet (split v.1) (split v.2)).image Prod.fst) (k := 2)
    fun v _ => card_image_le.trans (card_meet_le _ _)
  rw [card_product] at h
  exact h.trans (Nat.mul_le_mul_right 2 (Nat.mul_le_mul (card_le_two (a := D.q i) (b := D.q' i))
    (card_le_two (a := D.q j) (b := D.q' j))))

private theorem mem_trials {i j : E} (h : D.Compatible i j) {x : Pt ℂ} {u v : ℂ}
    (hu : u ∈ D.choices i) (hv : v ∈ D.choices j) (hx : OnUnit (split u) x)
    (hy : OnUnit (split v) x) : x.1 ∈ D.trials i j := by
  exact mem_biUnion.mpr ⟨(u,v), mem_product.mpr ⟨hu,hv⟩, mem_image_of_mem _
    (mem_meet_of_onUnit (split_inj.ne (disjoint_iff_ne.mp h.2.2 u hu v hv)) hx hy)⟩

variable {D}

theorem actual_hits_le (G : D.Certified) {z : ℂ} {x : Pt ℂ} (hx : x ≠ split z) :
    ((D.row z).filter fun e => OnUnit (split (D.q e)) x).card ≤ 2 := by
  refine (card_le_card_of_injOn (fun e => split (D.q e)) (t := meet (split z) x) ?_ ?_).trans
    (card_meet_le _ _)
  · intro e he
    obtain ⟨hs,hit⟩ := mem_filter.mp he
    obtain ⟨he,hc⟩ := D.mem_row.mp hs
    have hz := (G.genuine e he).2.1
    rw [hc] at hz
    exact mem_meet_of_onUnit hx.symm hz.symm hit.symm
  · intro i hi j hj hij
    exact G.actual_inj (D.mem_row.mp (mem_filter.mp hi).1).1 (D.mem_row.mp (mem_filter.mp hj).1).1
      (split_inj hij)

variable (D)

def third (z x : ℂ) : Finset E := (D.row z).filter fun k =>
  OnUnit (split (D.q k)) (split x) ∨ OnUnit (split (D.q' k)) (split x)

variable {D}

theorem false_third_le (G : D.Certified) {z x : ℂ} {t : ℕ} (hlow : D.Low z t) (hx : x ≠ z) :
    (D.third z x).card ≤ t+2 := by
  classical
  rw [third, filter_or]
  apply (card_union_le ..).trans
  rw [add_comm t 2]
  exact Nat.add_le_add (actual_hits_le G (split_inj.ne hx)) (hlow x hx)

private theorem compatible_vec {i j k : E} (hij : D.Compatible i j) (hik : D.Compatible i k)
    (hjk : D.Compatible j k) (l m : Fin 3) (hlm : l ≠ m) :
    D.Compatible (![i,j,k] l) (![i,j,k] m) := by
  fin_cases l <;> fin_cases m <;>
    first | exact (hlm rfl).elim | exact hij | exact hik | exact hjk | exact D.compat_symm hij | exact D.compat_symm hik | exact D.compat_symm hjk

theorem false_trial_of_not_good (G : D.Certified) {z : ℂ} {u : Fin 3 → E}
    (hu : u ∈ cube (D.row z)) (hc : ∀ j l, j ≠ l → D.Compatible (u j) (u l))
    (hbad : ¬D.Good u) : ∃ x ∈ D.trials (u 0) (u 1), x ≠ z ∧ u 2 ∈ D.third z x := by
  classical
  have he (j) := D.mem_row.mp (mem_cube.mp hu j)
  have ha : Injective (D.a ∘ u) := fun i j h => by_contra fun hij => (hc i j hij).1 h
  have hb : Injective (D.b ∘ u) := fun i j h => by_contra fun hij => (hc i j hij).2.1 h
  have two (j) : TwoCenters (side D.a u j) (side D.b u j) :=
    ⟨_,_,split_inj.ne (G.distinct _ (he j).1),G.centers _ (he j).1⟩
  have sep (j l) (hjl : j ≠ l) : Separate (side D.a u j) (side D.b u j)
      (side D.a u l) (side D.b u l) := by
    rintro y ⟨hy,hv⟩
    obtain ⟨v,h₁,rfl⟩ := (G.center_iff (he j).1 y).mp hy
    obtain ⟨w,h₂,hw⟩ := (G.center_iff (he l).1 _).mp hv
    exact disjoint_iff_ne.mp (hc j l hjl).2.2 _ h₁ _ h₂ (split_inj hw)
  have ht : Fits (side D.a u) (side D.b u) (split z) := fun j =>
    ⟨_, (he j).2 ▸ G.genuine _ (he j).1⟩
  obtain ⟨x,hfit,hfalse⟩ : ∃ x, Fits (side D.a u) (side D.b u) x ∧ x ≠ split z := by
    by_contra! h
    exact hbad ⟨ha,hb,⟨two,sep,⟨_,ht,h⟩⟩⟩
  have hx (j : Fin 3) : ∃ p ∈ D.choices (u j), OnUnit (split p) x := by
    obtain ⟨y,hy⟩ := hfit j
    obtain ⟨p,hp,rfl⟩ := (G.center_iff (he j).1 y).mp hy.1
    exact ⟨p,hp,hy.2.1⟩
  choose p hp hu' using hx
  have hd {j l} (hjl : j ≠ l) : p j ≠ p l :=
    disjoint_iff_ne.mp (hc j l hjl).2.2 _ (hp j) _ (hp l)
  have realx : x = split x.1 := physical_of_three (hd (j := 0) (l := 1) (by decide))
    (hd (j := 0) (l := 2) (by decide)) (hd (j := 1) (l := 2) (by decide)) (hu' 0) (hu' 1) (hu' 2)
  refine ⟨x.1,D.mem_trials (hc 0 1 (by decide)) (hp 0) (hp 1) (hu' 0) (hu' 1),
    fun h => hfalse (realx.trans (congrArg split h)), mem_filter.mpr ⟨mem_cube.mp hu 2, ?_⟩⟩
  have hit := realx ▸ hu' 2
  rcases D.mem_choices.mp (hp 2) with h | h
  · exact Or.inl (h ▸ hit)
  · exact Or.inr (h ▸ hit)

private theorem bad_last_le {M t : ℕ} (G : D.Certified) (L : D.Loads M) {z : ℂ}
    (hlow : D.Low z t) {i j : E} (hi : i ∈ D.row z) (hj : j ∈ D.row z) (hij : D.Compatible i j) :
    ((D.row z).filter fun k => ¬D.Good ![i,j,k]).card ≤ 2*(6+2*M) + 8*(t+2) := by
  classical
  let S := D.row z
  let A := S.filter fun k => ¬D.Compatible i k
  let B := S.filter fun k => ¬D.Compatible j k
  let X := (D.trials i j).erase z
  let U := X.biUnion (D.third z)
  have hsub : (S.filter fun k => ¬D.Good ![i,j,k]) ⊆ A ∪ (B ∪ U) := by
    intro k hk
    obtain ⟨hk,hn⟩ := mem_filter.mp hk
    by_cases hik : D.Compatible i k
    · apply mem_union_right
      by_cases hjk : D.Compatible j k
      · apply mem_union_right
        have hcube : ![i,j,k] ∈ cube (D.row z) := mem_cube.mpr (by
          intro l; fin_cases l <;> first | exact hi | exact hj | exact hk)
        obtain ⟨x,hx,hne,hk'⟩ := false_trial_of_not_good G hcube (compatible_vec hij hik hjk) hn
        exact mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨hne,hx⟩,hk'⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hk,hjk⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hk,hik⟩)
  have hX : X.card ≤ 8 := (card_erase_le ..).trans (D.card_trials_le ..)
  have hU : U.card ≤ 8*(t+2) := (union_bound X (D.third z) (fun _ hx =>
    false_third_le G hlow (mem_erase.mp hx).1)).trans (Nat.mul_le_mul_right _ hX)
  have hA : A.card ≤ 6+2*M := incompatible_le G L z i
  have hB : B.card ≤ 6+2*M := incompatible_le G L z j
  have h := card_le_card hsub
  have hv := card_union_le A (B ∪ U); have hw := card_union_le B U
  change (S.filter _).card ≤ _
  omega

theorem local_cleanup {M t : ℕ} (G : D.Certified) (L : D.Loads M) {z : ℂ} (hlow : D.Low z t) :
    ((cube (D.row z)).filter fun u => ¬D.Good u).card ≤
      (34 + 6*M + 8*t) * (D.row z).card ^ 2 := by
  convert! count_cube_failures (D.row z) (fun u => ¬D.Good u) D.Compatible
    (R := 2*(6+2*M)+8*(t+2)) (fun i _ => incompatible_le G L z i)
    (fun _ hi _ hj hij => bad_last_le G L hlow hi hj hij) using 1
  ring

theorem row_card_le {M n : ℕ} (L : D.Loads M) (ha : (D.es.image D.a).card ≤ n) (z : ℂ) :
    (D.row z).card ≤ 2*n := by
  classical
  have h := card_in_list (D.row z) D.a (D.es.image D.a) (k := 2) (fun v _ => L.ac z v)
  have he : ((D.row z).filter fun i => D.a i ∈ D.es.image D.a) = D.row z :=
    filter_true_of_mem fun i hi => mem_image_of_mem _ (D.mem_row.mp hi).1
  rw [he] at h
  simpa only [Nat.mul_comm n 2] using h.trans (Nat.mul_le_mul_right 2 ha)

theorem aggregate_loss (D : Stars E) (P : (Fin 3 → E) → Prop) [DecidablePred P] {n K H : ℕ}
    (hd : ∀ z ∈ D.labels, (D.row z).card ≤ 2*n) (hc : D.labels.card ≤ n)
    (B : Finset ℂ) (hB : B.card ≤ K) (h : ∀ z ∈ D.labels, z ∉ B →
      ((cube (D.row z)).filter fun u => ¬P u).card ≤ H*(D.row z).card^2) :
    D.allTriples.card - (D.allTriples.filter P).card ≤ (4*H + 8*K)*n^3 := by
  classical
  have hz (z) (hz : z ∈ D.labels) : ((cube (D.row z)).filter fun u => ¬P u).card ≤
      (if z ∈ B then (2*n)^3 else 0) + H*(2*n)^2 := by
    have hdz := hd z hz
    split_ifs with he
    · calc
        _ ≤ (cube (D.row z)).card := card_filter_le ..
        _ = _ := card_cube _
        _ ≤ (2*n)^3 := Nat.pow_le_pow_left hdz 3
        _ ≤ _ := Nat.le_add_right ..
    · rw [zero_add]
      exact (h z hz he).trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left hdz 2))
  have hB' : (D.labels.filter (· ∈ B)).card ≤ K :=
    (card_le_card (fun _ hx => (mem_filter.mp hx).2)).trans hB
  have hsplit := card_filter_add_card_filter_not (s := D.allTriples) P
  calc
    _ = (D.allTriples.filter fun u => ¬P u).card := by omega
    _ ≤ ∑ z ∈ D.labels, ((cube (D.row z)).filter fun u => ¬P u).card := by
      rw [allTriples, filter_biUnion]; exact card_biUnion_le
    _ ≤ ∑ z ∈ D.labels, ((if z ∈ B then (2*n)^3 else 0) + H*(2*n)^2) := sum_le_sum hz
    _ = (D.labels.filter (· ∈ B)).card*(2*n)^3 + D.labels.card*(H*(2*n)^2) := by
      simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      congr 3
    _ ≤ K*(2*n)^3 + n*(H*(2*n)^2) := Nat.add_le_add (Nat.mul_le_mul_right _ hB')
      (Nat.mul_le_mul_right _ hc)
    _ = _ := by ring

private theorem positive_load {M : ℕ} (L : D.Loads M) {i : E} (hi : i ∈ D.es) : 0 < M :=
  (card_pos.mpr (show (fiber (D.row (D.c i)) D.q' (D.q' i)).Nonempty from
    ⟨i,mem_fiber.mpr ⟨D.mem_row.mpr ⟨hi,rfl⟩,rfl⟩⟩)).trans_le (L.alternate ..)

theorem cleanup_le {M n t K : ℕ} (G : D.Certified) (L : D.Loads M)
    (ha : (D.es.image D.a).card ≤ n) (hc : D.labels.card ≤ n) (B : Finset ℂ) (hB : B.card ≤ K)
    (h : ∀ z ∈ D.labels, z ∉ B → D.Low z t) :
    D.allTriples.card - D.goodTriples.card ≤ (160*M + 8*K + 32*t)*n^3 := by
  classical
  rcases D.es.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · simp [allTriples, labels, he]
  · have : 0 < M := positive_load L hi
    have loss := aggregate_loss D D.Good (fun z _ => row_card_le L ha z) hc B hB
      (fun z hz he => local_cleanup G L (h z hz he))
    exact loss.trans (Nat.mul_le_mul_right _ (by omega))

theorem Certified.of_alternate
    (hg : ∀ e ∈ D.es, Genuine (split (D.a e)) (split (D.b e)) (split (D.c e)) (split (D.q e)))
    (hd : ∀ e ∈ D.es, D.q e ≠ D.q' e)
    (hother : ∀ e ∈ D.es, Center (split (D.a e)) (split (D.b e)) (split (D.q' e)))
    (hi : Set.InjOn D.q D.es) : D.Certified := by
  classical
  refine ⟨hg,hd,?_,hi⟩
  intro e he p
  have hs : split (D.a e) ≠ split (D.b e) := by
    intro hab
    exact (hg e he).2.2 (by simp [area,hab])
  let T := meet (split (D.a e)) (split (D.b e))
  have hm {y} (hy : Center (split (D.a e)) (split (D.b e)) y) : y ∈ T :=
    mem_meet_of_onUnit hs hy.1.symm hy.2.symm
  have heq : {split (D.q e),split (D.q' e)} = T := by
    apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      exacts [hm (hg e he).1, hm (hother e he)]
    · rw [card_pair (split_inj.ne (hd e he))]; exact card_meet_le ..
  constructor
  · intro hy
    have h := hm hy
    simpa only [← heq, mem_insert, mem_singleton] using h
  · rintro (rfl | rfl)
    exacts [(hg e he).1,hother e he]

theorem Loads.of_global {M : ℕ}
    (hac : ∀ x z, (D.es.filter (fun e => D.a e = x ∧ D.c e = z)).card ≤ 2)
    (hbc : ∀ x z, (D.es.filter (fun e => D.b e = x ∧ D.c e = z)).card ≤ 2)
    (halt : ∀ p, (D.es.filter (fun e => D.q' e = p)).card ≤ M) : D.Loads M := by
  have sub (f : E → ℂ) (x z : ℂ) : fiber (D.row z) f x ⊆
      D.es.filter fun e => f e = x ∧ D.c e = z := by
    intro e he
    obtain ⟨hr,hx⟩ := mem_fiber.mp he
    obtain ⟨hs,hz⟩ := D.mem_row.mp hr
    exact mem_filter.mpr ⟨hs,hx,hz⟩
  refine ⟨fun z x => (card_le_card (sub D.a x z)).trans (hac x z),
    fun z x => (card_le_card (sub D.b x z)).trans (hbc x z), fun z p => ?_⟩
  apply le_trans _ (halt p)
  apply card_le_card
  intro e he
  obtain ⟨hr,hx⟩ := mem_fiber.mp he
  exact mem_filter.mpr ⟨(D.mem_row.mp hr).1,hx⟩

theorem onUnit_split_iff_dist (p x : ℂ) : OnUnit (split p) (split x) ↔ dist p x = 1 := by
  change (p-x)*(conj p-conj x) = 1 ↔ dist p x = 1
  rw [← map_sub, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq, dist_eq_norm]
  constructor
  · intro h; nlinarith [norm_nonneg (p-x)]
  · intro h; rw [h]; norm_num

def exceptional (D : Stars E) (t : ℕ) := D.labels.filter fun z => ¬D.Low z t

@[simp] theorem mem_exceptional {z : ℂ} {t : ℕ} : z ∈ D.exceptional t ↔ z ∈ D.labels ∧
    ∃ x : ℂ, x ≠ z ∧ t < ((D.row z).filter fun e => OnUnit (split (D.q' e)) (split x)).card := by
  classical
  simp [exceptional, Low]

variable (D)

theorem mem_allTriples {u : Fin 3 → E} : u ∈ D.allTriples ↔
    ∀ j, u j ∈ D.es ∧ D.c (u j) = D.c (u 0) := by
  classical
  constructor
  · intro h
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp h
    have he j := D.mem_row.mp (mem_cube.mp hz j)
    exact fun j => ⟨(he j).1,(he j).2.trans (he 0).2.symm⟩
  · intro h
    exact mem_biUnion.mpr ⟨D.c (u 0),mem_image_of_mem _ (h 0).1,mem_cube.mpr (fun j => D.mem_row.mpr (h j))⟩

theorem mem_goodTriples {u : Fin 3 → E} : u ∈ D.goodTriples ↔ u ∈ D.allTriples ∧ D.Good u :=
  mem_filter

theorem card_allTriples : D.allTriples.card = ∑ z ∈ D.labels, (D.row z).card^3 := by
  classical
  unfold allTriples
  rw [card_biUnion]; · simp only [card_cube]
  intro z _ w _ hne
  apply disjoint_left.mpr
  intro u hu hv
  exact hne ((D.mem_row.mp (mem_cube.mp hu 0)).2.symm.trans (D.mem_row.mp (mem_cube.mp hv 0)).2)

theorem mass_eq_sum_degrees : D.es.card = ∑ z ∈ D.labels, (D.row z).card := by
  classical
  convert! card_eq_sum_card_image D.c D.es using 1

theorem third_moment {n : ℕ} (hc : D.labels.card ≤ n) : D.es.card^3 ≤ n^2*D.allTriples.card := by
  rw [D.mass_eq_sum_degrees, D.card_allTriples]
  exact (pow_sum_le_card_mul_sum_pow (s := D.labels) (f := fun z => (D.row z).card)
    (fun _ _ => Nat.zero_le _) 2).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc 2))

def endpoints (u : Fin 3 → E) : (Fin 3 → ℂ) × (Fin 3 → ℂ) := (D.a ∘ u, D.b ∘ u)

def goodEdges := D.goodTriples.image D.endpoints

theorem cell_of_mem_goodEdges {p : (Fin 3 → ℂ) × (Fin 3 → ℂ)} (hp : p ∈ D.goodEdges) :
    Injective p.1 ∧ Injective p.2 ∧ Cell (fun j => split (p.1 j)) (fun j => split (p.2 j)) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact (D.mem_goodTriples.mp hu).2

variable {D}

theorem endpoints_injOn (G : D.Certified) : Set.InjOn D.endpoints D.goodTriples := by
  intro u hu v hv huv
  obtain ⟨huc,hg⟩ := D.mem_goodTriples.mp hu
  have hvc := (D.mem_goodTriples.mp hv).1
  let draw (w : Fin 3 → E) : Draw ℂ := (split (D.c (w 0)),fun j => split (D.q (w j)))
  have hsol {w} (h : w ∈ D.allTriples) : Sol (side D.a w) (side D.b w) (draw w) := by
    intro j
    obtain ⟨he,hz⟩ := D.mem_allTriples.mp h j
    change Genuine _ _ (split (D.c (w 0))) (split (D.q (w j)))
    exact hz ▸ G.genuine _ he
  have ha : side D.a u = side D.a v := funext fun j => congrArg split (congrFun (congrArg Prod.fst huv) j)
  have hb : side D.b u = side D.b v := funext fun j => congrArg split (congrFun (congrArg Prod.snd huv) j)
  have hvsol := hsol hvc
  rw [← ha, ← hb] at hvsol
  have he := hg.2.2.unique_draw.unique (hsol huc) hvsol
  funext j
  exact G.actual_inj (D.mem_allTriples.mp huc j).1 (D.mem_allTriples.mp hvc j).1
    (split_inj (congrFun (congrArg Prod.snd he) j))

theorem card_goodEdges (G : D.Certified) : D.goodEdges.card = D.goodTriples.card :=
  card_image_of_injOn (endpoints_injOn G)

theorem goodEdges_moment {M n t K : ℕ} (G : D.Certified) (L : D.Loads M)
    (ha : (D.es.image D.a).card ≤ n) (hc : D.labels.card ≤ n) (B : Finset ℂ) (hB : B.card ≤ K)
    (h : ∀ z ∈ D.labels, z ∉ B → D.Low z t) :
    D.es.card^3 ≤ n^2*(D.goodEdges.card + (160*M + 8*K + 32*t)*n^3) := by
  have hb := cleanup_le G L ha hc B hB h
  rw [card_goodEdges G]
  exact (D.third_moment hc).trans (Nat.mul_le_mul_left _ (by omega))

end Stars
end
end Erdos104.F96Cleanup
