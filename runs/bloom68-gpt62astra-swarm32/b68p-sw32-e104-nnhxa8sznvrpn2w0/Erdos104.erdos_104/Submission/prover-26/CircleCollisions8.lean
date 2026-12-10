import Submission.CollisionPairs8
import Submission.ScalarProjection8

/-! # Cubic collision arrays supported by three true primary curves -/

namespace Erdos104.CircleCollisions8
open Finset Erdos104.CollisionPairs8 Erdos104.ScalarProjection8
noncomputable section

section SplitCodegree
variable {k : Type*} [Field k]

/-- Split coordinates of any point incident to the two specified unit centers. -/
private lemma lens {a b p q s t : k} (h₁ : (s-a)*(t-b)=1) (h₂ : (s-p)*(t-q)=1) :
    (b-q)*(s-a)*(s-p)+(a-p)=0 := by
  linear_combination (s-a)*h₂ - (s-p)*h₁

private lemma lens_sum {a b p q s r : k} (h : b ≠ q) (hsr : s ≠ r)
    (hs : (b-q)*(s-a)*(s-p)+(a-p)=0) (hr : (b-q)*(r-a)*(r-p)+(a-p)=0) :
    s+r-(a+p)=0 := by
  have hprod : (b-q)*(s-r)*(s+r-(a+p))=0 := by linear_combination hs - hr
  exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr hsr))

/-- Over an arbitrary field, the two split-circle equations have at most two
solutions with distinct first coordinates, if the centers have distinct second coordinates. -/
theorem cap_of_split_unit {E P : Type*} (S : Finset E) (a b : E → P)
    (Z W : P → k) (qz qw : E → k) (hq : Set.InjOn qz (↑S))
    (hab : ∀ e ∈ S, W (a e) ≠ W (b e))
    (ha : ∀ e ∈ S, (qz e - Z (a e))*(qw e - W (a e))=1)
    (hb : ∀ e ∈ S, (qz e - Z (b e))*(qw e - W (b e))=1) : PairCap S a b 2 := by
  classical
  intro x y
  by_contra! hmany
  obtain ⟨e,f,g,he,hf,hg,hef,heg,hfg⟩ := two_lt_card_iff.mp hmany
  obtain ⟨he,hae,hbe⟩ := mem_pairFiber.mp he
  obtain ⟨hf,haf,hbf⟩ := mem_pairFiber.mp hf
  obtain ⟨hg,hag,hbg⟩ := mem_pairFiber.mp hg
  have hl' (u : E) (hu : u ∈ S) (hax : a u=x) (hby : b u=y) :
      (W x-W y)*(qz u-Z x)*(qz u-Z y)+(Z x-Z y)=0 := by
    simpa only [hax,hby] using lens (ha u hu) (hb u hu)
  have hd : W x ≠ W y := by simpa only [hae,hbe] using hab e he
  have h₁ := lens_sum hd (fun h => hef (hq he hf h)) (hl' e he hae hbe) (hl' f hf haf hbf)
  have h₂ := lens_sum hd (fun h => heg (hq he hg h)) (hl' e he hae hbe) (hl' g hg hag hbg)
  exact hfg (hq hf hg (by linear_combination h₁ - h₂))
end SplitCodegree

abbrev Pt := ℝ × ℝ

def IsUnitFrom (p q : Pt) : Prop := (q.1-p.1)^2 + (q.2-p.2)^2 = 1

private theorem unit_split (p q : Pt) (h : IsUnitFrom p q) :
    (z q-z p)*(w q-w p)=1 := by
  have h' : ((q.1 : ℂ) - (p.1 : ℂ))^2 + ((q.2 : ℂ)-(p.2 : ℂ))^2 = 1 := by
    exact_mod_cast (h : (q.1-p.1)^2+(q.2-p.2)^2=1)
  unfold z w
  linear_combination h' - ((q.2 : ℂ)-(p.2 : ℂ))^2 * Complex.I_sq

theorem geometric_pair_cap {E : Type*} (S : Finset E) (q a b : E → Pt)
    (hq : Set.InjOn q (↑S)) (hd : ∀ e ∈ S, a e ≠ b e)
    (ha : ∀ e ∈ S, IsUnitFrom (a e) (q e)) (hb : ∀ e ∈ S, IsUnitFrom (b e) (q e)) :
    PairCap S a b 2 :=
  cap_of_split_unit S a b z w (z ∘ q) (w ∘ q) (z_injective.comp_injOn hq)
    (fun e he => w_injective.ne (hd e he))
    (fun e he => unit_split _ _ (ha e he)) (fun e he => unit_split _ _ (hb e he))

/-- The roles and all the geometric data are always those of actual marks in `S`.
`F i` is a nonzero bounded-degree real support in ordinary Cartesian coordinates. -/
structure Marks (E : Type*) where
  sites : Finset E
  center : E → Pt
  p : Fin 3 → E → Pt
  center_inj : Set.InjOn center (↑sites)
  proper : ∀ e ∈ sites, Function.Injective (p · e)
  unit : ∀ i e, e ∈ sites → IsUnitFrom (p i e) (center e)

namespace Marks
variable {E : Type*}

theorem pair_cap (M : Marks E) (i j : Fin 3) (hij : i ≠ j) : PairCap M.sites (M.p i) (M.p j) 2 :=
  geometric_pair_cap M.sites M.center _ _ M.center_inj (fun e he => (M.proper e he).ne hij)
    (M.unit i) (M.unit j)

/-- The source type is arbitrary; e.g. take actual centers as the marks. -/
abbrev collisions (M : Marks E) : Finset (E × E) := hits M.sites (M.p 2)

theorem many (M : Marks E) {n d : ℕ} (hm : n^2 ≤ d*M.sites.card)
    (hn : (M.sites.image (M.p 2)).card ≤ n) : n^3 ≤ d^2*M.collisions.card := cubic hm hn

def pool (M : Marks E) : Finset Pt := by
  classical exact Finset.univ.biUnion fun i => M.sites.image (M.p i)

theorem range_le_pool (M : Marks E) (i : Fin 3) : M.sites.image (M.p i) ⊆ M.pool := by
  classical
  intro x hx
  exact mem_biUnion.mpr ⟨i, mem_univ _, hx⟩

abbrev scalar (M : Marks E) (t : ℝ) (i : Fin 3) (e : E) : ℝ := ell t (M.p i e)

theorem scalar_cap (M : Marks E) {t : ℝ} (ht : Set.InjOn (ell t) (↑M.pool))
    (i j : Fin 3) (hij : i ≠ j) : PairCap M.sites (M.scalar t i) (M.scalar t j) 2 :=
  (M.pair_cap _ _ hij).comp_of_injOn _ _ (ht.mono (M.range_le_pool i)) (ht.mono (M.range_le_pool j))

def four (M : Marks E) (t : ℝ) (p : E × E) : Fin 4 → ℝ :=
  tuple (M.scalar t 0) (M.scalar t 1) p

theorem three_fiber (M : Marks E) {t : ℝ} (ht : Set.InjOn (ell t) (↑M.pool))
    (i : Fin 4) (v : Fin 3 → ℝ) :
    (M.collisions.filter (fun p => (M.four t p) ∘ i.succAbove = v)).card ≤ 4 := by
  have hc (j : Fin 3) (hj : j ≠ 2) : PairCap M.sites (M.scalar t j) (M.p 2) 2 := by
    apply (M.pair_cap j 2 hj).comp_of_injOn (ell t) id (ht.mono (M.range_le_pool j))
    exact Function.injective_id.injOn
  exact triad_cap (M.scalar_cap ht 0 1 (by decide)) (hc 0 (by decide)) (hc 1 (by decide)) i v

/-- Direct finite output for the scalar-grid collision argument. No algebraic
irreducibility, nonsingularity or treatment of exceptional projection directions
is assumed of the supporting real curves. -/
theorem exists_supported_collisions (M : Marks E) (F : Fin 3 → MvPolynomial (Fin 2) ℝ)
    {D n d : ℕ} (hF : ∀ i, F i ≠ 0) (hD : ∀ i, (F i).totalDegree ≤ D)
    (van : ∀ i e, e ∈ M.sites → MvPolynomial.eval ![(M.p i e).1, (M.p i e).2] (F i)=0)
    (hs : ∀ i, (M.sites.image (M.p i)).card ≤ n) (h : n^2 ≤ d*M.sites.card) :
    ∃ t : ℚ, Set.InjOn (ell (t : ℝ)) (↑M.pool) ∧
      n^3 ≤ d^2*M.collisions.card ∧
      (∀ i : Fin 3, (M.sites.image (M.scalar t i)).card ≤ n) ∧
      (∀ i : Fin 4, ∀ v : Fin 3 → ℝ,
        (M.collisions.filter (fun p => (M.four t p) ∘ i.succAbove = v)).card ≤ 4) ∧
      (∀ i : Fin 3, PrimaryEquationsOn t (F i) D (M.sites.image (M.p i) : Set Pt)) := by
  classical
  obtain ⟨t, ht⟩ := exists_rat_injOn_ell M.pool
  refine ⟨t,ht,M.many h (hs _),?_,M.three_fiber ht,?_⟩
  · intro i
    change (M.sites.image ((ell (t:ℝ)) ∘ (M.p i))).card ≤ n
    rw [← image_image]
    exact card_image_le.trans (hs i)
  · intro i
    apply primaryEquationsOn _ (hF i) (hD i)
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact van i e he

end Marks
end
end Erdos104.CircleCollisions8
