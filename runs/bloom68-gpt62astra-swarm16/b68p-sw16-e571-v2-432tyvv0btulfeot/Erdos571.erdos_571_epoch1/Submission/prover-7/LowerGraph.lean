import Submission.Dimalg
import Submission.Erdos571Functional
import Submission.Erdos571RootPower

/-! # Lower bound for canonical disjoint powers of a finite rooted graph

The functional host on `F^b ⊕ (F^(b-a) × F^a)` has exactly `|F|^(2*b-a)` edges.
Arbitrary injective observations from one labelled nonroot select disjoint copies of
the pattern. Repeated observations annihilate a Vandermonde determinant. Thus one
nonzero polynomial suffices on the full grid, without overlap balance or point counts.

`canonical_power_lower` is the all-vertex-count graph theorem. `realize_of_power_upper`
is the connector for an upper bound on arbitrarily large powers of the same pattern.
-/

namespace Erdos571.LowerGraph
open MvPolynomial Function

noncomputable def evaluator {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]
    {a m k : ℕ} (c : Fin a × (K × Fin m) → F) (site : Fin k → F) (z : Fin a) : F :=
  ∑ d, Dimalg.feature site d * c (z,d)

/-- `D` scalars suffice to write all site coordinates, values and observations.
Only injective observation tuples need to be realized. -/
def PoolGuard {F : Type*} {a k : ℕ} (f : (Fin k → F) → Fin a → F) (D s m L : ℕ) : Prop :=
  ∀ S : Finset F, (∀ u : Fin s → F, (∀ j, u j ∈ S) → Injective u →
    ∃ (v : Fin D → F) (site : Fin m → Fin k → F), Injective site ∧
      (∀ e j, site e j ∈ Set.range v) ∧ (∀ z e, f (site e) z ∈ Set.range v) ∧
      (∀ j, u j ∈ Set.range v)) → S.card ≤ L

/-- A relation in generic coefficients and observations excludes large grids, even when
only tuples of *distinct* observed scalars come with configurations. `D` is the number
of scalar slots, `s` the number of observations, `m` the number of distinct sites. -/
theorem scalar_pool_guard {a k s m D : ℕ} (K : Type) [Field K] [Fintype K]
    (hK : m ^ 2 * k < Fintype.card K) (small : D + 1 < s + a * m) :
    ∃ L Q : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra K F], Q < Fintype.card F →
      ∃ c : Fin a × (K × Fin m) → F, PoolGuard (k := k) (evaluator c) D s m L := by
  classical
  let I := (Fin m → Fin k → Fin D) × (Fin a → Fin m → Fin D) × (Fin s → Fin D)
  let C := Fin a × (K × Fin m)
  choose p hp hh using fun t : I =>
    Dimalg.exists_pattern_relation (K := K) (le_refl m) hK
      (fun e j => X (t.1 e j)) (fun z e => X (t.2.1 z e)) (fun i => X (t.2.2 i))
      (by simpa using small)
  let M := Matrix.vandermonde (fun i : Fin s => (X (.inl i) : MvPolynomial (Fin s ⊕ C) K))
  have hM : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr
    (MvPolynomial.X_injective.comp Sum.inl_injective)
  let P := M.det * ∏ t, p t
  have hP : P ≠ 0 := mul_ne_zero hM <| Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  obtain ⟨B,hB,L,hguard⟩ := Dimalg.exists_uniform_grid_bound P hP
  refine ⟨L,B.totalDegree,?_⟩
  intro F _ _ _ hF
  obtain ⟨c,hc⟩ := Dimalg.exists_nonzero_specialization (F := F) B hB hF
  refine ⟨c, fun S hS => hguard F c hc S (fun u hu => ?_)⟩
  dsimp only [P]; rw [map_mul, mul_eq_zero]
  by_cases hi : Injective u
  · right
    obtain ⟨v, site, he, hs, hf, ho⟩ := hS u hu hi
    choose ps hps using hs
    choose rs hrs using hf
    choose os hos using ho
    let t : I := ⟨ps, rs, os⟩
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    have h := hh t F v c (by simpa [t,hps] using he) (by simp [t,evaluator,hps,hrs])
    simpa [t,hos] using h
  · left
    have hmap : M.map (aeval (Sum.elim u c)) = Matrix.vandermonde u := by
      ext i j; simp [M, Matrix.vandermonde_apply]
    rw [AlgHom.map_det]
    change (M.map (aeval (Sum.elim u c))).det = 0
    rw [hmap]
    exact not_not.mp (hi ∘ Matrix.det_vandermonde_ne_zero_iff.mp)


open SimpleGraph Function Erdos571.Functional

abbrev Vertex (a c : ℕ) (F : Type*) := Coord (c+a) F ⊕ (Coord c F × Coord a F)

def label {a c : ℕ} {F : Type*} : Vertex a c F → Coord (c+a) F :=
  Sum.elim id fun yz => Fin.append yz.1 yz.2

theorem append_eq {F : Type*} {a c : ℕ} {x x' : Coord c F} {y y' : Coord a F}
    (h : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' := by
  constructor
  · ext i; simpa only [Fin.append_left] using congrFun h (Fin.castAdd a i)
  · ext i; simpa only [Fin.append_right] using congrFun h (Fin.natAdd c i)

theorem tag_label_injective {a c : ℕ} {F : Type*} :
    Injective (fun w : Vertex a c F => (w.isLeft, label w)) := by
  rintro (x|⟨y,z⟩) (x'|⟨y',z'⟩) h
  · exact congrArg Sum.inl (congrArg Prod.snd h)
  · cases h
  · cases h
  · obtain ⟨rfl,rfl⟩ := append_eq (show Fin.append y z = Fin.append y' z' from congrArg Prod.snd h)
    rfl

/-- Each edge in a copy of the host-subgraph pattern has an orientation in the host,
regardless of the orientation induced on any other component of the same pattern. -/
theorem oriented_edge {W X Y Z : Type*} {G : SimpleGraph W} {f : X → Y → Z}
    (g : G.Copy (host f)) (e : G.edgeSet) :
    ∃ (l r : W) (x : X) (y : Y), g l = .inl x ∧ g r = .inr (y, f x y) ∧
      (g.mapEdgeSet e).val = s(.inl x,.inr (y, f x y)) ∧ G.Adj l r := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ v w =>
    have hadj : (host f).Adj (g v) (g w) := g.toHom.map_adj (show G.Adj v w from he)
    cases hv : g v with
    | inl x =>
      cases hw : g w with
      | inl x' => rw [hv, hw] at hadj; exact False.elim hadj
      | inr yz =>
        obtain ⟨y,z⟩ := yz
        have hh : f x y = z := by rw [hv,hw] at hadj; exact hadj
        subst z
        refine ⟨v,w,x,y,hv,hw,?_,he⟩
        change s(g v, g w) = _; rw [hv,hw]
    | inr yz =>
      obtain ⟨y,z⟩ := yz
      cases hw : g w with
      | inr yz' => rcases yz' with ⟨y',z'⟩; rw [hv, hw] at hadj; exact False.elim hadj
      | inl x =>
        have hh : f x y = z := by rw [hv,hw] at hadj; exact hadj
        subst z
        refine ⟨w,v,x,y,hw,hv,?_, (show G.Adj v w from he).symm⟩
        change s(g v, g w) = _; rw [hv,hw,Sym2.eq_swap]

/-- The sites of `m` different edges are distinct. The coordinates of sites, outputs
and observed vertices all use a common pool of `card W * (c+a)` scalars. -/
theorem copy_sites {a c m D : ℕ} {W F : Type*} [Fintype W] {G : SimpleGraph W}
    {f : Coord ((c+a)+c) F → Coord a F}
    (g : G.Copy (host (fun x y => f (Fin.append x y : Coord ((c+a)+c) F))))
    (edge : Fin m ↪ G.edgeSet) (hd : Fintype.card W * (c+a) = D) :
    ∃ (v : Fin D → F) (site : Fin m → Coord ((c+a)+c) F), Injective site ∧
      (∀ e j, site e j ∈ Set.range v) ∧ (∀ z e, f (site e) z ∈ Set.range v) ∧
      ∀ (w : W) j, label (g w) j ∈ Set.range v := by
  classical
  let eqv : W × Fin (c+a) ≃ Fin D := Fintype.equivFinOfCardEq (by simpa using hd)
  let v (i : Fin D) := label (g (eqv.symm i).1) (eqv.symm i).2
  have hv (w : W) (j : Fin (c+a)) : label (g w) j ∈ Set.range v :=
    ⟨eqv (w,j), by simp [v]⟩
  choose l r x y hl hr he _hadj using fun i => oriented_edge g (edge i)
  refine ⟨v, fun i => Fin.append (x i) (y i), ?_, ?_, ?_, hv⟩
  · intro i i' hij
    obtain ⟨hx,hy⟩ := append_eq hij
    apply edge.injective <| g.mapEdgeSet.injective <| Subtype.ext ?_
    rw [he, he, hx, hy]
  · intro e j
    cases j using Fin.addCases with
    | left j => simpa [hl,label] using hv (l e) j
    | right j => simpa [hr,label] using hv (r e) (Fin.castAdd a j)
  · intro z e
    simpa [hr,label] using hv (r e) (Fin.natAdd c z)

theorem count_of_projections {a c h L : ℕ} {F : Type*} [DecidableEq F]
    (w : Fin h → Vertex a c F) (hw : Injective w)
    (hS : ∀ j, (Finset.univ.image (fun i => label (w i) j)).card ≤ L) :
    h ≤ 2 * L ^ (c+a) := by
  classical
  let S (j : Fin (c+a)) := Finset.univ.image (fun i => label (w i) j)
  let f (i : Fin h) : Bool × ((j : Fin (c+a)) → S j) :=
    ((w i).isLeft, fun j => ⟨label (w i) j, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hi : Injective f := by
    intro i i' he
    have hfst : (f i).1 = (f i').1 := congrArg Prod.fst he
    apply hw <| tag_label_injective (Prod.ext hfst ?_)
    exact funext fun j => congrArg Subtype.val (congrFun (congrArg Prod.snd he) j)
  have hh := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
    Fintype.card_coe] at hh
  apply hh.trans <| Nat.mul_le_mul_left 2 ?_
  exact (Finset.prod_le_prod' (fun i _ => hS i)).trans_eq (by simp)


open SimpleGraph Function Erdos571.Functional Erdos571.RootPower

/-- In a power copy, the observations at one specified nonroot and coordinate form a
short projection: injective tuples of scalar values select pairwise different copies. -/
theorem power_free_of_guard {R A F : Type*} [Fintype R] [Fintype A] {a c s L : ℕ}
    (T : SimpleGraph (R ⊕ A)) (hroot : ∀ r r' : R, ¬ T.Adj (.inl r) (.inl r'))
    (nonroot : A) (ha : Fintype.card A = a) (hb : Nat.card T.edgeSet = c+a)
    {f : Coord ((c+a)+c) F → Coord a F}
    (guard : PoolGuard f ((Fintype.card R + s*a)*(c+a)) s (s*(c+a)) L)
    (h : ℕ) (hh : 2 * L^(c+a) < h) :
    (graph T h).Free (host (fun x y => f (Fin.append x y))) := by
  classical
  rintro ⟨g⟩
  let w (i : Fin h) : Vertex a c F := g (.inr (i,nonroot))
  have hw : Injective w := fun i i' he => congrArg Prod.fst (Sum.inr.inj (g.injective he))
  apply hh.not_ge (count_of_projections w hw (fun j => ?_))
  apply guard
  intro u hu hi
  have hch (i : Fin s) : ∃ t : Fin h, label (w t) j = u i := by
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp (hu i)
    exact ⟨t,ht⟩
  choose t ht using hch
  let pick : Fin s ↪ Fin h := ⟨t, fun i i' he => hi (by rw [← ht i, ← ht i', he])⟩
  let g' := g.comp (reindexCopy T pick)
  let eqv : Fin s × T.edgeSet ≃ Fin (s*(c+a)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin,
      Fintype.card_eq_nat_card (α := T.edgeSet), hb])
  let edge := eqv.symm.toEmbedding.trans (edgeMap T hroot s)
  obtain ⟨v,site,hin,hs,hf,hv⟩ := copy_sites (f := f) g' edge (D := (Fintype.card R+s*a)*(c+a))
    (by simp [ha])
  refine ⟨v,site,hin,hs,hf,fun i => ?_⟩
  rw [← ht i]
  exact hv (.inr (i,nonroot)) j

/-- Explicit finite fields: with `s=r*b+2`, `m=s*b`, any prime `p>m²(b+c)`
works as the base. All sufficiently large extensions have a single functional graph
avoiding all sufficiently high powers. The two thresholds do not depend on the extension. -/
theorem power_free_galoisFields {R A : Type*} [Fintype R] [Fintype A] {a c p : ℕ} [Fact p.Prime]
    (T : SimpleGraph (R ⊕ A)) (hroot : ∀ r r' : R, ¬ T.Adj (.inl r) (.inl r'))
    (nonroot : A) (ha : Fintype.card A = a) (hb : Nat.card T.edgeSet = c+a)
    (hbase : ((Fintype.card R * (c+a) + 2) * (c+a))^2 * ((c+a)+c) < p) :
    ∃ H Q : ℕ, ∀ k : ℕ, k ≠ 0 → Q < p^k →
      ∃ f : Coord (c+a) (GaloisField p k) → Coord c (GaloisField p k) → Coord a (GaloisField p k),
        ∀ h : ℕ, H ≤ h → (graph T h).Free (host f) := by
  classical
  let b := c+a
  let s := Fintype.card R * b + 2
  let m := s*b
  have small : (Fintype.card R + s*a)*b+1 < s + a*m := by
    rw [Nat.add_mul, mul_assoc, mul_comm a b, ← mul_assoc]
    rw [mul_comm (s*b) a]
    dsimp only [m, s]; omega
  obtain ⟨L,Q,hgood⟩ := scalar_pool_guard (a := a) (m := m) (k := b+c) (ZMod p)
    (by rwa [ZMod.card]) small
  refine ⟨2*L^b+1,Q,?_⟩
  intro k hk hQ
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = p^k := Fintype.card_eq_nat_card.trans (GaloisField.card p k hk)
  obtain ⟨C,hC⟩ := hgood F (hc ▸ hQ)
  refine ⟨fun x y => evaluator C (Fin.append x y), fun h hh => ?_⟩
  exact power_free_of_guard T hroot nonroot ha hb hC h hh


open SimpleGraph Function Filter Erdos571.Functional

private theorem matching_unique_neighbor {X Y : Type*} [Subsingleton Y]
    {l w w' : X ⊕ Y × X} (h : (host (fun (x : X) (_ : Y) => x)).Adj l w)
    (h' : (host (fun (x : X) (_ : Y) => x)).Adj l w') : w = w' := by
  rcases l with x|⟨y,z⟩ <;> rcases w with x₁|⟨y₁,z₁⟩ <;> rcases w' with x₂|⟨y₂,z₂⟩ <;>
    simp_all [host]
  exact Subsingleton.elim _ _

/-- Any pattern with two distinct edges is avoided by either a star or a matching. -/
theorem linear_host {W X Y : Type*} [Subsingleton Y] (z₀ : X)
    (G : SimpleGraph W) (e d : G.edgeSet) (hed : e ≠ d) :
    ∃ f : X → Y → X, G.Free (host f) := by
  classical
  by_cases h : ∃ r l l' : W, G.Adj r l ∧ G.Adj r l' ∧ l ≠ l'
  · obtain ⟨r,l,l',hl,hl',hne⟩ := h
    refine ⟨fun x _ => x,?_⟩
    rintro ⟨g⟩
    exact hne (g.injective (matching_unique_neighbor (g.toHom.map_adj hl) (g.toHom.map_adj hl')))
  · refine ⟨fun _ _ => z₀,?_⟩
    rintro ⟨g⟩
    obtain ⟨l,r,x,y,hl,hr,he,ha⟩ := oriented_edge g e
    obtain ⟨l',r',x',y',hl',hr',hd,ha'⟩ := oriented_edge g d
    obtain rfl : y = y' := Subsingleton.elim _ _
    obtain rfl : r = r' := g.injective (hr.trans hr'.symm)
    have hll : l = l' := by by_contra hn; exact h ⟨r,l,l',ha.symm,ha'.symm,hn⟩
    subst l'
    have hxx := Sum.inl.inj (hl.symm.trans hl')
    exact hed (g.mapEdgeSet.injective (Subtype.ext (by rw [he,hd,hxx])))

theorem linear_of_two_edges {W : Type*} (G : SimpleGraph W) (e d : G.edgeSet) (hed : e ≠ d) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ)) (fun n : ℕ => (extremalNumber n G : ℝ)) := by
  have h := isBigO_from_host G (a := 1) (b := 1) (c := 0) (q := 2) (by decide) rfl (by decide) (by
    apply Filter.Eventually.of_forall
    intro k
    let F := Fin (2^k)
    refine ⟨F,inferInstance,Fintype.card_fin _,?_⟩
    let z₀ : Coord 1 F := fun _ => ⟨0, pow_pos (by decide) _⟩
    exact linear_host (Y := Coord 0 F) z₀ G e d hed)
  simpa using h


open SimpleGraph Filter Erdos571.RootPower Erdos571.Functional
open scoped Asymptotics

/-- The finite fields of cardinalities `p^k` are sufficiently closely spaced for the
functional-host sampling lemma to give the lower estimate at every large vertex count. -/
theorem dense_power_lower {R A : Type*} [Fintype R] [Fintype A] {a c : ℕ}
    (T : SimpleGraph (R ⊕ A)) (hroot : ∀ r r' : R, ¬ T.Adj (.inl r) (.inl r'))
    (nonroot : A) (ha : Fintype.card A = a) (hb : Nat.card T.edgeSet = c+a) (hbpos : 0 < c+a) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / (c+a : ℕ))) =O[atTop]
        (fun n : ℕ => (extremalNumber n (graph T h) : ℝ)) := by
  classical
  obtain ⟨p,hp₀,hp⟩ := Nat.exists_infinite_primes
    (((Fintype.card R * (c+a) + 2) * (c+a))^2 * ((c+a)+c) + 1)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨H,Q,hgood⟩ := power_free_galoisFields (p := p) T hroot nonroot ha hb hp₀
  refine ⟨H,fun h hh => ?_⟩
  have hexp : (2 : ℝ) - (a : ℝ) / (c+a : ℕ) = 1 + (c : ℝ) / (c+a : ℕ) := by
    field_simp [Nat.cast_ne_zero.mpr hbpos.ne']; push_cast; ring
  rw [hexp]
  apply isBigO_from_host (graph T h) hbpos rfl hp.one_lt
  filter_upwards [eventually_ge_atTop (Q+1)] with k hk
  have hk₀ : k ≠ 0 := by omega
  have hQ : Q < p^k := (show Q ≤ k from by omega).trans_lt
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le k))
  obtain ⟨f,hf⟩ := hgood k hk₀ hQ
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  exact ⟨F,inferInstance,Fintype.card_eq_nat_card.trans (GaloisField.card p k hk₀),f,hf h hh⟩

private theorem rpow_le_linear {t : ℝ} (ht : t ≤ 1) :
    (fun n : ℕ => (n : ℝ)^t) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Nat.abs_cast, one_mul, Real.rpow_one] using!
    Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast hn) ht

/-- **Single canonical power lower bound.** `R` are the shared roots, `A` the
nonroots, and `b = Nat.card T.edgeSet > 0`. No balance, connectivity, or even
bipartiteness hypothesis is needed for the lower bound. With no edges the power
is edgeless and admits no such bound. -/
theorem canonical_power_lower {R A : Type*} [Finite R] [Finite A]
    (T : SimpleGraph (R ⊕ A)) (hroot : ∀ r r' : R, ¬ T.Adj (.inl r) (.inl r'))
    (hedge : 0 < Nat.card T.edgeSet) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      (fun n : ℕ => (n : ℝ) ^ (2 - (Nat.card A : ℝ) / (Nat.card T.edgeSet : ℝ))) =O[atTop]
        (fun n : ℕ => (extremalNumber n (graph T h) : ℝ)) := by
  classical
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite A
  let a := Nat.card A
  let b := Nat.card T.edgeSet
  obtain ⟨e⟩ := (Nat.card_pos_iff.mp hedge).1
  obtain ⟨w,_⟩ := exists_inr_mem_edge T hroot e
  by_cases hab : a ≤ b
  · let c := b-a
    have hca : c+a = b := Nat.sub_add_cancel hab
    have low := dense_power_lower (a := a) (c := c) T hroot w Fintype.card_eq_nat_card hca.symm
      (hca ▸ hedge)
    simpa only [hca] using low
  · refine ⟨2,fun h hh => ?_⟩
    let i : Fin h := ⟨0,by omega⟩
    let j : Fin h := ⟨1,by omega⟩
    let em := edgeMap T hroot h
    have hne : em (i,e) ≠ em (j,e) := by
      intro hx
      have := congrArg (fun t : Fin h × T.edgeSet => t.1.val) (em.injective hx)
      exact Nat.zero_ne_one this
    apply Asymptotics.IsBigO.trans (g := fun n : ℕ => (n : ℝ)) ?_
      (linear_of_two_edges (graph T h) _ _ hne)
    apply rpow_le_linear
    have hdiv : (1 : ℝ) ≤ (a : ℝ)/b := by
      apply (le_div_iff₀ (show (0 : ℝ) < b by exact_mod_cast hedge)).2
      rw [one_mul]; exact_mod_cast (le_of_not_ge hab)
    change 2 - (a : ℝ)/b ≤ 1; linarith

/-- A convenient `Fin`-labelled, `edgeFinset.card` interface. -/
theorem canonical_power_lower_fin {r a b : ℕ} (T : SimpleGraph (Fin r ⊕ Fin a)) [DecidableRel T.Adj]
    (hroot : ∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y)) (hcard : T.edgeFinset.card = b)
    (hb : 0 < b) : ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b)) =O[atTop]
        (fun n : ℕ => (extremalNumber n (graph T h) : ℝ)) := by
  have hc : Nat.card T.edgeSet = b := by rw [Nat.card_eq_fintype_card, card_edgeSet, hcard]
  simpa only [hc, Nat.card_fin] using canonical_power_lower T hroot (hc ▸ hb)

/-- Integration harness. An upper bound for arbitrarily high powers of this *one*
rooted bipartite graph now suffices; there is no family-to-single-graph step hidden here. -/
theorem realize_of_power_upper {R A : Type*} [Finite R] [Finite A] (α : ℝ)
    (T : SimpleGraph (R ⊕ A)) (hB : T.IsBipartite)
    (hroot : ∀ r r' : R, ¬ T.Adj (.inl r) (.inl r')) (hb : 0 < Nat.card T.edgeSet)
    (hα : α = 2 - (Nat.card A : ℝ) / (Nat.card T.edgeSet : ℝ))
    (upper : ∀ H : ℕ, ∃ h : ℕ, H ≤ h ∧
      (fun n : ℕ => (extremalNumber n (graph T h) : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^α)) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      (fun n : ℕ => (extremalNumber n G : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)^α) := by
  classical
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite A
  obtain ⟨H,hH⟩ := canonical_power_lower T hroot hb
  obtain ⟨h,hh,hU⟩ := upper H
  have hθ := hU.antisymm (by simpa only [hα] using hH h hh)
  let e := Fintype.equivFin (R ⊕ Fin h × A)
  refine ⟨_,(graph T h).map e.toEmbedding,(RootPower.isBipartite T h hB).map e.toEmbedding,?_⟩
  have hr (n : ℕ) : extremalNumber n (graph T h) = extremalNumber n ((graph T h).map e.toEmbedding) :=
    extremalNumber_congr_right (SimpleGraph.Iso.map e (graph T h))
  simpa only [hr] using hθ

#print axioms canonical_power_lower
#print axioms realize_of_power_upper
end Erdos571.LowerGraph
