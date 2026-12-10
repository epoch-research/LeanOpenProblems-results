import FormalConjecturesUtil

/-!
# Constant and moving roles in repeated finite patterns

The first ultrapower produces infinitely many labeled realizations which share
one whole roster; the second varies that realization.  Disjointness of the
other rosters ensures **each** individual site outside the shared roster has
at least one coordinate transcendental over the first field.
-/

noncomputable section
open Filter Finset Polynomial
namespace Erdos104.StaticGerms

abbrev H := (hyperfilter ℕ : Filter ℕ)
abbrev Scalar (R : Type*) := Germ H R

/-- The diagonal copy of the old scalar field. -/
noncomputable def diag (R : Type*) [CommSemiring R] : R →+* Scalar R :=
  (Germ.coeRingHom H).comp (Pi.constRingHom ℕ R)

noncomputable scoped instance scalarAlgebra (R : Type*) [CommSemiring R] : Algebra R (Scalar R) :=
  (diag R).toAlgebra

private lemma germEval {R : Type*} [CommRing R] (p : R[X]) (f : ℕ → R) :
    aeval (Germ.ofFun f : Scalar R) p = Germ.ofFun (fun n ↦ p.eval (f n)) := by
  rw [aeval_def,eval₂_eq_sum_range]
  conv_rhs => enter [1,n]; rw [eval_eq_sum_range]
  let F : ℕ → ℕ → R := fun i n ↦ p.coeff i * f n ^ i
  change _ = Germ.ofFun (fun n ↦ ∑ i ∈ range (p.natDegree+1), F i n)
  have eq : (fun n ↦ ∑ i ∈ range (p.natDegree+1), F i n) = ∑ i ∈ range (p.natDegree+1), F i := by
    funext n; simp only [Finset.sum_apply]
  rw [eq,← Germ.coe_coeRingHom, map_sum]
  rfl

/-- The diagonal scalar field is relatively algebraically closed in an ultrapower,
without requiring the field itself to be algebraically closed. -/
theorem eq_diagonal_of_algebraic {R : Type*} [Field R] {a : Scalar R} (ha : IsAlgebraic R a) :
    ∃ c : R, a = diag R c := by
  classical
  revert ha
  refine Germ.inductionOn a ?_
  intro f hf
  obtain ⟨p,hp,heval⟩ := hf
  rw [germEval] at heval
  have he : ∀ᶠ n in H, p.IsRoot (f n) := Germ.coe_eq.mp heval
  obtain ⟨c,_,hc⟩ := Ultrafilter.eventually_exists_mem_iff (f:=hyperfilter ℕ)
    (P:=fun c n ↦ f n=c) (finite_setOfPred_isRoot hp) |>.mp (he.mono fun n hn ↦ ⟨f n,hn,rfl⟩)
  exact ⟨c,Germ.coe_eq.mpr hc⟩

abbrev Pt (R : Type*) := R×R

def pt {R : Type*} (x : ℕ → Pt R) : Pt (Scalar R) :=
  (Germ.ofFun (fun i ↦ (x i).1), Germ.ofFun (fun i ↦ (x i).2))

theorem pt_eq_iff {R : Type*} {x y : ℕ → Pt R} : pt x = pt y ↔ x =ᶠ[H] y := by
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact (Germ.coe_eq.mp h₁).and (Germ.coe_eq.mp h₂) |>.mono fun _ z ↦ Prod.ext z.1 z.2
  · exact fun h ↦ ⟨Germ.coe_eq.mpr (h.mono fun _ ↦ congrArg Prod.fst),
      Germ.coe_eq.mpr (h.mono fun _ ↦ congrArg Prod.snd)⟩

theorem pt_ne {R : Type*} {f g : ℕ → Pt R} (h : ∀ᶠ n in H, f n ≠ g n) : pt f ≠ pt g :=
  fun eq ↦ (Ultrafilter.eventually_not.mp h) (pt_eq_iff.mp eq)

/-- This uses injectivity in the *plane*, allowing horizontal or vertical repetitions. -/
theorem some_transcendental {R : Type*} [Field R] {x : ℕ → Pt R} (h : Function.Injective x) :
    Transcendental R (pt x).1 ∨ Transcendental R (pt x).2 := by
  classical
  by_contra! hn
  obtain ⟨a,ha⟩ := eq_diagonal_of_algebraic (not_not.mp hn.1)
  obtain ⟨b,hb⟩ := eq_diagonal_of_algebraic (not_not.mp hn.2)
  have he : pt x = pt (fun _ ↦ (a,b)) := Prod.ext ha hb
  have hfin := (Set.finite_singleton (a,b)).preimage h.injOn
  exact hfin.notMem_hyperfilter (pt_eq_iff.mp he)

/-- Polynomial encoding of unit distance valid over every ordered field. -/
def UnitPair {R : Type*} [Ring R] (u v : Pt R) := (u.1-v.1)^2+(u.2-v.2)^2=1

theorem lift_unit {R : Type*} [Ring R] {x y : ℕ → Pt R}
    (h : ∀ᶠ i in H, UnitPair (x i) (y i)) : UnitPair (pt x) (pt y) := by
  exact Germ.coe_eq.mpr h

/-- Joint lifting over a roster with distinct sites. -/
theorem lift_injective {R S : Type*} (x : ℕ → S → Pt R) (h : ∀ᶠ i in H, Function.Injective (x i)) :
    Function.Injective (fun s ↦ pt (fun i ↦ x i s)) := by
  intro s t; contrapose!; exact fun st ↦ pt_ne (h.mono fun _ hi ↦ hi.ne st)

/-- A finite labeled pattern; the inactive ambient slots permit padding without
introducing fictitious centers or sites. The incidence graph may have further
flags; every recorded flag is retained, not just a chosen witness equation. -/
structure Profile (S E : Type*) where
  sites : Finset S
  marks : Finset E
  flags : Finset (E×S)
  deriving DecidableEq, Fintype

/-- Ordinary planar coordinates for the site and center slots. -/
structure Place (R S E : Type*) where
  site : S → Pt R
  center : E → Pt R

namespace Place
variable {R S E : Type*}

/-- Distinctness on the two active rosters and the literal unit equation on every flag. -/
structure Proper [Ring R] (P : Profile S E) (D : Place R S E) : Prop where
  sites : Set.InjOn D.site ↑P.sites
  centers : Set.InjOn D.center ↑P.marks
  unit : ∀ e ∈ P.flags, UnitPair (D.center e.1) (D.site e.2)

def lift (D : ℕ → Place R S E) : Place (Scalar R) S E where
  site s := pt (fun i ↦ (D i).site s)
  center e := pt (fun i ↦ (D i).center e)

lemma proper_lift [Ring R] (D : ℕ → Place R S E) {P : Profile S E}
    (h : ∀ᶠ n in H, (D n).Proper P) : (lift D).Proper P where
  sites a ha b hb := by contrapose!; exact fun ab ↦ pt_ne (h.mono fun _ hi ↦ fun hh ↦ ab (hi.sites ha hb hh))
  centers a ha b hb := by contrapose!; exact fun ab ↦ pt_ne (h.mono fun _ hi ↦ fun hh ↦ ab (hi.centers ha hb hh))
  unit e he := lift_unit (h.mono (fun _ hi ↦ hi.unit e he))

end Place

private def clip (n r : ℕ) : Fin (n+1) := ⟨min r n, Nat.lt_succ_of_le (min_le_right ..)⟩

/-- All sites in `C` are literal pairs over the first field; every individual
remaining active site has a coordinate transcendental over it. -/
structure Motion {R S E : Type*} [Field R] (P : Profile S E) (C : Set S) (D : Place (Scalar R) S E) : Prop where
  proper : D.Proper P
  fixed : ∀ s ∈ P.sites, s ∈ C → ∃ a b : R, D.site s = (diag R a, diag R b)
  moving : ∀ s ∈ P.sites, s ∉ C → Transcendental R (D.site s).1 ∨ Transcendental R (D.site s).2

/-- The first limit is simultaneous in *all finite replica numbers*. The
second limit moves these replicas; thus the constants are the entire first
field, not just the scalars from the original coordinate field. -/
theorem of_repeated {R S E : Type*} [Field R] (P : Profile S E) (C : Set S)
    (D : (n : ℕ) → Fin (n+1) → Place R S E)
    (hv : ∀ n j, (D n j).Proper P)
    (hc : ∀ n j j', ∀ s ∈ P.sites, s ∈ C → (D n j).site s = (D n j').site s)
    (hm : ∀ n j j', j ≠ j' → ∀ s ∈ P.sites, s ∉ C → (D n j).site s ≠ (D n j').site s) :
    ∃ Z : Place (Scalar (Scalar R)) S E, Motion P C Z := by
  let F r := Place.lift (fun n ↦ D n (clip n r))
  have hproper r : (F r).Proper P := Place.proper_lift _ (Eventually.of_forall (fun n ↦ hv n _))
  refine ⟨Place.lift F, Place.proper_lift _ (Eventually.of_forall hproper), ?_, ?_⟩
  · intro s hs sc
    refine ⟨((F 0).site s).1,((F 0).site s).2,?_⟩
    apply pt_eq_iff.mpr
    apply Eventually.of_forall; intro r
    exact pt_eq_iff.mpr (Eventually.of_forall (fun n ↦ hc n _ _ s hs sc))
  · intro s hs sc
    apply some_transcendental
    intro r t
    contrapose!; intro rt
    apply pt_ne
    apply Nat.hyperfilter_le_atTop
    filter_upwards [eventually_ge_atTop (max r t)] with n hn
    refine hm n _ _ ?_ s hs sc
    intro eq; apply rt
    simpa only [clip, min_eq_left ((le_max_left r t).trans hn),
      min_eq_left ((le_max_right r t).trans hn)] using congrArg Fin.val eq

/-- Uniform pattern selection for a ragged array. We need no bound on the
number of different *coordinate realizations*, only a finite combinatorial
signature type. -/
theorem replicated_code {I F : Type*} [Fintype F] {J : I → Type*}
    (blocks : (i : I) → Finset (J i)) (code : (i:I) → J i → F)
    (hun : ∀ m : ℕ, ∃ i, m ≤ (blocks i).card) :
    ∃ s : F, ∀ m : ℕ, ∃ i, ∃ f : Fin m ↪ J i,
      ∀ j, f j ∈ blocks i ∧ code i (f j) = s := by
  classical
  let fiber i s := (blocks i).filter (fun j ↦ code i j=s)
  have H : ∃ s, ∀ m : ℕ, ∃ i, m ≤ (fiber i s).card := by
    by_contra! hn
    choose M hM using hn
    obtain ⟨i,hi⟩ := hun (1+∑ s, M s)
    have ht : (blocks i).card ≤ ∑ s, M s := by
      rw [card_eq_sum_card_fiberwise (t:=univ) (f:=code i) (fun j _ ↦ mem_univ _)]
      exact sum_le_sum (fun s _ ↦ (hM s i).le)
    omega
  obtain ⟨s,hs⟩ := H
  refine ⟨s,fun m ↦ ?_⟩
  obtain ⟨i,hi⟩ := hs m
  let g := (Fin.castLEEmb hi).trans (fiber i s).equivFin.symm.toEmbedding
  exact ⟨i,g.trans (Function.Embedding.subtype _),fun _ ↦ mem_filter.mp (g _).property⟩

/-- From arbitrary dense finite tiles of fixed bounded signature and unbounded
replica count in one row (each row may have its own static roster), extract
one ACTUALLY OCCURRING signature and a static-role realization of just that
signature, with its original mark count, over the real/ordered-field tower. -/
theorem transfer {R S E I : Type*} [Field R] [Fintype S] [Fintype E] {J : I → Type*}
    (blocks : (i:I) → Finset (J i)) (P : (i:I) → J i → Profile S E) (C : Set S)
    (D : (i:I) → J i → Place R S E)
    (hun : ∀ m : ℕ, ∃ i, m ≤ (blocks i).card)
    (hp : ∀ i, ∀ b ∈ blocks i, (D i b).Proper (P i b))
    (hc : ∀ i, ∀ b ∈ blocks i, ∀ b' ∈ blocks i, P i b=P i b' →
      ∀ s ∈ (P i b).sites, s ∈ C → (D i b).site s = (D i b').site s)
    (hm : ∀ i, ∀ b ∈ blocks i, ∀ b' ∈ blocks i, P i b=P i b' → b ≠ b' →
      ∀ s ∈ (P i b).sites, s ∉ C → (D i b).site s ≠ (D i b').site s) :
    ∃ q : Profile S E, (∃ i, ∃ b ∈ blocks i, P i b=q) ∧
      ∃ Z : Place (Scalar (Scalar R)) S E, Motion q C Z := by
  classical
  obtain ⟨q,hq⟩ := replicated_code blocks P hun
  choose I₀ f hf using hq
  obtain ⟨z,hz⟩ := of_repeated q C (fun n j ↦ D (I₀ (n+1)) (f _ j))
    (fun _ j ↦ (hf _ j).2 ▸ hp _ _ (hf _ j).1) (by
      intro n j t s hs sc; apply hc _ _ (hf _ j).1 _ (hf _ t).1 ((hf _ j).2.trans (hf _ t).2.symm) s _ sc
      simpa only [(hf _ j).2] using hs) (by
      intro n j t hne s hs sc
      apply hm _ _ (hf _ j).1 _ (hf _ t).1 ((hf _ j).2.trans (hf _ t).2.symm) ((f _).injective.ne hne) s _ sc
      simpa only [(hf _ j).2] using hs)
  exact ⟨q,⟨I₀ 1,f 1 0,(hf 1 0).1,(hf 1 0).2⟩, z,hz⟩

end Erdos104.StaticGerms

end
