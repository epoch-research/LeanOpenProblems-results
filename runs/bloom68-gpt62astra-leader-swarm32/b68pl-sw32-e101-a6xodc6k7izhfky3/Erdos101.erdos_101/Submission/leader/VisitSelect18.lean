import FormalConjecturesUtil
import Submission.FixedChart18

/-! From per-row forbidden lists to a simultaneous ordinary-tangent witness.
The exceptional static positions attached to a row depend on that row alone,
never on a pair or a triple of rows. -/

noncomputable section
namespace Erdos101.VisitSelect18

open Polynomial Erdos101.Tangent18 Erdos101.TangentCert18 Erdos101.FixedChart18

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- A cardinal bound tested on arbitrary finite subsets gives an actual finite
exception list, even when the surrounding family of points is not internal. -/
theorem realize_bound {α : Type*} (P : α → Prop) (B : ℕ)
    (h : ∀ S : Finset α, (∀ a ∈ S, P a) → S.card ≤ B) :
    ∃ S : Finset α, S.card ≤ B ∧ ∀a, a ∈ S ↔ P a := by
  classical
  let X := {a | P a}
  have hx : X.Finite := by
    by_contra hin
    obtain ⟨S,hSX,hc⟩ := Set.Infinite.exists_subset_card_eq (show X.Infinite from hin) (B+1)
    have := h S (fun a ha ↦ hSX ha); omega
  exact ⟨hx.toFinset,h _ (fun a ha ↦ hx.mem_toFinset.mp ha),fun _ ↦ hx.mem_toFinset⟩

/-- An ordinary tangent line through `(A.1,A.2)`, with nonvertical tangent
contact at an abscissa distinct from that of `A`. -/
structure Contact (f : Bi k) (A : k × k) (m q : k) : Prop where
  different : q≠A.1
  ordinary : Ordinary (slice f m (A.2-m*A.1)) q
  nonvertical : (slice f.derivative m (A.2-m*A.1)).eval q ≠ 0

/-- The simple numerical intersection bound provided by one-sided plane Bézout. -/
def Cuts (f : Bi k) := ∀ D : ℕ, ∃ M : ℕ, ∀ h : Bi k, Format D h → ¬ f∣h →
  ∀ S : Finset (k × k), (∀p∈S, point f p.1 p.2=0 ∧ point h p.1 p.2=0) → S.card ≤ M

/-- The (all-tangents, not exists-a-tangent) bounded exceptional sets for one
prescribed affine point and one prescribed direction. These follow from the
polar count; the same `M` works for every choice. -/
def BadRays (f : Bi k) := ∃ M : ℕ,
    (∀ p : k × k, ∃ T : Finset (k × k), T.card ≤ M ∧ ∀ A, point f A.1 A.2=0 → A ∉ T →
      ∀ m q, Contact f A m q → p.2 ≠ m*p.1+(A.2-m*A.1)) ∧
    (∀ u : k, ∃ T : Finset (k × k), T.card ≤ M ∧ ∀ A, point f A.1 A.2=0 → A ∉ T →
      ∀ m q, Contact f A m q → m ≠ u)

/-- Use the common representative if `f` divides the row's irreducible form. -/
noncomputable def representative (f g : Bi k) := by classical exact if f ∣ g then f else g

lemma representative_vanish {L : Type*} [Field L] [Algebra k L] {f g : Bi k}
    (hf : Irreducible f) (hg : Irreducible g) {x y : L} (hh : point g x y=0) :
    point (representative f g) x y=0 := by
  classical
  unfold representative; split_ifs with h
  · obtain ⟨a,ha⟩ := hf.dvd_symm hg h
    rw [ha,← Erdos101.Specialize18.atXY_apply, map_mul,Erdos101.Specialize18.atXY_apply (g := g),hh,zero_mul]
  · exact hh

/-- The exact section and guard clauses used by `MovingPencil.guarded_contradiction`.
This is indexed by the actual three row polynomials, points, and direction lists. -/
structure Witness (p : Fin 3 → Bi k) (Pts : Fin 3 → Finset (k × k)) (Sl : Fin 3 → Finset k)
    (A : k × k) (m q : k) : Prop where
  contact : Contact (p 0) A m q
  common : ∀ i z, (slice (p i) m (A.2-m*A.1)).eval z=0 →
    (slice (p i) m (A.2-m*A.1)).derivative.eval z=0 → z=q ∧ p i=p 0
  points : ∀ i w, w∈Pts i → w.2 ≠ m*w.1 + (A.2-m*A.1)
  slope : ∀ i, m∉Sl i

/-- If two specified rows visit a common curve, attach uniformly bounded exception
sets of static centers to every moving label, independent of all other labels. Any
incidence on the common curve avoiding all three sets has a tangent witness usable
in the local jet collision. No cardinality bound on the row register and no common
monic chart for the `g` family are needed. -/
theorem atlas {α : Type*} (f : Bi k) (g : α → Bi k) (D C : ℕ)
    (hm : f.Monic) (hir : Irreducible f) (h3 : 3 ≤ f.natDegree) (hd : f.natDegree ≤ D)
    (hxy : ∀ i ≤ f.natDegree, (f.coeff i).natDegree ≤ f.natDegree - i)
    (hgir : ∀ a, Irreducible (g a)) (hg : ∀ a, Format D (g a))
    (hcuts : Cuts f) (hpolar : BadRays f) (P : α → Finset (k × k)) (S : α → Finset k)
    (hP : ∀a, (P a).card ≤ C) (hS : ∀a, (S a).card ≤ C) :
    ∃ (M : ℕ) (bad : α → Finset (k × k)), (∀a,(bad a).card ≤ M) ∧
      ∀ (a : Fin 3 → α) (A : k × k), f ∣ g (a 0) → f ∣ g (a 1) → point f A.1 A.2=0 →
      (∀i,A∉bad (a i)) → ∃ m q : k, Witness (representative f ∘ g ∘ a) (P ∘ a) (S ∘ a) A m q := by
  classical
  obtain ⟨B,hB⟩ := good_centers k D 0 0
  obtain ⟨N,hN⟩ := hcuts B
  let test (a : α) := if f∣g a then (1:Bi k) else g a
  have ht (a : α) : Format D (test a) := by
    unfold test; split_ifs
    · refine ⟨by simp, fun i ↦ ?_⟩
      change ((1:k[X][X]).coeff i).natDegree ≤ D
      cases i <;> simp [coeff_one]
    · exact hg a
  have hh (a : α) : test a=1 ∨ Irreducible (test a) ∧ ¬f∣test a := by
    dsimp only [test]; split_ifs with h
    · exact .inl rfl
    · exact .inr ⟨hgir a,h⟩
  let pz : Fin 0 → k × k := Fin.elim0
  let sz : Fin 0 → k := Fin.elim0
  choose h hfmt hnd hgood using fun a ↦ hB f (test a) hm hir h3 hd hxy (ht a) (hh a) pz sz
  choose cut hcut hcutmem using fun a ↦ realize_bound _ N (hN (h a) (hfmt a) (hnd a))
  obtain ⟨L,hpt,hsl⟩ := hpolar
  choose U hU hUgood using hpt
  choose V hV hVgood using hsl
  let bad (a : α) := cut a ∪ (P a).biUnion U ∪ (S a).biUnion V
  have hb (a : α) : (bad a).card ≤ N+2*C*L := by
    have h₁ := Finset.card_biUnion_le_card_mul (P a) U L (fun i _ ↦ hU i)
    have h₂ := Finset.card_biUnion_le_card_mul (S a) V L (fun i _ ↦ hV i)
    calc
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ ((cut a).card+((P a).biUnion U).card)+((S a).biUnion V).card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ (N+C*L)+C*L := by gcongr <;> first | exact hcut a | exact h₁.trans (Nat.mul_le_mul_right _ (hP _)) | exact h₂.trans (Nat.mul_le_mul_right _ (hS _))
      _ = _ := by ring
  refine ⟨_,bad,hb,fun a A h₀ h₁ hf hA ↦ ?_⟩
  have hA' (i : Fin 3) := hA i
  simp only [bad,Finset.mem_union,Finset.mem_biUnion,not_or,not_exists,not_and] at hA'
  have hnot : point (h (a 2)) A.1 A.2≠0 := fun hz ↦ (hA' 2).1.1 ((hcutmem _ _).mpr ⟨hf,hz⟩)
  obtain ⟨m,b,q,hl,hdif,hord,hny,hsim,_⟩ := hgood (a 2) A.1 A.2 hf hnot
  have hb : b=A.2-m*A.1 := by linear_combination hl
  subst b
  have hc : Contact f A m q := ⟨hdif,hord,hny⟩
  have hb₀ : representative f (g (a 0))=f := by simp [representative,h₀]
  have hb₁ : representative f (g (a 1))=f := by simp [representative,h₁]
  refine ⟨m,q,⟨by simpa [Function.comp_def,hb₀] using hc,?_,?_,?_⟩⟩
  · intro i z hz hdv
    change (slice (representative f (g (a i))) m (A.2-m*A.1)).eval z=0 at hz
    change (slice (representative f (g (a i))) m (A.2-m*A.1)).derivative.eval z=0 at hdv
    change z=q ∧ representative f (g (a i)) = representative f (g (a 0))
    rw [hb₀]
    by_cases hi : f ∣ g (a i)
    · simpa [representative,hi] using And.intro (hord.2.2.2 z (by simpa [representative,hi] using hz)
        (by simpa [representative,hi] using hdv)) (rfl : f=f)
    · have h2 : i=2 := by fin_cases i <;> simp_all
      subst i; exact (hsim z (by simpa [representative,test,hi] using hz) (by simpa [representative,test,hi] using hdv)).elim
  · intro i w hw; exact hUgood w A hf ((hA' i).1.2 _ hw) m q hc
  · intro i hms; exact hVgood m A hf ((hA' i).2 _ hms) m q hc rfl


/-- Escape arbitrarily prescribed, uniformly bounded, external per-row lists. The
`bad` argument order is that of `RealPatch24.real_escape`. -/
def Escapable {T R X : Type*} (Good : T → Prop) (A : T → X) (row : T → Fin 3 → R) :=
    ∀ bad : Fin 3 → R → Finset X, ∀ D : ℕ, (∀ s v,(bad s v).card ≤ D) →
      ∃ e, Good e ∧ ∀ s, A e ∉ bad s (row e s)

namespace Escapable

variable {T R X : Type*} {Good : T → Prop} {A : T → X} {row : T → Fin 3 →R}

lemma inhabited (h : Escapable Good A row) : ∃e,Good e := by
  obtain ⟨e,he,_⟩ := h (fun _ _ ↦ ∅) 0 (by simp); exact ⟨e,he⟩

/-- Recode the static coordinates injectively and the moving row registers arbitrarily;
slots can be reindexed by a fixed permutation, so the two visitors become slots 0,1. -/
lemma map {X' R' : Type*} (h : Escapable Good A row) (χ : X → X') (hχ : Function.Injective χ)
    (θ : R → R') (π : Equiv.Perm (Fin 3)) :
    Escapable Good (χ ∘ A) (fun e j ↦ θ (row e (π j))) := by
  classical
  intro bad D hB
  let old s r := (bad (π.symm s) (θ r)).preimage χ hχ.injOn
  have hD (s : Fin 3) (r : R) : (old s r).card ≤ D := by
    dsimp only [old]; rw [Finset.card_preimage]; exact (Finset.card_filter_le _ _).trans (hB _ _)
  obtain ⟨e,he,hout⟩ := h old D hD
  refine ⟨e,he,fun i inh ↦ hout (π i) ?_⟩
  simpa [old] using inh

end Escapable

variable {F : Type*} [Field F] [Algebra k F]

lemma point_cast (f : Bi k) (s t : k) : point f (algebraMap k F s) (algebraMap k F t) =
    algebraMap k F (point f s t) := by
  have hG : fiber f (algebraMap k F s) = (fiber f s).map (algebraMap k F) := by
    simp only [fiber,map_map]; congr 1; ext <;> simp
  simp only [point,hG, eval_map, eval₂_at_apply]

/-- In one true finite-position moving pencil, the static center and the first two
moving roots are all distinct. Thus this case cannot be a conic, independently
of any specialization of the third row. -/
lemma visited_degree {f : Bi k} (hm : f.Monic) (hi : Irreducible f)
    (hxy : ∀ i ≤ f.natDegree, (f.coeff i).natDegree ≤ f.natDegree-i)
    (s t : k) (u : F) (hu : Transcendental k u) (x y : Fin 3 → F)
    (ht : ∀i, Transcendental k (x i)) (h₀₁ : x 0≠x 1)
    (line : ∀i, y i = u*(x i-algebraMap k F s) + algebraMap k F t)
    (hs : point f s t=0) (h₀ : point f (x 0) (y 0)=0) (h₁ : point f (x 1) (y 1)=0) :
    3 ≤ f.natDegree := by
  let r := algebraMap k F s
  let v := algebraMap k F t
  have hh (i : Fin 3) : x i ≠ r := fun h ↦ ht i (h ▸ isAlgebraic_algebraMap s)
  have he (i : Fin 3) : u*x i+(v-u*r)=y i := by rw [line]; dsimp [r,v]; ring
  apply at_least_three f hm hi u (v-u*r) hu hxy ![r,x 0,x 1]
  · intro a b h; fin_cases a <;> fin_cases b <;> simp_all [eq_comm (a := r)]
  · intro i; fin_cases i
    · change point f r (u*r+(v-u*r)) = 0
      rw [show u*r+(v-u*r)=v by ring]; exact (point_cast f s t).trans (by simp [hs])
    · change point f (x 0) (u*x 0 + (v-u*r))=0; rwa [he]
    · change point f (x 1) (u*x 1 + (v-u*r))=0; rwa [he]

/-- End of the dense visiting branch in algebraic coordinates. `Escapable` is
provided directly by the real-patch escape on the true external row IDs; `crash`
is precisely the section/guard clauses of the moving pencil jet theorem. -/
theorem contradiction {T R : Type*} (Good : T → Prop) (A : T → k × k) (r : T → Fin 3 → R)
    (escape : Escapable Good A r) (f : Bi k) (g : R → Bi k) (D C : ℕ)
    (hm : f.Monic) (hir : Irreducible f) (hd : f.natDegree ≤ D)
    (hxy : ∀ i ≤ f.natDegree, (f.coeff i).natDegree ≤ f.natDegree-i)
    (hgir : ∀a, Irreducible (g a)) (hg : ∀a, Format D (g a))
    (P : R → Finset (k × k)) (S : R → Finset k) (hP : ∀a,(P a).card ≤ C) (hS : ∀a,(S a).card ≤ C)
    (cuts : 3 ≤ f.natDegree → Cuts f) (polars : 3 ≤ f.natDegree → BadRays f)
    (onA : ∀e, Good e → point f (A e).1 (A e).2=0)
    (h₀ : ∀e, Good e → f ∣ g (r e 0)) (h₁ : ∀e, Good e → f ∣ g (r e 1))
    (enough : ∀ e, Good e → 3 ≤ f.natDegree)
    (crash : ∀ e, Good e → ∀ m q : k,
      Witness (representative f ∘ g ∘ r e) (P ∘ r e) (S ∘ r e) (A e) m q → False) : False := by
  obtain ⟨e,he⟩ := escape.inhabited
  have h3 := enough e he
  obtain ⟨M,bad,hB,h⟩ := atlas f g D C hm hir h3 hd hxy hgir hg (cuts h3) (polars h3) P S hP hS
  obtain ⟨e,he,hs⟩ := escape (fun _ ↦ bad) M (fun _ ↦ hB)
  obtain ⟨m,q,h⟩ := h (r e) (A e) (h₀ e he) (h₁ e he) (onA e he) hs
  exact crash e he m q h

end Erdos101.VisitSelect18
