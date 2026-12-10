import Submission.PrefixRosters
import Submission.PrefixGeometry

/-! # One fixed direction in a valued unit-circle diagram

Shared-vertex secants may be known only to first order, but relative to their
*own* center gap. The same two site-indexed slopes can thus be used on each
submask, to arbitrary depth. This module connects genuine prefix charts to the
finite concentration argument. Its clip kernel is the field-uniform split
bound; the two other inputs concern ONLY injectively indexed vertical charts
and whole fixed-slope fibers, respectively. In particular, no near-full-child
condition or bounded number of prefix levels occurs in these inputs.
-/
noncomputable section
open Finset
open scoped Classical
namespace Erdos104.NativePrefix
open PrefixGeometry ModalExtraction
universe uT uF uG uE uA uB uC

/-- A genuine one-fixed-direction row in its own valued field. -/
structure Row {F G : Type*} [Field F] [LinearOrderedCommGroupWithZero G]
    (v : Valuation F G) (E A B C : Type*) where
  M : Finset E
  D : Data v E A B C
  inj : Set.InjOn (fun e ↦ (D.z e,D.w e)) (M : Set E)
  jets : D.Secants M
  transverse : ∀e∈M, red v (D.sA (D.a e)) ≠ red v (D.sB (D.b e))

namespace Row
variable {F G E A B C : Type*} [Field F] [LinearOrderedCommGroupWithZero G]
    {v : Valuation F G} (R : Row v E A B C)
def roster : PrefixRosters.Row E A B C (K v) :=
  ⟨R.M,R.D.a,R.D.b,R.D.c,fun i=>red v (R.D.sA i),fun i=>red v (R.D.sB i),R.transverse⟩

def width (S : Finset E) : ℕ := max (S.image R.D.a).card (max (S.image R.D.b).card (S.image R.D.c).card)

lemma sizes (S : Finset E) : R.width S ≤ R.roster.n S ∧ R.roster.n S ≤ 3*R.width S := by
  unfold width PrefixRosters.Row.n AffinePrefix.sites
  dsimp only [roster]; omega

lemma width_mono {U S : Finset E} (h : U⊆S) : R.width U≤R.width S :=
  max_le_max (card_le_card (image_subset_image h)) (max_le_max (card_le_card (image_subset_image h)) (card_le_card (image_subset_image h)))

lemma mark_large {S : Finset E} (h : 4 ≤ R.roster.n S) : 1 < S.card := by
  dsimp only [roster,PrefixRosters.Row.n,AffinePrefix.sites] at h
  have ha : (S.image R.D.a).card ≤ S.card := card_image_le
  have hb : (S.image R.D.b).card ≤ S.card := card_image_le
  have hc : (S.image R.D.c).card ≤ S.card := card_image_le
  omega

def Homogeneous (S : Finset E) : Prop :=
  (∀e∈S,∀f∈S,red v (R.D.sA (R.D.a e))=red v (R.D.sA (R.D.a f))) ∧
    ∀e∈S,∀f∈S,red v (R.D.sB (R.D.b e))=red v (R.D.sB (R.D.b f))

def Caps (d : ℕ) : Prop := PairCap R.M R.D.a R.D.b d ∧ PairCap R.M R.D.a R.D.c d ∧ PairCap R.M R.D.b R.D.c d
end Row

/-- An injective choice of the labels above their finite geometric records. -/
def SectionOn {E A X : Type*} (U : Finset E) (f : E→A) (s : A→X) : Prop :=
  ∀ e∈U,∀ g∈U,s (f e)=s (f g) → f e=f g

/-- The universe-polymorphic native interface of `PrefixGeometry.Data.Atlas.tight_positions`.
Pair and label counts are taken on the mark mask (not on unlabeled geometric tables).
`Q` applies to every *submask*, whereas representative quotas refer to the current chart. -/
def ClipKernel.{f,g,a,b,c,e} (d h : ℕ) (Q : ℕ→ℕ) : Prop :=
  ∃ j J₀ : ℕ, ∀ {F : Type f} {G : Type g} [Field F] [LinearOrderedCommGroupWithZero G]
    {v : Valuation F G} [CharZero (K v)] [DecidableEq (K v)] {A : Type a} {B : Type b}
    {C : Type c} {E : Type e} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {D : Data v E A B C} {M : Finset E} (L : D.Atlas M) (n : ℕ),
    (∀ e∈M, red v (D.sA (D.a e)) ≠ red v (D.sB (D.b e))) → 0 < n →
    (M.image D.a).card≤n → (M.image D.b).card≤n → (M.image D.c).card≤n →
    PairCap M D.a D.b d → PairCap M D.a D.c d → PairCap M D.b D.c d →
    (∀ U⊆M, SectionOn U D.a (fun i=>(red v (D.sA i),L.iA i)) →
      SectionOn U D.b (fun i=>(red v (D.sB i),L.iB i)) → SectionOn U D.c L.absc → j*U.card≤n^2) →
    (∀ U⊆M, (∀ e∈U,∀ f∈U,red v (D.sA (D.a e))=red v (D.sA (D.a f))) →
      (∀ e∈U,∀ f∈U,red v (D.sB (D.b e))=red v (D.sB (D.b f))) →
      ∀k,(U.image D.a).card+(U.image D.b).card+(U.image D.c).card≤k → U.card≤Q k) →
    ∃ P⊆M.image L.box.pos, P.card≤J₀ ∧ h*(M.filter (fun i=>L.box.pos i∉P)).card≤n^2

variable {T : Type uT} {F : T→Type uF} {G : T→Type uG} [∀t,Field (F t)] [∀t,LinearOrderedCommGroupWithZero (G t)]
  {v : (t:T)→Valuation (F t) (G t)} [∀t, CharZero (K (v t))]
  {A : T→Type uA} {B : T→Type uB} {C : T→Type uC} {E : T→Type uE}
  (R : ∀ t:T,Row (v t) (E t) (A t) (B t) (C t))

/-- Only charts with an injectively indexed THIRD (vertical) role. The same mark
labels and original rows are kept. No condition on multiplicities of the two line roles. -/
def Verticals : Prop :=
  ∀ j:ℕ,∃N:ℕ,∀t,∀S⊆(R t).M,∀L:(R t).D.Atlas S,∀U⊆S,
    SectionOn U (R t).D.c L.absc → ∀n,N<n → (R t).width U≤n → j*U.card≤n^2

/-- Pure bound on all three *fixed* directions. There is no restriction on the
vertical offsets in this predicate, or on depths of same-slope groups. -/
def FixedQuota (Q : ℕ→ℕ) : Prop := ∀t,∀U⊆(R t).M,(R t).Homogeneous U→∀k,(R t).width U≤k→U.card≤Q k

/-- Once the representative and fixed quotas are supplied, the native chart kernel
completes the hereditary recurrence, on the REAL mark sets at the beginning. -/
theorem sparse {d : ℕ} (hd : 0 < d) (caps : ∀t,(R t).Caps d)
    {Q : ℕ→ℕ} (hQ : ∀j:ℕ,∃N:ℕ,∀k,N<k → j*Q k≤k^2) (fixed : FixedQuota R Q)
    (bounded : Verticals R) (clip : ∀h,ClipKernel.{uF,uG,uA,uB,uC,uE} d h Q) :
    ∀ε:ℝ,0 < ε → ∃N:ℕ,∀t, N≤(R t).roster.n (R t).M → ((R t).M.card:ℝ)<ε*((R t).roster.n (R t).M:ℝ)^2 := by
  classical
  let r t := (R t).roster
  apply PrefixRosters.sparse r hd caps
  · intro h; obtain ⟨j,J,hh⟩ := clip h; obtain ⟨N,q⟩ := bounded j
    refine ⟨J,max (N+1) 4,fun t S sub _ _ ht => ?_⟩
    let n := (r t).n S
    let a := (R t).D.a; let b := (R t).D.b; let c := (R t).D.c
    have nN : N<n := lt_of_lt_of_le (Nat.lt_add_one _) ((le_max_left ..).trans ht)
    have n4 : 4≤n := (le_max_right ..).trans ht
    obtain ⟨L⟩ := (R t).D.split ((R t).mark_large n4) ((R t).inj.mono sub) ((R t).jets.mono _ sub)
    have abr := PrefixRosters.cap_mono sub (caps t).1
    have acr := PrefixRosters.cap_mono sub (caps t).2.1
    have bcr := PrefixRosters.cap_mono sub (caps t).2.2
    have sz := ((R t).sizes S).1
    change max (S.image a).card (max (S.image b).card (S.image c).card) ≤ n at sz
    obtain ⟨P,held,short,tight⟩ := hh L n (fun e he => (R t).transverse e (sub he)) (by omega)
      (by simpa only [a] using (le_max_left ..).trans sz) (by simpa only [b] using (le_max_left ..).trans ((le_max_right ..).trans sz))
      (by simpa only [c] using (le_max_right ..).trans ((le_max_right ..).trans sz)) abr acr bcr
      (fun U hU _ _ hu => q t S sub L U hU hu n nN (((R t).width_mono hU).trans ((R t).sizes S).1))
      (fun U hU aU bU k sk => fixed t U (hU.trans sub) ⟨aU,bU⟩ k (((R t).sizes U).1.trans sk))
    refine ⟨{
      pos:=L.box.pos, iA:=L.iA, iB:=L.iB, x:=L.absc, hitA:=?_, hitB:=?_,
      hitC:=fun e he => (L.chartC e he).symm,positions:=P,held:=held,short:=short,
      proper:=fun p _ => card_lt_card (L.child_ssubset p),tight:=tight}⟩
    · intro e he; simpa only [r,Row.roster,mul_comm] using (L.chartA e he).symm
    · intro e he; simpa only [r,Row.roster,mul_comm] using (L.chartB e he).symm
  · intro g; obtain ⟨N,q⟩ := hQ g
    refine ⟨N+1,fun t S sub _ _ ht => ⟨Q ((r t).n S),?_,q _ (Nat.lt_of_succ_le ht)⟩⟩
    intro a b
    let V := S.filter (fun e=> (r t).sA ((r t).a e)=a ∧ (r t).sB ((r t).b e)=b)
    have incl : V⊆S := filter_subset ..
    have test {e} (he:e∈V) := (mem_filter.mp he).2
    have mono : (R t).Homogeneous V := ⟨fun _ he _ hf=>(test he).1.trans (test hf).1.symm,
      fun _ he _ hf=>(test he).2.trans (test hf).2.symm⟩
    apply fixed t V (incl.trans sub) mono _ (((R t).width_mono incl).trans ((R t).sizes S).1)

/-- The actual asymptotic output; useful with widths larger than the number of
active labels (including small masks sampled from a much larger configuration). -/
theorem quota {d : ℕ} (hd : 0 < d) (caps : ∀t,(R t).Caps d)
    {Q : ℕ→ℕ} (hQ : ∀j:ℕ,∃N:ℕ,∀k,N<k → j*Q k≤k^2) (fixed : FixedQuota R Q)
    (bounded : Verticals R) (clip : ∀h,ClipKernel.{uF,uG,uA,uB,uC,uE} d h Q) :
    ∀ j:ℕ,∃N:ℕ,∀t n,N≤n → (R t).width (R t).M ≤ n → j*(R t).M.card≤n^2 := by
  classical
  intro j
  let ε := (9*((j:ℝ)+1))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨B,hh⟩ := sparse R hd caps hQ fixed bounded clip ε hε
  refine ⟨j*d*B^2+1,fun t n nN wn => ?_⟩
  let u := (R t).roster.n (R t).M
  by_cases big : B≤u
  · have hb := hh t big
    have w3 : u≤3*n := ((R t).sizes _).2.trans (Nat.mul_le_mul_left _ wn)
    have wu : (u:ℝ)≤3*(n:ℝ) := by exact_mod_cast w3
    have wz := pow_le_pow_left₀ (by positivity : (0:ℝ)≤u) wu 2
    change ((R t).M.card:ℝ) < ε*(u:ℝ)^2 at hb
    have rh : (9*((j:ℝ)+1))*ε=1 := mul_inv_cancel₀ (by positivity)
    have hu := mul_lt_mul_of_pos_left hb (show 0 < 9*((j:ℝ)+1) by positivity)
    rw [← mul_assoc,rh,one_mul] at hu
    exact_mod_cast (show (j:ℝ)*(R t).M.card≤(n:ℝ)^2 by nlinarith only [hu,wz,(show (0:ℝ)≤(R t).M.card by positivity)])
  · have ab := AffinePrefix.Table.base (R t).D.a (R t).D.b (caps t).1
    have sz := ((R t).sizes (R t).M).1
    have z : (R t).M.card ≤ d*B^2 := by
      refine ab.trans ?_; rw [sq,←Nat.mul_assoc]
      have su : (R t).width (R t).M≤B := sz.trans ((not_le.mp big).le)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((le_max_left ..).trans su)) ((le_max_left ..).trans ((le_max_right ..).trans su))
    have mn : j*(R t).M.card≤n := (Nat.mul_le_mul_left j z).trans (by rw [←Nat.mul_assoc]; omega)
    exact mn.trans (by nlinarith [Nat.zero_le n])
end Erdos104.NativePrefix
