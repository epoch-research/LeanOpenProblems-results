import Submission.NativePrefix
import Submission.LinearQuery

/-! ## Physical representatives in the one-fixed-direction recurrence

Only the actual UnitPair mask needs a proper ordinary realization. In passing
to a bounded query we number the *participating* labels, preserving all true
pairs. Realization data need not be maps on a residue or valued field.
-/
open Finset
open scoped Classical
noncomputable section
namespace Erdos104.NativePrefix
open PrefixGeometry ModalExtraction
universe uP uT uF uG uE uA uB uC
variable {F G E A B C : Type*} [Field F] [LinearOrderedCommGroupWithZero G]
    {v : Valuation F G}

structure Physical (R : Row v E A B C) (P : Type*) (Hit : P→P→Prop) where
  center : E→P
  pA : A→P
  pB : B→P
  pC : C→P
  injE : Set.InjOn center (R.M : Set E)
  injA : Set.InjOn pA (R.M.image R.D.a : Set A)
  injB : Set.InjOn pB (R.M.image R.D.b : Set B)
  injC : Set.InjOn pC (R.M.image R.D.c : Set C)
  sepAB : ∀i∈R.M.image R.D.a,∀j∈R.M.image R.D.b,pA i≠pB j
  sepAC : ∀i∈R.M.image R.D.a,∀j∈R.M.image R.D.c,pA i≠pC j
  sepBC : ∀i∈R.M.image R.D.b,∀j∈R.M.image R.D.c,pB i≠pC j
  hits : ∀e∈R.M,Hit (center e) (pA (R.D.a e)) ∧ Hit (center e) (pB (R.D.b e)) ∧ Hit (center e) (pC (R.D.c e))

namespace Numbered
variable {P V I J : Type*}
def item (L : Finset I) (i : Fin L.card) : I := (L.equivFin.symm i).val
lemma mem (L : Finset I) (i : Fin L.card) : item L i ∈ L := (L.equivFin.symm i).prop
lemma item_inj (L : Finset I) : Function.Injective (item L) := Subtype.val_injective.comp L.equivFin.symm.injective

def place (L : Finset I) (p : I→P) (inj : Set.InjOn p (L:Set I)) : Fin L.card ↪ P :=
  ⟨fun k => p (item L k),fun i j h => item_inj L (inj (mem L i) (mem L j) h)⟩

lemma place_apply (L : Finset I) (p : I→P) (inj : Set.InjOn p (L:Set I)) (k : Fin L.card) : place L p inj k=p (item L k) := rfl

def flag (U : Finset E) (a : E→I) (i : Fin U.card) : Fin (U.image a).card :=
  (U.image a).equivFin ⟨_,mem_image_of_mem a (mem U i)⟩
lemma flag_spec (U : Finset E) (a : E→I) (i : Fin U.card) : item (U.image a) (flag U a i)=a (item U i) :=
  congrArg Subtype.val ((U.image a).equivFin.symm_apply_apply _)

lemma pair_cap {d:ℕ} {U M : Finset E} (sub : U⊆M) {a : E→I} {c : E→J} (cap : PairCap M a c d)
    (i : Fin (U.image a).card) (j : Fin (U.image c).card) :
    (univ.filter (fun e=>flag U a e=i ∧ flag U c e=j)).card ≤ d := by
  classical
  refine le_trans (card_le_card_of_injOn (item U) ?_ (item_inj U).injOn) (cap (item (U.image a) i) (item (U.image c) j))
  intro e he; obtain ⟨_,rfl,rfl⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨sub (mem U e),(flag_spec U a e).symm,(flag_spec U c e).symm⟩

/-- A control section on marks is injective after numbering the actual labels. -/
lemma injective {U : Finset E} {c : E→I} {x : I→V} (h : SectionOn U c x) :
    Function.Injective (fun i : Fin (U.image c).card=> x (item _ i)) := by
  intro i j hij
  obtain ⟨e,he,eq⟩ := mem_image.mp (mem (U.image c) i)
  obtain ⟨f,hf,eq'⟩ := mem_image.mp (mem (U.image c) j)
  dsimp only at hij
  rw [←eq,←eq'] at hij
  exact item_inj (U.image c) (eq.symm.trans ((h _ he _ hf hij).trans eq'))
end Numbered

namespace Physical
open Numbered
variable {P : Type*} {Hit : P→P→Prop} {R : Row v E A B C} (Y : Physical R P Hit)

def model {d:ℕ} (cap : R.Caps d) {U : Finset E} (sub : U⊆R.M) : LinearQuery.Model P Hit d
    (U.image R.D.a).card (U.image R.D.b).card (U.image R.D.c).card U.card := {
  center := place U Y.center (Y.injE.mono sub)
  A := place (U.image R.D.a) Y.pA (Y.injA.mono (image_subset_image sub))
  B := place (U.image R.D.b) Y.pB (Y.injB.mono (image_subset_image sub))
  C := place (U.image R.D.c) Y.pC (Y.injC.mono (image_subset_image sub))
  fa := flag U R.D.a, fb := flag U R.D.b, fc := flag U R.D.c
  sepAB := fun _ _ => Y.sepAB _ (image_subset_image sub (mem _ _)) _ (image_subset_image sub (mem _ _))
  sepAC := fun _ _ => Y.sepAC _ (image_subset_image sub (mem _ _)) _ (image_subset_image sub (mem _ _))
  sepBC := fun _ _ => Y.sepBC _ (image_subset_image sub (mem _ _)) _ (image_subset_image sub (mem _ _))
  hitA := fun e=>by simpa only [place_apply,flag_spec] using (Y.hits (item U e) (sub (mem _ _))).1
  hitB := fun e=>by simpa only [place_apply,flag_spec] using (Y.hits (item U e) (sub (mem _ _))).2.1
  hitC := fun e=>by simpa only [place_apply,flag_spec] using (Y.hits (item U e) (sub (mem _ _))).2.2
  capAC := pair_cap sub cap.2.1, capBC := pair_cap sub cap.2.2 }
end Physical

section
variable {T : Type uT} {F : T→Type uF} {G : T→Type uG} [∀t,Field (F t)] [∀t,LinearOrderedCommGroupWithZero (G t)]
    {v : (t:T)→Valuation (F t) (G t)} [∀t,CharZero (K (v t))]
    {E : T→Type uE} {A : T→Type uA} {B : T→Type uB} {C : T→Type uC}
    {R : ∀t:T,Row (v t) (E t) (A t) (B t) (C t)}
    {P : Type uP} {Hit : P→P→Prop} {d:ℕ}

/-- Finite transverse diagram with arbitrary endpoint universes, possibly very
large, on a common type of ordinary snapshots with genuine physical hits. -/
theorem verticals_of_law (Y : ∀t,Physical (R t) P Hit) (cap : ∀t,(R t).Caps d)
    (laws : LinearQuery.Law.{uP,uF} P Hit d) : Verticals R := by
  classical
  intro j; obtain ⟨N,hh⟩ := laws j
  refine ⟨N,fun t S hS L U hU hu n hn wu=>?_⟩
  let D := (R t).D
  let Z := (Y t).model (cap t) (hU.trans hS)
  have w0 : (U.image D.a).card≤n := (le_max_left ..).trans wu
  have w1 : (U.image D.b).card≤n := (le_max_left ..).trans ((le_max_right ..).trans wu)
  have w2 : (U.image D.c).card≤n := (le_max_right ..).trans ((le_max_right ..).trans wu)
  let a := Numbered.item (U.image D.a); let b := Numbered.item (U.image D.b); let c := Numbered.item (U.image D.c)
  apply hh n hn.le w0 w1 w2 Z (fun k=> red _ (D.sA (a k))) (fun k=>L.iA (a k))
    (fun k=>red _ (D.sB (b k))) (fun k=>L.iB (b k)) (fun k=>L.absc (c k)) (Numbered.injective hu)
  · intro i
    simpa only [a,b,Z,D,Physical.model,Numbered.flag_spec] using (R t).transverse _ (hS (hU (Numbered.mem _ i)))
  · intro i
    let e := Numbered.item U i
    have he : e∈S := hU (Numbered.mem _ _)
    simpa only [Z,a,b,c,D,Physical.model,Numbered.flag_spec,L.chartC e he] using (L.chartA e he).symm.trans (L.chartB e he)
end
end Erdos104.NativePrefix
