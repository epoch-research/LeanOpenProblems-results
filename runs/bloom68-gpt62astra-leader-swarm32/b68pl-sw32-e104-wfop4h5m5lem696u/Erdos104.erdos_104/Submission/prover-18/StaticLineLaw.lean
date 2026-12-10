import Submission.RationalQuota
import Submission.LinearQuery

/-! Degree-one, control-injective specialization of the finite rational quota.
Nothing about prefix charts is needed by this interface. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos104.LinearQuery
open MarkedTiles StaticGerms FieldRoster
universe uR uK

def three {V : Fin 3→Sort uK} (a : V 0) (b : V 1) (c : V 2) : (r : Fin 3)→V r :=
  Fin.cons a (Fin.cons b (Fin.cons c (fun k => k.elim0)))

def Ary (a b c : ℕ) : Fin 3→Type := ![Fin a,Fin b,Fin c]

def linear {K : Type*} [Field K] (s b: K) : Record K := ⟨C s*X + C b,1,one_ne_zero⟩
lemma linear_bound {K : Type*}[Field K] (s b:K) : (linear s b).bounded 1 := by
  constructor
  · apply (natDegree_add_le ..).trans; refine max_le ?_ (by simp)
    exact (natDegree_mul_le).trans (by simp)
  · simp [linear]
lemma linear_at {K : Type*}[Field K] (s b x:K) : (linear s b).atPt x = s*x+b := by simp [linear,Record.atPt]
lemma linear_ne {K : Type*}[Field K] (s t b c : K) (h:s≠t) : (linear s b).num (linear t c) ≠ 0 := by
  intro eq
  apply h
  change (C s*X+C b)*1-(C t*X+C c)*1=0 at eq
  have e' := congrArg (fun q:K[X]=>q.coeff 1) eq
  apply sub_eq_zero.mp
  simpa [coeff_C_mul_X,coeff_C] using e'

def frame {R:Type*}[Field R] {d a b c m : ℕ} (Y : Model (Pt R) UnitPair d a b c m) :
    Frame R (Fin m) (Ary a b c) :=
  { center:=Y.center,site:=three (V:=fun r=>Ary a b c r ↪ Pt R) Y.A Y.B Y.C,
    mark:=fun e=>three (V:=Ary a b c) (Y.fa e) (Y.fb e) (Y.fc e) }

-- BINDER
theorem degree_one {R:Type uR} [Field R] {d:ℕ}
    (law : ∀q:ℕ,∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ {E : Type} {I : Fin 3 → Type} [∀ r, Fintype (I r)]
      {K : Type uK} [Field K] [CharZero K] (F : Frame R E I) (X : Finset E)
      (f : I 0 → Record K) (g : I 1 → Record K) (x : I 2 → K),
      (∀ r, Fintype.card (I r) ≤ n) → (∀ r s (i : I r) (j : I s), F.site r i = F.site s j → r = s) →
      (∀ e ∈ X, ∀ r, UnitPair (F.center e) (F.site r (F.mark e r))) →
      (∀ i j, (X.filter fun e => F.mark e 0 = i ∧ F.mark e 2 = j).card ≤ d) →
      (∀ i j, (X.filter fun e => F.mark e 1 = i ∧ F.mark e 2 = j).card ≤ d) →
      (∀ z, (univ.filter fun i => x i = z).card ≤ 1) →
      (∀ i, (f i).bounded 1) → (∀ i, (g i).bounded 1) →
      (∀ e ∈ X, (f (F.mark e 0)).num (g (F.mark e 1)) ≠ 0 ∧
        (f (F.mark e 0)).atPt (x (F.mark e 2)) = (g (F.mark e 1)).atPt (x (F.mark e 2))) → q * X.card < n^2) :
    Law.{uR,uK} (Pt R) UnitPair d := by
  classical
  intro j
  obtain ⟨N,H⟩ := law j
  refine ⟨N,fun n hn a b c m ha hb hc Y K _ _ sA bA sB bB x hx ht heq=>?_⟩
  letI fint : (r:Fin 3)→ Fintype (Ary a b c r) :=
    three (V:=fun r=>Fintype (Ary a b c r)) (inferInstanceAs (Fintype (Fin a)))
      (inferInstanceAs (Fintype (Fin b))) (inferInstanceAs (Fintype (Fin c)))
  let F := frame Y
  have sizes : ∀r,Fintype.card (Ary a b c r)≤n := by
    intro r; fin_cases r
    · change Fintype.card (Fin a) ≤ n
      simpa only [Fintype.card_fin] using ha
    · change Fintype.card (Fin b) ≤ n
      simpa only [Fintype.card_fin] using hb
    · change Fintype.card (Fin c) ≤ n
      simpa only [Fintype.card_fin] using hc
  have sep : ∀r s i l, F.site r i = F.site s l → r = s := by
    intro r s; fin_cases r <;> fin_cases s <;> intro i l eq
    all_goals first|rfl|exact (Y.sepAB _ _ eq).elim|exact (Y.sepAC _ _ eq).elim|exact (Y.sepBC _ _ eq).elim|exact (Y.sepAB _ _ eq.symm).elim|exact (Y.sepAC _ _ eq.symm).elim|exact (Y.sepBC _ _ eq.symm).elim
  have hits : ∀e∈(univ:Finset (Fin m)),∀r,UnitPair (F.center e) (F.site r (F.mark e r)) := by
    intro e _ r; fin_cases r
    · exact Y.hitA e
    · exact Y.hitB e
    · exact Y.hitC e
  have mult : ∀z,(univ.filter (fun k=>x k=z)).card≤1 :=
    fun z=>card_le_one.mpr (fun i hi l hl=> hx ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm))
  have f0 (e : Fin m) : F.mark e 0 = Y.fa e := rfl
  have f1 (e : Fin m) : F.mark e 1 = Y.fb e := rfl
  have f2 (e : Fin m) : F.mark e 2 = Y.fc e := rfl
  have cap0 (i : Fin a) (l : Fin c) : (univ.filter (fun e=>F.mark e 0 = i ∧ F.mark e 2 = l)).card ≤ d := by
    apply le_trans (card_le_card ?_) (Y.capAC i l)
    intro e he; obtain ⟨_, hx, hz⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, (f0 e).symm.trans hx, (f2 e).symm.trans hz⟩
  have cap1 (i : Fin b) (l : Fin c) : (univ.filter (fun e=>F.mark e 1 = i ∧ F.mark e 2 = l)).card ≤ d := by
    apply le_trans (card_le_card ?_) (Y.capBC i l)
    intro e he; obtain ⟨_, hx, hz⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, (f1 e).symm.trans hx, (f2 e).symm.trans hz⟩
  have out := H n hn F univ (fun i=>linear (sA i) (bA i)) (fun i=>linear (sB i) (bB i)) x
    sizes sep hits cap0 cap1 mult (fun i=>linear_bound ..) (fun i=>linear_bound ..)
    (fun e _=>⟨linear_ne _ _ _ _ (ht e),by simpa only [linear_at,f0,f1,f2] using heq e⟩)
  simpa only [card_univ,Fintype.card_fin] using out.le
end Erdos104.LinearQuery

namespace Erdos104.LinearQuery
open StaticGerms
universe u v
/-- Genuine rational-to-affine specialization, on numbered actual labels. -/
theorem static_law (R : Type u) [Field R] (hs : RationalQuota.Static R) (d : ℕ) : Law.{u,v} (Pt R) UnitPair d :=
  degree_one (fun q => RationalQuota.sparse R hs 1 1 d q)
end Erdos104.LinearQuery
