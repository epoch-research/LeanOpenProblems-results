import Submission.StaticSpread
import Submission.StaticObservation
import Submission.StaticCandidate

/-! # From marked germ tests to native finite catalogs

The return denominator is chosen *after* intersecting both role tests and
any further true guards.  Coefficients and alternative points are indexed
by unary labels, not by individual marks.
-/
noncomputable section
set_option maxHeartbeats 3500000
open Filter Finset MvPolynomial
namespace Erdos104.StaticCatalog
open CarrierBridge RawCubeBranch MarkRows RaggedScalars StaticMarked
open scoped Erdos104.RaggedScalars Polynomial.Bivariate

private theorem returned {E : ℕ → Type*} [∀ n, Fintype (E n)] {w : ℕ → ℕ}
    {V : Ultrafilter (Sigma E)} (hr : Returns w V) (P : Sigma E → Prop) (hp : ∀ᶠ m in V, P m) :
    ∃ J, 0 < J ∧ ∃ᶠ n in atTop, ∃ T : Finset (E n), w n ^ 2 ≤ J*T.card ∧ ∀ e∈T, P ⟨n,e⟩ := by
  classical
  obtain ⟨J,hJ⟩ := hr P hp
  refine ⟨J+1,by omega,hJ.mono fun n hn => ⟨univ.filter fun e => P ⟨n,e⟩,?_,fun e he => (mem_filter.mp he).2⟩⟩
  exact hn.trans (Nat.mul_le_mul_right _ (Nat.le_succ J))

section Unary
variable {J I k L : Type} [Field k] [Field L] [Algebra k L]
    (V : Ultrafilter J) (π : J → I) (A : J → k) (σ₀ : k ≃+* k) (σ : L ≃+* L) (x : I → L)

local notation "ι" => algebraMap k L
local notation "U" => V.map π

abbrev slotPoint {L : Type*} [Field L] (bar : L ≃+* L) (i : Fin 3) (z z' : L) : Fin 2 → L :=
  ![z,![bar z,bar z',bar z'+4/(z-z')] i]

private theorem realize_one (h : One V π A σ₀ σ x) :
    ∃ d, ∃ Q : I → Entry k d, (∀ j, (Q j).val.degreeOf 1 ≤ 1) ∧
    ∀ᶠ m in V, eval ![A m, σ₀ (A m)] (Q (π m)).val=0 ∧
      eval₂ ι ![x (π m), σ (x (π m))] (Q (π m)).val=0 := by
  obtain ⟨P,hP,h1,hA,hx⟩ := h
  obtain ⟨d,Q,hQ,hs,he⟩ := StaticSpread.polynomial V π ι P hP A (σ₀ ∘ A) hA
  exact ⟨d,(fun j => ⟨Q j,(hQ j).1,(hQ j).2.1⟩),fun j => (hQ j).2.2.trans h1,hs.and ((he x (σ ∘ x)).mp hx)⟩

private lemma slot_row (i : Fin 3) (x u : I → L) :
    row U (fun j => (slotPoint σ i (x j) (u j)) 1) =
      ![row U (σ ∘ x), (row U u).map σ, (row U u).map σ+4/(row U x-row U u)] i := by
  fin_cases i <;> rfl

private theorem realize_two (u : I → L) (h : Two V π A σ₀ σ x (row U u)) :
    ∃ d, ∃ Q : I → Entry k d, ∃ i : Fin 3,
    ∀ᶠ m in V, eval ![A m,σ₀ (A m)] (Q (π m)).val=0 ∧
      eval₂ ι (slotPoint σ i (x (π m)) (u (π m))) (Q (π m)).val=0 ∧
      eval₂ ι (slotPoint σ i (u (π m)) (x (π m))) (Q (π m)).val=0 := by
  obtain ⟨P,hp,_,hA,i,hx,hu⟩ := h
  obtain ⟨d,Q,hQ,hs,he⟩ := StaticSpread.polynomial V π ι P hp A (σ₀ ∘ A) hA
  rw [←slot_row V π σ i x u] at hx
  change evalPair P (row U u) (![row U (σ ∘ u), (row U x).map σ, (row U x).map σ+4/(row U u - row U x)] i)=0 at hu
  rw [←slot_row V π σ i u x] at hu
  exact ⟨d,(fun j => ⟨Q j,(hQ j).1,(hQ j).2.1⟩),i,hs.and (((he x _).mp hx).and ((he u _).mp hu))⟩

end Unary

section Rows
variable {k L : Type} [Field k] [Field L] [Algebra k L] {E B C : ℕ → Type}
    [∀ n, Fintype (E n)] {w : ℕ → ℕ} {V : Ultrafilter (Sigma E)}
    (hr : Returns w V) (A : Sigma E → k) (b : ∀ n, E n → B n) (c : ∀ n, E n → C n)
    (x : Sigma B → L) (y : Sigma C → L) (q : Sigma E → L) (σ₀ : k ≃+* k) (σ : L ≃+* L)

local notation "PB" => MarkRows.proj b
local notation "PC" => MarkRows.proj c
local notation "ι" => algebraMap k L
private def enlarge {D d : ℕ} (h : d ≤ D) (p : Entry k d) : Entry k D :=
  ⟨p.val,p.2.1,p.2.2.trans h⟩

include hr
/-- Preserve arbitrary genuine guards when extracting the positive catalog.
The uniform degree bound is padded to allow both mundane and paired branches. -/
theorem guarded (g : Sigma E → Prop) (hg : ∀ᶠ m in V, g m) (h : FirstCase A b c x y q σ₀ σ V) :
    ∃ D, 2 ≤ D ∧ ∃ J, 0 < J ∧ ∃ᶠ n in atTop, ∃ T : Finset (E n), w n ^ 2 ≤ J*T.card ∧
      (∀ e∈T, g ⟨n,e⟩) ∧ Tests A b c x y q σ₀ σ D n T := by
  classical
  rcases h with hs|hs|⟨u,v,hxu,hyv,hm,hf,hB,hC⟩
  · obtain ⟨d,Q,hi,hQ⟩ := realize_one V PB A σ₀ σ x hs
    obtain ⟨J,hJ,hW⟩ := returned hr _ (hg.and hQ)
    refine ⟨max d 2,le_max_right ..,J,hJ,hW.mono fun n ⟨T,hm,ht⟩ => ⟨T,hm,fun e he => (ht e he).1,Or.inl ⟨?_⟩⟩⟩
    exact ⟨(fun j => enlarge (le_max_left ..) (Q ⟨n,j⟩)),fun j => hi _,fun e he => (ht e he).2⟩
  · obtain ⟨d,Q,hi,hQ⟩ := realize_one V PC A σ₀ σ y hs
    obtain ⟨J,hJ,hW⟩ := returned hr _ (hg.and hQ)
    refine ⟨max d 2,le_max_right ..,J,hJ,hW.mono fun n ⟨T,hm,ht⟩ => ⟨T,hm,fun e he => (ht e he).1,Or.inr (Or.inl ⟨?_⟩)⟩⟩
    exact ⟨(fun j => enlarge (le_max_left ..) (Q ⟨n,j⟩)),fun j => hi _,fun e he => (ht e he).2⟩
  · obtain ⟨u, rfl⟩ : ∃ u', row (V.map PB) u' = u := Quot.mk_surjective _
    obtain ⟨v, rfl⟩ : ∃ v', row (V.map PC) v' = v := Quot.mk_surjective _
    obtain ⟨db,U,i,hU⟩ := realize_two V PB A σ₀ σ x u hB
    obtain ⟨dc,W,j,hW⟩ := realize_two V PC A σ₀ σ y v hC
    have hd₁ : ∀ᶠ m in V, x (PB m) ≠ u (PB m) :=
      show ∀ᶠ i in (V.map PB), x i ≠ u i from Ultrafilter.eventually_not.mpr (hxu ∘ Germ.coe_eq.mpr)
    have hd₂ : ∀ᶠ m in V, y (PC m) ≠ v (PC m) :=
      show ∀ᶠ i in (V.map PC), y i ≠ v i from Ultrafilter.eventually_not.mpr (hyv ∘ Germ.coe_eq.mpr)
    have hmid : ∀ᶠ m in V, x (PB m)+u (PB m)=y (PC m)+v (PC m) := Germ.coe_eq.mp hm
    have hfor : ∀ᶠ m in V, StaticMarks.UnitAt σ.toRingHom (ι (A m) + y (PC m) - u (PB m)) (q m) := Germ.coe_eq.mp hf
    obtain ⟨J,hJ,hT⟩ := returned hr _ (hg.and (hU.and (hW.and (hd₁.and (hd₂.and (hmid.and hfor))))))
    let D := max (max db dc) 2
    have db' : db ≤ D := (le_max_left ..).trans (le_max_left (max db dc) 2)
    have dc' : dc ≤ D := (le_max_right ..).trans (le_max_left (max db dc) 2)
    refine ⟨D,le_max_right ..,J,hJ,hT.mono fun n ⟨T,hM,ht⟩ => ⟨T,hM,fun e he => (ht e he).1,Or.inr (Or.inr ⟨?_⟩)⟩⟩
    refine {x' := sectionAt u n, y' := sectionAt v n, family := ?_, hdx := fun e he => (ht e he).2.2.2.1,
            hdy := fun e he => (ht e he).2.2.2.2.1, hmid := fun e he => (ht e he).2.2.2.2.2.1,
            fourth := fun e he => (ht e he).2.2.2.2.2.2}
    exact {u := fun p => enlarge db' (U ⟨n,p⟩), w := fun p => enlarge dc' (W ⟨n,p⟩), j₁ := i, j₂ := j,
           static := fun e he => ⟨(ht e he).2.1.1,(ht e he).2.2.1.1⟩,
           test := fun e he => ⟨(ht e he).2.1.2.1,(ht e he).2.1.2.2,(ht e he).2.2.1.2.1⟩}

/-- Exactly the finite consumer interface. -/
theorem candidate (h : FirstCase A b c x y q σ₀ σ V) : Candidate w A b c x y q σ₀ σ := by
  obtain ⟨D,hD,J,hJ,hh⟩ := guarded hr A b c x y q σ₀ σ _ (.of_forall fun _ => trivial) h
  exact ⟨D,hD,J,hJ,hh.mono fun _ ⟨T,hT,_,hC⟩ => ⟨T,hT,hC⟩⟩

end Rows
end Erdos104.StaticCatalog
