import Submission.Proof713.AliasDLiftData
import Submission.Proof713.AliasFillGreedy

/-! # Root pruning and the finite D-lift

All neighborhoods and unique joins used in the extension belong to the ambient quotient
`G`, not its pruned core. Only a constant fraction of ordinary partners per typical root
is needed. The fixed numbers below come from 15 saturated base labels and at most six
completed petals of six labels each. -/

open SimpleGraph Finset Function
open scoped Classical
noncomputable section
namespace Erdos713.AliasDLift
open Alias Erdos713.Seq
variable {U : Type*} [Fintype U]

def rowBad (G : SimpleGraph U) (p : U) : Finset U := univ.filter (fun q => cd G p q ≠ 1)
def Good (G : SimpleGraph U) (p : U) : Prop := (rowBad G p).card ≤ Fintype.card U / 10
def atyp (G : SimpleGraph U) : Finset U := univ.filter (fun p => ¬Good G p)
@[simp] theorem notMem_atyp {G : SimpleGraph U} {p : U} : p ∉ atyp G ↔ Good G p := by simp [atyp]

/-- A spanning graph: erase exactly the edges incident with the marked set. -/
def isolate (G : SimpleGraph U) (T : Finset U) : SimpleGraph U where
  Adj x y := G.Adj x y ∧ x ∉ T ∧ y ∉ T
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

def core (G : SimpleGraph U) := isolate G (atyp G)

theorem core_le (G : SimpleGraph U) : core G ≤ G := fun _ _ h => h.1

theorem exc_mono {C G : SimpleGraph U} (h : C ≤ G) (j : ℕ) : exc C j ≤ exc G j := by
  apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
  by_cases e : x = y
  · simp [e]
  · simp only [e,if_false]; apply Nat.sub_le_sub_right; apply card_le_card
    intro z hz; obtain ⟨hx,hy⟩ := mem_common.mp hz; exact mem_common.mpr ⟨h hx,h hy⟩

theorem core_exc_le (G : SimpleGraph U) (j : ℕ) : exc (core G) j ≤ exc G j := exc_mono (core_le _) j

private def closed (G : SimpleGraph U) (F : Finset U) := F ∪ F.biUnion (nbr G)

/-- Finite room inequalities only. No degree assumptions on D or its line roles. -/
structure Room (G : SimpleGraph U) : Prop where
  few : (atyp G).card ≤ Fintype.card U / 10
  space : ∀ F : Finset U, F.card ≤ 56 → (F ∪ F.biUnion (nbr G)).card +
    2*(Fintype.card U / 10) < Fintype.card U

/-- The finite degree test for room. In the sequence below, even `Δ=o(m)` suffices. -/
theorem room_of_bound {G : SimpleGraph U} {D : ℕ} (hD : ∀ x, (nbr G x).card ≤ D)
    (hf : (atyp G).card ≤ Fintype.card U / 10)
    (h : 56*(1+D) + 2*(Fintype.card U/10) < Fintype.card U) : Room G := by
  refine ⟨hf, fun F hF => lt_of_le_of_lt (Nat.add_le_add_right ?_ _) h⟩
  have hu : (F.biUnion (nbr G)).card ≤ F.card * D := calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ F, D := sum_le_sum fun v _ => hD v
    _ = _ := by simp
  calc
    _ ≤ F.card + (F.biUnion (nbr G)).card := card_union_le ..
    _ ≤ F.card + F.card*D := Nat.add_le_add_left hu _
    _ = F.card * (1+D) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hF

private lemma outside {G : SimpleGraph U} (room : Room G) (F A B : Finset U)
    (hF : F.card ≤ 56) (hA : A.card ≤ Fintype.card U / 10) (hB : B.card ≤ Fintype.card U / 10) :
    ∃ x, x ∉ F ∧ (∀ z ∈ F, ¬G.Adj z x) ∧ x ∉ A ∧ x ∉ B := by
  have hs : (closed G F).card + 2*(Fintype.card U/10) < Fintype.card U := room.space F hF
  have h₁ := card_union_le (closed G F) A; have h₂ := card_union_le (closed G F ∪ A) B
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card (show (closed G F ∪ A ∪ B).card < univ.card by
    rw [card_univ]; omega)
  simp only [closed,mem_union,not_or,mem_biUnion,mem_nbr,not_exists,not_and] at hx
  exact ⟨x,hx.1.1.1,hx.1.1.2,hx.1.2,hx.2⟩

private lemma one_join {G : SimpleGraph U} {x y : U} (h : y ∉ rowBad G x) :
    ∃! l, l ∈ common G x y := by
  apply card_eq_one_iff_existsUnique.mp; change cd G x y = 1; simpa [rowBad] using h

/-- Good roots must have enough neighbors for the extra line: otherwise all their
ordinary partners lie in the closed neighborhood of at most 56 labels. -/
theorem good_degree {G : SimpleGraph U} (room : Room G) {p : U} (hp : Good G p) : 56 < (nbr G p).card := by
  by_contra! h
  obtain ⟨t,_,nt,ht,_⟩ := outside room (nbr G p) (rowBad G p) (rowBad G p) h hp hp
  obtain ⟨s,hs,_⟩ := one_join ht
  obtain ⟨ps,ts⟩ := mem_common.mp hs
  exact nt s (mem_nbr.mpr ps) ts.symm

private def petalIdx : Petal → Fin 6
  | .q => 5 | .w => 4 | .v => 3 | .r => 2 | .join => 1 | .s => 0

private lemma petalIdx_inj : Injective petalIdx := by decide

/-- One fresh petal, disjoint from *all* earlier actual base labels. -/
theorem freshHex {G : SimpleGraph U} (room : Room G) {p : U} (hp : Good G p)
    (F : Finset U) (hF : F.card ≤ 51) :
    ∃ f : Petal ↪ U, Hex G p f ∧ ∀ t, f t ∉ F := by
  obtain ⟨q,hq,nq,rq,gq⟩ := outside room F (rowBad G p) (atyp G) (by omega) hp room.few
  obtain ⟨w,hw,uq⟩ := one_join rq
  obtain ⟨pw,qw⟩ := mem_common.mp hw
  have wf : w ∉ F := fun h => nq w h qw.symm
  let F₁ := insert w (insert q F)
  have h₁ : F₁.card ≤ 53 := (card_insert_le ..).trans (by have := @card_insert_le _ _ q F; omega)
  obtain ⟨v,hv,nv,rv,jv⟩ := outside room F₁ (rowBad G p) (rowBad G q) (by omega) hp (notMem_atyp.mp gq)
  obtain ⟨r,hr,_⟩ := one_join rv; obtain ⟨pr,vr⟩ := mem_common.mp hr
  obtain ⟨j,hj,_⟩ := one_join jv; obtain ⟨qj,vj⟩ := mem_common.mp hj
  have rf : r ∉ F₁ := fun h => nv r h vr.symm
  have jf : j ∉ F₁ := fun h => nv j h vj.symm
  have rj : r ≠ j := by
    intro e; have eq : r = w := uq r (mem_common.mpr ⟨pr,e ▸ qj⟩)
    exact rf (eq ▸ mem_insert_self ..)
  let F₂ := insert j (insert r (insert v F₁))
  have h₂ : F₂.card ≤ 56 := by
    have ha := card_insert_le v F₁; have hb := card_insert_le r (insert v F₁)
    have hc := card_insert_le j (insert r (insert v F₁)); dsimp [F₂]; omega
  obtain ⟨s,hs,sf⟩ := exists_mem_notMem_of_card_lt_card (h₂.trans_lt (good_degree room hp))
  have ps := mem_nbr.mp hs
  simp only [F₂,F₁,mem_insert,not_or] at sf hv rf jf
  have wr := qw.ne; have rv' := vr.ne; have jv' := vj.ne
  let f := [s,j,r,v,w,q].get ∘ petalIdx
  obtain ⟨vw,vq,vF⟩ := hv; obtain ⟨rw',rq',rF⟩ := rf; obtain ⟨jw,jq,jF⟩ := jf
  obtain ⟨sj,sr,sv,sw,sq',sF⟩ := sf
  have nd : [s,j,r,v,w,q].Nodup := by
    simp [List.nodup_cons,sj,sr,sv,sw,sq',rj.symm,jv'.symm,jw,jq,rv'.symm,rw',rq',vw,vq,wr.symm]
  have fi : Injective f := nd.injective_get.comp petalIdx_inj
  refine ⟨⟨f,fi⟩,⟨pw,qw,qj,vj,vr,pr,ps⟩,?_⟩
  rintro (_|_|_|_|_|_); exacts [hq,wf,vF,rF,jF,sF]

variable {G : SimpleGraph U}

private theorem chooseHex (room : Room G) (e : Binary.D.Copy G) (ht : ∀ i, Good G (e (.inl i))) :
    ∃ z : I × Petal ↪ U, (∀ i, Hex G (e (.inl i)) (fun t => z (i,t))) ∧ ∀ a b, e a ≠ z b := by
  let base := univ.image e
  have hbase : base.card ≤ 15 := (card_image_le.trans (by decide : (univ : Finset Old).card ≤ 15))
  obtain ⟨z,hz,hs⟩ := AliasFill.selectBlocks base (fun i f => Hex G (e (.inl i)) f) (by
    intro i F _ hF
    exact freshHex room (ht i) F (by
      rw [show Fintype.card I = 7 by decide,show Fintype.card Petal = 6 by decide] at hF; omega))
  exact ⟨z,hz, fun a b eq => hs b (eq ▸ mem_image_of_mem _ (mem_univ a))⟩

private theorem hasRow : ∀ i : I, ∃ j, i ∈ Binary.table j := by decide

/-- Lift **the supplied ordinary D**, not an existential replacement. Its old point
and row bases, on specified sheets, are unchanged (see `lift_a`, `lift_x`, `lift_row`). -/
def lift (room : Room G) (e : Binary.D.Copy (core G)) : H.Copy (double G) := by
  let d := (Copy.ofLE _ _ (core_le G)).comp e
  have ht (i : I) : Good G (d (.inl i)) := by
    obtain ⟨j,hj⟩ := hasRow i
    have h := e.toHom.map_adj (show Binary.D.Adj (.inl i) (.inr j) from hj)
    exact notMem_atyp.mp h.2.1
  let t := chooseHex room d ht
  exact copyOfHex d t.choose t.choose_spec.2 t.choose_spec.1

@[simp] theorem lift_a (room : Room G) (e : Binary.D.Copy (core G)) (i : I) :
    lift room e (pt (.a i)) = (e (.inl i),0) := rfl
@[simp] theorem lift_x (room : Room G) (e : Binary.D.Copy (core G)) (i : I) :
    lift room e (pt (.x i)) = (e (.inl i),1) := rfl
@[simp] theorem lift_row (room : Room G) (e : Binary.D.Copy (core G)) (j : Fin 8) (d : Fin 2) :
    lift room e (ln (.row j d)) = (e (.inr j),d) := rfl

theorem core_free (room : Room G) (hf : H.Free (double G)) : Binary.D.Free (core G) :=
  fun ⟨e⟩ => hf ⟨lift room e⟩

omit [Fintype U] in
/-- Also works in a larger ordinary graph with arbitrary extra edges. -/
theorem double_free_of_host {V : Type*} {A : SimpleGraph V} (hf : H.Free A)
    (h : double G ⊑ A) : H.Free (double G) := fun ⟨e⟩ => hf ⟨h.some.comp e⟩

end Erdos713.AliasDLift
