import Submission.HeavyRich
import Submission.HeavyLastEdge

/-! # The heavy-path alternative

A high concentration of heavy paths gives a second vertex with a dense relation
between its neighborhood and the terminals. Restore all paths on the retained
rich pairs, and select a common wing by averaging with these paths as weights.
A two-sided peeling argument on the last edges now produces the fan core.
-/

namespace E571
noncomputable section
open Finset SimpleGraph Heavy
open scoped Classical

/-- The fan lemma rules out too many heavy paths, for every family satisfying
the fixed-endpoints, fixed-internal-position multiplicity bound. -/
theorem heavyStep {V E : Type} [Fintype V] [Fintype E] (P : Pat V E) (k : ℕ) :
    FanLemma P k → HeavyStep P k := by
  classical
  intro fan j hj hk K C F
  obtain ⟨n,rfl⟩ : ∃ n, j = n+2 := ⟨j-2,by omega⟩
  obtain ⟨M,t,hfan⟩ := fan (n+2) hj hk
  let r := Fintype.card V
  let a := (C+1)*(F+1)
  let b := K^(n+2)+1
  let D := (2*a)*b
  let L := (2*D)^r
  let g := M*(F+1)*b
  let T := L*(g+1)*(2*a) + ((n+2)+1)*(t*F)
  have ha : 0 < a := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hb : 0 < b := Nat.succ_pos _
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide) ha) hb
  have hL : 0 < L := pow_pos (Nat.mul_pos (by decide) hD) _
  refine ⟨T,(2*D)*r,?_⟩
  intro W _ _ G _ d hd _ hdeg hfree S hp hm
  by_contra! hmuch
  obtain ⟨w,A,hA,hden,hmass⟩ := choose_rich (a := a) (b := b) (T := T) G
    (fun x => (hdeg x).2) S hp hm (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
    (Nat.le_succ _) hb hmuch
  let X := G.neighborFinset w
  let N := richNb S T X
  obtain ⟨U,hUS,hends,hfull⟩ := all_rich_paths S T X A
  obtain ⟨H,hHX,hH,Q,hQU,hweight,hcommon⟩ := select_wing X U
    (fun x p => Rich S T x (p (Fin.last (n+2)))) D hD
    (fun p h => (hden _ (hends p h).1).trans (Nat.mul_le_mul_left D (card_le_card (by
      intro x hx; simpa only [X,richNb,mem_filter] using hx)))) r (hd.trans (hdeg w).1)
  have hQ : Q ⊆ S := hQU.trans hUS
  -- The wing choices lose at most L; T was chosen to pay for this and for peeling.
  have hlarge : g*d^(n+2) < Q.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := L)
    calc
      L*(g*d^(n+2)) ≤ (L*(g+1))*d^(n+2) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ g))
      _ < (L*(g+1))*((2*a)*∑ y ∈ A, (N y).card) :=
        Nat.mul_lt_mul_of_pos_left hmass (Nat.mul_pos hL (Nat.succ_pos _))
      _ = (L*(g+1)*(2*a))*(∑ y ∈ A, (N y).card) := by ring
      _ ≤ T*(∑ y ∈ A, (N y).card) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ ≤ U.card := hfull
      _ ≤ L*Q.card := hweight
  let A' := Q.image fun p => p (Fin.last (n+2))
  have hA' : A' ⊆ A := by
    intro y hy; obtain ⟨p,h,rfl⟩ := mem_image.mp hy; exact (hends p (hQU h)).1
  have hpre : X.card*(K*d)^(n+1) ≤ b*d^(n+2) :=
    (volume (hdeg w).2 (Nat.le_refl _)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hvol : X.card*A'.card ≤ b*d^(n+2) :=
    (Nat.mul_le_mul_left _ ((card_le_card hA').trans hA)).trans hpre
  have hcost : M * (A'.card*(X.card*F) + X.card*(K*d)^(n+1)) ≤ g*d^(n+2) := calc
    _ ≤ M * (b*d^(n+2)*F + b*d^(n+2)) := by
      apply Nat.mul_le_mul_left; apply Nat.add_le_add _ hpre
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right F hvol
    _ = _ := by dsimp only [g]; ring
  have hf : ∀ x y z, (fiber₃ Q x y z (Fin.last (n+1)).castSucc).card ≤ F := by
    intro x y z
    refine (card_le_card ?_).trans (hm x y z (Fin.last (n+1)).castSucc (by simp) (by simp))
    intro p h
    obtain ⟨h',hz⟩ := mem_filter.mp h
    obtain ⟨hq,hx,hy⟩ := mem_filter.mp h'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hQ hq,hx,hy⟩,hz⟩
  obtain ⟨core,hcore⟩ := last_edge_core G (fun x => (hdeg x).2) X A' Q
    (fun p h => hp p (hQ h)) (fun p h => (hends p (hQU h)).2)
    (fun p h => mem_image_of_mem _ h) hf (hcost.trans_lt hlarge)
  let e : V ≃ H := Fintype.equivOfCardEq (by rw [Fintype.card_coe]; exact hH.symm)
  let wing : V ↪ W := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ H))
  apply hfree (hfan W G w wing core (fun v => (G.mem_neighborFinset _ _).mp (hHX (e v).property)) ?_)
  intro v y hy
  obtain ⟨p,hpQ,rfl⟩ := mem_image.mp (hcore hy)
  apply plug_of_many S hp hm
  exact lt_of_le_of_lt (Nat.le_add_left _ _) (hcommon (wing v) (e v).property p hpQ)

end
end E571
