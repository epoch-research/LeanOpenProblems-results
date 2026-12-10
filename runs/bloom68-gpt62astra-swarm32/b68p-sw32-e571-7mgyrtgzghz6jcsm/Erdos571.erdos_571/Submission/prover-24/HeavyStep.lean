import Submission.HeavyPinned
import Submission.HeavyModel
import Submission.CleanFromHeavy

/-! # The heavy-path cap for two-anchored subdivisions -/

set_option maxHeartbeats 2000000

namespace Erdos571
open Finset SimpleGraph
open scoped Classical

private theorem pinned_pairs {V : Type} [Fintype V] (G : SimpleGraph V) {j B N : ℕ} (hj : 2 ≤ j)
    (S : Finset (Fin (j+1) → V)) (hwalk : ∀ p ∈ S, PathCount.IsWalk G p)
    (hcap : ProperSegBound S B) (w : V) :
    ((CleanAbund.exceptional S N).filter fun p => p ⟨1,by omega⟩ = w).card ≤
      (B*B) * E571.pairCount (fun x y => N < (endFiber S x y).card)
        (G.neighborFinset w) (PathCount.reach G w (j-1)) := by
  classical
  let i : Fin (j+1) := ⟨1,by omega⟩
  let P := (CleanAbund.exceptional S N).filter fun p => p i = w
  let endpoints (p : Fin (j+1) → V) := (p 0,p (Fin.last j))
  let Y := PathCount.reach G w (j-1)
  let X := G.neighborFinset w
  let rel (x y : V) := N < (endFiber S x y).card
  have memP {p : Fin (j+1) → V} (hp : p ∈ P) :
      p ∈ S ∧ rel (p 0) (p (Fin.last j)) ∧ p i = w := by
    obtain ⟨hp',hw⟩ := mem_filter.mp hp
    obtain ⟨hpS, he⟩ := mem_filter.mp hp'
    exact ⟨hpS,he,hw⟩
  have hsize : P.card ≤ B*B*(P.image endpoints).card := by
    refine P.card_le_mul_card_image _ ?_
    rintro ⟨x,y⟩ _
    let E := (endFiber S x y).filter (fun p => p i = w)
    have hsub : P.filter (fun p => endpoints p = (x,y)) ⊆ E := by
      intro p hp
      obtain ⟨hpP,hend⟩ := mem_filter.mp hp
      obtain ⟨hs,_,hw⟩ := memP hpP
      obtain ⟨hx,hy⟩ := Prod.mk.inj hend
      exact mem_filter.mpr ⟨mem_endFiber.mpr ⟨hs,hx,hy⟩,hw⟩
    exact (card_le_card hsub).trans <| (card_split_le S i x w y).trans <|
      Nat.mul_le_mul (hcap 0 i.val (by omega) (by simp [i]) (by dsimp [i]; omega) x w)
        (hcap i.val (j-i.val) (by omega) (by dsimp [i]; omega) (by dsimp [i]; omega) w y)
  have hrel : (P.image endpoints).card ≤ E571.pairCount rel X Y := by
    rw [E571.pairCount, ← Finset.card_sigma]
    let f (e : V×V) : Sigma (fun _ : V => V) := ⟨e.2,e.1⟩
    apply Finset.card_le_card_of_injOn f
    · rintro e he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hpS,hR,hw⟩ := memP hp
      have ha := hwalk p hpS (⟨0,by omega⟩ : Fin j)
      change G.Adj (p 0) (p i) at ha
      have hx : p 0 ∈ X := (G.mem_neighborFinset ..).mpr (hw ▸ ha.symm)
      let tail := PathCount.slice p 1 (j-1) (by omega)
      have htail := (hwalk p hpS).slice 1 (j-1) (by omega)
      have hlast : tail (Fin.last (j-1)) = p (Fin.last j) := by
        dsimp [tail, PathCount.slice, Fin.last]; congr 1; exact Fin.ext (by dsimp; omega)
      have hy : p (Fin.last j) ∈ Y := PathCount.mem_reach.mpr ⟨tail,htail,hw,hlast⟩
      apply Finset.mem_sigma.mpr
      refine ⟨hy, ?_⟩
      exact (@Finset.mem_filter V (fun u => rel u (p (Fin.last j)))
        (fun u => Classical.propDecidable _) X (p 0)).mpr ⟨hx,hR⟩
    · intro e _ e' _ he
      exact Prod.ext (congrArg Sigma.snd he) (congrArg Sigma.fst he)
  exact hsize.trans (Nat.mul_le_mul_left _ hrel)

/-- Failure of the exceptional path estimate would yield a dense relation from the neighbors
of one anchor to a walk sphere. Complete this relation to a two-anchored subdivision. -/
theorem few_anchored {R U I : Type} [Fintype R] [Fintype U] [Fintype I] [Nonempty R] [Nonempty I]
    (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m K : ℕ) (hK : 1 ≤ K)
    (hc : ∀ ⦃x y⦄, T.Adj x y → c x ≠ c y) :
    CleanAbund.FewExceptional (m+1) K (rootedPower (Anchor.graph T c m) I) := by
  classical
  let t := Fintype.card (PowV R U I)
  let M := t+2+Fintype.card I * Fintype.card T.edgeSet * (m+1)
  have ht : 0 < t := by
    let _ : Nonempty (PowV R U I) := ⟨.inl (Classical.choice ‹Nonempty R›)⟩
    exact Fintype.card_pos
  intro j hj hjk B r
  let C := max 1 (K^j*r*(B*B))
  let B' := pinnedBudget C t (m+1) M
  let N := (j+1) * B' * (B*B)
  refine ⟨N,4*C*t+1,?_⟩
  intro V _ _ G _ _ hfree d hd hdeg S hpath hcap
  let _ : DecidableRel G.Adj := fun a b => Classical.propDecidable _
  by_contra! hbad
  let D := K*d
  have hpos : 0 < D := by exact Nat.mul_pos hK (by omega)
  have hsize : 4*C*t ≤ D := by
    have h := Nat.mul_le_mul_right d hK
    simp only [one_mul] at h
    exact (by omega : 4*C*t ≤ d).trans h
  have hmax (v : V) : G.degree v ≤ D := by convert! (hdeg v).2
  let i : Fin (j+1) := ⟨1,by omega⟩
  let E := CleanAbund.exceptional S N
  let P (w : V) := E.filter fun p => p i = w
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ (fun w : V => (P w).card) Finset.univ_nonempty
  have hj1 : E.card ≤ Fintype.card V * (P w).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s:=E) (t:=(Finset.univ : Finset V))
      (f:=fun p => p i) (fun _ _ => mem_univ _)]
    simpa [P] using sum_le_card_nsmul (Finset.univ : Finset V) (fun v => (P v).card) ((P w).card) hw
  have hj2 : d^j ≤ r * (P w).card := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=V))
    calc
      Fintype.card V*d^j ≤ r * E.card := hbad.le
      _ ≤ r * (Fintype.card V * (P w).card) := Nat.mul_le_mul_left r hj1
      _ = _ := by ac_rfl
  let rel (x y : V) := N < (endFiber S x y).card
  have hsub : ProperSegBound S B := by
    intro a l h _ hj x y
    exact hcap a l h (by omega) x y
  have hpins := pinned_pairs (N:=N) G hj S (fun p hp => (hpath p hp).1) hsub w
  let Q := E571.pairCount rel (G.neighborFinset w) (PathCount.reach G w (j-1))
  have hpins' : (P w).card ≤ (B*B)*Q := by convert! hpins
  have hp : D^j ≤ C*Q := by
    calc
      D^j = K^j*d^j := mul_pow ..
      _ ≤ K^j*(r*(P w).card) := Nat.mul_le_mul_left _ hj2
      _ ≤ K^j*(r*((B*B)*Q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpins')
      _ = (K^j*r*(B*B))*Q := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right Q (Nat.le_max_right ..)
  have hbase (x y : V) (hxy : rel x y) : RichPath G j x y B' :=
    rich_of_endFiber_large hpath hsub x y hxy
  obtain ⟨X,hX,Xw,b,Y,bw,bX,hY,wY,bY,XY,Yb,hxy⟩ := anchored_fat_of_pinned G w rel j (m+1) t C D M
    hj hjk ht hpos hsize hmax hp (fun x _ y _ => hbase x y)
  obtain ⟨modl⟩ := Anchor.model_of_rich T c hc m G w b X Y bw bX wY XY Xw Yb hX.ge hY.ge (le_refl M) hxy
  exact hfree (modl.contained inferInstance)

end Erdos571
