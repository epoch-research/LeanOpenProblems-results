import Submission.Upper.PoolDensity
import Submission.Upper.BounceFilter

/-! Freeze the second vertex after paying for rich proper subpaths. Once the
first vertex is fixed, the remaining suffix has bounded multiplicity. -/

namespace Erdos571.Local.Pool
open Finset SimpleGraph Batch Bounce

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
noncomputable def reach (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → Finset V
  | 0, x => {x}
  | m+1, x => (reach G m x).biUnion fun z ↦ G.neighborFinset z

lemma reach_le {D : ℕ} (deg : ∀ v, G.degree v ≤ D) (m : ℕ) (x : V) :
    (reach G m x).card ≤ D^m := by
  classical
  induction m with
  | zero => simp [reach]
  | succ m ih =>
    exact (card_biUnion_le_card_mul _ _ _ fun y _ ↦ deg y).trans
      ((Nat.mul_le_mul_right _ ih).trans_eq (pow_succ _ _).symm)

lemma get_mem_reach {j : ℕ} (p : Segment G j) {i : ℕ} (hi : i ≤ j) : p.get i ∈ reach G i (p.get 0) := by
  classical
  induction i with
  | zero => simp [reach]
  | succ i ih => exact mem_biUnion.mpr ⟨p.get i, ih (by omega), (G.mem_neighborFinset ..).mpr (p.adj (a := i) (by omega))⟩

/-- A rectangular relation with positive density on scales `D` and `D^m`. -/
structure Rectangle (G : SimpleGraph V) (m s D A : ℕ) where
  left : Finset V
  right : Finset V
  left_le : left.card ≤ D
  right_le : right.card ≤ D^m
  mass : D*D^m < A * ∑ x ∈ left, (nbr right (RichEnds G (m+1) s) x).card

lemma rectangle_of_light {m s D A L : ℕ} {cut : ℕ → ℕ} (deg : ∀ v, G.degree v ≤ D)
    (bd : Counts cut m L) (U : Finset (Segment G (m+1)))
    (rich : ∀ p ∈ U, RichEnds G (m+1) s (p.get 0) (p.get (m+1)))
    (light : ∀ p ∈ U, LightTo cut m p) (mass : Fintype.card V * D^(m+1) < A*U.card) :
    Nonempty (Rectangle G m s D (A*L)) := by
  classical
  obtain ⟨w,-,hw⟩ := large_fiber U univ (fun p ↦ p.get 1) (fun _ _ ↦ mem_univ _) (by simpa using mass)
  let F := nbr U (fun (w : V) (p : Segment G (m+1)) ↦ p.get 1 = w) w
  let suf (p : Segment G (m+1)) := p.slice 1 m (by omega)
  have start (p : Segment G (m+1)) : (suf p).get 0 = p.get 1 := by simp [suf]
  have stop (p : Segment G (m+1)) : (suf p).get m = p.get (m+1) := by simp [suf,add_comm]
  let X := G.neighborFinset w
  let Y := reach G m w
  let R := RichEnds G (m+1) s
  let E := X.sigma (nbr Y R)
  let key (p : Segment G (m+1)) : Σ _ : V, V := ⟨p.get 0,p.get (m+1)⟩
  have maps (p) (hp : p ∈ F) : key p ∈ E := by
    obtain ⟨hu,eq⟩ := mem_nbr.mp hp
    apply mem_sigma.mpr; constructor
    · exact (G.mem_neighborFinset ..).mpr (eq ▸ (p.adj (a := 0) (by omega)).symm)
    · apply mem_nbr.mpr; refine ⟨?_,rich _ hu⟩
      simpa only [start,stop,eq,Y] using get_mem_reach (suf p) le_rfl
  have cnt : F.card ≤ L*E.card := by
    apply card_le_mul_card_image_of_maps_to maps
    intro e _
    let K := F.filter fun p ↦ key p = e
    have memK (p) (hp : p ∈ K) := mem_filter.mp hp
    have inj : Set.InjOn suf K := by
      intro p hp q hq eq
      apply segment_ext; intro i hi
      cases i with
      | zero => exact congrArg Sigma.fst ((memK _ hp).2.trans (memK _ hq).2.symm)
      | succ i => simpa only [suf,Segment.get_slice _ (by omega : i ≤ m),Nat.one_add] using congrArg (fun r ↦ r.get i) eq
    change K.card ≤ L
    rw [← card_image_of_injOn inj]
    apply bd le_rfl _ w e.2
    · intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact Prod.ext ((start _).trans (mem_nbr.mp (memK _ hp).1).2) ((stop _).trans (congrArg (fun z : Σ _ : V, V ↦ z.2) (memK _ hp).2))
    · intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact (light p (mem_nbr.mp (memK _ hp).1).1).slice le_rfl _
  refine ⟨⟨X,Y,deg _,reach_le deg ..,?_⟩⟩
  have hm := hw.trans_le (Nat.mul_le_mul_left A cnt)
  simpa only [E,card_sigma,pow_succ,mul_comm D,mul_assoc] using hm

/-- Abstract only the forcing implication from a dense rectangle; all
proper-light losses (including the vacuous ones at length two) are paid here. -/
theorem few_of_rectangles {W : Type} {H : SimpleGraph W} {m : ℕ}
    (prev : ∀ d, 2 ≤ d → d ≤ m → Few H d)
    (force : ∀ C : ℕ, ∃ s N : ℕ, ∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      N ≤ D → (∀ v, G.degree v ≤ D) → Rectangle G m s D C → H ⊑ G) : Few H (m+1) := by
  classical
  intro A
  let B := 2*(A+1)
  let K := B*((m+1)+1)^2
  have per (d : ℕ) : ∃ u M : ℕ, 2 ≤ d → d ≤ m → ∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      M ≤ D → (∀ v, G.degree v ≤ D) → H.Free G → K*(rawRichPaths G d u).card ≤ n*D^d := by
    by_cases h : 2 ≤ d ∧ d ≤ m
    · obtain ⟨u,M,ok⟩ := prev d h.1 h.2 K; exact ⟨u,M,fun _ _ ↦ ok⟩
    · exact ⟨0,0,fun h₁ h₂ ↦ (h ⟨h₁,h₂⟩).elim⟩
  choose cut start ok using per
  obtain ⟨L,bd⟩ := counts_exist cut m
  obtain ⟨s,N,draw⟩ := force (B*L)
  refine ⟨s,max N ((range (m+1)).sup start),?_⟩
  intro n D G _ hD deg free
  let R := rawRichPaths G (m+1) s
  let U := R.filter (LightTo cut m)
  have loss := proper_loss (B := B) (by dsimp [B]; positivity) deg R cut (by
    intro d h₂ hd
    simpa only [Fintype.card_fin] using ok d h₂ (by omega) n D G
      ((le_sup (f := start) (mem_range.mpr hd)).trans ((le_max_right ..).trans hD)) deg free)
  rw [Nat.add_sub_cancel,Fintype.card_fin] at loss
  by_contra! mass
  change n*D^(m+1) < A*R.card at mass
  have he := card_filter_add_card_filter_not (s := R) (LightTo cut m)
  have mult := congrArg (B*·) he
  rw [Nat.mul_add] at mult
  have hmass : Fintype.card (Fin n)*D^(m+1) < B*U.card := by
    rw [Fintype.card_fin]
    have h := Nat.mul_lt_mul_of_pos_left mass (by decide : 0 < 2)
    have inc : 2*(A*R.card) ≤ B*R.card := by rw [← Nat.mul_assoc]; gcongr; dsimp [B]; omega
    change B*U.card + _ = _ at mult
    omega
  obtain ⟨rec⟩ := rectangle_of_light deg bd U (fun _ hp ↦ mem_raw.mp (mem_filter.mp hp).1) (fun _ hp ↦ (mem_filter.mp hp).2) hmass
  exact free (draw n D G ((le_max_left ..).trans hD) deg rec)

end Erdos571.Local.Pool
