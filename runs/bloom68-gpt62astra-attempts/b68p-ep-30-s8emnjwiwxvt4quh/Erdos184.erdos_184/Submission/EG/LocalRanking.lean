import Submission.EG.LocalLinks

/-! # The rank on unmarked links and the cost of forced bridges -/
namespace EG184.Local
open Finset SimpleGraph
universe u

open Classical in
theorem rank_links {V : Type u} [Fintype V] {G : SimpleGraph V} {x : V → ℕ} {l : ℕ} {A B : Finset (V×V)}
    (H : Links G x l A B) (rnd : ∀ (I O : Type u) [Fintype I] [Fintype O], RoundProp I O V) :
    ∃ (σ : Equiv.Perm B) (M : Finset A) (r : B → ℕ), (∀ e, σ (H.pre e) = H.post e) ∧
      (∀ b, r b < 2*(2^l)) ∧ (∀ e ∉ M, r (H.pre e) + linkLen x l (H.pre e).val (H.post e).val ≤ r (H.post e)) ∧
      ∀ v, ((M.filter fun e => v ∈ endsOf e.val).card : ℝ) ≤ 4*(2+bill G x l v) + 5 := by
  classical
  let p := 2^l
  let pos (v : V) := x v % p
  let base (b : B) := 2*(pos b.val.1 + pos b.val.2)
  let len (e : A) := linkLen x l (H.pre e).val (H.post e).val
  have hp : 0 < p := by dsimp [p]; positivity
  have hb (v : V) : pos v < p := Nat.mod_lt _ hp
  have hl (e : A) : 0 < len e := by have := H.posR e; dsimp [len,linkLen]; omega
  have phase (e : A) : base (H.pre e) + len e ≡ base (H.post e) [MOD p] := by
    let b := H.pre e
    let c := H.post e
    have hh := ((gap_congr (hb b.val.1) (hb c.val.1)).add (gap_congr (hb b.val.2) (hb c.val.2))).mul_left 2
    convert hh using 1; dsimp [base,len,linkLen,b,c,p,pos,gap,circ]; ring
  obtain ⟨σ,M,r,hs,hr,hi,hm⟩ := select_partial p hp H.pre H.post H.pre_inj H.post_inj len hl base phase
    (fun e => endsOf e.val) (fun e => card_insert_le .. |>.trans (by simp)) rnd
  refine ⟨σ,M,r,hs,hr,hi,fun v => (hm v).trans (add_le_add ?_ le_rfl)⟩
  simpa only [p,Nat.cast_pow,Nat.cast_ofNat,len] using H.load v

open Classical in
theorem leg_count {E V : Type*} (F : Finset E) (f : E → V) (v : V) :
    (F.val.map f).count v = (F.filter fun e => v = f e).card := by rw [Multiset.count_map]; rfl

open Classical in
/-- At either leg of a forced arrow there is at most one own skip; the other
forced arrows at that leg inject into the votes received. -/
theorem forced_leg {E V : Type*} [Fintype V] (F : Finset E) (s t : E → V)
    (huniq : ∀ i j, s i = s j → t i = t j → i = j) (skip : V → Option V)
    (hs : ∀ i ∈ F, skip (s i) = some (t i) ∨ skip (t i) = some (s i)) (v : V) :
    (F.val.map s).count v ≤ 1 + receive skip v := by
  classical
  let X := F.filter fun i => v = s i
  let P (i : E) := skip v = some (t i)
  have hy : (X.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    apply huniq i j ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    exact Option.some.inj (hi'.symm.trans hj')
  have hz : (X.filter fun i => ¬P i).card ≤ receive skip v := by
    apply card_le_card_of_injOn t
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases hs i hi with h | h
      · exact (hp (by change skip v = some (t i); rwa [hv])).elim
      · rwa [hv]
    · intro i hi j hj he
      exact huniq _ _ (((mem_filter.mp (mem_filter.mp hi).1).2).symm.trans (mem_filter.mp (mem_filter.mp hj).1).2) he
  rw [leg_count]; change X.card ≤ _
  rw [← X.card_filter_add_card_filter_not P]; omega

end EG184.Local
