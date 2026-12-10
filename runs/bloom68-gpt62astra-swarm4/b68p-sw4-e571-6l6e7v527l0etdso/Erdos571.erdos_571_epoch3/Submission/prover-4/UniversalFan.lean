import Submission.FanSeed
import Submission.FanModel
import Submission.FanSpoke

/-!
# Simultaneous two-pin routing above a rich family

Reserve disjoint pins and two equal-sized sets of branch labels before routing.
For an odd number of full segments the first labels can be taken in the
pinned `X` pool; for an even number use the last layer of the bush to get
pinned labels in `Y`. The second pool is always taken one bushy step below a
vertex at the remaining height `r+1`, with `r` the remainder of the desired
path length on division by the rich segment length. The large-pool and bush
bounds are chosen for an arbitrary fixed blocker size, so `Fan.model` can
route all pairs with mutually private interiors.
-/

namespace Erdos571.UniversalFan
open Fan Finset Function SimpleGraph TwoPin

/-- Choose h fresh labels inside a large finite pool. -/
private theorem select {V : Type*} [DecidableEq V] (S Z : Finset V) (h : ℕ)
    (hs : Z.card + h ≤ S.card) : ∃ A : Fin h ↪ V, ∀ i, A i ∈ S ∧ A i ∉ Z := by
  have ht := Finset.le_card_sdiff Z S
  obtain ⟨P,hP,hc⟩ := Finset.exists_subset_card_eq (s := S \ Z) (n := h) (by omega)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe P |>.trans hc)).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun i ↦ Finset.mem_sdiff.mp (hP (e i).property)⟩

/-- Find a bush of any prescribed smaller height, keeping its new base outside `Z`. -/
private theorem below {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℕ} {Y Z : Finset V}
    (hZ : Z.card < T) (m n : ℕ) (hn : n ≤ m) (x : V) (hx : x ∉ Z) (hb : Bush G T Y m x) :
    ∃ w, w ∉ Z ∧ Bush G T Y n w := by
  induction m generalizing x with
  | zero =>
    have : n=0 := by omega
    subst n
    exact ⟨x,hx,hb⟩
  | succ m ih =>
    rcases eq_or_lt_of_le hn with rfl|hlt
    · exact ⟨x,hx,hb⟩
    · obtain ⟨z,_,hz,hb'⟩ := exists_fresh_child hb hZ
      exact ih (by omega) z hz hb'

/-- Gather the two ordered pinned sets without committing to any routes. -/
private theorem frame {V : Type*} [Fintype V] (G : SimpleGraph V) (h c r j T : ℕ)
    (v x : V) (X Y : Finset V) (hx : x ∈ X) (hv : ∀ x ∈ X, G.Adj v x)
    (hBush : Bush G T Y j x) (hr : r < j) (hj : 2 ≤ j) (hX : h+3 ≤ X.card)
    (hT : 2*h+4 ≤ T) :
    ∃ f : (Fin 2 ⊕ (Fin h ⊕ Fin h)) ↪ V,
      (∀ a : Fin h, G.Adj (f (.inl 0)) (f (.inr (.inl a)))) ∧
      (∀ b : Fin h, G.Adj (f (.inl 1)) (f (.inr (.inr b)))) ∧
      (∀ a, (Odd c → f (.inr (.inl a)) ∈ X) ∧ (Even c → f (.inr (.inl a)) ∈ Y)) ∧
      ∀ b, Bush G T Y r (f (.inr (.inr b))) := by
  classical
  obtain ⟨p,A,hpx,hAx,hpA,hAE⟩ : ∃ p : V, ∃ A : Fin h ↪ V,
      p ≠ x ∧ (∀ i, A i ≠ x ∧ A i ≠ p) ∧ (∀ i, G.Adj p (A i)) ∧
      (∀ i, (Odd c → A i ∈ X) ∧ (Even c → A i ∈ Y)) := by
    rcases Nat.even_or_odd c with hE|hO
    · -- Ensure a nonempty descent even at j=2, so the first pole is not x.
      have htop : Bush G T Y (j-1+1) x := by simpa [Nat.sub_add_cancel (by omega : 1≤j)] using hBush
      obtain ⟨z,_,hz,hzb⟩ := exists_fresh_child (B := {x}) htop (by simp; omega)
      obtain ⟨p,hp,hpb⟩ := below (Z := {x}) (by simp; omega : _ < T) (j-1) 1 (by omega) z hz hzb
      let N := univ.filter fun u : V ↦ G.Adj p u ∧ Bush G T Y 0 u
      have hN : T ≤ N.card := bush_succ_of_decidable.mp hpb
      have hforb : ({x,p}:Finset V).card ≤ 2 := by simpa using card_insert_le x ({p} : Finset V)
      obtain ⟨A,hA⟩ := select N {x,p} h (by omega)
      refine ⟨p,A,by simpa using hp,fun i ↦ by simpa using (hA i).2,fun i ↦ (mem_filter.mp (hA i).1).2.1,?_⟩
      exact fun i ↦ ⟨fun hO ↦ False.elim ((Nat.not_odd_iff_even.mpr hE) hO),fun _ ↦
        bush_zero.mp (mem_filter.mp (hA i).1).2.2⟩
    · have hforb : ({x,v}:Finset V).card ≤ 2 := by simpa using card_insert_le x ({v} : Finset V)
      obtain ⟨A,hA⟩ := select X {x,v} h (by omega)
      exact ⟨v,A,(hv x hx).ne,fun i ↦ by simpa using (hA i).2,fun i ↦ hv _ (hA i).1,
        fun i ↦ ⟨fun _ ↦ (hA i).1,fun hE ↦ False.elim ((Nat.not_even_iff_odd.mpr hO) hE)⟩⟩
  let Z := insert p (univ.map A)
  have hZ : Z.card ≤ h+1 := by simpa only [card_map,card_univ,Fintype.card_fin,Z] using card_insert_le p (univ.map A)
  have hxZ : x ∉ Z := by
    simp only [Z,mem_insert,mem_map,mem_univ,true_and,not_or,not_exists]
    exact ⟨hpx.symm,fun i ↦ (hAx i).1⟩
  obtain ⟨q,hq,hqB⟩ := below (Y:=Y) (Z:=Z) (by omega : Z.card < T) j (r+1) (by omega) x hxZ hBush
  let N := univ.filter fun u : V ↦ G.Adj q u ∧ Bush G T Y r u
  have hN : T ≤ N.card := bush_succ_of_decidable.mp hqB
  obtain ⟨B,hB⟩ := select N (insert q Z) h (by have := card_insert_le q Z; omega)
  have qp : q ≠ p := fun he ↦ hq (he ▸ mem_insert_self _ _)
  have qA (i) : q ≠ A i := fun he ↦ hq (he ▸ mem_insert_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
  have hBA (i j) : A i ≠ B j := fun he ↦ (hB j).2 (he ▸ mem_insert_of_mem (mem_insert_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩)))
  have hBp (j) : p ≠ B j := fun he ↦ (hB j).2 (he ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hBq (j) : q ≠ B j := fun he ↦ (hB j).2 (he ▸ mem_insert_self _ _)
  let poles (i : Fin 2) := ![p,q] i
  have hpole : Injective poles := by intro i j; fin_cases i <;> fin_cases j <;> simp [poles,qp,qp.symm]
  let f : (Fin 2 ⊕ (Fin h ⊕ Fin h)) ↪ V :=
    ⟨Sum.elim poles (Sum.elim A B), hpole.sumElim (A.injective.sumElim B.injective hBA) (by
      intro i j
      rcases j with j|j <;> fin_cases i
      · exact (hAx j).2.symm
      · exact qA j
      · exact hBp j
      · exact hBq j)⟩
  exact ⟨f, hpA, fun i ↦ (mem_filter.mp (hB i).1).2.1, hAE,fun i ↦ (mem_filter.mp (hB i).1).2.2⟩

/-- Rich paths of any length `2 ≤ j ≤ s+1` force a fully two-pin-subdivided biclique. -/
theorem rich_pinned (h s K j c : ℕ) (hj : 2 ≤ j) (hjs : j ≤ s+1) (hK : 0 < K) (hc : 0<c) :
    ∃ M req : ℕ, ∀ {q : ℕ} (G : SimpleGraph (Fin q)) [DecidableRel G.Adj] (d : ℕ),
        req ≤ d → G.maxDegree ≤ K * d → Rich G j d c M → (biclique h).pinned s ⊑ G := by
  classical
  obtain ⟨cap,hcap⟩ := model.{0} h s
  let k := s+1
  let t := k/j
  let r := k%j
  have hj' : 0<j := by omega
  have ht : 0<t := Nat.div_pos hjs hj'
  have hr : r<j := Nat.mod_lt _ hj'
  have hlen : t*j+r = k := by simpa only [t,r,Nat.mul_comm] using Nat.div_add_mod k j
  let T := cap+r+t+t*j+2*h+10
  obtain ⟨M,req,hseed⟩ := seed K c j T T hK hc hj
  refine ⟨M,req+1,?_⟩
  intro q G _ d hd hΔ hrich
  let : Nonempty (Fin q) := ⟨hrich.choose⟩
  obtain ⟨v,x,X,Y,hx,hv,hX,hY,hcon,hb⟩ := hseed G (show req ≤ d by omega) hΔ hrich
  obtain ⟨f,hA,hB,hC,hD⟩ := frame G h t r j T v x X Y hx hv hb hr hj (by dsimp [T] at *; omega) (by dsimp [T]; omega)
  refine hcap G f hA hB ?_
  intro i j B hcard
  have hdif : f (.inr (.inl i)) ≠ f (.inr (.inr j)) := f.injective.ne (by simp)
  have hh := spoke (B:=B) ht hdif (hC i).1 (hC i).2 hcon (hD j)
      (by dsimp [T] at hX; omega) (by dsimp [T] at hY; omega) (by dsimp [T]; omega)
  simpa only [hlen] using hh

end Erdos571.UniversalFan
