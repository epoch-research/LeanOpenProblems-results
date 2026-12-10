import Submission.Upper.PoolPaths
import Submission.Upper.BounceThin

/-! The actual last edges of packed paths make a two-sided ordinary graph.
The two sides are formal; all greedy exclusions are sets of *underlying*
host vertices, even if a vertex belongs to both sides. -/

namespace Erdos571.Local.Pool
open Finset SimpleGraph Batch

variable {V : Type} {G : SimpleGraph V}

/-- Side `false` consists of ports in `Y`. -/
structure Board (G : SimpleGraph V) (Y : Finset V) (M : ℕ) where
  side : Bool → Finset V
  ports : side false ⊆ Y
  seed : ∀ b, (side b).Nonempty
  step : ∀ b x, x ∈ side b → ∀ T : Finset V, T.card < M →
    ∃ y ∈ side (!b), G.Adj x y ∧ y ∉ T

lemma last_board [Fintype V] [DecidableRel G.Adj] {m s D C M : ℕ} (hm : 0 < m)
    (deg : ∀ v, G.degree v ≤ D) (x : V) (Y : Finset V) (pos : Y.Nonempty)
    (rich : ∀ y ∈ Y, RichEnds G (m+1) s x y) (scale : D^m ≤ C*Y.card)
    (room : (C+1)*M < s) : Nonempty (Board G Y M) := by
  classical
  let Z := reach G m x
  let E := (Z ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2
  have many : s*Y.card ≤ E.card := by
    have count : (∑ y ∈ Y, (nbr Z (fun y z ↦ G.Adj z y) y).card) ≤ E.card := by
      rw [← card_sigma]
      apply card_le_card_of_injOn (fun e : Σ _ : V, V ↦ (e.2,e.1))
      · intro e he; obtain ⟨hy,hz⟩ := mem_sigma.mp he
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_nbr.mp hz).1,hy⟩,(mem_nbr.mp hz).2⟩
      · rintro ⟨_,_⟩ _ ⟨_,_⟩ _ eq; simpa [and_comm] using eq
    apply le_trans _ count; rw [Nat.mul_comm]
    apply le_trans (by simp : Y.card*s ≤ ∑ _y ∈ Y, s)
    apply sum_le_sum; intro y hy
    obtain ⟨p,ends,sep⟩ := rich y hy
    let f (i : Fin s) : nbr Z (fun y z ↦ G.Adj z y) y := ⟨(p i).get m, mem_nbr.mpr
      ⟨by simpa [Z,(ends i).1] using get_mem_reach (p i) (Nat.le_succ m), (ends i).2 ▸ (p i).adj (Nat.lt_succ_self _)⟩⟩
    have inj : Function.Injective f := fun i l eq ↦ by
      by_contra ne; exact sep i l ne m hm (by omega) m hm (by omega) (congrArg Subtype.val eq)
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective _ inj
  obtain ⟨P,sub,loss,pre,last⟩ := Bounce.thin_two E Prod.fst Prod.snd M M
  have cost₁ : Bounce.fee Prod.fst M E ≤ (C*Y.card)*M := by
    rw [Bounce.fee_eq]; gcongr
    apply le_trans _ ((reach_le deg m x).trans scale)
    exact card_le_card (image_subset_iff.mpr fun e he ↦ (mem_product.mp (mem_filter.mp he).1).1)
  have cost₂ : Bounce.fee Prod.snd M E ≤ Y.card*M := by
    rw [Bounce.fee_eq]; apply Nat.mul_le_mul_right
    exact card_le_card (image_subset_iff.mpr fun e he ↦ (mem_product.mp (mem_filter.mp he).1).2)
  have positive : P.Nonempty := by
    have big := Nat.mul_lt_mul_of_pos_right room (card_pos.mpr pos)
    have eq : ((C+1)*M)*Y.card = (C*Y.card)*M + Y.card*M := by ring
    rw [eq] at big; exact card_pos.mp (by omega)
  let A := P.image Prod.fst
  let B := P.image Prod.snd
  have right : B ⊆ Y := image_subset_iff.mpr fun e he ↦ (mem_product.mp (mem_filter.mp (sub he)).1).2
  have edge {e : V × V} (he : e ∈ P) := (mem_filter.mp (sub he)).2
  refine ⟨⟨fun b ↦ if b then A else B,right,?_,?_⟩⟩
  · intro b; cases b <;> exact positive.image _
  · intro b v hv T hT
    cases b
    · change v ∈ B at hv; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      let F := binAt P Prod.snd p.2
      have mh {e : V × V} (he : e ∈ F) : e ∈ P ∧ e.2 = p.2 := mem_filter.mp he
      have iF : Set.InjOn Prod.fst F := fun e he z hz eq ↦ Prod.ext eq ((mh he).2.trans (mh hz).2.symm)
      obtain ⟨u,hu,fresh⟩ := exists_mem_notMem_of_card_lt_card (hT.trans_le ((last p hp).trans (card_image_of_injOn iF).ge))
      obtain ⟨e,he,rfl⟩ := mem_image.mp hu
      obtain ⟨he,eq⟩ := mh he
      exact ⟨_,mem_image_of_mem _ he,eq ▸ (edge he).symm,fresh⟩
    · change v ∈ A at hv; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      let F := binAt P Prod.fst p.1
      have mh {e : V × V} (he : e ∈ F) : e ∈ P ∧ e.1 = p.1 := mem_filter.mp he
      have iF : Set.InjOn Prod.snd F := fun e he z hz eq ↦ Prod.ext ((mh he).2.trans (mh hz).2.symm) eq
      obtain ⟨u,hu,fresh⟩ := exists_mem_notMem_of_card_lt_card (hT.trans_le ((pre p hp).trans (card_image_of_injOn iF).ge))
      obtain ⟨e,he,rfl⟩ := mem_image.mp hu
      obtain ⟨he,eq⟩ := mh he
      exact ⟨_,mem_image_of_mem _ he,eq ▸ edge he,fresh⟩

/-- Grow an arbitrary finite ranked forest, with an independently chosen
orientation for each component (and including isolated vertices). -/
theorem Board.forest {Y : Finset V} {M : ℕ} (B : Board G Y M) {N : Type} [Fintype N]
    (parent : N → Option N) (rank : N → ℕ) (col : N → Bool)
    (earlier : ∀ i p, parent i = some p → rank p < rank i)
    (alt : ∀ i p, parent i = some p → col i = !(col p))
    (T : Finset V) (room : T.card + Fintype.card N < M) :
    ∃ f : N ↪ V, (∀ i, f i ∈ B.side (col i)) ∧ (∀ i, f i ∉ T) ∧
      ∀ i p, parent i = some p → G.Adj (f p) (f i) := by
  classical
  have go (U : Finset N) : ∃ f : N → V, (∀ i ∈ U, f i ∈ B.side (col i)) ∧
      (∀ i ∈ U, f i ∉ T) ∧ Set.InjOn f U ∧ ∀ i ∈ U, ∀ p ∈ U, parent i = some p → G.Adj (f p) (f i) := by
    induction U using Finset.strongInduction with
    | H U ih =>
      by_cases nn : U.Nonempty
      · obtain ⟨x,hx,top⟩ := U.exists_max_image rank nn
        let W := U.erase x
        obtain ⟨f,ok,fresh,inj,adj⟩ := ih W (erase_ssubset hx)
        let Z := T ∪ W.image f
        have hZ : Z.card < M := (card_union_le ..).trans_lt <| (Nat.add_le_add_left
          (card_image_le.trans (card_le_univ _)) _).trans_lt room
        have pick : ∃ v ∈ B.side (col x), v ∉ Z ∧ ∀ p ∈ W, parent x = some p → G.Adj (f p) v := by
          by_cases has : ∃ p ∈ W, parent x = some p
          · obtain ⟨p,hp,eq⟩ := has
            obtain ⟨v,hv,e,hv'⟩ := B.step _ _ (ok _ hp) Z hZ
            exact ⟨v,alt x p eq ▸ hv,hv',fun q _ eq' ↦ Option.some.inj (eq.symm.trans eq') ▸ e⟩
          · obtain ⟨u,hu⟩ := B.seed (!(col x))
            obtain ⟨v,hv,_,hv'⟩ := B.step _ _ hu Z hZ
            exact ⟨v,by simpa using hv,hv',fun q hq eq ↦ (has ⟨q,hq,eq⟩).elim⟩
        obtain ⟨v,hv,hv',edges⟩ := pick
        let g := Function.update f x v
        have gx : g x = v := Function.update_self ..
        have keep {p} (hp : p ≠ x) : g p = f p := Function.update_of_ne hp ..
        have old {p} (hp : p ∈ U) (ne : p ≠ x) : p ∈ W := mem_erase.mpr ⟨ne,hp⟩
        have sep {p} (hp : p ∈ W) : v ≠ f p := fun he ↦ hv' (he ▸ mem_union_right _ (mem_image_of_mem _ hp))
        refine ⟨g,?_,?_,?_,?_⟩
        · intro p hp; rcases eq_or_ne p x with rfl | ne
          · rwa [gx]
          · rw [keep ne]; exact ok _ (old hp ne)
        · intro p hp; rcases eq_or_ne p x with rfl | ne
          · rw [gx]; exact fun hi ↦ hv' (mem_union_left _ hi)
          · rw [keep ne]; exact fresh _ (old hp ne)
        · intro p hp q hq eq; by_cases pn : p = x <;> by_cases qn : q = x
          · exact pn.trans qn.symm
          · subst p; rw [gx,keep qn] at eq; exact (sep (old hq qn) eq).elim
          · subst q; rw [gx,keep pn] at eq; exact (sep (old hp pn) eq.symm).elim
          · rw [keep pn,keep qn] at eq; exact inj (old hp pn) (old hq qn) eq
        · intro i hi p hp eq
          have pn : p ≠ x := by rintro rfl; exact (earlier i p eq).not_ge (top i hi)
          rw [keep pn]; rcases eq_or_ne i x with rfl | ne
          · rw [gx]; exact edges _ (old hp pn) eq
          · rw [keep ne]; exact adj _ (old hi ne) _ (old hp pn) eq
      · obtain rfl := not_nonempty_iff_eq_empty.mp nn
        obtain ⟨v,_⟩ := B.seed false
        exact ⟨fun _ ↦ v,by simp,by simp,by simp,by simp⟩
  obtain ⟨f,ok,avoid,inj,adj⟩ := go univ
  exact ⟨⟨f,fun _ _ ↦ inj (mem_univ _) (mem_univ _)⟩,fun i ↦ ok i (mem_univ _),
    fun i ↦ avoid i (mem_univ _), fun i p ↦ adj i (mem_univ _) p (mem_univ _)⟩

end Erdos571.Local.Pool
