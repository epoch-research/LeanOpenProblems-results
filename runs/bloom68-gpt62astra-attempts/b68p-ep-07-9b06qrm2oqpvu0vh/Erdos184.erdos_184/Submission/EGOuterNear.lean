import Submission.EGOuterBase

/-! # Cleaning the near band at one degree scale

After thinning, each mixed cycle pays for itself with distinct residual base
edges. At its base vertices it spends no more spokes than base incidences.
-/
namespace EG.Outer
open Thin Finset
variable {V : Type*} [DecidableEq V]

private theorem nbr_split {E A : Edges V} (hA : A ⊆ E) (S : Finset V) (v : V) :
    (nbr (E\A) S v).card + (nbr A S v).card = (nbr E S v).card := by
  rw [nbr_sub, card_sdiff_add_card_eq_card (nbr_mono hA Subset.rfl v)]

private theorem nbr_chain {E A R : Edges V} (hA : A ⊆ E) (hR : R ⊆ A) (S : Finset V) (v : V) :
    (nbr (E\A) S v).card + (nbr (A\R) S v).card = (nbr (E\R) S v).card := by
  have := nbr_split hA S v
  have := nbr_split hR S v
  have := nbr_split (hR.trans hA) S v
  omega

/-- Prepend a packed batch to a cleanup of its residuals. The two actual
spoke charges add, as do the base incidences paying for them. -/
private theorem prepend {S B : Finset V} {F J G H : Edges V} {K t a b n c : ℕ}
    (hG : G ⊆ F) (hH : H ⊆ J) (dis : Disjoint F J)
    (first : Pack ((F\G) ∪ (J\H)) a)
    (paid : ∀ v ∈ S, (nbr (J\H) B v).card ≤ (nbr (F\G) S v).card)
    (rest : Clean S B G H K t b c) (budget : a+b ≤ n) : Clean S B F J K t n c := by
  obtain ⟨R,hR,L,hL,T,hT,small,remain,pk,pay⟩ := rest
  refine ⟨R,hR.trans hG,L,hL.trans hH,T,hT,small,remain,?_,?_⟩
  · have eqn : ((F\G) ∪ (J\H)) ∪ ((G\R) ∪ (H\L)) = (F\R) ∪ (J\L) := calc
      _ = ((F\G) ∪ (G\R)) ∪ ((J\H) ∪ (H\L)) := by ac_rfl
      _ = _ := by rw [sdiff_union_sdiff_cancel hG hR, sdiff_union_sdiff_cancel hH hL]
    have sep : Disjoint ((F\G) ∪ (J\H)) ((G\R) ∪ (H\L)) := by
      apply Finset.disjoint_union_left.mpr
      simp only [Finset.disjoint_union_right]
      exact ⟨⟨disjoint_sdiff_self_left.mono_right sdiff_subset,
               dis.mono sdiff_subset (sdiff_subset.trans hH)⟩,
             ⟨dis.symm.mono sdiff_subset (sdiff_subset.trans hG),
               disjoint_sdiff_self_left.mono_right sdiff_subset⟩⟩
    rw [← eqn]
    exact (first.join pk sep).mono budget
  · intro v hv
    rw [← nbr_chain hH hL B v, ← nbr_chain hG hR S v]
    exact Nat.add_le_add (paid v hv) (pay v hv)

/-- Even after forgetting the orientation, distinct paths of the matching
charge distinct real base edges. -/
private theorem count_paths {P : Finset (V × V)} {F X : Edges V} {l : List (V × V)}
    (hP : Matching P F) (hn : l.Nodup) (memP : ∀ p ∈ l, p ∈ P)
    (used : ∀ p ∈ l, s(p.1,p.2) ∈ X) : l.length ≤ X.card := by
  rw [← List.toFinset_card_of_nodup hn]
  apply card_le_card_of_injOn (fun p : V × V ↦ s(p.1,p.2))
  · exact fun p hp ↦ used p (List.mem_toFinset.mp hp)
  · intro p hp q hq he
    have hpP := memP p (List.mem_toFinset.mp hp)
    have hqP := memP q (List.mem_toFinset.mp hq)
    rcases Sym2.eq_iff.mp he with h | h
    · exact (hP.2 p hpP q hqP false false h.1).1
    · exact (hP.2 p hpP q hqP false true h.1).1

private theorem mixed_cycles (S B C : Finset V) (F J : Edges V) (D K : ℕ)
    (hd : Disjoint S B) (hC : C ⊆ S) (hF : On F C) (dis : Disjoint F J)
    (hD : 0 < D) (hK : 1 ≤ K) (hscale : 4096*K^2 ≤ D)
    (reserve : ∀ v ∈ C, D + (nbr F S v).card ≤ (nbr J B v).card) :
    ∃ m : ℕ, m*D ≤ 32*K*F.card ∧ Clean S B F J K 2 m 0 := by
  classical
  obtain ⟨P,hP,cover⟩ := maximal_matching F C hF
  by_cases large : B.card < K*P.card
  · let U := fun p e ↦ nbr J B (endpoint p e)
    have lists (p : V × V) (hp : p ∈ P) (e : Bool) : U p e ⊆ B ∧ D ≤ (U p e).card := by
      have hv := marks_sub hP hF (end_mem hp e)
      exact ⟨filter_subset .., (Nat.le_add_right ..).trans (reserve _ hv)⟩
    -- The positive reserve at even one eligible endpoint rules out an empty B.
    have hB : B.Nonempty := by
      obtain ⟨p,hp⟩ : P.Nonempty := nonempty_of_ne_empty (by rintro rfl; simp at large)
      obtain ⟨hs,hn⟩ := lists p hp false
      exact card_pos.mp (hD.trans_le (hn.trans (card_le_card hs)))
    obtain ⟨sgn,c,_,progress⟩ := port_cycle P B U D K hB hK hscale large.le lists
    have hne : c.paths ≠ [] := by intro he; simp [he] at progress; omega
    have hFS : On F S := by
      intro x y he
      obtain ⟨hx,hy,hxy⟩ := hF x y he
      exact ⟨hC hx,hC hy,hxy⟩
    obtain ⟨X,hX,Y,hY,cycle,paid,used⟩ := lift_matching hP hFS hd c hne
    have count := count_paths hP c.paths_nodup c.paths_mem used
    have step := progress.trans (Nat.mul_le_mul_left (32*K) count)
    have shrink : (F\X).card < F.card := by
      have := (List.length_pos_iff.mpr hne).trans_le count
      have := card_sdiff_add_card_eq_card hX
      omega
    have spare (v : V) (hv : v ∈ C) : D + (nbr (F\X) S v).card ≤ (nbr (J\Y) B v).card := by
      have := reserve v hv
      have := paid v (hC hv)
      have := nbr_split hX S v
      have := nbr_split hY B v
      omega
    obtain ⟨m,hm,rest⟩ := mixed_cycles S B C (F\X) (J\Y) D K hd hC (on_sub hF sdiff_subset)
      (dis.mono sdiff_subset sdiff_subset) hD hK hscale spare
    refine ⟨1+m,?_,?_⟩
    · calc (1+m)*D = D + m*D := by simp [Nat.add_mul]
           _ ≤ 32*K*X.card + 32*K*(F\X).card := Nat.add_le_add step hm
           _ = 32*K*F.card := by rw [← Nat.mul_add, Nat.add_comm X.card, card_sdiff_add_card_eq_card hX]
    · apply prepend (a := 1) sdiff_subset sdiff_subset dis _ _ rest le_rfl
      · simpa only [Finset.sdiff_sdiff_eq_self hX, Finset.sdiff_sdiff_eq_self hY] using cycle
      · simpa only [Finset.sdiff_sdiff_eq_self hX, Finset.sdiff_sdiff_eq_self hY] using paid
  · refine ⟨0,by simp,F,Subset.rfl,J,Subset.rfl,marks P,(marks_sub hP hF).trans hC,?_,?_,?_,?_⟩
    · calc K*(marks P).card ≤ K*(2*P.card) := Nat.mul_le_mul_left _ (marks_card P)
           _ = 2*(K*P.card) := by ring
           _ ≤ _ := Nat.mul_le_mul_left 2 (le_of_not_gt large)
    · have he : inside F (S\marks P) = ∅ := by
        apply edge_ext
        intro x y
        simp only [mem_inside, mem_sdiff, notMem_empty, iff_false]
        rintro ⟨h,hx,hy⟩
        exact (cover x y h).elim hx.2 hy.2
      simp [he]
    · simpa using (Pack.empty (V := V))
    · simp [nbr]
termination_by F.card
decreasing_by exact shrink

/-- Clean the near band with `100000*|C|` thinning pieces and at most
`16*|C|` mixed cycles, charging only spokes actually removed. -/
theorem near : NearStatement V := by
  intro S B C F J D K hd hC hF hJ hD hK hscale hsqrt deg reserve
  obtain ⟨G,hG,thin_size,packed⟩ := thin_near F C D hD hF deg
  have pos : 0 < D := lt_of_lt_of_le (by decide : 0 < 2^50) hD
  have dis : Disjoint F J := by
    apply disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with | _ x y =>
      intro he hj
      obtain ⟨hx,hy,_⟩ := hF x y he
      rcases hJ x y hj with h | h
      · exact disjoint_left.mp hd (hC hy) h.2
      · exact disjoint_left.mp hd (hC hx) h.1
  have spare (v : V) (hv : v ∈ C) : D + (nbr G S v).card ≤ (nbr J B v).card :=
    (Nat.add_le_add_left (card_le_card (nbr_mono hG Subset.rfl v)) D).trans (reserve v hv)
  obtain ⟨m,hm,rest⟩ := mixed_cycles S B C G J D K hd hC (on_sub hF hG)
    (dis.mono_left hG) pos hK hscale spare
  have cycles := near_loop_budget pos hsqrt thin_size hm
  apply prepend (a := 100000*C.card) hG (Subset.rfl : J ⊆ J) dis _ _ rest _
  · simpa using packed
  · simp [nbr]
  · omega

end EG.Outer
