import Submission.E571.LightSupply

/-! Double counting finite role assignments and ordered pins. -/
namespace E571.Light
open Finset SimpleGraph Function
variable {V : Type} {G : SimpleGraph V}

def Labelled {N : ℕ} (c : V → Fin (N+1)) (p : PathN G N) := ∀ j, c (p.v j) = j

def roleCost (N : ℕ) := (N+1)^(N+1)

open scoped Classical in
/-- Correct a labeling on the vertices of a path, recording its overwritten
values. This is an injection, giving the random-role probability without any
probability theory (or division by the order of the host). -/
private lemma repair_bound [Fintype V] {N : ℕ} (p : PathN G N) :
    (univ : Finset (V → Fin (N+1))).card ≤
      roleCost N * (univ.filter fun c => Labelled c p).card := by
  classical
  let C := (univ : Finset (V → Fin (N+1)))
  let A := C.filter fun c => Labelled c p
  let fix (c : V → Fin (N+1)) (x : V) := if h : x ∈ Set.range p.v then Classical.choose h else c x
  have ok (c : V → Fin (N+1)) : Labelled (fix c) p := by
    intro j; have h : p.v j ∈ Set.range p.v := ⟨j,rfl⟩
    simpa only [fix,dif_pos h] using p.inj (Classical.choose_spec h)
  let store (c : V → Fin (N+1)) := (fix c,c ∘ p.v)
  have bound : C.card ≤ (A ×ˢ (univ : Finset (Fin (N+1) → Fin (N+1)))).card := by
    apply card_le_card_of_injOn store
    · exact fun c _ => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ok c⟩,mem_univ _⟩
    · intro c _ c' _ he; funext x
      by_cases hx : x ∈ Set.range p.v
      · obtain ⟨j,rfl⟩ := hx; exact congrFun (congrArg Prod.snd he) j
      · simpa only [store, Prod.fst, fix, dif_neg hx] using congrFun (congrArg Prod.fst he) x
  simpa only [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,roleCost,A,C,mul_comm] using bound

open scoped Classical in
lemma select_labels [Fintype V] {N : ℕ} (S : Finset (PathN G N)) :
    ∃ c, S.card ≤ roleCost N * (S.filter (Labelled c)).card := by
  classical
  let C := (univ : Finset (V → Fin (N+1)))
  let A (c : V → Fin (N+1)) := S.filter (Labelled c)
  obtain ⟨c,_,hm⟩ := C.exists_max_image (fun l => (A l).card) univ_nonempty
  refine ⟨c,Nat.le_of_mul_le_mul_left (c := C.card) ?_ (card_pos.mpr univ_nonempty)⟩
  have double : (∑ p ∈ S, (C.filter fun l => Labelled l p).card) = ∑ l ∈ C, (A l).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p l => Labelled l p)
  have he := sum_le_sum (fun p (_ : p ∈ S) => repair_bound p)
  change (∑ _p ∈ S, C.card) ≤ ∑ p ∈ S, roleCost N*(C.filter fun l => Labelled l p).card at he
  rw [← mul_sum, double, sum_const,nsmul_eq_mul] at he
  have hmax := sum_le_sum hm
  simp only [sum_const,nsmul_eq_mul] at hmax
  change (∑ i ∈ C, (A i).card) ≤ C.card*(A c).card at hmax
  calc C.card * S.card = S.card * C.card := mul_comm ..
       _ ≤ _ := he
       _ ≤ _ := Nat.mul_le_mul_left (roleCost N) hmax
       _ = _ := by change _ = C.card*(roleCost N*(A c).card); ring

/-- Window paths have fixed pins, and are good on every required short piece. -/
structure Window [Fintype V] (G : SimpleGraph V) (f : ℕ → ℕ) (k : ℕ) where
  role : V → Fin (k+3)
  x : V
  y : V
  paths : Finset (PathN G (k+2))
  labels : ∀ p ∈ paths, Labelled role p
  ends : ∀ p ∈ paths, p.Ends x y
  clean : ∀ p ∈ paths, Clean f k p

lemma select_window [Fintype V] [Nonempty V] (G : SimpleGraph V) (f : ℕ → ℕ) (k : ℕ) :
    ∃ w : Window G f k, (clean G f k).card ≤ roleCost (k+2) * Fintype.card V^2 * w.paths.card := by
  classical
  obtain ⟨c,hc⟩ := select_labels (clean G f k)
  let A := (clean G f k).filter (Labelled c)
  let U := (univ : Finset (V × V))
  let F (u : V × V) := A.filter fun p => (p.start,p.finish) = u
  obtain ⟨u,_,hm⟩ := U.exists_max_image (fun u => (F u).card) univ_nonempty
  have bound := card_le_mul_card_image_of_maps_to (f := fun p : PathN G (k+2) => (p.start,p.finish))
    (s := A) (t := U) (fun _ _ => mem_univ _) (F u).card hm
  let w : Window G f k := {
    role := c, x := u.1, y := u.2, paths := F u
    labels := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2
    ends := fun p hp => ⟨congrArg Prod.fst (mem_filter.mp hp).2,congrArg Prod.snd (mem_filter.mp hp).2⟩
    clean := fun p hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2 }
  refine ⟨w,hc.trans ((Nat.mul_le_mul_left _ bound).trans ?_)⟩
  simp only [w,U,card_univ,Fintype.card_prod,sq]; apply le_of_eq; ac_rfl

end E571.Light
