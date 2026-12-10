import Submission.UpperInterface

namespace Erdos571.Lift.CloudCounting
open Finset SimpleGraph

/-- Realize a nonempty compatible family of layered two-apex paths as a cloud,
using the endpoint pairs as edge labels. -/
theorem certify_cloud {V : Type} (G : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (u v : V) (c : V → Fin ((k+2)+1)) (T : Finset (Row V (k+2))) (hT : T.Nonempty)
    (hp : ∀ p ∈ T, Row.isPath G p ∧ p.first = u ∧ p.last = v ∧ ∀ i, c (p i) = i)
    (hc : ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
      (((p.sub 1 k (by omega)).first, (p.sub 1 k (by omega)).last) ≠
        ((q.sub 1 k (by omega)).first, (q.sub 1 k (by omega)).last) ∧
        Disjoint (p.sub 1 k (by omega)).inner (q.sub 1 k (by omega)).inner)) :
    ∃ z : Cloud G k, z.edges.card = T.card := by
  classical
  let mid (p : Row V (k+2)) := p.sub 1 k (by omega)
  let left (p : Row V (k+2)) := (mid p).first
  let right (p : Row V (k+2)) := (mid p).last
  let pair (p : Row V (k+2)) := (left p, right p)
  let X := T.image left
  let Y := T.image right
  let E := T.image pair
  let level (w : V) := (c w).val
  have hpos {p : Row V (k+2)} (h : p ∈ T) (i : Fin ((k+2)+1)) : level (p i) = i.val :=
    congrArg Fin.val ((hp p h).2.2.2 i)
  have hlevl {p : Row V (k+2)} (h : p ∈ T) : level (left p) = 1 := hpos h ⟨1,by omega⟩
  have hlevr {p : Row V (k+2)} (h : p ∈ T) : level (right p) = 1+k := hpos h ⟨1+k,by omega⟩
  have hlevX {w : V} (hw : w ∈ X) : level w = 1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact hlevl hp
  have hlevY {w : V} (hw : w ∈ Y) : level w = 1+k := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact hlevr hp
  have hlevI {p : Row V (k+2)} (h : p ∈ T) {w : V} (hw : w ∈ (mid p).inner) :
      1 < level w ∧ level w < 1+k := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    have hi' := (mem_filter.mp hi).2
    have hij : level (mid p i) = 1+i.val := hpos h ⟨1+i.val,by omega⟩
    omega
  obtain ⟨p₀,hp₀⟩ := hT
  have hu : level u = 0 := (congrArg level (hp _ hp₀).2.1).symm.trans (hpos hp₀ 0)
  have hv : level v = k+2 := (congrArg level (hp _ hp₀).2.2.1).symm.trans (hpos hp₀ (Fin.last _))
  have huv : u ≠ v := fun he => by rw [he] at hu; omega
  let a : Bool ↪ V := ⟨fun b => if b then v else u, by
    intro b b' h; cases b <;> cases b' <;> simp_all⟩
  have halev (b : Bool) : level (a b) = 0 ∨ level (a b) = k+2 := by
    cases b
    · exact Or.inl hu
    · exact Or.inr hv
  have hLAdj (p : Row V (k+2)) (h : p ∈ T) : G.Adj u (left p) := by
    rw [← (hp _ h).2.1]
    exact (hp _ h).1.1 ⟨0,by omega⟩
  have hRAdj (p : Row V (k+2)) (h : p ∈ T) : G.Adj v (right p) := by
    rw [← (hp _ h).2.2.1]
    have hh := ((hp _ h).1.1 ⟨k+1,by omega⟩).symm
    simpa [right,mid,Row.sub,Row.last,Fin.last, Nat.one_add] using hh
  have inj : Set.InjOn pair ↑T := fun _ hp _ hq he => by
    by_contra! hne; exact (hc _ hp _ hq hne).1 he
  have sel (e : ↥E) : ∃ p : ↥T, pair p.val = e.val := by
    obtain ⟨p,hp,h⟩ := mem_image.mp e.property
    exact ⟨⟨p,hp⟩,h⟩
  choose s hs using sel
  have leq (e : ↥E) : (mid (s e)).first = e.val.1 := congrArg Prod.fst (hs e)
  have req (e : ↥E) : (mid (s e)).last = e.val.2 := congrArg Prod.snd (hs e)
  have hw (e : ↥E) : Row.isPath G (mid (s e)) := by
    have h := (hp _ (s e).property).1
    refine ⟨fun i => h.1 ⟨1+i.val,by omega⟩,?_⟩
    intro i i' he
    have hh := congrArg Fin.val (h.2 he)
    apply Fin.ext
    change 1+i.val = 1+i'.val at hh; omega
  let z : Cloud G k :=
    { a := a, X := X, Y := Y, edges := E, p := fun e => mid (s e)
      xy := disjoint_left.mpr (fun _ hx hy => by have := hlevX hx; have := hlevY hy; omega)
      ax := fun d hh => by have := halev d; have := hlevX hh; omega
      ay := fun d hh => by have := halev d; have := hlevY hh; omega
      sx := fun x hx => by obtain ⟨p,hp,rfl⟩ := mem_image.mp hx; exact hLAdj _ hp
      sy := fun y hy => by obtain ⟨p,hp,rfl⟩ := mem_image.mp hy; exact hRAdj _ hp
      ends := fun e he => by
        obtain ⟨p,hp,rfl⟩ := mem_image.mp he
        exact ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
      walk := hw, left := leq, right := req
      ia := fun e d h => by have := hlevI (s e).property h; have := halev d; omega
      ix := fun e => disjoint_left.mpr (fun w h i => by have := hlevI (s e).property i; have := hlevX h; omega)
      iy := fun e => disjoint_left.mpr (fun w h i => by have := hlevI (s e).property i; have := hlevY h; omega)
      ii := fun e f h => (hc _ (s e).property _ (s f).property (fun hh => h (Subtype.ext
        ((hs e).symm.trans ((congrArg pair hh).trans (hs f)))))).2 }
  exact ⟨z,card_image_of_injOn inj⟩

end Erdos571.Lift.CloudCounting
