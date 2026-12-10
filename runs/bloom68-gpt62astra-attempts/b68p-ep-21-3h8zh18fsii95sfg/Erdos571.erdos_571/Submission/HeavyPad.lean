import Submission.HeavyWord
/-! Clean even padding inside the rich subfamily. -/
namespace TurEx.Hvy
open Finset SimpleGraph
open scoped Classical
variable {W : Type} [Fintype W] {n B : ℕ} {G : SimpleGraph W}

abbrev supported (S : Finset (Word W n)) (x y : W) := ∃ p ∈ S, ends p = (x,y)

/-- Deleting a prescribed vertex set costs only a bounded number of witnesses
in a single class of ends. -/
theorem reserve {A S : Finset (Word W n)} (hs : S ⊆ A)
    (hb : ∀ s, 0 < s → s < n → BoundedSeg A s B) {x y : W}
    (Z : Finset W) (hx : x ∉ Z) (hy : y ∉ Z) :
    (fib S ends (x,y)).card ≤ ((fib S ends (x,y)).filter (fun p ↦ clean p Z)).card +
      Z.card*((n+1)*(B*B)) := by
  classical
  have hu : fib S ends (x,y) ⊆ A := fun _ hp ↦ hs (mem_fib.mp hp).1
  have h := dirty_count hu hb (fun _ hp ↦ (mem_fib.mp hp).2) Z hx hy
  have := card_filter_add_card_filter_not (s := fib S ends (x,y)) (fun p ↦ clean p Z)
  omega

/-- Padding step: change the last extension of a rich prefix and append the
new and old last edges in reverse and forward direction respectively. -/
theorem pad {A S : Finset (Word W (n+2))} (hs : S ⊆ A) (ok : ∀ p ∈ S, p.ok G)
    (hb : ∀ s, 0 < s → s < n+2 → BoundedSeg A s B) {N : ℕ}
    (he : ∀ p ∈ S, N*((n+3)*(B*B)) < (fib S ends (ends p)).card)
    (hp : ∀ p ∈ S, N+2 < (fib S pre (pre p)).card) (q m : ℕ) (hm : m+2*q ≤ N)
    {x y : W} (hxy : supported S x y) : Protected G (n+2+2*q) m x y := by
  classical
  induction q generalizing m x y with
  | zero =>
    intro Z hZ hx hy
    obtain ⟨p,hp,heq⟩ := hxy
    have h := he p hp; rw [heq] at h
    have hh := reserve hs hb Z hx hy
    change _ ≤ _ + Z.card*((n+3)*(B*B)) at hh
    have hcost := Nat.mul_le_mul_right ((n+3)*(B*B)) (hZ.trans (by omega : m ≤ N))
    obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < ((fib S ends (x,y)).filter (fun p ↦ clean p Z)).card)
    obtain ⟨hw,hwZ⟩ := mem_filter.mp hw
    exact ⟨w,ok _ (mem_fib.mp hw).1,(mem_fib.mp hw).2,hwZ⟩
  | succ q ih =>
    intro Z hZ hx hy
    obtain ⟨p,hpS,heq⟩ := hxy
    have h := he p hpS; rw [heq] at h
    have hh := reserve hs hb Z hx hy
    change _ ≤ _ + Z.card*((n+3)*(B*B)) at hh
    have hcost := Nat.mul_le_mul_right ((n+3)*(B*B)) (hZ.trans (by omega : m ≤ N))
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < ((fib S ends (x,y)).filter (fun p ↦ clean p Z)).card)
    obtain ⟨hu,huZ⟩ := mem_filter.mp hu
    obtain ⟨huS,hends⟩ := mem_fib.mp hu
    have ⟨hux,huy⟩ : beg u = x ∧ tip u = y := Prod.mk.inj hends
    let v := tip (pre u)
    let Z' := insert y (insert v Z)
    have hcard : Z'.card ≤ m+2 := (card_insert_le ..).trans (by have := card_insert_le v Z; omega)
    have xv : x ≠ v := by
      rw [← hux]; intro H
      have H := (ok u huS).1 H
      have := congrArg Fin.val H; simp at this
    have xy : x ≠ y := by
      rw [← hux, ← huy]; intro H
      have H := (ok u huS).1 H
      have := congrArg Fin.val H; simp at this
    have vy : v ≠ y := by
      rw [← huy]; exact (lastStep (ok u huS)).ne
    have hx' : x ∉ Z' := by simp [Z',xy,xv,hx]
    let U := fib S pre (pre u)
    have hfresh : ∃ t ∈ U, tip t ∉ Z' := by
      by_contra! hall
      have hle := card_le_card_of_injOn tip (s := U) (t := Z') hall tip_inj
      have := hp u huS; change N+2 < U.card at this; omega
    obtain ⟨t,ht,htZ⟩ := hfresh
    obtain ⟨htS,hpre⟩ := mem_fib.mp ht
    have htx : beg t = x := (congrFun hpre 0).trans hux
    obtain ⟨s,hsOk,hsEnd,hsZ⟩ := ih (m+2) (by omega) (x := x) (y := tip t)
      ⟨t,htS,Prod.ext htx rfl⟩ Z' hcard hx' htZ
    have ⟨hsx,hst⟩ : beg s = x ∧ tip s = tip t := Prod.mk.inj hsEnd
    have hv : ∀ i, s i ≠ v := fun i h ↦ hsZ i (by simp [Z',h])
    have hy' : ∀ i, s i ≠ y := fun i h ↦ hsZ i (by simp [Z',h])
    have hsv : G.Adj (tip s) v := by simpa only [hst, v, ← hpre] using (lastStep (ok t htS)).symm
    have svOk := push hsOk hsv hv
    have hvy : G.Adj v y := by simpa only [← huy] using lastStep (ok u huS)
    have hvy' : G.Adj (tip (Fin.snoc s v : Word W (_+1))) y := by simpa [tip] using hvy
    have svy : ∀ i, (Fin.snoc s v : Word W (_+1)) i ≠ y := fun i ↦
      Fin.lastCases (by simpa using vy) (fun i ↦ by simpa using hy' i) i
    have hZs : clean s Z := fun i hi ↦ hsZ i (by simp [Z',hi])
    have hZv : v ∉ Z := huZ _
    have sol : ∃ p : Word W (n+2+2*q+2), p.ok G ∧ ends p = (x,y) ∧ clean p Z := by
      refine ⟨_,push svOk hvy' svy,?_,push_clean (push_clean hZs hZv) hy⟩
      rw [push_ends]; simp [beg, Fin.snoc_apply_zero] at hsx ⊢; exact hsx
    exact sol

end TurEx.Hvy
