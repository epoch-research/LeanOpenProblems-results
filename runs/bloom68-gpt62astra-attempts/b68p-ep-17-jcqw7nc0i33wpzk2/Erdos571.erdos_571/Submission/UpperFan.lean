import Submission.UpperLight

namespace E571.UpperProof
open Finset
variable {W : Type*} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj] {D r j : ℕ}

/-- A fresh tail, including a fresh terminal vertex when its length is positive. -/
def Tail (G : SimpleGraph W) (r : ℕ) (b : W) (Z : Finset W) (N : ℕ) :=
  ∀ T : Finset W, T.card ≤ N → ∃ p : Tuple W r, Valid G p ∧ first p = b ∧ last p ∈ Z ∧ ∀ i : Fin r, p i.succ ∉ T

theorem fan_at (hd : ∀ v, G.degree v ≤ D) (S : Finset (Tuple W r)) (y : W) (Z A : Finset W) (t N : ℕ)
    (hs : ∀ p ∈ S, Valid G p ∧ G.Adj y (first p) ∧ first p ∉ A ∧ last p ∈ Z)
    (hc : (t+r*N)*D^r < S.card) : ∃ B : Finset W, t ≤ B.card ∧ ∀ b ∈ B, G.Adj y b ∧ b ∉ A ∧ Tail G r b Z N := by
  classical
  let good (b : W) := G.Adj y b ∧ b ∉ A ∧ Tail G r b Z N
  let B := univ.filter good
  refine ⟨B,?_,fun _ hb => (mem_filter.mp hb).2⟩
  by_contra! ht
  let P := S.filter (fun p => good (first p))
  let Q := S.filter (fun p => ¬good (first p))
  have hP : P.card ≤ B.card * D^r := count_fibers (f := first) (fun p hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩)
    (fun b _ => start_count hd _ (fun p hp => (hs _ (mem_filter.mp (mem_filter.mp hp).1).1).1.2) b (fun _ hp => (mem_filter.mp hp).2))
  have hQ : Q.card ≤ (G.neighborFinset y).card * ((r*N)*D^(r-1)) := by
    apply count_fibers (f := first) (fun p hp => (G.mem_neighborFinset _ _).mpr (hs _ (mem_filter.mp hp).1).2.1)
    intro b hb
    let Qb := Q.filter (fun p => first p = b)
    by_cases hne : Qb.Nonempty
    · obtain ⟨p₀,hp₀⟩ := hne
      obtain ⟨hh,hb'⟩ := mem_filter.mp hp₀
      obtain ⟨hm,hnot⟩ := mem_filter.mp hh
      have hn : ¬ Tail G r b Z N := fun h => hnot ⟨(hs _ hm).2.1,(hs _ hm).2.2.1,hb' ▸ h⟩
      unfold Tail at hn; push_neg at hn
      obtain ⟨T,hT,hfail⟩ := hn
      have hS {p} (h : p ∈ Qb) := (mem_filter.mp (mem_filter.mp h).1).1
      have hhit := hit_count hd Qb (fun p hp => (hs _ (hS hp)).1.2) b (fun _ hp => (mem_filter.mp hp).2) T
        (fun p hp => hfail _ (hs _ (hS hp)).1 (mem_filter.mp hp).2 (hs _ (hS hp)).2.2.2)
      exact hhit.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hT))
    · change Qb.card ≤ _; simp [not_nonempty_iff_eq_empty.mp hne]
  have hq := hQ.trans (Nat.mul_le_mul_right _ (hd y))
  have hsum : P.card + Q.card = S.card := card_filter_add_card_filter_not ..
  have he : D * (r*N * D^(r-1)) = r*N*D^r := by cases r with
    | zero => simp
    | succ r => simp [pow_succ]; ring
  rw [he] at hq
  exact hc.not_ge (hsum ▸ (Nat.add_le_add (hP.trans (Nat.mul_le_mul_right _ ht.le)) hq) |>.trans_eq (by rw [Nat.add_mul]))

/-- Extract a common prefix from a family of paths with given starting vertex. -/
theorem fixed_prefix (hd : ∀ v, G.degree v ≤ D) (S : Finset (Tuple W j)) (hs : ∀ p ∈ S, Steps G p)
    (x : W) (hx : ∀ p ∈ S, first p = x) (hpos : S.Nonempty) (a u : ℕ) (h : a+u=j) :
    ∃ (y : W) (R : Finset (Tuple W u)), S.card ≤ D^a * R.card ∧ (∀ q ∈ R, first q = y ∧ ∃ p ∈ S, q = slice p a u h.le) := by
  classical
  let f (p : Tuple W j) := slice p 0 a (by omega)
  let A := img S f
  have hA : A.Nonempty := by obtain ⟨p,hp⟩ := hpos; exact ⟨f p,mem_img.mpr ⟨p,hp,rfl⟩⟩
  obtain ⟨z,hz,hc⟩ := exists_large_fiber (s := S) (f := f) hA (fun p hp => mem_img.mpr ⟨p,hp,rfl⟩)
  let B := S.filter (fun p => f p = z)
  let g (p : Tuple W j) := slice p a u h.le
  have hg : Set.InjOn g (B : Set _) := by
    intro p hp q hq eq
    have hu : u=j-a := by omega
    subst u
    exact eq_of_halves a (by omega) ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have hca : A.card ≤ D^a := start_count hd A
    (by rintro _ hp; obtain ⟨p,hp1,rfl⟩ := mem_img.mp hp; exact (hs _ hp1).slice _ _ _) x
    (by rintro _ hp; obtain ⟨p,hp1,rfl⟩ := mem_img.mp hp; exact hx _ hp1)
  refine ⟨last z,img B g,hc.trans (Nat.mul_le_mul hca (count_maps (f := g) (fun _ hp => mem_img.mpr ⟨_,hp,rfl⟩) hg)),?_⟩
  rintro _ hp; obtain ⟨p,hp1,rfl⟩ := mem_img.mp hp; obtain ⟨hm,he⟩ := mem_filter.mp hp1
  refine ⟨?_,p,hm,rfl⟩; rw [←he]; apply congrArg p; apply Fin.ext; simp [first,last,g,f,slice]

theorem fan (hd : ∀ v, G.degree v ≤ D) (S : Finset (Tuple W j)) (x : W) (Z A : Finset W) (t N : ℕ)
    (hs : ∀ p ∈ S, Valid G p ∧ first p = x ∧ last p ∈ Z) (hx : x ∉ A) (hr : r < j)
    (hc : (j*A.card + (t+r*N)) * D^(j-1) < S.card) :
    ∃ y ∉ A, ∃ B : Finset W, t ≤ B.card ∧ ∀ b ∈ B, G.Adj y b ∧ b ∉ A ∧ Tail G r b Z N := by
  classical
  let survives (p : Tuple W j) := ∀ i, p i ∉ A
  let P := S.filter survives
  let Q := S.filter (fun p => ¬survives p)
  have hQ : Q.card ≤ j*A.card * D^(j-1) := by
    apply hit_count hd Q (fun _ hp => (hs _ (mem_filter.mp hp).1).1.2) x (fun _ hp => (hs _ (mem_filter.mp hp).1).2.1)
    intro p hp; obtain ⟨hm,hn⟩ := mem_filter.mp hp
    by_contra! hnone; apply hn; intro i; refine Fin.cases ?_ (fun j => hnone j) i
    simpa only [show p 0 = x from (hs _ hm).2.1] using hx
  have hP : (t+r*N)*D^(j-1) < P.card := by
    have : P.card + Q.card = S.card := card_filter_add_card_filter_not ..
    rw [Nat.add_mul] at hc; omega
  let a := j-(r+1)
  have ha : a+(r+1)=j := by dsimp [a];omega
  obtain ⟨y,R,hR,hmem⟩ := fixed_prefix hd P (fun _ hp => (hs _ (mem_filter.mp hp).1).1.2) x
    (fun _ hp => (hs _ (mem_filter.mp hp).1).2.1) (card_pos.mp (by omega)) a (r+1) ha
  have hbig : (t+r*N)*D^r < R.card := by
    apply Nat.lt_of_mul_lt_mul_right (a := D^a)
    calc (t+r*N)*D^r*D^a = (t+r*N)*D^(j-1) := by rw [Nat.mul_assoc,←pow_add]; congr 2; omega
         _ < _ := hP.trans_le hR
         _ = _ := Nat.mul_comm ..
  have hprop (q) (hq : q ∈ R) : Valid G q ∧ first q=y ∧ (∀ i, q i ∉ A) ∧ last q∈Z := by
    obtain ⟨hy,p,hp,rfl⟩ := hmem _ hq
    obtain ⟨hm,ha'⟩ := mem_filter.mp hp
    refine ⟨(hs _ hm).1.slice _ _ _,hy,fun i => ha' _,?_⟩
    convert (hs _ hm).2.2 using 1; apply congrArg p; apply Fin.ext; simpa [slice,last] using ha
  obtain ⟨q₀,hq₀⟩ := card_pos.mp (show 0<R.card by omega)
  have hya : y∉A := (hprop _ hq₀).2.1 ▸ (hprop _ hq₀).2.2.1 0
  let g (q : Tuple W (r+1)) := slice q 1 r (by omega)
  have hg : Set.InjOn g (R : Set _) := by
    intro p hp q hq eq; funext i; refine Fin.cases ((hprop _ hp).2.1.trans (hprop _ hq).2.1.symm) (fun i => ?_) i
    convert congrFun eq i using 1 <;> apply congrArg _ <;> apply Fin.ext <;> simp [g,slice] <;> omega
  refine ⟨y,hya,fan_at hd (img R g) y Z A t N ?_ (hbig.trans_le (count_maps (f := g) (fun _ hp => mem_img.mpr ⟨_,hp,rfl⟩) hg))⟩
  rintro _ hp; obtain ⟨q,hq,rfl⟩ := mem_img.mp hp
  obtain ⟨hv,he,hn,hz⟩ := hprop _ hq
  refine ⟨hv.slice _ _ _,he ▸ hv.2 0,hn _,?_⟩
  convert hz using 1; apply congrArg q; apply Fin.ext; simp [g,slice,last]; omega
end E571.UpperProof
