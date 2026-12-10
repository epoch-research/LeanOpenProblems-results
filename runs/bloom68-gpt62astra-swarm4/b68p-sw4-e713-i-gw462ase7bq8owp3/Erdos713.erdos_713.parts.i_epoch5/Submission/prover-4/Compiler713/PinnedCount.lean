import Submission.Compiler713.PinPacking

/-! # Ordered bad three-paths: finite codegree-tail bound

For a bad endpoint pair, first count paths with *both* diagonals of bounded
codegree by charging one of their interiors to a transversal. For either
remaining (large) diagonal, fixing it costs its codegree times the maximum
degree. All tail sums are over ordered, distinct labels.
-/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Pinned

@[ext] structure Quad (V : Type*) where
  w : V
  r : V
  h : V
  s : V
  deriving DecidableEq, Fintype

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Ordered simple paths whose ordered endpoints do not support `k` pins. -/
noncomputable def badPaths (k : ℕ) : Finset (Quad V) :=
  univ.filter fun q => ThreePath G q.w q.r q.h q.s ∧ ¬HasPins G k q.w q.s

/-- The actual number of bad `w-r-h-s` paths (not a count of endpoint pairs). -/
noncomputable def Pbad (k : ℕ) : ℕ := (badPaths G k).card

@[simp] theorem mem_badPaths {k : ℕ} {q : Quad V} : q ∈ badPaths G k ↔
    ThreePath G q.w q.r q.h q.s ∧ ¬HasPins G k q.w q.s := by simp [badPaths]

variable [DecidableRel G.Adj]

noncomputable def common (x y : V) : Finset V := G.neighborFinset x ∩ G.neighborFinset y
noncomputable def co (z : V × V) : ℕ := (common G z.1 z.2).card

@[simp] theorem mem_common {x y z : V} : z ∈ common G x y ↔ G.Adj x z ∧ G.Adj y z := by
  simp [common]

/-- Strict codegree tail on ordered *distinct* labels. -/
noncomputable def highPairs (R : ℕ) : Finset (V × V) :=
  univ.filter fun z => z.1 ≠ z.2 ∧ R < co G z

noncomputable def tail (R : ℕ) : ℕ := ∑ z ∈ highPairs G R, co G z

@[simp] theorem mem_highPairs {x y : V} {R : ℕ} : (x,y) ∈ highPairs G R ↔
    x ≠ y ∧ R < co G (x,y) := by simp [highPairs]

/-- Finite variable-capacity counting by fibers: over the first charge `f`
the second charge `g` is injective and takes values in `C`. Bounds on `C`
need only hold at charges actually made. -/
theorem count_by {α β γ : Type*} {A : Finset α} {B : Finset β}
    (f : α → β) (g : α → γ) (C : β → Finset γ) (cap : β → ℕ)
    (keys : ∀ a ∈ A, f a ∈ B) (vals : ∀ a ∈ A, g a ∈ C (f a))
    (inj : ∀ a ∈ A, ∀ a' ∈ A, f a = f a' → g a = g a' → a = a')
    (bd : ∀ a ∈ A, (C (f a)).card ≤ cap (f a)) : A.card ≤ ∑ b ∈ B, cap b := by
  classical
  rw [card_eq_sum_card_fiberwise keys]
  apply sum_le_sum
  intro b hb
  let T := A.filter (fun a => f a = b)
  change T.card ≤ cap b
  rcases T.eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  have hT (x) (hx : x ∈ T) := mem_filter.mp hx
  calc
    T.card ≤ (C b).card := by
      apply card_le_card_of_injOn g
      · intro x hx
        rw [← (hT x hx).2]
        exact vals x (hT x hx).1
      · intro x hx y hy h
        exact inj x (hT x hx).1 y (hT y hy).1 ((hT x hx).2.trans (hT y hy).2.symm) h
    _ ≤ cap b := (hT a ha).2 ▸ bd a (hT a ha).1

private lemma low_at {w s : V} {k R : ℕ} {A : Finset (Quad V)}
    (ends : ∀ q ∈ A, (q.w,q.s) = (w,s))
    (paths : ∀ q ∈ A, ThreePath G q.w q.r q.h q.s)
    (bad : ∀ q ∈ A, ¬HasPins G k q.w q.s)
    (lo : ∀ q ∈ A, co G (q.w,q.h) ≤ R ∧ co G (q.r,q.s) ≤ R) : A.card ≤ 4*k*R := by
  classical
  have ew q (hq : q ∈ A) : q.w = w := congrArg Prod.fst (ends q hq)
  have es q (hq : q ∈ A) : q.s = s := congrArg Prod.snd (ends q hq)
  obtain hA|⟨q₀,h₀⟩ := A.eq_empty_or_nonempty
  · simp [hA]
  have hb : ¬HasPins G k w s := by simpa only [ew q₀ h₀, es q₀ h₀] using bad q₀ h₀
  obtain ⟨Z,hZ,hit⟩ := cover_of_not_hasPins hb
  let J := A.filter fun q => q.r ∈ Z
  let H := A.filter fun q => q.h ∈ Z
  have jA {q} (hj : q ∈ J) : q ∈ A := (mem_filter.mp hj).1
  have hA' {q} (hh : q ∈ H) : q ∈ A := (mem_filter.mp hh).1
  have cov : A ⊆ J ∪ H := by
    intro q hq
    have path : ThreePath G w q.r q.h s := by simpa only [ew q hq, es q hq] using paths q hq
    rcases hit q.r q.h path with hj|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,hj⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,hh⟩)
  have smallJ : J.card ≤ ∑ _z ∈ Z, R := by
    apply count_by Quad.r Quad.h (fun r => common G r s) (fun _ => R)
    · exact fun _ h => (mem_filter.mp h).2
    · intro q hj
      have t := paths q (jA hj)
      exact (mem_common G).mpr ⟨t.rh,es _ (jA hj) ▸ t.hs.symm⟩
    · intro a ha b hb hr hh
      exact Quad.ext ((ew _ (jA ha)).trans (ew _ (jA hb)).symm) hr hh
        ((es _ (jA ha)).trans (es _ (jA hb)).symm)
    · intro q hj
      exact es _ (jA hj) ▸ (lo q (jA hj)).2
  have smallH : H.card ≤ ∑ _z ∈ Z, R := by
    apply count_by Quad.h Quad.r (fun h => common G w h) (fun _ => R)
    · exact fun _ h => (mem_filter.mp h).2
    · intro q hh
      have t := paths q (hA' hh)
      exact (mem_common G).mpr ⟨ew _ (hA' hh) ▸ t.wr,t.rh.symm⟩
    · intro a ha b hb hh hr
      exact Quad.ext ((ew _ (hA' ha)).trans (ew _ (hA' hb)).symm) hr hh
        ((es _ (hA' ha)).trans (es _ (hA' hb)).symm)
    · intro q hh
      exact ew _ (hA' hh) ▸ (lo q (hA' hh)).1
  calc
    A.card ≤ J.card + H.card := (card_le_card cov).trans (card_union_le ..)
    _ ≤ (∑ _z ∈ Z, R) + (∑ _z ∈ Z, R) := Nat.add_le_add smallJ smallH
    _ ≤ (2*k)*R + (2*k)*R := by
      simpa using Nat.add_le_add (Nat.mul_le_mul_right R hZ) (Nat.mul_le_mul_right R hZ)
    _ = _ := by ring

private lemma high_cost {A : Finset (Quad V)} {R Δ : ℕ}
    (deg : ∀ v, G.degree v ≤ Δ) (f g : Quad V → V × V) (last : V × V → V)
    (large : ∀ q ∈ A, f q ∈ highPairs G R)
    (edge : ∀ q ∈ A, (g q).1 ∈ common G (f q).1 (f q).2 ∧ G.Adj (last (f q)) (g q).2)
    (key : Function.Injective (fun q => (f q,g q))) : A.card ≤ Δ * tail G R := by
  classical
  rw [tail, mul_sum]
  apply count_by f g (fun z => common G z.1 z.2 ×ˢ G.neighborFinset (last z)) _ large
  · intro q hq
    exact mem_product.mpr ⟨(edge q hq).1,(G.mem_neighborFinset _ _).mpr (edge q hq).2⟩
  · exact fun a _ b _ hf hg => key (Prod.ext hf hg)
  · intro a ha
    simp only [card_product,card_neighborFinset_eq_degree]
    simpa [co,mul_comm] using Nat.mul_le_mul_left (co G (f a)) (deg (last (f a)))

/-- Pinned bad-path double count. On the two diagonal tails the coefficient
is the *maximum degree*, not an additional factor of the order of the host. -/
theorem Pbad_le (k R Δ : ℕ) (deg : ∀ v, G.degree v ≤ Δ) :
    Pbad G k ≤ 4*k*R*(Fintype.card V)^2 + 2*Δ*tail G R := by
  classical
  let A := badPaths G k
  let L := A.filter fun q => co G (q.w,q.h) ≤ R ∧ co G (q.r,q.s) ≤ R
  let U := A.filter fun q => R < co G (q.w,q.h)
  let T := A.filter fun q => R < co G (q.r,q.s)
  have cov : A ⊆ L ∪ U ∪ T := by
    intro q hq
    simp only [mem_union, L, U, T, mem_filter, hq, true_and]
    omega
  have hL : L.card ≤ 4*k*R*(Fintype.card V)^2 := by
    have pp := card_le_mul_card_image_of_maps_to (s:=L) (t:=univ) (f:=fun q => (q.w,q.s))
      (fun _ _ => mem_univ _) (4*k*R) (fun z _ => by
        apply low_at G
        · exact fun _ h => (mem_filter.mp h).2
        · intro q hq
          exact ((mem_badPaths G).mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        · intro q hq
          exact ((mem_badPaths G).mp (mem_filter.mp (mem_filter.mp hq).1).1).2
        · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
    simpa [pow_two] using pp
  have hU : U.card ≤ Δ*tail G R := by
    apply high_cost G deg (fun q => (q.w,q.h)) (fun q => (q.r,q.s)) Prod.snd
    · intro q hq
      obtain ⟨ht,hh⟩ := mem_filter.mp hq
      exact (mem_highPairs G).mpr ⟨((mem_badPaths G).mp ht).1.wh,hh⟩
    · intro q hq
      have path := ((mem_badPaths G).mp (mem_filter.mp hq).1).1
      exact ⟨(mem_common G).mpr ⟨path.wr,path.rh.symm⟩,path.hs⟩
    · rintro ⟨w,r,h,s⟩ ⟨w',r',h',s'⟩ hh
      simpa [and_assoc,and_comm,and_left_comm] using hh
  have hT : T.card ≤ Δ*tail G R := by
    apply high_cost G deg (fun q => (q.r,q.s)) (fun q => (q.h,q.w)) Prod.fst
    · intro q hq
      obtain ⟨ht,hh⟩ := mem_filter.mp hq
      exact (mem_highPairs G).mpr ⟨((mem_badPaths G).mp ht).1.rs,hh⟩
    · intro q hq
      have path := ((mem_badPaths G).mp (mem_filter.mp hq).1).1
      exact ⟨(mem_common G).mpr ⟨path.rh,path.hs.symm⟩,path.wr.symm⟩
    · rintro ⟨w,r,h,s⟩ ⟨w',r',h',s'⟩ hh
      simpa [and_assoc,and_comm,and_left_comm] using hh
  have hcard := (card_le_card cov).trans (card_union_le (L ∪ U) T)
  have hLU := card_union_le L U
  change A.card ≤ _
  rw [two_mul, add_mul]
  omega

end Compiler713.Pinned
