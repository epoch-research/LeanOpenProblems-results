import FormalConjecturesUtil

/-!
# Counting collisions in families of clean vertex paths

Fix the two outer anchors of paths of length `k + 2`. If their subsegments of lengths
from 1 to `k` have bounded projection fibers, each endpoint pair of the inner length-`k`
path occurs only boundedly many times. For each internal vertex of the inner path we split
at its position; both halves have length at most `k`, so this multiplicity is bounded too.
-/

namespace Erdos571.Clean6

open Finset
open scoped Classical

variable {V : Type*}

abbrev Tup (V : Type*) (s : ℕ) := Fin (s + 1) → V

/-- Length-`t` segment starting at position `a`. -/
def seg {s : ℕ} (p : Tup V s) (a t : ℕ) (h : a + t ≤ s) : Tup V t :=
  fun i => p ⟨a + i.val, by omega⟩

noncomputable def fibers {s : ℕ} (S : Finset (Tup V s)) (x y : V) : Finset (Tup V s) :=
  S.filter fun p => p 0 = x ∧ p (Fin.last s) = y

@[simp] theorem mem_fibers {s : ℕ} {S : Finset (Tup V s)} {x y : V} {p} :
    p ∈ fibers S x y ↔ p ∈ S ∧ p 0 = x ∧ p (Fin.last s) = y := by simp [fibers]

/-- Uniform cap on endpoint fibers of the projection to every short contiguous slot. -/
def Capped {s : ℕ} (S : Finset (Tup V s)) (k C : ℕ) : Prop :=
  ∀ a t (h : a + t ≤ s), 1 ≤ t → t ≤ k → ∀ x y : V,
    (fibers (S.image (fun p => seg p a t h)) x y).card ≤ C

/-- Choose a pair of anchors with at least the average fiber size. -/
theorem exists_anchor [Fintype V] [Nonempty V] {s : ℕ} (S : Finset (Tup V s)) :
    ∃ x y : V, S.card ≤ Fintype.card V ^ 2 * (fibers S x y).card := by
  classical
  let e (p : Tup V s) : V × V := (p 0, p (Fin.last s))
  let w (xy : V × V) := (S.filter fun p => e p = xy).card
  obtain ⟨⟨x,y⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  refine ⟨x,y, ?_⟩
  calc
    S.card = ∑ xy, w xy := Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ Fintype.card (V × V) • w (x, y) :=
      Finset.sum_le_card_nsmul _ _ _ hmax
    _ = _ := by simp [fibers, w, e, sq]

def leftIx (k : ℕ) : Fin ((k+2)+1) := ⟨1,by omega⟩
def rightIx (k : ℕ) : Fin ((k+2)+1) := ⟨1+k,by omega⟩

def Left {k : ℕ} (p : Tup V (k+2)) := p (leftIx k)
def Right {k : ℕ} (p : Tup V (k+2)) := p (rightIx k)

def midIx (k : ℕ) : Finset (Fin ((k+2)+1)) :=
  Finset.univ.filter fun i => 2 ≤ i.val ∧ i.val ≤ k
noncomputable def Mid {k : ℕ} (p : Tup V (k+2)) : Finset V := (midIx k).image p

@[simp] theorem mem_midIx {k} {i : Fin ((k+2)+1)} :
    i ∈ midIx k ↔ 2 ≤ i.val ∧ i.val ≤ k := by simp [midIx]

theorem card_midIx_le (k : ℕ) : (midIx k).card ≤ k+3 := by
  simpa [midIx] using (Finset.card_filter_le (univ : Finset (Fin ((k+2)+1)))
    (fun i => 2 ≤ i.val ∧ i.val ≤ k))

theorem card_Mid_le {k : ℕ} (p : Tup V (k+2)) : (Mid p).card ≤ k+3 :=
  Finset.card_image_le.trans (card_midIx_le _)

theorem Left_ne_Right {k : ℕ} (hk : 1 ≤ k) {p : Tup V (k+2)} (hp : Function.Injective p) :
    Left p ≠ Right p := by
  refine fun h => ?_
  have he := congrArg Fin.val (hp h)
  change 1 = 1 + k at he
  omega

theorem Left_notMem_Mid {k : ℕ} {p : Tup V (k+2)} (hp : Function.Injective p) : Left p ∉ Mid p := by
  rintro hm
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
  have := (mem_midIx.mp hi).1
  have hi' := congrArg Fin.val (hp he)
  change i.val = 1 at hi'
  omega

theorem Right_notMem_Mid {k : ℕ} {p : Tup V (k+2)} (hp : Function.Injective p) : Right p ∉ Mid p := by
  rintro hm
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
  have := (mem_midIx.mp hi).2
  have hi' := congrArg Fin.val (hp he)
  change i.val = 1 + k at hi'
  omega

theorem pair_fiber_le {k C : ℕ} (hk : 1 ≤ k) {S : Finset (Tup V (k + 2))}
    (hS : Capped S k C) (a b u v : V) :
    ((fibers S a b).filter fun p => Left p = u ∧ Right p = v).card ≤ C := by
  classical
  let f (p : Tup V (k+2)) := seg p 1 k (by omega)
  have hmem {p} (h : p ∈ (fibers S a b).filter (fun p => Left p = u ∧ Right p = v)) :
      p ∈ S ∧ p 0 = a ∧ p (Fin.last (k+2)) = b ∧ Left p = u ∧ Right p = v := by
    simp only [Finset.mem_filter, mem_fibers] at h
    exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩
  refine (Finset.card_le_card_of_injOn (t := fibers (S.image f) u v) f ?_ ?_).trans
    (hS 1 k (by omega) hk le_rfl _ _)
  · intro p hp
    obtain ⟨hs,-,-,hl,hr⟩ := hmem hp
    exact mem_fibers.mpr ⟨Finset.mem_image_of_mem _ hs, hl, hr⟩
  · intro p hp q hq he
    obtain ⟨_, ha, hb, -⟩ := hmem hp
    obtain ⟨_, ha', hb', -⟩ := hmem hq
    funext i
    by_cases hi0 : i.val = 0
    · have : i = 0 := Fin.ext hi0
      simpa only [this] using (show p i = q i from this ▸ ha.trans ha'.symm)
    by_cases hiL : i.val = k + 2
    · have : i = Fin.last (k+2) := Fin.ext hiL
      exact this ▸ hb.trans hb'.symm
    let j : Fin (k+1) := ⟨i.val-1,by omega⟩
    have hji : (⟨1 + j.val, by dsimp [j]; omega⟩ : Fin ((k+2)+1)) = i :=
      Fin.ext (by dsimp [j]; omega)
    simpa only [f,seg,hji] using congrFun he j

private theorem split_inj {s l r : ℕ} (hlr : l + r = s) :
    Function.Injective (fun p : Tup V s => (seg p 0 l (by omega), seg p l r hlr.le)) := by
  intro p q he
  funext i
  by_cases hi : i.val ≤ l
  · have hej := congrFun (congrArg Prod.fst he) (⟨i.val,by omega⟩ : Fin (l+1))
    simpa [seg] using hej
  · let j : Fin (r+1) := ⟨i.val-l,by omega⟩
    have hji : (⟨l + j.val, by dsimp [j]; omega⟩ : Fin (s+1)) = i :=
      Fin.ext (by dsimp [j]; omega)
    simpa only [seg, hji] using congrFun (congrArg Prod.snd he) j

theorem one_mid_fiber_le {k C : ℕ} {S : Finset (Tup V (k+2))} (hS : Capped S k C)
    (a b v : V) (i : Fin ((k+2)+1)) (hi : i ∈ midIx k) :
    ((fibers S a b).filter (fun p => p i = v)).card ≤ C * C := by
  classical
  obtain ⟨hi0,hiK⟩ := mem_midIx.mp hi
  let l := i.val
  let r := k+2-i.val
  have h : l+r = k+2 := by dsimp [l,r]; omega
  let f (p : Tup V (k+2)) := seg p 0 l (by omega)
  let g (p : Tup V (k+2)) := seg p l r h.le
  have Hle := Finset.card_le_card_of_injOn
    (t := (fibers (S.image f) a v) ×ˢ (fibers (S.image g) v b))
    (s := ((fibers S a b).filter (fun p => p i = v))) (fun p => (f p,g p))
  apply (Hle ?_ (split_inj h).injOn).trans
  · rw [Finset.card_product]
    exact Nat.mul_le_mul (hS 0 l (by omega) (by omega) hiK _ _)
      (hS l r h.le (by omega) (by omega) _ _)
  · intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₀,ha,hb⟩ := mem_fibers.mp h₁
    have eqi : (⟨0 + (Fin.last l).val, by dsimp [l]; omega⟩ : Fin ((k+2)+1)) = i := by
      ext; simp [l]
    have eq0 : (⟨l + (0 : Fin (r+1)).val, by omega⟩ : Fin ((k+2)+1)) = i := by ext; simp [l]
    have eql : (⟨l + (Fin.last r).val, by simp [h]⟩ : Fin ((k+2)+1)) = Fin.last (k+2) := Fin.ext h
    apply Finset.mem_product.mpr
    exact ⟨mem_fibers.mpr ⟨Finset.mem_image_of_mem _ h₀,ha,by simpa only [f,seg,eqi] using h₂⟩,
      mem_fibers.mpr ⟨Finset.mem_image_of_mem _ h₀,by simpa only [g,seg,eq0] using h₂,
        by simpa only [g,seg,eql] using hb⟩⟩

theorem mid_fiber_le {k C : ℕ} {S : Finset (Tup V (k+2))} (hS : Capped S k C)
    (a b v : V) : ((fibers S a b).filter (fun p => v ∈ Mid p)).card ≤ (k+3) * (C*C) := by
  classical
  let W (i : Fin ((k+2)+1)) := (fibers S a b).filter fun p => p i = v
  refine (card_le_card (t := (midIx k).biUnion W) ?_).trans ?_
  · intro p hp
    obtain ⟨hp, hv⟩ := mem_filter.mp hp
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hp,hi'⟩⟩
  · exact card_biUnion_le.trans <| (sum_le_card_nsmul _ _ _ (fun i hi =>
      one_mid_fiber_le hS a b v i hi)).trans (Nat.mul_le_mul_right _ (card_midIx_le k))

end Erdos571.Clean6
