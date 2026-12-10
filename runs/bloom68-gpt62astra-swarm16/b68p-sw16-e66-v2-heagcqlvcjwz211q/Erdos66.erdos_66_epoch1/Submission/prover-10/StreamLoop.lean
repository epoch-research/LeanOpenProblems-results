import Submission.LoopBound
import Submission.StreamCore

/-! # Uniform loop bound in the selected-key stream -/
namespace Erdos66.Stream
open Finset LoopBound Radix

def LoopCoverable (B : ℕ) (S : Finset ℕ) (key : ℕ → ℕ) (M : ℕ) : Prop :=
  ∀ (t : Fin B) (c : Fin 2), ∃ V : Finset ℕ, V.card ≤ M ∧
    ∀ a ∈ S, ∀ b ∈ S, key a = key b → a+b+c.val ≡ t.val [MOD B] → a ∈ V

lemma loopCoverable_slot {K p H R : ℕ} [NeZero p] (f : Fin K → Fin p → Fin p)
    (hrep : ∀ t X Y, sliceRep f t t X Y ≤ (R:ℝ)) {S : Finset ℕ} {key : ℕ → ℕ}
    (hkey : ∀ a ∈ S, ∀ b ∈ S, key a = key b → ∃ (t : Fin K) (g : Fin H) (x z : Fin p),
      a = pack t x g (f t x) ∧ b = pack t z g (f t z)) :
    LoopCoverable (K*(p*(H*p))) S key (8*R) := by
  intro n c
  obtain ⟨V,hV,hy⟩ := slot_loop_cover f hrep n (show c.val≤1 by omega)
  refine ⟨V,hV,fun a ha b hb he hc => ?_⟩
  obtain ⟨t,g,x,z,rfl,rfl⟩ := hkey a ha b hb he
  exact hy _ _ _ _ hc

variable (C : Configuration)

noncomputable def loopPairs (i j n : ℕ) : Finset (ℕ × ℕ) :=
  (C.rawPairs i j n).filter fun z => C.key i z.1 = C.key j z.2

lemma loopPairs_cross {i j n : ℕ} (h : i ≠ j) : loopPairs C i j n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact h (congrArg Key.stage (mem_filter.mp hz).2)

lemma midpoint_mem_cell_of_loopPairs_nonempty {i n : ℕ} (h : (loopPairs C i i n).Nonempty) :
    n/2 ∈ C.cell i := by
  obtain ⟨⟨a,b⟩,hab⟩ := h
  obtain ⟨hsum,ha,hb⟩ := Configuration.mem_rawPairs.mp (mem_filter.mp hab).1
  have hal := mem_Ico.mp ha.1
  have hbl := mem_Ico.mp hb.1
  apply mem_Ico.mpr
  dsimp at *
  omega

theorem loops_card {i n M : ℕ} (hpos : ∀ j, 0<C.B j) (hlo : C.lo i ≤ C.hi i)
    (hcover : ∀ k ∈ Ico (C.lo i) (C.hi i), LoopCoverable (C.B k) (C.S k) (C.color k) M) :
    (loopPairs C i i n).card ≤ 2*(2*M)^(C.hi i-C.lo i) := by
  classical
  let S := (loopPairs C i i n).image Prod.fst
  have hs (a : ℕ) (ha : a ∈ S) : (a,n-a) ∈ loopPairs C i i n := by
    obtain ⟨⟨x,y⟩,hy,hh⟩ := mem_image.mp ha
    obtain ⟨hsum,_,_⟩ := Configuration.mem_rawPairs.mp (mem_filter.mp hy).1
    dsimp only at hh hsum
    subst a
    rwa [show n-x=y by omega]
  have eqcard : S.card = (loopPairs C i i n).card := Finset.card_image_iff.mpr <| by
    rintro ⟨x,y⟩ hz ⟨a,b⟩ hz' hxx
    have h := (Configuration.mem_rawPairs.mp (mem_filter.mp hz).1).1
    have h' := (Configuration.mem_rawPairs.mp (mem_filter.mp hz').1).1
    simp only at h h' hxx
    congr 1 <;> omega
  rw [← eqcard]
  apply epoch_loop_bound (B := C.B) (Q := place C.B) (by intro j; exact prod_pos (by intro l _; exact hpos l))
    (by simp [place, Finset.prod_range_succ]) (C.lo i) (C.hi i-C.lo i) M n S
  · intro a ha
    have hh := (Configuration.mem_rawPairs.mp (mem_filter.mp (hs a ha)).1).1
    dsimp only at hh
    omega
  · intro a ha
    exact congrArg Key.low (mem_filter.mp (hs a ha)).2
  · intro a ha
    rw [Nat.add_sub_of_le hlo]
    exact congrArg Key.high (mem_filter.mp (hs a ha)).2
  · intro k c
    let j := C.lo i + k.val
    have hj : j ∈ Ico (C.lo i) (C.hi i) := by
      apply mem_Ico.mpr
      dsimp only [j]
      have hh := k.isLt
      omega
    obtain ⟨V,hV,hy⟩ := hcover j hj ⟨atDigit C.B n j,Nat.mod_lt _ (hpos j)⟩ c
    refine ⟨V,hV,?_⟩
    intro a ha
    dsimp only
    intro hcon
    have hh := mem_filter.mp (hs a ha)
    have ⟨_,ha,hb⟩ := Configuration.mem_rawPairs.mp hh.1
    apply hy _ (ha.2 j hj) _ (hb.2 j hj) _ hcon
    have hkey := congrArg Key.hues hh.2
    simpa [Configuration.key] using congrArg (fun l : List ℕ => l[k.val]?) hkey

end Erdos66.Stream
