import Submission.RadixDP
import Submission.GuardedCellBase

/-!
# A free middle limb between the tag and physical lanes

In an integer `x + U*(w + W*y)` the middle digit `w` is free. Once `w`, the
four outer limbs, and the full sum target are fixed, its partner `w'` is unique.
Away from a *single* value of `w` the outgoing middle carry is independent of
the tag-lane carry. Thus `W-1` slices are ordinary global counts, and the last
one has an upper bound of two ordinary counts. No uniformity in *outgoing*
tag carries is required.
-/

noncomputable section
namespace Erdos66.Radix.Merge
open Finset
open GuardedCell (Bit bitQuot bump bump_fixed mate mate_eq mate_unique)

variable {U W V C : ℕ}

/-- Low limb first (the library's `finProdFinEquiv` takes the high limb first). -/
private def joinEquiv (k m : ℕ) : Fin k × Fin m ≃ Fin (k*m) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (mul_comm m k)))

/-- Assemble three limbs in increasing order of significance. The `finCongr`
only changes the type of the bound; the value is literally the positional sum. -/
def pack (hC : U*(W*V) = C) : Fin U × Fin W × Fin V ≃ Fin C :=
  (Equiv.prodCongr (Equiv.refl _) (joinEquiv W V)).trans
    ((joinEquiv U (W*V)).trans (finCongr hC))

theorem pack_val (hC : U*(W*V) = C) (x : Fin U) (w : Fin W) (y : Fin V) :
    (pack hC (x,w,y)).val = x.val + U*(w.val + W*y.val) := rfl

theorem pack_mod (hC : U*(W*V) = C) (x : Fin U) (w : Fin W) (y : Fin V) :
    (pack hC (x,w,y)).val % U = x.val := by
  rw [pack_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

theorem pack_div (hC : U*(W*V) = C) (x : Fin U) (w : Fin W) (y : Fin V) :
    (pack hC (x,w,y)).val / (U*W) = y.val := by
  rw [pack_val, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ x.pos,
    Nat.div_eq_of_lt x.isLt, zero_add, Nat.add_mul_div_left _ _ w.pos,
    Nat.div_eq_of_lt w.isLt, zero_add]

/-- Reorder the two free middle digits and the four bounded lane values into two
actual residues. This is an equivalence on *all* bounded choices. -/
def packPair (hC : U*(W*V) = C) : (Fin W × Fin W) × Quad U V ≃ Fin C × Fin C where
  toFun p := (pack hC (p.2.x,p.1.1,p.2.y), pack hC (p.2.x',p.1.2,p.2.y'))
  invFun p :=
    let a := (pack hC).symm p.1
    let b := (pack hC).symm p.2
    ((a.2.1,b.2.1),⟨a.1,b.1,a.2.2,b.2.2⟩)
  left_inv := by rintro ⟨⟨w,v⟩,z⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

/-- Carry after adding the tag residues with zero incoming carry. -/
def tagCarry (z : Quad U V) : Bit := ⟨z.sumK 0 / U, Nat.lt_succ_of_le (z.carryK_le_one (by decide))⟩

private theorem split_mod (k m l h n : ℕ) (hk : 0 < k) :
    (l + k*h) % (k*m) = n % (k*m) ↔
      l % k = n % k ∧ (h + l/k) % m = n/k % m := by
  have E (a : ℕ) : a % (k*m) = n % (k*m) ↔ a % k = n % k ∧ a/k % m = n/k % m := by
    refine ⟨fun e ↦ ⟨?_, ?_⟩, fun ⟨el,eh⟩ ↦ ?_⟩
    · simpa only [Nat.mod_mul_right_mod] using congrArg (· % k) e
    · simpa only [Nat.mod_mul_right_div_self] using congrArg (· / k) e
    · rw [Nat.mod_mul (x := a), Nat.mod_mul (x := n), el, eh]
  rw [E, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hk, add_comm (l/k)]

/-- The full cyclic sum is equivalent to the tag and physical lane residues,
with the partner middle digit forced and the proper incoming physical bit. -/
theorem pack_sum_iff (hC : U*(W*V) = C) (n : ℕ) (H : Fin W) (hH : H.val = n/U % W)
    (w w' : Fin W) (z : Quad U V) :
    ((pack hC (z.x,w,z.y)).val + (pack hC (z.x',w',z.y')).val) % C = n % C ↔
      w' = mate H w (tagCarry z) ∧ z.sumK 0 % U = n % U ∧
      z.sumM (bump H w (tagCarry z)).val % V = n/U/W % V := by
  have eq : (pack hC (z.x,w,z.y)).val + (pack hC (z.x',w',z.y')).val =
      z.sumK 0 + U*((w.val+w'.val) + W*(z.y.val+z.y'.val)) := by
    rw [pack_val,pack_val]; unfold Quad.sumK; ring
  rw [eq, ←hC, split_mod _ _ _ _ _ z.x.pos]
  rw [show (w.val+w'.val + W*(z.y.val+z.y'.val)) + z.sumK 0 / U =
      (w.val+w'.val+(tagCarry z).val) + W*(z.y.val+z.y'.val) by unfold tagCarry; ring,
    split_mod _ _ _ _ _ w.pos, ←hH]
  constructor
  · rintro ⟨hk,hm,hy⟩
    have eqm : w.val+w'.val+(tagCarry z).val = H.val+W*(bitQuot w.isLt w'.isLt (tagCarry z)).val := by
      rw [←hm]; exact (Nat.mod_add_div _ _).symm
    obtain ⟨hm',hc⟩ := mate_unique eqm
    exact ⟨hm',hk,by simpa only [←hc,bitQuot,Quad.sumM] using hy⟩
  · rintro ⟨rfl,hk,hy⟩
    rw [mate_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt H.isLt, Nat.add_mul_div_left _ _ H.pos,
      Nat.div_eq_of_lt H.isLt, zero_add]
    exact ⟨hk,rfl,hy⟩

section Slices
variable {α β : Type*} [Fintype α]

/-- One first middle digit slice. The dependence on the *actual* tag exit bit
is retained, even for the exceptional digit. -/
def slice (G : Bit → Finset α) (e : α → Bit) (H w : Fin W) : Finset α := by
  classical exact univ.filter fun z ↦ z ∈ G (bump H w (e z))

@[simp] theorem mem_slice {G : Bit → Finset α} {e : α → Bit} {H w : Fin W} {z : α} :
    z ∈ slice G e H w ↔ z ∈ G (bump H w (e z)) := by classical simp [slice]

/-- Exact enumeration: a successful pair is equivalent to a first middle digit
and a point of its slice. This works for arbitrary outer-limb restrictions. -/
theorem card_eq_sum_slices (E : (Fin W × Fin W) × α ≃ β) (S : Finset β) (G : Bit → Finset α)
    (e : α → Bit) (H : Fin W)
    (hm : ∀ w w' z, E ((w,w'),z) ∈ S ↔ w' = mate H w (e z) ∧ z ∈ G (bump H w (e z))) :
    S.card = ∑ w : Fin W, (slice G e H w).card := by
  classical
  rw [←card_sigma]; symm
  apply card_bij (fun wz _ ↦ E ((wz.1,mate H wz.1 (e wz.2)),wz.2))
  · rintro ⟨w,z⟩ hz
    exact (hm ..).2 ⟨rfl,mem_slice.mp (mem_sigma.mp hz).2⟩
  · rintro ⟨w,z⟩ _ ⟨v,u⟩ _ eq
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (E.injective eq)
    obtain ⟨rfl,_⟩ := Prod.mk.inj eq₁
    change z = u at eq₂
    subst u; rfl
  · intro q hq
    obtain ⟨⟨⟨w,w'⟩,z⟩,rfl⟩ := E.surjective q
    obtain ⟨rfl,hz⟩ := (hm ..).1 hq
    exact ⟨⟨w,z⟩,mem_sigma.mpr ⟨mem_univ _,mem_slice.mpr hz⟩,rfl⟩

/-- Only `w = H` can see both incoming physical bits. Its mass is between zero
and the sum of the two ordinary masses, with no assumptions on the tag exit. -/
theorem sum_slices_bounds (G : Bit → Finset α) (e : α → Bit) (H : Fin W) {lo hi : ℝ}
    (hG : ∀ b, ((G b).card : ℝ) ∈ Set.Icc lo hi) :
    ((∑ w : Fin W, (slice G e H w).card : ℕ) : ℝ) ∈ Set.Icc (((W:ℝ)-1)*lo) (((W:ℝ)+1)*hi) := by
  classical
  let T : Finset (Fin W) := univ.erase H
  have hT : (T.card : ℝ) = (W:ℝ)-1 := by
    have ht : T.card + 1 = W := by simpa [T] using card_erase_add_one (mem_univ H)
    exact eq_sub_of_add_eq (by exact_mod_cast ht)
  have regular (w : Fin W) (hw : w ∈ T) : slice G e H w = G (bump H w 0) := by
    ext z; rw [mem_slice, bump_fixed (mem_erase.mp hw).1 (e z) 0]
  have sub : slice G e H H ⊆ G 0 ∪ G 1 := by
    intro z hz
    have b : bump H H (e z) = 0 ∨ bump H H (e z) = 1 := by
      unfold bump; split <;> simp
    rcases b with b|b
    · exact mem_union_left _ (b ▸ mem_slice.mp hz)
    · exact mem_union_right _ (b ▸ mem_slice.mp hz)
  have exc : ((slice G e H H).card : ℝ) ≤ hi+hi := by
    have ht := (card_le_card sub).trans (card_union_le _ _)
    exact (by exact_mod_cast ht : ((slice G e H H).card : ℝ) ≤ (G 0).card + ((G 1).card : ℝ)).trans
      (add_le_add (hG 0).2 (hG 1).2)
  have comp (c : ℝ) : ∑ _ ∈ T, c = ((W:ℝ)-1)*c := by simp [hT]
  rw [Nat.cast_sum, ←sum_erase_add _ _ (mem_univ H)]
  constructor
  · calc ((W:ℝ)-1)*lo = ∑ _ ∈ T, lo := (comp _).symm
         _ ≤ ∑ w ∈ T, ((slice G e H w).card : ℝ) := sum_le_sum fun w hw ↦ (regular w hw) ▸ (hG _).1
         _ ≤ _ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  · calc _ ≤ (∑ _ ∈ T, hi) + (hi+hi) := add_le_add (sum_le_sum fun w hw ↦ (regular w hw) ▸ (hG _).2) exc
         _ = ((W:ℝ)+1)*hi := by rw [comp]; ring

end Slices
end Erdos66.Radix.Merge
