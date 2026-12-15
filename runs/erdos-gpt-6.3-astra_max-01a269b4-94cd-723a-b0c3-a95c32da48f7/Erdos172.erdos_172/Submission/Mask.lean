import Submission.CouplingDefs

/-!
# Coupling tests by masked copies of path bits

Block `j` of an internal path first becomes visible at level `j + 1`.
Besides recording this block directly, we give each external word its own
copy in which to XOR the block into a shared mask.
-/

namespace Erdos172.Cube
open Grid

/-- In one varying block, a function of one membership bit is affine:
interpolate between its values at `false` and `true`. -/
private lemma linear_read (i j k : ℕ) (u : Lab) (f : Bool → Bool) :
    Linear (fun v ↦ val (f (decide (k ∈ Function.update u i v j)))) := by
  by_cases h : j = i
  · subst j
    have hk : Linear (fun v ↦ Pack.bits v k) := ⟨_, Pack.Deg.var k, fun _ ↦ rfl⟩
    convert (Linear.const (val (f false))).add (hk.smul (val (f true) - val (f false))) using 1
    funext v
    by_cases hv : k ∈ v <;> simp [Pack.bits, hv]
  · simp only [Function.update_of_ne h]
    exact Linear.const _

/-- Couple all the external words while keeping the distinguished path unchanged. -/
theorem mask (n : ℕ) (box : Finset Lab) (B : Type) [Fintype B] (l : B → ℕ) :
    ∃ (E : Type) (_ : Fintype E) (r : E → ℕ) (_ : ∀ i, r i < n)
      (M : Type) (_ : Fintype M) (_ : Nonempty M), Nonempty (Mask n box l r M) := by
  classical
  -- Keep precisely the membership bits that occur in the box at each depth.
  let support (j : ℕ) := box.biUnion (fun u ↦ u j)
  let T := Σ j : Fin (n - 1), ↥(support j)
  let level (t : T) := t.1.val + 1
  let bit (u : Lab) (t : T) := decide (t.2.val ∈ u t.1.val)
  let E := {x : B // l x < n} ⊕ T ⊕ (Word B × T)
  let r : E → ℕ := Sum.elim (fun x ↦ l x.val) (Sum.elim level (fun z ↦ level z.2))
  have hr : ∀ x, r x < n := by
    have ht (t : T) : level t < n := Nat.lt_sub_iff_add_lt.mp t.1.isLt
    rintro (x | (t | z))
    · exact x.property
    · exact ht t
    · exact ht z.2
  -- Only the copy indexed by `a` is toggled. Applying the same toggle twice
  -- cancels it, so changing the mask by the distinguished path is a permutation.
  let M := Word (Word B × T)
  let mix (a : Word B) (R : M) (z : Word B × T) (b : Bool) :=
    R z ^^ (if z.1 = a then b else false)
  let toggle (a : Word B) (u : Lab) (R : M) : M := fun z ↦ mix a R z (bit u z.2)
  have inv (a : Word B) (u : Lab) : Function.Involutive (toggle a u) := by
    intro R
    funext z
    exact Bool.bne_self_right _ _
  let keep (p : Lab) (R : M) (a : Word B) : Word E :=
    Sum.elim (fun x ↦ a x.val) (Sum.elim (bit p) R)
  let test (a : Word B) (R : M) (u : Lab) := keep u (toggle a u R) a
  let flip (a : Word B) (p : Lab) := (inv a p).toPerm (toggle a p)
  -- On the box these bits recover every earlier block, since membership
  -- outside the chosen support is always false.
  have decode {i : ℕ} (hi : i < n) {u v : Lab} (hu : u ∈ box) (hv : v ∈ box)
      (h : ∀ t, level t ≤ i → bit u t = bit v t) : Same i u v := by
    intro j hj
    ext k
    by_cases hk : k ∈ support j
    · let t : T := ⟨⟨j, Nat.lt_sub_iff_add_lt.mpr (lt_of_le_of_lt hj hi)⟩, ⟨k, hk⟩⟩
      exact decide_eq_decide.mp (h t hj)
    · exact iff_of_false (fun hku ↦ hk (Finset.mem_biUnion.mpr ⟨u, hu, hku⟩))
        (fun hkv ↦ hk (Finset.mem_biUnion.mpr ⟨v, hv, hkv⟩))
  refine ⟨E, inferInstance, r, hr, M, inferInstance, inferInstance,
    ⟨{ test, flip, keep, select := ?_, embed := ?_, flat := ?_, fixed := ?_,
       reflect := ?_, low := ?_, separate := ?_ }⟩⟩
  · intro p R a
    exact congrArg (fun S ↦ keep p S a) (inv a p R)
  · intro p R i hi a b
    constructor
    · intro h x hx
      exact h (.inl ⟨x, hx.trans_lt hi⟩) hx
    · rintro h (x | z) hx
      · exact h x.val hx
      · rfl
  · intro p R g hg a ha
    apply hg (fun v ↦ keep p R (a v))
    rintro (x | z)
    · exact ha x.val
    · exact Linear.const (val (Sum.elim (bit p) R z))
  · intro a R i _ u v huv
    have he (t : T) (ht : level t ≤ i) : bit u t = bit v t := by
      unfold bit
      rw [huv t.1.val ht]
    rintro (x | (t | z)) hx
    · rfl
    · exact he t hx
    · exact congrArg (mix a R z) (he z.2 hx)
  · intro a R i hi u hu v hv h
    exact decode hi hu hv (fun t ht ↦ h (.inr (.inl t)) ht)
  · intro a R g hg i u
    apply hg (fun v ↦ test a R (Function.update u i v))
    rintro (x | (t | z))
    · exact Linear.const (val (a x.val))
    · exact linear_read i t.1.val t.2.val u id
    · exact linear_read i z.2.1.val z.2.2.val u (mix a R z)
  · intro R p hp a b hab u hu v _ i hi h
    refine decode hi hu hp fun t ht ↦ ?_
    -- In `a`'s copy the test at `b` leaves R untouched. Thus the two
    -- toggles on the other side cancel, forcing equality with `p`.
    have e : toggle a u (toggle a p R) (a, t) = toggle b v (toggle b p R) (a, t) :=
      h (.inr (.inr (a, t))) ht
    simp only [toggle, mix, if_neg hab, Bool.xor_false] at e
    exact Bool.xor_right_inj.mp (e.trans (Bool.bne_self_right _ (bit p t)).symm)

end Erdos172.Cube
