import Submission.Tree.Signatures
import Submission.Tree.Auxiliary

/-!
# Perfect signature residues and final subset-sum injectivity

The auxiliary subset-sum residue is constant on each signature fiber. Since
there are `codeSize h` realized signatures and every residue is attained, the
induced map to `ZMod (codeSize h)` is a bijection.

This perfect code separates the signatures in the final affine-weight family;
averaging and parity then separate the total and the extra Boolean coordinate.
No bounds on the entries of the averaging representative are needed here.
-/

namespace ErdosTree

namespace Tree

/-- For an averaging tree whose root vanishes modulo `q`, equal signatures
have equal subset-sum residues. -/
theorem sum_zmod_eq_of_signature_eq {h q : ℕ} {w : Tree h ℤ}
    (hw : w.Averaging) (hroot : (w.root : ZMod q) = 0)
    {x y : Tree h Bool} (hs : signature x = signature y) :
    (w.sum x : ZMod q) = (w.sum y : ZMod q) := by
  apply sub_eq_zero.mp
  have he := congrArg (fun z : ℤ => (z : ZMod q))
    (sum_sub_eq_root_mul_total_sub hw hs)
  simpa only [Int.cast_sub, Int.cast_mul, hroot, zero_mul] using he

/-- Nodewise congruent integer weights give congruent subset sums. -/
theorem sum_zmod_eq_of_rel {h q : ℕ} {w v : Tree h ℤ}
    (hwv : Tree.Rel (fun b a => (q : ℤ) ∣ b - a) w v) (x : Tree h Bool) :
    (w.sum x : ZMod q) = (v.sum x : ZMod q) := by
  have cast_eq {b a : ℤ} (hab : (q : ℤ) ∣ b - a) :
      (b : ZMod q) = (a : ZMod q) := by
    apply sub_eq_zero.mp
    rw [← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hab
  induction h with
  | zero =>
    cases x with
    | false => rfl
    | true => exact cast_eq hwv
  | succ h ih =>
    rcases x with ⟨b, xl, xr⟩
    have hr := cast_eq hwv.1
    have hl := ih hwv.2.1 xl
    have hh := ih hwv.2.2 xr
    cases b <;> simp only [sum, Bool.false_eq_true, if_false, if_true,
      Int.cast_add, Int.cast_zero, hr, hl, hh]

end Tree

/-- The auxiliary residue depends only on the contrast signature. -/
theorem auxiliary_congruent_of_signature_eq {h : ℕ} {x y : Tree h Bool}
    (hs : signature x = signature y) :
    (Tree.sum (auxiliary h) x : ZMod (codeSize h)) =
      (Tree.sum (auxiliary h) y : ZMod (codeSize h)) := by
  exact Tree.sum_zmod_eq_of_signature_eq (auxiliary_averaging h)
    (by simp only [auxiliary_root, Int.cast_natCast, ZMod.natCast_self]) hs

namespace Code

/-- Choose one Boolean assignment realizing each feasible signature. -/
noncomputable def representative {h : ℕ} (s : {s // s ∈ signatures h}) : Tree h Bool :=
  Classical.choose (mem_signatures.mp s.property)

@[simp] theorem signature_representative {h : ℕ} (s : {s // s ∈ signatures h}) :
    signature (representative s) = s.val :=
  Classical.choose_spec (mem_signatures.mp s.property)

end Code

/-- The auxiliary residue of a realized signature. -/
noncomputable def signatureResidue {h : ℕ} (s : {s // s ∈ signatures h}) :
    ZMod (codeSize h) :=
  (Tree.sum (auxiliary h) (Code.representative s) : ZMod (codeSize h))

/-- Any realizing assignment computes the same residue as the chosen one. -/
theorem signatureResidue_eq_sum {h : ℕ} (s : {s // s ∈ signatures h})
    (x : Tree h Bool) (hx : signature x = s.val) :
    signatureResidue s = (Tree.sum (auxiliary h) x : ZMod (codeSize h)) := by
  exact auxiliary_congruent_of_signature_eq ((Code.signature_representative s).trans hx.symm)

/-- Surjectivity of auxiliary subset sums descends to realized signatures. -/
theorem signatureResidue_surjective (h : ℕ) :
    Function.Surjective (signatureResidue (h := h)) := by
  intro r
  obtain ⟨x, hx⟩ := auxiliary_sum_surjective h r
  refine ⟨⟨signature x, mem_signatures.mpr ⟨x, rfl⟩⟩, ?_⟩
  exact (signatureResidue_eq_sum _ x rfl).trans hx

/-- There are exactly as many realized signatures as residues, so the
surjective signature-residue map is a perfect code. -/
theorem signatureResidue_bijective (h : ℕ) :
    Function.Bijective (signatureResidue (h := h)) := by
  let : NeZero (codeSize h) := ⟨ne_of_gt (codeSize_pos h)⟩
  apply (Fintype.bijective_iff_surjective_and_card _).2
  exact ⟨signatureResidue_surjective h, by simp only [Fintype.card_coe,
    card_signatures, ZMod.card]⟩

/-- Equality of auxiliary subset sums modulo the code size forces equality
of their actual integer contrast signatures. -/
theorem auxiliary_congruent_implies_signature_eq {h : ℕ} {x y : Tree h Bool}
    (hmod : (Tree.sum (auxiliary h) x : ZMod (codeSize h)) =
      (Tree.sum (auxiliary h) y : ZMod (codeSize h))) :
    signature x = signature y := by
  let sx : {s // s ∈ signatures h} := ⟨signature x, mem_signatures.mpr ⟨x, rfl⟩⟩
  let sy : {s // s ∈ signatures h} := ⟨signature y, mem_signatures.mpr ⟨y, rfl⟩⟩
  have he : signatureResidue sx = signatureResidue sy := by
    rw [signatureResidue_eq_sum sx x rfl, signatureResidue_eq_sum sy y rfl]
    exact hmod
  exact congrArg Subtype.val ((signatureResidue_bijective h).injective he)

/-- Auxiliary congruence is exactly equality of contrast signatures. -/
theorem auxiliary_congruent_iff_signature_eq {h : ℕ} {x y : Tree h Bool} :
    (Tree.sum (auxiliary h) x : ZMod (codeSize h)) =
        (Tree.sum (auxiliary h) y : ZMod (codeSize h)) ↔
      signature x = signature y :=
  ⟨auxiliary_congruent_implies_signature_eq, auxiliary_congruent_of_signature_eq⟩

/-- The affine weights, together with the extra weight `3 * (t * codeSize h)`,
have distinct subset sums. Only averaging, the root, and nodewise auxiliary
congruence are needed; no size or positivity bounds on `β` are assumed. -/
theorem final_subset_sum_injective {h : ℕ} (β : Tree h ℤ)
    (hβavg : β.Averaging) (hβroot : β.root = (codeSize h : ℤ))
    (hβrel : Tree.Rel (fun b a => (codeSize h : ℤ) ∣ b - a) β (auxiliary h))
    (t : ℤ) (ht : 0 < t) :
    let w := Tree.map (fun b => (2 * t + 1) * (codeSize h : ℤ) - b) β
    let m : ℤ := 3 * (t * (codeSize h : ℤ))
    Function.Injective (fun p : Bool × Tree h Bool =>
      (if p.1 then m else 0) + Tree.sum w p.2) := by
  let w := Tree.map (fun b => (2 * t + 1) * (codeSize h : ℤ) - b) β
  let m : ℤ := 3 * (t * (codeSize h : ℤ))
  change Function.Injective (fun p : Bool × Tree h Bool =>
    (if p.1 then m else 0) + Tree.sum w p.2)
  have hwavg : w.Averaging := by
    simpa only [w, neg_one_mul, neg_add_eq_sub] using
      Tree.averaging_affine hβavg (-1) ((2 * t + 1) * (codeSize h : ℤ))
  have hwroot : w.root = 2 * (t * (codeSize h : ℤ)) := by
    dsimp only [w]
    rw [Tree.root_map, hβroot]
    ring
  have hwmod (x : Tree h Bool) : (w.sum x : ZMod (codeSize h)) =
      -(Tree.sum (auxiliary h) x : ZMod (codeSize h)) := by
    have hb := Tree.sum_zmod_eq_of_rel hβrel x
    have hsum : w.sum x = -β.sum x +
        ((2 * t + 1) * (codeSize h : ℤ)) * x.total := by
      simpa only [w, neg_one_mul, neg_add_eq_sub] using
        Tree.sum_affine β x (-1) ((2 * t + 1) * (codeSize h : ℤ))
    rw [hsum]
    simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, mul_zero, zero_mul, add_zero, hb]
  have hmzero : (m : ZMod (codeSize h)) = 0 := by
    simp only [m, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
  have hbitmod (b : Bool) : ((if b then m else 0 : ℤ) : ZMod (codeSize h)) = 0 := by
    cases b <;> simp [hmzero]
  rintro ⟨e, x⟩ ⟨e', y⟩ heq
  change (if e then m else 0) + w.sum x = (if e' then m else 0) + w.sum y at heq
  have hmod : (Tree.sum (auxiliary h) x : ZMod (codeSize h)) =
      (Tree.sum (auxiliary h) y : ZMod (codeSize h)) := by
    have hh := congrArg (fun z : ℤ => (z : ZMod (codeSize h))) heq
    simp only [Int.cast_add, hbitmod, zero_add, hwmod] at hh
    exact neg_injective hh
  have hs := auxiliary_congruent_implies_signature_eq hmod
  have hd := sum_sub_eq_root_mul_total_sub hwavg hs
  rw [hwroot] at hd
  have hK : 0 < t * (codeSize h : ℤ) :=
    mul_pos ht (by exact_mod_cast codeSize_pos h)
  have hrelation : (t * (codeSize h : ℤ)) *
      (3 * ((if e then 1 else 0 : ℤ) - (if e' then 1 else 0)) +
        2 * (x.total - y.total)) = 0 := by
    dsimp only [m] at heq
    cases e <;> cases e' <;>
      simp only [Bool.false_eq_true, if_false, if_true] at heq ⊢ <;>
      linear_combination heq - hd
  have hcancel := (mul_eq_zero.mp hrelation).resolve_left (ne_of_gt hK)
  have he : e = e' := by
    cases e <;> cases e' <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hcancel <;>
      first | rfl | omega
  have htotal : x.total = y.total := by
    rw [he] at hcancel
    omega
  exact Prod.ext he (eq_of_signature_eq_of_total_eq hs htotal)

end ErdosTree
