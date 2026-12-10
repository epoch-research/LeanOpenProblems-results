import Submission.E713.PRPMatching

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # The half-radius quotient of the finite difference set

`H.K` is a quotient of the actual elements of `diffs S`, not of the ambient
group. Multiplication is only performed after rounding a length-four word.
The gap ensures congruence; associativity compares both bracketings with the
same *unrounded* ambient product. No commutativity is used.
-/

namespace Erdos713Partial.Prism.Repair

universe u
variable {P : Type u} [Group P] {D : BiDist P} {S : Finset P} {δ : ℝ}

/-- Triangle inequality through a common center, with both errors oriented inward. -/
theorem BiDist.via_center (D : BiDist P) {x y z : P} {e f : ℝ}
    (hx : D.d x z ≤ e) (hy : D.d y z ≤ f) : D.d x y ≤ e+f :=
  (D.tri x z y).trans (add_le_add hx ((D.symm z y).le.trans hy))

namespace Hyp
variable (H : Hyp D S δ)

include H in
theorem diff_gap {a b : diffs S} (h : D.d (a:P) (b:P) < 1/2) : D.d (a:P) (b:P) ≤ 16*δ :=
  H.word_gap (word_diff a) (word_diff b) (by decide) (by decide) h

/-- The distance test on `SS⁻¹` is already transitive, without taking a closure. -/
def halfSetoid : Setoid ↥(diffs S) where
  r a b := D.d (a:P) (b:P) < 1/2
  iseqv := {
    refl a := by rw [D.refl]; norm_num
    symm := by intro a b h; rwa [D.symm]
    trans := by
      intro a b c hab hbc
      have h := D.tri (a:P) (b:P) (c:P)
      linarith [H.diff_gap hab, H.diff_gap hbc, H.small] }

/-- The repaired finite group carrier. -/
def K := Quotient H.halfSetoid

instance finiteK : Finite H.K := by unfold K; infer_instance
noncomputable instance fintypeK : Fintype H.K := Fintype.ofFinite _

def classOf (a : diffs S) : H.K := Quotient.mk H.halfSetoid a

theorem class_eq {a b : diffs S} : H.classOf a = H.classOf b ↔ D.d (a:P) (b:P) < 1/2 :=
  Quotient.eq

noncomputable def repr (k : H.K) : diffs S := Quotient.out (s := H.halfSetoid) k

theorem class_repr (k : H.K) : H.classOf (H.repr k) = k := Quotient.out_eq k

private def oneRep : diffs S := ⟨1, by
  obtain ⟨a,ha⟩ := H.nonempty
  exact mem_diffs.mpr ⟨⟨a,ha⟩,⟨a,ha⟩,(mul_inv_cancel a).symm⟩⟩

private def invRep (a : diffs S) : diffs S := ⟨(a:P)⁻¹, by
  obtain ⟨x,y,hxy⟩ := mem_diffs.mp a.2
  exact mem_diffs.mpr ⟨y,x,by rw [hxy,mul_inv_rev,inv_inv]⟩⟩

include H in
private theorem exists_mulRep (a b : diffs S) : ∃ c : diffs S, D.d ((a:P)*(b:P)) (c:P) ≤ 4*δ := by
  have w : Word S 4 ((a:P)*(b:P)) := (word_diff a).mul (word_diff b)
  simpa using H.round_word w (by decide)

noncomputable def mulRep (a b : diffs S) : diffs S := (H.exists_mulRep a b).choose

theorem mulRep_close (a b : diffs S) : D.d (H.mulRep a b : P) ((a:P)*(b:P)) ≤ 4*δ :=
  (D.symm _ _).le.trans (H.exists_mulRep a b).choose_spec

/-- Useful also when the two factors are themselves roundings. -/
theorem mulRep_dist (a b : diffs S) (x y : P) :
    D.d (H.mulRep a b : P) (x*y) ≤ 4*δ + D.d (a:P) x + D.d (b:P) y := by
  linarith [D.tri (H.mulRep a b) ((a:P)*(b:P)) (x*y), H.mulRep_close a b,
    D.mul_le (a:P) x (b:P) y]

private theorem mulRep_congr {a a' b b' : diffs S}
    (ha : D.d (a:P) (a':P) < 1/2) (hb : D.d (b:P) (b':P) < 1/2) :
    D.d (H.mulRep a b : P) (H.mulRep a' b' : P) < 1/2 := by
  have h := D.via_center (H.mulRep_dist a b a' b') (H.mulRep_close a' b')
  linarith [H.diff_gap ha, H.diff_gap hb, H.small]

private theorem mulRep_assoc (a b c : diffs S) :
    D.d (H.mulRep (H.mulRep a b) c : P) (H.mulRep a (H.mulRep b c) : P) < 1/2 := by
  have hl := H.mulRep_dist (H.mulRep a b) c ((a:P)*(b:P)) c
  have hr := H.mulRep_dist a (H.mulRep b c) a ((b:P)*(c:P))
  rw [D.refl] at hl hr
  rw [← mul_assoc] at hr
  linarith [D.via_center hl hr, H.mulRep_close a b, H.mulRep_close b c, H.small]

private noncomputable def qMul : H.K → H.K → H.K :=
  Quotient.map₂ (sa := H.halfSetoid) (sb := H.halfSetoid) (sc := H.halfSetoid) H.mulRep
    (fun _ _ ha _ _ hb ↦ H.mulRep_congr ha hb)

private def qInv : H.K → H.K := Quotient.map (sa := H.halfSetoid) (sb := H.halfSetoid) invRep
  (by intro a b h; change D.d (a:P)⁻¹ (b:P)⁻¹ < 1/2; rwa [D.inv_eq])

noncomputable instance groupK : Group H.K where
  mul := H.qMul
  one := H.classOf H.oneRep
  inv := H.qInv
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c ↦ H.class_eq.mpr (H.mulRep_assoc a b c)
  one_mul x := Quotient.inductionOn x fun a ↦ H.class_eq.mpr (by
    have h := H.mulRep_close H.oneRep a
    change D.d (H.mulRep H.oneRep a : P) (1 * (a:P)) ≤ _ at h
    rw [one_mul] at h; linarith [H.small])
  mul_one x := Quotient.inductionOn x fun a ↦ H.class_eq.mpr (by
    have h := H.mulRep_close a H.oneRep
    change D.d (H.mulRep a H.oneRep : P) ((a:P) * 1) ≤ _ at h
    rw [mul_one] at h; linarith [H.small])
  inv_mul_cancel x := Quotient.inductionOn x fun a ↦ H.class_eq.mpr (by
    have h := H.mulRep_close (invRep a) a
    change D.d (H.mulRep (invRep a) a : P) ((a:P)⁻¹ * (a:P)) ≤ _ at h
    rw [inv_mul_cancel] at h
    change D.d (H.mulRep (invRep a) a : P) 1 < 1/2
    linarith [H.small])

theorem class_mul (a b : diffs S) : H.classOf a * H.classOf b = H.classOf (H.mulRep a b) := rfl

/-- Any admissible rounding of the ambient product gives the same product class. -/
theorem class_mul_of_close (a b c : diffs S) (hc : D.d ((a:P)*(b:P)) (c:P) ≤ 4*δ) :
    H.classOf a * H.classOf b = H.classOf c := by
  rw [H.class_mul, H.class_eq]
  linarith [D.tri (H.mulRep a b) ((a:P)*(b:P)) (c:P), H.mulRep_close a b, H.small]

/-- A row need not lie in `SS⁻¹`; round it once at cost `δ`. -/
noncomputable def letterRep (s : S) : diffs S :=
  ((H.rows s).exists_round (by linarith [H.small])).choose

theorem letterRep_close (s : S) : D.d (H.letterRep s : P) (s:P) ≤ δ :=
  (D.symm _ _).le.trans ((H.rows s).exists_round (by linarith [H.small])).choose_spec

/-- Distinct rows get distinct labels by separation. -/
noncomputable def label : ↥S ↪ H.K where
  toFun s := H.classOf (H.letterRep s)
  inj' := by
    intro s t heq; by_contra hne
    have hmid := H.class_eq.mp heq
    have hp := D.path3 (s:P) (H.letterRep s) (H.letterRep t) (t:P)
    rw [D.symm (s:P) (H.letterRep s)] at hp
    linarith [H.letterRep_close s, H.letterRep_close t, H.sep _ _ hne, H.small]

/-- All `δ`-close products in the original set agree *exactly* after repair. -/
theorem label_mul (p q r : S) (h : D.d ((p:P)*(q:P)) (r:P) ≤ δ) :
    H.label p * H.label q = H.label r := by
  change H.classOf (H.mulRep (H.letterRep p) (H.letterRep q)) = H.classOf (H.letterRep r)
  apply H.class_eq.mpr
  have hl := H.mulRep_dist (H.letterRep p) (H.letterRep q) p q
  have hp := D.path3 (H.mulRep (H.letterRep p) (H.letterRep q)) ((p:P)*(q:P)) r (H.letterRep r)
  rw [D.symm (r:P) (H.letterRep r)] at hp
  linarith [H.letterRep_close p, H.letterRep_close q, H.letterRep_close r, H.small]

end Hyp
end Erdos713Partial.Prism.Repair
