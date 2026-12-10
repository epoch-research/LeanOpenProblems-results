import Submission.LowerDefs

namespace E571.Compression
open Finset Polynomial

section Arguments

variable {K : Type} [Field K] {z u h s : ℕ}

/-- The three argument blocks, in exactly the coefficient order used by `proj`. -/
def arguments (x y : Pt z u K) : Fin (z+u+z) → K :=
  Fin.append (Fin.append (fun i => x (.inl i)) (fun i => x (.inr i))) (fun i => y (.inl i))

open scoped Classical in
noncomputable def argPoly (x y : Pt z u K) : K[X] := ofFn _ (arguments x y)

theorem argPoly_eval (t : ℕ) (x y : Pt z u K) : (argPoly x y).eval (t : K) = proj t x y := by
  classical
  simp [argPoly, ofFn_eq_sum_monomial, eval_finsetSum, arguments, Fin.sum_univ_add, proj]

theorem argPoly_bound (x y : Pt z u K) : (argPoly x y).natDegree ≤ z+u+z := by
  classical
  exact natDegree_le_of_degree_le (ofFn_degree_lt (arguments x y)).le

/-- For ordered pairs satisfying the same relation, the arguments determine the entire pair. -/
theorem pair_eq_of_argPoly_eq {c : CIdx u h s → K} {x y x' y' : Pt z u K}
    (hr : PolyRel c x y) (hr' : PolyRel c x' y') (hp : argPoly x y = argPoly x' y') :
    x = x' ∧ y = y' := by
  classical
  have ha : arguments x y = arguments x' y' := injective_ofFn _ hp
  have he (t : ℕ) : proj t x y = proj t x' y' := by
    rw [← argPoly_eval, ← argPoly_eval, hp]
  constructor
  · funext d
    cases d with
    | inl i => simpa [arguments] using congrFun ha ((i.castAdd u).castAdd z)
    | inr i => simpa [arguments] using congrFun ha ((Fin.natAdd z i).castAdd z)
  · funext d
    cases d with
    | inl i => simpa [arguments] using congrFun ha (Fin.natAdd (z+u) i)
    | inr i => simp only [hr i, hr' i, he]

end Arguments

/-- Among more than `card ι * card ι * d` natural evaluation points there is one
separating a family of distinct polynomials of degree at most `d`. -/
theorem separating_nat {K ι : Type} [Field K] [CharZero K] [Fintype ι] {d h : ℕ}
    (p : ι → K[X]) (hi : Function.Injective p) (hd : ∀ i, (p i).natDegree ≤ d)
    (hh : Fintype.card ι * Fintype.card ι * d < h) :
    ∃ t : Fin h, Function.Injective (fun i => (p i).eval (t.val : K)) := by
  classical
  let rootsOf := fun q : ι × ι => (p q.1 - p q.2).roots.toFinset
  let bad := univ.biUnion rootsOf
  have hbad : bad.card ≤ Fintype.card ι * Fintype.card ι * d := by
    have hpair (q : ι × ι) : (rootsOf q).card ≤ d :=
      (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans <|
        (natDegree_sub_le _ _).trans (max_le (hd _) (hd _))
    simpa [bad] using card_biUnion_le_card_mul univ rootsOf d (fun q _ => hpair q)
  obtain ⟨t, ht⟩ : ∃ t : Fin h, (t.val : K) ∉ bad := by
    by_contra! hc
    let f : Fin h → ↥bad := fun i => ⟨(i.val : K), hc i⟩
    have hinj : Function.Injective f := fun i j hij => Fin.ext (Nat.cast_injective (R := K)
      (congrArg Subtype.val hij))
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    exact (not_lt_of_ge hle) (hbad.trans_lt hh)
  refine ⟨t, fun i j hij => ?_⟩
  by_contra hne
  apply ht
  refine mem_biUnion.mpr ⟨(i,j), mem_univ _, Multiset.mem_toFinset.mpr ?_⟩
  apply (mem_roots (sub_ne_zero.mpr (hi.ne hne))).mpr
  simpa only [IsRoot, eval_sub, sub_eq_zero] using hij

private theorem oriented_edges_injective (S : Shape) {a b : S.E → S.V}
    (hor : ∀ e, (a e = S.src e ∧ b e = S.dst e) ∨ (a e = S.dst e ∧ b e = S.src e)) :
    Function.Injective (fun e => (a e, b e)) := by
  intro e e' he
  have h₁ : a e = a e' := congrArg Prod.fst he
  have h₂ : b e = b e' := congrArg Prod.snd he
  have cross (i j : S.E) (h : S.src i = S.dst j) : False := by
    simpa only [S.src_color, S.dst_color, Bool.false_eq_true] using congrArg S.color h
  rcases hor e with ⟨l,r⟩ | ⟨l,r⟩ <;> rcases hor e' with ⟨l',r'⟩ | ⟨l',r'⟩ <;>
    rw [l,l'] at h₁ <;> rw [r,r'] at h₂
  · exact S.simple (Prod.ext h₁ h₂)
  · exact (cross _ _ h₁).elim
  · exact (cross _ _ h₂).elim
  · exact S.simple (Prod.ext h₂ h₁)

/-- Orient the sample edges according to `PolyRel` and find one projection
which distinguishes all their argument tuples. -/
theorem separating_edges (S : Shape) {K : Type} [Field K] [CharZero K] {z u h s : ℕ}
    {c : CIdx u h s → K} (f : S.V ↪ Pt z u K)
    (hadj : ∀ e, (PolyGraph c).Adj (f (S.src e)) (f (S.dst e)))
    (hh : Fintype.card S.E * Fintype.card S.E * (z+u+z) < h) :
    ∃ (a b : S.E → S.V) (t : Fin h), (∀ e, PolyRel c (f (a e)) (f (b e))) ∧
      Function.Injective (fun e => proj t.val (f (a e)) (f (b e))) := by
  classical
  have chooseEnds (e : S.E) : ∃ a b, ((a = S.src e ∧ b = S.dst e) ∨
      (a = S.dst e ∧ b = S.src e)) ∧ PolyRel c (f a) (f b) := by
    rcases (hadj e).2 with hr | hr
    · exact ⟨_, _, Or.inl ⟨rfl,rfl⟩, hr⟩
    · exact ⟨_, _, Or.inr ⟨rfl,rfl⟩, hr⟩
  choose a b hor hr using chooseEnds
  have hi : Function.Injective (fun e => argPoly (f (a e)) (f (b e))) := by
    intro e e' heq
    obtain ⟨hx,hy⟩ := pair_eq_of_argPoly_eq (hr e) (hr e') heq
    exact oriented_edges_injective S hor (Prod.ext (f.injective hx) (f.injective hy))
  obtain ⟨t, ht⟩ := separating_nat _ hi (fun _ => argPoly_bound _ _) hh
  exact ⟨a, b, t, hr, by simpa only [argPoly_eval] using ht⟩

end E571.Compression
