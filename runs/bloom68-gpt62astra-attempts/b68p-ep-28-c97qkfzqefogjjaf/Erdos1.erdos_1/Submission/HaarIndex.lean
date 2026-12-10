import Submission.Tree

/-!
# The index of a Haar lattice

Projecting the Haar coefficients of a tree onto its two child trees leaves one
root coordinate. With zero child coefficients the two child inputs are constant,
so the possible root values are exactly the multiples of the child leaf count.
We also use this index calculation with the mass over a specified set of leaves
as the extra coordinate.
-/

namespace DSS
namespace HaarIndex

private theorem card_leaf (d : ℕ) : Fintype.card (Leaf d) = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card (Leaf d ⊕ Leaf d) = _
    rw [Fintype.card_sum, ih, pow_succ]
    omega

private theorem card_node_succ (d : ℕ) : Fintype.card (Node (d + 1)) =
    1 + (Fintype.card (Node d) + Fintype.card (Node d)) := by
  change Fintype.card (Unit ⊕ (Node d ⊕ Node d)) = _
  simp only [Fintype.card_sum, Fintype.card_unit]

private theorem haar_add (d : ℕ) (u v : Leaf d → ℤ) :
    haar d (u + v) = haar d u + haar d v := by
  induction d with
  | zero => exact funext fun i => nomatch i
  | succ d ih =>
    funext i
    rcases i with a | (i | i)
    · simp [haar, Finset.sum_add_distrib]; abel
    · exact congrFun (ih (u ∘ Sum.inl) (v ∘ Sum.inl)) i
    · exact congrFun (ih (u ∘ Sum.inr) (v ∘ Sum.inr)) i

private def haarHom (d : ℕ) : (Leaf d → ℤ) →+ (Node d → ℤ) :=
  AddMonoidHom.mk' (haar d) (haar_add d)

private theorem haar_const (d : ℕ) (z : ℤ) : haar d (fun _ => z) = 0 := by
  induction d with
  | zero => exact funext fun i => nomatch i
  | succ d ih =>
    funext i
    rcases i with a | (i | i)
    · simp [haar]
    · exact congrFun ih i
    · exact congrFun ih i

private theorem const_of_haar_zero (d : ℕ) (c : Leaf d → ℤ) (h : haar d c = 0) :
    ∃ z : ℤ, c = fun _ => z := by
  induction d with
  | zero => exact ⟨c (), funext fun ⟨⟩ => rfl⟩
  | succ d ih =>
    obtain ⟨a, ha⟩ := ih (c ∘ Sum.inl) (funext fun i => congrFun h (.inr (.inl i)))
    obtain ⟨b, hb⟩ := ih (c ∘ Sum.inr) (funext fun i => congrFun h (.inr (.inr i)))
    have hm : (∑ p : Leaf d, (c ∘ Sum.inl) p) - (∑ p : Leaf d, (c ∘ Sum.inr) p) = 0 :=
      congrFun h (.inl ())
    rw [ha, hb] at hm
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_leaf] at hm
    have hn : (↑(2 ^ d : ℕ) : ℤ) ≠ 0 := by positivity
    have hab : a = b := mul_left_cancel₀ hn (sub_eq_zero.mp hm)
    subst b
    refine ⟨a, funext ?_⟩
    rintro (p | p)
    · exact congrFun ha p
    · exact congrFun hb p

/-- Index of the joint image, factored using projection onto the second component. -/
private theorem index_pair {C A B : Type*} [AddCommGroup C] [AddCommGroup A] [AddCommGroup B]
    (f : C →+ A) (g : C →+ B) :
    (f.prod g).range.index = (g.ker.map f).index * g.range.index := by
  let S := (f.prod g).range
  let j := AddMonoidHom.inl A B
  let p := AddMonoidHom.snd A B
  have hj : j.range = p.ker := by
    ext x
    change (∃ a : A, (a, 0) = x) ↔ x.2 = 0
    obtain ⟨a, b⟩ := x
    simp [eq_comm]
  have hp : p.range = ⊤ := AddMonoidHom.range_eq_top.mpr fun b => ⟨(0, b), rfl⟩
  have hin : S.comap j = g.ker.map f := by
    ext a
    change (∃ c, (f c, g c) = (a, 0)) ↔ ∃ c, g c = 0 ∧ f c = a
    simp [and_comm]
  have hout : S.map p = g.range := AddMonoidHom.map_range p (f.prod g)
  change S.index = _
  rw [← hin, ← hout, AddSubgroup.index_comap, hj, AddSubgroup.index_map, hp,
    AddSubgroup.index_top, mul_one, ← AddSubgroup.relIndex_sup_left p.ker S]
  exact (AddSubgroup.relIndex_mul_index le_sup_left).symm

private def splitNodes (d : ℕ) : (Node (d + 1) → ℤ) ≃+
    ℤ × ((Node d → ℤ) × (Node d → ℤ)) where
  toFun w := (w (.inl ()), (fun i => w (.inr (.inl i)), fun i => w (.inr (.inr i))))
  invFun x := Sum.elim (fun _ => x.1) (Sum.elim x.2.1 x.2.2)
  left_inv w := by funext i; rcases i with ⟨⟩ | (i | i) <;> rfl
  right_inv x := rfl
  map_add' u v := rfl

private def massDiff (d : ℕ) : ((Leaf d → ℤ) × (Leaf d → ℤ)) →+ ℤ :=
  AddMonoidHom.mk' (fun x => (∑ p, x.1 p) - ∑ p, x.2 p) (by
    intro u v
    simp [Finset.sum_add_distrib]; abel)

private theorem haar_index_succ (d : ℕ) :
    (haarHom (d + 1)).range.index =
      2 ^ d * ((haarHom d).range.index * (haarHom d).range.index) := by
  let g := (haarHom d).prodMap (haarHom d)
  have hsplit : (haarHom (d + 1)).range.map (splitNodes d) =
      ((massDiff d).prod g).range := by
    ext w
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨(c ∘ Sum.inl, c ∘ Sum.inr), rfl⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨haar (d + 1) (Sum.elim a b), ⟨Sum.elim a b, rfl⟩, rfl⟩
  have hroot : g.ker.map (massDiff d) = AddSubgroup.zmultiples (↑(2 ^ d : ℕ) : ℤ) := by
    ext z
    rw [Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨⟨a, b⟩, hk, rfl⟩
      change (haar d a, haar d b) = (0, 0) at hk
      obtain ⟨x, rfl⟩ := const_of_haar_zero d a (congrArg Prod.fst hk)
      obtain ⟨y, rfl⟩ := const_of_haar_zero d b (congrArg Prod.snd hk)
      refine ⟨x - y, ?_⟩
      change (∑ _ : Leaf d, x) - (∑ _ : Leaf d, y) = _
      simp [card_leaf, mul_sub]
    · rintro ⟨k, rfl⟩
      refine ⟨(fun _ => k, fun _ => (0 : ℤ)), ?_, ?_⟩
      · change (haar d (fun _ => k), haar d (fun _ => 0)) = (0, 0)
        rw [haar_const, haar_const]
      · change (∑ _ : Leaf d, k) - (∑ _ : Leaf d, (0 : ℤ)) = _
        simp [card_leaf]
  rw [← AddSubgroup.index_map_equiv _ (splitNodes d), hsplit, index_pair, hroot,
    Int.index_zmultiples, Int.natAbs_natCast]
  simp [g]

private theorem haar_index (d : ℕ) :
    (haarHom d).range.index * 2 ^ d = 2 ^ Fintype.card (Node d) := by
  induction d with
  | zero =>
    have h : (haarHom 0).range = ⊤ := AddMonoidHom.range_eq_top.mpr fun w =>
      ⟨0, funext fun i => nomatch i⟩
    rw [h, AddSubgroup.index_top]
    rfl
  | succ d ih =>
    rw [haar_index_succ, card_node_succ, pow_succ (2 : ℕ) d]
    calc
      _ = 2 * (((haarHom d).range.index * 2 ^ d) * ((haarHom d).range.index * 2 ^ d)) := by ring
      _ = _ := by rw [ih]; simp [pow_add]

private def mass {d : ℕ} (F : Finset (Leaf d)) : (Leaf d → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun c => ∑ p ∈ F, c p) (by intro u v; simp [Finset.sum_add_distrib])

private theorem mass_haar_index (d : ℕ) (F : Finset (Leaf d)) :
    ((mass F).prod (haarHom d)).range.index = F.card * (haarHom d).range.index := by
  rw [index_pair]
  have hmass : (haarHom d).ker.map (mass F) = AddSubgroup.zmultiples (F.card : ℤ) := by
    ext z
    rw [Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨k, rfl⟩ := const_of_haar_zero d c hc
      exact ⟨k, by change (∑ _ ∈ F, k) = _; simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨fun _ => k, haar_const d k, by change (∑ _ ∈ F, k) = _; simp⟩
  rw [hmass, Int.index_zmultiples, Int.natAbs_natCast]

end HaarIndex

open HaarIndex in
/-- A finite encoding obtained by quotienting by the joint mass and Haar lattice. -/
theorem tree_group (d : ℕ) (F : Finset (Leaf d)) (hF : F.Nonempty) :
    ∃ e : Enc (Node d), Fintype.card e.G * 2 ^ d = 2 ^ (Fintype.card (Node d)) * F.card ∧
      ∀ w : Node d → ℤ, e.eval w = 0 →
        ∃ c : Leaf d → ℤ, (∑ p ∈ F, c p) = 0 ∧ haar d c = w := by
  classical
  let S := ((mass F).prod (haarHom d)).range
  have hindex : S.index * 2 ^ d = 2 ^ Fintype.card (Node d) * F.card := by
    change ((mass F).prod (haarHom d)).range.index * _ = _
    rw [mass_haar_index, Nat.mul_assoc, haar_index, Nat.mul_comm]
  have hn : S.index ≠ 0 := by
    have h := mul_ne_zero (pow_ne_zero (Fintype.card (Node d)) (by decide : (2 : ℕ) ≠ 0))
      (Finset.card_ne_zero.mpr hF)
    rw [← hindex] at h
    exact (mul_ne_zero_iff.mp h).1
  let : Fintype ((ℤ × (Node d → ℤ)) ⧸ S) := AddSubgroup.fintypeOfIndexNeZero hn
  let q := (QuotientAddGroup.mk' S).comp (AddMonoidHom.inr ℤ (Node d → ℤ))
  let e : Enc (Node d) := { G := (ℤ × (Node d → ℤ)) ⧸ S, g := fun i => q (Pi.single i 1) }
  refine ⟨e, ?_, ?_⟩
  · change Fintype.card ((ℤ × (Node d → ℤ)) ⧸ S) * _ = _
    rw [← Nat.card_eq_fintype_card]
    exact hindex
  · intro w hw
    have hdelta : (∑ i, w i • (Pi.single i (1 : ℤ) : Node d → ℤ)) = w := by
      simp [← Pi.single_smul', Finset.univ_sum_single]
    have hq : q w = 0 := by
      change (∑ i, w i • q (Pi.single i 1)) = 0 at hw
      rw [← hdelta, map_sum]
      simpa only [map_zsmul] using hw
    have hm : (0, w) ∈ S := (QuotientAddGroup.eq_zero_iff _).mp hq
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, congrArg Prod.fst hc, congrArg Prod.snd hc⟩

end DSS
