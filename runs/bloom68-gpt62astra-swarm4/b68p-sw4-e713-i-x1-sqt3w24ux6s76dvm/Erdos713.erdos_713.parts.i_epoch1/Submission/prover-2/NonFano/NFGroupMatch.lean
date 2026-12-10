import Submission.NonFano.FanoDefs

/-! Hamming estimates and composition of the partial row matchings. -/
namespace NonFano.GroupRounding
open Finset

abbrev P (N : ℕ) := Equiv.Perm (Fin N)
abbrev Row {N : ℕ} (T : NearSystem N) := ↥T.rows

variable {N : ℕ}

lemma hd_self (a : P N) : hdist a a = 0 := by classical simp [hdist]

lemma hd_symm (a b : P N) : hdist a b = hdist b a := by
  classical
  unfold hdist
  exact card_equiv (Equiv.refl _) fun i => by simp only [mem_filter, mem_univ, true_and]; exact ne_comm

lemma hd_triangle (a b c : P N) : hdist a c ≤ hdist a b + hdist b c := by
  classical
  unfold hdist
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  by_cases h : a i = b i
  · exact Or.inr (h ▸ hi)
  · exact Or.inl h

lemma hd_left (t a b : P N) : hdist (t * a) (t * b) = hdist a b := by
  classical simp [hdist, Equiv.Perm.mul_apply, t.injective.eq_iff]

lemma hd_right (a b t : P N) : hdist (a * t) (b * t) = hdist a b := by
  classical
  unfold hdist
  exact card_equiv t fun i => by simp only [mem_filter, mem_univ, true_and]; rfl

/-- A radius in thousandths of the number of columns. -/
def Near (r : ℕ) (a b : P N) : Prop := 1000 * hdist a b ≤ r * N

namespace Near
variable {a b c d : P N} {r s : ℕ}

protected lemma refl (r : ℕ) (a : P N) : Near r a a := by simp [Near, hd_self]

protected lemma symm (h : Near r a b) : Near r b a := by rwa [Near, hd_symm]

protected lemma mono (h : Near r a b) (hrs : r ≤ s) : Near s a b :=
  h.trans (Nat.mul_le_mul_right N hrs)

protected lemma trans (h : Near r a b) (h' : Near s b c) : Near (r+s) a c := by
  unfold Near at *
  rw [Nat.add_mul]
  have := hd_triangle a b c
  omega

protected lemma left (h : Near r a b) (t : P N) : Near r (t*a) (t*b) := by
  rwa [Near, hd_left]

protected lemma right (h : Near r a b) (t : P N) : Near r (a*t) (b*t) := by
  rwa [Near, hd_right]

lemma cancel_right {t : P N} (h : Near r (a*t) (b*t)) : Near r a b := by
  rwa [Near, hd_right] at h

protected lemma mul (hab : Near r a b) (hcd : Near s c d) : Near (r+s) (a*c) (b*d) :=
  (hab.right c).trans (hcd.left b)

protected lemma inv (h : Near r a b) : Near r a⁻¹ b⁻¹ := by
  simpa [mul_assoc] using ((h.symm.left a⁻¹).right b⁻¹)

end Near

/-- Complete the injective part of a matching arbitrarily to a permutation `p`.
Only its values on `S` are used. Its two budgets count hundredths (domain loss)
and thousandths (Hamming error), both relative to `N`, not to the number of rows. -/
def Matches (T : NearSystem N) (r : ℕ) (w : P N) : Prop :=
  ∃ (p : Equiv.Perm (Row T)) (S : Finset (Row T)),
    100*N ≤ 100*S.card + r*N ∧ ∀ x ∈ S, Near r (w*x.val) (p x).val

variable {T : NearSystem N}

lemma row_card : Fintype.card (Row T) = T.rows.card := Fintype.card_coe _

lemma match_row (x : Row T) : Matches T 1 x.val := by
  classical
  obtain ⟨S,j,hS,hsz,hj,hm⟩ := T.mul x.property
  let f : ↥S → Row T := fun y => ⟨y.val, hS y.property⟩
  let g : ↥S → Row T := fun y => ⟨j y.val, (hm y.property).1⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : Row T => z.val) h)
  have hg : Function.Injective g := fun u v h =>
    Subtype.ext (hj u.property v.property (congrArg Subtype.val h))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨p, univ.map ⟨f, hf⟩, ?_, ?_⟩
  · simp only [card_map, card_univ, Fintype.card_coe, one_mul]
    omega
  · intro y hy
    obtain ⟨u,_,rfl⟩ := mem_map.mp hy
    change Near 1 (x.val * u.val) (p (f u)).val
    rw [hp]
    simpa [Near, g] using (hm u.property).2

namespace Matches
variable {r s : ℕ} {u v : P N}

protected lemma mono (h : Matches T r u) (hrs : r ≤ s) : Matches T s u := by
  obtain ⟨p,S,hS,hp⟩ := h
  exact ⟨p,S,hS.trans (Nat.add_le_add_left (Nat.mul_le_mul_right N hrs) _),
    fun x hx => (hp x hx).mono hrs⟩

protected lemma inv (h : Matches T r u) : Matches T r u⁻¹ := by
  obtain ⟨p,S,hS,hp⟩ := h
  refine ⟨p.symm, S.map p.toEmbedding, by simpa using hS, ?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  simpa [mul_assoc] using ((hp x hx).symm.left u⁻¹)

protected lemma mul (hu : Matches T r u) (hv : Matches T s v) : Matches T (r+s) (u*v) := by
  classical
  obtain ⟨p,A,hA,hp⟩ := hu
  obtain ⟨q,B,hB,hq⟩ := hv
  let C := A.map q.symm.toEmbedding
  refine ⟨p*q, B ∩ C, ?_, ?_⟩
  · have hc : C.card = A.card := card_map _
    have hi := card_union_add_card_inter B C
    have hU := (B ∪ C).card_le_univ.trans (row_card.trans_le T.low)
    rw [Nat.add_mul]
    omega
  · intro x hx
    obtain ⟨hxb,hxc⟩ := mem_inter.mp hx
    have hxq : q x ∈ A := mem_map_equiv.mp hxc
    simpa only [mul_assoc, Nat.add_comm s r, Equiv.Perm.mul_apply] using
      ((hq x hxb).left u).trans (hp (q x) hxq)

end Matches

lemma match_one (T : NearSystem N) : Matches T 1 1 := by
  refine ⟨1, univ, ?_, fun x _ => ?_⟩
  · simp only [card_univ, row_card, one_mul]
    have := T.high
    omega
  · simpa using Near.refl 1 x.val

/-- For a nonempty word, both budgets grow at most linearly in its length.
In particular the domain for length at most six has size at least `0.94 N`. -/
lemma match_word (w : List (P N)) (hne : w ≠ [])
    (hw : ∀ a ∈ w, a ∈ T.rows ∨ a⁻¹ ∈ T.rows) : Matches T w.length w.prod := by
  induction w with
  | nil => contradiction
  | cons a t ih =>
    have ha : Matches T 1 a := by
      rcases hw a (by simp) with h | h
      · exact match_row ⟨a,h⟩
      · simpa using (match_row (T := T) ⟨a⁻¹,h⟩).inv
    by_cases ht : t = []
    · simpa [ht] using ha
    · simpa [Nat.add_comm] using ha.mul (ih ht fun b hb => hw _ (List.mem_cons_of_mem _ hb))

/-- The quotient domain: all permutations with the estimates for a word of length two. -/
abbrev Model (T : NearSystem N) := {u : P N // Matches T 2 u}

lemma sep_eq (hN : 0 < N) {a b : Row T} (h : Near 504 a.val b.val) : a = b := by
  apply Subtype.ext
  by_contra hn
  have := T.sep a.property b.property hn
  unfold Near at h
  omega

/-- On the quotient domain a distance at most one half is at most four thousandths. -/
lemma gap (hN : 0 < N) {u v : Model T} (h : Near 500 u.val v.val) : Near 4 u.val v.val := by
  classical
  obtain ⟨p,A,hA,hp⟩ := u.property
  obtain ⟨q,B,hB,hq⟩ := v.property
  have hi := card_union_add_card_inter A B
  have hU := (A ∪ B).card_le_univ.trans (row_card.trans_le T.low)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  have h1 := hp x (mem_inter.mp hx).1
  have h2 := hq x (mem_inter.mp hx).2
  have he : p x = q x := sep_eq hN ((h1.symm.trans (h.right x.val)).trans h2)
  rw [← he] at h2
  exact Near.cancel_right (h1.trans h2.symm)

/-- Rounding a product: from one matched pair for `uv`, take `k h⁻¹`,
itself a two-letter word, as the new representative. -/
lemma exists_round (hN : 0 < N) (u v : Model T) :
    ∃ d : Model T, Near 4 d.val (u.val*v.val) := by
  obtain ⟨p,S,hS,hp⟩ := u.property.mul v.property
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  refine ⟨⟨(p x).val * x.val⁻¹, (match_row (p x)).mul (match_row x).inv⟩, ?_⟩
  simpa [mul_assoc] using ((hp x hx).symm.right x.val⁻¹)

end NonFano.GroupRounding
