import Submission.Router

/-! # Fresh paths and alternating chains

A forbidden set only constrains the *interior* of a link. In particular it is safe to
reserve all the branch vertices, even when an endpoint is one of those vertices.
-/

namespace E571.HeavyPath

open Finset

variable {V : Type*} {G : SimpleGraph V} {l r j M : ℕ} {x y : V}

/-- A path with endpoints prescribed and interior avoiding `F`. -/
def Link (G : SimpleGraph V) (n : ℕ) (x y : V) (F : Finset V) (p : PFrame V n) : Prop :=
  IsSP G p ∧ p 0 = x ∧ p (Fin.last n) = y ∧ ∀ s, Internal s → p s ∉ F

/-- One forbidden vertex can block at most one member of the packing. -/
theorem fresh_link (H : RichPair G j M x y) (F : Finset V) (hFM : F.card < M) :
    ∃ p, Link G j x y F p := by
  classical
  obtain ⟨p, hp, hsep⟩ := H
  suffices h : ∃ u, ∀ s, Internal s → p u s ∉ F by
    obtain ⟨u, hu⟩ := h
    exact ⟨p u, (hp u).1, (hp u).2.1, (hp u).2.2, hu⟩
  by_contra! bad
  choose s hs hmem using bad
  let f (u : Fin M) : F := ⟨p u (s u), hmem u⟩
  obtain ⟨u,v,huv,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hFM)
  exact hsep u v huv _ _ (hs u) (hs v) (congrArg Subtype.val h)

/-- Reverse a path without changing its length. -/
def reverse (p : PFrame V l) : PFrame V l := fun d => p d.rev

theorem good_reverse {p : PFrame V l} (hp : IsSP G p) : IsSP G (reverse p) := by
  refine ⟨hp.1.comp Fin.rev_injective, fun s => ?_⟩
  simpa [reverse, Fin.rev_castSucc, Fin.rev_succ] using (hp.2 s.rev).symm

theorem link_reverse {F : Finset V} {p : PFrame V l} (hp : Link G l x y F p) :
    Link G l y x F (reverse p) := by
  refine ⟨good_reverse hp.1, by simpa [reverse] using hp.2.2.1,
    by simpa [reverse] using hp.2.1, fun s hs => hp.2.2.2 s.rev ?_⟩
  simp only [Internal, Fin.val_rev] at hs ⊢
  omega

/-- Concatenate two frames, representing the junction by the first position of `q`. -/
def join (p : PFrame V l) (q : PFrame V r) : PFrame V (l+r) := fun u =>
  if h : u.val < l then p ⟨u.val, by omega⟩ else q ⟨u.val-l, by have := u.isLt; omega⟩

variable (p : PFrame V l) (q : PFrame V r)

private theorem join_left (matchPt : p (Fin.last l) = q 0) (u : Fin (l+r+1)) (hu : u.val ≤ l) :
    join p q u = p ⟨u.val, by omega⟩ := by
  by_cases h : u.val < l
  · simp [join, h]
  · have he : u.val = l := by omega
    simpa [join, h, he, Fin.last] using matchPt.symm

private theorem join_right (u : Fin (l+r+1)) (hu : l ≤ u.val) :
    join p q u = q ⟨u.val-l, by have := u.isLt; omega⟩ := by
  simp [join, Nat.not_lt.mpr hu]

theorem join_zero (matchPt : p (Fin.last l) = q 0) : join p q 0 = p 0 :=
  join_left p q matchPt _ (Nat.zero_le _)

theorem join_last : join p q (Fin.last (l+r)) = q (Fin.last r) := by
  rw [join_right p q _ (by simp)]
  congr 1
  apply Fin.ext
  simp

/-- Every internal position is either internal to the first piece or in the second piece
strictly before its end (possibly the junction). This remains true if `r = 0`. -/
theorem join_cases {u : Fin (l+r+1)} (hu : Internal u) :
    (∃ s, Internal s ∧ join p q u = p s) ∨
      ∃ t : Fin (r+1), t.val < r ∧ join p q u = q t := by
  obtain ⟨h₁,h₂⟩ := hu
  by_cases h : u.val < l
  · exact Or.inl ⟨⟨u.val, by omega⟩, ⟨h₁,h⟩, dif_pos h⟩
  · exact Or.inr ⟨⟨u.val-l, by omega⟩, by dsimp; omega, dif_neg h⟩

theorem good_join (hp : IsSP G p) (hq : IsSP G q) (matchPt : p (Fin.last l) = q 0)
    (apart : ∀ s : Fin (l+1), s.val < l → ∀ t, p s ≠ q t) : IsSP G (join p q) := by
  constructor
  · intro u v h
    by_cases hu : u.val < l <;> by_cases hv : v.val < l <;>
      simp only [join, hu, hv, ↓reduceDIte] at h
    · exact Fin.ext (congrArg (Fin.val (n := l+1)) (hp.1 h))
    · exact (apart _ hu _ h).elim
    · exact (apart _ hv _ h.symm).elim
    · have eqv := congrArg Fin.val (hq.1 h)
      apply Fin.ext
      dsimp at eqv
      omega
  · intro u
    by_cases hu : u.val < l
    · rw [join_left p q matchPt _ (show u.val ≤ l by omega),
          join_left p q matchPt _ (show u.val+1 ≤ l by omega)]
      exact hp.2 ⟨u.val,hu⟩
    · rw [join_right p q _ (show l ≤ u.val by omega),
          join_right p q _ (show l ≤ u.val+1 by omega)]
      let t : Fin r := ⟨u.val-l, by have := u.isLt; omega⟩
      convert hq.2 t using 2
      · rfl
      · exact Fin.ext (show u.val+1-l = (u.val-l)+1 by omega)

/-- All vertices of a frame, used as the next step's reserved set. -/
noncomputable def verts {n : ℕ} (f : PFrame V n) : Finset V := by classical exact univ.image f

theorem mem_verts {n : ℕ} (f : PFrame V n) (s) : f s ∈ verts f := by
  classical exact mem_image_of_mem _ (mem_univ s)

theorem card_verts {n : ℕ} (f : PFrame V n) : (verts f).card ≤ n+1 := by
  classical simpa [verts] using (card_image_le (s := univ) (f := f))

/-- The initial side for an `h`-segment chain ending on the `Y` side. -/
def side (X Y : Finset V) (h : ℕ) : Finset V := if h % 2 = 1 then X else Y

/-- An alternating chain of `h` heavy segments, avoiding the reserved set `F`.
Each step may reserve all `j+1` vertices of its path for the recursion. -/
theorem alternating {X Y : Finset V} {B : ℕ} (hX : B ≤ X.card) (hY : B ≤ Y.card)
    (hM : B ≤ M) (rich : ∀ a ∈ X, ∀ b ∈ Y, RichPair G j M a b)
    (h : ℕ) (hh : 1 ≤ h) (x y : V) (hx : x ∈ side X Y h) (hy : y ∈ Y)
    (hne : x ≠ y) (F : Finset V) (budget : F.card + h*(j+3) ≤ B) :
    ∃ p, Link G (h*j) x y F p := by
  classical
  induction h generalizing x F with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_mul] at budget
    by_cases hn : n = 0
    · subst n
      have ha : x ∈ X := by simpa [side] using hx
      change ∃ p, Link G (1*j) x y F p
      rw [Nat.one_mul]
      exact fresh_link (rich _ ha _ hy) F (by omega)
    have hn1 : 1 ≤ n := by omega
    let U := insert x (insert y F)
    have hU : U.card < B := by
      have h1 := card_insert_le y F
      have h2 := card_insert_le x (insert y F)
      dsimp [U]
      omega
    have hside : B ≤ (side X Y n).card := by unfold side; split <;> assumption
    obtain ⟨z, hzSide, hzU⟩ := exists_mem_notMem_of_card_lt_card (hU.trans_le hside)
    have hzF : z ∉ F := fun hm => hzU (mem_insert_of_mem (mem_insert_of_mem hm))
    have hzy : z ≠ y := fun he => hzU (he ▸ mem_insert_of_mem (mem_insert_self ..))
    have first : ∃ v, Link G j x z U v := by
      by_cases hs : n % 2 = 1
      · have hs' : (n+1) % 2 ≠ 1 := by omega
        obtain ⟨v,hv⟩ := fresh_link (rich z (by simpa [side, hs] using hzSide) x
          (by simpa [side, hs'] using hx)) U (hU.trans_le hM)
        exact ⟨_, link_reverse hv⟩
      · have hs' : (n+1) % 2 = 1 := by omega
        exact fresh_link (rich x (by simpa [side, hs'] using hx) z
          (by simpa [side, hs] using hzSide)) U (hU.trans_le hM)
    obtain ⟨v,hv⟩ := first
    let F' := F ∪ verts v
    have budget' : F'.card + n*(j+3) ≤ B := by
      have h1 := card_union_le F (verts v)
      have h2 := card_verts v
      dsimp [F']
      omega
    obtain ⟨q,hq⟩ := ih hn1 z hzSide hzy F' budget'
    have matchPt : v (Fin.last j) = q 0 := hv.2.2.1.trans hq.2.1.symm
    have apart (s : Fin (j+1)) (hs : s.val < j) (t) : v s ≠ q t := by
      intro eq
      by_cases ht0 : t = 0
      · subst t
        have hval := congrArg Fin.val (hv.1.1 (eq.trans matchPt.symm))
        simp only [Fin.val_last] at hval
        omega
      by_cases htL : t = Fin.last (n*j)
      · subst t
        have he : v s = y := eq.trans hq.2.2.1
        by_cases hs0 : s = 0
        · subst s; exact hne (hv.2.1.symm.trans he)
        · apply hv.2.2.2 s ⟨?_,hs⟩ (he ▸ mem_insert_of_mem (mem_insert_self ..))
          exact Nat.pos_of_ne_zero (fun h0 => hs0 (Fin.ext h0))
      have hit : Internal t := by
        have ht := t.isLt
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at ht0 htL
        exact ⟨by omega, by omega⟩
      exact hq.2.2.2 t hit (eq ▸ mem_union_right F (mem_verts v s))
    rw [Nat.succ_mul, Nat.add_comm]
    refine ⟨join v q, good_join v q hv.1 hq.1 matchPt apart,
      (join_zero v q matchPt).trans hv.2.1, (join_last v q).trans hq.2.2.1, ?_⟩
    intro u hu hm
    rcases join_cases v q hu with ⟨s,hs,eq⟩ | ⟨t,ht,eq⟩
    · exact hv.2.2.2 s hs (mem_insert_of_mem (mem_insert_of_mem (eq ▸ hm)))
    · by_cases ht0 : t = 0
      · subst t; exact hzF (eq.trans hq.2.1 ▸ hm)
      · exact hq.2.2.2 t ⟨Nat.pos_of_ne_zero (fun h0 => ht0 (Fin.ext h0)), ht⟩
          (mem_union_left _ (eq ▸ hm))

/-- Interior-disjointness of two frames (their ends need not be distinct). -/
def Separate {n n' : ℕ} (p : PFrame V n) (q : PFrame V n') : Prop :=
  ∀ s t, Internal s → Internal t → p s ≠ q t

theorem Separate.symm {n n' : ℕ} {p : PFrame V n} {q : PFrame V n'}
    (h : Separate p q) : Separate q p := fun s t hs ht => (h t s ht hs).symm

/-- Pack a finite family of fresh links. Previously used *whole* frames can be reserved
when selecting the next interior, even when different links share endpoints. -/
theorem pack {E : Type*} [Fintype E] {n : ℕ} (x y : E → V) (F : Finset V)
    (fresh : ∀ e (U : Finset V), U.card ≤ F.card + Fintype.card E * (n+1) →
      ∃ p, Link G n (x e) (y e) U p) :
    ∃ f : E → PFrame V n, (∀ e, Link G n (x e) (y e) F (f e)) ∧
      ∀ e e', e ≠ e' → Separate (f e) (f e') := by
  classical
  suffices aux : ∀ T : Finset E, ∃ f : E → PFrame V n,
      (∀ e ∈ T, Link G n (x e) (y e) F (f e)) ∧
      ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → Separate (f e) (f e') by
    simpa using aux univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨fun e _ => x e, by simp⟩
  | @insert e T he ih =>
    obtain ⟨f,hf,hs⟩ := ih
    let U := F ∪ T.biUnion (fun a => verts (f a))
    have budget : U.card ≤ F.card + Fintype.card E * (n+1) := calc
      _ ≤ _ := card_union_le ..
      _ ≤ F.card + T.card * (n+1) := Nat.add_le_add_left
        (card_biUnion_le_card_mul _ _ _ fun a _ => card_verts (f a)) _
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ T.card_le_univ) _
    obtain ⟨p,hp⟩ := fresh e U budget
    have hl : Link G n (x e) (y e) F p :=
      ⟨hp.1, hp.2.1, hp.2.2.1, fun s hsi hm => hp.2.2.2 s hsi (mem_union_left _ hm)⟩
    have hnew (a) (ha : a ∈ T) : Separate p (f a) := by
      intro s t hsi _ eq
      apply hp.2.2.2 s hsi
      rw [eq]
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_verts _ t⟩)
    let g := Function.update f e p
    refine ⟨g, ?_, ?_⟩
    · intro a ha
      by_cases hae : a = e
      · subst a; simpa [g] using hl
      · simpa [g, hae] using hf a (mem_of_mem_insert_of_ne ha hae)
    · intro a ha b hb hab
      by_cases hae : a = e
      · subst a
        simpa [g, Ne.symm hab] using hnew b (mem_of_mem_insert_of_ne hb (Ne.symm hab))
      by_cases hbe : b = e
      · subst b
        simpa [g, hae] using (hnew a (mem_of_mem_insert_of_ne ha hae)).symm
      simpa [g, hae, hbe] using
        hs a (mem_of_mem_insert_of_ne ha hae) b (mem_of_mem_insert_of_ne hb hbe) hab

end E571.HeavyPath
