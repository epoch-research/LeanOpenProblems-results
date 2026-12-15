import Submission.Bright
/-! # Completing the bounded orthogonal frame -/
noncomputable section
namespace Erdos1083
open Module
variable {K I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype I]
    {F : Subfield K} {B : LinearMap.BilinForm K (I → K)} {W : Plane I K}
    {z : I → K} {a c : ℕ}

namespace FramePrep
omit [Fintype I]

variable {X Y : Type} {U : Plane I K} {x : I → K} {s : K}

open scoped Classical in
/-- A family of vectors with Gram matrix `s` times the identity. -/
structure Signed (F : Subfield K) (B : LinearMap.BilinForm K (I → K)) (W : Plane I K)
    (s : K) (v : X → I → K) : Prop where
  mem : ∀ i, v i ∈ W
  overF : ∀ i, Over F (v i)
  gram : ∀ i j, B (v i) (v j) = if i = j then s else 0

section
omit [LinearOrder K] [IsStrictOrderedRing K]

lemma Signed.mono {v : X → I → K} (h : Signed F B U s v) (hu : U ≤ W) :
    Signed F B W s v := ⟨fun i => hu (h.mem i), h.overF, h.gram⟩

/-- Extend the paired part of a family. -/
def pushL (x : I → K) (v : X ⊕ Y → I → K) : Option X ⊕ Y → I → K
  | .inl none => x
  | .inl (some i) => v (.inl i)
  | .inr i => v (.inr i)

/-- Extend the unpaired part of a family. -/
def pushR (x : I → K) (v : X ⊕ Y → I → K) : X ⊕ Option Y → I → K
  | .inl i => v (.inl i)
  | .inr none => x
  | .inr (some i) => v (.inr i)

lemma Signed.addLeft {v : X ⊕ Y → I → K} (h : Signed F B U s v)
    (hs : B.IsSymm) (hu : U ≤ W) (hx : x ∈ W) (ho : Over F x)
    (ha : x ∈ ann B U) (hn : B x x = s) : Signed F B W s (pushL x v) := by
  classical
  have hm i := hu (h.mem i)
  have hl i := mem_ann.mp ha _ (h.mem i)
  have hr i := hs.eq_iff.mp (hl i)
  constructor
  · simp [Sum.forall, Option.forall, pushL, hx, hm]
  · simp [Sum.forall, Option.forall, pushL, ho, h.overF]
  · simp [Sum.forall, Option.forall, pushL, hn, hl, hr, h.gram]

lemma Signed.addRight {v : X ⊕ Y → I → K} (h : Signed F B U s v)
    (hs : B.IsSymm) (hu : U ≤ W) (hx : x ∈ W) (ho : Over F x)
    (ha : x ∈ ann B U) (hn : B x x = s) : Signed F B W s (pushR x v) := by
  classical
  have hm i := hu (h.mem i)
  have hl i := mem_ann.mp ha _ (h.mem i)
  have hr i := hs.eq_iff.mp (hl i)
  constructor
  · simp [Sum.forall, Option.forall, pushR, hx, hm]
  · simp [Sum.forall, Option.forall, pushR, ho, h.overF]
  · simp [Sum.forall, Option.forall, pushR, hn, hl, hr, h.gram]

end

/-- The common summand `J` records the pairs formed by `Steps.pair`. The remaining
positive and negative vectors, indexed by `P` and `Q`, are individually bounded. -/
structure Partial (F : Subfield K) (B : LinearMap.BilinForm K (I → K)) (W : Plane I K)
    (z : I → K) where
  J : Type
  P : Type
  Q : Type
  [jfin : Fintype J]
  [pfin : Fintype P]
  [qfin : Fintype Q]
  e : J ⊕ P → I → K
  f : J ⊕ Q → I → K
  pos : Signed F B W 1 e
  neg : Signed F B W (-1) f
  cross : ∀ i j, B (e i) (f j) = 0
  bound : ∀ i, StdBound ((B z (e (.inl i)))^2 - (B z (f (.inl i)))^2)
  ep : ∀ i, StdBound (B z (e (.inr i)))
  fq : ∀ i, StdBound (B z (f (.inr i)))
  size : Fintype.card (J ⊕ P) + Fintype.card (J ⊕ Q) = finrank K W

attribute [local instance] Partial.jfin Partial.pfin Partial.qfin

omit [IsStrictOrderedRing K] in
lemma build (h : Steps F B z W) (hs : B.IsSymm) : Nonempty (Partial F B W z) := by
  induction h with
  | nil =>
    refine ⟨{ J := Empty, P := Empty, Q := Empty
              e := isEmptyElim, f := isEmptyElim
              pos := ⟨?_, ?_, ?_⟩, neg := ⟨?_, ?_, ?_⟩
              cross := ?_, bound := ?_, ep := ?_, fq := ?_, size := ?_ }⟩ <;> simp
  | @one W U x hu dim hx ho ha hn hb _ ih =>
    obtain ⟨d⟩ := ih
    have hsize := d.size
    simp only [Fintype.card_sum] at hsize
    rcases hn with hn | hn
    · refine ⟨{ J := d.J, P := Option d.P, Q := d.Q
                e := pushR x d.e, f := d.f
                pos := d.pos.addRight hs hu hx ho ha hn, neg := d.neg.mono hu
                cross := ?_, bound := d.bound, ep := ?_, fq := d.fq, size := ?_ }⟩
      · have hl i := mem_ann.mp ha _ (d.neg.mem i)
        simp [Sum.forall, Option.forall, pushR, d.cross, hl]
      · rintro (_ | i)
        · exact hb
        · exact d.ep i
      · simp only [Fintype.card_sum, Fintype.card_option]
        omega
    · refine ⟨{ J := d.J, P := d.P, Q := Option d.Q
                e := d.e, f := pushR x d.f
                pos := d.pos.mono hu, neg := d.neg.addRight hs hu hx ho ha hn
                cross := ?_, bound := d.bound, ep := d.ep, fq := ?_, size := ?_ }⟩
      · have hr i := hs.eq_iff.mp (mem_ann.mp ha _ (d.pos.mem i))
        simp [Sum.forall, Option.forall, pushR, d.cross, hr]
      · rintro (_ | i)
        · exact hb
        · exact d.fq i
      · simp only [Fintype.card_sum, Fintype.card_option]
        omega
  | @pair W U x y hu dim hx hy hox hoy hax hay hxx hyy hxy hb _ ih =>
    obtain ⟨d⟩ := ih
    refine ⟨{ J := Option d.J, P := d.P, Q := d.Q
              e := pushL x d.e, f := pushL y d.f
              pos := d.pos.addLeft hs hu hx hox hax hxx
              neg := d.neg.addLeft hs hu hy hoy hay hyy
              cross := ?_, bound := ?_, ep := d.ep, fq := d.fq, size := ?_ }⟩
    · have hl i := mem_ann.mp hax _ (d.neg.mem i)
      have hr i := hs.eq_iff.mp (mem_ann.mp hay _ (d.pos.mem i))
      simp [Sum.forall, Option.forall, pushL, hxy, hl, hr, d.cross]
    · rintro (_ | i)
      · exact hb
      · exact d.bound i
    · have hsize := d.size
      simp only [Fintype.card_sum, Fintype.card_option] at hsize ⊢
      omega

/-- The span has the expected dimension and its nonzero vectors have the same
sign as the diagonal entry. -/
lemma Signed.span [Fintype X] {v : X → I → K} (h : Signed F B W s v) (hs : s ≠ 0) :
    ∃ P : Plane I K, P ≤ W ∧ finrank K P = Fintype.card X ∧
      ∀ x ∈ P, x ≠ 0 → ∃ r : K, 0 < r ∧ B x x = r * s := by
  classical
  have li : LinearIndependent K v :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := B)
      (fun i j hij => (h.gram i j).trans (if_neg hij))
      (fun i => by rw [h.gram, if_pos rfl]; exact hs)
  refine ⟨Submodule.span K (Set.range v), Submodule.span_le.mpr ?_, finrank_span_eq_card li, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact h.mem i
  · intro x hx hne
    obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    refine ⟨∑ i, (u i)^2, ?_, ?_⟩
    · have hn : ∃ i, u i ≠ 0 := by
        by_contra! h0
        simp [h0] at hne
      obtain ⟨i, hi⟩ := hn
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    · rw [LinearMap.BilinForm.sum_left, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.sum_right]
      simp [h.gram, mul_ite, pow_two, mul_assoc]

lemma Partial.sizes (d : Partial F B W z) (hw : Bright B W a c) :
    Fintype.card (d.J ⊕ d.P) = a ∧ Fintype.card d.Q = Fintype.card d.P + c := by
  obtain ⟨P, hP, dp, hp⟩ := d.pos.span one_ne_zero
  obtain ⟨Q, hQ, dq, hq⟩ := d.neg.span (neg_ne_zero.mpr one_ne_zero)
  have hpos := hw.pos P hP (by
    intro x hx hne
    obtain ⟨r, hr, e⟩ := hp x hx hne
    rwa [e, mul_one])
  have hneg := hw.neg Q hQ (by
    intro x hx hne
    obtain ⟨r, hr, e⟩ := hq x hx hne
    rwa [e, mul_neg_one, neg_lt_zero])
  have hsize := d.size.trans hw.dim
  simp only [Fintype.card_sum] at dp dq hsize ⊢
  omega

/-- Match each remaining positive vector to a negative vector, leaving `c`
negative vectors as the tail. The old pairs keep their common `J` index. -/
lemma Partial.complete (d : Partial F B W z) (hw : Bright B W a c) :
    Nonempty (Frame F B W z a c) := by
  obtain ⟨hp, hq⟩ := d.sizes hw
  let j : Fin a ≃ d.J ⊕ d.P := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hp])
  let u : d.P ⊕ Fin c ≃ d.Q :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, hq])
  let k : (d.J ⊕ d.P) ⊕ Fin c ≃ d.J ⊕ d.Q :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) u)
  refine ⟨{
    e := fun i => d.e (j i)
    f := fun i => d.f (k (.inl (j i)))
    g := fun i => d.f (k (.inr i))
    em := fun _ => d.pos.mem _
    fm := fun _ => d.neg.mem _
    gm := fun _ => d.neg.mem _
    eo := fun _ => d.pos.overF _
    fo := fun _ => d.neg.overF _
    go := fun _ => d.neg.overF _
    ee := fun _ _ => by simp [d.pos.gram]
    ff := fun _ _ => by simp [d.neg.gram]
    gg := fun _ _ => by simp [d.neg.gram]
    ef := fun _ _ => d.cross _ _
    eg := fun _ _ => d.cross _ _
    fg := fun _ _ => by simp [d.neg.gram]
    bound := ?_
    tail := fun i => d.fq (u (.inr i)) }⟩
  intro i
  cases j i with
  | inl b => exact d.bound b
  | inr p => exact (d.ep p).sq.sub (d.fq (u (.inl p))).sq

end FramePrep

omit [Fintype I] in
lemma Steps.frame (h : Steps F B z W) (hs : B.IsSymm) (hw : Bright B W a c) :
    Nonempty (Frame F B W z a c) := by
  obtain ⟨d⟩ := FramePrep.build h hs
  exact d.complete hw
end Erdos1083
