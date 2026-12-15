import Submission.Transfer

/-!
# The reverse reduction

A local prediction formulation of the finite Erdős–Hajnal problem, without a
forbidden pattern in the statement. For the reverse direction we double each
vertex and add a marker distinguishing its two copies.
-/

namespace Erdos61

open SimpleGraph Function Finset Obstruction

variable {V X : Type}

/-- Some bit in any sufficiently complicated sample can be determined from at most
`m` other bits of the row, when the question concerns a fixed external vertex. -/
def LocalRead (G : SimpleGraph V) (m d : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] (f : X ↪ V) (y : V), (∀ x, f x ≠ y) →
    size (G.comap f) ^ d < Fintype.card X →
    ∃ x, Certified G (univ.map f) m (f x) y

lemma SignalBound.localRead [Finite V] {G : SimpleGraph V} {m d : ℕ}
    (h : SignalBound G m d) : LocalRead G m d := by
  classical
  intro X _ f y hy hk
  by_contra! hn
  let T := univ.map f
  have hT : ∀ t : T, ∃ x, f x = t.val := by
    intro t
    obtain ⟨x,_,hx⟩ := mem_map.mp t.property
    exact ⟨x,hx⟩
  choose g hg using hT
  have hi : Injective g := by
    intro t s hts
    exact Subtype.ext ((hg t).symm.trans ((congrArg f hts).trans (hg s)))
  let u := Embedding.subtype (· ∈ T)
  have he : G.comap u = (G.comap f).comap (⟨g,hi⟩ : T ↪ X) := by
    ext i j
    change G.Adj i.val j.val ↔ G.Adj (f (g i)) (f (g j))
    rw [hg,hg]
  have hl := h T y T (Subset.refl _) (by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_map.mp hz
    exact ⟨hy x,hn x⟩)
  change #T ≤ size (G.comap u) ^ d at hl
  rw [he,show #T = Fintype.card X by simp [T]] at hl
  exact (not_lt_of_ge (hl.trans (Nat.pow_le_pow_left (size_pull _ _) _))) hk

private def pairedRelation (P : SimpleGraph X) : Option (X × Bool) → Option (X × Bool) → Prop
  | none, none => False
  | some (_,b), none | none, some (_,b) => b = true
  | some (i,_), some (j,_) => P.Adj i j

def paired (P : SimpleGraph X) : SimpleGraph (Option (X × Bool)) where
  Adj := pairedRelation P
  symm := ⟨by
    rintro (_|⟨i,b⟩) (_|⟨j,c⟩) h <;> simp only [pairedRelation] at h ⊢ <;>
      first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_|⟨i,b⟩) <;> simp [pairedRelation]⟩

lemma LocalRead.blocks {G : SimpleGraph V} {m d : ℕ} (h : LocalRead G m d)
    [Fintype X] (P : SimpleGraph X) (hp : size P ^ d < Fintype.card X) :
    ¬Contains G (paired P) := by
  classical
  rintro ⟨f,hf⟩
  have hcolor (i j) : G.Adj (f i) (f j) ↔ pairedRelation P i j := by
    change (G.comap f).Adj i j ↔ (paired P).Adj i j
    rw [hf]
  let a : X ↪ V := ⟨fun x => f (some (x,false)),fun x y hxy => by
    have ht := f.injective hxy
    simpa using ht⟩
  have hy (x) : a x ≠ f none := f.injective.ne (by simp)
  have he : G.comap a = P := by
    ext x y
    exact hcolor (some (x,false)) (some (y,false))
  obtain ⟨x,S,hS,_,_,_,hc⟩ := h a (f none) hy (by rwa [he])
  let z := some (x,true)
  have hz : f z ∉ S := by
    intro h'
    obtain ⟨w,_,hw⟩ := mem_map.mp (hS h')
    have ht : some (w,false) = z := f.injective hw
    simp [z] at ht
  have he' := hc (f z) (f.injective.ne (by simp [z])) hz (by
    intro v hv
    obtain ⟨w,_,rfl⟩ := mem_map.mp (hS hv)
    exact (hcolor z (some (w,false))).trans (hcolor (some (x,false)) (some (w,false))).symm)
  have hh := he'.mp ((hcolor z none).mpr rfl)
  exact Bool.false_ne_true ((hcolor (some (x,false)) none).mp hh)

/-- The entire conjecture is equivalent to a polynomial bound for the graphs satisfying
`LocalRead`, for each fixed pair of parameters. -/
theorem finiteBound_iff_localRead :
    (∀ {X : Type} [Fintype X] (A : SimpleGraph X), FiniteBound A) ↔
    (∀ m d : ℕ, ∃ b : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      LocalRead G m d → Fintype.card V ≤ size G ^ b) := by
  constructor
  · intro hf m d
    by_cases h : ∃ (X : Type) (_ : Fintype X) (P : SimpleGraph X),
        size P ^ d < Fintype.card X
    · obtain ⟨X,hX,P,hp⟩ := h
      obtain ⟨b,_,hb⟩ := (hf (paired P)).bound
      refine ⟨b,?_⟩
      intro V _ G hG
      by_cases hv : 2 ≤ Fintype.card V
      · exact (hb V hv G (hG.blocks P hp)).trans
          (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
      · exact le_trans (by omega : Fintype.card V ≤ 1) (Nat.one_le_pow _ _ (by
          have := size_ge G; omega))
    · exact ⟨d, fun {V} _ G _ => not_lt.mp fun he => h ⟨V,inferInstance,G,he⟩⟩
  · intro hb X _ A
    by_contra hn
    obtain ⟨m,d,hm⟩ := signals_of_failure hn
    obtain ⟨b,hd⟩ := hb m d
    obtain ⟨V,_,G,_,hg,h⟩ := hm b
    exact (not_lt_of_ge (hd G (h (Embedding.refl V)).localRead)) hg

end Erdos61
