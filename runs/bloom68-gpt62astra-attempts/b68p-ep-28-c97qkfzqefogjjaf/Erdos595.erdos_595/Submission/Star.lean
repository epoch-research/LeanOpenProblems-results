import Submission.CombSpec
import Submission.ER

/-!
# Homogeneous ternary stars from combs

Use increasing pairs in a large ordinal as splitting levels. Their forward shift
relation has, in every vertex coloring by the prescribed palette, a monochromatic
center with an ordered family of mutually nonadjacent leaves.
-/

namespace Erdos595Proof

universe u

/-- Increasing pairs, ordered lexicographically. -/
private abbrev Level (A : Type u) [LT A] := {p : A ×ₗ A // (ofLex p).1 < (ofLex p).2}

private def level {A : Type u} [LT A] {a b : A} (hab : a < b) : Level A :=
  ⟨toLex (a, b), hab⟩

private def Shift {A : Type u} [LT A] (i j : Level A) : Prop :=
  (ofLex i.val).2 = (ofLex j.val).1

private structure ShiftStar (U : Type u) [LinearOrder U] {A K : Type u} [LinearOrder A]
    (h : Level A → K) where
  center : Level A
  leaf : U → Level A
  color : K
  leaf_mono : StrictMono leaf
  before : ∀ t, center < leaf t
  center_color : h center = color
  leaf_color : ∀ t, h (leaf t) = color
  edge : ∀ t, Shift center (leaf t)
  nonedge : ∀ s t, ¬ Shift (leaf s) (leaf t)

/-- Add two initial points to `U`. A homogeneous copy for the pair coloring then
supplies a center `(a₀,a₁)` and leaves `(a₁,b)` as `b` ranges over the tail. -/
private theorem shift_source (U K : Type u) [LinearOrder U] [WellFoundedLT U] [Inhabited K] :
    ∃ A : Ordinal.{u}, ∀ h : Level A.ToType → K, Nonempty (ShiftStar U h) := by
  let Θ := WithBot (WithBot U)
  let p₀ : Θ := ⊥
  let p₁ : Θ := ((⊥ : WithBot U) : WithBot (WithBot U))
  let tail (b : U) : Θ := ((b : WithBot U) : WithBot (WithBot U))
  have h₀₁ : p₀ < p₁ := WithBot.bot_lt_coe _
  have htail (b : U) : p₁ < tail b := WithBot.coe_lt_coe.2 (WithBot.bot_lt_coe b)
  have hmono : StrictMono tail := WithBot.coe_strictMono.comp WithBot.coe_strictMono
  obtain ⟨A, hA⟩ := Erdos595ER.exists_pairs Θ K
  refine ⟨A, ?_⟩
  intro h
  let F (a b : A.ToType) : K := if hab : a < b then h (level hab) else default
  obtain ⟨e, k, he⟩ := hA F
  have same {r s : Θ} (hrs : r < s) : h (level (e.strictMono hrs)) = k := by
    simpa only [F, dif_pos (e.strictMono hrs)] using he r s hrs
  refine ⟨{ center := level (e.strictMono h₀₁)
            leaf := fun t => level (e.strictMono (htail t))
            color := k
            leaf_mono := ?_
            before := ?_
            center_color := same h₀₁
            leaf_color := fun t => same (htail t)
            edge := fun _ => rfl
            nonedge := ?_ }⟩
  · intro s t hst
    exact Prod.Lex.right _ (e.strictMono (hmono hst))
  · intro t
    exact Prod.Lex.left _ _ (e.strictMono h₀₁)
  · intro s t
    exact (e.strictMono (htail s)).ne'

/-- A well-ordered leaf space and a fixed ternary relation admitting an uncountable,
pair-homogeneous induced star for every list assignment. -/
theorem exists_starBase (HC : HasCombs.{u}) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (T : I → I → I → Prop),
      StarProperty T := by
  classical
  let U := (Cardinal.aleph.{u} 1).ord.ToType
  have : Uncountable U := Cardinal.aleph0_lt_mk_iff.mp (by
    dsimp only [U]
    rw [Cardinal.mk_ord_toType]
    exact Cardinal.aleph0_lt_aleph_one)
  have : NoMaxOrder U := Cardinal.noMaxOrder Cardinal.aleph0_lt_aleph_one.le
  let K := ULift.{u} (Set ℕ × Prop)
  obtain ⟨A, stars⟩ := shift_source U K
  obtain ⟨C⟩ := HC (Level A.ToType) K
  obtain ⟨lo, wf⟩ := exists_wellFoundedLT C.X
  refine ⟨C.X, lo, wf,
    fun a b c => ∃ i j, C.split i a b ∧ C.split j b c ∧ Shift i j, ?_⟩
  intro d
  let f (a b : C.X) : K := ⟨(d a b, a < b)⟩
  obtain ⟨x, z, _, hx⟩ := C.realize f
  obtain ⟨H⟩ := stars (fun i => f (x i) z)
  have pair {r s : Level A.ToType} (hrs : r < s) (hr : f (x r) z = H.color) :
      d (x r) (x s) = H.color.down.1 ∧ ((x r < x s) ↔ H.color.down.2) := by
    have he := (hx hrs).2.trans hr
    exact ⟨congrArg (fun k : K => k.down.1) he, Iff.of_eq (congrArg (fun k : K => k.down.2) he)⟩
  let g (t : U) := x (H.leaf t)
  -- At a least leaf value, a later index gives a distinct value, hence a larger one.
  -- Its comparison color forces the same orientation on *all* chronological pairs.
  have forward : H.color.down.2 := by
    let m := Function.argmin g
    obtain ⟨n, hmn⟩ := exists_gt m
    have h := H.leaf_mono hmn
    exact (pair h (H.leaf_color m)).2.mp
      (lt_of_le_of_ne (Function.argmin_le g n) (C.sep (hx h).1))
  have inc : StrictMono g := fun s _ hst =>
    (pair (H.leaf_mono hst) (H.leaf_color s)).2.mpr forward
  refine ⟨x H.center, Set.range g, H.color.down.1, ?_, ?_, ?_, ?_⟩
  · intro h
    apply Set.not_countable_univ (α := U)
    simpa only [Set.preimage_range] using h.preimage inc.injective
  · rintro _ ⟨s, rfl⟩
    have h := pair (H.before s) H.center_color
    exact ⟨h.2.mpr forward, h.1⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
    have h := H.leaf_mono (inc.lt_iff_lt.mp hst)
    exact ⟨⟨H.center, H.leaf s, (hx (H.before s)).1, (hx h).1, H.edge s⟩,
      (pair h (H.leaf_color s)).1⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _ ⟨v, rfl⟩ hst htv ⟨i, j, hi, hj, hij⟩
    have h₁ := (hx (H.leaf_mono (inc.lt_iff_lt.mp hst))).1
    have h₂ := (hx (H.leaf_mono (inc.lt_iff_lt.mp htv))).1
    exact H.nonedge s t (C.uniq hi h₁ ▸ C.uniq hj h₂ ▸ hij)

end Erdos595Proof
