import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Sampling partial functions on disjoint sets

At each level of the construction, a point has a history consisting only of its
previous labels in `τ.out`. For a fixed history and row label of an Ulam matrix,
the cells in different columns are disjoint. Thus, if sampling fails, there are
at most `τ` good columns for that pair. There are at most `τ` such pairs at a
level, so we can use a *single column* to split all the histories at once.
-/

namespace Mask595

open Cardinal Order Set

private def Good {X P : Type} (F Q : Set (X → Option P)) (V : Set X) : Prop :=
  ∀ f ∈ F, (∀ x ∈ V, (f x).isSome) → ∃ q ∈ Q, ∃ x ∈ V, f x = q x

private def Sampled {X P : Type} (F : Set (X → Option P)) : Prop :=
  ∃ (Q : Set (X → Option P)) (C : X → Set X), Q ⊆ F ∧ #Q ≤ #P ∧
    (∀ a b : X, a ≠ b → Disjoint (C a) (C b)) ∧ ∀ a, Good F Q (C a)

private theorem bad_witness {X P : Type} {F Q : Set (X → Option P)} {V : Set X}
    (h : ¬ Good F Q V) :
    ∃ f : F, ∀ x ∈ V, (f.val x).isSome ∧ ∀ q ∈ Q, f.val x ≠ q x := by
  classical
  simp only [Good, not_forall, not_exists, not_and] at h
  obtain ⟨f, hf, hd, hn⟩ := h
  exact ⟨⟨f, hf⟩, fun x hx ↦ ⟨hd x hx, fun q hq ↦ hn q hq x hx⟩⟩

private theorem union_small {X H : Type} {τ : Cardinal} (hτ : ℵ₀ ≤ τ)
    (hH : #H ≤ τ) (V : H → Set X) (hV : ∀ h, #(V h) ≤ τ) :
    #(⋃ h, V h) ≤ τ :=
  (mk_iUnion_le V).trans ((mul_le_mul' hH (ciSup_le' hV)).trans_eq (mul_eq_self hτ))

private theorem outside_small {X : Type} {τ : Cardinal} (hX : τ < #X)
    {V : Set X} (hV : #V ≤ τ) : ∃ x : X, x ∉ V := by
  by_contra! hall
  rw [eq_univ_of_forall hall, mk_univ] at hV
  exact hX.not_ge hV

/-- Simultaneous Ulam split of the fibers of `hist`. The new witness is indexed
by the history and one new label, not by the individual point being tested. -/
private theorem split_level {X P H : Type} {τ : Cardinal} {F : Set (X → Option P)}
    (hX : #X = succ τ) (hτ : ℵ₀ ≤ τ) (hn : ¬ Sampled F)
    (hH : #H ≤ τ) (hist : X → H) (Q : H → Set (X → Option P))
    (hQ : ∀ h, Q h ⊆ F) (hsQ : ∀ h, #(Q h) ≤ #P) :
    ∃ (tag : X → τ.out) (pick : H → τ.out → F) (drop : Set X),
      #drop ≤ τ ∧ ∀ x ∉ drop, ((pick (hist x) (tag x)).val x).isSome ∧
        ∀ q ∈ Q (hist x), (pick (hist x) (tag x)).val x ≠ q x := by
  classical
  obtain ⟨_, _, horder⟩ := exists_ord_eq_type_lt X
  have hlt : τ < #X := hX ▸ lt_succ τ
  have he (x : X) : #(Iio x) ≤ #τ.out := by
    rw [mk_out]
    exact le_of_lt_succ ((mk_Iio_lt x horder).trans_eq hX)
  let e (x : X) : Iio x ↪ τ.out := ((le_def _ _).mp (he x)).some
  let cell (γ : X) (h : H) (t : τ.out) : Set X :=
    {x | hist x = h ∧ ∃ hx : γ < x, e x ⟨γ, hx⟩ = t}
  have disj (h : H) (t : τ.out) {a b : X} (hab : a ≠ b) :
      Disjoint (cell a h t) (cell b h t) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨_, ha, he_a⟩ ⟨_, hb, he_b⟩
    exact hab (congrArg Subtype.val ((e x).injective (he_a.trans he_b.symm)))
  let exc (h : H) (t : τ.out) : Set X := {γ | Good F (Q h) (cell γ h t)}
  have hsmall (h : H) (t : τ.out) : #(exc h t) ≤ τ := by
    by_contra! hbig
    have hle : #X ≤ #(exc h t) := hX ▸ succ_le_of_lt hbig
    obtain ⟨g⟩ := (le_def _ _).mp hle
    apply hn
    refine ⟨Q h, fun a ↦ cell (g a).val h t, hQ h, hsQ h, ?_, fun a ↦ (g a).property⟩
    intro a b hab
    exact disj h t (fun eq ↦ hab (g.injective (Subtype.ext eq)))
  have hall : #(⋃ h, ⋃ t, exc h t) ≤ τ :=
    union_small hτ hH _ fun h ↦ union_small hτ (mk_out τ).le _ (hsmall h)
  obtain ⟨γ, hγ⟩ := outside_small hlt hall
  have hbad (h : H) (t : τ.out) : ¬ Good F (Q h) (cell γ h t) :=
    fun hg ↦ hγ (mem_iUnion.mpr ⟨h, mem_iUnion.mpr ⟨t, hg⟩⟩)
  choose pick hpick using fun h t ↦ bad_witness (hbad h t)
  let t₀ : τ.out := (nonempty_out (aleph0_pos.trans_le hτ).ne').some
  let tag (x : X) : τ.out := if hx : γ < x then e x ⟨γ, hx⟩ else t₀
  refine ⟨tag, pick, Iic γ, ?_, ?_⟩
  · exact le_of_lt_succ ((mk_Iic_lt γ horder (hτ.trans hlt.le)).trans_eq hX)
  · intro x hx
    have hγx : γ < x := lt_of_not_ge hx
    exact hpick (hist x) (tag x) x ⟨rfl, hγx, by simp [tag, hγx]⟩

/-- Only labels, not witnesses, enter the history code. Each history and new
label determines one witness on the entire corresponding cell. -/
private structure Level {X P I : Type} [LinearOrder I] (F : Set (X → Option P)) (T : Type)
    (i : I) where
  tag : X → T
  pick : (Iio i → T) → T → F
  drop : Set X

private def history {X P I T : Type} [LinearOrder I] {F : Set (X → Option P)} {i : I}
    (prev : ∀ j : Iio i, Level F T j.val) (x : X) (j : Iio i) : T :=
  (prev j).tag x

/-- The witness used at a previous level is recovered by restricting the
current history to that level and reading off the label chosen there. -/
private def earlier {X P I T : Type} [LinearOrder I] {F : Set (X → Option P)} {i : I}
    (prev : ∀ j : Iio i, Level F T j.val) (h : Iio i → T) (j : Iio i) : F :=
  (prev j).pick (fun k ↦ h ⟨k.val, lt_trans k.property j.property⟩) (h j)

private def Valid {X P I T : Type} [LinearOrder I] {F : Set (X → Option P)} {i : I}
    (τ : Cardinal) (prev : ∀ j : Iio i, Level F T j.val) (d : Level F T i) : Prop :=
  #d.drop ≤ τ ∧ ∀ x ∉ d.drop,
    let h := history prev x
    let v := (d.pick h (d.tag x)).val x
    v.isSome ∧ ∀ j : Iio i, v ≠ (earlier prev h j).val x

private theorem extend_level {X P I : Type} [LinearOrder I] {F : Set (X → Option P)}
    {τ : Cardinal} (hX : #X = succ τ) (hτ : ℵ₀ ≤ τ) (hpow : τ ^ #P = τ)
    (hn : ¬ Sampled F) {i : I} (hi : #(Iio i) ≤ #P)
    (prev : ∀ j : Iio i, Level F τ.out j.val) :
    ∃ d : Level F τ.out i, Valid τ prev d := by
  let Q (h : Iio i → τ.out) : Set (X → Option P) := range fun j ↦ (earlier prev h j).val
  have hH : #(Iio i → τ.out) ≤ τ := by
    simp only [mk_arrow, lift_id, mk_out]
    exact (power_le_power_left (aleph0_pos.trans_le hτ).ne' hi).trans_eq hpow
  have hQ (h : Iio i → τ.out) : Q h ⊆ F := by
    rintro f ⟨j, rfl⟩
    exact (earlier prev h j).property
  have hsQ (h : Iio i → τ.out) : #(Q h) ≤ #P := mk_range_le.trans hi
  obtain ⟨tag, pick, drop, hd, ht⟩ := split_level hX hτ hn hH (history prev) Q hQ hsQ
  refine ⟨⟨tag, pick, drop⟩, hd, ?_⟩
  intro x hx
  exact ⟨(ht x hx).1, fun j ↦ (ht x hx).2 _ (mem_range_self j)⟩

/-- Carry out a choice of extensions by well-founded recursion. This uses the
same recursion clause at successor and limit indices. -/
private theorem assemble {I : Type} [LinearOrder I] [WellFoundedLT I] {L : I → Type}
    (V : ∀ i, (∀ j : Iio i, L j.val) → L i → Prop)
    (extend : ∀ i prev, ∃ d, V i prev d) :
    ∃ d : ∀ i, L i, ∀ i, V i (fun j ↦ d j.val) (d i) := by
  let step (i : I) (ih : ∀ j, j < i → L j) : L i :=
    (extend i (fun j ↦ ih j.val j.property)).choose
  let d : ∀ i, L i := wellFounded_lt.fix step
  refine ⟨d, fun i ↦ ?_⟩
  have heq : d i = step i (fun j _ ↦ d j) := WellFounded.fix_eq _ _ _
  rw [heq]
  exact (extend i (fun j ↦ d j.val)).choose_spec

/-- Sample an arbitrary family of partial functions by a library of size at
most `#P`. On each of `#X` pairwise disjoint sets, every family member defined
throughout the set agrees somewhere with a member of the library. -/
theorem sample {X P : Type} (τ : Cardinal.{0}) (hX : Cardinal.mk X = Order.succ τ)
    (hP : Cardinal.aleph0 ≤ Cardinal.mk P) (hmax : Order.succ (Cardinal.mk P) ≤ τ)
    (hpow : τ ^ (Cardinal.mk P) = τ) (F : Set (X → Option P)) :
    ∃ (Q : Set (X → Option P)) (C : X → Set X), Q ⊆ F ∧ Cardinal.mk Q ≤ Cardinal.mk P ∧
      (∀ a b : X, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ a f, f ∈ F → (∀ x ∈ C a, (f x).isSome) → ∃ q ∈ Q, ∃ x ∈ C a, f x = q x) := by
  classical
  change Sampled F
  by_contra hn
  have hτ : ℵ₀ ≤ τ := hP.trans ((le_succ (#P)).trans hmax)
  let I := (succ (#P)).out
  have hI : #I = succ (#P) := mk_out _
  obtain ⟨_, _, horder⟩ := exists_ord_eq_type_lt I
  have hi (i : I) : #(Iio i) ≤ #P := le_of_lt_succ ((mk_Iio_lt i horder).trans_eq hI)
  obtain ⟨d, hd⟩ := assemble (L := fun i : I ↦ Level F τ.out i)
    (fun _ prev s ↦ Valid τ prev s) (fun i prev ↦ extend_level hX hτ hpow hn (hi i) prev)
  obtain ⟨x, hx⟩ := outside_small (hX ▸ lt_succ τ)
    (union_small hτ (hI.le.trans hmax) (fun i ↦ (d i).drop) fun i ↦ (hd i).1)
  have halive (i : I) : x ∉ (d i).drop := fun hm ↦ hx (mem_iUnion.mpr ⟨i, hm⟩)
  -- At this point, all the chosen witnesses give defined, pairwise distinct values.
  let code (i : I) (j : Iio i) : τ.out := (d j.val).tag x
  let o (i : I) : Option P := ((d i).pick (code i) ((d i).tag x)).val x
  have ho (i : I) : (o i).isSome ∧ ∀ j : Iio i, o i ≠ o j.val := (hd i).2 x (halive i)
  let val (i : I) : P := (o i).get (ho i).1
  have hval (i : I) : some (val i) = o i := Option.some_get _
  have hinj : Function.Injective val := by
    intro i j heq
    have he : o i = o j := (hval i).symm.trans ((congrArg some heq).trans (hval j))
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((ho j).2 ⟨i, hij⟩ he.symm)
    · exact hij
    · exact False.elim ((ho i).2 ⟨j, hij⟩ he)
  exact (lt_succ (#P)).not_ge (hI.ge.trans (mk_le_of_injective hinj))

end Mask595
