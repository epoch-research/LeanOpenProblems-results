import Submission.Transversal
import Submission.Palette

/-!
# A colored matching arrangement on first differences

A mode is a sequence along a well-order. Its available digits at each new
coordinate outnumber the full profiles on the pool points at earlier ones.
The line used to compare two modes can itself be an argument of the coloring:
a transversal through distinct digit classes is a legitimate line.
-/

namespace Erdos595.Mask

universe u

section Alphabet
variable {L : Type u} [LT L]

/-- A slot for a point from an earlier pool (indexed by its digit). -/
private abbrev Past (K : L → Type u) (s : L) := Σ t : {t : L // t < s}, K t.1

/-- Choose all the alphabets in the original universe. At each step apply
Cantor to the type of profiles supported by earlier digits. -/
private theorem alphabets (L : Type u) [LT L] [WellFoundedLT L] :
    ∃ K : L → Type u, ∀ s (f : K s → (Past K s → ℕ)), ¬ Function.Injective f := by
  let F (s : L) (earlier : (t : L) → t < s → Type u) : Type u :=
    Set ((Σ t : {t : L // t < s}, earlier t.1 t.2) → ℕ)
  let K := wellFounded_lt.fix (C := fun _ : L => Type u) F
  refine ⟨K, fun s f hf => ?_⟩
  have hKs : K s = Set (Past K s → ℕ) := WellFounded.fix_eq _ F s
  exact Function.cantor_injective (fun A => f (cast hKs.symm A))
    (hf.comp (Equiv.cast hKs.symm).injective)

end Alphabet

section Fusion
variable {L : Type u} [LinearOrder L] (K : L → Type u)

private abbrev ModeBranch := (s : L) → K s

/-- `p,q` differ for the first time at `s`. -/
private def Split (s : L) (p q : ModeBranch K) : Prop :=
  (∀ t < s, p t = q t) ∧ p s ≠ q s

private theorem split_unique {s t : L} {p q : ModeBranch K}
    (hs : Split K s p q) (ht : Split K t p q) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim (hs.2 (ht.1 s h))
  · exact h
  · exact False.elim (ht.2 (hs.1 t h))

private theorem split_splice {s t : L} {p q z : ModeBranch K} (hst : s < t)
    (hp : Split K s p z) (hq : Split K t q z) : Split K s p q := by
  refine ⟨fun k hk => (hp.1 k hk).trans (hq.1 k (hk.trans hst)).symm, ?_⟩
  exact fun he => hp.2 (he.trans (hq.1 s hst))

private structure Stage (s : L) where
  digit : K s
  pool : Set (ModeBranch K)
  inj : pool.InjOn (fun p => p s)

private def Region (s : L) (old : (t : L) → t < s → Stage K t) : Set (ModeBranch K) :=
  {p | ∀ t (ht : t < s), p t = (old t ht).digit}

variable (d : L → ModeBranch K → ModeBranch K → Set (ModeBranch K) → ℕ)

/-- A cell with an unused digit, all of whose modes have a matching pool
point on a common line, simultaneously on *all* the earlier color tests. -/
private def Works (s : L) (old : (t : L) → t < s → Stage K t) (v : Stage K s) : Prop :=
  v.pool ⊆ Region K s old ∧ (∀ p ∈ v.pool, p s ≠ v.digit) ∧
  ∀ z ∈ Region K s old, z s = v.digit → ∃ q ∈ v.pool, ∃ U : Set (ModeBranch K),
    U.Pairwise (Split K s) ∧ q ∈ U ∧ z ∈ U ∧
      ∀ t (ht : t < s), ∀ p ∈ (old t ht).pool, d t p q U = d t p z U

private theorem choose_stage (s : L) (old : (t : L) → t < s → Stage K t)
    (hbig : ∀ f : K s → (Past K s → ℕ), ¬ Function.Injective f) :
    ∃ v : Stage K s, Works K d s old v := by
  classical
  let D := Region K s old
  let C (U : Set (ModeBranch K)) (x : ModeBranch K) (a : Past K s) : ℕ :=
    if h : ∃ p ∈ (old a.1.1 a.1.2).pool, p a.1.1 = a.2 then d a.1.1 h.choose x U else 0
  have decode (U x t ht p) (hp : p ∈ (old t ht).pool) :
      C U x ⟨⟨t,ht⟩,p t⟩ = d t p x U := by
    have e : ∃ y ∈ (old t ht).pool, y t = p t := ⟨p, hp, rfl⟩
    simp only [C, dif_pos e]
    rw [(old t ht).inj e.choose_spec.1 hp e.choose_spec.2]
  obtain ⟨P, a, hPD, hinj, hmiss, hmatch⟩ := transversal_match D (fun p => p s) C hbig
  refine ⟨⟨a, P, hinj⟩, hPD, hmiss, ?_⟩
  intro z hz hza
  obtain ⟨q, hq, U, hUD, hU, hqU, hzU, he⟩ := hmatch z hz hza
  refine ⟨q, hq, U, ?_, hqU, hzU, ?_⟩
  · intro x hx y hy hxy
    refine ⟨fun t ht => (hUD hx t ht).trans (hUD hy t ht).symm, ?_⟩
    exact fun eq => hxy (hU hx hy eq)
  · intro t ht p hp
    exact (decode U q t ht p hp).symm.trans
      ((congrFun he ⟨⟨t, ht⟩, p t⟩).trans (decode U z t ht p hp))

private theorem fuse [WellFoundedLT L]
    (hbig : ∀ s (f : K s → (Past K s → ℕ)), ¬ Function.Injective f) :
    ∃ (z : ModeBranch K) (P : L → Set (ModeBranch K)),
      (∀ s, ∀ p ∈ P s, Split K s p z) ∧
      ∀ s, ∃ q ∈ P s, ∃ U : Set (ModeBranch K), U.Pairwise (Split K s) ∧ q ∈ U ∧ z ∈ U ∧
        ∀ t < s, ∀ p ∈ P t, d t p q U = d t p z U := by
  classical
  let F (s : L) (old : (t : L) → t < s → Stage K t) : Stage K s :=
    (choose_stage K d s old (hbig s)).choose
  let v := wellFounded_lt.fix (C := Stage K) F
  have works (s) : Works K d s (fun t _ => v t) (v s) := by
    have e : v s = F s (fun t _ => v t) := WellFounded.fix_eq _ F s
    rw [e]
    exact (choose_stage K d s _ (hbig s)).choose_spec
  let z : ModeBranch K := fun s => (v s).digit
  refine ⟨z, fun s => (v s).pool, ?_, ?_⟩
  · intro s p hp
    exact ⟨(works s).1 hp, (works s).2.1 p hp⟩
  · intro s
    exact (works s).2.2 z (fun _ _ => rfl) rfl

end Fusion

/-- The line-labeled matching configuration required by the masked graph.
`R i p q` names the source of the first differing mode coordinate. -/
theorem exists_modes {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (big : ∀ f : I → Set (Set ℕ), ¬ Function.Injective f) :
    ∃ (M : Type u) (R : I → M → M → Prop),
      (∀ {i j p q}, R i p q → R j p q → i = j) ∧
      (∀ {i p q}, R i p q → p ≠ q) ∧
      ∀ d : I → I → M → M → Set M → ℕ,
        ∃ h i j : I, h < i ∧ i < j ∧ ∃ (p q z : M) (U V : Set M),
          R h p q ∧ R h p z ∧ R i q z ∧ U.Pairwise (R i) ∧ V.Pairwise (R j) ∧
          q ∈ U ∧ z ∈ U ∧ z ∈ V ∧ d h i p q U = d h i p z U ∧
          d h i p z U = d i j q z V := by
  classical
  let L := I ×ₗ I
  let idx (i j : I) : L := toLex (j,i)
  obtain ⟨K, hk⟩ := alphabets L
  let M := ModeBranch K
  let R (i : I) (p q : M) := ∃ j : I, Split K (idx i j) p q
  refine ⟨M, R, ?_, ?_, ?_⟩
  · rintro i j p q ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg (fun t : L => (ofLex t).2) (split_unique K ha hb)
  · rintro i p q ⟨a, ha⟩ rfl
    exact ha.2 rfl
  · intro d
    let c (t : L) := d (ofLex t).2 (ofLex t).1
    obtain ⟨z, P, hsplit, hit⟩ := fuse K c hk
    apply close_palettes big R d (fun i j => P (idx i j)) z
    intro i j hij
    obtain ⟨q, hq, U, hU, hqU, hzU, he⟩ := hit (idx i j)
    refine ⟨q, hq, U, fun _ hx _ hy hne => ⟨j, hU hx hy hne⟩,
      hqU, hzU, ⟨j, hsplit _ _ hq⟩, ?_⟩
    intro h _ p hp
    have hlt : idx h i < idx i j := Prod.Lex.left _ _ hij
    exact ⟨⟨i, split_splice K hlt (hsplit _ _ hp) (hsplit _ _ hq)⟩,
      ⟨i, hsplit _ _ hp⟩, he _ hlt p hp⟩

end Erdos595.Mask
