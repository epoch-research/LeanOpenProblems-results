import Submission.Block
import Submission.Lift
import Submission.Select
import Submission.Fiber
import Submission.Geom

/-! # A polynomial coloring lower bound for internally disjoint rooted powers -/

namespace E571
open Filter Function SimpleGraph

noncomputable section

/-- An independent coefficient over a countable base field cannot support a monochromatic
uncountable rooted power. Applying interpolation to just `s` suitably chosen copies suffices. -/
private theorem no_big_fiber {K k R A : Type} [Field K] [Field k] [Algebra k K] [Countable k]
    [Fintype R] [Fintype A] [Nonempty A] (G : SimpleGraph (R ⊕ A)) [Fintype G.edgeSet]
    (hroot : ∀ r s : R, ¬ G.Adj (.inl r) (.inl s)) {b s D : ℕ}
    (hb : Fintype.card G.edgeSet = b) (hs : b * Fintype.card R + Fintype.card A < s)
    (hD : s * b ≤ D)
    (c : A × Mons D (Fin b ⊕ Fin b) → K) (hc : AlgebraicIndependent k c)
    (y : A → K) (g : (R ⊕ (ℕ → Bool) × A) ↪ (Fin b → K))
    (hg : ∀ (t : ℕ → Bool) (v w : R ⊕ A), G.Adj v w →
      paint c (g (pasteEmb t v)) (g (pasteEmb t w)) = y ∨
      paint c (g (pasteEmb t w)) (g (pasteEmb t v)) = y) : False := by
  classical
  let := UF.uncountable_binary
  let tup (t : ℕ → Bool) (j : A × Fin b) := g (.inr (t,j.1)) j.2
  have hti : Injective tup := by
    intro t t' eq
    let a : A := Classical.arbitrary A
    have eqg : g (.inr (t,a)) = g (.inr (t',a)) := funext fun j => congrFun eq (a,j)
    have := g.injective eqg
    simpa using this
  obtain ⟨u,j,hind⟩ := extend_from_injective_tuples c hc tup hti s
  let f : (R ⊕ Fin s × A) → (Fin b → K) := fun v => g (Sum.map id (Prod.map u id) v)
  have hfi : Injective f := g.injective.comp (Injective.sumMap (fun _ _ e => e) (u.injective.prodMap (fun _ _ e => e)))
  let pos (z : (R ⊕ Fin s × A) × Fin b) := f z.1 z.2
  have orient (z : Fin s × G.edgeSet) :
      ∃ p : (R ⊕ Fin s × A) × (R ⊕ Fin s × A), (p = ePair z ∨ p = (ePair z).swap) ∧
        paint c (f p.1) (f p.2) = y := by
    obtain h|h := hg (u z.1) _ _ (edge_out_adj G z.2)
    · exact ⟨_, Or.inl rfl, by simpa only [ePair_fst, ePair_snd, f, paste_map] using! h⟩
    · exact ⟨_, Or.inr rfl, by simpa only [Prod.fst_swap, Prod.snd_swap, ePair_fst, ePair_snd,
        f, paste_map] using! h⟩
  choose p hp hp' using orient
  let pts (z : Fin s × G.edgeSet) := Sum.elim (f (p z).1) (f (p z).2)
  have inj : Injective pts := by
    intro z z' h
    have eq : p z = p z' := Prod.ext (hfi (funext fun i => congrFun h (.inl i)))
      (hfi (funext fun i => congrFun h (.inr i)))
    apply epair_injective_mod_swap G hroot
    rcases hp z with hz|hz <;> rcases hp z' with hz'|hz' <;> rw [hz,hz'] at eq
    · exact Or.inl eq
    · exact Or.inr eq
    · exact Or.inr (by simpa using congrArg Prod.swap eq)
    · exact Or.inl (by simpa using congrArg Prod.swap eq)
  have hpr (e) (i) : pts e i ∈ Set.range pos := by
    cases i with
    | inl j => exact ⟨((p e).1,j),rfl⟩
    | inr j => exact ⟨((p e).2,j),rfl⟩
  have hx (v) : Sum.elim c (fun i => tup (u i) (j i)) v ∈ Set.range pos ∪ Set.range c := by
    cases v with
    | inl i => exact .inr (Set.mem_range_self i)
    | inr i => exact .inl ⟨(.inr (i,(j i).1), (j i).2), rfl⟩
  have bound := mon_budget (hD := by simpa only [Fintype.card_prod, Fintype.card_fin,hb] using hD)
    pos pts hpr inj c y (fun e i => congrFun (hp' e) i) _ hind hx
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, hb] at bound
  nlinarith

/-- For a suitable power there are polynomial-coloring lower bounds along prime-power sample
sizes. Every unordered edge is put in a largest common fiber, without requiring a symmetric
polynomial. The growing powers in the contradiction are lifted into an uncountable fiber. -/
theorem rpaste_geometric {R A : Type} [Fintype R] [Fintype A] [Nonempty A]
    (G : SimpleGraph (R ⊕ A)) [Fintype G.edgeSet]
    (hr : ∀ r s : R, ¬ G.Adj (.inl r) (.inl s)) :
    ∃ t : ℕ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, (((2 : ℕ) ^ (m+1)) ^ (Fintype.card G.edgeSet)).choose 2 ≤
      (2 ^ (m+1)) ^ Fintype.card A *
        extremalNumber ((2 ^ (m+1)) ^ Fintype.card G.edgeSet) (rpaste G t) := by
  classical
  let b := Fintype.card G.edgeSet
  let a := Fintype.card A
  let s := b * Fintype.card R + a + 1
  let D := s * b
  let stat (t m : ℕ) := (((2 : ℕ) ^ (m+1)) ^ b).choose 2 ≤
      (2 ^ (m+1)) ^ a * extremalNumber ((2 ^ (m+1)) ^ b) (rpaste G t)
  change ∃ t : ℕ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, stat t m
  by_contra hn
  have have_bad (n : ℕ) : ∃ m ≥ n, ¬ stat (2^n) m := by
    by_contra! hm
    exact hn ⟨2^n, by positivity, eventually_atTop.mpr ⟨n,hm⟩⟩
  choose m hm he using have_bad
  let K (n : ℕ) := qFld (m n)
  have hk (n : ℕ) : Fintype.card (K n) = 2 ^ (m n+1) := card_qFld _
  have : Uncountable (UF.QFld K) := UF.uncountable (fun n => (hk n) ▸
    Nat.pow_le_pow_right (by decide) ((hm n).trans (Nat.le_succ _)))
  let k := (⊥ : Subfield (UF.QFld K))
  let M := Mons D (Fin b ⊕ Fin b)
  obtain ⟨c,hc⟩ := exists_independent_uncountable (k := k) (K := UF.QFld K) (A × M)
  choose cf hcf using fun i => UF.ofSeq_surjective (c i)
  let cseq (n : ℕ) (i : A × M) : K n := cf i n
  have hrep : (fun i => UF.ofSeq (fun n => cseq n i)) = c := funext hcf
  have hfinite (n : ℕ) : ∃ (y : A → K n) (h : (R ⊕ Fin (2 ^ n) × A) ↪ (Fin b → K n)),
      ∀ (t : Fin (2 ^ n)) (u v : R ⊕ A), G.Adj u v →
      paint (cseq n) (h (pasteEmb t u)) (h (pasteEmb t v)) = y ∨
      paint (cseq n) (h (pasteEmb t v)) (h (pasteEmb t u)) = y := by
    apply (exists_mono_of_extremal_lt (rpaste G (2^n)) (paint (cseq n)) _).imp
    · intro y hy
      obtain ⟨h, hh⟩ := hy
      exact ⟨h, fun t u v hadj => hh (paste_adj G (2^n) t hadj)⟩
    · simpa only [Fintype.card_fun, Fintype.card_fin, hk, mul_comm (extremalNumber ..)] using
        (show _ from lt_of_not_ge (he n))
  choose y h hh using hfinite
  obtain ⟨g,hg⟩ := lift_paint G cseq y h hh
  rw [hrep] at hg
  exact no_big_fiber G hr (b := b) (s := s) (D := D) rfl (by dsimp [s,a]; omega)
    le_rfl c hc _ g hg

/-- Extremal-number lower bound for a large internally disjoint power with independent roots.
This only needs the numbers of unrooted vertices and of edges, not any balance condition. -/
theorem rpaste_lower {R A : Type} [Fintype R] [Fintype A] (G : SimpleGraph (R ⊕ A))
    [Fintype G.edgeSet] (hr : ∀ r s : R, ¬ G.Adj (.inl r) (.inl s))
    (ha : 0 < Fintype.card A) (hb : 0 < Fintype.card G.edgeSet) :
    ∃ t : ℕ, 0 < t ∧ Asymptotics.IsBigO atTop
      (fun n : ℕ => (n : ℝ) ^ (2 - (Fintype.card A : ℝ) / Fintype.card G.edgeSet))
      (fun n : ℕ => (extremalNumber n (rpaste G t) : ℝ)) := by
  have : Nonempty A := Fintype.card_pos_iff.mp ha
  obtain ⟨t,ht,hs⟩ := rpaste_geometric G hr
  exact ⟨t, ht, isBigO_rpow_extremalNumber_of_geometric (rpaste G t) hb hs⟩

end
end E571
