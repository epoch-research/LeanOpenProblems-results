import Submission.Construction.StepDefs

/-! # Distinctness of the lifted edge generators -/
namespace TuranLift.Step
open Function

variable {R A E : Type} {h : ℕ} {T : Template R A E}

private theorem old_injective : Injective (@old R A E h) := by
  rintro (r | a) (s | b) he <;> simp_all [old]

private theorem old_ne_mid (w : R ⊕ A) (e : E) (i : Fin h) : old w ≠ mid e i := by
  cases w <;> simp [old, mid]

private theorem strand_injective (hp : T.Proper) (e : E) : Injective (strand T h e) := by
  rw [strand, chain, Fin.cons_injective_iff, Fin.snoc_injective_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, he⟩
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last] at he
      exact hp e (congrArg T.side (old_injective he).symm)
    | cast k =>
      rw [Fin.snoc_castSucc] at he
      exact old_ne_mid _ _ _ he.symm
  · intro i j he
    simpa [mid] using he
  · rintro ⟨i, he⟩
    exact old_ne_mid _ _ _ he.symm

private theorem strand_ne_pivot (e : E) (b : Bool) : ∀ i, strand T h e i ≠ pivot b := by
  apply positions
  · rw [strand_zero]; cases T.lo e <;> simp [old, pivot]
  · rw [strand_last]; cases T.hi e <;> simp [old, pivot]
  · intro k; simp [mid, pivot]

/-- A midpoint on a strand reads back the old edge ID. -/
private theorem mid_owner (e d : E) (k : Fin h) : ∀ i,
    strand T h d i = mid e k → e = d := by
  apply positions
  · rw [strand_zero]; exact fun he => (old_ne_mid _ _ _ he).elim
  · rw [strand_last]; exact fun he => (old_ne_mid _ _ _ he).elim
  · intro l; rw [strand_mid]; intro he
    exact (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj he))).symm

private abbrev segment (T : Template R A E) (h : ℕ) (e : E) (i : Fin (h+1)) :=
  s(strand T h e i.castSucc, strand T h e i.succ)

private abbrev spoke (T : Template R A E) (h : ℕ) (a : A) :=
  s((pivot (T.side (.inr a)) : Vertex R A E h), old (.inr a))

private theorem spoke_ne_segment (a : A) (e : E) (i : Fin (h+1)) :
    spoke T h a ≠ segment T h e i := by
  intro he
  rcases Sym2.eq_iff.mp he with ⟨hx,_⟩ | ⟨hx,_⟩ <;> exact strand_ne_pivot e _ _ hx.symm

/-- Inside an injectively indexed chain, even the *unordered* segments determine their index. -/
private theorem segment_index {V : Type} {n : ℕ} {v : Fin (n+1) → V} (hv : Injective v)
    {i j : Fin n} (he : s(v i.castSucc, v i.succ) = s(v j.castSucc, v j.succ)) : i = j := by
  rcases Sym2.eq_iff.mp he with ⟨hx,_⟩ | ⟨hx,hy⟩
  · exact Fin.castSucc_inj.mp (hv hx)
  · have h₁ : i.val = j.val+1 := congrArg Fin.val (hv hx)
    have h₂ : i.val+1 = j.val := congrArg Fin.val (hv hy)
    omega

private theorem segments_injective (hs : T.Simple) (hp : T.Proper) :
    Injective (fun p : E × Fin (h+1) => segment T h p.1 p.2) := by
  rintro ⟨e,i⟩ ⟨d,j⟩ he
  have hed : e = d := by
    cases h with
    | zero =>
      obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      change s(strand T 0 e 0, strand T 0 e (Fin.last 1)) =
        s(strand T 0 d 0, strand T 0 d (Fin.last 1)) at he
      apply hs
      apply Sym2.map.injective (old_injective (E := E) (h := 0))
      simpa only [Sym2.map_mk, strand_zero, strand_last] using he
    | succ n =>
      obtain ⟨k,hk⟩ : ∃ k : Fin (n+1), mid e k ∈ segment T (n+1) e i := by
        rcases segment_mid T n e i with ⟨k,hk⟩ | ⟨k,hk⟩
        · exact ⟨k, Sym2.mem_iff.mpr (Or.inl hk.symm)⟩
        · exact ⟨k, Sym2.mem_iff.mpr (Or.inr hk.symm)⟩
      change segment T (n+1) e i = segment T (n+1) d j at he
      rw [he, Sym2.mem_iff] at hk
      exact hk.elim (fun hx => mid_owner e d k _ hx.symm) (fun hx => mid_owner e d k _ hx.symm)
  subst d
  exact congrArg (Prod.mk e) (segment_index (strand_injective hp e) he)

theorem lift_simple (hs : T.Simple) (hp : T.Proper) : (liftTemplate T h).Simple := by
  rintro (a | ⟨e,i⟩) (b | ⟨d,j⟩) he
  · change spoke T h a = spoke T h b at he
    rcases Sym2.eq_iff.mp he with ⟨_,hx⟩ | ⟨hx,_⟩
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj hx))
    · cases hx
  · exact (spoke_ne_segment a d j he).elim
  · exact (spoke_ne_segment b e i he.symm).elim
  · exact congrArg Sum.inr (segments_injective hs hp he)

end TuranLift.Step
