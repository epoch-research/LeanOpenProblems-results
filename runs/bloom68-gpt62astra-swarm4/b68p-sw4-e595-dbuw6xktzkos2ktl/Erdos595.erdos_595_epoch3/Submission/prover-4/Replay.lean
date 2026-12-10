import Submission.Protocol

/-!
# Replaying a paint on the ticket protocol

The ticket indices form a powerset. Every labeling of them by full past-color
profiles has a fiber large enough for all addresses and a representative.
The move chosen using a temporary extension of the past remains legal for
*every* such extension, so the moves assemble by well-founded recursion.
-/

namespace Erdos595.Protocol
open Function
noncomputable section

private abbrev Stock (A Q : Type) := Set (Q × (A ⊕ Unit))

/-- If no fiber contained a copy of `A ⊕ Unit`, the fibers could all be
embedded back into `A ⊕ Unit`, embedding a powerset into its base type. -/
private theorem largeFiber {A Q : Type} (f : Stock A Q → Q) :
    ∃ (b : Stock A Q) (J : A ↪ Stock A Q), ∀ a, f (J a) = f b := by
  classical
  let X := A ⊕ Unit
  let fiber (q : Q) := {b : Stock A Q // f b = q}
  have big : ∃ q, Nonempty (X ↪ fiber q) := by
    by_contra h
    let small (q : Q) : fiber q ↪ X := Classical.choice <|
      (Embedding.total X (fiber q)).resolve_left (fun e => h ⟨q, e⟩)
    let pack : (Σ q, fiber q) ↪ (Σ _ : Q, X) := (Embedding.refl Q).sigmaMap small
    let e : Stock A Q ↪ Q × X := (Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans
      (pack.trans (Equiv.sigmaEquivProd Q X).toEmbedding)
    exact cantor_injective e e.injective
  obtain ⟨q, ⟨e⟩⟩ := big
  refine ⟨(e (.inr ())).val, Embedding.inl.trans (e.trans (Embedding.subtype _)), fun a => ?_⟩
  exact (e (.inl a)).property.trans (e (.inr ())).property.symm

variable {I R B : Type} [LinearOrder I]

private def Before (p q : Play I R B) (i : I) : Prop := ∀ j, j < i → p j = q j

private theorem before_mono {p q : Play I R B} {i j : I} (h : Before p q i) (le : j ≤ i) :
    Before p q j := fun k hk => h k (hk.trans_le le)

private theorem vertex_eq {p q : Play I R B} {i : I} (h : Before p q i) (b : B) :
    vertex p i b = vertex q i b := by
  unfold vertex
  refine congrArg (fun hist => (⟨i, hist, b⟩ : Point I R B)) ?_
  funext j hj
  exact congrArg Move.toEvent (h j hj)

private theorem slot_eq {p q : Play I R B} {i j : I} (h : Before p q i) (hji : j < i)
    (a : Addr I R) : slot p j a = slot q j a := by
  unfold slot
  rw [h j hji, vertex_eq (before_mono h hji.le)]

private theorem active_iff (F : Frame I R) {p q : Play I R B} {i : I} (h : Before p q i)
    (v : R) (t : Set I) : Active F p i v t ↔ Active F q i v t := by
  unfold Active
  refine and_congr_right' <| and_congr_right' <| and_congr_right' <| forall_congr' fun j => ?_
  refine forall_congr' fun _ => forall_congr' fun hji => ?_
  rw [h j hji]

private theorem code_eq (F : Frame I R) (c : Paint I R B) {p q : Play I R B} {i : I}
    (h : Before p q i) (b : B) (v : R) (t : Set I) :
    code F c p i b v t = code F c q i b v t := by
  funext n
  refine congrArg pick (Set.ext fun j => ?_)
  simp only [Set.mem_ofPred_eq]
  by_cases hji : j < i
  · simp only [pool, Set.mem_ofPred_eq, h j hji, vertex_eq h, slot_eq h hji]
  · simp [hji]

private theorem novel_iff (F : Frame I R) (c : Paint I R B) {p q : Play I R B} {i : I}
    (h : Before p q i) (b : B) (v : R) : Novel F c p i b v ↔ Novel F c q i b v := by
  unfold Novel
  refine and_congr_right' <| and_congr_right' <| forall_congr' fun t => ?_
  rw [active_iff F h v t]
  refine forall_congr' fun _ => forall_congr' fun j => forall_congr' fun hji => ?_
  rw [h j hji, code_eq F c h, code_eq F c (before_mono h hji.le)]

private abbrev Profile (I R : Type) := I × Addr I R → ℕ
private abbrev Bank (I R : Type) := Stock (Addr I R) (Profile I R)

/-- This profile includes even the untested addresses at every earlier round. -/
private def profile (c : Paint I R B) (p : Play I R B) (i : I) (b : B) : Profile I R :=
  fun s => if s.1 < i then c (vertex p i b) (slot p s.1 s.2) else 0

/-- The three requirements of `Follows` at one round, with the proposed move
separate from the play used to read the past. -/
private structure AtRound (F : Frame I R) (c : Paint I R B) (p : Play I R B) (i : I)
    (m : Move I R B) : Prop where
  batch : ∀ a a' j, j < i →
    c (vertex p i (m.assign a)) (slot p j a') = c (vertex p i m.rep) (slot p j a')
  novel : ∀ v, m.winner = some v → Novel F c p i m.rep v
  chooseWinner : (∃ v, Novel F c p i m.rep v) → ∃ u, m.winner = some u

private theorem exists_move (F : Frame I R) (c : Paint I R (Bank I R))
    (p : Play I R (Bank I R)) (i : I) :
    ∃ m, ∀ q, Before p q i → AtRound F c q i m := by
  classical
  obtain ⟨b, J, hJ⟩ := largeFiber (profile c p i)
  let win := ∃ v, Novel F c p i b v
  let w : Option R := if hn : win then some hn.choose else none
  refine ⟨{ winner := w, assign := J, rep := b }, fun q hpq => ⟨?_, ?_, ?_⟩⟩
  · intro a a' j hji
    simpa only [profile, if_pos hji, vertex_eq hpq, slot_eq hpq hji] using congr_fun (hJ a) (j, a')
  · intro v hw
    apply (novel_iff F c hpq b v).mp
    change w = some v at hw
    by_cases hn : win
    · have he : hn.choose = v := by simpa [w, hn] using hw
      exact he ▸ hn.choose_spec
    · simp [w, hn] at hw
  · rintro ⟨v, hv⟩
    have hn : win := ⟨v, (novel_iff F c hpq b v).mpr hv⟩
    exact ⟨hn.choose, by change w = _; simp [w, hn]⟩

/-- On any well-ordered clock, one fixed nonempty ticket-index type works for
all paints. There is no cardinality bound on the time type or the roles. -/
theorem exists_replay (I R : Type) [LinearOrder I] [WellFoundedLT I] (F : Frame I R) :
    ∃ (B : Type) (_ : Nonempty B), ∀ c : Paint I R B, ∃ p : Play I R B, Follows F c p := by
  classical
  refine ⟨Bank I R, ⟨∅⟩, fun c => ?_⟩
  obtain ⟨b, J, _⟩ := largeFiber (A := Addr I R) (Q := Profile I R) (fun _ _ => 0)
  let filler : Move I R (Bank I R) := { winner := none, assign := J, rep := b }
  let extend (i : I) (past : (j : I) → j < i → Move I R (Bank I R)) : Play I R (Bank I R) :=
    fun j => if hji : j < i then past j hji else filler
  let step (i : I) (past : (j : I) → j < i → Move I R (Bank I R)) :=
    (exists_move F c (extend i past) i).choose
  let p : Play I R (Bank I R) := wellFounded_lt.fix (C := fun _ : I => Move I R (Bank I R)) step
  have unfold_p (i : I) : p i = step i (fun j _ => p j) := wellFounded_lt.fix_eq _ _
  have good (i : I) : AtRound F c p i (p i) := by
    let q := extend i (fun j _ => p j)
    have hqp : Before q p i := fun j hj => by simp [q, extend, hj]
    rw [unfold_p i]
    exact (exists_move F c q i).choose_spec p hqp
  exact ⟨p, fun i => (good i).batch, fun i => (good i).novel, fun i => (good i).chooseWinner⟩

end
end Erdos595.Protocol
