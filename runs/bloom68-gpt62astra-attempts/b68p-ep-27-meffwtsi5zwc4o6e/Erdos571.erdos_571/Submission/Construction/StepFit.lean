import Submission.Construction.StepSimple

/-! # Colors, connectivity and counts of a lifted template -/
namespace TuranLift.Step
open Function Fintype

variable {R A E : Type} {T : Template R A E} {h : ℕ}

private theorem alternate_succ (b : Bool) (n : ℕ) : alternate b (n+1) = !(alternate b n) := by
  by_cases hn : n % 2 = 0
  · have hn' : (n+1) % 2 ≠ 0 := by omega
    simp [alternate, hn, hn']
  · have hn' : (n+1) % 2 = 0 := by omega
    simp [alternate, hn, hn']

private theorem alternate_end {b c : Bool} (hne : b ≠ c) :
    oldColor h c = alternate (oldColor h b) (h+1) := by
  rw [alternate_succ]
  by_cases hh : h % 2 = 0
  · simpa [oldColor, alternate, hh] using Bool.eq_not_of_ne hne.symm
  · simp [oldColor, alternate, hh]

private theorem color_strand (hp : T.Proper) (e : E) : ∀ k,
    color T h (strand T h e k) = alternate (oldColor h (T.side (T.lo e))) k.val := by
  apply positions
  · simp [alternate]
  · simpa only [strand_last, color_old, Fin.val_last] using alternate_end (h := h) (hp e)
  · intro i; rw [strand_mid]; rfl

private theorem lift_proper (hp : T.Proper) : (liftTemplate T h).Proper := by
  rintro (a | ⟨e,i⟩)
  · exact Bool.not_ne_self _
  · change color T h (strand T h e i.castSucc) ≠ color T h (strand T h e i.succ)
    rw [color_strand hp, color_strand hp]
    change alternate _ i.val ≠ alternate _ (i.val+1)
    rw [alternate_succ]
    exact (Bool.not_ne_self _).symm

variable [Fintype A] [Fintype E]

private theorem lift_live (H : Fit T) : ∀ z,
    (∃ a, (liftTemplate T h).lo z = .inr a) ∨ ∃ a, (liftTemplate T h).hi z = .inr a := by
  rintro (a | ⟨e,i⟩)
  · exact Or.inr ⟨.inl a, rfl⟩
  · cases h with
    | zero =>
      obtain rfl : i = 0 := Fin.eq_zero i
      rcases H.live e with ⟨a,ha⟩ | ⟨a,ha⟩
      · left; use .inl a
        change strand T 0 e 0 = _
        simp only [strand_zero, ha, old]
      · right; use .inl a
        change strand T 0 e (Fin.last 1) = _
        simp only [strand_last, ha, old]
    | succ n =>
      rcases segment_mid T n e i with ⟨k,hk⟩ | ⟨k,hk⟩
      · exact Or.inl ⟨.inr (e,k), hk⟩
      · exact Or.inr ⟨.inr (e,k), hk⟩

private theorem lift_colors (H : Fit T) : Surjective (fun a => (liftTemplate T h).side (.inr a)) := by
  by_cases hh : h % 2 = 0
  · intro b
    obtain ⟨a,ha⟩ := H.colors b
    exact ⟨.inl a, by simpa only [liftTemplate, color, oldColor, if_pos hh] using ha⟩
  · intro b
    cases b with
    | false =>
      obtain ⟨a⟩ := H.free
      exact ⟨.inl a, by simp [liftTemplate, color, oldColor, hh]⟩
    | true =>
      obtain ⟨e⟩ := H.edge
      have hpos : 0 < h := by omega
      exact ⟨.inr (e,⟨0,hpos⟩), by simp [liftTemplate, color, oldColor, alternate, hh]⟩

/-- An edge-constant test function is constant on every strand, hence on all old
vertices by old connectivity. Each pivot sees an old free vertex of its old side. -/
private theorem lift_conn (H : Fit T) (c : Vertex R A E h → Bool)
    (hc : ∀ z, c ((liftTemplate T h).lo z) = c ((liftTemplate T h).hi z)) : ∀ v w, c v = c w := by
  have along (e : E) (k : Fin (h+2)) : c (strand T h e k) = c (old (T.lo e)) := by
    induction k using Fin.induction with
    | zero => rw [strand_zero]
    | succ i ih => exact (hc (.inr (e,i))).symm.trans ih
  have oldEdges (e : E) : c (old (T.lo e)) = c (old (T.hi e)) := by
    simpa only [strand_last] using (along e (Fin.last (h+1))).symm
  have allOld := H.conn (fun w => c (old w)) oldEdges
  have reaches : ∀ v, ∃ w : R ⊕ A, c v = c (old w) := by
    rintro ((b | r) | (a | ⟨e,i⟩))
    · obtain ⟨a,ha⟩ := H.colors b
      obtain rfl : T.side (.inr a) = b := ha
      exact ⟨.inr a, hc (.inl a)⟩
    · exact ⟨.inl r, rfl⟩
    · exact ⟨.inr a, rfl⟩
    · exact ⟨T.lo e, by simpa only [strand_mid] using along e i.castSucc.succ⟩
  intro v w
  obtain ⟨x,hx⟩ := reaches v
  obtain ⟨y,hy⟩ := reaches w
  exact hx.trans ((allOld x y).trans hy.symm)

theorem card_free (A E : Type) [Fintype A] [Fintype E] (h : ℕ) :
    card (FreeTy A E h) = card A + h * card E := by simp [FreeTy, Nat.mul_comm]

theorem card_edges (A E : Type) [Fintype A] [Fintype E] (h : ℕ) :
    card (EdgeTy A E h) = card A + (h+1) * card E := by simp [EdgeTy, Nat.mul_comm]

theorem lift_fit (H : Fit T) (h : ℕ) : Fit (liftTemplate T h) where
  root := ⟨.inl false⟩
  free := H.free.elim fun a => ⟨.inl a⟩
  edge := H.free.elim fun a => ⟨.inl a⟩
  counts := by rw [card_free, card_edges, Nat.succ_mul]; omega
  simple := lift_simple H.simple H.proper
  proper := lift_proper H.proper
  live := lift_live H
  colors := lift_colors H
  conn := lift_conn H

end TuranLift.Step
