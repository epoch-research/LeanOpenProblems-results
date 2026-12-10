import Submission.RootTemplate

namespace Erdos571.RootTemplate

variable (P : RootTemplate)

private theorem side_oldVertex {k : ℕ} (v : P.R ⊕ P.U) :
    P.nextSide k (P.old v) = oldColor k (P.side v) := by
  cases v <;> rfl

/-- Colors alternate by position all along a corridor, including its old endpoints. -/
private theorem side_segment {k : ℕ} (e : P.E) (q : Fin (k+1)) :
    P.nextSide k (P.segVert e q) = decide (q.val % 2 = 1) := by
  by_cases h₀ : q.val = 0
  · simp [segVert, h₀, side_oldVertex, P.side_l, oldColor]
  · by_cases hₖ : q.val = k
    · simp [segVert, hₖ, show k ≠ 0 by omega, side_oldVertex, P.side_h, oldColor]
    · have hq : q.val - 1 + 1 = q.val := by omega
      simp [segVert, h₀, hₖ, nextSide, mid, hq]

private theorem raw_colors {k : ℕ} (d : P.NextE k) :
    P.nextSide k (P.fstEnd d) ≠ P.nextSide k (P.sndEnd d) := by
  rcases d with u | ⟨e, j⟩
  · change (!(oldColor k (P.side (.inr u)))) ≠ oldColor k (P.side (.inr u))
    cases oldColor k (P.side (.inr u)) <;> decide
  · change P.nextSide k (P.segVert e j.castSucc) ≠ P.nextSide k (P.segVert e j.succ)
    simp only [side_segment, Fin.val_castSucc, Fin.val_succ]
    by_cases h : j.val % 2 = 1
    · have h' : (j.val+1) % 2 ≠ 1 := by omega
      simp [h, h']
    · have h' : (j.val+1) % 2 = 1 := by omega
      simp [h, h']

private theorem ordered_colors {k : ℕ} (d : P.NextE k) :
    P.nextSide k (P.nextL k d) = false ∧ P.nextSide k (P.nextH k d) = true := by
  have h := raw_colors P d
  cases h₁ : P.nextSide k (P.fstEnd d) <;> cases h₂ : P.nextSide k (P.sndEnd d) <;>
    simp_all [nextL, nextH]

private theorem oldVertex_injective {k : ℕ} : Function.Injective (P.old (k := k)) := by
  exact Sum.map_injective.mpr ⟨Sum.inr_injective, Sum.inl_injective⟩

private theorem hub_ne_oldVertex {k : ℕ} (s : Bool) (v : P.R ⊕ P.U) :
    P.hub (k := k) s ≠ P.old v := by
  cases v <;> intro h <;> cases h

private theorem hub_ne_segment {k : ℕ} (s : Bool) (e : P.E) (q : Fin (k+1)) :
    P.hub s ≠ P.segVert e q := by
  unfold segVert
  split
  · exact hub_ne_oldVertex P s _
  · split
    · exact hub_ne_oldVertex P s _
    · intro h; cases h

/-- Forget the label of a corridor but retain the distance from its old low endpoint.
This is well-defined on old vertices because every old edge goes from `false` to `true`. -/
private def corridorLevel (k : ℕ) : P.NextV k → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr r) => if P.side (.inl r) then k else 0
  | .inr (.inl u) => if P.side (.inr u) then k else 0
  | .inr (.inr (_,j)) => j.val + 1

private theorem level_oldVertex {k : ℕ} (v : P.R ⊕ P.U) :
    corridorLevel P k (P.old v) = (if P.side v then k else 0) := by
  cases v <;> rfl

private theorem level_segment {k : ℕ} (e : P.E) (q : Fin (k+1)) :
    corridorLevel P k (P.segVert e q) = q.val := by
  by_cases h₀ : q.val = 0
  · simp [segVert, h₀, level_oldVertex, P.side_l]
  · by_cases hₖ : q.val = k
    · simp [segVert, hₖ, show k ≠ 0 by omega, level_oldVertex, P.side_h]
    · simp [segVert, h₀, hₖ, corridorLevel, mid]
      omega

private theorem label_of_interior {k : ℕ} {e f : P.E} {q : Fin (k+1)}
    (h₀ : q.val ≠ 0) (hₖ : q.val ≠ k) (h : P.segVert e q = P.segVert f q) : e = f := by
  simpa [segVert, h₀, hₖ, mid] using h

/-- Once the step is known, a private midpoint identifies its corridor. The only
step lacking such a point joins the two old endpoints, which identify the old edge. -/
private theorem label_of_step {k : ℕ} {e f : P.E} (j : Fin k)
    (h₁ : P.segVert e j.castSucc = P.segVert f j.castSucc)
    (h₂ : P.segVert e j.succ = P.segVert f j.succ) : e = f := by
  by_cases hj : j.val = 0
  · by_cases hl : j.val + 1 = k
    · have ha : P.old (k := k) (P.l e) = P.old (P.l f) := by
        simpa [segVert, hj] using h₁
      have hb : P.old (k := k) (P.h e) = P.old (P.h f) := by
        simpa [segVert, hl, show k ≠ 0 by omega] using h₂
      exact P.inj (Prod.ext (oldVertex_injective P ha) (oldVertex_injective P hb))
    · exact label_of_interior P (by simp) hl h₂
  · exact label_of_interior P hj (Nat.ne_of_lt j.isLt) h₁

private theorem hubEdge_ne_corridor {k : ℕ} (u : P.U) (e : P.E) (j : Fin k) :
    s(P.fstEnd (.inl u), P.sndEnd (.inl u)) ≠ s(P.segVert e j.castSucc, P.segVert e j.succ) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, _⟩
  · exact hub_ne_segment P _ _ _ h₁
  · exact hub_ne_segment P _ _ _ h₁

private theorem raw_injective {k : ℕ} :
    Function.Injective (fun d : P.NextE k => s(P.fstEnd d, P.sndEnd d)) := by
  rintro (u | ⟨e, j⟩) (v | ⟨f, i⟩) h
  · rcases Sym2.eq_iff.mp h with ⟨_, h₂⟩ | ⟨h₁, _⟩
    · simpa [sndEnd, old] using h₂
    · exact (hub_ne_oldVertex P _ _ h₁).elim
  · exact (hubEdge_ne_corridor P u f i h).elim
  · exact (hubEdge_ne_corridor P v e j h.symm).elim
  · change s(P.segVert e j.castSucc, P.segVert e j.succ) =
        s(P.segVert f i.castSucc, P.segVert f i.succ) at h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hj : j = i := Fin.ext (by
        simpa only [level_segment, Fin.val_castSucc] using congrArg (corridorLevel P k) h₁)
      subst i
      have hef := label_of_step P j h₁ h₂
      subst f
      rfl
    · have h₃ := congrArg (corridorLevel P k) h₁
      have h₄ := congrArg (corridorLevel P k) h₂
      simp only [level_segment, Fin.val_castSucc, Fin.val_succ] at h₃ h₄
      omega

private theorem unordered_ordered {k : ℕ} (d : P.NextE k) :
    s(P.nextL k d, P.nextH k d) = s(P.fstEnd d, P.sndEnd d) := by
  cases h : P.nextSide k (P.fstEnd d) <;> simp [nextL, nextH, h]

private theorem interior_nonroot {k : ℕ} (e : P.E) {q : Fin (k+1)}
    (h₀ : q.val ≠ 0) (hₖ : q.val ≠ k) : ∃ u, P.segVert e q = .inr u := by
  simp [segVert, h₀, hₖ, mid]

private theorem raw_nonroot {k : ℕ} (hk : 1 ≤ k) (d : P.NextE k) :
    (∃ u, P.fstEnd d = .inr u) ∨ (∃ u, P.sndEnd d = .inr u) := by
  rcases d with u | ⟨e, j⟩
  · exact Or.inr ⟨.inl u, rfl⟩
  · by_cases hj : j.val = 0
    · by_cases hl : j.val+1 = k
      · rcases P.nonroot e with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact Or.inl ⟨.inl u, by simp [fstEnd, segVert, hj, hu, old]⟩
        · exact Or.inr ⟨.inl u, by simp [sndEnd, segVert, hl, Nat.ne_of_gt hk, hu, old]⟩
      · exact Or.inr (interior_nonroot P e (q := j.succ) (by simp) hl)
    · exact Or.inl (interior_nonroot P e (q := j.castSucc) hj (Nat.ne_of_lt j.isLt))

/-- Orienting the hub and corridor edges by their new colors gives a rooted template. -/
theorem nextLaws (P : RootTemplate) (k : ℕ) (hk : 1 ≤ k) : P.NextLaws k := by
  refine ⟨fun d => (ordered_colors P d).1, fun d => (ordered_colors P d).2, ?_, ?_⟩
  · intro d d' h
    apply raw_injective P
    exact (unordered_ordered P d).symm.trans
      ((congrArg (fun p : P.NextV k × P.NextV k => s(p.1, p.2)) h).trans (unordered_ordered P d'))
  · intro d
    have h := raw_nonroot P hk d
    cases hc : P.nextSide k (P.fstEnd d) with
    | false => simpa [nextL, nextH, hc] using h
    | true => simpa [nextL, nextH, hc] using h.symm

/-- Both colors still occur away from the roots. If `k > 1`, a first midpoint is true
and any old false interior vertex remains false. -/
theorem grow_both (P : RootTemplate) (k : ℕ) (hk : 1 ≤ k) (law : P.NextLaws k)
    (both : P.Both) (he : Nonempty P.E) : (P.grow k law).Both := by
  change ∀ s : Bool, ∃ u : P.NextU k, P.nextSide k (.inr u) = s
  intro s
  by_cases h₁ : k = 1
  · obtain ⟨u, hu⟩ := both s
    exact ⟨.inl u, by simpa [nextSide, oldColor, h₁] using hu⟩
  · cases s with
    | false =>
      obtain ⟨u, hu⟩ := both false
      exact ⟨.inl u, by simp [nextSide, oldColor, hu]⟩
    | true =>
      obtain ⟨e⟩ := he
      exact ⟨.inr (e, ⟨0, by omega⟩), rfl⟩

theorem grow_cardU (P : RootTemplate) (k : ℕ) (law : P.NextLaws k) :
    Fintype.card (P.grow k law).U = Fintype.card P.U + (k - 1) * Fintype.card P.E := by
  change Fintype.card (P.U ⊕ P.E × Fin (k - 1)) = _
  simp [Nat.mul_comm]

theorem grow_cardE (P : RootTemplate) (k : ℕ) (law : P.NextLaws k) :
    Fintype.card (P.grow k law).E = Fintype.card P.U + k * Fintype.card P.E := by
  change Fintype.card (P.U ⊕ P.E × Fin k) = _
  simp [Nat.mul_comm]

#print axioms nextLaws
#print axioms grow_both
#print axioms grow_cardU
#print axioms grow_cardE

end Erdos571.RootTemplate
