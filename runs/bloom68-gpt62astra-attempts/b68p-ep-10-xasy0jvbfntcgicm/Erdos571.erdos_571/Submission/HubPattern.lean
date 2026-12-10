import Submission.Defs

/-! The full two-apex operation as an oriented `Pat`. The path parameter is always
its number of interiors, including zero. -/

namespace Erdos571
open Function

/-- No two edge indices have the same oriented endpoint pair. -/
abbrev Pat.Simple (F : Pat) : Prop := Injective (fun e => (F.l e, F.r e))

/-- The orientation in `Pat` rules out a coincidence in reverse order as well. -/
theorem Pat.Simple.unordered {F : Pat} (h : F.Simple) :
    Injective (fun e => s(F.l e, F.r e)) := by
  intro e e' he
  rcases Sym2.eq_iff.mp he with ⟨hl,hr⟩ | ⟨hl,_⟩
  · exact h (Prod.ext hl hr)
  · have := congrArg F.side hl
    simp [F.side_l, F.side_r] at this

/-- Parity as a colour, starting at `false`. -/
def hubParity : ℕ → Bool
  | 0 => false
  | n+1 => !hubParity n

abbrev HubE (F : Pat) (k : ℕ) := F.V ⊕ (F.E × Fin (k+1))

/-- New colours: a left old vertex has colour 0, a right old vertex the parity of
`k+1`. An apex has the opposite of its old class's *new* colour. -/
def hubSide (F : Pat) (k : ℕ) : HubV F k → Bool
  | .inl s => !(s && hubParity (k+1))
  | .inr (.inl v) => F.side v && hubParity (k+1)
  | .inr (.inr (_,i)) => hubParity (i.val+1)

/-- First endpoint before orienting the edge by `hubSide`. -/
def hubFirst (F : Pat) (k : ℕ) : HubE F k → HubV F k
  | .inl v => .inl (F.side v)
  | .inr (e,j) => hubPos F k e j.val

/-- Second endpoint before orienting the edge by `hubSide`. -/
def hubSecond (F : Pat) (k : ℕ) : HubE F k → HubV F k
  | .inl v => .inr (.inl v)
  | .inr (e,j) => hubPos F k e (j.val+1)

@[simp] theorem hubPos_zero (F : Pat) (k : ℕ) (e : F.E) :
    hubPos F k e 0 = .inr (.inl (F.l e)) := by simp [hubPos]

@[simp] theorem hubPos_last (F : Pat) (k : ℕ) (e : F.E) :
    hubPos F k e (k+1) = .inr (.inl (F.r e)) := by simp [hubPos]

@[simp] theorem hubPos_inner (F : Pat) (k : ℕ) (e : F.E) (i : Fin k) :
    hubPos F k e (i.val+1) = .inr (.inr (e,i)) := by
  simp [hubPos, i.isLt]

theorem hubSide_pos (F : Pat) (k : ℕ) (e : F.E) (j : ℕ) (hj : j ≤ k+1) :
    hubSide F k (hubPos F k e j) = hubParity j := by
  cases j with
  | zero => simp [hubSide, F.side_l, hubParity]
  | succ i =>
    by_cases hi : i < k
    · rw [hubPos_inner F k e ⟨i,hi⟩]; rfl
    · obtain rfl : i = k := by omega
      simp [hubSide, F.side_r]

theorem hubSide_second (F : Pat) (k : ℕ) (e : HubE F k) :
    hubSide F k (hubSecond F k e) = !(hubSide F k (hubFirst F k e)) := by
  rcases e with v | ⟨e,j⟩
  · simp [hubFirst, hubSecond, hubSide]
  · simp only [hubFirst, hubSecond]
    rw [hubSide_pos _ _ _ _ (by omega), hubSide_pos _ _ _ _ (by omega)]; rfl

/-- The full augmentation. No apex incidence is omitted, even at a shared root. -/
def hub (F : Pat) (k : ℕ) : Pat where
  V := HubV F k
  E := HubE F k
  l e := if hubSide F k (hubFirst F k e) then hubSecond F k e else hubFirst F k e
  r e := if hubSide F k (hubFirst F k e) then hubFirst F k e else hubSecond F k e
  side := hubSide F k
  side_l e := by cases h : hubSide F k (hubFirst F k e) <;> simp [h, hubSide_second]
  side_r e := by cases h : hubSide F k (hubFirst F k e) <;> simp [h, hubSide_second]

/-- For symmetric relations one can use the unoriented endpoints. -/
theorem hub_rel_iff (F : Pat) (k : ℕ) (P : HubV F k → HubV F k → Prop) (hs : ∀ ⦃u v⦄, P u v → P v u)
    (e : HubE F k) :
    P ((hub F k).l e) ((hub F k).r e) ↔ P (hubFirst F k e) (hubSecond F k e) := by
  dsimp only [hub]
  split
  · exact ⟨fun h => hs h, fun h => hs h⟩
  · rfl

theorem hub_in_iff (F : Pat) (k : ℕ) {X : Type} (G : SimpleGraph X) :
    (hub F k).In G ↔ HubIn F k G := by
  constructor
  · rintro ⟨f,hf,he⟩
    have raw := fun e => (hub_rel_iff F k (fun u v => G.Adj (f u) (f v))
      (fun _ _ h => h.symm) e).mp (he e)
    exact ⟨f,hf,fun v => raw (.inl v),fun e j hj => raw (.inr (e,⟨j,by omega⟩))⟩
  · rintro ⟨f,hf,ha,hp⟩
    refine ⟨f,hf,fun e => (hub_rel_iff F k (fun u v => G.Adj (f u) (f v))
      (fun _ _ h => h.symm) e).mpr ?_⟩
    rcases e with v | ⟨e,i⟩
    · exact ha v
    · exact hp e i.val (by omega)

/-- Used only to distinguish path steps: unlike the side, the level does not wrap. -/
private def level (F : Pat) (k : ℕ) : HubV F k → ℕ
  | .inl _ => 0
  | .inr (.inl v) => if F.side v then k+1 else 0
  | .inr (.inr (_,i)) => i.val+1

private theorem level_pos (F : Pat) (k : ℕ) (e : F.E) (j : ℕ) (hj : j ≤ k+1) :
    level F k (hubPos F k e j) = j := by
  cases j with
  | zero => simp [level, F.side_l]
  | succ i =>
    by_cases hi : i < k
    · rw [hubPos_inner F k e ⟨i,hi⟩]; rfl
    · obtain rfl : i = k := by omega
      simp [level, F.side_r]

private theorem path_steps_injective (F : Pat) (k : ℕ) (hs : F.Simple) :
    Injective (fun p : F.E × Fin (k+1) => s(hubPos F k p.1 p.2.val, hubPos F k p.1 (p.2.val+1))) := by
  rintro ⟨e,i⟩ ⟨d,j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have ht := congrArg (level F k) h₁
    simp only [level_pos _ _ _ _ (Nat.le_of_lt i.isLt), level_pos _ _ _ _ (Nat.le_of_lt j.isLt)] at ht
    obtain rfl : i = j := Fin.ext ht
    suffices e = d by subst d; rfl
    by_cases hz : i.val = 0
    · by_cases hk : k = 0
      · subst k
        simp at h₁ h₂
        exact hs (Prod.ext h₁ h₂)
      · let m : Fin k := ⟨0, by omega⟩
        rw [hz, hubPos_inner F k e m, hubPos_inner F k d m] at h₂
        exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h₂))).1
    · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hz
      let m : Fin k := ⟨n, by omega⟩
      rw [hn, hubPos_inner F k e m, hubPos_inner F k d m] at h₁
      exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h₁))).1
  · have ht := congrArg (level F k) h₁
    have hu := congrArg (level F k) h₂
    dsimp only at ht hu
    rw [level_pos _ _ _ _ (by omega), level_pos _ _ _ _ (by omega)] at ht hu
    omega

private theorem pos_ne_apex (F : Pat) (k : ℕ) (e : F.E) (j : ℕ) (s : Bool) :
    hubPos F k e j ≠ .inl s := by unfold hubPos; split_ifs <;> simp

private theorem hub_raw_injective (F : Pat) (k : ℕ) (hs : F.Simple) :
    Injective (fun e => s(hubFirst F k e, hubSecond F k e)) := by
  have disj (v : F.V) (e : F.E) (i : Fin (k+1)) :
      s(hubFirst F k (.inl v), hubSecond F k (.inl v)) ≠
        s(hubFirst F k (.inr (e,i)), hubSecond F k (.inr (e,i))) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h,_⟩ | ⟨h,_⟩ <;> exact pos_ne_apex F k e _ _ h.symm
  intro x y h
  rcases x with v | ⟨e,i⟩ <;> rcases y with w | ⟨d,j⟩
  · simp [hubFirst, hubSecond] at h
    exact congrArg Sum.inl h.2
  · exact False.elim (disj v d j h)
  · exact False.elim (disj w e i h.symm)
  · exact congrArg Sum.inr (path_steps_injective F k hs h)

theorem hub_simple (F : Pat) (k : ℕ) (hs : F.Simple) : (hub F k).Simple := by
  have unor (e : HubE F k) : s((hub F k).l e, (hub F k).r e) = s(hubFirst F k e, hubSecond F k e) := by
    dsimp only [hub]; split <;> simp_all [Sym2.eq_swap]
  intro e d h
  have hpair : s((hub F k).l e, (hub F k).r e) = s((hub F k).l d, (hub F k).r d) := by
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
  exact hub_raw_injective F k hs ((unor e).symm.trans (hpair.trans (unor d)))

/-- Both apices are tied to one another via any old edge; no connectivity
assumption on `F` is needed. -/
theorem hub_aligned (F : Pat) (k : ℕ) (he : Nonempty F.E) : (hub F k).Aligned := by
  intro c hc
  let d (v : HubV F k) := c v ^^ hubSide F k v
  have edge (e : HubE F k) : d (hubFirst F k e) = d (hubSecond F k e) := by
    have hn := (hub_rel_iff F k (fun u v => c u ≠ c v) (fun _ _ h => h.symm) e).mp (hc e)
    dsimp only [d]; rw [hubSide_second]
    cases h₁ : c (hubFirst F k e) <;> cases h₂ : c (hubSecond F k e) <;>
      cases h₃ : hubSide F k (hubFirst F k e) <;> simp_all
  have path (e : F.E) (j : ℕ) (hj : j ≤ k+1) :
      d (hubPos F k e j) = d (.inr (.inl (F.l e))) := by
    induction j with
    | zero => simp
    | succ i ih => exact (edge (.inr (e,⟨i,by omega⟩))).symm.trans (ih (by omega))
  obtain ⟨e₀⟩ := he
  have apex (s : Bool) : d (.inl s) = d (.inl false) := by
    cases s
    · rfl
    · calc
        _ = d (.inr (.inl (F.r e₀))) := by simpa [hubFirst, hubSecond, F.side_r] using edge (.inl (F.r e₀))
        _ = d (.inr (.inl (F.l e₀))) := by simpa using path e₀ (k+1) le_rfl
        _ = _ := by simpa [hubFirst, hubSecond, F.side_l] using (edge (.inl (F.l e₀))).symm
  have old (v : F.V) : d (.inr (.inl v)) = d (.inl false) := (edge (.inl v)).symm.trans (apex _)
  refine ⟨d (.inl false), fun v => ?_⟩
  have all : d v = d (.inl false) := by
    rcases v with s | (v | ⟨e,i⟩)
    · exact apex s
    · exact old v
    · rw [← hubPos_inner]; exact (path e (i.val+1) (by omega)).trans (old _)
  rw [← all]; change c v = ((c v ^^ hubSide F k v) ^^ hubSide F k v)
  cases c v <;> cases hubSide F k v <;> rfl

theorem hub_edge_of_vertex (F : Pat) (k : ℕ) (hv : Nonempty F.V) : Nonempty (hub F k).E :=
  hv.elim fun v => ⟨.inl v⟩

theorem hub_edge_iff (F : Pat) (k : ℕ) : Nonempty (hub F k).E ↔ Nonempty F.V := by
  refine ⟨?_, hub_edge_of_vertex F k⟩
  rintro ⟨v | ⟨e,_⟩⟩
  · exact ⟨v⟩
  · exact ⟨F.l e⟩

theorem hub_edge (F : Pat) (k : ℕ) (he : Nonempty F.E) : Nonempty (hub F k).E :=
  he.elim fun e => ⟨.inl (F.l e)⟩

end Erdos571
