import Submission.Template

/-! # Replacing each old edge by a private path and adjoining two shared roots

`s` counts the new vertices in each path, so its length is `s+1`; `Template.step` takes the
length itself. The apices see precisely original *unrooted* vertices of the given old color. -/

namespace E571.Template
open SimpleGraph Function

variable (F : Template)

abbrev SRoot := F.Root ⊕ Bool
abbrev SFree (s : ℕ) := F.Free ⊕ F.Edge × Fin s
abbrev SV (s : ℕ) := F.SRoot ⊕ F.SFree s
abbrev SI (s : ℕ) := (F.Edge × Fin (s+1)) ⊕ F.Free

def old (s : ℕ) : F.Vertex ↪ F.SV s := Function.Embedding.inl.sumMap Function.Embedding.inl

def apex (s : ℕ) (c : Bool) : F.SV s := .inl (.inr c)
def inside {s : ℕ} (e : F.Edge) (d : Fin s) : F.SV s := .inr (.inr (e,d))

/-- The ordered vertices along the path belonging to one old (canonically oriented) edge. -/
def point (s : ℕ) (e : F.Edge) : Fin (s+2) → F.SV s :=
  Fin.cases (F.old s (F.l e)) (Fin.lastCases (F.old s (F.r e)) (F.inside e))

@[simp] theorem point_zero (s : ℕ) (e : F.Edge) : F.point s e 0 = F.old s (F.l e) := rfl
@[simp] theorem point_last (s : ℕ) (e : F.Edge) :
    F.point s e (Fin.last (s+1)) = F.old s (F.r e) := by
  rw [← Fin.succ_last]; simp only [point,Fin.cases_succ,Fin.lastCases_last]
@[simp] theorem point_inside {s : ℕ} (e : F.Edge) (d : Fin s) :
    F.point s e d.castSucc.succ = F.inside e d := by simp [point]

theorem point_cases {s : ℕ} (i : Fin (s+2)) :
    i = 0 ∨ i = Fin.last (s+1) ∨ ∃ d : Fin s, i = d.castSucc.succ := by
  by_cases h₀ : i.val = 0
  · exact .inl (Fin.ext h₀)
  by_cases hl : i.val = s+1
  · exact .inr (.inl (Fin.ext hl))
  exact .inr (.inr ⟨⟨i.val-1,by omega⟩, Fin.ext (by simp; omega)⟩)

/-- Rank along a path. An original vertex may belong to many paths, but its rank is always
zero on the old left side and always `s+1` on the old right side. -/
private def rank (s : ℕ) : F.SV s → ℕ
  | .inl (.inl r) => if F.color (.inl r) then s+1 else 0
  | .inl (.inr _) => s+2
  | .inr (.inl a) => if F.color (.inr a) then s+1 else 0
  | .inr (.inr z) => z.2.val+1

private theorem rank_old (s : ℕ) (v : F.Vertex) :
    F.rank s (F.old s v) = if F.color v then s+1 else 0 := by cases v <;> rfl

private theorem rank_point {s : ℕ} (e : F.Edge) (i) : F.rank s (F.point s e i) = i.val := by
  rcases point_cases i with rfl|rfl|⟨d,rfl⟩
  · simp [F.rank_old]
  · simp [F.rank_old]
  · rw [F.point_inside]; rfl

theorem point_injective (s : ℕ) (e : F.Edge) : Injective (F.point s e) := by
  intro i j h
  exact Fin.ext (by simpa only [F.rank_point] using congrArg (F.rank s) h)

private theorem point_ne_apex {s : ℕ} (e : F.Edge) (i) (c) : F.point s e i ≠ F.apex s c := by
  intro eq
  have h := congrArg (F.rank s) eq
  rw [F.rank_point] at h
  change i.val = s+2 at h
  omega

def ends (s : ℕ) : F.SI s → F.SV s × F.SV s
  | .inl (e,j) => (F.point s e j.castSucc, F.point s e j.succ)
  | .inr a => (F.apex s (F.color (.inr a)), F.old s (.inr a))

private def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- After an even subdivision all originals have the same color. An apex gets the opposite
of its neighbors' new color, not necessarily the opposite of their old color. -/
def stepColor (s : ℕ) : F.SV s → Bool
  | .inl (.inr c) => !(oddBit (if c then s+1 else 0))
  | v => oddBit (F.rank s v)

private theorem stepColor_old (s : ℕ) (v : F.Vertex) :
    F.stepColor s (F.old s v) = oddBit (if F.color v then s+1 else 0) := by cases v <;> rfl

private theorem stepColor_point {s : ℕ} (e : F.Edge) (i) :
    F.stepColor s (F.point s e i) = oddBit i.val := by
  rcases point_cases i with rfl|rfl|⟨d,rfl⟩
  · simp [F.stepColor_old]
  · simp [F.stepColor_old]
  · rw [F.point_inside]; rfl

private theorem oddBit_succ (n : ℕ) : oddBit n ≠ oddBit (n+1) := by
  by_cases h : n%2=1
  · simp [oddBit,h]; omega
  · simp [oddBit,h]; omega

private theorem ends_proper (s : ℕ) (z : F.SI s) :
    F.stepColor s (F.ends s z).1 ≠ F.stepColor s (F.ends s z).2 := by
  rcases z with ⟨e,j⟩|a
  · simpa only [ends,stepColor_point,Fin.val_castSucc,Fin.val_succ] using! oddBit_succ j.val
  · change (!(oddBit (if F.color (.inr a) then s+1 else 0))) ≠ F.stepColor s (F.old s (.inr a))
    rw [F.stepColor_old]; simp

def subgraph (s : ℕ) : SimpleGraph (F.SV s) :=
  pairGraph (F.ends s) (fun z eq => F.ends_proper s z (congrArg (F.stepColor s) eq))

theorem ends_adj (s : ℕ) (z : F.SI s) : (F.subgraph s).Adj (F.ends s z).1 (F.ends s z).2 :=
  ⟨z,.inl rfl⟩

theorem path_adj {s : ℕ} (e : F.Edge) (j : Fin (s+1)) :
    (F.subgraph s).Adj (F.point s e j.castSucc) (F.point s e j.succ) := F.ends_adj _ (.inl (e,j))

theorem apex_adj (s : ℕ) (a : F.Free) :
    (F.subgraph s).Adj (F.apex s (F.color (.inr a))) (F.old s (.inr a)) := F.ends_adj s (.inr a)

/-- This is the entire neighborhood of the new apex: old unshared originals on its own
old side, and no old roots, path interiors, other apices, or vertices in a new color class. -/
theorem apex_adj_iff (s : ℕ) (c : Bool) (v : F.SV s) :
    (F.subgraph s).Adj (F.apex s c) v ↔ ∃ a : F.Free, F.color (.inr a) = c ∧ F.old s (.inr a) = v := by
  constructor
  · rintro ⟨z,h|h⟩ <;> rcases z with ⟨e,i⟩|a
    · exact (F.point_ne_apex e i.castSucc c (congrArg Prod.fst h)).elim
    · exact ⟨a,Sum.inr.inj (Sum.inl.inj (congrArg Prod.fst h)),congrArg Prod.snd h⟩
    · exact (F.point_ne_apex e i.succ c (congrArg Prod.snd h)).elim
    · have eq : F.old s (.inr a) = F.apex s c := congrArg Prod.snd h
      contradiction
  · rintro ⟨a,rfl,rfl⟩
    exact F.apex_adj s a

/-- The catalogue is exhaustive: there are no other edges. -/
theorem subgraph_adj_iff {s : ℕ} {v w : F.SV s} :
    (F.subgraph s).Adj v w ↔ ∃ z : F.SI s, F.ends s z = (v,w) ∨ F.ends s z = (w,v) := Iff.rfl

private theorem path_pair_inj {s : ℕ} (e f : F.Edge) (j : Fin (s+1))
    (h₁ : F.point s e j.castSucc = F.point s f j.castSucc)
    (h₂ : F.point s e j.succ = F.point s f j.succ) : e = f := by
  have recover (i : Fin (s+2)) (hi : F.point s e i = F.point s f i) {d : Fin s}
      (eq : i = d.castSucc.succ) : e = f := by
    rw [eq, F.point_inside, F.point_inside] at hi
    exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj hi))
  rcases point_cases j.castSucc with hz|hl|⟨d,hd⟩
  · rcases point_cases j.succ with hz'|hl'|⟨d,hd⟩
    · exact (Fin.succ_ne_zero j hz').elim
    · rw [hz,F.point_zero,F.point_zero] at h₁
      rw [hl',F.point_last,F.point_last] at h₂
      exact Subtype.ext (Prod.ext ((F.old s).injective h₁) ((F.old s).injective h₂))
    · exact recover _ h₂ hd
  · exact (Fin.castSucc_ne_last j hl).elim
  · exact recover _ h₁ hd

private theorem ends_inj (s : ℕ) (z z' : F.SI s)
    (h : F.ends s z = F.ends s z' ∨ F.ends s z = (F.ends s z').swap) : z = z' := by
  rcases z with ⟨e,i⟩|a <;> rcases z' with ⟨f,j⟩|b
  · have rk (x) (y) (hxy : F.point s e x = F.point s f y) : x.val = y.val := by
      simpa only [F.rank_point] using congrArg (F.rank s) hxy
    rcases h with h|h
    · have hij : i = j := Fin.ext (rk i.castSucc j.castSucc (congrArg Prod.fst h))
      subst j
      rw [F.path_pair_inj e f i (congrArg Prod.fst h) (congrArg Prod.snd h)]
    · have h₁ := rk i.castSucc j.succ (congrArg Prod.fst h)
      have h₂ := rk i.succ j.castSucc (congrArg Prod.snd h)
      simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
      omega
  · rcases h with h|h
    · exact (F.point_ne_apex e i.castSucc (F.color (.inr b)) (congrArg Prod.fst h)).elim
    · exact (F.point_ne_apex e i.succ (F.color (.inr b)) (congrArg Prod.snd h)).elim
  · rcases h with h|h
    · exact (F.point_ne_apex f j.castSucc (F.color (.inr a)) (congrArg Prod.fst h).symm).elim
    · exact (F.point_ne_apex f j.succ (F.color (.inr a)) (congrArg Prod.fst h).symm).elim
  · rcases h with h|h
    · exact congrArg Sum.inr (Sum.inr.inj ((F.old s).injective (congrArg Prod.snd h)))
    · exact ((by simpa [ends,apex,old] using congrArg Prod.fst h : False)).elim

theorem subgraph_card (s : ℕ) : Nat.card (F.subgraph s).edgeSet = (s+1)*F.b + F.u := by
  have hc : Catalogues (F.ends s) (F.subgraph s) := fun _ _ => Iff.rfl
  rw [hc.card (F.ends_inj s), Nat.card_eq_fintype_card]
  simp only [SI,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,F.card_Edge,mul_comm]

private theorem ends_no_roots (s : ℕ) (e : F.SI s) (r₁ r₂ : F.SRoot) :
    F.ends s e ≠ (.inl r₁, .inl r₂) := by
  intro h
  rcases e with ⟨e,i⟩|a
  · have hl : F.point s e i.castSucc = .inl r₁ := congrArg Prod.fst h
    have hr : F.point s e i.succ = .inl r₂ := congrArg Prod.snd h
    rcases point_cases i.castSucc with hz|hL|⟨d,hd⟩
    · rcases point_cases i.succ with hz'|hL'|⟨d,hd⟩
      · exact Fin.succ_ne_zero i hz'
      · rw [hz,F.point_zero] at hl
        rw [hL',F.point_last] at hr
        have rooted {v : F.Vertex} {r : F.SRoot} (eq : F.old s v = .inl r) :
            ∃ r' : F.Root, v = .inl r' := by cases v <;> simp_all [old]
        obtain ⟨a,ha⟩ := rooted hl
        obtain ⟨b,hb⟩ := rooted hr
        have ha' : F.graph.Adj (F.l e) (F.r e) := e.2.1
        rw [ha,hb] at ha'; exact F.roots_indep a b ha'
      · rw [hd,F.point_inside] at hr; contradiction
    · exact Fin.castSucc_ne_last i hL
    · rw [hd,F.point_inside] at hl; contradiction
  · have he : F.old s (.inr a) = .inl r₂ := congrArg Prod.snd h
    contradiction

private theorem subgraph_connected (s : ℕ) : (F.subgraph s).Connected := by
  have along (e : F.Edge) (i : Fin (s+2)) : (F.subgraph s).Reachable (F.old s (F.l e)) (F.point s e i) := by
    induction i using Fin.induction with
    | zero => rw [F.point_zero]
    | succ j hj => exact hj.trans (F.path_adj e j).reachable
  have endReach (e : F.Edge) : (F.subgraph s).Reachable (F.old s (F.l e)) (F.old s (F.r e)) := by
    simpa only [point_last] using along e (Fin.last (s+1))
  have oldReach (v w : F.Vertex) : (F.subgraph s).Reachable (F.old s v) (F.old s w) := by
    obtain ⟨p⟩ := F.connected v w
    induction p with
    | nil => exact .rfl
    | @cons x y z h p ih =>
      obtain ⟨e,he|he⟩ := (F.edge_catalogue _ _).mp h
      · have hl : F.l e = x := congrArg Prod.fst he
        have hr : F.r e = y := congrArg Prod.snd he
        exact ((hl ▸ hr ▸ endReach e) : (F.subgraph s).Reachable (F.old s x) (F.old s y)).trans ih
      · have hl : F.l e = y := congrArg Prod.fst he
        have hr : F.r e = x := congrArg Prod.snd he
        exact ((hl ▸ hr ▸ (endReach e).symm) : (F.subgraph s).Reachable (F.old s x) (F.old s y)).trans ih
  obtain ⟨r₀⟩ := F.root_nonempty
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨F.old s (.inl r₀), ?_⟩
  rintro ((r|c)|(a|⟨e,d⟩))
  · exact oldReach _ (.inl r)
  · obtain ⟨a,ha⟩ := F.both c
    exact (oldReach _ (.inr a)).trans (ha ▸ (F.apex_adj s a).symm.reachable)
  · exact oldReach _ (.inr a)
  · simpa only [point_inside,inside] using (oldReach (.inl r₀) (F.l e)).trans (along e d.castSucc.succ)

/-- Subdivide into paths of length `s+1` and attach one new root to each old nonroot side. -/
noncomputable def stepSuc (s : ℕ) : Template where
  Root := F.SRoot
  Free := F.SFree s
  graph := F.subgraph s
  color := F.stepColor s
  proper := by
    rintro x y ⟨e,h|h⟩
    · simpa only [h] using! F.ends_proper s e
    · simpa only [h] using! (F.ends_proper s e).symm
  roots_indep := by rintro r q ⟨e,h|h⟩ <;> exact F.ends_no_roots s e _ _ h
  root_nonempty := ⟨.inr false⟩
  both := by
    rintro (_|_)
    · obtain ⟨a,h⟩ := F.both false
      exact ⟨.inl a, by simpa [old,h,oddBit] using F.stepColor_old s (.inr a)⟩
    · cases s with
      | zero =>
        obtain ⟨a,h⟩ := F.both true
        exact ⟨.inl a, by simpa [old,h,oddBit] using F.stepColor_old 0 (.inr a)⟩
      | succ s =>
        obtain ⟨e⟩ := F.edge_nonempty
        exact ⟨.inr (e,0),rfl⟩
  connected := F.subgraph_connected s
  budget := by
    rw [F.subgraph_card]
    simp only [SFree,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,F.card_Edge,u]
    nlinarith

/-- The length-`k` operation (including length one). -/
noncomputable def step : (k : ℕ) → 0 < k → Template
  | 0, h => False.elim (by omega)
  | s+1, _ => F.stepSuc s

@[simp] theorem step_succ (s : ℕ) (hk : 0 < s+1) : F.step (s+1) hk = F.stepSuc s := rfl

@[simp] theorem step_u (k : ℕ) (hk : 0 < k) : (F.step k hk).u = F.u + (k-1)*F.b := by
  cases k with
  | zero => omega
  | succ s =>
    change Fintype.card (F.Free ⊕ F.Edge × Fin s) = _
    simp [F.card_Edge,mul_comm]

@[simp] theorem step_b (k : ℕ) (hk : 0 < k) : (F.step k hk).b = k*F.b + F.u := by
  cases k with
  | zero => omega
  | succ s => exact F.subgraph_card s

theorem step_offset_ratio (k : ℕ) (hk : 0 < k) :
    (F.step k hk).offset = (F.b : ℚ) / (k*F.b + F.u) := by
  have hu : (0:ℚ) < F.u := by exact_mod_cast F.u_pos
  have hb : (0:ℚ) < F.b := by exact_mod_cast F.b_pos
  unfold offset
  rw [F.step_u k hk,F.step_b k hk]
  push_cast [Nat.cast_sub hk]
  field_simp; ring

theorem step_offset (k : ℕ) (hk : 0 < k) :
    (F.step k hk).offset = 1 / (k + 1 - F.offset) := by
  rw [F.step_offset_ratio k hk]
  unfold offset
  have hb : (0:ℚ) < F.b := by exact_mod_cast F.b_pos
  have hu : (0:ℚ) < F.u := by exact_mod_cast F.u_pos
  have hd : 0 < (k:ℚ) + 1 - (1 - F.u/F.b) := by
    linarith [div_pos hu hb, (Nat.cast_nonneg k : (0:ℚ) ≤ k)]
  rw [div_eq_div_iff (by positivity) hd.ne']
  field_simp
  ring

end E571.Template
