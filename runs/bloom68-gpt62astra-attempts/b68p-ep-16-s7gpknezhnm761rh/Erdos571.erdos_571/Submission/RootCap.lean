import Submission.Cap

/-! The rooted version of `Pat.cap`. Both hubs are shared roots, even if one is
isolated. Only old private vertices receive spokes. -/

namespace E571.RP

variable (P : RP)

@[simp] theorem power_col_place {p : ℕ} (i : Fin p) (v : P.R ⊕ P.U) :
    (P.power p).col (P.place i v) = P.col v := by cases v <;> rfl

theorem power_bip (p : ℕ) (hb : P.Bip) : (P.power p).Bip := by
  rintro ⟨i, e⟩
  change (P.power p).col (P.place i (P.l e)) ≠ (P.power p).col (P.place i (P.r e))
  simpa only [power_col_place] using hb e

private abbrev CapV (k : ℕ) := (P.R ⊕ Bool) ⊕ (P.U ⊕ (P.E × Fin k))

private def old (k : ℕ) : P.R ⊕ P.U → CapV P k
  | .inl r => .inl (.inl r)
  | .inr u => .inr (.inl u)

private def start (e : P.E) := if P.col (P.l e) then P.r e else P.l e
private def stop (e : P.E) := if P.col (P.l e) then P.l e else P.r e

private def node (k : ℕ) (e : P.E) (i : Fin (k+2)) : CapV P k :=
  if i = 0 then old P k (start P e) else
    if h : i.val - 1 < k then .inr (.inr (e, ⟨i.val-1, h⟩)) else old P k (stop P e)

/-- Subdivide each old edge into `k+1` edges in the color order of `Pat.cap`.
The two new roots send spokes to the old private vertices of their respective old colors. -/
def cap (k : ℕ) : RP where
  R := P.R ⊕ Bool
  U := P.U ⊕ (P.E × Fin k)
  E := (P.E × Fin (k+1)) ⊕ P.U
  l := Sum.elim (fun (e,i) => node P k e i.castSucc) (fun u => .inl (.inr (P.col (.inr u))))
  r := Sum.elim (fun (e,i) => node P k e i.succ) (fun u => .inr (.inl u))
  col := Sum.elim (Sum.elim (fun r => oldCol k (P.col (.inl r))) (fun b => !(oldCol k b)))
    (Sum.elim (fun u => oldCol k (P.col (.inr u))) (fun q => decide (q.2.val % 2 = 0)))

@[simp] theorem card_cap_R (k : ℕ) : Fintype.card (P.cap k).R = Fintype.card P.R + 2 := by
  change Fintype.card (P.R ⊕ Bool) = _
  simp

@[simp] theorem card_cap_U (k : ℕ) :
    Fintype.card (P.cap k).U = Fintype.card P.U + Fintype.card P.E * k := by
  change Fintype.card (P.U ⊕ (P.E × Fin k)) = _
  simp

@[simp] theorem card_cap_E (k : ℕ) :
    Fintype.card (P.cap k).E = Fintype.card P.E * (k+1) + Fintype.card P.U := by
  change Fintype.card ((P.E × Fin (k+1)) ⊕ P.U) = _
  simp

private theorem start_stop (e : P.E) : s(start P e, stop P e) = s(P.l e, P.r e) := by
  cases h : P.col (P.l e) <;> simp [start, stop, h, Sym2.eq_swap]

private theorem colors (hb : P.Bip) (e : P.E) :
    P.col (start P e) = false ∧ P.col (stop P e) = true := by
  have h := hb e
  cases hl : P.col (P.l e) <;> cases hr : P.col (P.r e) <;> simp_all [start, stop]

@[simp] private theorem node_zero (k : ℕ) (e : P.E) : node P k e 0 = old P k (start P e) := by
  simp [node]

@[simp] private theorem node_inner {k : ℕ} (e : P.E) (j : Fin k) :
    node P k e j.succ.castSucc = .inr (.inr (e,j)) := by
  simp [node, Fin.ext_iff, j.isLt]

@[simp] private theorem node_last (k : ℕ) (e : P.E) :
    node P k e (Fin.last (k+1)) = old P k (stop P e) := by
  simp [node, Fin.ext_iff]

private theorem position_cases {k : ℕ} (i : Fin (k+2)) :
    i = 0 ∨ (∃ j : Fin k, i = j.succ.castSucc) ∨ i = Fin.last (k+1) := by
  refine Fin.cases (.inl rfl) (fun j => ?_) i
  exact Fin.lastCases (.inr (.inr rfl)) (fun t => .inr (.inl ⟨t, rfl⟩)) j

/-- For `k > 0` each segment has an interior endpoint, tagged by its old edge. -/
private theorem segment_inner {k : ℕ} (hk : 0 < k) (i : Fin (k+1)) :
    (∃ j : Fin k, i.castSucc = j.succ.castSucc) ∨ (∃ j : Fin k, i.succ = j.succ.castSucc) := by
  exact Fin.cases (.inr ⟨⟨0, hk⟩, rfl⟩) (fun j => .inl ⟨j, rfl⟩) i

@[simp] private theorem col_old (k : ℕ) (v : P.R ⊕ P.U) :
    (P.cap k).col (old P k v) = oldCol k (P.col v) := by cases v <;> rfl

private theorem col_node (hb : P.Bip) (k : ℕ) (e : P.E) (i : Fin (k+2)) :
    (P.cap k).col (node P k e i) = decide (i.val % 2 = 1) := by
  rcases position_cases i with rfl | ⟨j, rfl⟩ | rfl
  · simp [(colors P hb e).1, oldCol]
  · rw [node_inner]
    change decide (j.val % 2 = 0) = decide ((j.val+1) % 2 = 1)
    simp only [decide_eq_decide]; omega
  · simp only [node_last, col_old, (colors P hb e).2, oldCol, Bool.and_true, Fin.val_last,
      decide_eq_decide]; omega

theorem cap_bip (k : ℕ) (hb : P.Bip) : (P.cap k).Bip := by
  rintro (⟨e,i⟩ | u)
  · change (P.cap k).col (node P k e i.castSucc) ≠ (P.cap k).col (node P k e i.succ)
    simp only [col_node P hb, Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]; omega
  · change (!(oldCol k (P.col (.inr u)))) ≠ oldCol k (P.col (.inr u))
    simp

/-- A path node has level equal to its position along the oriented path. Hubs
are outside the range of all path levels. -/
private def level (k : ℕ) : CapV P k → ℕ
  | .inl (.inl r) => if P.col (.inl r) then k+1 else 0
  | .inl (.inr _) => k+2
  | .inr (.inl u) => if P.col (.inr u) then k+1 else 0
  | .inr (.inr (_,j)) => j.val+1

@[simp] private theorem level_old (k : ℕ) (v : P.R ⊕ P.U) :
    level P k (old P k v) = (if P.col v then k+1 else 0) := by cases v <;> rfl

private theorem level_node (hb : P.Bip) (k : ℕ) (e : P.E) (i : Fin (k+2)) :
    level P k (node P k e i) = i.val := by
  rcases position_cases i with rfl | ⟨j, rfl⟩ | rfl
  · simp [(colors P hb e).1]
  · rw [node_inner]; rfl
  · simp [(colors P hb e).2]

private theorem old_injective (k : ℕ) : Function.Injective (old P k) := by
  rintro (r | u) (s | v) h <;> cases h <;> rfl

/-- At a fixed segment index, the interior tag determines the old edge; for
`k = 0` we use simplicity of the old unordered edges instead. -/
private theorem recover_edge (hs : P.Simple) (k : ℕ) {e f : P.E} (i : Fin (k+1))
    (hl : node P k e i.castSucc = node P k f i.castSucc)
    (hr : node P k e i.succ = node P k f i.succ) : e = f := by
  cases k with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    change node P 0 e 0 = node P 0 f 0 at hl
    change node P 0 e (Fin.last 1) = node P 0 f (Fin.last 1) at hr
    rw [node_zero, node_zero] at hl
    rw [node_last, node_last] at hr
    apply hs
    change s(P.l e, P.r e) = s(P.l f, P.r f)
    rw [← start_stop P e, ← start_stop P f, old_injective P 0 hl, old_injective P 0 hr]
  | succ k =>
    rcases segment_inner (Nat.succ_pos k) i with ⟨j,h⟩ | ⟨j,h⟩
    · simpa only [h, node_inner, Sum.inr.injEq, Prod.mk.injEq, and_true] using hl
    · simpa only [h, node_inner, Sum.inr.injEq, Prod.mk.injEq, and_true] using hr

private theorem path_ne_spoke (hb : P.Bip) (k : ℕ) (e : P.E) (i : Fin (k+1)) (u : P.U) :
    s(node P k e i.castSucc, node P k e i.succ) ≠
      s(.inl (.inr (P.col (.inr u))), .inr (.inl u)) := by
  intro h
  have nh (j : Fin (k+2)) : node P k e j ≠ .inl (.inr (P.col (.inr u))) := by
    intro hj
    have hlev := congrArg (level P k) hj
    rw [level_node P hb] at hlev
    exact j.isLt.ne (hlev : j.val = k+2)
  rcases Sym2.eq_iff.mp h with h | h
  · exact nh _ h.1
  · exact nh _ h.2

theorem cap_simple (k : ℕ) (hb : P.Bip) (hs : P.Simple) : (P.cap k).Simple := by
  rintro (⟨e,i⟩ | u) (⟨f,j⟩ | v) h
  · change s(node P k e i.castSucc, node P k e i.succ) =
        s(node P k f j.castSucc, node P k f j.succ) at h
    rcases Sym2.eq_iff.mp h with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · have hij : i = j := Fin.ext (by
        simpa only [level_node P hb, Fin.val_castSucc] using congrArg (level P k) hl)
      subst j
      rw [recover_edge P hs k i hl hr]
    · have h₁ := congrArg (level P k) hl
      have h₂ := congrArg (level P k) hr
      simp only [level_node P hb, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
      omega
  · exact (path_ne_spoke P hb k e i v h).elim
  · exact (path_ne_spoke P hb k f j u h.symm).elim
  · change (s(.inl (.inr (P.col (.inr u))), .inr (.inl u)) : Sym2 (CapV P k)) =
        s(.inl (.inr (P.col (.inr v))), .inr (.inl v)) at h
    rcases Sym2.eq_iff.mp h with ⟨_,hr⟩ | ⟨hl,_⟩
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj hr))
    · cases hl

theorem cap_rootIndependent (k : ℕ) (hi : P.RootIndependent) : (P.cap k).RootIndependent := by
  rintro (⟨e,i⟩ | u)
  · change (∃ u, node P k e i.castSucc = .inr u) ∨ (∃ u, node P k e i.succ = .inr u)
    cases k with
    | zero =>
      obtain rfl : i = 0 := Fin.eq_zero i
      change (∃ u, node P 0 e 0 = .inr u) ∨ (∃ u, node P 0 e (Fin.last 1) = .inr u)
      rw [node_zero, node_last]
      have ho : (∃ u, start P e = .inr u) ∨ (∃ u, stop P e = .inr u) := by
        cases hc : P.col (P.l e) with
        | false => simpa only [start, stop, hc, Bool.false_eq_true, if_false] using hi e
        | true => simpa only [start, stop, hc, if_true] using (hi e).symm
      rcases ho with ⟨u,h⟩ | ⟨u,h⟩
      · exact .inl ⟨.inl u, by rw [h]; rfl⟩
      · exact .inr ⟨.inl u, by rw [h]; rfl⟩
    | succ k =>
      rcases segment_inner (Nat.succ_pos k) i with ⟨j,h⟩ | ⟨j,h⟩
      · exact .inl ⟨.inr (e,j), h ▸ node_inner P e j⟩
      · exact .inr ⟨.inr (e,j), h ▸ node_inner P e j⟩
  · exact .inr ⟨.inl u, rfl⟩

/-- Reassociate the copy indices: roots and hubs stay shared, while the `j`th
interior vertex on edge `e` in copy `a` belongs to the path for `(a,e)`. -/
def capPowerEmbedding (k p : ℕ) : ((P.cap k).power p).V ↪ ((P.power p).cap k).V where
  toFun
    | .inl (.inl r) => .inr (.inl (.inl r))
    | .inl (.inr b) => .inl b
    | .inr (a, .inl u) => .inr (.inl (.inr (a,u)))
    | .inr (a, .inr (e,j)) => .inr (.inr ((a,e),j))
  inj' := by
    rintro ((r | b) | ⟨a, u | ⟨e,j⟩⟩) ((r' | b') | ⟨a', u' | ⟨e',j'⟩⟩) h <;> cases h <;> rfl

/-- All path segments occur in the target, but only the spokes to old private
vertices (not those to the old roots) are used. -/
def capPowerEdge (k p : ℕ) : ((P.cap k).power p).E → ((P.power p).cap k).E
  | (a, .inl (e,j)) => .inl ((a,e),j)
  | (a, .inr u) => .inr (.inr (a,u))

@[simp] theorem capPowerEmbedding_col (k p : ℕ) (v : ((P.cap k).power p).V) :
    ((P.power p).cap k).col (P.capPowerEmbedding k p v) = ((P.cap k).power p).col v := by
  rcases v with ((r | b) | ⟨a, u | ⟨e,j⟩⟩) <;> rfl

private theorem map_place_old (k : ℕ) {p : ℕ} (a : Fin p) (v : P.R ⊕ P.U) :
    P.capPowerEmbedding k p ((P.cap k).place a (old P k v)) = .inr (.inl (P.place a v)) := by
  cases v <;> rfl

private theorem map_node (k : ℕ) {p : ℕ} (a : Fin p) (e : P.E) (i : Fin (k+2)) :
    P.capPowerEmbedding k p ((P.cap k).place a (node P k e i)) = (P.power p).node k (a,e) i := by
  have hc : (P.power p).col ((P.power p).l (a,e)) = P.col (P.l e) := P.power_col_place a (P.l e)
  simp only [node, Pat.node, start, Pat.start, stop, Pat.stop, hc]
  split_ifs <;> first | rfl | apply map_place_old

@[simp] theorem capPowerEmbedding_l (k p : ℕ) (e : ((P.cap k).power p).E) :
    P.capPowerEmbedding k p (((P.cap k).power p).l e) =
      ((P.power p).cap k).l (P.capPowerEdge k p e) := by
  rcases e with ⟨a, ⟨f,j⟩ | u⟩
  · exact map_node P k a f j.castSucc
  · rfl

@[simp] theorem capPowerEmbedding_r (k p : ℕ) (e : ((P.cap k).power p).E) :
    P.capPowerEmbedding k p (((P.cap k).power p).r e) =
      ((P.power p).cap k).r (P.capPowerEdge k p e) := by
  rcases e with ⟨a, ⟨f,j⟩ | u⟩
  · exact map_node P k a f j.succ
  · rfl

theorem cap_power_fits (k p : ℕ) {X : Type} {G : SimpleGraph X} {s : X → Bool}
    (h : ((P.power p).cap k).Fits G s) : ((P.cap k).power p).Fits G s := by
  obtain ⟨f, hEdge, hCol⟩ := h
  refine ⟨(P.capPowerEmbedding k p).trans f, ?_, ?_⟩
  · intro e
    simpa only [Function.Embedding.trans_apply, capPowerEmbedding_l, capPowerEmbedding_r] using
      hEdge (P.capPowerEdge k p e)
  · rcases hCol with hc | hc
    · exact Or.inl fun v => (hc _).trans (P.capPowerEmbedding_col k p v)
    · exact Or.inr fun v => (hc _).trans (congrArg Bool.not (P.capPowerEmbedding_col k p v))

/-- An upper bound for the cap of the power applies unchanged to the power of
the rooted cap, without any connectedness or nonemptiness hypotheses. -/
theorem cap_power_upper (k : ℕ) {α : ℝ} (p : ℕ) (h : ((P.power p).cap k).Upper α) :
    ((P.cap k).power p).Upper α := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,?_⟩
  intro X _ G s hb hmany
  exact P.cap_power_fits k p (H X G s hb hmany)

end E571.RP
