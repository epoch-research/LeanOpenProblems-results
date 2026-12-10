import Submission.Common

/-! # The rooted two-hub transform

`Pattern.transform P k` subdivides each old edge into `k+1` edges and joins
one hub of each old side to the old **private** vertices of that side. Both
hubs are retained, even when one becomes an isolated root. -/

namespace Erdos571.Work.Pattern

open SimpleGraph Function

variable (P : Pattern)

theorem col_ne_of_adj {t : ℕ} {a b : P.V t} (h : (P.graph t).Adj a b) :
    P.col a ≠ P.col b := by
  rcases h with ⟨j,i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> simp [P.hx, P.hy]

/-- The specified coloring works on every power, including the zeroth power. -/
theorem graph_isBipartite (t : ℕ) : (P.graph t).IsBipartite :=
  (Coloring.mk P.col (fun h => P.col_ne_of_adj h)).colorable

theorem graph_edge {t : ℕ} (j : Fin t) (i : P.E) :
    (P.graph t).Adj (P.loc j (P.x i)) (P.loc j (P.y i)) := ⟨j,i,Or.inl ⟨rfl,rfl⟩⟩

/-- Roots are shared but each labelled edge still belongs to a unique copy. -/
theorem locEdge_injective (t : ℕ) : Injective (fun z : Fin t × P.E =>
    (P.loc z.1 (P.x z.2), P.loc z.1 (P.y z.2))) := by
  let forget : P.V t → P.R ⊕ P.A := Sum.map id Prod.snd
  have hf (j : Fin t) (v : P.R ⊕ P.A) : forget (P.loc j v) = v := by cases v <;> rfl
  rintro ⟨j,i⟩ ⟨j',i'⟩ h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  have hi : i = i' := P.inj <| Prod.ext
    (by simpa only [hf] using congrArg forget hx) (by simpa only [hf] using congrArg forget hy)
  subst i'
  suffices j = j' by subst j'; rfl
  rcases P.touch i with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [ha] at hx; exact congrArg Prod.fst (Sum.inr.inj hx)
  · rw [ha] at hy; exact congrArg Prod.fst (Sum.inr.inj hy)

/-- A power has exactly one graph edge for each pair (copy index, old edge). -/
noncomputable def edgeEquiv (t : ℕ) : Fin t × P.E ≃ (P.graph t).edgeSet :=
  Equiv.ofBijective (fun z => ⟨s(P.loc z.1 (P.x z.2), P.loc z.1 (P.y z.2)), P.graph_edge ..⟩) (by
    constructor
    · intro z z' h
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h | ⟨h,_⟩
      · exact P.locEdge_injective _ (Prod.ext h.1 h.2)
      · have := congrArg P.col h; simp [P.hx,P.hy] at this
    · rintro ⟨e,h⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨j,i,h⟩ := h
        exact ⟨(j,i), Subtype.ext (Sym2.eq_iff.mpr h)⟩)

@[simp] theorem card_graph_edges (t : ℕ) [Fintype (P.graph t).edgeSet] :
    (P.graph t).edgeFinset.card = t * Fintype.card P.E := by
  simpa only [SimpleGraph.card_edgeSet,Fintype.card_prod,Fintype.card_fin] using (Fintype.card_congr (P.edgeEquiv t)).symm

theorem card_V (t : ℕ) : Fintype.card (P.V t) = Fintype.card P.R + t * Fintype.card P.A := by
  simp [Pattern.V]

namespace Stretch

abbrev R := P.R ⊕ Bool
abbrev A (k : ℕ) := P.A ⊕ (P.E × Fin k)
abbrev E (k : ℕ) := (P.E × Fin (k+1)) ⊕ P.A
abbrev V (k : ℕ) := R P ⊕ A P k

variable {P} {k : ℕ}

def old : P.R ⊕ P.A → V P k
  | .inl r => .inl (.inl r)
  | .inr a => .inr (.inl a)

def hub (b : Bool) : V P k := .inl (.inr b)
def middle (i : P.E) (m : Fin k) : V P k := .inr (.inr (i,m))

lemma old_inj : Injective (old (P := P) (k := k)) := by rintro (r|a) (r'|a') <;> simp [old]
lemma old_ne_middle (v : P.R ⊕ P.A) (i : P.E) (m : Fin k) : old v ≠ middle i m := by
  cases v <;> simp [old,middle]
lemma old_ne_hub (v : P.R ⊕ P.A) (b : Bool) : old v ≠ hub (P := P) (k := k) b := by
  cases v <;> simp [old,hub]

/-- Point `p` (starting at 0) on a stretched edge. -/
def node (i : P.E) : Fin (k+2) → V P k :=
  Fin.cases (old (P.x i)) (Fin.lastCases (old (P.y i)) (fun m => middle i m))

@[simp] lemma node_zero (i : P.E) : node (k := k) i 0 = old (P.x i) := by simp [node]
@[simp] lemma node_last (i : P.E) : node (k := k) i (Fin.last (k+1)) = old (P.y i) := by
  change node i (Fin.last k).succ = _; simp only [node, Fin.cases_succ, Fin.lastCases_last]
@[simp] lemma node_mid (i : P.E) (m : Fin k) : node i m.castSucc.succ = middle i m := by simp [node]

lemma point_cases (p : Fin (k+2)) : p = 0 ∨ p = Fin.last (k+1) ∨ ∃ m : Fin k, p = m.castSucc.succ :=
  Fin.cases (Or.inl rfl) (Fin.lastCases (.inr (.inl rfl)) (fun m => .inr (.inr ⟨m,rfl⟩))) p

lemma node_inj (i : P.E) : Injective (node (k := k) i) := by
  have hn : P.x i ≠ P.y i := fun h => by have := congrArg P.color h; simp [P.hx,P.hy] at this
  intro p q h
  rcases point_cases p with rfl | rfl | ⟨m,rfl⟩ <;>
    rcases point_cases q with rfl | rfl | ⟨n,rfl⟩ <;>
    simp_all [old_inj.eq_iff, old_ne_middle] <;> first
    | exact ((old_ne_middle _ _ _) h.symm).elim
    | simpa [middle] using h

lemma node_ne_hub (i : P.E) (p : Fin (k+2)) (b : Bool) : node i p ≠ hub b := by
  rcases point_cases p with rfl | rfl | ⟨m,rfl⟩ <;> first | simpa only [node_zero,node_last] using old_ne_hub _ b | simp [middle,hub]

lemma middle_eq_node_edge {i i' : P.E} {m : Fin k} {p : Fin (k+2)}
    (h : middle i m = node i' p) : i = i' := by
  rcases point_cases p with rfl | rfl | ⟨n,rfl⟩
  · exact ((old_ne_middle _ _ _) ((h.trans (node_zero _)).symm)).elim
  · exact ((old_ne_middle _ _ _) ((h.trans (node_last _)).symm)).elim
  · simpa [middle] using congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj (h.trans (node_mid ..))))

/-- Each segment of a genuinely subdivided edge contains a private middle vertex. -/
lemma mid_on_step (hk : 0 < k) (i : P.E) (d : Fin (k+1)) :
    ∃ m : Fin k, middle i m = node i d.castSucc ∨ middle i m = node i d.succ := by
  by_cases hd : d.val = 0
  · let m : Fin k := ⟨0,hk⟩
    have h : d.succ = m.castSucc.succ := Fin.ext (by simp [m,hd])
    exact ⟨m, Or.inr (h ▸ (node_mid ..).symm)⟩
  · let m : Fin k := ⟨d.val-1, by have := d.isLt; omega⟩
    have h : d.castSucc = m.castSucc.succ := Fin.ext (by simp [m]; omega)
    exact ⟨m, Or.inl (h ▸ (node_mid ..).symm)⟩

/-- Raw endpoints; these run along the chain before orienting by the new colors. -/
def start : E P k → V P k
  | .inl (i,d) => node i d.castSucc
  | .inr a => hub (P.color (.inr a))
def stop : E P k → V P k
  | .inl (i,d) => node i d.succ
  | .inr a => old (.inr a)

private lemma step_inj : Injective (fun z : P.E × Fin (k+1) =>
    s(node z.1 z.2.castSucc, node z.1 z.2.succ)) := by
  rintro ⟨i,d⟩ ⟨i',d'⟩ h
  change s(node i d.castSucc, node i d.succ) = s(node i' d'.castSucc, node i' d'.succ) at h
  have hi : i = i' := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl := Fin.eq_zero d; obtain rfl := Fin.eq_zero d'
      change s(node i 0, node i (Fin.last 1)) = s(node i' 0, node i' (Fin.last 1)) at h
      simp only [node_zero,node_last,Sym2.eq_iff, old_inj.eq_iff] at h
      rcases h with ⟨hx,hy⟩ | ⟨hx,_⟩
      · exact P.inj (Prod.ext hx hy)
      · have := congrArg P.color hx; simp [P.hx,P.hy] at this
    · obtain ⟨m,hm⟩ := mid_on_step hk i d
      have hmem := h ▸ Sym2.mem_iff.mpr hm
      rcases Sym2.mem_iff.mp hmem with he | he <;> exact middle_eq_node_edge he
  subst i'
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Prod.ext rfl (Fin.castSucc_inj.mp (node_inj _ h₁))
  · have e₁ := congrArg Fin.val (node_inj _ h₁); have e₂ := congrArg Fin.val (node_inj _ h₂)
    simp at e₁ e₂; omega

private lemma step_ne_spoke (i : P.E) (d : Fin (k+1)) (a : P.A) :
    s(node i d.castSucc, node i d.succ) ≠ s(hub (P.color (.inr a)), old (.inr a)) := by
  intro h; rcases Sym2.eq_iff.mp h with ⟨he,_⟩ | ⟨_,he⟩ <;> exact node_ne_hub _ _ _ he

lemma edges_inj : Injective (fun e : E P k => s(start e, stop e)) := by
  rintro (⟨i,d⟩|a) (⟨i',d'⟩|a') h
  · exact congrArg Sum.inl (step_inj h)
  · exact (step_ne_spoke _ _ _ h).elim
  · exact (step_ne_spoke _ _ _ h.symm).elim
  · rcases Sym2.eq_iff.mp h with ⟨_,he⟩ | ⟨_,he⟩
    · exact congrArg Sum.inr (Sum.inr.inj (old_inj he))
    · exact (old_ne_hub (k := k) (.inr a) (P.color (.inr a')) he).elim

private lemma touches (e : E P k) :
    (∃ a, start e = .inr a) ∨ (∃ a, stop e = .inr a) := by
  rcases e with ⟨i,d⟩ | a
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl := Fin.eq_zero d
      change (∃ a, node i 0 = .inr a) ∨ (∃ a, node i (Fin.last 1) = .inr a)
      rcases P.touch i with ⟨a,ha⟩ | ⟨a,ha⟩
      · exact Or.inl ⟨.inl a, by rw [node_zero, ha]; rfl⟩
      · exact Or.inr ⟨.inl a, by rw [node_last, ha]; rfl⟩
    · obtain ⟨m,hm | hm⟩ := mid_on_step hk i d
      · exact Or.inl ⟨_, hm.symm⟩
      · exact Or.inr ⟨_, hm.symm⟩
  · exact Or.inr ⟨_,rfl⟩

/-- Color of point `n` along any stretched edge, starting at false. -/
def alt : ℕ → Bool | 0 => false | n+1 => !(alt n)

def color : V P k → Bool
  | .inl (.inl r) => P.color (.inl r) && alt (k+1)
  | .inr (.inl a) => P.color (.inr a) && alt (k+1)
  | .inl (.inr b) => !(b && alt (k+1))
  | .inr (.inr (_,m)) => alt (m.val+1)

@[simp] lemma color_old (v : P.R ⊕ P.A) : color (old (k := k) v) = (P.color v && alt (k+1)) := by
  cases v <;> rfl
@[simp] lemma color_node (i : P.E) (p : Fin (k+2)) : color (node i p) = alt p.val := by
  rcases point_cases p with rfl | rfl | ⟨m,rfl⟩
  · simp [P.hx,alt]
  · simp [P.hy]
  · rw [node_mid]; rfl

lemma different (e : E P k) : color (start e) ≠ color (stop e) := by
  rcases e with ⟨i,d⟩ | a
  · simp [start,stop,alt]
  · change (!(P.color (.inr a) && alt (k+1))) ≠ (P.color (.inr a) && alt (k+1))
    exact Bool.not_ne_self _

/-- Normalize endpoints to the order false, true required by `Pattern`. -/
def x (e : E P k) := if color (start e) then stop e else start e
def y (e : E P k) := if color (start e) then start e else stop e

lemma pair_xy (e : E P k) : s(x e,y e) = s(start e,stop e) := by
  cases h : color (start e) <;> simp [x,y,h,Sym2.eq_swap]

end Stretch
open Stretch

def transform (k : ℕ) : Pattern where
  R := Stretch.R P
  A := Stretch.A P k
  E := Stretch.E P k
  color := Stretch.color
  x := Stretch.x
  y := Stretch.y
  hx e := by have h := different e; cases h₁ : Stretch.color (start e) <;> simp_all [Stretch.x]
  hy e := by have h := different e; cases h₁ : Stretch.color (start e) <;> simp_all [Stretch.y]
  inj := by
    intro e f h
    apply edges_inj
    change s(start e,stop e) = s(start f,stop f)
    rw [← pair_xy, ← pair_xy]
    exact congrArg (fun p => s(p.1,p.2)) h
  touch e := by cases h : Stretch.color (start e) <;> simp only [Stretch.x,Stretch.y,h,Bool.false_eq_true,
      ↓reduceIte] <;> first | exact touches e | exact (touches e).symm

@[simp] theorem card_transform_R (k : ℕ) : Fintype.card (P.transform k).R = Fintype.card P.R + 2 := by
  change Fintype.card (P.R ⊕ Bool) = _; simp
@[simp] theorem card_transform_A (k : ℕ) :
    Fintype.card (P.transform k).A = Fintype.card P.A + k * Fintype.card P.E := by
  change Fintype.card (P.A ⊕ (P.E × Fin k)) = _; simp [Nat.mul_comm]
@[simp] theorem card_transform_E (k : ℕ) :
    Fintype.card (P.transform k).E = (k+1) * Fintype.card P.E + Fintype.card P.A := by
  change Fintype.card ((P.E × Fin (k+1)) ⊕ P.A) = _; simp [Nat.mul_comm]

/-- Adjacency can be checked in the raw path/spoke order, independently of parity. -/
theorem transform_adj_iff {k t : ℕ} {u v : (P.transform k).V t} :
    ((P.transform k).graph t).Adj u v ↔ ∃ j : Fin t, ∃ e : Stretch.E P k,
      let L := (P.transform k).loc j (start e); let R := (P.transform k).loc j (stop e)
      (L = u ∧ R = v) ∨ (L = v ∧ R = u) := by
  change (∃ j, ∃ e, _) ↔ _
  apply exists_congr; intro j; apply exists_congr; intro e
  dsimp only
  change ((P.transform k).loc j (Stretch.x e) = _ ∧ _ ∨ _ ∧ _) ↔ _
  cases h : Stretch.color (start e) <;> simp only [transform, Stretch.x,Stretch.y,h,Bool.false_eq_true,
    ↓reduceIte]
  tauto

namespace Stretch

/-- The old vertices embed into the new power (not, in general, as graph edges). -/
def oldVertex {t k : ℕ} : P.V t → (P.transform k).V t
  | .inl r => .inl (.inl r)
  | .inr (j,a) => .inr (j,.inl a)

@[simp] lemma loc_old {t k : ℕ} (j : Fin t) (v : P.R ⊕ P.A) :
    (P.transform k).loc j (old v) = oldVertex P (P.loc j v) := by cases v <;> rfl

/-- Disjoint classes used to lay out a copy: old vertices, two hubs, and
private interiors indexed by a located old edge and a position. -/
def layout (t k : ℕ) : (P.transform k).V t ≃ P.V t ⊕ (Bool ⊕ ((Fin t × P.E) × Fin k)) where
  toFun
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (j,.inl a) => .inl (.inr (j,a))
    | .inr (j,.inr (i,m)) => .inr (.inr ((j,i),m))
  invFun
    | .inl v => oldVertex P v
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr ((j,i),m)) => .inr (j,.inr (i,m))
  left_inv := by rintro ((r|b)|⟨j,(a|⟨i,m⟩)⟩) <;> rfl
  right_inv := by rintro ((r|⟨j,a⟩)|(b|⟨⟨j,i⟩,m⟩)) <;> rfl

end Stretch

end Erdos571.Work.Pattern
