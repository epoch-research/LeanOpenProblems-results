import Submission.PortCollapse29
import Submission.ClanLiftBridge29

/-! # A one-sided bounded-port compiler and its obstruction in blowups -/
open SimpleGraph Function Fintype Finset
open scoped Classical
namespace Erdos713.PortGraph
open ClanLift (pt ln an mk)

variable {P L : Type*} {m : ℕ}
abbrev Vert (P L : Type*) (m : ℕ) := ClanLift.Labels P L (Bool × Fin m) (Fin m × Fin m × Fin 5)

/-- Edges oriented towards a port. -/
def Arc (Inc : P → L → Prop) (slot : P → L → Fin m) (u v : Vert P L m) : Prop :=
  match u,v with
  | .inr (.inl l), .inl (p,b,i) => Inc p l ∧ b = true ∧ i = slot p l
  | .inr (.inr (.inl p)), .inl (q,_) => p = q
  | .inr (.inr (.inr (p,i,j,_))), .inl (q,b,h) => p = q ∧ ((b = true ∧ h = i) ∨ (b = false ∧ h = j))
  | _,_ => False

def graph (Inc : P → L → Prop) (slot : P → L → Fin m) : SimpleGraph (Vert P L m) where
  Adj u v := Arc Inc slot u v ∨ Arc Inc slot v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro (⟨p,b,i⟩|l|p|⟨p,i,j,k⟩) <;> simp [Arc]⟩

section Plain
variable (Inc : P → L → Prop) (slot : P → L → Fin m)
theorem adj_an (p : P) (b : Bool) (i : Fin m) : (graph Inc slot).Adj (an p) (pt p (b,i)) := Or.inl rfl
theorem adj_ln {p : P} {l : L} (h : Inc p l) : (graph Inc slot).Adj (ln l) (pt p (true,slot p l)) :=
  Or.inl ⟨h,rfl,rfl⟩
theorem adj_mark_true (p : P) (i j : Fin m) (k : Fin 5) : (graph Inc slot).Adj (mk p (i,j,k)) (pt p (true,i)) :=
  Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
theorem adj_mark_false (p : P) (i j : Fin m) (k : Fin 5) : (graph Inc slot).Adj (mk p (i,j,k)) (pt p (false,j)) :=
  Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩

/-- The port copy can be constructed using any injective placement preserving the four edge roles. -/
theorem contained {V : Type*} (G : SimpleGraph V) (f : Vert P L m ↪ V)
    (A : ∀ p b i, G.Adj (f (an p)) (f (pt p (b,i))))
    (B : ∀ p l, Inc p l → G.Adj (f (ln l)) (f (pt p (true,slot p l))))
    (C : ∀ p i j k, G.Adj (f (mk p (i,j,k))) (f (pt p (true,i))))
    (D : ∀ p i j k, G.Adj (f (mk p (i,j,k))) (f (pt p (false,j)))) :
    (graph Inc slot).IsContained G := by
  have harc {u v : Vert P L m} (h : Arc Inc slot u v) : G.Adj (f u) (f v) := by
    rcases u with ⟨p,b,i⟩|l|p|⟨p,i,j,k⟩ <;> rcases v with ⟨q,d,t⟩|w|q|⟨q,i',j',k'⟩ <;> dsimp only [Arc] at h
    · obtain ⟨h,rfl,rfl⟩ := h; exact B q l h
    · subst q; exact A p d t
    · obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
      · exact C ..
      · exact D ..
  exact ⟨⟨⟨f,fun h => h.elim (fun hc => harc hc) (fun hc => (harc hc).symm)⟩,f.injective⟩⟩

/-- The same-supergraph bridge applies to true common-neighbor parcels and dense metric clans. -/
theorem into_super : (graph Inc slot).IsContained (ClanLift.super Inc
    (fun k : Fin m × Fin m × Fin 5 => (true,k.1)) (fun k => (false,k.2.1))) :=
  contained Inc slot _ (.refl _) (fun _ _ _ => ClanLift.super_anchor ..)
    (fun p l h => ClanLift.super_line _ _ p l h _) (fun _ _ _ _ => ClanLift.super_mark₀ ..)
    (fun _ _ _ _ => ClanLift.super_mark₁ ..)

/-- Ports and nonports are the two parts. -/
theorem bipartite : (graph Inc slot).IsBipartite := by
  let color : Vert P L m → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  have arc_col {u v : Vert P L m} (h : Arc Inc slot u v) : color u ≠ color v := by
    rcases u with ⟨p,b,i⟩|l|p|⟨p,i,j,k⟩ <;> rcases v with ⟨q,d,t⟩|w|q|⟨q,i',j',k'⟩ <;> simp [Arc,color] at *
  exact ⟨SimpleGraph.Coloring.mk color (fun h => h.elim (fun hc => arc_col hc) (fun hc => (arc_col hc).symm))⟩

variable [Fintype P] [Fintype L]
/-- The trivial edge-count exclusion in the conjecture never discards the port graphs. -/
theorem two_edges [Nonempty P] (hm : 0 < m) : 2 ≤ (graph Inc slot).edgeFinset.card := by
  let p := Classical.arbitrary P
  let i : Fin m := ⟨0,hm⟩
  let F := graph Inc slot
  let x : Vert P L m := an p
  let y : Vert P L m := pt p (true,i)
  let z : Vert P L m := pt p (false,i)
  have h1 : s(x,y) ∈ F.edgeFinset := (F.mem_edgeFinset).2 (adj_an Inc slot ..)
  have h2 : s(x,z) ∈ F.edgeFinset := (F.mem_edgeFinset).2 (adj_an Inc slot ..)
  have ne : s(x,y) ≠ s(x,z) := by simp [x,y,z]
  have hsub : {s(x,y),s(x,z)} ⊆ F.edgeFinset := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact h1
    · rwa [mem_singleton.mp he]
  simpa [ne] using card_le_card hsub

variable {V T : Type*} [Fintype T]
omit [Fintype P] in
/-- Freeness of the port graph reduces in any width-`t` blowup to the point-injective
incidence obstruction, without imposing line injectivity on the base. -/
theorem free_blowup (G : SimpleGraph V) (t : ℕ) (ht : Fintype.card T = t)
    (hcut : t < m*5) (hh : t < 4*m)
    (hc4 : ∀ {b c a w}, b ≠ c → G.Adj b w → G.Adj c w → G.Adj b a → G.Adj c a → w = a)
    (obs : ∀ (f : P ↪ V) (g : L → V), (∀ v, #(univ.filter (fun l => g l = v)) ≤ t) →
      (∀ p l, Inc p l → G.Adj (f p) (g l)) → False) :
    (graph Inc slot).Free (G.comap (Prod.fst : V × T → V)) := by
  rintro ⟨e⟩
  let ports : (P × Bool × Fin m) ↪ V × T := ⟨fun u => e (.inl u),e.injective.comp Sum.inl_injective⟩
  let lines : L ↪ V × T := ⟨fun l => e (ln l), e.injective.comp (Sum.inr_injective.comp Sum.inl_injective)⟩
  let anchors (p : P) := (e (an p)).1
  let markers (p : P) : (Fin m × Fin m × Fin 5) ↪ V × T :=
    ⟨fun k => e (mk p k), e.injective.comp (Sum.inr_injective.comp
        (Sum.inr_injective.comp (Sum.inr_injective.comp (fun _ _ hh => congrArg Prod.snd hh))))⟩
  obtain ⟨f,_,hi,hl⟩ := PortCollapse.project G Inc slot ports lines anchors markers hc4
    (fun p b i => (e.toHom.map_rel (adj_an Inc slot p b i)).symm)
    (fun p l h => (e.toHom.map_rel (adj_ln Inc slot h)).symm)
    (fun p i j k => ⟨(e.toHom.map_rel (adj_mark_true Inc slot p i j k)).symm,
                     (e.toHom.map_rel (adj_mark_false Inc slot p i j k)).symm⟩)
    (by simpa [ht] using hcut) (by simpa [ht] using hh)
  exact obs f _ (fun v => (hl v).trans_eq ht) hi

end Plain
end Erdos713.PortGraph
#print axioms Erdos713.PortGraph.free_blowup
