import Submission.Power

/-! # Finite rooted bipartite templates

The powers in this file are *literally* the disjoint rooted powers `rpaste`. Each edge is also
available in its unique orientation from `false` to `true`; the ordinary graph used in extremal
numbers has unordered edges. -/

namespace E571
open SimpleGraph Function

/-- An edge catalogue realizing both orientations of an ordinary graph's adjacency relation. -/
def Catalogues {I V : Type*} (p : I → V × V) (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y ↔ ∃ i, p i = (x,y) ∨ p i = (y,x)

/-- A graph specified by a list of (arbitrarily directed) pairs of distinct vertices. -/
def pairGraph {I V : Type*} (p : I → V × V) (hd : ∀ i, (p i).1 ≠ (p i).2) : SimpleGraph V where
  Adj x y := ∃ i, p i = (x,y) ∨ p i = (y,x)
  symm.symm x y := fun ⟨i,h⟩ => ⟨i,h.symm⟩
  loopless.irrefl x := by
    rintro ⟨i,h|h⟩ <;> exact hd i ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)

theorem pairGraph_adj {I V : Type*} (p : I → V × V) (hd) (i : I) :
    (pairGraph p hd).Adj (p i).1 (p i).2 := ⟨i, Or.inl rfl⟩

/-- A non-repeating catalogue, even modulo reversal, counts genuine unordered edges. -/
theorem Catalogues.card {I V : Type*} {p : I → V × V} {G : SimpleGraph V} (h : Catalogues p G)
    (hinj : ∀ i j, p i = p j ∨ p i = (p j).swap → i = j) : Nat.card G.edgeSet = Nat.card I := by
  classical
  let f (i : I) : G.edgeSet := ⟨s((p i).1,(p i).2), (h _ _).mpr ⟨i,.inl rfl⟩⟩
  apply (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro i j eq
    exact hinj i j (Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val eq))
  · intro e
    obtain ⟨i,hi⟩ := (h _ _).mp (edge_out_adj G e)
    refine ⟨i, Subtype.ext ((Sym2.mk_eq_mk_iff.mpr ?_).trans e.1.out_eq)⟩
    exact hi

/-- A template comes with an actual finite graph, independent shared roots, and a proper
bicoloring. Both colors occur on unshared vertices. -/
structure Template where
  Root : Type
  Free : Type
  [rootFin : Fintype Root]
  [freeFin : Fintype Free]
  graph : SimpleGraph (Root ⊕ Free)
  color : Root ⊕ Free → Bool
  proper : ∀ {x y}, graph.Adj x y → color x ≠ color y
  roots_indep : ∀ r s : Root, ¬ graph.Adj (.inl r) (.inl s)
  root_nonempty : Nonempty Root
  both : ∀ c : Bool, ∃ a : Free, color (.inr a) = c
  connected : graph.Connected
  budget : Fintype.card Free ≤ Nat.card graph.edgeSet

attribute [instance] Template.rootFin Template.freeFin

namespace Template
variable (F : Template)

abbrev Vertex := F.Root ⊕ F.Free
abbrev PVertex (t : ℕ) := F.Root ⊕ Fin t × F.Free
abbrev u : ℕ := Fintype.card F.Free
noncomputable abbrev b : ℕ := Nat.card F.graph.edgeSet

noncomputable def offset : ℚ := 1 - (F.u : ℚ) / F.b

/-- The orientation is canonical, so routing can use literal ordered endpoints. -/
abbrev Edge := {p : F.Vertex × F.Vertex // F.graph.Adj p.1 p.2 ∧ F.color p.1 = false}
noncomputable instance : Fintype F.Edge := Fintype.ofFinite _
abbrev l (e : F.Edge) : F.Vertex := e.1.1
abbrev r (e : F.Edge) : F.Vertex := e.1.2
@[simp] theorem color_l (e : F.Edge) : F.color (F.l e) = false := e.2.2
@[simp] theorem color_r (e : F.Edge) : F.color (F.r e) = true := by
  have h := F.proper e.2.1
  change F.color (F.l e) ≠ F.color (F.r e) at h
  rw [F.color_l] at h
  cases hc : F.color (F.r e) <;> simp_all

theorem edge_catalogue : Catalogues (fun e : F.Edge => e.val) F.graph := by
  intro x y
  constructor
  · intro h
    cases hx : F.color x with
    | false => exact ⟨⟨(x,y),h,hx⟩,.inl rfl⟩
    | true =>
      have hy : F.color y = false := by
        have h' := F.proper h
        cases ha : F.color y <;> simp_all
      exact ⟨⟨(y,x),h.symm,hy⟩,.inr rfl⟩
  · rintro ⟨e,h|h⟩
    · simpa only [h] using! e.2.1
    · simpa only [h] using! e.2.1.symm

theorem card_Edge : Fintype.card F.Edge = F.b := by
  rw [← Nat.card_eq_fintype_card]
  apply Eq.symm (F.edge_catalogue.card ?_)
  rintro i j (h|h)
  · exact Subtype.ext h
  · have he : F.l i = F.r j := congrArg Prod.fst h
    have := congrArg F.color he
    simp at this

theorem u_pos : 0 < F.u := by
  obtain ⟨a,_⟩ := F.both false
  exact Fintype.card_pos_iff.mpr ⟨a⟩

theorem b_pos : 0 < F.b := F.u_pos.trans_le F.budget

theorem edge_nonempty : Nonempty F.Edge := Fintype.card_pos_iff.mp (F.card_Edge ▸ F.b_pos)

theorem offset_nonneg : 0 ≤ F.offset := by
  unfold offset
  have hb : (0:ℚ) < F.b := by exact_mod_cast F.b_pos
  have hu : (F.u:ℚ) ≤ F.b := by exact_mod_cast F.budget
  linarith [(div_le_one₀ hb).mpr hu]

theorem offset_lt_one : F.offset < 1 := by
  unfold offset
  have hu : (0:ℚ) < F.u := by exact_mod_cast F.u_pos
  have hb : (0:ℚ) < F.b := by exact_mod_cast F.b_pos
  linarith [div_pos hu hb]

noncomputable abbrev power (t : ℕ) : SimpleGraph (F.PVertex t) := rpaste F.graph t

def pcolor (t : ℕ) (v : F.PVertex t) := F.color (Sum.map id Prod.snd v)
@[simp] theorem pcolor_paste {t : ℕ} (i : Fin t) (v : F.Vertex) :
    F.pcolor t (pasteEmb i v) = F.color v := by simp [pcolor]

theorem power_adj_iff {t : ℕ} {v w : F.PVertex t} : (F.power t).Adj v w ↔
    ∃ i : Fin t, ∃ x y : F.Vertex, F.graph.Adj x y ∧ pasteEmb i x = v ∧ pasteEmb i y = w := by
  simp only [power, rpaste, SimpleGraph.iSup_adj, SimpleGraph.map_adj]

theorem pcolor_proper {t : ℕ} {v w : F.PVertex t} (h : (F.power t).Adj v w) :
    F.pcolor t v ≠ F.pcolor t w := by
  obtain ⟨i,x,y,hxy,rfl,rfl⟩ := F.power_adj_iff.mp h
  simpa only [pcolor_paste] using! F.proper hxy

theorem power_bipartite (t : ℕ) : (F.power t).IsBipartite := by
  simpa [IsBipartite] using (Coloring.mk (F.pcolor t) F.pcolor_proper).colorable

theorem power_connected {t : ℕ} (ht : 0 < t) : (F.power t).Connected := by
  obtain ⟨r₀⟩ := F.root_nonempty
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl r₀, ?_⟩
  have along (i : Fin t) (x : F.Vertex) : (F.power t).Reachable (.inl r₀) (pasteEmb i x) :=
    (F.connected (.inl r₀) x).map (⟨pasteEmb i, fun h => paste_adj F.graph t i h⟩ : F.graph →g _)
  rintro (r|⟨i,a⟩)
  · exact along ⟨0,ht⟩ (.inl r)
  · exact along i (.inr a)

/-- Tagged oriented edges have distinct ordered endpoints, even after the roots are glued. -/
theorem pasteEnds_injective {t : ℕ} : Injective (fun z : Fin t × F.Edge =>
    (pasteEmb z.1 (F.l z.2), pasteEmb z.1 (F.r z.2))) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change pasteEmb i (F.l e) = pasteEmb j (F.l f) at h₁
  change pasteEmb i (F.r e) = pasteEmb j (F.r f) at h₂
  have eq : e = f := Subtype.ext (Prod.ext
    (by simpa only [paste_proj] using congrArg (Sum.map id Prod.snd) h₁)
    (by simpa only [paste_proj] using congrArg (Sum.map id Prod.snd) h₂))
  subst f
  suffices i = j by rw [this]
  obtain ⟨⟨x,y⟩,hxy,hc⟩ := e
  cases x with
  | inr a => exact congrArg Prod.fst (Sum.inr.inj h₁)
  | inl r =>
    cases y with
    | inr a => exact congrArg Prod.fst (Sum.inr.inj h₂)
    | inl s => exact (F.roots_indep r s hxy).elim

end Template
end E571
